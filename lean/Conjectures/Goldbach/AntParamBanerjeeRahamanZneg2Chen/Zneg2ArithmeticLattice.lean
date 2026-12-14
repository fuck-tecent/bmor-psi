import Mathlib
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2ArithmeticCore

namespace Zneg2Chen

noncomputable section

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 4: Classification of primary primes in Z[sqrt(-2)] -/

/-- The unique primary ramified prime sqrt(-2) of norm 2. -/
def gSqrtNeg2 : ZInt := ⟨0, 1⟩

lemma gnorm_gSqrtNeg2 : gnorm gSqrtNeg2 = 2 := by
  simp [gnorm, gSqrtNeg2, Zsqrtd.norm_def]

lemma isPrimary_gSqrtNeg2 : IsPrimary gSqrtNeg2 := by
  right; exact ⟨rfl, by simp [gSqrtNeg2]⟩

lemma prime_of_natPrime_gnorm {z : ZInt} (hp : Nat.Prime (gnorm z)) : Prime z := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_gnorm_eq_one]; exact hp.ne_one
  · intro a b hab
    have hgn : gnorm a * gnorm b = gnorm z := by rw [← gnorm_mul, ← hab]
    rcases hp.eq_one_or_self_of_dvd (gnorm a) ⟨gnorm b, hgn.symm⟩ with h1 | hself
    · left; exact (isUnit_iff_gnorm_eq_one a).2 h1
    · right
      have hb1 : gnorm b = 1 := by
        have hpos : 0 < gnorm z := hp.pos
        nlinarith
      exact (isUnit_iff_gnorm_eq_one b).2 hb1

lemma isPrimaryPrime_gSqrtNeg2 : IsPrimaryPrime gSqrtNeg2 :=
  ⟨isPrimary_gSqrtNeg2, prime_of_natPrime_gnorm (by rw [gnorm_gSqrtNeg2]; exact Nat.prime_two)⟩

lemma eq_gSqrtNeg2_of_isPrimary_gnorm_two {p : ZInt} (hp : IsPrimary p)
    (hgn : gnorm p = 2) : p = gSqrtNeg2 := by
  have h1 : p.re ^ 2 + 2 * p.im ^ 2 = 2 := by
    have := gnorm_eq_int p
    omega
  have him_le : p.im ≤ 1 ∧ -1 ≤ p.im := by constructor <;> nlinarith
  have him_cases : p.im = -1 ∨ p.im = 0 ∨ p.im = 1 := by omega
  rcases him_cases with hi | hi | hi
  · rw [hi] at h1
    have hre0 : p.re = 0 := by nlinarith
    rcases hp with hpos | ⟨_, himpos⟩ <;> omega
  · rw [hi] at h1
    have hre_le : p.re ≤ 1 ∧ -1 ≤ p.re := by constructor <;> nlinarith
    have hre_c : p.re = -1 ∨ p.re = 0 ∨ p.re = 1 := by omega
    rcases hre_c with hr | hr | hr <;> rw [hr] at h1 <;> norm_num at h1
  · rw [hi] at h1
    have hre0 : p.re = 0 := by nlinarith
    exact Zsqrtd.ext hre0 hi

lemma even_gnorm_iff_gSqrtNeg2_dvd (z : ZInt) : Even (gnorm z) ↔ gSqrtNeg2 ∣ z := by
  constructor
  · intro hev
    have h2dvd : 2 ∣ gnorm z := even_iff_two_dvd.1 hev
    have h1 : z.re ^ 2 + 2 * z.im ^ 2 = (gnorm z : ℤ) := (gnorm_eq_int z).symm
    have h2z : (2 : ℤ) ∣ z.re ^ 2 := by
      rcases h2dvd with ⟨k, hk⟩
      exact ⟨(k : ℤ) - z.im ^ 2, by omega⟩
    have h2re : (2 : ℤ) ∣ z.re := Int.prime_two.dvd_of_dvd_pow h2z
    rcases h2re with ⟨m, hm⟩
    refine ⟨⟨z.im, -m⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [gSqrtNeg2, hm]
    · simp [gSqrtNeg2]
  · rintro ⟨w, rfl⟩
    rw [gnorm_mul, gnorm_gSqrtNeg2]
    exact ⟨gnorm w, by ring⟩

lemma gSqrtNeg2_dvd_iff_even_re (z : ZInt) : gSqrtNeg2 ∣ z ↔ (2 : ℤ) ∣ z.re := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w.im, ?_⟩
    simp [gSqrtNeg2]
  · rintro ⟨m, hm⟩
    refine ⟨⟨z.im, -m⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [gSqrtNeg2, hm]
    · simp [gSqrtNeg2]

/-- Legendre symbol characterization of (-2) mod an odd prime q:
    -2 is a square mod q iff q mod 8 is 1 or 3. -/
private lemma isSquare_neg_two_zmod_iff {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2) :
    IsSquare ((-2 : ℤ) : ZMod q) ↔ Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hleg : legendreSym q (-2 : ℤ) = legendreSym q (-1 : ℤ) * legendreSym q (2 : ℤ) := by
    have h : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
    rw [h, legendreSym.mul]
  have hodd : Nat.mod q 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact absurd rfl hq2
    · exact h
  have h1 : legendreSym q (-1 : ℤ) = (-1 : ℤ) ^ (q / 2) := by
    rw [legendreSym.at_neg_one hq2, ZMod.χ₄_nat_eq_if_mod_four]
    change (if Nat.mod q 2 = 0 then (0 : ℤ) else if Nat.mod q 4 = 1 then 1 else -1) = (-1 : ℤ) ^ (q / 2)
    have hq4 : 4 * (q / 4) + Nat.mod q 4 = q := Nat.div_add_mod q 4
    have hq2' : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
    have hm4 : Nat.mod q 4 = 1 ∨ Nat.mod q 4 = 3 := by omega
    rcases hm4 with hm | hm
    · rw [hodd, hm]; simp only [OfNat.one_ne_ofNat, ↓reduceIte]
      have hev : Even (q / 2) := ⟨q / 4, by omega⟩
      exact (Even.neg_one_pow hev).symm
    · rw [hodd, hm]; simp only [OfNat.one_ne_ofNat, Nat.reduceEqDiff, ↓reduceIte]
      have hodd' : Odd (q / 2) := ⟨q / 4, by omega⟩
      exact (Odd.neg_one_pow hodd').symm
  have h2 : legendreSym q (2 : ℤ) = ZMod.χ₈ q := legendreSym.at_two hq2
  have hχ8 : ZMod.χ₈ q = if Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 7 then 1 else -1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    change (if Nat.mod q 2 = 0 then (0 : ℤ) else if Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 7 then 1 else -1) = _
    rw [hodd]; simp
  have hneg2_ne : ((-2 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) q).1 h0
    have hdvd2 : q ∣ 2 := by
      have : (q : ℤ) ∣ (2 : ℤ) := by simpa using hdvd.neg_right
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) hdvd2
    have := hq.two_le
    omega
  rw [← legendreSym.eq_one_iff q hneg2_ne, hleg, h1, h2, hχ8]
  have hodd : Nat.mod q 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact absurd rfl hq2
    · exact h
  have hq8 : 8 * (q / 8) + Nat.mod q 8 = q := Nat.div_add_mod q 8
  have hq2' : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
  have hm8 : Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3 ∨ Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7 := by omega
  rcases hm8 with hm | hm | hm | hm
  · have hev : Even (q / 2) := ⟨2 * (q / 8), by omega⟩
    rw [hm, Even.neg_one_pow hev]; simp
  · have hodd' : Odd (q / 2) := ⟨2 * (q / 8), by omega⟩
    rw [hm, Odd.neg_one_pow hodd']; simp
  · have hev : Even (q / 2) := ⟨2 * (q / 8) + 1, by omega⟩
    rw [hm, Even.neg_one_pow hev]; simp
  · have hodd' : Odd (q / 2) := ⟨2 * (q / 8) + 1, by omega⟩
    rw [hm, Odd.neg_one_pow hodd']; simp

/-- A rational prime q = 5 or 7 mod 8 is prime (inert) in Z[sqrt(-2)]. -/
lemma prime_natCast_of_mod_eight_five_or_seven {q : ℕ} (hq : Nat.Prime q)
    (hm : Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7) : Prime (q : ZInt) := by
  have hq2 : q ≠ 2 := by rintro rfl; rcases hm with h | h <;> exact absurd h (by decide)
  have hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod q) := by
    rw [isSquare_neg_two_zmod_iff hq hq2]; omega
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_gnorm_eq_one, gnorm_natCast]
    have := hq.two_le; nlinarith
  · intro a b hab
    have hgn : gnorm a * gnorm b = q ^ 2 := by
      rw [← gnorm_mul, ← hab, gnorm_natCast]
    have hda : gnorm a ∣ q ^ 2 := ⟨gnorm b, hgn.symm⟩
    rw [Nat.dvd_prime_pow hq] at hda
    rcases hda with ⟨k, hk2, hgk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left; rw [isUnit_iff_gnorm_eq_one]; simpa using hgk
    · exfalso
      simp only [pow_one] at hgk
      have hnorm : a.re ^ 2 + 2 * a.im ^ 2 = (q : ℤ) := by
        have := gnorm_eq_int a; omega
      have hcast : ((a.re : ZMod q) ^ 2) + 2 * ((a.im : ZMod q) ^ 2) = 0 := by
        have := congrArg (Int.cast (R := ZMod q)) hnorm
        push_cast at this
        simpa using this
      haveI : Fact q.Prime := ⟨hq⟩
      have him_ne : (a.im : ZMod q) ≠ 0 := by
        intro him0
        rw [him0] at hcast
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sq_eq_zero_iff] at hcast
        have hqre : (q : ℤ) ∣ a.re := (ZMod.intCast_zmod_eq_zero_iff_dvd a.re q).1 hcast
        have hqim : (q : ℤ) ∣ a.im := (ZMod.intCast_zmod_eq_zero_iff_dvd a.im q).1 him0
        rcases hqre with ⟨u, hu⟩
        rcases hqim with ⟨v, hv⟩
        rw [hu, hv] at hnorm
        have hq2dvd : (q : ℤ) ^ 2 ∣ (q : ℤ) := ⟨u ^ 2 + 2 * v ^ 2, by linarith⟩
        have hq2nat : q ^ 2 ∣ q := by exact_mod_cast hq2dvd
        have := Nat.le_of_dvd hq.pos hq2nat
        have := hq.two_le
        nlinarith
      apply hnsq
      refine ⟨(a.re : ZMod q) * (a.im : ZMod q)⁻¹, ?_⟩
      have hmul : ((a.re : ZMod q) * (a.im : ZMod q)⁻¹) * ((a.re : ZMod q) * (a.im : ZMod q)⁻¹) =
          ((a.re : ZMod q) ^ 2) * ((a.im : ZMod q) ^ 2)⁻¹ := by ring
      rw [hmul]
      have hre_eq : (a.re : ZMod q) ^ 2 = (-2 : ZMod q) * (a.im : ZMod q) ^ 2 := by
        linear_combination hcast
      rw [hre_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 him_ne), mul_one]
      norm_cast
    · right
      rw [isUnit_iff_gnorm_eq_one]
      rw [hgk] at hgn
      have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
      nlinarith

/-- Every rational prime q = 1 or 3 mod 8 is represented as a^2 + 2 * b^2. -/
lemma exists_gnorm_eq_of_mod_eight_one_or_three {q : ℕ} (hq : Nat.Prime q)
    (hm : Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) : ∃ z : ZInt, gnorm z = q := by
  have hq2 : q ≠ 2 := by rintro rfl; rcases hm with h | h <;> exact absurd h (by decide)
  have hsq : IsSquare ((-2 : ℤ) : ZMod q) := (isSquare_neg_two_zmod_iff hq hq2).2 hm
  rcases hsq with ⟨r, hr⟩
  let a : ℤ := r.val
  have ha : (q : ℤ) ∣ a ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have : NeZero q := ⟨hq.ne_zero⟩
    have har : (a : ZMod q) = r := by dsimp [a]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [har, sq, ← hr]
    push_cast; ring
  have hnotprime : ¬ Prime (q : ZInt) := by
    intro hp
    have hdvd : (q : ZInt) ∣ (⟨a, 1⟩ : ZInt) * ⟨a, -1⟩ := by
      rcases ha with ⟨k, hk⟩
      refine ⟨(k : ZInt), ?_⟩
      apply Zsqrtd.ext
      · simp; linarith
      · simp
    rcases hp.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
    · have him := congrArg Zsqrtd.im hw
      simp at him
      have hd1 : (q : ℤ) ∣ 1 := ⟨w.im, by linarith⟩
      have hd1n : q ∣ 1 := by exact_mod_cast hd1
      exact hq.ne_one (Nat.dvd_one.1 hd1n)
    · have him := congrArg Zsqrtd.im hw
      simp at him
      have hd1 : (q : ℤ) ∣ -1 := ⟨w.im, by linarith⟩
      have hd1n : q ∣ 1 := by
        have : (q : ℤ) ∣ 1 := by simpa using hd1.neg_right
        exact_mod_cast this
      exact hq.ne_one (Nat.dvd_one.1 hd1n)
  have hnotirr : ¬ Irreducible (q : ZInt) := by
    rwa [UniqueFactorizationMonoid.irreducible_iff_prime]
  have hnu : ¬ IsUnit (q : ZInt) := by
    rw [isUnit_iff_gnorm_eq_one, gnorm_natCast]
    have := hq.two_le; nlinarith
  have hfac : ∃ u v : ZInt, (q : ZInt) = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    by_contra hall
    push Not at hall
    apply hnotirr
    exact ⟨hnu, fun a b hab => by
      by_cases hua : IsUnit a
      · exact Or.inl hua
      · exact Or.inr (hall a b hab hua)⟩
  rcases hfac with ⟨u, v, huv, hnu', hnv'⟩
  have hgn : gnorm u * gnorm v = q ^ 2 := by
    rw [← gnorm_mul, ← huv, gnorm_natCast]
  have hu1 : gnorm u ≠ 1 := mt (isUnit_iff_gnorm_eq_one u).2 hnu'
  have hv1 : gnorm v ≠ 1 := mt (isUnit_iff_gnorm_eq_one v).2 hnv'
  have hdu : gnorm u ∣ q ^ 2 := ⟨gnorm v, hgn.symm⟩
  rw [Nat.dvd_prime_pow hq] at hdu
  rcases hdu with ⟨k, hk2, hgk⟩
  have hk1 : k = 1 := by
    have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_c with rfl | rfl | rfl
    · simp at hgk; exact absurd hgk hu1
    · rfl
    · rw [hgk] at hgn
      have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
      have : gnorm v = 1 := by nlinarith
      exact absurd this hv1
  subst hk1
  exact ⟨u, by simpa using hgk⟩

lemma exists_natPrime_dvd_of_prime {p : ZInt} (hp : Prime p) :
    ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : ZInt) := by
  have hdvd : p ∣ ((gnorm p : ℕ) : ZInt) := ⟨star p, (mul_star_eq_gnorm p).symm⟩
  have hge2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
  suffices h : ∀ n : ℕ, 2 ≤ n → p ∣ (n : ZInt) → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : ZInt) from
    h (gnorm p) hge2 hdvd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 hd
    by_cases hnp : Nat.Prime n
    · exact ⟨n, hnp, hd⟩
    · have hmin : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hmindvd : n.minFac ∣ n := Nat.minFac_dvd n
      rcases hmindvd with ⟨m, hm⟩
      have hm_eq : (n : ZInt) = (n.minFac : ZInt) * (m : ZInt) := by
        calc (n : ZInt) = ((n.minFac * m : ℕ) : ZInt) := by rw [← hm]
          _ = (n.minFac : ZInt) * (m : ZInt) := by push_cast; rfl
      rw [hm_eq] at hd
      rcases hp.dvd_or_dvd hd with h1 | h2
      · exact ⟨n.minFac, hmin, h1⟩
      · have hm_lt : m < n := by
          have hmf2 : 2 ≤ n.minFac := hmin.two_le
          have hmpos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm; omega
          nlinarith
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1 : m = 1 := by
            by_contra hmne1
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm; omega
          rw [hm1, mul_one] at hm
          exact hnp (hm ▸ hmin)
        exact ih m hm_lt hm2 h2

/-- Every primary prime in Z[sqrt(-2)] is sqrt(-2), a split prime of norm q = 1 or 3 mod 8,
    or an inert prime q = 5 or 7 mod 8. -/
lemma primaryPrime_dichotomy {p : ZInt} (hp : IsPrimaryPrime p) :
    p = gSqrtNeg2 ∨
    (Nat.Prime (gnorm p) ∧ (Nat.mod (gnorm p) 8 = 1 ∨ Nat.mod (gnorm p) 8 = 3)) ∨
    (∃ q : ℕ, Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7) ∧ p = (q : ZInt)) := by
  obtain ⟨q, hq, hpq⟩ := exists_natPrime_dvd_of_prime hp.2
  have hgn_dvd : gnorm p ∣ q ^ 2 := by
    simpa [gnorm_natCast] using gnorm_dvd_of_dvd hpq
  have hge2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp.2
  have hcases : gnorm p = q ∨ gnorm p = q ^ 2 := by
    rw [Nat.dvd_prime_pow hq] at hgn_dvd
    rcases hgn_dvd with ⟨k, hk2, hgk⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hgk; omega
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · left; simpa using hgk
    · right; exact hgk
  rcases hcases with hqeq | hqsq
  · by_cases hq2 : q = 2
    · left
      exact eq_gSqrtNeg2_of_isPrimary_gnorm_two hp.1 (hqeq.trans hq2)
    · right; left
      refine ⟨hqeq ▸ hq, ?_⟩
      rw [hqeq]
      have hodd : Nat.mod q 2 = 1 := by
        rcases hq.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq2
        · exact h1
      have hnot57 : ¬ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7) := by
        intro h57
        have hqp : Prime (q : ZInt) := prime_natCast_of_mod_eight_five_or_seven hq h57
        obtain ⟨r, hr⟩ := hpq
        have hru : IsUnit r := by
          rcases hqp.irreducible.isUnit_or_isUnit hr with h1 | h2
          · exact absurd h1 hp.2.not_isUnit
          · exact h2
        have hgn_eq : gnorm p = gnorm (q : ZInt) := by
          have := congrArg gnorm hr
          rw [gnorm_mul, gnorm_unit hru, mul_one] at this
          exact this.symm
        rw [hqeq, gnorm_natCast] at hgn_eq
        have hqge2 : 2 ≤ q := hq.two_le
        nlinarith
      have hq8 : 8 * (q / 8) + Nat.mod q 8 = q := Nat.div_add_mod q 8
      have hr8 : Nat.mod q 8 < 8 := Nat.mod_lt q (by norm_num)
      have hq2_div : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
      omega
  · right; right
    have hp_eq : p = (q : ZInt) := by
      obtain ⟨r, hr⟩ := hpq
      have hgn_r : gnorm r = 1 := by
        have h1 := congrArg gnorm hr
        rw [gnorm_natCast, gnorm_mul, hqsq] at h1
        have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
        nlinarith
      have hru : IsUnit r := (isUnit_iff_gnorm_eq_one r).2 hgn_r
      rcases hru with ⟨u, rfl⟩
      exact primary_unique hp.1 (isPrimary_natCast hq.pos) ⟨u, hr.symm⟩
    refine ⟨q, hq, ?_, hp_eq⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2fac : ((2 : ℕ) : ZInt) = -gSqrtNeg2 * gSqrtNeg2 := by
        apply Zsqrtd.ext <;> simp [gSqrtNeg2]
      have hqp : Prime ((2 : ℕ) : ZInt) := hp_eq ▸ hp.2
      rcases hqp.irreducible.isUnit_or_isUnit h2fac with hu | hu
      · have h1 := gnorm_unit hu
        rw [gnorm_neg, gnorm_gSqrtNeg2] at h1; norm_num at h1
      · have h1 := gnorm_unit hu
        rw [gnorm_gSqrtNeg2] at h1; norm_num at h1
    have hnot13 : ¬ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) := by
      intro h13
      obtain ⟨z, hz⟩ := exists_gnorm_eq_of_mod_eight_one_or_three hq h13
      have hmul : z * star z = (q : ZInt) := by rw [mul_star_eq_gnorm, hz]
      have hqp : Prime (q : ZInt) := hp_eq ▸ hp.2
      rcases hqp.irreducible.isUnit_or_isUnit hmul.symm with hu | hu
      · have := gnorm_unit hu; have := hq.two_le; omega
      · have := gnorm_unit hu; rw [gnorm_star] at this; have := hq.two_le; omega
    have hodd : Nat.mod q 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h1
      · exact absurd h2 hq2
      · exact h1
    have hq8 : 8 * (q / 8) + Nat.mod q 8 = q := Nat.div_add_mod q 8
    have hr8 : Nat.mod q 8 < 8 := Nat.mod_lt q (by norm_num)
    have hq2_div : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
    omega

/-- For every rational prime q = 1 or 3 mod 8, there are exactly 2 primary primes of norm q. -/
lemma card_primaryPrimes_with_gnorm_split {q : ℕ} (hq : Nat.Prime q)
    (hq13 : Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3) :
    ((gPrimaryPrimes q).filter (fun p => gnorm p = q)).card = 2 := by
  obtain ⟨z0, hz0_norm⟩ := exists_gnorm_eq_of_mod_eight_one_or_three hq hq13
  let p1 : ZInt := primary z0
  let p2 : ZInt := primary (star p1)
  have hp1_gn : gnorm p1 = q := by rw [gnorm_primary, hz0_norm]
  have hp2_gn : gnorm p2 = q := by rw [gnorm_primary, gnorm_star, hp1_gn]
  have hp1_pp : IsPrimaryPrime p1 :=
    ⟨isPrimary_primary ((gnorm_pos_iff _).1 (hz0_norm ▸ hq.pos)),
      prime_of_natPrime_gnorm (hp1_gn ▸ hq)⟩
  have hp2_pp : IsPrimaryPrime p2 :=
    ⟨isPrimary_primary ((gnorm_pos_iff _).1 (by rw [gnorm_star, hp1_gn]; exact hq.pos)),
      prime_of_natPrime_gnorm (hp2_gn ▸ hq)⟩
  have hp12_ne : p1 ≠ p2 := by
    intro heq
    have hass : Associated p1 (star p1) := by
      rw [associated_iff_primary_eq, primary_eq_self hp1_pp.1]
      exact heq
    rcases hass with ⟨u, hu⟩
    have hu_mem : (u : ZInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
    simp only [gUnits, mem_insert, mem_singleton] at hu_mem
    have hq_int : p1.re ^ 2 + 2 * p1.im ^ 2 = (q : ℤ) := by
      have := gnorm_eq_int p1; omega
    rcases hu_mem with h | h
    · rw [h, mul_one] at hu
      have him0 : p1.im = 0 := by
        have := congrArg Zsqrtd.im hu; simp at this; omega
      rw [him0] at hq_int
      have hsq : q = p1.re.natAbs ^ 2 := by
        have : (p1.re.natAbs : ℤ) ^ 2 = (q : ℤ) := by rw [Int.natAbs_sq]; linarith
        exact_mod_cast this.symm
      have h1 : p1.re.natAbs ∣ q := ⟨p1.re.natAbs, by simpa [sq] using hsq⟩
      rcases hq.eq_one_or_self_of_dvd _ h1 with ha1 | haself
      · rw [ha1] at hsq; norm_num at hsq; exact hq.ne_one hsq
      · rw [haself] at hsq; have := hq.two_le; nlinarith
    · rw [h] at hu
      have hre0 : p1.re = 0 := by
        have := congrArg Zsqrtd.re hu; simp at this; omega
      rw [hre0] at hq_int
      have h2dvd : 2 ∣ q := by
        refine ⟨p1.im.natAbs ^ 2, ?_⟩
        have : ((2 * p1.im.natAbs ^ 2 : ℕ) : ℤ) = (q : ℤ) := by
          push_cast; rw [sq_abs]; linarith
        exact_mod_cast this.symm
      rcases hq.eq_one_or_self_of_dvd 2 h2dvd with h21 | h2q
      · omega
      · subst h2q; rcases hq13 with h | h <;> exact absurd h (by decide)
  have hset : (gPrimaryPrimes q).filter (fun p => gnorm p = q) = {p1, p2} := by
    ext r
    simp only [mem_filter, mem_gPrimaryPrimes, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hrpp, _⟩, hrgn⟩
      have hmul_q : p1 * star p1 = (q : ZInt) := by
        rw [mul_star_eq_gnorm, hp1_gn]
      have hrdvd_q : r ∣ (q : ZInt) := ⟨star r, by rw [mul_star_eq_gnorm, hrgn]⟩
      rw [← hmul_q] at hrdvd_q
      rcases hrpp.2.dvd_or_dvd hrdvd_q with hd1 | hd2
      · left
        obtain ⟨k, hk⟩ := hd1
        have hku : IsUnit k := by
          rcases hp1_pp.2.irreducible.isUnit_or_isUnit hk with h1 | h2
          · exact absurd h1 hrpp.2.not_isUnit
          · exact h2
        rcases hku with ⟨u, rfl⟩
        exact primary_unique hrpp.1 hp1_pp.1 ⟨u, hk.symm⟩
      · right
        have hd2' : r ∣ p2 := (primary_associated (star p1)).dvd_iff_dvd_right.2 hd2
        obtain ⟨k, hk⟩ := hd2'
        have hku : IsUnit k := by
          rcases hp2_pp.2.irreducible.isUnit_or_isUnit hk with h1 | h2
          · exact absurd h1 hrpp.2.not_isUnit
          · exact h2
        rcases hku with ⟨u, rfl⟩
        exact primary_unique hrpp.1 hp2_pp.1 ⟨u, hk.symm⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨hp1_pp, hp1_gn.le⟩, hp1_gn⟩
      · exact ⟨⟨hp2_pp, hp2_gn.le⟩, hp2_gn⟩
  rw [hset, Finset.card_pair hp12_ne]

/-- Exact reduction of any norm-only sum over primary primes of Z[sqrt(-2)] to rational primes mod 8. -/
lemma sum_gPrimaryPrimes_of_gnorm {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ℕ → M) :
    ∑ p ∈ gPrimaryPrimes X, f (gnorm p) =
      (if 2 ≤ X then f 2 else 0) +
      2 • (∑ q ∈ (Finset.range (X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3)), f q) +
      ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)), f (q ^ 2) := by
  let S2 := (gPrimaryPrimes X).filter (fun p => p = gSqrtNeg2)
  let S1 := (gPrimaryPrimes X).filter
    (fun p => Nat.Prime (gnorm p) ∧ (Nat.mod (gnorm p) 8 = 1 ∨ Nat.mod (gnorm p) 8 = 3))
  let S3 := (gPrimaryPrimes X).filter
    (fun p => ∃ q : ℕ, Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7) ∧ p = (q : ZInt))
  have hpart : gPrimaryPrimes X = S2 ∪ S1 ∪ S3 := by
    ext p
    simp only [S2, S1, S3, mem_union, mem_filter]
    constructor
    · intro hp
      rcases primaryPrime_dichotomy (mem_gPrimaryPrimes.1 hp).1 with h2 | h1 | h3
      · left; left; exact ⟨hp, h2⟩
      · left; right; exact ⟨hp, h1⟩
      · right; exact ⟨hp, h3⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd21 : Disjoint S2 S1 := by
    rw [Finset.disjoint_left]
    intro p h2 h1
    have hp2 : p = gSqrtNeg2 := (mem_filter.1 h2).2
    have hm13 := (mem_filter.1 h1).2.2
    rw [hp2, gnorm_gSqrtNeg2] at hm13
    rcases hm13 with h | h <;> exact absurd h (by decide)
  have hd21_3 : Disjoint (S2 ∪ S1) S3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rcases (mem_filter.1 h3).2 with ⟨q, hq, _, rfl⟩
    have hgn : gnorm (q : ZInt) = q ^ 2 := gnorm_natCast q
    rcases mem_union.1 h12 with h2 | h1
    · have hp2 : (q : ZInt) = gSqrtNeg2 := (mem_filter.1 h2).2
      have := congrArg Zsqrtd.im hp2
      simp [gSqrtNeg2] at this
    · have hnp : Nat.Prime (gnorm (q : ZInt)) := (mem_filter.1 h1).2.1
      rw [hgn] at hnp
      have hdvd : q ∣ q ^ 2 := dvd_pow_self q (by norm_num)
      rcases hnp.eq_one_or_self_of_dvd q hdvd with hq1 | hqsq
      · exact hq.ne_one hq1
      · have := hq.two_le; nlinarith
  rw [hpart, Finset.sum_union hd21_3, Finset.sum_union hd21]
  have hS2_val : ∑ p ∈ S2, f (gnorm p) = if 2 ≤ X then f 2 else 0 := by
    by_cases h2 : 2 ≤ X
    · have hS2 : S2 = {gSqrtNeg2} := by
        ext p
        simp only [S2, mem_filter, mem_gPrimaryPrimes, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨⟨isPrimaryPrime_gSqrtNeg2, gnorm_gSqrtNeg2 ▸ h2⟩, rfl⟩
      rw [hS2, Finset.sum_singleton, gnorm_gSqrtNeg2]
      simp [h2]
    · have hS2 : S2 = ∅ := by
        ext p
        simp only [S2, mem_filter, mem_gPrimaryPrimes, notMem_empty, iff_false]
        rintro ⟨⟨_, hle⟩, rfl⟩
        rw [gnorm_gSqrtNeg2] at hle
        exact h2 hle
      rw [hS2, Finset.sum_empty]
      simp [h2]
  have hS1_val : ∑ p ∈ S1, f (gnorm p) =
      2 • ∑ q ∈ (Finset.range (X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3)), f q := by
    let Q1 := (Finset.range (X + 1)).filter
      (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 1 ∨ Nat.mod q 8 = 3))
    have hfiber : ∑ p ∈ S1, f (gnorm p) =
        ∑ q ∈ Q1, ∑ p ∈ S1.filter (fun p => gnorm p = q), f (gnorm p) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) (fun p => f (gnorm p))
      have h1 := mem_filter.1 hp
      have hle := (mem_gPrimaryPrimes.1 h1.1).2
      exact mem_filter.2 ⟨mem_range.2 (by omega), h1.2⟩
    rw [hfiber, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := mem_filter.1 hq
    have hqle : q ≤ X := Nat.lt_succ_iff.1 (mem_range.1 hq'.1)
    have hfilt_eq : S1.filter (fun p => gnorm p = q) =
        (gPrimaryPrimes q).filter (fun p => gnorm p = q) := by
      ext p
      simp only [S1, mem_filter, mem_gPrimaryPrimes]
      constructor
      · rintro ⟨⟨⟨hpp, _⟩, _⟩, rfl⟩
        exact ⟨⟨hpp, le_rfl⟩, rfl⟩
      · rintro ⟨⟨hpp, _⟩, rfl⟩
        exact ⟨⟨⟨hpp, hqle⟩, hq'.2⟩, rfl⟩
    rw [hfilt_eq]
    have hconst : ∑ p ∈ (gPrimaryPrimes q).filter (fun p => gnorm p = q), f (gnorm p) =
        ∑ _p ∈ (gPrimaryPrimes q).filter (fun p => gnorm p = q), f q :=
      Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
    rw [hconst, Finset.sum_const, card_primaryPrimes_with_gnorm_split hq'.2.1 hq'.2.2]
  have hS3_val : ∑ p ∈ S3, f (gnorm p) =
      ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter
        (fun q => Nat.Prime q ∧ (Nat.mod q 8 = 5 ∨ Nat.mod q 8 = 7)), f (q ^ 2) := by
    symm
    refine Finset.sum_nbij (fun q => (q : ZInt)) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := mem_filter.1 hq
      have hqle : q ≤ Nat.sqrt X := Nat.lt_succ_iff.1 (mem_range.1 hq'.1)
      have hqsq : q ^ 2 ≤ X := by simpa [sq] using Nat.le_sqrt.1 hqle
      have hqp : Prime (q : ZInt) := prime_natCast_of_mod_eight_five_or_seven hq'.2.1 hq'.2.2
      refine mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨⟨isPrimary_natCast hq'.2.1.pos, hqp⟩, ?_⟩,
        ⟨q, hq'.2.1, hq'.2.2, rfl⟩⟩
      rwa [gnorm_natCast]
    · intro q1 _ q2 _ heq
      have hre := congrArg Zsqrtd.re heq
      simpa using hre
    · intro p hp
      rw [Finset.mem_coe] at hp
      have hp' := mem_filter.1 hp
      rcases hp'.2 with ⟨q, hqp, hqm, rfl⟩
      have hle : q ^ 2 ≤ X := by simpa [gnorm_natCast] using (mem_gPrimaryPrimes.1 hp'.1).2
      have hqle : q ≤ Nat.sqrt X := Nat.le_sqrt.2 (by simpa [sq] using hle)
      exact ⟨q, Finset.mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), hqp, hqm⟩), rfl⟩
    · intro q _; rw [gnorm_natCast]
  rw [hS2_val, hS1_val, hS3_val]

/-! ### Part 5: Complex embedding, shifted-disk lattice counting, and harmonic/divisor bounds -/

/-- Ring homomorphism embedding Z[sqrt(-2)] into C via a + b*sqrt(-2) |-> a + b*sqrt(2)*I. -/
def toC : ZInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq]; exact_mod_cast Real.mul_self_sqrt (by norm_num)
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring_nf
    rw [Complex.I_sq, hs2]
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring

lemma toC_re (z : ZInt) : (toC z).re = (z.re : ℝ) := by
  simp [toC]

lemma toC_im (z : ZInt) : (toC z).im = (z.im : ℝ) * Real.sqrt 2 := by
  simp [toC]

lemma toC_normSq (z : ZInt) : Complex.normSq (toC z) = (gnorm z : ℝ) := by
  rw [Complex.normSq_apply, toC_re, toC_im, gnorm_eq_real]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma norm_toC_eq_sqrt_gnorm (z : ZInt) : ‖toC z‖ = Real.sqrt (gnorm z : ℝ) := by
  rw [← toC_normSq, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

lemma toC_ne_zero_iff (z : ZInt) : toC z ≠ 0 ↔ z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toC_eq_sqrt_gnorm, Real.sqrt_ne_zero (Nat.cast_nonneg _),
    Nat.cast_ne_zero, ne_eq, gnorm_eq_zero_iff]

/-- All elements of Z[sqrt(-2)] inside the closed disk of radius R around c in C. -/
def gShiftBall (c : ℂ) (R : ℝ) : Finset ZInt :=
  let xmin : ℤ := Int.floor (c.re - R)
  let xmax : ℤ := Int.ceil (c.re + R)
  let ymin : ℤ := Int.floor ((c.im - R) / Real.sqrt 2)
  let ymax : ℤ := Int.ceil ((c.im + R) / Real.sqrt 2)
  ((Finset.Icc xmin xmax) ×ˢ (Finset.Icc ymin ymax)).image
    (fun ab => (⟨ab.1, ab.2⟩ : ZInt))
    |>.filter (fun z => ‖toC z - c‖ ≤ R)

lemma mem_gShiftBall {c : ℂ} {R : ℝ} {z : ZInt} :
    z ∈ gShiftBall c R ↔ ‖toC z - c‖ ≤ R := by
  unfold gShiftBall
  simp only [mem_filter, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · exact fun h => h.2
  · intro hle
    have hre_abs : |(z.re : ℝ) - c.re| ≤ R := by
      have h1 : |(toC z - c).re| ≤ ‖toC z - c‖ := Complex.abs_re_le_norm _
      have h2 : (toC z - c).re = (z.re : ℝ) - c.re := by simp [toC_re]
      rw [h2] at h1; exact le_trans h1 hle
    have him_abs : |(z.im : ℝ) * Real.sqrt 2 - c.im| ≤ R := by
      have h1 : |(toC z - c).im| ≤ ‖toC z - c‖ := Complex.abs_im_le_norm _
      have h2 : (toC z - c).im = (z.im : ℝ) * Real.sqrt 2 - c.im := by simp [toC_im]
      rw [h2] at h1; exact le_trans h1 hle
    rcases abs_le.1 hre_abs with ⟨hre1, hre2⟩
    rcases abs_le.1 him_abs with ⟨him1, him2⟩
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨⟨z.re, z.im, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Zsqrtd.ext rfl rfl⟩, hle⟩
    · exact Int.floor_le_iff.2 (by linarith)
    · exact Int.le_ceil_iff.2 (by linarith)
    · have h1 : (c.im - R) / Real.sqrt 2 ≤ (z.im : ℝ) := (div_le_iff₀ hs2).2 (by linarith)
      exact Int.floor_le_iff.2 (by linarith only [h1])
    · have h2 : (z.im : ℝ) ≤ (c.im + R) / Real.sqrt 2 := (le_div_iff₀ hs2).2 (by linarith)
      exact Int.le_ceil_iff.2 (by linarith only [h2])

/-- Fundamental half-open rectangle [a, a+1) x [b*sqrt 2, (b+1)*sqrt 2) attached to z = a + b*sqrt(-2). -/
def gUnitSquare (z : ZInt) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ
      Set.Ico ((z.im : ℝ) * Real.sqrt 2) (((z.im : ℝ) + 1) * Real.sqrt 2))

lemma gUnitSquare_measurableSet (z : ZInt) : MeasurableSet (gUnitSquare z) := by
  unfold gUnitSquare
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

lemma volume_gUnitSquare (z : ZInt) : MeasureTheory.volume (gUnitSquare z) = ENNReal.ofReal (Real.sqrt 2) := by
  unfold gUnitSquare
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have h1 : ((z.re : ℝ) + 1) - (z.re : ℝ) = 1 := by ring
  have h2 : (((z.im : ℝ) + 1) * Real.sqrt 2) - ((z.im : ℝ) * Real.sqrt 2) = Real.sqrt 2 := by ring
  rw [h1, h2, ENNReal.ofReal_one, one_mul]

lemma gUnitSquare_pairwiseDisjoint :
    Set.PairwiseDisjoint (Set.univ : Set ZInt) gUnitSquare := by
  intro z1 _ z2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro w hw1 hw2
  simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ico] at hw1 hw2
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hre : z1.re = z2.re := by
    have h1' : z1.re < z2.re + 1 := by
      exact_mod_cast (by push_cast; linarith [hw1.1.1, hw2.1.2] : (z1.re : ℝ) < ((z2.re + 1 : ℤ) : ℝ))
    have h2' : z2.re < z1.re + 1 := by
      exact_mod_cast (by push_cast; linarith [hw2.1.1, hw1.1.2] : (z2.re : ℝ) < ((z1.re + 1 : ℤ) : ℝ))
    omega
  have him : z1.im = z2.im := by
    have h1' : (z1.im : ℝ) < (z2.im : ℝ) + 1 := by nlinarith [hw1.2.1, hw2.2.2, hs2]
    have h2' : (z2.im : ℝ) < (z1.im : ℝ) + 1 := by nlinarith [hw2.2.1, hw1.2.2, hs2]
    have h1'' : z1.im < z2.im + 1 := by exact_mod_cast (by push_cast; exact h1' : (z1.im : ℝ) < ((z2.im + 1 : ℤ) : ℝ))
    have h2'' : z2.im < z1.im + 1 := by exact_mod_cast (by push_cast; exact h2' : (z2.im : ℝ) < ((z1.im + 1 : ℤ) : ℝ))
    omega
  exact hne (Zsqrtd.ext hre him)

lemma norm_sub_le_sqrt_three_of_mem_gUnitSquare {z : ZInt} {w : ℂ}
    (hw : w ∈ gUnitSquare z) : ‖w - toC z‖ ≤ Real.sqrt 3 := by
  simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ico] at hw
  have hre : (w - toC z).re = w.re - (z.re : ℝ) := by simp [toC_re]
  have him : (w - toC z).im = w.im - (z.im : ℝ) * Real.sqrt 2 := by simp [toC_im]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hnsq : Complex.normSq (w - toC z) ≤ 3 := by
    rw [Complex.normSq_apply, hre, him]
    have hre0 : 0 ≤ w.re - (z.re : ℝ) := by linarith [hw.1.1]
    have hre1 : w.re - (z.re : ℝ) ≤ 1 := by linarith [hw.1.2]
    have him0 : 0 ≤ w.im - (z.im : ℝ) * Real.sqrt 2 := by linarith [hw.2.1]
    have him1 : w.im - (z.im : ℝ) * Real.sqrt 2 ≤ Real.sqrt 2 := by linarith [hw.2.2]
    nlinarith [sq_nonneg (w.re - (z.re : ℝ)), sq_nonneg (w.im - (z.im : ℝ) * Real.sqrt 2)]
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  exact Real.sqrt_le_sqrt hnsq

/-- Gauss-ellipse lattice point count in any shifted disk of radius R >= 0. -/
lemma shifted_disk_card (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    |((gShiftBall c R).card : ℝ) - (Real.pi / Real.sqrt 2) * R ^ 2| ≤ 10 * R + 29 := by
  let S := gShiftBall c R
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2_gt : (141 : ℝ) / 100 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt : Real.sqrt 3 < (174 : ℝ) / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  have hvol_union : MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z) =
      (S.card : ENNReal) * ENNReal.ofReal (Real.sqrt 2) := by
    rw [MeasureTheory.measure_biUnion_finset]
    · simp [volume_gUnitSquare]
    · intro x _ y _ hxy
      exact gUnitSquare_pairwiseDisjoint (Set.mem_univ x) (Set.mem_univ y) hxy
    · intro x _
      exact gUnitSquare_measurableSet x
  have hupper_set : (⋃ z ∈ S, gUnitSquare z) ⊆ Metric.closedBall c (R + Real.sqrt 3) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨z, hz, hwz⟩ := hw
    have hzR : ‖toC z - c‖ ≤ R := mem_gShiftBall.1 hz
    have hwd : ‖w - toC z‖ ≤ Real.sqrt 3 := norm_sub_le_sqrt_three_of_mem_gUnitSquare hwz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - toC z) + (toC z - c)‖ := by ring_nf
      _ ≤ ‖w - toC z‖ + ‖toC z - c‖ := norm_add_le _ _
      _ ≤ Real.sqrt 3 + R := add_le_add hwd hzR
      _ = R + Real.sqrt 3 := add_comm _ _
  have hupper_enn : (S.card : ENNReal) * ENNReal.ofReal (Real.sqrt 2) ≤
      ENNReal.ofReal (Real.pi * (R + Real.sqrt 3) ^ 2) := by
    rw [← hvol_union]
    calc MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z)
        ≤ MeasureTheory.volume (Metric.closedBall c (R + Real.sqrt 3)) :=
          MeasureTheory.measure_mono hupper_set
      _ = ENNReal.ofReal (R + Real.sqrt 3) ^ 2 * NNReal.pi := Complex.volume_closedBall c _
      _ = ENNReal.ofReal (Real.pi * (R + Real.sqrt 3) ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hupper_mul : (S.card : ℝ) * Real.sqrt 2 ≤ Real.pi * (R + Real.sqrt 3) ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hs2_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hupper : (S.card : ℝ) ≤ (Real.pi / Real.sqrt 2) * (R + Real.sqrt 3) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs2_pos]
    exact hupper_mul
  by_cases hRsmall : R < Real.sqrt 3
  · have hS_le : (S.card : ℝ) ≤ 29 := by
      have h1 : (R + Real.sqrt 3) ^ 2 ≤ (35 / 10 : ℝ) ^ 2 := by nlinarith
      have h2 : Real.pi * (R + Real.sqrt 3) ^ 2 ≤ 29 * Real.sqrt 2 := by nlinarith
      nlinarith
    have hpiR_le : (Real.pi / Real.sqrt 2) * R ^ 2 ≤ 29 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs2_pos]
      have h1 : R ^ 2 ≤ 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      nlinarith
    have hS_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hpiR_nn : 0 ≤ (Real.pi / Real.sqrt 2) * R ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · push Not at hRsmall
    have hlower_set : Metric.closedBall c (R - Real.sqrt 3) ⊆ ⋃ z ∈ S, gUnitSquare z := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      let z : ZInt := ⟨Int.floor w.re, Int.floor (w.im / Real.sqrt 2)⟩
      have hwz : w ∈ gUnitSquare z := by
        simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
          Set.mem_prod, Set.mem_Ico, z]
        refine ⟨⟨Int.floor_le w.re, Int.lt_floor_add_one w.re⟩, ?_, ?_⟩
        · exact (le_div_iff₀ hs2_pos).1 (Int.floor_le (w.im / Real.sqrt 2))
        · exact (div_lt_iff₀ hs2_pos).1 (Int.lt_floor_add_one (w.im / Real.sqrt 2))
      have hwd : ‖toC z - w‖ ≤ Real.sqrt 3 := by
        rw [norm_sub_rev]
        exact norm_sub_le_sqrt_three_of_mem_gUnitSquare hwz
      have hzS : z ∈ S := by
        rw [mem_gShiftBall]
        calc ‖toC z - c‖ = ‖(toC z - w) + (w - c)‖ := by ring_nf
          _ ≤ ‖toC z - w‖ + ‖w - c‖ := norm_add_le _ _
          _ ≤ Real.sqrt 3 + (R - Real.sqrt 3) := add_le_add hwd hw
          _ = R := by ring
      exact Set.mem_biUnion hzS hwz
    have hlower_enn : ENNReal.ofReal (Real.pi * (R - Real.sqrt 3) ^ 2) ≤
        (S.card : ENNReal) * ENNReal.ofReal (Real.sqrt 2) := by
      rw [← hvol_union]
      calc ENNReal.ofReal (Real.pi * (R - Real.sqrt 3) ^ 2)
          = ENNReal.ofReal (R - Real.sqrt 3) ^ 2 * NNReal.pi := by
            rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal,
              NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        _ = MeasureTheory.volume (Metric.closedBall c (R - Real.sqrt 3)) :=
            (Complex.volume_closedBall c _).symm
        _ ≤ MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z) :=
            MeasureTheory.measure_mono hlower_set
    have hlower_mul : Real.pi * (R - Real.sqrt 3) ^ 2 ≤ (S.card : ℝ) * Real.sqrt 2 := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) ENNReal.ofReal_ne_top) hlower_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hs2_pos.le,
        ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2pis : 2 * Real.pi * Real.sqrt 3 ≤ 10 * Real.sqrt 2 := by nlinarith
    have h3pi : 3 * Real.pi ≤ 29 * Real.sqrt 2 := by nlinarith
    have hup_exp : Real.pi * (R + Real.sqrt 3) ^ 2 - Real.pi * R ^ 2 =
        (2 * Real.pi * Real.sqrt 3) * R + 3 * Real.pi := by
      have : (R + Real.sqrt 3) ^ 2 = R ^ 2 + 2 * Real.sqrt 3 * R + Real.sqrt 3 ^ 2 := by ring
      rw [this, hsq3]; ring
    have hlo_exp : Real.pi * R ^ 2 - Real.pi * (R - Real.sqrt 3) ^ 2 =
        (2 * Real.pi * Real.sqrt 3) * R - 3 * Real.pi := by
      have : (R - Real.sqrt 3) ^ 2 = R ^ 2 - 2 * Real.sqrt 3 * R + Real.sqrt 3 ^ 2 := by ring
      rw [this, hsq3]; ring
    rw [abs_le]
    constructor
    · have : -(10 * R + 29) * Real.sqrt 2 ≤ ((S.card : ℝ) - (Real.pi / Real.sqrt 2) * R ^ 2) * Real.sqrt 2 := by
        have hmul : ((S.card : ℝ) - (Real.pi / Real.sqrt 2) * R ^ 2) * Real.sqrt 2 =
            (S.card : ℝ) * Real.sqrt 2 - Real.pi * R ^ 2 := by field_simp [hs2_pos.ne']
        rw [hmul]; nlinarith
      nlinarith
    · have : ((S.card : ℝ) - (Real.pi / Real.sqrt 2) * R ^ 2) * Real.sqrt 2 ≤ (10 * R + 29) * Real.sqrt 2 := by
        have hmul : ((S.card : ℝ) - (Real.pi / Real.sqrt 2) * R ^ 2) * Real.sqrt 2 =
            (S.card : ℝ) * Real.sqrt 2 - Real.pi * R ^ 2 := by field_simp [hs2_pos.ne']
        rw [hmul]; nlinarith
      nlinarith

/-- Congruence lattice counting in a disk: #{z in gBall X : d | z - a}. -/
lemma congruence_disk_card (X : ℕ) {d : ZInt} (hd : d ≠ 0) (a : ZInt) :
    |(((gBall X).filter (fun z => d ∣ z - a)).card : ℝ) -
      (Real.pi / Real.sqrt 2) * (X : ℝ) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29 := by
  let c : ℂ := -(toC a) / (toC d)
  let R : ℝ := Real.sqrt ((X : ℝ) / (gnorm d : ℝ))
  have hd_c : toC d ≠ 0 := (toC_ne_zero_iff d).2 hd
  have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
  have hcard_eq : ((gBall X).filter (fun z => d ∣ z - a)).card = (gShiftBall c R).card := by
    symm
    refine Finset.card_bij (fun q _ => a + d * q) ?_ ?_ ?_
    · intro q hq
      rw [mem_gShiftBall] at hq
      have hnorm_d : ‖toC d‖ = Real.sqrt (gnorm d : ℝ) := norm_toC_eq_sqrt_gnorm d
      have hmul : ‖toC (a + d * q)‖ = ‖toC d‖ * ‖toC q - c‖ := by
        have heq : toC (a + d * q) = toC d * (toC q - c) := by
          simp only [c, map_add, map_mul]
          field_simp [hd_c]; ring
        rw [heq, norm_mul]
      have hle_sqrt : Real.sqrt (gnorm (a + d * q) : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← norm_toC_eq_sqrt_gnorm, hmul, hnorm_d]
        calc Real.sqrt (gnorm d : ℝ) * ‖toC q - c‖
            ≤ Real.sqrt (gnorm d : ℝ) * R := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)
          _ = Real.sqrt ((gnorm d : ℝ) * ((X : ℝ) / (gnorm d : ℝ))) := by
              rw [← Real.sqrt_mul hgn_pos.le]
          _ = Real.sqrt (X : ℝ) := by field_simp [hgn_pos.ne']
      have hgn_le : gnorm (a + d * q) ≤ X := by
        have h1 : (gnorm (a + d * q) : ℝ) ≤ (X : ℝ) :=
          (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg X)).1 hle_sqrt
        exact_mod_cast h1
      exact mem_filter.2 ⟨mem_gBall.2 hgn_le, ⟨q, by ring⟩⟩
    · intro q1 _ q2 _ heq
      have h1 : d * q1 = d * q2 := by
        have := congrArg (fun w => w - a) heq
        simpa using this
      exact mul_left_cancel₀ hd h1
    · intro z hz
      rcases mem_filter.1 hz with ⟨hball, q, hq⟩
      have hz_eq : z = a + d * q := by
        have := congrArg (fun w => w + a) hq
        simpa [sub_add_cancel, add_comm] using this
      refine ⟨q, ?_, hz_eq.symm⟩
      rw [mem_gShiftBall]
      have hgn_le : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast mem_gBall.1 hball
      have hnorm_z : ‖toC z‖ ≤ Real.sqrt (X : ℝ) := by
        rw [norm_toC_eq_sqrt_gnorm]; exact Real.sqrt_le_sqrt hgn_le
      have hnorm_d : ‖toC d‖ = Real.sqrt (gnorm d : ℝ) := norm_toC_eq_sqrt_gnorm d
      have heq : toC q - c = toC z / toC d := by
        rw [hz_eq]
        simp only [c, map_add, map_mul]
        field_simp [hd_c]; ring
      dsimp only [R]
      rw [heq, norm_div, hnorm_d, Real.sqrt_div (Nat.cast_nonneg X)]
      exact div_le_div_of_nonneg_right hnorm_z (Real.sqrt_nonneg _)
  rw [hcard_eq]
  have hsqR : R ^ 2 = (X : ℝ) / (gnorm d : ℝ) := Real.sq_sqrt (by positivity)
  have hsd := shifted_disk_card c (Real.sqrt_nonneg ((X : ℝ) / (gnorm d : ℝ)))
  simpa only [R, hsqR, mul_div_assoc] using hsd

lemma gBall_card_approx (X : ℕ) :
    |((gBall X).card : ℝ) - (Real.pi / Real.sqrt 2) * (X : ℝ)| ≤ 10 * Real.sqrt (X : ℝ) + 29 := by
  have h := congruence_disk_card X (d := 1) one_ne_zero 0
  have hfilt : (gBall X).filter (fun z => (1 : ZInt) ∣ z - 0) = gBall X := by
    ext z; simp
  simpa [hfilt, gnorm_one] using h

lemma card_gBall_eq_succ_card_gBallPos (X : ℕ) :
    (gBall X).card = (gBallPos X).card + 1 := by
  have h0 : (0 : ZInt) ∈ gBall X := mem_gBall.2 (by simp [gnorm_zero])
  have hpos : gBallPos X = (gBall X).erase 0 := by
    ext z; simp [gBallPos, mem_erase, and_comm]
  rw [hpos, Finset.card_erase_of_mem h0]
  have h1 : 1 ≤ (gBall X).card := Finset.card_pos.2 ⟨0, h0⟩
  omega

lemma gPrimaryBall_card_approx (X : ℕ) :
    |((gPrimaryBall X).card : ℝ) - (Real.pi / (2 * Real.sqrt 2)) * (X : ℝ)| ≤
      5 * Real.sqrt (X : ℝ) + 15 := by
  have hball := gBall_card_approx X
  have hrel : ((gBall X).card : ℝ) = 2 * ((gPrimaryBall X).card : ℝ) + 1 := by
    have h1 := card_gBall_eq_succ_card_gBallPos X
    have h2 := card_gBallPos X
    exact_mod_cast (by omega : (gBall X).card = 2 * (gPrimaryBall X).card + 1)
  rw [hrel] at hball
  rw [abs_le] at hball ⊢
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.pi / (2 * Real.sqrt 2) * (X : ℝ) * 2 = (Real.pi / Real.sqrt 2) * (X : ℝ) := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hs]
  constructor <;> linarith

lemma card_gPrimaryBall_le_linear (X : ℕ) :
    ((gPrimaryBall X).card : ℝ) ≤ 7 * (X : ℝ) + 20 := by
  have h := gPrimaryBall_card_approx X
  rw [abs_le] at h
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpi : Real.pi / (2 * Real.sqrt 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_lt_four; nlinarith
  have hnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) + 1 := by
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (X : ℝ)]
  nlinarith

lemma card_gPrimaryBall_le_twenty {X : ℕ} (hX : 1 ≤ X) :
    ((gPrimaryBall X).card : ℝ) ≤ 20 * (X : ℝ) := by
  by_cases hX1 : X = 1
  · subst hX1
    have hsub : gPrimaryBall 1 ⊆ {1} := by
      intro z hz
      rw [mem_gPrimaryBall] at hz
      have hgn1 : gnorm z = 1 := by
        have hpos : 0 < gnorm z := (gnorm_pos_iff z).2 (isPrimary_ne_zero hz.1)
        omega
      have hu : IsUnit z := (isUnit_iff_gnorm_eq_one z).2 hgn1
      have h1 : z = 1 := primary_unique hz.1 isPrimary_one (associated_one_iff_isUnit.2 hu)
      simp [h1]
    have hcard : (gPrimaryBall 1).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hcast : ((gPrimaryBall 1).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    simp only [Nat.cast_one]; linarith
  · have h := card_gPrimaryBall_le_linear X
    have h2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
    linarith

/-- Harmonic sum of 1 / gnorm a over primary Gaussian integers of norm <= X. -/
lemma sum_inv_gnorm_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, (1 : ℝ) / (gnorm a : ℝ) ≤ 20 * (Real.log (X : ℝ) + 1) := by
  let S : ℕ → ℝ := fun n => ((gPrimaryBall n).card : ℝ)
  have hS0 : S 0 = 0 := by
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z
      simp only [mem_gPrimaryBall, notMem_empty, iff_false, not_and]
      intro hp hle
      have hpos : 0 < gnorm z := (gnorm_pos_iff z).2 (isPrimary_ne_zero hp)
      omega
    simp [S, hemp]
  have hfiber : ∑ a ∈ gPrimaryBall X, (1 : ℝ) / (gnorm a : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, (S n - S (n - 1)) / (n : ℝ) := by
    have hf : ∑ a ∈ gPrimaryBall X, (1 : ℝ) / (gnorm a : ℝ) =
        ∑ n ∈ Finset.Icc 1 X, ∑ a ∈ (gPrimaryBall X).filter (fun a => gnorm a = n),
          (1 : ℝ) / (gnorm a : ℝ) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun a ha => ?_) _
      rcases mem_gPrimaryBall.1 ha with ⟨hp, hle⟩
      exact mem_Icc.2 ⟨(gnorm_pos_iff a).2 (isPrimary_ne_zero hp), hle⟩
    rw [hf]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases mem_Icc.1 hn with ⟨hn1, hnX⟩
    have hconst : ∑ a ∈ (gPrimaryBall X).filter (fun a => gnorm a = n), (1 : ℝ) / (gnorm a : ℝ) =
        (((gPrimaryBall X).filter (fun a => gnorm a = n)).card : ℝ) / (n : ℝ) := by
      rw [Finset.sum_congr rfl (fun a ha => by rw [(mem_filter.1 ha).2]),
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    congr 1
    have hcard : ((gPrimaryBall X).filter (fun a => gnorm a = n)).card +
        (gPrimaryBall (n - 1)).card = (gPrimaryBall n).card := by
      have hunion : (gPrimaryBall X).filter (fun a => gnorm a = n) ∪ gPrimaryBall (n - 1) =
          gPrimaryBall n := by
        ext a
        simp only [mem_union, mem_filter, mem_gPrimaryBall]
        constructor
        · rintro (⟨⟨hp, _⟩, rfl⟩ | ⟨hp, hle⟩)
          · exact ⟨hp, le_rfl⟩
          · exact ⟨hp, by omega⟩
        · rintro ⟨hp, hle⟩
          by_cases hlt : gnorm a ≤ n - 1
          · right; exact ⟨hp, hlt⟩
          · left; exact ⟨⟨hp, by omega⟩, by omega⟩
      have hdisj : Disjoint ((gPrimaryBall X).filter (fun a => gnorm a = n)) (gPrimaryBall (n - 1)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have h1 := (mem_filter.1 ha1).2
        have h2 := (mem_gPrimaryBall.1 ha2).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcast : (((gPrimaryBall X).filter (fun a => gnorm a = n)).card : ℝ) + S (n - 1) = S n := by
      dsimp only [S]
      exact_mod_cast hcard
    linarith
  rw [hfiber]
  -- Abel summation by induction on X >= 1
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (S n - S (n - 1)) / (n : ℝ) =
      S N / (N : ℝ) + ∑ n ∈ Finset.Icc 1 (N - 1), S n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp [hS0]
      · have hk1 : 1 ≤ k := by omega
        have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
        have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
        rw [hIcc1, Finset.sum_insert hnot1, ih hk1]
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, hIcc2, Finset.sum_insert hnot2]
        push_cast
        ring
  rw [habel X hX]
  have h1 : S X / (X : ℝ) ≤ 20 := by
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    rw [div_le_iff₀ hXpos]
    exact card_gPrimaryBall_le_twenty hX
  have h2 : ∑ n ∈ Finset.Icc 1 (X - 1), S n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
      20 * Real.log (X : ℝ) := by
    have hstep : ∑ n ∈ Finset.Icc 1 (X - 1), S n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        ∑ n ∈ Finset.Icc 1 (X - 1), 20 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hSn : S n ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn1
      have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le hnpos (by linarith)
        linarith
      have hlog : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        rw [← Real.log_div (by positivity) hnpos.ne']
        have hinv : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hneg : Real.log (((n : ℝ) + 1) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [← Real.log_inv, inv_div]
        have halg : -((n : ℝ) / ((n : ℝ) + 1) - 1) = 1 / ((n : ℝ) + 1) := by
          field_simp; ring
        linarith
      calc S n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
          ≤ (20 * (n : ℝ)) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hSn hdiff_nn
        _ = 20 * (1 / ((n : ℝ) + 1)) := by field_simp; ring
        _ ≤ 20 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by norm_num)
    have hteles : ∑ n ∈ Finset.Icc 1 (X - 1), (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) =
        Real.log (X : ℝ) := by
      clear hstep h1 hfiber habel
      induction X with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hk1 : 1 ≤ k := by omega
          have hsub : k + 1 - 1 = k := by omega
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext m; simp only [mem_Icc, mem_insert]; omega
          have hnot : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
          rw [hsub, hIcc, Finset.sum_insert hnot, ih hk1]
          push_cast
          ring
    calc ∑ n ∈ Finset.Icc 1 (X - 1), S n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
        ≤ ∑ n ∈ Finset.Icc 1 (X - 1), 20 * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := hstep
      _ = 20 * ∑ n ∈ Finset.Icc 1 (X - 1), (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          rw [Finset.mul_sum]
      _ = 20 * Real.log (X : ℝ) := by rw [hteles]
  linarith

/-- General divisor-splitting upper bound over gPrimaryBall X. -/
lemma sum_gPrimaryBall_divisors_le (X : ℕ) (f g : ZInt → ℝ)
    (hf : ∀ a ∈ gPrimaryBall X, 0 ≤ f a) (hg : ∀ a ∈ gPrimaryBall X, 0 ≤ g a) :
    ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a, f d * g (primary (a / d)) ≤
      (∑ d ∈ gPrimaryBall X, f d) * (∑ e ∈ gPrimaryBall X, g e) := by
  let P := (gPrimaryBall X).sigma (fun a => gDivisors a)
  let φ : (Σ _ : ZInt, ZInt) → ZInt × ZInt :=
    fun x => (x.2, primary (x.1 / x.2))
  have hsig : ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a, f d * g (primary (a / d)) =
      ∑ x ∈ P, f (φ x).1 * g (φ x).2 :=
    (Finset.sum_sigma (gPrimaryBall X) (fun a => gDivisors a) (fun x => f (φ x).1 * g (φ x).2)).symm
  rw [hsig, Finset.sum_mul_sum, ← Finset.sum_product']
  have hsub : P.image φ ⊆ gPrimaryBall X ×ˢ gPrimaryBall X := by
    intro p hp
    rcases mem_image.1 hp with ⟨⟨a, d⟩, hxP, rfl⟩
    rcases Finset.mem_sigma.1 hxP with ⟨ha, hd⟩
    rcases mem_gPrimaryBall.1 ha with ⟨hpa, haX⟩
    rcases mem_gDivisors.1 hd with ⟨ha0, hpd, hda⟩
    have hcof := cofactor_mem_gDivisors hd
    rcases mem_gDivisors.1 hcof with ⟨_, hpe, hea⟩
    exact mem_product.2
      ⟨mem_gPrimaryBall.2 ⟨hpd, le_trans (gnorm_le_of_dvd ha0 hda) haX⟩,
       mem_gPrimaryBall.2 ⟨hpe, le_trans (gnorm_le_of_dvd ha0 hea) haX⟩⟩
  have hinj : Set.InjOn φ (P : Set (Σ _ : ZInt, ZInt)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have h1 : x.2 = y.2 := congrArg Prod.fst heq
    have h2 : primary (x.1 / x.2) = primary (y.1 / y.2) := congrArg Prod.snd heq
    have hax : x.1 = y.1 := by
      have hx1 : IsPrimary x.1 := (mem_gPrimaryBall.1 hx.1).1
      have hy1 : IsPrimary y.1 := (mem_gPrimaryBall.1 hy.1).1
      calc x.1 = primary x.1 := (primary_eq_self hx1).symm
        _ = primary (x.2 * primary (x.1 / x.2)) := (primary_mul_cofactor hx.2).symm
        _ = primary (y.2 * primary (y.1 / y.2)) := by rw [h2, h1]
        _ = primary y.1 := primary_mul_cofactor hy.2
        _ = y.1 := primary_eq_self hy1
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    dsimp only at h1 hax
    subst hax; subst h1; rfl
  have himg : ∑ p ∈ P.image φ, f p.1 * g p.2 = ∑ x ∈ P, f (φ x).1 * g (φ x).2 :=
    Finset.sum_image hinj
  rw [← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
  rcases mem_product.1 hp with ⟨hp1, hp2⟩
  exact mul_nonneg (hf p.1 hp1) (hg p.2 hp2)

/-- Divisor-weighted harmonic sum: sum_{a in gPrimaryBall X} gTau a / gnorm a. -/
lemma sum_gTau_div_gnorm_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) / (gnorm a : ℝ) ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 2 := by
  have h1 : ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) / (gnorm a : ℝ) =
      ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
        ((1 : ℝ) / (gnorm d : ℝ)) * ((1 : ℝ) / (gnorm (primary (a / d)) : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∑ d ∈ gDivisors a,
        ((1 : ℝ) / (gnorm d : ℝ)) * ((1 : ℝ) / (gnorm (primary (a / d)) : ℝ)) =
        ∑ _d ∈ gDivisors a, (1 : ℝ) / (gnorm a : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hgn : gnorm a = gnorm d * gnorm (primary (a / d)) := by
        rw [← gnorm_primary a, ← primary_mul_cofactor hd, gnorm_primary, gnorm_mul]
      rw [hgn, Nat.cast_mul, one_div_mul_one_div]
    rw [hinner]
    simp [gTau, div_eq_mul_inv]
  rw [h1]
  calc ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
        ((1 : ℝ) / (gnorm d : ℝ)) * ((1 : ℝ) / (gnorm (primary (a / d)) : ℝ))
      ≤ (∑ d ∈ gPrimaryBall X, (1 : ℝ) / (gnorm d : ℝ)) *
        (∑ e ∈ gPrimaryBall X, (1 : ℝ) / (gnorm e : ℝ)) :=
        sum_gPrimaryBall_divisors_le X (fun d => (1 : ℝ) / (gnorm d : ℝ))
          (fun e => (1 : ℝ) / (gnorm e : ℝ))
          (fun _ _ => by positivity) (fun _ _ => by positivity)
    _ = (∑ d ∈ gPrimaryBall X, (1 : ℝ) / (gnorm d : ℝ)) ^ 2 := (sq _).symm
    _ ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 2 := by
        have hsum := sum_inv_gnorm_le hX
        have hnn : 0 ≤ ∑ d ∈ gPrimaryBall X, (1 : ℝ) / (gnorm d : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact pow_le_pow_left₀ hnn hsum 2

/-- Squared divisor harmonic sum: sum_{a in gPrimaryBall X} gTau(a)^2 / gnorm a. -/
lemma sum_gTau_sq_div_gnorm_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ 2) / (gnorm a : ℝ) ≤
      (20 * (Real.log (X : ℝ) + 1)) ^ 4 := by
  have hle : ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ 2) / (gnorm a : ℝ) ≤
      ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
        ((gTau d : ℝ) / (gnorm d : ℝ)) * ((gTau (primary (a / d)) : ℝ) / (gnorm (primary (a / d)) : ℝ)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hsq : ((gTau a : ℝ) ^ 2) / (gnorm a : ℝ) =
        ∑ _d ∈ gDivisors a, (gTau a : ℝ) / (gnorm a : ℝ) := by
      simp [gTau, sq, mul_div_assoc]
    rw [hsq]
    refine Finset.sum_le_sum fun d hd => ?_
    have hgn : gnorm a = gnorm d * gnorm (primary (a / d)) := by
      rw [← gnorm_primary a, ← primary_mul_cofactor hd, gnorm_primary, gnorm_mul]
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hd).2.1
    have he0 : primary (a / d) ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hd)).2.1
    have htau : gTau a ≤ gTau d * gTau (primary (a / d)) := by
      rw [← gTau_primary a, ← primary_mul_cofactor hd, gTau_primary]
      exact gTau_mul_le hd0 he0
    rw [hgn, Nat.cast_mul, div_mul_div_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast htau
  calc ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ 2) / (gnorm a : ℝ)
      ≤ ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
          ((gTau d : ℝ) / (gnorm d : ℝ)) *
          ((gTau (primary (a / d)) : ℝ) / (gnorm (primary (a / d)) : ℝ)) := hle
    _ ≤ (∑ d ∈ gPrimaryBall X, (gTau d : ℝ) / (gnorm d : ℝ)) *
        (∑ e ∈ gPrimaryBall X, (gTau e : ℝ) / (gnorm e : ℝ)) :=
        sum_gPrimaryBall_divisors_le X (fun d => (gTau d : ℝ) / (gnorm d : ℝ))
          (fun e => (gTau e : ℝ) / (gnorm e : ℝ))
          (fun _ _ => by positivity) (fun _ _ => by positivity)
    _ = (∑ d ∈ gPrimaryBall X, (gTau d : ℝ) / (gnorm d : ℝ)) ^ 2 := (sq _).symm
    _ ≤ ((20 * (Real.log (X : ℝ) + 1)) ^ 2) ^ 2 := by
        have hsum := sum_gTau_div_gnorm_le hX
        have hnn : 0 ≤ ∑ d ∈ gPrimaryBall X, (gTau d : ℝ) / (gnorm d : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact pow_le_pow_left₀ hnn hsum 2
    _ = (20 * (Real.log (X : ℝ) + 1)) ^ 4 := by ring

lemma sum_inv_gPhi_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ gPrimaryBall X, (1 : ℝ) / (gPhi d : ℝ) ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 2 := by
  calc ∑ d ∈ gPrimaryBall X, (1 : ℝ) / (gPhi d : ℝ)
      ≤ ∑ d ∈ gPrimaryBall X, (gTau d : ℝ) / (gnorm d : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
        have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd0
        have h := gnorm_div_gPhi_le_gTau hd0
        have h1 : (1 : ℝ) / (gPhi d : ℝ) = ((gnorm d : ℝ) / (gPhi d : ℝ)) / (gnorm d : ℝ) := by
          field_simp [hgn_pos.ne']
        rw [h1]
        exact div_le_div_of_nonneg_right h hgn_pos.le
    _ ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 2 := sum_gTau_div_gnorm_le hX

lemma sum_gTau_sq_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) ^ 2 ≤ (X : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 := by
  calc ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) ^ 2
      ≤ ∑ a ∈ gPrimaryBall X, (X : ℝ) * (((gTau a : ℝ) ^ 2) / (gnorm a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases mem_gPrimaryBall.1 ha with ⟨hpa, haX⟩
        have hgn_pos : (0 : ℝ) < (gnorm a : ℝ) := by
          exact_mod_cast (gnorm_pos_iff a).2 (isPrimary_ne_zero hpa)
        have haX' : (gnorm a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
        rw [mul_div_assoc', le_div_iff₀ hgn_pos, mul_comm (X : ℝ)]
        exact mul_le_mul_of_nonneg_left haX' (sq_nonneg _)
    _ = (X : ℝ) * ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ 2) / (gnorm a : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (X : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_gTau_sq_div_gnorm_le hX) (Nat.cast_nonneg X)

end
end Zneg2Chen
