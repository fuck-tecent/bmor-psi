import Mathlib

namespace Zneg2Chen

noncomputable section

open Finset Filter Topology
open scoped BigOperators Classical

/-- The Euclidean ring Z[sqrt(-2)]. -/
abbrev ZInt := Zsqrtd (-2)

/-! ### Part 1: Basic norm, Euclidean domain, units, and primary elements of Z[sqrt(-2)] -/

/-- The natural-number norm of an element of Z[sqrt(-2)]: re^2 + 2 * im^2. -/
def gnorm (z : ZInt) : ℕ := z.norm.natAbs

lemma gnorm_nonneg_int (z : ZInt) : 0 ≤ z.norm := by
  simp only [Zsqrtd.norm_def]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma gnorm_coe_int (z : ZInt) : (gnorm z : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (gnorm_nonneg_int z)

lemma gnorm_eq_int (z : ZInt) : (gnorm z : ℤ) = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [gnorm_coe_int, Zsqrtd.norm_def]
  ring

lemma gnorm_eq_real (z : ZInt) : (gnorm z : ℝ) = (z.re : ℝ) ^ 2 + 2 * (z.im : ℝ) ^ 2 := by
  exact_mod_cast gnorm_eq_int z

lemma gnorm_zero : gnorm 0 = 0 := by
  simp [gnorm, Zsqrtd.norm_def]

lemma gnorm_one : gnorm 1 = 1 := by
  simp [gnorm, Zsqrtd.norm_def]

lemma gnorm_neg (z : ZInt) : gnorm (-z) = gnorm z := by
  have h : (gnorm (-z) : ℤ) = (gnorm z : ℤ) := by
    rw [gnorm_eq_int, gnorm_eq_int]; simp
  exact Int.ofNat.inj h

lemma gnorm_mul (x y : ZInt) : gnorm (x * y) = gnorm x * gnorm y := by
  have h : (gnorm (x * y) : ℤ) = ((gnorm x * gnorm y : ℕ) : ℤ) := by
    rw [Nat.cast_mul, gnorm_coe_int, gnorm_coe_int, gnorm_coe_int, Zsqrtd.norm_mul]
  exact Int.ofNat.inj h

lemma gnorm_pow (x : ZInt) (k : ℕ) : gnorm (x ^ k) = gnorm x ^ k := by
  induction k with
  | zero => simp [gnorm_one]
  | succ k ih => rw [pow_succ, pow_succ, gnorm_mul, ih]

lemma gnorm_natCast (n : ℕ) : gnorm (n : ZInt) = n ^ 2 := by
  have h : (gnorm (n : ZInt) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    rw [gnorm_eq_int]; simp [sq]
  exact Int.ofNat.inj h

lemma gnorm_intCast (a : ℤ) : gnorm (a : ZInt) = a.natAbs ^ 2 := by
  have h : (gnorm (a : ZInt) : ℤ) = ((a.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [gnorm_eq_int]; simp [sq]
  exact Int.ofNat.inj h

lemma gnorm_eq_zero_iff (z : ZInt) : gnorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : z.re ^ 2 + 2 * z.im ^ 2 = 0 := by
      have := gnorm_eq_int z
      omega
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Zsqrtd.ext hre him
  · rintro rfl
    exact gnorm_zero

lemma gnorm_pos_iff (z : ZInt) : 0 < gnorm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, gnorm_eq_zero_iff]

lemma gnorm_dvd_of_dvd {x y : ZInt} (h : x ∣ y) : gnorm x ∣ gnorm y := by
  rcases h with ⟨k, rfl⟩
  exact ⟨gnorm k, gnorm_mul x k⟩

lemma gnorm_le_of_dvd {x y : ZInt} (hy : y ≠ 0) (h : x ∣ y) : gnorm x ≤ gnorm y :=
  Nat.le_of_dvd ((gnorm_pos_iff y).2 hy) (gnorm_dvd_of_dvd h)

lemma gnorm_star (z : ZInt) : gnorm (star z) = gnorm z := by
  have h : (gnorm (star z) : ℤ) = (gnorm z : ℤ) := by
    rw [gnorm_eq_int, gnorm_eq_int]
    simp
  exact Int.ofNat.inj h

lemma mul_star_eq_gnorm (z : ZInt) : z * star z = (gnorm z : ZInt) := by
  apply Zsqrtd.ext
  · have h := gnorm_eq_int z
    simp
    linarith
  · simp; ring

instance zInt_isDomain : IsDomain ZInt := by
  have hnz : NoZeroDivisors ZInt := ⟨fun {a b} h => by
    have hn : gnorm a * gnorm b = 0 := by rw [← gnorm_mul, h, gnorm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((gnorm_eq_zero_iff a).1 ha)
    · exact Or.inr ((gnorm_eq_zero_iff b).1 hb)⟩
  exact NoZeroDivisors.to_isDomain ZInt

private def roundDivZ (a d : ℤ) : ℤ :=
  (2 * a + d) / (2 * d)

private lemma two_mul_sub_roundDivZ_le (a d : ℤ) (hd : 0 < d) :
    |2 * (a - d * roundDivZ a d)| ≤ d := by
  unfold roundDivZ
  have h2d : 0 < 2 * d := by omega
  set q := (2 * a + d) / (2 * d)
  set r := (2 * a + d) - (2 * d) * q
  have hdiv : (2 * d) * q + (2 * a + d) % (2 * d) = 2 * a + d := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
  have hr0 : 0 ≤ (2 * a + d) % (2 * d) := Int.emod_nonneg (2 * a + d) (by omega)
  have hrl : (2 * a + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos (2 * a + d) h2d
  rw [abs_le]
  constructor <;> linarith

private def quotZ (a b : ZInt) : ZInt :=
  if b = 0 then 0
  else
    let p := a * star b
    let d := b.norm
    ⟨roundDivZ p.re d, roundDivZ p.im d⟩

private def remZ (a b : ZInt) : ZInt :=
  a - b * quotZ a b

private lemma gnorm_remZ_lt (a b : ZInt) (hb : b ≠ 0) :
    gnorm (remZ a b) < gnorm b := by
  have hd_pos : 0 < b.norm := by
    have h0 := gnorm_nonneg_int b
    have hne : b.norm ≠ 0 := by
      intro h; exact hb ((gnorm_eq_zero_iff b).1 (by rw [gnorm, h]; rfl))
    omega
  set d := b.norm
  set p := a * star b
  have hq : quotZ a b = ⟨roundDivZ p.re d, roundDivZ p.im d⟩ := by
    simp [quotZ, hb, p, d]
  have hprod : remZ a b * star b = ⟨p.re - d * roundDivZ p.re d, p.im - d * roundDivZ p.im d⟩ := by
    have h1 : remZ a b * star b = a * star b - quotZ a b * (b * star b) := by
      unfold remZ; ring
    have hms : b * star b = (d : ZInt) := by
      rw [mul_star_eq_gnorm]
      change ((gnorm b : ℤ) : ZInt) = (d : ZInt)
      rw [gnorm_coe_int]
    rw [h1, hms, hq]
    ext <;> simp [p, d] <;> ring
  have hnorm_prod : (remZ a b).norm * d =
      (p.re - d * roundDivZ p.re d) ^ 2 + 2 * (p.im - d * roundDivZ p.im d) ^ 2 := by
    have h2 := congrArg Zsqrtd.norm hprod
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h2
    rw [h2, ← gnorm_coe_int, gnorm_eq_int]
  have hre_bd := abs_le.mp (two_mul_sub_roundDivZ_le p.re d hd_pos)
  have him_bd := abs_le.mp (two_mul_sub_roundDivZ_le p.im d hd_pos)
  have h4 : 4 * ((remZ a b).norm * d) < 4 * (d * d) := by
    rw [hnorm_prod]
    nlinarith [hre_bd.1, hre_bd.2, him_bd.1, him_bd.2]
  have hlt : (remZ a b).norm < d := by nlinarith
  have hr0 := gnorm_nonneg_int (remZ a b)
  have hr_eq := gnorm_coe_int (remZ a b)
  have hb_eq := gnorm_coe_int b
  omega

instance zInt_euclideanDomain : EuclideanDomain ZInt where
  quotient := quotZ
  quotient_zero a := by simp [quotZ]
  remainder := remZ
  quotient_mul_add_remainder_eq a b := by unfold remZ; ring
  r a b := gnorm a < gnorm b
  r_wellFounded := InvImage.wf gnorm wellFounded_lt
  remainder_lt a b hb := gnorm_remZ_lt a b hb
  mul_left_not_lt a b hb := by
    show ¬ gnorm (a * b) < gnorm a
    rw [gnorm_mul]
    have hbp : 1 ≤ gnorm b := (gnorm_pos_iff b).2 hb
    nlinarith

/-- The 2 units of Z[sqrt(-2)]: 1 and -1. -/
def gUnits : Finset ZInt := {1, -1}

lemma card_gUnits : gUnits.card = 2 := by
  decide

lemma isUnit_iff_gnorm_eq_one (z : ZInt) : IsUnit z ↔ gnorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : gnorm (u : ZInt) * gnorm (u.inv : ZInt) = 1 := by
      rw [← gnorm_mul, Units.val_inv, gnorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h
    have h1 : z.re ^ 2 + 2 * z.im ^ 2 = 1 := by
      have := gnorm_eq_int z
      omega
    have hmul : z * ⟨z.re, -z.im⟩ = 1 := by
      apply Zsqrtd.ext
      · simp; linarith
      · simp; ring
    exact isUnit_iff_exists_inv.2 ⟨⟨z.re, -z.im⟩, hmul⟩

lemma mem_gUnits_iff (u : ZInt) : u ∈ gUnits ↔ IsUnit u := by
  rw [isUnit_iff_gnorm_eq_one]
  constructor
  · intro hu
    simp only [gUnits, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [gnorm, Zsqrtd.norm_def]
  · intro h
    have h1 : u.re ^ 2 + 2 * u.im ^ 2 = 1 := by
      have := gnorm_eq_int u
      omega
    have him0 : u.im = 0 := by nlinarith
    have hre_sq : u.re ^ 2 = 1 := by rw [him0] at h1; linarith
    have hre : u.re = 1 ∨ u.re = -1 := by
      have hfac : (u.re - 1) * (u.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with h' | h'
      · left; omega
      · right; omega
    simp only [gUnits, mem_insert, mem_singleton]
    rcases hre with hr | hr
    · left; exact Zsqrtd.ext hr him0
    · right; exact Zsqrtd.ext hr him0

lemma gnorm_unit {u : ZInt} (hu : IsUnit u) : gnorm u = 1 :=
  (isUnit_iff_gnorm_eq_one u).1 hu

/-- Canonical representative of a nonzero ideal in Z[sqrt(-2)]: re > 0, or re = 0 and im > 0. -/
def IsPrimary (z : ZInt) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)

instance : DecidablePred IsPrimary := fun z =>
  inferInstanceAs (Decidable (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)))

/-- A primary prime of Z[sqrt(-2)]: IsPrimary p and Prime p. -/
def IsPrimaryPrime (p : ZInt) : Prop := IsPrimary p ∧ Prime p

lemma isPrimary_ne_zero {z : ZInt} (hz : IsPrimary z) : z ≠ 0 := by
  intro h; subst h; simp [IsPrimary] at hz

lemma isPrimary_one : IsPrimary 1 := by
  left; simp

lemma isPrimary_natCast {n : ℕ} (hn : 0 < n) : IsPrimary (n : ZInt) := by
  left; simpa

/-- Choose the unit in {1, -1} that maps a nonzero element of Z[sqrt(-2)] to its primary associate. -/
def primaryUnit (z : ZInt) : ZInt :=
  if IsPrimary z then 1 else if z = 0 then 1 else -1

/-- The unique primary associate of a nonzero element of Z[sqrt(-2)] (and 0 for 0). -/
def primary (z : ZInt) : ZInt := primaryUnit z * z

lemma primaryUnit_mem_gUnits (z : ZInt) : primaryUnit z ∈ gUnits := by
  unfold primaryUnit
  split_ifs <;> simp [gUnits]

lemma primaryUnit_isUnit (z : ZInt) : IsUnit (primaryUnit z) :=
  (mem_gUnits_iff _).1 (primaryUnit_mem_gUnits z)

lemma gnorm_primary (z : ZInt) : gnorm (primary z) = gnorm z := by
  rw [primary, gnorm_mul, gnorm_unit (primaryUnit_isUnit z), one_mul]

lemma primary_zero : primary 0 = 0 := by
  simp [primary]

lemma primary_associated (z : ZInt) : Associated (primary z) z := by
  rcases primaryUnit_isUnit z with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  simp only [primary, ← hu]
  rw [mul_comm (u : ZInt) z, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

lemma isPrimary_primary {z : ZInt} (hz : z ≠ 0) : IsPrimary (primary z) := by
  unfold primary primaryUnit
  by_cases hp : IsPrimary z
  · simpa [hp] using hp
  · simp only [hp, hz, ↓reduceIte, neg_mul, one_mul]
    simp only [IsPrimary, not_or, not_and, not_lt] at hp
    rcases lt_or_eq_of_le hp.1 with hlt | heq
    · left; simp; omega
    · right
      have him_ne : z.im ≠ 0 := by
        intro him0; exact hz (Zsqrtd.ext heq him0)
      have him_le : z.im ≤ 0 := hp.2 heq
      exact ⟨by simp [heq], by simp; omega⟩

lemma primary_unique {x y : ZInt} (hx : IsPrimary x) (hy : IsPrimary y)
    (hass : Associated x y) : x = y := by
  rcases hass with ⟨u, hu⟩
  have hum : (u : ZInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
  simp only [gUnits, mem_insert, mem_singleton] at hum
  rcases hum with h1 | hneg
  · simpa [h1] using hu
  · exfalso
    have hy_eq : y = -x := by rw [← hu, hneg]; ring
    rw [hy_eq] at hy
    rcases hx with hx1 | ⟨hx1, hx2⟩ <;> rcases hy with hy1 | ⟨hy1, hy2⟩
    · simp at hy1; omega
    · simp at hy1 hy2; omega
    · simp at hy1; omega
    · simp at hy1 hy2; omega

lemma primary_eq_self {z : ZInt} (hz : IsPrimary z) : primary z = z :=
  primary_unique (isPrimary_primary (isPrimary_ne_zero hz)) hz (primary_associated z)

lemma associated_iff_primary_eq {x y : ZInt} : Associated x y ↔ primary x = primary y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := (associated_zero_iff_eq_zero y).1 h.symm
      subst hy; rfl
    · have hy : y ≠ 0 := by
        intro hy0; subst hy0; exact hx ((associated_zero_iff_eq_zero x).1 h)
      exact primary_unique (isPrimary_primary hx) (isPrimary_primary hy)
        ((primary_associated x).trans (h.trans (primary_associated y).symm))
  · intro h
    exact (primary_associated x).symm.trans (h ▸ primary_associated y)

lemma primary_mul_unit {z u : ZInt} (hu : IsUnit u) : primary (u * z) = primary z := by
  rw [← associated_iff_primary_eq]
  rcases hu with ⟨v, rfl⟩
  exact ⟨v⁻¹, by rw [mul_comm, ← mul_assoc]; simp⟩

lemma primary_mul_comm (x y : ZInt) : primary (x * y) = primary (y * x) := by
  rw [mul_comm]

lemma primary_mul_primary_left (x y : ZInt) : primary (primary x * y) = primary (x * y) := by
  rw [← associated_iff_primary_eq]
  exact (primary_associated x).mul_right y

lemma primary_mul_primary_right (x y : ZInt) : primary (x * primary y) = primary (x * y) := by
  rw [mul_comm x (primary y), primary_mul_primary_left, mul_comm]

lemma primary_eq_one_iff_isUnit {z : ZInt} : primary z = 1 ↔ IsUnit z := by
  rw [← primary_eq_self isPrimary_one, ← associated_iff_primary_eq, associated_one_iff_isUnit]

lemma prime_primary_iff {z : ZInt} : Prime (primary z) ↔ Prime z :=
  (primary_associated z).prime_iff

lemma isPrimaryPrime_primary {z : ZInt} (hz : Prime z) : IsPrimaryPrime (primary z) :=
  ⟨isPrimary_primary hz.ne_zero, prime_primary_iff.2 hz⟩

lemma unit_mul_primary_inj {u1 u2 x1 x2 : ZInt}
    (hu1 : IsUnit u1) (hu2 : IsUnit u2) (hx1 : IsPrimary x1) (hx2 : IsPrimary x2)
    (heq : u1 * x1 = u2 * x2) : u1 = u2 ∧ x1 = x2 := by
  have hx : x1 = x2 := by
    calc x1 = primary x1 := (primary_eq_self hx1).symm
      _ = primary (u1 * x1) := (primary_mul_unit hu1).symm
      _ = primary (u2 * x2) := by rw [heq]
      _ = primary x2 := primary_mul_unit hu2
      _ = x2 := primary_eq_self hx2
  subst hx
  exact ⟨mul_right_cancel₀ (isPrimary_ne_zero hx1) heq, rfl⟩

/-! ### Part 2: Finite balls of Z[sqrt(-2)] and exact 2-to-1 primary bijection -/

/-- All elements of Z[sqrt(-2)] of norm at most X. -/
def gBall (X : ℕ) : Finset ZInt :=
  let R : ℤ := Nat.sqrt X
  ((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).image (fun ab => (⟨ab.1, ab.2⟩ : ZInt))
    |>.filter (fun z => gnorm z ≤ X)

lemma mem_gBall {X : ℕ} {z : ZInt} : z ∈ gBall X ↔ gnorm z ≤ X := by
  unfold gBall
  simp only [mem_filter, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨⟨z.re, z.im, ⟨?_, ?_⟩, Zsqrtd.ext rfl rfl⟩, hle⟩
    · have hsq : z.re.natAbs ^ 2 ≤ X := by
        have h1 := gnorm_eq_int z
        have h2 : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
        have h3 : 0 ≤ z.im ^ 2 := sq_nonneg z.im
        have h4 : ((z.re.natAbs ^ 2 : ℕ) : ℤ) ≤ (X : ℤ) := by
          push_cast; nlinarith
        exact_mod_cast h4
      have habs : z.re.natAbs ≤ Nat.sqrt X := Nat.le_sqrt.2 (by simpa [sq] using hsq)
      have hcast : |z.re| ≤ (Nat.sqrt X : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs
      exact abs_le.1 hcast
    · have hsq : z.im.natAbs ^ 2 ≤ X := by
        have h1 := gnorm_eq_int z
        have h2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
        have h3 : 0 ≤ z.re ^ 2 := sq_nonneg z.re
        have h4 : ((z.im.natAbs ^ 2 : ℕ) : ℤ) ≤ (X : ℤ) := by
          push_cast; nlinarith
        exact_mod_cast h4
      have habs : z.im.natAbs ≤ Nat.sqrt X := Nat.le_sqrt.2 (by simpa [sq] using hsq)
      have hcast : |z.im| ≤ (Nat.sqrt X : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs
      exact abs_le.1 hcast

/-- Nonzero elements of Z[sqrt(-2)] of norm at most X. -/
def gBallPos (X : ℕ) : Finset ZInt := (gBall X).filter (fun z => z ≠ 0)

/-- Primary elements of Z[sqrt(-2)] of norm at most X. -/
def gPrimaryBall (X : ℕ) : Finset ZInt := (gBall X).filter IsPrimary

/-- Primary primes of Z[sqrt(-2)] of norm at most X. -/
def gPrimaryPrimes (X : ℕ) : Finset ZInt := (gPrimaryBall X).filter Prime

/-- All primes of Z[sqrt(-2)] of norm at most X. -/
def gPrimeBall (X : ℕ) : Finset ZInt := (gBall X).filter Prime

lemma mem_gBallPos {X : ℕ} {z : ZInt} : z ∈ gBallPos X ↔ z ≠ 0 ∧ gnorm z ≤ X := by
  simp [gBallPos, mem_gBall, and_comm]

lemma mem_gPrimaryBall {X : ℕ} {z : ZInt} : z ∈ gPrimaryBall X ↔ IsPrimary z ∧ gnorm z ≤ X := by
  simp [gPrimaryBall, mem_gBall, and_comm]

lemma mem_gPrimaryPrimes {X : ℕ} {z : ZInt} :
    z ∈ gPrimaryPrimes X ↔ IsPrimaryPrime z ∧ gnorm z ≤ X := by
  simp [gPrimaryPrimes, mem_gPrimaryBall, IsPrimaryPrime, and_assoc, and_left_comm, and_comm]

lemma mem_gPrimeBall {X : ℕ} {z : ZInt} : z ∈ gPrimeBall X ↔ Prime z ∧ gnorm z ≤ X := by
  simp [gPrimeBall, mem_gBall, and_comm]

lemma sum_gBallPos_eq_sum_units_primary {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : ZInt → M) :
    ∑ z ∈ gBallPos X, f z = ∑ u ∈ gUnits, ∑ a ∈ gPrimaryBall X, f (u * a) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, a⟩ hp
    simp only [mem_product, mem_gUnits_iff, mem_gPrimaryBall] at hp
    rw [mem_gBallPos]
    exact ⟨mul_ne_zero hp.1.ne_zero (isPrimary_ne_zero hp.2.1), by
      rw [gnorm_mul, gnorm_unit hp.1, one_mul]; exact hp.2.2⟩
  · rintro ⟨u1, a1⟩ h1 ⟨u2, a2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [mem_product, mem_gUnits_iff, mem_gPrimaryBall] at h1 h2
    obtain ⟨hu, ha⟩ := unit_mul_primary_inj h1.1 h2.1 h1.2.1 h2.2.1 heq
    exact Prod.ext hu ha
  · intro z hz
    rw [Finset.mem_coe, mem_gBallPos] at hz
    obtain ⟨u, hu⟩ := primaryUnit_isUnit z
    refine ⟨((u⁻¹ : ZIntˣ), primary z), ?_, ?_⟩
    · rw [Finset.mem_coe]
      simp only [mem_product, mem_gUnits_iff, mem_gPrimaryBall]
      exact ⟨u⁻¹.isUnit, isPrimary_primary hz.1, by rw [gnorm_primary]; exact hz.2⟩
    · simp only [primary, ← hu]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro _ _; rfl

lemma sum_gPrimeBall_eq_sum_units_primary {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : ZInt → M) :
    ∑ p ∈ gPrimeBall X, f p = ∑ u ∈ gUnits, ∑ a ∈ gPrimaryPrimes X, f (u * a) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, a⟩ hp
    simp only [mem_product, mem_gUnits_iff, mem_gPrimaryPrimes] at hp
    rw [mem_gPrimeBall]
    exact ⟨(associated_unit_mul_left a u hp.1).prime_iff.2 hp.2.1.2, by
      rw [gnorm_mul, gnorm_unit hp.1, one_mul]; exact hp.2.2⟩
  · rintro ⟨u1, a1⟩ h1 ⟨u2, a2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [mem_product, mem_gUnits_iff, mem_gPrimaryPrimes] at h1 h2
    obtain ⟨hu, ha⟩ := unit_mul_primary_inj h1.1 h2.1 h1.2.1.1 h2.2.1.1 heq
    exact Prod.ext hu ha
  · intro p hp
    rw [Finset.mem_coe, mem_gPrimeBall] at hp
    obtain ⟨u, hu⟩ := primaryUnit_isUnit p
    refine ⟨((u⁻¹ : ZIntˣ), primary p), ?_, ?_⟩
    · rw [Finset.mem_coe]
      simp only [mem_product, mem_gUnits_iff, mem_gPrimaryPrimes]
      exact ⟨u⁻¹.isUnit, isPrimaryPrime_primary hp.1, by rw [gnorm_primary]; exact hp.2⟩
    · simp only [primary, ← hu]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro _ _; rfl

lemma card_gBallPos (X : ℕ) : (gBallPos X).card = 2 * (gPrimaryBall X).card := by
  have h := sum_gBallPos_eq_sum_units_primary X (fun _ => (1 : ℕ))
  simp [card_gUnits] at h
  exact h

lemma card_gPrimeBall (X : ℕ) : (gPrimeBall X).card = 2 * (gPrimaryPrimes X).card := by
  have h := sum_gPrimeBall_eq_sum_units_primary X (fun _ => (1 : ℕ))
  simp [card_gUnits] at h
  exact h

/-! ### Part 3: Divisors, unique primary factorization, gMu, gPhi, gLambda -/

/-- All primary divisors of a Gaussian integer z (empty if z = 0). -/
def gDivisors (z : ZInt) : Finset ZInt :=
  if z = 0 then ∅ else (gPrimaryBall (gnorm z)).filter (fun d => d ∣ z)

lemma mem_gDivisors {z d : ZInt} :
    d ∈ gDivisors z ↔ z ≠ 0 ∧ IsPrimary d ∧ d ∣ z := by
  unfold gDivisors
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, mem_filter, mem_gPrimaryBall]
    constructor
    · rintro ⟨⟨hp, _⟩, hd⟩; exact ⟨hz, hp, hd⟩
    · rintro ⟨_, hp, hd⟩; exact ⟨⟨hp, gnorm_le_of_dvd hz hd⟩, hd⟩

lemma gDivisors_one : gDivisors 1 = {1} := by
  ext d
  rw [mem_gDivisors, mem_singleton]
  constructor
  · rintro ⟨_, hpd, hd1⟩
    have hu : IsUnit d := isUnit_of_dvd_one hd1
    rw [← primary_eq_self hpd, primary_eq_one_iff_isUnit]
    exact hu
  · rintro rfl
    exact ⟨one_ne_zero, isPrimary_one, dvd_refl 1⟩

lemma gDivisors_unit_mul {u z : ZInt} (hu : IsUnit u) :
    gDivisors (u * z) = gDivisors z := by
  ext d
  simp only [mem_gDivisors]
  constructor
  · rintro ⟨huz, hp, hd⟩
    refine ⟨fun hz => huz (by simp [hz]), hp, ?_⟩
    rcases hu with ⟨v, rfl⟩
    exact Units.dvd_mul_left.1 hd
  · rintro ⟨hz, hp, hd⟩
    exact ⟨mul_ne_zero hu.ne_zero hz, hp, dvd_mul_of_dvd_right hd u⟩

/-- Primary prime factors of z. -/
def gPrimeFactors (z : ZInt) : Finset ZInt :=
  (gDivisors z).filter Prime

lemma mem_gPrimeFactors {z p : ZInt} :
    p ∈ gPrimeFactors z ↔ z ≠ 0 ∧ IsPrimaryPrime p ∧ p ∣ z := by
  simp only [gPrimeFactors, mem_filter, mem_gDivisors, IsPrimaryPrime]
  tauto

lemma gPrimeFactors_one : gPrimeFactors 1 = ∅ := by
  ext p
  rw [mem_gPrimeFactors]
  simp only [notMem_empty, iff_false, not_and]
  intro _ hpp hd
  exact hpp.2.not_isUnit (isUnit_of_dvd_one hd)

lemma gPrimeFactors_unit_mul {u z : ZInt} (hu : IsUnit u) :
    gPrimeFactors (u * z) = gPrimeFactors z := by
  simp [gPrimeFactors, gDivisors_unit_mul hu]

lemma gPrimeFactors_mul {x y : ZInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    gPrimeFactors (x * y) = gPrimeFactors x ∪ gPrimeFactors y := by
  ext p
  simp only [mem_union, mem_gPrimeFactors]
  constructor
  · rintro ⟨_, hpp, hd⟩
    rcases hpp.2.dvd_or_dvd hd with h1 | h2
    · exact Or.inl ⟨hx, hpp, h1⟩
    · exact Or.inr ⟨hy, hpp, h2⟩
  · rintro (⟨_, hpp, hd⟩ | ⟨_, hpp, hd⟩)
    · exact ⟨mul_ne_zero hx hy, hpp, dvd_mul_of_dvd_left hd y⟩
    · exact ⟨mul_ne_zero hx hy, hpp, dvd_mul_of_dvd_right hd x⟩

lemma gPrimeFactors_prime {p : ZInt} (hp : IsPrimaryPrime p) :
    gPrimeFactors p = {p} := by
  ext q
  rw [mem_gPrimeFactors, mem_singleton]
  constructor
  · rintro ⟨_, hqp, hd⟩
    obtain ⟨k, hk⟩ := hd
    have hk_unit : IsUnit k := by
      rcases hp.2.irreducible.isUnit_or_isUnit hk with h1 | h2
      · exact absurd h1 hqp.2.not_isUnit
      · exact h2
    rcases hk_unit with ⟨u, rfl⟩
    exact primary_unique hqp.1 hp.1 ⟨u, hk.symm⟩
  · rintro rfl
    exact ⟨hp.2.ne_zero, hp, dvd_refl _⟩

/-- Valuation of z at a Gaussian prime p (0 if z = 0 or not Prime p). -/
def gVal (z p : ZInt) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)).max'
      ⟨0, by simp⟩
  else 0

lemma pow_gVal_dvd {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) :
    p ^ gVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  have hg : gVal z p = ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
    simp [gVal, hcond]
  rw [hg]
  have hmem := Finset.max'_mem ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)) ⟨0, by simp⟩
  exact (mem_filter.1 hmem).2

lemma gnorm_prime_ge_two {p : ZInt} (hp : Prime p) : 2 ≤ gnorm p := by
  have h0 : gnorm p ≠ 0 := (gnorm_eq_zero_iff p).not.2 hp.ne_zero
  have h1 : gnorm p ≠ 1 := (isUnit_iff_gnorm_eq_one p).not.1 hp.not_isUnit
  omega

lemma pow_dvd_iff_le_gVal {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    p ^ k ∣ z ↔ k ≤ gVal z p := by
  constructor
  · intro hd
    have hgn : gnorm p ^ k ≤ gnorm z := by
      rw [← gnorm_pow]; exact gnorm_le_of_dvd hz hd
    have hk_lt : k < gnorm z + 1 := by
      have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
      have hpow : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ gnorm p ^ k := Nat.pow_le_pow_left h2 k
      omega
    have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
    have hg : gVal z p = ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
      simp [gVal, hcond]
    rw [hg]
    exact Finset.le_max' _ k (mem_filter.2 ⟨mem_range.2 hk_lt, hd⟩)
  · intro hle
    exact dvd_trans (pow_dvd_pow p hle) (pow_gVal_dvd hz hp)

lemma not_pow_succ_gVal_dvd {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) :
    ¬ p ^ (gVal z p + 1) ∣ z := by
  rw [pow_dvd_iff_le_gVal hz hp]
  omega

lemma gVal_pos_iff {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) :
    0 < gVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_gVal hz hp 1
  simp only [pow_one] at h
  rw [h]
  omega

lemma gVal_mul {x y p : ZInt} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
    gVal (x * y) p = gVal x p + gVal y p := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set kx := gVal x p
    set ky := gVal y p
    have hd : p ^ (kx + ky + 1) ∣ x * y :=
      (pow_dvd_iff_le_gVal (mul_ne_zero hx hy) hp _).2 hgt
    obtain ⟨x', hx'⟩ := pow_gVal_dvd hx hp
    obtain ⟨y', hy'⟩ := pow_gVal_dvd hy hp
    have hpx' : ¬ p ∣ x' := by
      intro hpx
      rcases hpx with ⟨r, rfl⟩
      exact not_pow_succ_gVal_dvd hx hp ⟨r, calc
        x = p ^ gVal x p * (p * r) := hx'
        _ = p ^ (gVal x p + 1) * r := by rw [pow_succ]; ring⟩
    have hpy' : ¬ p ∣ y' := by
      intro hpy
      rcases hpy with ⟨r, rfl⟩
      exact not_pow_succ_gVal_dvd hy hp ⟨r, calc
        y = p ^ gVal y p * (p * r) := hy'
        _ = p ^ (gVal y p + 1) * r := by rw [pow_succ]; ring⟩
    have hxy : x * y = p ^ (kx + ky) * (x' * y') := by
      rw [hx', hy', pow_add]; ring
    rw [hxy, pow_succ] at hd
    have hd' : p ∣ x' * y' := by
      rcases hd with ⟨r, hr⟩
      have hne : p ^ (kx + ky) ≠ 0 := pow_ne_zero _ hp.ne_zero
      refine ⟨r, ?_⟩
      apply mul_left_cancel₀ hne
      calc p ^ (kx + ky) * (x' * y') = p ^ (kx + ky) * p * r := hr
        _ = p ^ (kx + ky) * (p * r) := by ring
    rcases hp.dvd_or_dvd hd' with h1 | h2
    · exact hpx' h1
    · exact hpy' h2
  · rw [← pow_dvd_iff_le_gVal (mul_ne_zero hx hy) hp, pow_add]
    exact mul_dvd_mul (pow_gVal_dvd hx hp) (pow_gVal_dvd hy hp)

lemma gVal_unit_mul {u z p : ZInt} (hu : IsUnit u) (hz : z ≠ 0) (hp : Prime p) :
    gVal (u * z) p = gVal z p := by
  rw [gVal_mul hu.ne_zero hz hp]
  have hu0 : gVal u p = 0 := by
    by_contra h
    have hd : p ∣ u := (gVal_pos_iff hu.ne_zero hp).1 (Nat.pos_of_ne_zero h)
    exact hp.not_isUnit (isUnit_of_dvd_unit hd hu)
  omega

/-- Every nonzero non-unit Gaussian integer has a prime divisor. -/
lemma exists_prime_and_dvd_of_not_isUnit {z : ZInt} (hz : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ p : ZInt, Prime p ∧ p ∣ z := by
  induction hn : gnorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hirr : Irreducible z
    · exact ⟨z, UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr, dvd_refl z⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, hna, hnb⟩ := hirr hu
      have ha0 : a ≠ 0 := fun h0 => hz (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => hz (by rw [hab, h0, mul_zero])
      have hgb : 2 ≤ gnorm b := by
        have h0 : gnorm b ≠ 0 := (gnorm_eq_zero_iff b).not.2 hb0
        have h1 : gnorm b ≠ 1 := (isUnit_iff_gnorm_eq_one b).not.1 hnb
        omega
      have hga : 0 < gnorm a := (gnorm_pos_iff a).2 ha0
      have hlt : gnorm a < n := by
        rw [← hn, hab, gnorm_mul]; nlinarith
      obtain ⟨p, hp, hpa⟩ := ih (gnorm a) hlt ha0 hna rfl
      exact ⟨p, hp, dvd_trans hpa (hab ▸ dvd_mul_right a b)⟩

/-- Every nonzero Gaussian integer is associated to the product of its primary prime powers. -/
lemma associated_prod_gPrimeFactors (z : ZInt) (hz : z ≠ 0) :
    Associated z (∏ p ∈ gPrimeFactors z, p ^ gVal z p) := by
  induction hn : gnorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hu : IsUnit z
    · have hemp : gPrimeFactors z = ∅ := by
        ext p; rw [mem_gPrimeFactors]; simp only [notMem_empty, iff_false, not_and]
        intro _ hpp hd; exact hpp.2.not_isUnit (isUnit_of_dvd_unit hd hu)
      rw [hemp, prod_empty]
      exact associated_one_iff_isUnit.2 hu
    · have hex_prime : ∃ p : ZInt, IsPrimaryPrime p ∧ p ∣ z := by
        obtain ⟨q, hq, hqz⟩ := exists_prime_and_dvd_of_not_isUnit hz hu
        refine ⟨primary q, isPrimaryPrime_primary hq, ?_⟩
        exact (primary_associated q).dvd_iff_dvd_left.2 hqz
      obtain ⟨p, hpp, hpz⟩ := hex_prime
      set kz := gVal z p
      obtain ⟨w, hw⟩ := pow_gVal_dvd hz hpp.2
      have hw_ne : w ≠ 0 := fun h0 => hz (by rw [hw, h0, mul_zero])
      have hp_not_dvd_w : ¬ p ∣ w := by
        intro hpw
        rcases hpw with ⟨r, rfl⟩
        exact not_pow_succ_gVal_dvd hz hpp.2 ⟨r, calc
          z = p ^ gVal z p * (p * r) := hw
          _ = p ^ (gVal z p + 1) * r := by rw [pow_succ]; ring⟩
      have hv_pos : 0 < kz := (gVal_pos_iff hz hpp.2).2 hpz
      have hgn_lt : gnorm w < n := by
        rw [← hn, hw, gnorm_mul, gnorm_pow]
        have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
        have hp2 : 2 ≤ gnorm p ^ kz := calc
          2 ≤ gnorm p := h2
          _ = gnorm p ^ 1 := (pow_one _).symm
          _ ≤ gnorm p ^ kz := Nat.pow_le_pow_right (by omega) hv_pos
        have hwp : 0 < gnorm w := (gnorm_pos_iff w).2 hw_ne
        nlinarith
      have ihw := ih (gnorm w) hgn_lt w hw_ne rfl
      have hpf_eq : gPrimeFactors z = insert p (gPrimeFactors w) := by
        ext q
        rw [mem_insert, mem_gPrimeFactors, mem_gPrimeFactors]
        constructor
        · rintro ⟨_, hqp, hqz⟩
          rw [hw] at hqz
          rcases hqp.2.dvd_or_dvd hqz with h1 | h2
          · left
            have hqp' : q ∣ p := hqp.2.dvd_of_dvd_pow h1
            obtain ⟨r, hr⟩ := hqp'
            have hru : IsUnit r := by
              rcases hpp.2.irreducible.isUnit_or_isUnit hr with ha | hb
              · exact absurd ha hqp.2.not_isUnit
              · exact hb
            rcases hru with ⟨u, rfl⟩
            exact primary_unique hqp.1 hpp.1 ⟨u, hr.symm⟩
          · right; exact ⟨hw_ne, hqp, h2⟩
        · rintro (rfl | ⟨_, hqp, hqw⟩)
          · exact ⟨hz, hpp, hpz⟩
          · exact ⟨hz, hqp, hw ▸ dvd_mul_of_dvd_right hqw _⟩
      have hp_not_mem : p ∉ gPrimeFactors w := by
        rw [mem_gPrimeFactors]
        rintro ⟨_, _, hpw⟩
        exact hp_not_dvd_w hpw
      rw [hpf_eq, prod_insert hp_not_mem]
      have hprod_eq : ∏ q ∈ gPrimeFactors w, q ^ gVal z q =
          ∏ q ∈ gPrimeFactors w, q ^ gVal w q := by
        refine prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq)
        have hqprime : Prime q := (mem_gPrimeFactors.1 hq).2.1.2
        have hqprim : IsPrimary q := (mem_gPrimeFactors.1 hq).2.1.1
        have hq_not_dvd_p : ¬ q ∣ p := by
          intro hqd
          obtain ⟨r, hr⟩ := hqd
          have hru : IsUnit r := by
            rcases hpp.2.irreducible.isUnit_or_isUnit hr with ha | hb
            · exact absurd ha hqprime.not_isUnit
            · exact hb
          rcases hru with ⟨u, rfl⟩
          exact hqp (primary_unique hqprim hpp.1 ⟨u, hr.symm⟩)
        have hv_pow0 : gVal (p ^ kz) q = 0 := by
          by_contra hne0
          have hd : q ∣ p ^ kz :=
            (gVal_pos_iff (pow_ne_zero _ hpp.2.ne_zero) hqprime).1 (Nat.pos_of_ne_zero hne0)
          exact hq_not_dvd_p (hqprime.dvd_of_dvd_pow hd)
        rw [hw, gVal_mul (pow_ne_zero _ hpp.2.ne_zero) hw_ne hqprime, hv_pow0, zero_add]
      rw [hprod_eq]
      have hfinal : Associated (p ^ kz * w) (p ^ kz * ∏ q ∈ gPrimeFactors w, q ^ gVal w q) :=
        (Associated.refl (p ^ kz)).mul_mul ihw
      rwa [← hw] at hfinal

lemma gnorm_eq_prod_gPrimeFactors {z : ZInt} (hz : z ≠ 0) :
    gnorm z = ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p := by
  have hassoc := associated_prod_gPrimeFactors z hz
  rcases hassoc with ⟨u, hu⟩
  have h1 : gnorm (z * (u : ZInt)) = gnorm (∏ p ∈ gPrimeFactors z, p ^ gVal z p) :=
    congrArg gnorm hu
  rw [gnorm_mul, gnorm_unit u.isUnit, mul_one] at h1
  rw [h1]
  clear h1 hu
  induction (gPrimeFactors z) using Finset.induction_on with
  | empty => simp [gnorm_one]
  | @insert p s hps ih =>
    rw [prod_insert hps, prod_insert hps, gnorm_mul, gnorm_pow, ih]

/-- Squarefree in ZInt (using primary primes). -/
def gSquarefree (z : ZInt) : Prop :=
  z ≠ 0 ∧ ∀ p ∈ gPrimeFactors z, gVal z p ≤ 1

lemma gSquarefree_iff_forall_prime {z : ZInt} :
    gSquarefree z ↔ z ≠ 0 ∧ ∀ p : ZInt, Prime p → ¬ p ^ 2 ∣ z := by
  constructor
  · rintro ⟨hz, hle⟩
    refine ⟨hz, fun p hp hd => ?_⟩
    have hpp := isPrimaryPrime_primary hp
    have hd' : (primary p) ^ 2 ∣ z := by
      have hass : Associated (primary p ^ 2) (p ^ 2) := by
        rcases primary_associated p with ⟨u, hu⟩
        refine ⟨u ^ 2, ?_⟩
        rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
      exact hass.dvd_iff_dvd_left.2 hd
    have hmem : primary p ∈ gPrimeFactors z :=
      mem_gPrimeFactors.2 ⟨hz, hpp, dvd_trans (dvd_pow_self _ (by norm_num)) hd'⟩
    have h2 : 2 ≤ gVal z (primary p) := (pow_dvd_iff_le_gVal hz hpp.2 2).1 hd'
    have h1 := hle (primary p) hmem
    omega
  · rintro ⟨hz, hnd⟩
    refine ⟨hz, fun p hp => ?_⟩
    have hprime : Prime p := (mem_gPrimeFactors.1 hp).2.1.2
    by_contra hgt
    push Not at hgt
    exact hnd p hprime ((pow_dvd_iff_le_gVal hz hprime 2).2 hgt)

/-- Mobius function on ZInt (supported on primary squarefree elements). -/
def gMu (z : ZInt) : ℤ :=
  if IsPrimary z ∧ gSquarefree z then (-1 : ℤ) ^ (gPrimeFactors z).card else 0

lemma gMu_one : gMu 1 = 1 := by
  simp [gMu, isPrimary_one, gSquarefree, gPrimeFactors_one]

/-- Two distinct primary primes do not divide each other. -/
lemma primaryPrime_not_dvd_of_ne {p q : ZInt} (hp : IsPrimaryPrime p)
    (hq : IsPrimaryPrime q) (hne : p ≠ q) : ¬ p ∣ q := by
  intro hd
  obtain ⟨r, hr⟩ := hd
  have hru : IsUnit r := by
    rcases hq.2.irreducible.isUnit_or_isUnit hr with h1 | h2
    · exact absurd h1 hp.2.not_isUnit
    · exact h2
  rcases hru with ⟨u, rfl⟩
  exact hne (primary_unique hp.1 hq.1 ⟨u, hr.symm⟩)

lemma prime_dvd_finset_prod {q : ZInt} (hq : Prime q) {s : Finset ZInt}
    (hd : q ∣ ∏ p ∈ s, p) : ∃ p ∈ s, q ∣ p := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hd
    exact absurd (isUnit_of_dvd_one hd) hq.not_isUnit
  | @insert a t hat ih =>
    rw [prod_insert hat] at hd
    rcases hq.dvd_or_dvd hd with h1 | h2
    · exact ⟨a, mem_insert_self a t, h1⟩
    · obtain ⟨p, hp, hqp⟩ := ih h2
      exact ⟨p, mem_insert_of_mem hp, hqp⟩

lemma gPrimeFactors_prod_of_primaryPrimes {s : Finset ZInt}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    gPrimeFactors (∏ p ∈ s, p) = s := by
  have hne : ∏ p ∈ s, p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).2.ne_zero
  ext q
  rw [mem_gPrimeFactors]
  constructor
  · rintro ⟨_, hqp, hqd⟩
    obtain ⟨p, hp, hqp'⟩ := prime_dvd_finset_prod hqp.2 hqd
    by_contra hq_not
    exact primaryPrime_not_dvd_of_ne hqp (hs p hp) (fun heq => hq_not (heq ▸ hp)) hqp'
  · intro hq
    exact ⟨hne, hs q hq, Finset.dvd_prod_of_mem _ hq⟩

lemma gVal_self_of_prime {p : ZInt} (hp : Prime p) : gVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_gVal hp.ne_zero hp 2).2 hgt
    have hgn : gnorm p ^ 2 ≤ gnorm p := by
      rw [← gnorm_pow]; exact gnorm_le_of_dvd hp.ne_zero hd
    have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
    nlinarith
  · exact (pow_dvd_iff_le_gVal hp.ne_zero hp 1).1 (by simp)

lemma gVal_prod_of_primaryPrimes {s : Finset ZInt}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) {q : ZInt} (hq : IsPrimaryPrime q) :
    gVal (∏ p ∈ s, p) q = if q ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte]
    by_contra hne
    have hd : q ∣ 1 := (gVal_pos_iff one_ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
    exact hq.2.not_isUnit (isUnit_of_dvd_one hd)
  | @insert a t hat ih =>
    have ha := hs a (mem_insert_self a t)
    have ht_ne : ∏ p ∈ t, p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hs p (mem_insert_of_mem hp)).2.ne_zero
    rw [prod_insert hat, gVal_mul ha.2.ne_zero ht_ne hq.2,
      ih (fun p hp => hs p (mem_insert_of_mem hp))]
    by_cases hqa : q = a
    · subst hqa
      have hqt : q ∉ t := hat
      simp only [mem_insert_self, ↓reduceIte, hqt, add_zero]
      exact gVal_self_of_prime ha.2
    · have hval_a : gVal a q = 0 := by
        by_contra hne
        have hd : q ∣ a := (gVal_pos_iff ha.2.ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
        exact primaryPrime_not_dvd_of_ne hq ha hqa hd
      rw [hval_a, zero_add]
      simp [hqa]

lemma gSquarefree_prod_of_primaryPrimes {s : Finset ZInt}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    gSquarefree (∏ p ∈ s, p) := by
  have hne : ∏ p ∈ s, p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).2.ne_zero
  refine ⟨hne, fun q hq => ?_⟩
  have hqs : q ∈ s := by rwa [gPrimeFactors_prod_of_primaryPrimes hs] at hq
  rw [gVal_prod_of_primaryPrimes hs (hs q hqs)]
  simp [hqs]

lemma sum_powerset_neg_one_pow_card_eq_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = 0 := by
  obtain ⟨a, ha⟩ := hs
  have hsplit : s = insert a (s.erase a) := (Finset.insert_erase ha).symm
  rw [hsplit, Finset.powerset_insert]
  have hdisj : Disjoint (s.erase a).powerset (Finset.image (insert a) (s.erase a).powerset) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_powerset] at ht1
    rw [Finset.mem_image] at ht2
    obtain ⟨u, _, rfl⟩ := ht2
    exact (Finset.notMem_erase a s) (ht1 (Finset.mem_insert_self a u))
  rw [Finset.sum_union hdisj]
  have himg : ∑ t ∈ Finset.image (insert a) (s.erase a).powerset, (-1 : ℤ) ^ t.card =
      - ∑ t ∈ (s.erase a).powerset, (-1 : ℤ) ^ t.card := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hna : a ∉ t := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht h)
      rw [Finset.card_insert_of_notMem hna, pow_succ]
      ring
    · intro t1 ht1 t2 ht2 heq
      have hna1 : a ∉ t1 := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht1 h)
      have hna2 : a ∉ t2 := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht2 h)
      have h1 := congrArg (fun u => u.erase a) heq
      simpa [Finset.erase_insert hna1, Finset.erase_insert hna2] using h1
  rw [himg, add_neg_cancel]

lemma sum_gDivisors_gMu {z : ZInt} (hz : z ≠ 0) :
    ∑ d ∈ gDivisors z, gMu d = if IsUnit z then 1 else 0 := by
  have hsub : ∑ d ∈ gDivisors z, gMu d =
      ∑ s ∈ (gPrimeFactors z).powerset, (-1 : ℤ) ^ s.card := by
    have hfilt : ∑ d ∈ gDivisors z, gMu d =
        ∑ d ∈ (gDivisors z).filter gSquarefree, (-1 : ℤ) ^ (gPrimeFactors d).card := by
      rw [← Finset.sum_filter_add_sum_filter_not (gDivisors z) gSquarefree]
      have hzero : ∑ d ∈ (gDivisors z).filter (fun d => ¬ gSquarefree d), gMu d = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hns := (mem_filter.1 hd).2
        simp [gMu, hns]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun d hd => ?_
      have h1 := (mem_gDivisors.1 (mem_filter.1 hd).1).2.1
      have h2 := (mem_filter.1 hd).2
      simp [gMu, h1, h2]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun s => primary (∏ p ∈ s, p)) ?_ ?_ ?_ ?_
    · intro s hs
      have hsub_pf : s ⊆ gPrimeFactors z := mem_powerset.1 hs
      have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => (mem_gPrimeFactors.1 (hsub_pf hp)).2.1
      have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun p hp => (hsp p hp).2.ne_zero
      have hdvd_z : primary (∏ p ∈ s, p) ∣ z := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        have hassoc := associated_prod_gPrimeFactors z hz
        rw [hassoc.dvd_iff_dvd_right]
        have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ s, p ^ gVal z p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          have hp_mem := mem_gPrimeFactors.1 (hsub_pf hp)
          have hv : 1 ≤ gVal z p := (gVal_pos_iff hz hp_mem.2.1.2).2 hp_mem.2.2
          exact dvd_pow_self p (by omega)
        have h2 : ∏ p ∈ s, p ^ gVal z p ∣ ∏ p ∈ gPrimeFactors z, p ^ gVal z p :=
          Finset.prod_dvd_prod_of_subset s (gPrimeFactors z) _ hsub_pf
        exact dvd_trans h1 h2
      refine mem_filter.2 ⟨mem_gDivisors.2 ⟨hz, isPrimary_primary hprod_ne, hdvd_z⟩, ?_⟩
      obtain ⟨hneq, hval⟩ := gSquarefree_prod_of_primaryPrimes hsp
      refine ⟨(gnorm_pos_iff _).1 (by rw [gnorm_primary]; exact (gnorm_pos_iff _).2 hneq), ?_⟩
      intro q hq
      rw [primary, gPrimeFactors_unit_mul (primaryUnit_isUnit _)] at hq
      rw [primary, gVal_unit_mul (primaryUnit_isUnit _) hneq (mem_gPrimeFactors.1 hq).2.1.2]
      exact hval q hq
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe] at hs1 hs2
      dsimp only at heq
      have hsp1 : ∀ p ∈ s1, IsPrimaryPrime p := fun p hp =>
        (mem_gPrimeFactors.1 (mem_powerset.1 hs1 hp)).2.1
      have hsp2 : ∀ p ∈ s2, IsPrimaryPrime p := fun p hp =>
        (mem_gPrimeFactors.1 (mem_powerset.1 hs2 hp)).2.1
      have h1 : gPrimeFactors (primary (∏ p ∈ s1, p)) = s1 := by
        rw [primary, gPrimeFactors_unit_mul (primaryUnit_isUnit _),
          gPrimeFactors_prod_of_primaryPrimes hsp1]
      have h2 : gPrimeFactors (primary (∏ p ∈ s2, p)) = s2 := by
        rw [primary, gPrimeFactors_unit_mul (primaryUnit_isUnit _),
          gPrimeFactors_prod_of_primaryPrimes hsp2]
      rw [← h1, ← h2, heq]
    · intro d hd
      rw [Finset.mem_coe, mem_filter, mem_gDivisors] at hd
      rcases hd with ⟨⟨_, hpd, hdz⟩, hsf⟩
      have hsub_pf : gPrimeFactors d ⊆ gPrimeFactors z := by
        intro p hp
        rw [mem_gPrimeFactors] at hp ⊢
        exact ⟨hz, hp.2.1, dvd_trans hp.2.2 hdz⟩
      refine ⟨gPrimeFactors d, Finset.mem_coe.2 (mem_powerset.2 hsub_pf), ?_⟩
      have hassoc := associated_prod_gPrimeFactors d hsf.1
      have hprod_eq : ∏ p ∈ gPrimeFactors d, p ^ gVal d p = ∏ p ∈ gPrimeFactors d, p := by
        refine prod_congr rfl fun p hp => ?_
        have h1 : gVal d p ≤ 1 := hsf.2 p hp
        have h2 : 1 ≤ gVal d p :=
          (gVal_pos_iff hsf.1 (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
        have heq1 : gVal d p = 1 := by omega
        rw [heq1, pow_one]
      rw [hprod_eq] at hassoc
      exact (associated_iff_primary_eq.1 hassoc).symm.trans (primary_eq_self hpd)
    · intro s hs
      have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp =>
        (mem_gPrimeFactors.1 (mem_powerset.1 hs hp)).2.1
      rw [primary, gPrimeFactors_unit_mul (primaryUnit_isUnit _),
        gPrimeFactors_prod_of_primaryPrimes hsp]
  rw [hsub]
  by_cases hu : IsUnit z
  · simp only [hu, ↓reduceIte]
    have hemp : gPrimeFactors z = ∅ := by
      ext p; rw [mem_gPrimeFactors]; simp only [notMem_empty, iff_false, not_and]
      intro _ hpp hd; exact hpp.2.not_isUnit (isUnit_of_dvd_unit hd hu)
    rw [hemp]; simp
  · simp only [hu, ↓reduceIte]
    have hne : (gPrimeFactors z).Nonempty := by
      obtain ⟨q, hq, hqz⟩ := exists_prime_and_dvd_of_not_isUnit hz hu
      exact ⟨primary q, mem_gPrimeFactors.2 ⟨hz, isPrimaryPrime_primary hq,
        (primary_associated q).dvd_iff_dvd_left.2 hqz⟩⟩
    exact sum_powerset_neg_one_pow_card_eq_zero hne

/-! ### Part 3b: Coprimality, gPhi, gTau, gLambda, and primary divisor pairing -/

lemma gDivisors_primary (z : ZInt) : gDivisors (primary z) = gDivisors z :=
  gDivisors_unit_mul (primaryUnit_isUnit z)

lemma gPrimeFactors_primary (z : ZInt) : gPrimeFactors (primary z) = gPrimeFactors z :=
  gPrimeFactors_unit_mul (primaryUnit_isUnit z)

lemma gVal_primary {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) :
    gVal (primary z) p = gVal z p :=
  gVal_unit_mul (primaryUnit_isUnit z) hz hp

lemma primary_ne_zero_iff {z : ZInt} : primary z ≠ 0 ↔ z ≠ 0 := by
  rw [← gnorm_pos_iff, gnorm_primary, gnorm_pos_iff]

lemma gVal_pow {z p : ZInt} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    gVal (z ^ k) p = k * gVal z p := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    by_contra hne
    have hd : p ∣ 1 := (gVal_pos_iff one_ne_zero hp).1 (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  | succ k ih =>
    rw [pow_succ, gVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma gPrimeFactors_pow {z : ZInt} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    gPrimeFactors (z ^ k) = gPrimeFactors z := by
  ext p
  simp only [mem_gPrimeFactors]
  constructor
  · rintro ⟨_, hpp, hd⟩
    exact ⟨hz, hpp, hpp.2.dvd_of_dvd_pow hd⟩
  · rintro ⟨_, hpp, hd⟩
    exact ⟨pow_ne_zero k hz, hpp, dvd_trans hd (dvd_pow_self z (by omega))⟩

lemma gVal_eq_zero_of_not_mem {z p : ZInt} (hz : z ≠ 0) (hp : IsPrimaryPrime p)
    (hnot : p ∉ gPrimeFactors z) : gVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (gVal_pos_iff hz hp.2).1 (Nat.pos_of_ne_zero hne)
  exact hnot (mem_gPrimeFactors.2 ⟨hz, hp, hd⟩)

/-- Coprimality of nonzero Gaussian integers via disjoint primary prime factors. -/
def gCoprime (x y : ZInt) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ Disjoint (gPrimeFactors x) (gPrimeFactors y)

lemma gCoprime_symm {x y : ZInt} (h : gCoprime x y) : gCoprime y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma gCoprime_iff_isCoprime {x y : ZInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    gCoprime x y ↔ IsCoprime x y := by
  constructor
  · rintro ⟨_, _, hdisj⟩
    set g := EuclideanDomain.gcd x y
    have hgx : g ∣ x := EuclideanDomain.gcd_dvd_left x y
    have hgy : g ∣ y := EuclideanDomain.gcd_dvd_right x y
    have hg0 : g ≠ 0 := fun h0 => hx (zero_dvd_iff.1 (h0 ▸ hgx))
    have hgu : IsUnit g := by
      by_contra hnu
      obtain ⟨q, hq, hqg⟩ := exists_prime_and_dvd_of_not_isUnit hg0 hnu
      have hp := isPrimaryPrime_primary hq
      have hpg : primary q ∣ g := (primary_associated q).dvd_iff_dvd_left.2 hqg
      have hpx : primary q ∈ gPrimeFactors x := mem_gPrimeFactors.2 ⟨hx, hp, dvd_trans hpg hgx⟩
      have hpy : primary q ∈ gPrimeFactors y := mem_gPrimeFactors.2 ⟨hy, hp, dvd_trans hpg hgy⟩
      exact Finset.disjoint_left.1 hdisj hpx hpy
    rcases hgu with ⟨u, hu⟩
    refine ⟨(u⁻¹ : ZIntˣ) * EuclideanDomain.gcdA x y,
            (u⁻¹ : ZIntˣ) * EuclideanDomain.gcdB x y, ?_⟩
    have hbez : g = x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y :=
      EuclideanDomain.gcd_eq_gcd_ab x y
    calc ((u⁻¹ : ZIntˣ) : ZInt) * EuclideanDomain.gcdA x y * x +
          ((u⁻¹ : ZIntˣ) : ZInt) * EuclideanDomain.gcdB x y * y
        = ((u⁻¹ : ZIntˣ) : ZInt) *
            (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
      _ = ((u⁻¹ : ZIntˣ) : ZInt) * g := by rw [← hbez]
      _ = ((u⁻¹ : ZIntˣ) : ZInt) * (u : ZInt) := by rw [hu]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · intro hcop
    refine ⟨hx, hy, Finset.disjoint_left.2 fun p hpx hpy => ?_⟩
    have hpp := (mem_gPrimeFactors.1 hpx).2.1
    have hd1 := (mem_gPrimeFactors.1 hpx).2.2
    have hd2 := (mem_gPrimeFactors.1 hpy).2.2
    rcases hcop with ⟨a, b, hab⟩
    have hd1' : p ∣ a * x + b * y := dvd_add (dvd_mul_of_dvd_right hd1 a) (dvd_mul_of_dvd_right hd2 b)
    rw [hab] at hd1'
    exact hpp.2.not_isUnit (isUnit_of_dvd_one hd1')

lemma gMu_mul_of_gCoprime {x y : ZInt} (h : gCoprime x y) :
    gMu (primary (x * y)) = gMu (primary x) * gMu (primary y) := by
  obtain ⟨hx, hy, hdisj⟩ := h
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hpx : IsPrimary (primary x) := isPrimary_primary hx
  have hpy : IsPrimary (primary y) := isPrimary_primary hy
  have hpxy : IsPrimary (primary (x * y)) := isPrimary_primary hxy
  have hsf_iff : gSquarefree (primary (x * y)) ↔ gSquarefree (primary x) ∧ gSquarefree (primary y) := by
    simp only [gSquarefree, primary_ne_zero_iff, hx, hy, hxy, ne_eq, not_false_eq_true, true_and]
    rw [gPrimeFactors_primary, gPrimeFactors_primary, gPrimeFactors_primary, gPrimeFactors_mul hx hy]
    constructor
    · intro hval
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have hpp := (mem_gPrimeFactors.1 hp).2.1
        have h1 := hval p (mem_union_left _ hp)
        rw [gVal_primary hxy hpp.2, gVal_mul hx hy hpp.2] at h1
        rw [gVal_primary hx hpp.2]
        omega
      · have hpp := (mem_gPrimeFactors.1 hp).2.1
        have h1 := hval p (mem_union_right _ hp)
        rw [gVal_primary hxy hpp.2, gVal_mul hx hy hpp.2] at h1
        rw [gVal_primary hy hpp.2]
        omega
    · rintro ⟨hvx, hvy⟩ p hp
      rcases mem_union.1 hp with hpxm | hpym
      · have hpp := (mem_gPrimeFactors.1 hpxm).2.1
        have hny : p ∉ gPrimeFactors y := Finset.disjoint_left.1 hdisj hpxm
        rw [gVal_primary hxy hpp.2, gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hy hpp hny, add_zero]
        simpa [gVal_primary hx hpp.2] using hvx p hpxm
      · have hpp := (mem_gPrimeFactors.1 hpym).2.1
        have hnx : p ∉ gPrimeFactors x := Finset.disjoint_right.1 hdisj hpym
        rw [gVal_primary hxy hpp.2, gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hx hpp hnx, zero_add]
        simpa [gVal_primary hy hpp.2] using hvy p hpym
  unfold gMu
  by_cases hsx : gSquarefree (primary x)
  · by_cases hsy : gSquarefree (primary y)
    · have hsxy : gSquarefree (primary (x * y)) := hsf_iff.2 ⟨hsx, hsy⟩
      simp only [hpx, hpy, hpxy, hsx, hsy, hsxy, and_self, ↓reduceIte]
      rw [gPrimeFactors_primary, gPrimeFactors_primary, gPrimeFactors_primary,
        gPrimeFactors_mul hx hy, Finset.card_union_of_disjoint hdisj, pow_add]
    · have hsxy : ¬ gSquarefree (primary (x * y)) := fun h => hsy (hsf_iff.1 h).2
      simp only [hpx, hpy, hpxy, hsx, hsy, hsxy, and_false, and_true, ↓reduceIte, mul_zero]
  · have hsxy : ¬ gSquarefree (primary (x * y)) := fun h => hsx (hsf_iff.1 h).1
    simp only [hpx, hpy, hpxy, hsx, hsxy, and_false, ↓reduceIte, zero_mul]

/-- Euler totient function on ZInt: phi(d) = | (Z[i] / (d))^* |. -/
def gPhi (d : ZInt) : ℕ :=
  if d = 0 then 0
  else ∏ p ∈ gPrimeFactors d, (gnorm p - 1) * gnorm p ^ (gVal d p - 1)

lemma gPhi_zero : gPhi 0 = 0 := by simp [gPhi]

lemma gPhi_one : gPhi 1 = 1 := by simp [gPhi, gPrimeFactors_one]

lemma gPhi_unit_mul {u d : ZInt} (hu : IsUnit u) : gPhi (u * d) = gPhi d := by
  by_cases hd : d = 0
  · subst hd; simp [gPhi]
  · have hud : u * d ≠ 0 := mul_ne_zero hu.ne_zero hd
    simp only [gPhi, hud, hd, ↓reduceIte, gPrimeFactors_unit_mul hu]
    refine prod_congr rfl fun p hp => ?_
    rw [gVal_unit_mul hu hd (mem_gPrimeFactors.1 hp).2.1.2]

lemma gPhi_primary (d : ZInt) : gPhi (primary d) = gPhi d :=
  gPhi_unit_mul (primaryUnit_isUnit d)

lemma gPhi_pos {d : ZInt} (hd : d ≠ 0) : 0 < gPhi d := by
  simp only [gPhi, hd, ↓reduceIte]
  refine Finset.prod_pos fun p hp => ?_
  have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

lemma gPhi_le_gnorm (d : ZInt) : gPhi d ≤ gnorm d := by
  by_cases hd : d = 0
  · subst hd; simp [gPhi, gnorm_zero]
  · simp only [gPhi, hd, ↓reduceIte]
    rw [gnorm_eq_prod_gPrimeFactors hd]
    refine Finset.prod_le_prod fun p hp => ?_
    have hv : 1 ≤ gVal d p :=
      (gVal_pos_iff hd (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
    have h1 : gnorm p - 1 ≤ gnorm p := Nat.sub_le _ _
    calc (gnorm p - 1) * gnorm p ^ (gVal d p - 1)
        ≤ gnorm p * gnorm p ^ (gVal d p - 1) := Nat.mul_le_mul_right _ h1
      _ = gnorm p ^ (gVal d p - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = gnorm p ^ gVal d p := by rw [Nat.sub_add_cancel hv]

lemma gPhi_prime {p : ZInt} (hp : Prime p) : gPhi p = gnorm p - 1 := by
  rw [← gPhi_primary, ← gnorm_primary]
  have hpp := isPrimaryPrime_primary hp
  simp only [gPhi, hpp.2.ne_zero, ↓reduceIte, gPrimeFactors_prime hpp, prod_singleton,
    gVal_self_of_prime hpp.2, Nat.sub_self, pow_zero, mul_one]

lemma gPhi_prime_pow {p : ZInt} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    gPhi (p ^ k) = (gnorm p - 1) * gnorm p ^ (k - 1) := by
  have hpp := isPrimaryPrime_primary hp
  have hpow : gPhi (p ^ k) = gPhi (primary p ^ k) := by
    rcases (primary_associated p).symm with ⟨v, hv⟩
    have hvk : p ^ k * (v : ZInt) ^ k = primary p ^ k := by rw [← mul_pow, hv]
    rw [← hvk, mul_comm, ← Units.val_pow_eq_pow_val, gPhi_unit_mul (v ^ k).isUnit]
  rw [hpow, ← gnorm_primary]
  have hne : primary p ^ k ≠ 0 := pow_ne_zero k hpp.2.ne_zero
  simp only [gPhi, hne, ↓reduceIte, gPrimeFactors_pow hpp.2.ne_zero hk,
    gPrimeFactors_prime hpp, prod_singleton, gVal_pow hpp.2.ne_zero hpp.2 k,
    gVal_self_of_prime hpp.2, mul_one]

lemma gPhi_mul_of_gCoprime {x y : ZInt} (h : gCoprime x y) :
    gPhi (x * y) = gPhi x * gPhi y := by
  obtain ⟨hx, hy, hdisj⟩ := h
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [gPhi, hx, hy, hxy, ↓reduceIte, gPrimeFactors_mul hx hy,
    Finset.prod_union hdisj]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hny : p ∉ gPrimeFactors y := Finset.disjoint_left.1 hdisj hp
    rw [gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hy hpp hny, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have hpp := (mem_gPrimeFactors.1 hp).2.1
    have hnx : p ∉ gPrimeFactors x := Finset.disjoint_right.1 hdisj hp
    rw [gVal_mul hx hy hpp.2, gVal_eq_zero_of_not_mem hx hpp hnx, zero_add]

lemma gPhi_eq_gnorm_mul_prod {d : ZInt} (hd : d ≠ 0) :
    (gPhi d : ℝ) = (gnorm d : ℝ) * ∏ p ∈ gPrimeFactors d, (1 - 1 / (gnorm p : ℝ)) := by
  simp only [gPhi, hd, ↓reduceIte]
  rw [gnorm_eq_prod_gPrimeFactors hd]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := (mem_gPrimeFactors.1 hp).2.1
  have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
  have hv : 1 ≤ gVal d p := (gVal_pos_iff hd hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
  have hnp0 : (gnorm p : ℝ) ≠ 0 := by positivity
  have hpow : (gnorm p : ℝ) ^ gVal d p = (gnorm p : ℝ) * (gnorm p : ℝ) ^ (gVal d p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ, mul_comm]
  rw [hpow, Nat.cast_sub (by omega : 1 ≤ gnorm p), Nat.cast_one]
  field_simp

lemma gPhi_mul_ge {x y : ZInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    gPhi x * gPhi y ≤ gPhi (x * y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  suffices h : ((gPhi x * gPhi y : ℕ) : ℝ) ≤ (gPhi (x * y) : ℝ) by exact_mod_cast h
  rw [Nat.cast_mul, gPhi_eq_gnorm_mul_prod hx, gPhi_eq_gnorm_mul_prod hy,
    gPhi_eq_gnorm_mul_prod hxy, gnorm_mul, Nat.cast_mul, gPrimeFactors_mul hx hy]
  have hprod_le :
      (∏ p ∈ gPrimeFactors x, (1 - 1 / (gnorm p : ℝ))) *
      (∏ p ∈ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ))) ≤
      ∏ p ∈ gPrimeFactors x ∪ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)) := by
    have hsplit := Finset.prod_union_inter (s₁ := gPrimeFactors x) (s₂ := gPrimeFactors y)
      (f := fun p => 1 - 1 / (gnorm p : ℝ))
    rw [← hsplit]
    have hpos_union : 0 ≤ ∏ p ∈ gPrimeFactors x ∪ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hne : gnorm p ≠ 0 := by
        rcases mem_union.1 hp with h1 | h2
        · exact (gnorm_pos_iff p).2 (mem_gPrimeFactors.1 h1).2.1.2.ne_zero |>.ne'
        · exact (gnorm_pos_iff p).2 (mem_gPrimeFactors.1 h2).2.1.2.ne_zero |>.ne'
      have hge1 : (1 : ℝ) ≤ gnorm p := by exact_mod_cast Nat.pos_of_ne_zero hne
      have : 1 / (gnorm p : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hle1_inter : ∏ p ∈ gPrimeFactors x ∩ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
      all_goals
        have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 (mem_inter.1 hp).1).2.1.2
        have hge1 : (1 : ℝ) ≤ gnorm p := by exact_mod_cast (by omega : 1 ≤ gnorm p)
        have hle : 1 / (gnorm p : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        have hpos : (0 : ℝ) ≤ 1 / (gnorm p : ℝ) := by positivity
        linarith
    nlinarith
  calc ((gnorm x : ℝ) * ∏ p ∈ gPrimeFactors x, (1 - 1 / (gnorm p : ℝ))) *
        ((gnorm y : ℝ) * ∏ p ∈ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)))
      = (gnorm x : ℝ) * (gnorm y : ℝ) *
        ((∏ p ∈ gPrimeFactors x, (1 - 1 / (gnorm p : ℝ))) *
         (∏ p ∈ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)))) := by ring
    _ ≤ (gnorm x : ℝ) * (gnorm y : ℝ) *
        ∏ p ∈ gPrimeFactors x ∪ gPrimeFactors y, (1 - 1 / (gnorm p : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

lemma sum_gDivisors_gMu_div_gnorm {d : ZInt} (hd : d ≠ 0) :
    ∑ e ∈ gDivisors d, (gMu e : ℝ) / (gnorm e : ℝ) = (gPhi d : ℝ) / (gnorm d : ℝ) := by
  have hgn0 : (gnorm d : ℝ) ≠ 0 := by
    exact_mod_cast ((gnorm_pos_iff d).2 hd).ne'
  rw [gPhi_eq_gnorm_mul_prod hd, mul_div_cancel_left₀ _ hgn0]
  have hprod : ∏ p ∈ gPrimeFactors d, (1 - 1 / (gnorm p : ℝ)) =
      ∑ s ∈ (gPrimeFactors d).powerset, ((-1 : ℝ) ^ s.card / ∏ p ∈ s, (gnorm p : ℝ)) := by
    have hsub : ∀ p ∈ gPrimeFactors d,
        (1 : ℝ) - 1 / (gnorm p : ℝ) = 1 + (-(1 / (gnorm p : ℝ))) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
  rw [hprod]
  have hfilt : ∑ e ∈ gDivisors d, (gMu e : ℝ) / (gnorm e : ℝ) =
      ∑ e ∈ (gDivisors d).filter gSquarefree,
        ((-1 : ℝ) ^ (gPrimeFactors e).card) / (gnorm e : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (gDivisors d) gSquarefree]
    have hzero : ∑ e ∈ (gDivisors d).filter (fun e => ¬ gSquarefree e),
        (gMu e : ℝ) / (gnorm e : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      simp [gMu, (mem_filter.1 he).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 := (mem_gDivisors.1 (mem_filter.1 he).1).2.1
    have h2 := (mem_filter.1 he).2
    simp [gMu, h1, h2]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun s => primary (∏ p ∈ s, p)) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub_pf : s ⊆ gPrimeFactors d := mem_powerset.1 hs
    have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => (mem_gPrimeFactors.1 (hsub_pf hp)).2.1
    have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hsp p hp).2.ne_zero
    have hdvd_d : primary (∏ p ∈ s, p) ∣ d := by
      rw [(primary_associated _).dvd_iff_dvd_left]
      have hassoc := associated_prod_gPrimeFactors d hd
      rw [hassoc.dvd_iff_dvd_right]
      have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ s, p ^ gVal d p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hp_mem := mem_gPrimeFactors.1 (hsub_pf hp)
        have hv : 1 ≤ gVal d p := (gVal_pos_iff hd hp_mem.2.1.2).2 hp_mem.2.2
        exact dvd_pow_self p (by omega)
      exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset s (gPrimeFactors d) _ hsub_pf)
    refine mem_filter.2 ⟨mem_gDivisors.2 ⟨hd, isPrimary_primary hprod_ne, hdvd_d⟩, ?_⟩
    obtain ⟨hneq, hval⟩ := gSquarefree_prod_of_primaryPrimes hsp
    refine ⟨primary_ne_zero_iff.2 hneq, fun q hq => ?_⟩
    rw [gPrimeFactors_primary] at hq
    rw [gVal_primary hneq (mem_gPrimeFactors.1 hq).2.1.2]
    exact hval q hq
  · intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_coe] at hs1 hs2
    dsimp only at heq
    have hsp1 : ∀ p ∈ s1, IsPrimaryPrime p := fun p hp =>
      (mem_gPrimeFactors.1 (mem_powerset.1 hs1 hp)).2.1
    have hsp2 : ∀ p ∈ s2, IsPrimaryPrime p := fun p hp =>
      (mem_gPrimeFactors.1 (mem_powerset.1 hs2 hp)).2.1
    have h1 : gPrimeFactors (primary (∏ p ∈ s1, p)) = s1 := by
      rw [gPrimeFactors_primary, gPrimeFactors_prod_of_primaryPrimes hsp1]
    have h2 : gPrimeFactors (primary (∏ p ∈ s2, p)) = s2 := by
      rw [gPrimeFactors_primary, gPrimeFactors_prod_of_primaryPrimes hsp2]
    rw [← h1, ← h2, heq]
  · intro e he
    rw [Finset.mem_coe, mem_filter, mem_gDivisors] at he
    rcases he with ⟨⟨_, hpe, hed⟩, hsf⟩
    have hsub_pf : gPrimeFactors e ⊆ gPrimeFactors d := by
      intro p hp
      rw [mem_gPrimeFactors] at hp ⊢
      exact ⟨hd, hp.2.1, dvd_trans hp.2.2 hed⟩
    refine ⟨gPrimeFactors e, Finset.mem_coe.2 (mem_powerset.2 hsub_pf), ?_⟩
    have hassoc := associated_prod_gPrimeFactors e hsf.1
    have hprod_eq : ∏ p ∈ gPrimeFactors e, p ^ gVal e p = ∏ p ∈ gPrimeFactors e, p := by
      refine prod_congr rfl fun p hp => ?_
      have h1 : gVal e p ≤ 1 := hsf.2 p hp
      have h2 : 1 ≤ gVal e p :=
        (gVal_pos_iff hsf.1 (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
      have heq1 : gVal e p = 1 := by omega
      rw [heq1, pow_one]
    rw [hprod_eq] at hassoc
    exact (associated_iff_primary_eq.1 hassoc).symm.trans (primary_eq_self hpe)
  · intro s hs
    have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp =>
      (mem_gPrimeFactors.1 (mem_powerset.1 hs hp)).2.1
    rw [gPrimeFactors_primary, gPrimeFactors_prod_of_primaryPrimes hsp, gnorm_primary]
    have hgn : gnorm (∏ p ∈ s, p) = ∏ p ∈ s, gnorm p := by
      clear hs hsp
      induction s using Finset.induction_on with
      | empty => simp [gnorm_one]
      | @insert a t hat ih => rw [prod_insert hat, prod_insert hat, gnorm_mul, ih]
    rw [hgn]
    push_cast
    rfl

/-- Divisor count function on ZInt (counting primary divisors). -/
def gTau (z : ZInt) : ℕ := (gDivisors z).card

lemma gTau_one : gTau 1 = 1 := by simp [gTau, gDivisors_one]

lemma gTau_unit_mul {u z : ZInt} (hu : IsUnit u) : gTau (u * z) = gTau z := by
  simp [gTau, gDivisors_unit_mul hu]

lemma gTau_primary (z : ZInt) : gTau (primary z) = gTau z :=
  gTau_unit_mul (primaryUnit_isUnit z)

lemma gnorm_prod {ι : Type*} (s : Finset ι) (f : ι → ZInt) :
    gnorm (∏ i ∈ s, f i) = ∏ i ∈ s, gnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [gnorm_one]
  | @insert a t hat ih => rw [prod_insert hat, prod_insert hat, gnorm_mul, ih]

lemma gVal_prod_prime_pows {s : Finset ZInt} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    (e : ZInt → ℕ) {q : ZInt} (hq : IsPrimaryPrime q) :
    gVal (∏ p ∈ s, p ^ e p) q = if q ∈ s then e q else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, notMem_empty, ↓reduceIte]
    by_contra hne
    have hd : q ∣ 1 := (gVal_pos_iff one_ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
    exact hq.2.not_isUnit (isUnit_of_dvd_one hd)
  | @insert a t hat ih =>
    have ha := hs a (mem_insert_self a t)
    have ha_ne : a ^ e a ≠ 0 := pow_ne_zero _ ha.2.ne_zero
    have ht_ne : ∏ p ∈ t, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p (mem_insert_of_mem hp)).2.ne_zero
    rw [prod_insert hat, gVal_mul ha_ne ht_ne hq.2,
      ih (fun p hp => hs p (mem_insert_of_mem hp)), gVal_pow ha.2.ne_zero hq.2]
    by_cases hqa : q = a
    · subst hqa
      simp only [mem_insert_self, ↓reduceIte, hat, add_zero, gVal_self_of_prime ha.2, mul_one]
    · have hval_a : gVal a q = 0 := by
        by_contra hne
        have hd : q ∣ a := (gVal_pos_iff ha.2.ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
        exact primaryPrime_not_dvd_of_ne hq ha hqa hd
      rw [hval_a, mul_zero, zero_add]
      simp [hqa]

lemma gTau_eq_prod_gPrimeFactors {z : ZInt} (hz : z ≠ 0) :
    gTau z = ∏ p ∈ gPrimeFactors z, (gVal z p + 1) := by
  unfold gTau
  let S := Fintype.piFinset (fun p : gPrimeFactors z => Finset.range (gVal z p.1 + 1))
  have hcardS : S.card = ∏ p ∈ gPrimeFactors z, (gVal z p + 1) := by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_range]
    exact Finset.prod_coe_sort (gPrimeFactors z) (fun p => gVal z p + 1)
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun f _ => primary (∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f p)) ?_ ?_ ?_
  · intro f hf
    have hsp : ∀ p ∈ gPrimeFactors z, IsPrimaryPrime p := fun p hp => (mem_gPrimeFactors.1 hp).2.1
    have hprod_ne : ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (hsp p.1 p.2).2.ne_zero
    have hdvd : primary (∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f p) ∣ z := by
      rw [(primary_associated _).dvd_iff_dvd_left]
      rw [(associated_prod_gPrimeFactors z hz).dvd_iff_dvd_right]
      have hattach : ∏ p ∈ gPrimeFactors z, p ^ gVal z p =
          ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ gVal z p.1 := by
        exact (Finset.prod_attach (gPrimeFactors z) (fun p => p ^ gVal z p)).symm
      rw [hattach]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
      have hle : f p < gVal z p.1 + 1 := mem_range.1 (Fintype.mem_piFinset.1 hf p)
      exact pow_dvd_pow p.1 (by omega)
    exact mem_gDivisors.2 ⟨hz, isPrimary_primary hprod_ne, hdvd⟩
  · intro f1 hf1 f2 hf2 heq
    have hsp : ∀ p ∈ gPrimeFactors z, IsPrimaryPrime p := fun p hp => (mem_gPrimeFactors.1 hp).2.1
    let g1 : ZInt → ℕ := fun p => if h : p ∈ gPrimeFactors z then f1 ⟨p, h⟩ else 0
    let g2 : ZInt → ℕ := fun p => if h : p ∈ gPrimeFactors z then f2 ⟨p, h⟩ else 0
    have hrew1 : ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f1 p = ∏ p ∈ gPrimeFactors z, p ^ g1 p := by
      rw [← Finset.prod_attach (gPrimeFactors z) (fun p => p ^ g1 p)]
      refine prod_congr rfl fun p _ => by simp [g1, p.2]
    have hrew2 : ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f2 p = ∏ p ∈ gPrimeFactors z, p ^ g2 p := by
      rw [← Finset.prod_attach (gPrimeFactors z) (fun p => p ^ g2 p)]
      refine prod_congr rfl fun p _ => by simp [g2, p.2]
    rw [hrew1, hrew2] at heq
    have hne1 : ∏ p ∈ gPrimeFactors z, p ^ g1 p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hsp p hp).2.ne_zero
    have hne2 : ∏ p ∈ gPrimeFactors z, p ^ g2 p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hsp p hp).2.ne_zero
    ext ⟨q, hq⟩
    have hv := congrArg (fun w => gVal w q) heq
    rw [gVal_primary hne1 (hsp q hq).2, gVal_primary hne2 (hsp q hq).2,
      gVal_prod_prime_pows hsp g1 (hsp q hq), gVal_prod_prime_pows hsp g2 (hsp q hq)] at hv
    simpa [g1, g2, hq] using hv
  · intro d hd
    rw [mem_gDivisors] at hd
    rcases hd with ⟨_, hpd, hdz⟩
    have hd0 : d ≠ 0 := isPrimary_ne_zero hpd
    let f : gPrimeFactors z → ℕ := fun p => gVal d p.1
    have hfS : f ∈ S := by
      rw [Fintype.mem_piFinset]
      intro ⟨p, hp⟩
      rw [mem_range]
      have hpp := (mem_gPrimeFactors.1 hp).2.1
      have hle : gVal d p ≤ gVal z p :=
        (pow_dvd_iff_le_gVal hz hpp.2 (gVal d p)).1 (dvd_trans (pow_gVal_dvd hd0 hpp.2) hdz)
      dsimp only [f]
      omega
    refine ⟨f, hfS, ?_⟩
    have hsub : gPrimeFactors d ⊆ gPrimeFactors z := by
      intro p hp
      rw [mem_gPrimeFactors] at hp ⊢
      exact ⟨hz, hp.2.1, dvd_trans hp.2.2 hdz⟩
    have hprod_eq : ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f p =
        ∏ p ∈ gPrimeFactors d, p ^ gVal d p := by
      have h1 : ∏ p ∈ (gPrimeFactors z).attach, p.1 ^ f p =
          ∏ p ∈ gPrimeFactors z, p ^ gVal d p :=
        Finset.prod_attach (gPrimeFactors z) (fun p => p ^ gVal d p)
      rw [h1]
      symm
      refine Finset.prod_subset hsub fun p hpz hpnot => ?_
      have hv0 := gVal_eq_zero_of_not_mem hd0 (mem_gPrimeFactors.1 hpz).2.1 hpnot
      rw [hv0, pow_zero]
    rw [hprod_eq]
    exact (associated_iff_primary_eq.1 (associated_prod_gPrimeFactors d hd0)).symm.trans
      (primary_eq_self hpd)

lemma gTau_mul_le {x y : ZInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    gTau (x * y) ≤ gTau x * gTau y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [gTau_eq_prod_gPrimeFactors hxy, gTau_eq_prod_gPrimeFactors hx, gTau_eq_prod_gPrimeFactors hy,
    gPrimeFactors_mul hx hy]
  have hrx : ∏ p ∈ gPrimeFactors x, (gVal x p + 1) =
      ∏ p ∈ gPrimeFactors x ∪ gPrimeFactors y, (gVal x p + 1) := by
    refine Finset.prod_subset Finset.subset_union_left fun p hp hnx => ?_
    have hpp : IsPrimaryPrime p := by
      rcases mem_union.1 hp with h1 | h2
      · exact absurd h1 hnx
      · exact (mem_gPrimeFactors.1 h2).2.1
    rw [gVal_eq_zero_of_not_mem hx hpp hnx]; rfl
  have hry : ∏ p ∈ gPrimeFactors y, (gVal y p + 1) =
      ∏ p ∈ gPrimeFactors x ∪ gPrimeFactors y, (gVal y p + 1) := by
    refine Finset.prod_subset Finset.subset_union_right fun p hp hny => ?_
    have hpp : IsPrimaryPrime p := by
      rcases mem_union.1 hp with h1 | h2
      · exact (mem_gPrimeFactors.1 h1).2.1
      · exact absurd h2 hny
    rw [gVal_eq_zero_of_not_mem hy hpp hny]; rfl
  rw [hrx, hry, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpp : IsPrimaryPrime p := by
    rcases mem_union.1 hp with h1 | h2
    · exact (mem_gPrimeFactors.1 h1).2.1
    · exact (mem_gPrimeFactors.1 h2).2.1
  rw [gVal_mul hx hy hpp.2]
  nlinarith

lemma primary_mul_cofactor {z d : ZInt} (hd : d ∈ gDivisors z) :
    primary (d * primary (z / d)) = primary z := by
  rcases mem_gDivisors.1 hd with ⟨_, hpd, hdz⟩
  rw [primary_mul_primary_right, EuclideanDomain.mul_div_cancel' (isPrimary_ne_zero hpd) hdz]

lemma cofactor_mem_gDivisors {z d : ZInt} (hd : d ∈ gDivisors z) :
    primary (z / d) ∈ gDivisors z := by
  rcases mem_gDivisors.1 hd with ⟨hz, hpd, hdz⟩
  have hdiv_eq : d * (z / d) = z := EuclideanDomain.mul_div_cancel' (isPrimary_ne_zero hpd) hdz
  have hq0 : z / d ≠ 0 := fun h0 => hz (by rw [← hdiv_eq, h0, mul_zero])
  refine mem_gDivisors.2 ⟨hz, isPrimary_primary hq0, ?_⟩
  rw [(primary_associated _).dvd_iff_dvd_left]
  exact ⟨d, by rw [mul_comm, hdiv_eq]⟩

/-- von Mangoldt function on primary Gaussian integers. -/
def gLambda (z : ZInt) : ℝ :=
  ∑ p ∈ gPrimeFactors z, if z = primary (p ^ gVal z p) then Real.log (gnorm p) else 0

lemma gLambda_nonneg (z : ZInt) : 0 ≤ gLambda z := by
  unfold gLambda
  refine Finset.sum_nonneg fun p hp => ?_
  split_ifs
  · have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm p))
  · exact le_rfl

lemma gLambda_one : gLambda 1 = 0 := by
  simp [gLambda, gPrimeFactors_one]

lemma gLambda_zero : gLambda 0 = 0 := by
  simp [gLambda, gPrimeFactors, gDivisors]

lemma gLambda_eq_zero_of_not_isPrimary {z : ZInt} (hz : ¬ IsPrimary z) :
    gLambda z = 0 := by
  unfold gLambda
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpp := (mem_gPrimeFactors.1 hp).2.1
  have hne : p ^ gVal z p ≠ 0 := pow_ne_zero _ hpp.2.ne_zero
  have hneq : z ≠ primary (p ^ gVal z p) := fun h => hz (h ▸ isPrimary_primary hne)
  simp [hneq]

lemma gLambda_prime_pow {p : ZInt} (hp : IsPrimaryPrime p) {k : ℕ} (hk : 1 ≤ k) :
    gLambda (primary (p ^ k)) = Real.log (gnorm p) := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.2.ne_zero
  unfold gLambda
  rw [gPrimeFactors_primary, gPrimeFactors_pow hp.2.ne_zero hk, gPrimeFactors_prime hp,
    Finset.sum_singleton, gVal_primary hne hp.2, gVal_pow hp.2.ne_zero hp.2 k,
    gVal_self_of_prime hp.2, mul_one]
  simp

lemma gLambda_prime {p : ZInt} (hp : IsPrimaryPrime p) :
    gLambda p = Real.log (gnorm p) := by
  have h := gLambda_prime_pow hp (k := 1) le_rfl
  simpa [pow_one, primary_eq_self hp.1] using h

lemma sum_gDivisors_gLambda {z : ZInt} (hz : z ≠ 0) :
    ∑ d ∈ gDivisors z, gLambda d = Real.log (gnorm z) := by
  have hgn : Real.log (gnorm z) = ∑ p ∈ gPrimeFactors z, (gVal z p : ℝ) * Real.log (gnorm p) := by
    rw [gnorm_eq_prod_gPrimeFactors hz, Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by push_cast; rw [Real.log_pow]
    · intro p hp
      have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
      exact_mod_cast (pow_pos (by omega : 0 < gnorm p) (gVal z p)).ne'
  rw [hgn]
  unfold gLambda
  -- Swap sum over d in gDivisors z and p in gPrimeFactors d (subset of gPrimeFactors z)
  have hswap : ∑ d ∈ gDivisors z,
      ∑ p ∈ gPrimeFactors d, (if d = primary (p ^ gVal d p) then Real.log (gnorm p) else 0) =
      ∑ p ∈ gPrimeFactors z, ∑ d ∈ gDivisors z,
        if p ∈ gPrimeFactors d ∧ d = primary (p ^ gVal d p) then Real.log (gnorm p) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsub : gPrimeFactors d ⊆ gPrimeFactors z := by
      intro p hp
      rw [mem_gPrimeFactors] at hp ⊢
      exact ⟨hz, hp.2.1, dvd_trans hp.2.2 (mem_gDivisors.1 hd).2.2⟩
    have h1 :
        ∑ x ∈ gPrimeFactors d,
          (if x ∈ gPrimeFactors d ∧ d = primary (x ^ gVal d x) then Real.log (gnorm x) else 0) =
        ∑ x ∈ gPrimeFactors z,
          (if x ∈ gPrimeFactors d ∧ d = primary (x ^ gVal d x) then Real.log (gnorm x) else 0) :=
      Finset.sum_subset hsub fun x _ hx => by simp [hx]
    rw [← h1]
    refine Finset.sum_congr rfl fun p hp => by simp [hp]
  rw [hswap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := (mem_gPrimeFactors.1 hp).2.1
  have hinner :
      (gDivisors z).filter (fun d => p ∈ gPrimeFactors d ∧ d = primary (p ^ gVal d p)) =
      (Finset.Icc 1 (gVal z p)).image (fun k => primary (p ^ k)) := by
    ext d
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨hd, hpd, hdeq⟩
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hd).2.1
      have hk1 : 1 ≤ gVal d p :=
        (gVal_pos_iff hd0 hpp.2).2 (mem_gPrimeFactors.1 hpd).2.2
      have hk2 : gVal d p ≤ gVal z p :=
        (pow_dvd_iff_le_gVal hz hpp.2 (gVal d p)).1
          (dvd_trans (pow_gVal_dvd hd0 hpp.2) (mem_gDivisors.1 hd).2.2)
      exact ⟨gVal d p, ⟨hk1, hk2⟩, hdeq.symm⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hne : p ^ k ≠ 0 := pow_ne_zero k hpp.2.ne_zero
      have hpk_dvd : primary (p ^ k) ∣ z := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        exact (pow_dvd_iff_le_gVal hz hpp.2 k).2 hk2
      have hv : gVal (primary (p ^ k)) p = k := by
        rw [gVal_primary hne hpp.2, gVal_pow hpp.2.ne_zero hpp.2 k, gVal_self_of_prime hpp.2, mul_one]
      refine ⟨mem_gDivisors.2 ⟨hz, isPrimary_primary hne, hpk_dvd⟩, ?_, by rw [hv]⟩
      rw [gPrimeFactors_primary, gPrimeFactors_pow hpp.2.ne_zero hk1, gPrimeFactors_prime hpp]
      exact mem_singleton_self p
  rw [← Finset.sum_filter, hinner, Finset.sum_image]
  · simp [Nat.card_Icc]
  · intro k1 hk1 k2 hk2 heq
    have hk1' := (mem_Icc.1 (Finset.mem_coe.1 hk1)).1
    have hk2' := (mem_Icc.1 (Finset.mem_coe.1 hk2)).1
    have hne1 : p ^ k1 ≠ 0 := pow_ne_zero k1 hpp.2.ne_zero
    have hne2 : p ^ k2 ≠ 0 := pow_ne_zero k2 hpp.2.ne_zero
    have hv := congrArg (fun w => gVal w p) heq
    rw [gVal_primary hne1 hpp.2, gVal_primary hne2 hpp.2,
      gVal_pow hpp.2.ne_zero hpp.2 k1, gVal_pow hpp.2.ne_zero hpp.2 k2,
      gVal_self_of_prime hpp.2, mul_one, mul_one] at hv
    exact hv

lemma gLambda_le_log_gnorm {z : ZInt} (hz : z ≠ 0) :
    gLambda z ≤ Real.log (gnorm z) := by
  by_cases hprim : IsPrimary z
  · rw [← sum_gDivisors_gLambda hz]
    exact Finset.single_le_sum (fun d _ => gLambda_nonneg d)
      (mem_gDivisors.2 ⟨hz, hprim, dvd_refl z⟩)
  · rw [gLambda_eq_zero_of_not_isPrimary hprim]
    exact Real.log_nonneg (by exact_mod_cast (gnorm_pos_iff z).2 hz)

lemma gnorm_div_gPhi_le_gTau {d : ZInt} (hd : d ≠ 0) :
    (gnorm d : ℝ) / (gPhi d : ℝ) ≤ (gTau d : ℝ) := by
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  rw [div_le_iff₀ hphi_pos, gPhi_eq_gnorm_mul_prod hd, gTau_eq_prod_gPrimeFactors hd, Nat.cast_prod]
  have hprod_ge : (1 : ℝ) ≤
      (∏ p ∈ gPrimeFactors d, (1 - 1 / (gnorm p : ℝ))) *
      (∏ p ∈ gPrimeFactors d, ((gVal d p + 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ p ∈ gPrimeFactors d,
        (1 : ℝ) ≤ (1 - 1 / (gnorm p : ℝ)) * ((gVal d p + 1 : ℕ) : ℝ) := by
      intro p hp
      have hpp := (mem_gPrimeFactors.1 hp).2.1
      have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      have hv : 1 ≤ gVal d p := (gVal_pos_iff hd hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
      have hnp_ge2 : (2 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast h2
      have hval_ge2 : (2 : ℝ) ≤ ((gVal d p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ gVal d p + 1)
      have hinv_le : 1 / (gnorm p : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hnp_ge2
      have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / (gnorm p : ℝ) := by linarith
      nlinarith
    generalize hs : gPrimeFactors d = s at hfactor ⊢
    clear hs hd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have ha := hfactor a (mem_insert_self a t)
      have ht := ih (fun p hp => hfactor p (mem_insert_of_mem hp))
      nlinarith
  have hgn0 : (0 : ℝ) ≤ (gnorm d : ℝ) := Nat.cast_nonneg _
  calc (gnorm d : ℝ) = (gnorm d : ℝ) * 1 := (mul_one _).symm
    _ ≤ (gnorm d : ℝ) * ((∏ p ∈ gPrimeFactors d, (1 - 1 / (gnorm p : ℝ))) *
          (∏ p ∈ gPrimeFactors d, ((gVal d p + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_ge hgn0
    _ = (∏ p ∈ gPrimeFactors d, ((gVal d p + 1 : ℕ) : ℝ)) *
          ((gnorm d : ℝ) * ∏ p ∈ gPrimeFactors d, (1 - 1 / (gnorm p : ℝ))) := by ring


end
end Zneg2Chen
