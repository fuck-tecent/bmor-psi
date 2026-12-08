import Mathlib

namespace GaussianChen

noncomputable section

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Basic norm, units, and primary Gaussian integers -/

/-- The natural-number norm of a Gaussian integer: re^2 + im^2. -/
def gnorm (z : GaussianInt) : ℕ := z.norm.natAbs

lemma gnorm_nonneg_int (z : GaussianInt) : 0 ≤ z.norm := by
  simp only [Zsqrtd.norm_def]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma gnorm_coe_int (z : GaussianInt) : (gnorm z : ℤ) = z.norm :=
  Int.natAbs_of_nonneg (gnorm_nonneg_int z)

lemma gnorm_eq_int (z : GaussianInt) : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [gnorm_coe_int, Zsqrtd.norm_def]
  ring

lemma gnorm_eq_real (z : GaussianInt) : (gnorm z : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
  exact_mod_cast gnorm_eq_int z

lemma gnorm_zero : gnorm 0 = 0 := by
  simp [gnorm, Zsqrtd.norm_def]

lemma gnorm_one : gnorm 1 = 1 := by
  simp [gnorm, Zsqrtd.norm_def]

lemma gnorm_neg (z : GaussianInt) : gnorm (-z) = gnorm z := by
  have h : (gnorm (-z) : ℤ) = (gnorm z : ℤ) := by
    rw [gnorm_eq_int, gnorm_eq_int]; simp
  exact Int.ofNat.inj h

lemma gnorm_mul (x y : GaussianInt) : gnorm (x * y) = gnorm x * gnorm y := by
  have h : (gnorm (x * y) : ℤ) = ((gnorm x * gnorm y : ℕ) : ℤ) := by
    rw [Nat.cast_mul, gnorm_coe_int, gnorm_coe_int, gnorm_coe_int, Zsqrtd.norm_mul]
  exact Int.ofNat.inj h

lemma gnorm_pow (x : GaussianInt) (k : ℕ) : gnorm (x ^ k) = gnorm x ^ k := by
  induction k with
  | zero => simp [gnorm_one]
  | succ k ih => rw [pow_succ, pow_succ, gnorm_mul, ih]

lemma gnorm_natCast (n : ℕ) : gnorm (n : GaussianInt) = n ^ 2 := by
  have h : (gnorm (n : GaussianInt) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    rw [gnorm_eq_int]; simp [sq]
  exact Int.ofNat.inj h

lemma gnorm_intCast (a : ℤ) : gnorm (a : GaussianInt) = a.natAbs ^ 2 := by
  have h : (gnorm (a : GaussianInt) : ℤ) = ((a.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [gnorm_eq_int]; simp [sq]
  exact Int.ofNat.inj h

lemma gnorm_eq_zero_iff (z : GaussianInt) : gnorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : z.re ^ 2 + z.im ^ 2 = 0 := by
      have := gnorm_eq_int z
      omega
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Zsqrtd.ext hre him
  · rintro rfl
    exact gnorm_zero

lemma gnorm_pos_iff (z : GaussianInt) : 0 < gnorm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, gnorm_eq_zero_iff]

lemma gnorm_dvd_of_dvd {x y : GaussianInt} (h : x ∣ y) : gnorm x ∣ gnorm y := by
  rcases h with ⟨k, rfl⟩
  exact ⟨gnorm k, gnorm_mul x k⟩

lemma gnorm_le_of_dvd {x y : GaussianInt} (hy : y ≠ 0) (h : x ∣ y) : gnorm x ≤ gnorm y :=
  Nat.le_of_dvd ((gnorm_pos_iff y).2 hy) (gnorm_dvd_of_dvd h)

/-- The imaginary unit in GaussianInt. -/
def gi : GaussianInt := ⟨0, 1⟩

lemma gi_sq : gi * gi = -1 := by
  apply Zsqrtd.ext <;> simp [gi]

lemma gnorm_gi : gnorm gi = 1 := by
  simp [gnorm, gi, Zsqrtd.norm_def]

/-- The 4 units of GaussianInt. -/
def gUnits : Finset GaussianInt := {1, -1, gi, -gi}

lemma card_gUnits : gUnits.card = 4 := by
  decide

lemma isUnit_iff_gnorm_eq_one (z : GaussianInt) : IsUnit z ↔ gnorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : gnorm (u : GaussianInt) * gnorm (u.inv : GaussianInt) = 1 := by
      rw [← gnorm_mul, Units.val_inv, gnorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h
    have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := gnorm_eq_int z
      omega
    have hmul : z * ⟨z.re, -z.im⟩ = 1 := by
      apply Zsqrtd.ext
      · simp; linarith
      · simp; ring
    exact isUnit_iff_exists_inv.2 ⟨⟨z.re, -z.im⟩, hmul⟩

lemma mem_gUnits_iff (u : GaussianInt) : u ∈ gUnits ↔ IsUnit u := by
  rw [isUnit_iff_gnorm_eq_one]
  constructor
  · intro hu
    simp only [gUnits, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [gnorm, gi, Zsqrtd.norm_def]
  · intro h
    have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := gnorm_eq_int u
      omega
    have hre_bd : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith
    have him_bd : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
    have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
    have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
    simp only [gUnits, mem_insert, mem_singleton]
    rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
    · exfalso; rw [hr, hi] at h1; norm_num at h1
    · right; left; exact Zsqrtd.ext hr hi
    · exfalso; rw [hr, hi] at h1; norm_num at h1
    · right; right; right; exact Zsqrtd.ext hr hi
    · exfalso; rw [hr, hi] at h1; norm_num at h1
    · right; right; left; exact Zsqrtd.ext hr hi
    · exfalso; rw [hr, hi] at h1; norm_num at h1
    · left; exact Zsqrtd.ext hr hi
    · exfalso; rw [hr, hi] at h1; norm_num at h1

lemma gnorm_unit {u : GaussianInt} (hu : IsUnit u) : gnorm u = 1 :=
  (isUnit_iff_gnorm_eq_one u).1 hu

/-- Canonical first-quadrant representative of a nonzero ideal in Z[i]: re > 0 and im >= 0. -/
def IsPrimary (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

instance : DecidablePred IsPrimary := fun z =>
  inferInstanceAs (Decidable (0 < z.re ∧ 0 ≤ z.im))

/-- A primary Gaussian prime: IsPrimary p and Prime p. -/
def IsPrimaryPrime (p : GaussianInt) : Prop := IsPrimary p ∧ Prime p

lemma isPrimary_ne_zero {z : GaussianInt} (hz : IsPrimary z) : z ≠ 0 := by
  intro h; subst h; exact lt_irrefl 0 hz.1

lemma isPrimary_one : IsPrimary 1 := by
  exact ⟨by simp, by simp⟩

lemma isPrimary_natCast {n : ℕ} (hn : 0 < n) : IsPrimary (n : GaussianInt) := by
  exact ⟨by simpa, by simp⟩

/-- Choose the unit u in gUnits that rotates a nonzero Gaussian integer into the primary quadrant. -/
def primaryUnit (z : GaussianInt) : GaussianInt :=
  if 0 < z.re ∧ 0 ≤ z.im then 1
  else if z.re ≤ 0 ∧ 0 < z.im then -gi
  else if z.re < 0 ∧ z.im ≤ 0 then -1
  else if 0 ≤ z.re ∧ z.im < 0 then gi
  else 1

/-- The unique primary associate of a nonzero Gaussian integer (and 0 for 0). -/
def primary (z : GaussianInt) : GaussianInt := primaryUnit z * z

lemma primaryUnit_mem_gUnits (z : GaussianInt) : primaryUnit z ∈ gUnits := by
  unfold primaryUnit
  split_ifs <;> simp [gUnits]

lemma primaryUnit_isUnit (z : GaussianInt) : IsUnit (primaryUnit z) :=
  (mem_gUnits_iff _).1 (primaryUnit_mem_gUnits z)

lemma gnorm_primary (z : GaussianInt) : gnorm (primary z) = gnorm z := by
  rw [primary, gnorm_mul, gnorm_unit (primaryUnit_isUnit z), one_mul]

lemma primary_zero : primary 0 = 0 := by
  simp [primary]

lemma primary_associated (z : GaussianInt) : Associated (primary z) z := by
  obtain ⟨u, hu⟩ := primaryUnit_isUnit z
  refine ⟨u⁻¹, ?_⟩
  rw [primary, ← hu, mul_comm, ← mul_assoc]
  simp

lemma isPrimary_primary {z : GaussianInt} (hz : z ≠ 0) : IsPrimary (primary z) := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Zsqrtd.ext h.1 h.2)
  unfold primary primaryUnit
  split_ifs with h1 h2 h3 h4
  · simpa [IsPrimary] using h1
  · refine ⟨?_, ?_⟩ <;> simp [gi] <;> omega
  · refine ⟨?_, ?_⟩ <;> simp <;> omega
  · refine ⟨?_, ?_⟩ <;> simp [gi] <;> omega
  · exfalso; omega

lemma primary_unique {x y : GaussianInt} (hx : IsPrimary x) (hy : IsPrimary y)
    (hassoc : Associated x y) : x = y := by
  rcases hassoc with ⟨u, hu⟩
  have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
  simp only [gUnits, mem_insert, mem_singleton] at hu_mem
  have hx1 := hx.1; have hx2 := hx.2
  have hy1 := hy.1; have hy2 := hy.2
  rcases hu_mem with h | h | h | h
  · rw [h, mul_one] at hu; exact hu
  · rw [h] at hu
    have hre := congrArg Zsqrtd.re hu
    simp at hre; omega
  · rw [h] at hu
    have hre := congrArg Zsqrtd.re hu
    have him := congrArg Zsqrtd.im hu
    simp [gi] at hre him; omega
  · rw [h] at hu
    have him := congrArg Zsqrtd.im hu
    simp [gi] at him; omega

lemma primary_eq_self {z : GaussianInt} (hz : IsPrimary z) : primary z = z :=
  primary_unique (isPrimary_primary (isPrimary_ne_zero hz)) hz (primary_associated z)

lemma associated_iff_primary_eq {x y : GaussianInt} : Associated x y ↔ primary x = primary y := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := (associated_zero_iff_eq_zero y).1 h.symm
      subst hy; rfl
    · have hy : y ≠ 0 := fun hy0 => hx ((associated_zero_iff_eq_zero x).1 (hy0 ▸ h))
      exact primary_unique (isPrimary_primary hx) (isPrimary_primary hy)
        ((primary_associated x).trans (h.trans (primary_associated y).symm))
  · intro h
    exact (primary_associated x).symm.trans (h ▸ primary_associated y)

lemma primary_mul_unit {z u : GaussianInt} (hu : IsUnit u) : primary (u * z) = primary z := by
  rw [← associated_iff_primary_eq]
  rcases hu with ⟨v, rfl⟩
  exact ⟨v⁻¹, by rw [mul_comm, ← mul_assoc]; simp⟩

lemma primary_mul_comm (x y : GaussianInt) : primary (x * y) = primary (y * x) := by
  rw [mul_comm]

lemma primary_mul_primary_left (x y : GaussianInt) : primary (primary x * y) = primary (x * y) := by
  rw [← associated_iff_primary_eq]
  exact (primary_associated x).mul_right y

lemma primary_mul_primary_right (x y : GaussianInt) : primary (x * primary y) = primary (x * y) := by
  rw [mul_comm x (primary y), primary_mul_primary_left, mul_comm]

lemma primary_eq_one_iff_isUnit {z : GaussianInt} : primary z = 1 ↔ IsUnit z := by
  rw [← primary_eq_self isPrimary_one, ← associated_iff_primary_eq, associated_one_iff_isUnit]

lemma prime_primary_iff {z : GaussianInt} : Prime (primary z) ↔ Prime z :=
  (primary_associated z).prime_iff

lemma isPrimaryPrime_primary {z : GaussianInt} (hz : Prime z) : IsPrimaryPrime (primary z) :=
  ⟨isPrimary_primary hz.ne_zero, prime_primary_iff.2 hz⟩

lemma unit_mul_primary_inj {u1 u2 x1 x2 : GaussianInt}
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

/-! ### Part 2: Finite balls of Gaussian integers and exact 4-to-1 primary bijection -/

/-- All Gaussian integers of norm at most X. -/
def gBall (X : ℕ) : Finset GaussianInt :=
  let R : ℤ := Nat.sqrt X
  ((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).image (fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))
    |>.filter (fun z => gnorm z ≤ X)

lemma mem_gBall {X : ℕ} {z : GaussianInt} : z ∈ gBall X ↔ gnorm z ≤ X := by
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
          push_cast; linarith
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
          push_cast; linarith
        exact_mod_cast h4
      have habs : z.im.natAbs ≤ Nat.sqrt X := Nat.le_sqrt.2 (by simpa [sq] using hsq)
      have hcast : |z.im| ≤ (Nat.sqrt X : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs
      exact abs_le.1 hcast

/-- Nonzero Gaussian integers of norm at most X. -/
def gBallPos (X : ℕ) : Finset GaussianInt := (gBall X).filter (fun z => z ≠ 0)

/-- Primary Gaussian integers of norm at most X. -/
def gPrimaryBall (X : ℕ) : Finset GaussianInt := (gBall X).filter IsPrimary

/-- Primary Gaussian primes of norm at most X. -/
def gPrimaryPrimes (X : ℕ) : Finset GaussianInt := (gPrimaryBall X).filter Prime

/-- All Gaussian primes of norm at most X. -/
def gPrimeBall (X : ℕ) : Finset GaussianInt := (gBall X).filter Prime

lemma mem_gBallPos {X : ℕ} {z : GaussianInt} : z ∈ gBallPos X ↔ z ≠ 0 ∧ gnorm z ≤ X := by
  simp [gBallPos, mem_gBall, and_comm]

lemma mem_gPrimaryBall {X : ℕ} {z : GaussianInt} : z ∈ gPrimaryBall X ↔ IsPrimary z ∧ gnorm z ≤ X := by
  simp [gPrimaryBall, mem_gBall, and_comm]

lemma mem_gPrimaryPrimes {X : ℕ} {z : GaussianInt} :
    z ∈ gPrimaryPrimes X ↔ IsPrimaryPrime z ∧ gnorm z ≤ X := by
  simp [gPrimaryPrimes, mem_gPrimaryBall, IsPrimaryPrime, and_assoc, and_left_comm, and_comm]

lemma mem_gPrimeBall {X : ℕ} {z : GaussianInt} : z ∈ gPrimeBall X ↔ Prime z ∧ gnorm z ≤ X := by
  simp [gPrimeBall, mem_gBall, and_comm]

lemma sum_gBallPos_eq_sum_units_primary {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : GaussianInt → M) :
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
    refine ⟨((u⁻¹ : GaussianIntˣ), primary z), ?_, ?_⟩
    · rw [Finset.mem_coe]
      simp only [mem_product, mem_gUnits_iff, mem_gPrimaryBall]
      exact ⟨u⁻¹.isUnit, isPrimary_primary hz.1, by rw [gnorm_primary]; exact hz.2⟩
    · simp only [primary, ← hu]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro _ _; rfl

lemma sum_gPrimeBall_eq_sum_units_primary {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : GaussianInt → M) :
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
    refine ⟨((u⁻¹ : GaussianIntˣ), primary p), ?_, ?_⟩
    · rw [Finset.mem_coe]
      simp only [mem_product, mem_gUnits_iff, mem_gPrimaryPrimes]
      exact ⟨u⁻¹.isUnit, isPrimaryPrime_primary hp.1, by rw [gnorm_primary]; exact hp.2⟩
    · simp only [primary, ← hu]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro _ _; rfl

lemma card_gBallPos (X : ℕ) : (gBallPos X).card = 4 * (gPrimaryBall X).card := by
  have h := sum_gBallPos_eq_sum_units_primary X (fun _ => (1 : ℕ))
  simp [card_gUnits] at h
  exact h

lemma card_gPrimeBall (X : ℕ) : (gPrimeBall X).card = 4 * (gPrimaryPrimes X).card := by
  have h := sum_gPrimeBall_eq_sum_units_primary X (fun _ => (1 : ℕ))
  simp [card_gUnits] at h
  exact h

/-! ### Part 3: Divisors, unique primary factorization, gMu, gPhi, gLambda -/

/-- All primary divisors of a Gaussian integer z (empty if z = 0). -/
def gDivisors (z : GaussianInt) : Finset GaussianInt :=
  if z = 0 then ∅ else (gPrimaryBall (gnorm z)).filter (fun d => d ∣ z)

lemma mem_gDivisors {z d : GaussianInt} :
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

lemma gDivisors_unit_mul {u z : GaussianInt} (hu : IsUnit u) :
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
def gPrimeFactors (z : GaussianInt) : Finset GaussianInt :=
  (gDivisors z).filter Prime

lemma mem_gPrimeFactors {z p : GaussianInt} :
    p ∈ gPrimeFactors z ↔ z ≠ 0 ∧ IsPrimaryPrime p ∧ p ∣ z := by
  simp only [gPrimeFactors, mem_filter, mem_gDivisors, IsPrimaryPrime]
  tauto

lemma gPrimeFactors_one : gPrimeFactors 1 = ∅ := by
  ext p
  rw [mem_gPrimeFactors]
  simp only [notMem_empty, iff_false, not_and]
  intro _ hpp hd
  exact hpp.2.not_isUnit (isUnit_of_dvd_one hd)

lemma gPrimeFactors_unit_mul {u z : GaussianInt} (hu : IsUnit u) :
    gPrimeFactors (u * z) = gPrimeFactors z := by
  simp [gPrimeFactors, gDivisors_unit_mul hu]

lemma gPrimeFactors_mul {x y : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) :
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

lemma gPrimeFactors_prime {p : GaussianInt} (hp : IsPrimaryPrime p) :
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
def gVal (z p : GaussianInt) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)).max'
      ⟨0, by simp⟩
  else 0

lemma pow_gVal_dvd {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) :
    p ^ gVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  have hg : gVal z p = ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
    simp [gVal, hcond]
  rw [hg]
  have hmem := Finset.max'_mem ((Finset.range (gnorm z + 1)).filter (fun k => p ^ k ∣ z)) ⟨0, by simp⟩
  exact (mem_filter.1 hmem).2

lemma gnorm_prime_ge_two {p : GaussianInt} (hp : Prime p) : 2 ≤ gnorm p := by
  have h0 : gnorm p ≠ 0 := (gnorm_eq_zero_iff p).not.2 hp.ne_zero
  have h1 : gnorm p ≠ 1 := (isUnit_iff_gnorm_eq_one p).not.1 hp.not_isUnit
  omega

lemma pow_dvd_iff_le_gVal {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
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

lemma not_pow_succ_gVal_dvd {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) :
    ¬ p ^ (gVal z p + 1) ∣ z := by
  rw [pow_dvd_iff_le_gVal hz hp]
  omega

lemma gVal_pos_iff {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) :
    0 < gVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_gVal hz hp 1
  simp only [pow_one] at h
  rw [h]
  omega

lemma gVal_mul {x y p : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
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

lemma gVal_unit_mul {u z p : GaussianInt} (hu : IsUnit u) (hz : z ≠ 0) (hp : Prime p) :
    gVal (u * z) p = gVal z p := by
  rw [gVal_mul hu.ne_zero hz hp]
  have hu0 : gVal u p = 0 := by
    by_contra h
    have hd : p ∣ u := (gVal_pos_iff hu.ne_zero hp).1 (Nat.pos_of_ne_zero h)
    exact hp.not_isUnit (isUnit_of_dvd_unit hd hu)
  omega

/-- Every nonzero non-unit Gaussian integer has a prime divisor. -/
lemma exists_prime_and_dvd_of_not_isUnit {z : GaussianInt} (hz : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ p : GaussianInt, Prime p ∧ p ∣ z := by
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
lemma associated_prod_gPrimeFactors (z : GaussianInt) (hz : z ≠ 0) :
    Associated z (∏ p ∈ gPrimeFactors z, p ^ gVal z p) := by
  induction hn : gnorm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hu : IsUnit z
    · have hemp : gPrimeFactors z = ∅ := by
        ext p; rw [mem_gPrimeFactors]; simp only [notMem_empty, iff_false, not_and]
        intro _ hpp hd; exact hpp.2.not_isUnit (isUnit_of_dvd_unit hd hu)
      rw [hemp, prod_empty]
      exact associated_one_iff_isUnit.2 hu
    · have hex_prime : ∃ p : GaussianInt, IsPrimaryPrime p ∧ p ∣ z := by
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

lemma gnorm_eq_prod_gPrimeFactors {z : GaussianInt} (hz : z ≠ 0) :
    gnorm z = ∏ p ∈ gPrimeFactors z, gnorm p ^ gVal z p := by
  have hassoc := associated_prod_gPrimeFactors z hz
  rcases hassoc with ⟨u, hu⟩
  have h1 : gnorm (z * (u : GaussianInt)) = gnorm (∏ p ∈ gPrimeFactors z, p ^ gVal z p) :=
    congrArg gnorm hu
  rw [gnorm_mul, gnorm_unit u.isUnit, mul_one] at h1
  rw [h1]
  clear h1 hu
  induction (gPrimeFactors z) using Finset.induction_on with
  | empty => simp [gnorm_one]
  | @insert p s hps ih =>
    rw [prod_insert hps, prod_insert hps, gnorm_mul, gnorm_pow, ih]

/-- Squarefree in GaussianInt (using primary primes). -/
def gSquarefree (z : GaussianInt) : Prop :=
  z ≠ 0 ∧ ∀ p ∈ gPrimeFactors z, gVal z p ≤ 1

lemma gSquarefree_iff_forall_prime {z : GaussianInt} :
    gSquarefree z ↔ z ≠ 0 ∧ ∀ p : GaussianInt, Prime p → ¬ p ^ 2 ∣ z := by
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

/-- Mobius function on GaussianInt (supported on primary squarefree elements). -/
def gMu (z : GaussianInt) : ℤ :=
  if IsPrimary z ∧ gSquarefree z then (-1 : ℤ) ^ (gPrimeFactors z).card else 0

lemma gMu_one : gMu 1 = 1 := by
  simp [gMu, isPrimary_one, gSquarefree, gPrimeFactors_one]

/-- Two distinct primary primes do not divide each other. -/
lemma primaryPrime_not_dvd_of_ne {p q : GaussianInt} (hp : IsPrimaryPrime p)
    (hq : IsPrimaryPrime q) (hne : p ≠ q) : ¬ p ∣ q := by
  intro hd
  obtain ⟨r, hr⟩ := hd
  have hru : IsUnit r := by
    rcases hq.2.irreducible.isUnit_or_isUnit hr with h1 | h2
    · exact absurd h1 hp.2.not_isUnit
    · exact h2
  rcases hru with ⟨u, rfl⟩
  exact hne (primary_unique hp.1 hq.1 ⟨u, hr.symm⟩)

lemma prime_dvd_finset_prod {q : GaussianInt} (hq : Prime q) {s : Finset GaussianInt}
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

lemma gPrimeFactors_prod_of_primaryPrimes {s : Finset GaussianInt}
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

lemma gVal_self_of_prime {p : GaussianInt} (hp : Prime p) : gVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_gVal hp.ne_zero hp 2).2 hgt
    have hgn : gnorm p ^ 2 ≤ gnorm p := by
      rw [← gnorm_pow]; exact gnorm_le_of_dvd hp.ne_zero hd
    have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
    nlinarith
  · exact (pow_dvd_iff_le_gVal hp.ne_zero hp 1).1 (by simp)

lemma gVal_prod_of_primaryPrimes {s : Finset GaussianInt}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) {q : GaussianInt} (hq : IsPrimaryPrime q) :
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

lemma gSquarefree_prod_of_primaryPrimes {s : Finset GaussianInt}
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

lemma sum_gDivisors_gMu {z : GaussianInt} (hz : z ≠ 0) :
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

lemma gDivisors_primary (z : GaussianInt) : gDivisors (primary z) = gDivisors z :=
  gDivisors_unit_mul (primaryUnit_isUnit z)

lemma gPrimeFactors_primary (z : GaussianInt) : gPrimeFactors (primary z) = gPrimeFactors z :=
  gPrimeFactors_unit_mul (primaryUnit_isUnit z)

lemma gVal_primary {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) :
    gVal (primary z) p = gVal z p :=
  gVal_unit_mul (primaryUnit_isUnit z) hz hp

lemma primary_ne_zero_iff {z : GaussianInt} : primary z ≠ 0 ↔ z ≠ 0 := by
  rw [← gnorm_pos_iff, gnorm_primary, gnorm_pos_iff]

lemma gVal_pow {z p : GaussianInt} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    gVal (z ^ k) p = k * gVal z p := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    by_contra hne
    have hd : p ∣ 1 := (gVal_pos_iff one_ne_zero hp).1 (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  | succ k ih =>
    rw [pow_succ, gVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma gPrimeFactors_pow {z : GaussianInt} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    gPrimeFactors (z ^ k) = gPrimeFactors z := by
  ext p
  simp only [mem_gPrimeFactors]
  constructor
  · rintro ⟨_, hpp, hd⟩
    exact ⟨hz, hpp, hpp.2.dvd_of_dvd_pow hd⟩
  · rintro ⟨_, hpp, hd⟩
    exact ⟨pow_ne_zero k hz, hpp, dvd_trans hd (dvd_pow_self z (by omega))⟩

lemma gVal_eq_zero_of_not_mem {z p : GaussianInt} (hz : z ≠ 0) (hp : IsPrimaryPrime p)
    (hnot : p ∉ gPrimeFactors z) : gVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (gVal_pos_iff hz hp.2).1 (Nat.pos_of_ne_zero hne)
  exact hnot (mem_gPrimeFactors.2 ⟨hz, hp, hd⟩)

/-- Coprimality of nonzero Gaussian integers via disjoint primary prime factors. -/
def gCoprime (x y : GaussianInt) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ Disjoint (gPrimeFactors x) (gPrimeFactors y)

lemma gCoprime_symm {x y : GaussianInt} (h : gCoprime x y) : gCoprime y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma gCoprime_iff_isCoprime {x y : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) :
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
    refine ⟨(u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdA x y,
            (u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdB x y, ?_⟩
    have hbez : g = x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y :=
      EuclideanDomain.gcd_eq_gcd_ab x y
    calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA x y * x +
          ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB x y * y
        = ((u⁻¹ : GaussianIntˣ) : GaussianInt) *
            (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
      _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [← hbez]
      _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (u : GaussianInt) := by rw [hu]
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

lemma gMu_mul_of_gCoprime {x y : GaussianInt} (h : gCoprime x y) :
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

/-- Euler totient function on GaussianInt: phi(d) = | (Z[i] / (d))^* |. -/
def gPhi (d : GaussianInt) : ℕ :=
  if d = 0 then 0
  else ∏ p ∈ gPrimeFactors d, (gnorm p - 1) * gnorm p ^ (gVal d p - 1)

lemma gPhi_zero : gPhi 0 = 0 := by simp [gPhi]

lemma gPhi_one : gPhi 1 = 1 := by simp [gPhi, gPrimeFactors_one]

lemma gPhi_unit_mul {u d : GaussianInt} (hu : IsUnit u) : gPhi (u * d) = gPhi d := by
  by_cases hd : d = 0
  · subst hd; simp [gPhi]
  · have hud : u * d ≠ 0 := mul_ne_zero hu.ne_zero hd
    simp only [gPhi, hud, hd, ↓reduceIte, gPrimeFactors_unit_mul hu]
    refine prod_congr rfl fun p hp => ?_
    rw [gVal_unit_mul hu hd (mem_gPrimeFactors.1 hp).2.1.2]

lemma gPhi_primary (d : GaussianInt) : gPhi (primary d) = gPhi d :=
  gPhi_unit_mul (primaryUnit_isUnit d)

lemma gPhi_pos {d : GaussianInt} (hd : d ≠ 0) : 0 < gPhi d := by
  simp only [gPhi, hd, ↓reduceIte]
  refine Finset.prod_pos fun p hp => ?_
  have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

lemma gPhi_le_gnorm (d : GaussianInt) : gPhi d ≤ gnorm d := by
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

lemma gPhi_prime {p : GaussianInt} (hp : Prime p) : gPhi p = gnorm p - 1 := by
  rw [← gPhi_primary, ← gnorm_primary]
  have hpp := isPrimaryPrime_primary hp
  simp only [gPhi, hpp.2.ne_zero, ↓reduceIte, gPrimeFactors_prime hpp, prod_singleton,
    gVal_self_of_prime hpp.2, Nat.sub_self, pow_zero, mul_one]

lemma gPhi_prime_pow {p : GaussianInt} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    gPhi (p ^ k) = (gnorm p - 1) * gnorm p ^ (k - 1) := by
  have hpp := isPrimaryPrime_primary hp
  have hpow : gPhi (p ^ k) = gPhi (primary p ^ k) := by
    rcases (primary_associated p).symm with ⟨v, hv⟩
    have hvk : p ^ k * (v : GaussianInt) ^ k = primary p ^ k := by rw [← mul_pow, hv]
    rw [← hvk, mul_comm, ← Units.val_pow_eq_pow_val, gPhi_unit_mul (v ^ k).isUnit]
  rw [hpow, ← gnorm_primary]
  have hne : primary p ^ k ≠ 0 := pow_ne_zero k hpp.2.ne_zero
  simp only [gPhi, hne, ↓reduceIte, gPrimeFactors_pow hpp.2.ne_zero hk,
    gPrimeFactors_prime hpp, prod_singleton, gVal_pow hpp.2.ne_zero hpp.2 k,
    gVal_self_of_prime hpp.2, mul_one]

lemma gPhi_mul_of_gCoprime {x y : GaussianInt} (h : gCoprime x y) :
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

lemma gPhi_eq_gnorm_mul_prod {d : GaussianInt} (hd : d ≠ 0) :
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

lemma gPhi_mul_ge {x y : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) :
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

lemma sum_gDivisors_gMu_div_gnorm {d : GaussianInt} (hd : d ≠ 0) :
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

/-- Divisor count function on GaussianInt (counting primary divisors). -/
def gTau (z : GaussianInt) : ℕ := (gDivisors z).card

lemma gTau_one : gTau 1 = 1 := by simp [gTau, gDivisors_one]

lemma gTau_unit_mul {u z : GaussianInt} (hu : IsUnit u) : gTau (u * z) = gTau z := by
  simp [gTau, gDivisors_unit_mul hu]

lemma gTau_primary (z : GaussianInt) : gTau (primary z) = gTau z :=
  gTau_unit_mul (primaryUnit_isUnit z)

lemma gnorm_prod {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    gnorm (∏ i ∈ s, f i) = ∏ i ∈ s, gnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [gnorm_one]
  | @insert a t hat ih => rw [prod_insert hat, prod_insert hat, gnorm_mul, ih]

lemma gVal_prod_prime_pows {s : Finset GaussianInt} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    (e : GaussianInt → ℕ) {q : GaussianInt} (hq : IsPrimaryPrime q) :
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

lemma gTau_eq_prod_gPrimeFactors {z : GaussianInt} (hz : z ≠ 0) :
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
    let g1 : GaussianInt → ℕ := fun p => if h : p ∈ gPrimeFactors z then f1 ⟨p, h⟩ else 0
    let g2 : GaussianInt → ℕ := fun p => if h : p ∈ gPrimeFactors z then f2 ⟨p, h⟩ else 0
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

lemma gTau_mul_le {x y : GaussianInt} (hx : x ≠ 0) (hy : y ≠ 0) :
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

lemma primary_mul_cofactor {z d : GaussianInt} (hd : d ∈ gDivisors z) :
    primary (d * primary (z / d)) = primary z := by
  rcases mem_gDivisors.1 hd with ⟨_, hpd, hdz⟩
  rw [primary_mul_primary_right, EuclideanDomain.mul_div_cancel' (isPrimary_ne_zero hpd) hdz]

lemma cofactor_mem_gDivisors {z d : GaussianInt} (hd : d ∈ gDivisors z) :
    primary (z / d) ∈ gDivisors z := by
  rcases mem_gDivisors.1 hd with ⟨hz, hpd, hdz⟩
  have hdiv_eq : d * (z / d) = z := EuclideanDomain.mul_div_cancel' (isPrimary_ne_zero hpd) hdz
  have hq0 : z / d ≠ 0 := fun h0 => hz (by rw [← hdiv_eq, h0, mul_zero])
  refine mem_gDivisors.2 ⟨hz, isPrimary_primary hq0, ?_⟩
  rw [(primary_associated _).dvd_iff_dvd_left]
  exact ⟨d, by rw [mul_comm, hdiv_eq]⟩

/-- von Mangoldt function on primary Gaussian integers. -/
def gLambda (z : GaussianInt) : ℝ :=
  ∑ p ∈ gPrimeFactors z, if z = primary (p ^ gVal z p) then Real.log (gnorm p) else 0

lemma gLambda_nonneg (z : GaussianInt) : 0 ≤ gLambda z := by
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

lemma gLambda_eq_zero_of_not_isPrimary {z : GaussianInt} (hz : ¬ IsPrimary z) :
    gLambda z = 0 := by
  unfold gLambda
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpp := (mem_gPrimeFactors.1 hp).2.1
  have hne : p ^ gVal z p ≠ 0 := pow_ne_zero _ hpp.2.ne_zero
  have hneq : z ≠ primary (p ^ gVal z p) := fun h => hz (h ▸ isPrimary_primary hne)
  simp [hneq]

lemma gLambda_prime_pow {p : GaussianInt} (hp : IsPrimaryPrime p) {k : ℕ} (hk : 1 ≤ k) :
    gLambda (primary (p ^ k)) = Real.log (gnorm p) := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.2.ne_zero
  unfold gLambda
  rw [gPrimeFactors_primary, gPrimeFactors_pow hp.2.ne_zero hk, gPrimeFactors_prime hp,
    Finset.sum_singleton, gVal_primary hne hp.2, gVal_pow hp.2.ne_zero hp.2 k,
    gVal_self_of_prime hp.2, mul_one]
  simp

lemma gLambda_prime {p : GaussianInt} (hp : IsPrimaryPrime p) :
    gLambda p = Real.log (gnorm p) := by
  have h := gLambda_prime_pow hp (k := 1) le_rfl
  simpa [pow_one, primary_eq_self hp.1] using h

lemma sum_gDivisors_gLambda {z : GaussianInt} (hz : z ≠ 0) :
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

lemma gLambda_le_log_gnorm {z : GaussianInt} (hz : z ≠ 0) :
    gLambda z ≤ Real.log (gnorm z) := by
  by_cases hprim : IsPrimary z
  · rw [← sum_gDivisors_gLambda hz]
    exact Finset.single_le_sum (fun d _ => gLambda_nonneg d)
      (mem_gDivisors.2 ⟨hz, hprim, dvd_refl z⟩)
  · rw [gLambda_eq_zero_of_not_isPrimary hprim]
    exact Real.log_nonneg (by exact_mod_cast (gnorm_pos_iff z).2 hz)

lemma gnorm_div_gPhi_le_gTau {d : GaussianInt} (hd : d ≠ 0) :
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

/-! ### Part 4: Classification of primary Gaussian primes -/

/-- The unique primary ramified prime 1 + i of norm 2. -/
def gOnePlusI : GaussianInt := ⟨1, 1⟩

lemma gnorm_gOnePlusI : gnorm gOnePlusI = 2 := by
  simp [gnorm, gOnePlusI, Zsqrtd.norm_def]

lemma isPrimary_gOnePlusI : IsPrimary gOnePlusI := by
  exact ⟨by simp [gOnePlusI], by simp [gOnePlusI]⟩

lemma prime_of_natPrime_gnorm {z : GaussianInt} (hp : Nat.Prime (gnorm z)) : Prime z := by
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

lemma isPrimaryPrime_gOnePlusI : IsPrimaryPrime gOnePlusI :=
  ⟨isPrimary_gOnePlusI, prime_of_natPrime_gnorm (by rw [gnorm_gOnePlusI]; exact Nat.prime_two)⟩

lemma eq_gOnePlusI_of_isPrimary_gnorm_two {p : GaussianInt} (hp : IsPrimary p)
    (hgn : gnorm p = 2) : p = gOnePlusI := by
  have h1 : p.re ^ 2 + p.im ^ 2 = 2 := by
    have := gnorm_eq_int p
    omega
  have hre_pos : 0 < p.re := hp.1
  have him_nn : 0 ≤ p.im := hp.2
  have hre_le : p.re ≤ 1 := by nlinarith
  have him_le : p.im ≤ 1 := by nlinarith
  have hre1 : p.re = 1 := by omega
  have him1 : p.im = 1 := by nlinarith
  exact Zsqrtd.ext hre1 him1

lemma gnorm_star (z : GaussianInt) : gnorm (star z) = gnorm z := by
  have h : (gnorm (star z) : ℤ) = (gnorm z : ℤ) := by
    rw [gnorm_eq_int, gnorm_eq_int]
    simp
  exact Int.ofNat.inj h

lemma mul_star_eq_gnorm (z : GaussianInt) : z * star z = (gnorm z : GaussianInt) := by
  apply Zsqrtd.ext
  · have h := gnorm_eq_int z
    simp
    linarith
  · simp; ring

lemma even_gnorm_iff_gOnePlusI_dvd (z : GaussianInt) : Even (gnorm z) ↔ gOnePlusI ∣ z := by
  constructor
  · intro hev
    have h2dvd : 2 ∣ gnorm z := even_iff_two_dvd.1 hev
    have h2 : ((2 : ℕ) : GaussianInt) = gOnePlusI * star gOnePlusI := by
      rw [mul_star_eq_gnorm, gnorm_gOnePlusI]
    have hgd : gOnePlusI ∣ (gnorm z : GaussianInt) := by
      rcases h2dvd with ⟨k, hk⟩
      refine ⟨star gOnePlusI * (k : GaussianInt), ?_⟩
      calc (gnorm z : GaussianInt) = ((2 * k : ℕ) : GaussianInt) := by rw [hk]
        _ = ((2 : ℕ) : GaussianInt) * (k : GaussianInt) := by push_cast; rfl
        _ = gOnePlusI * (star gOnePlusI * (k : GaussianInt)) := by rw [h2, mul_assoc]
    rw [← mul_star_eq_gnorm z] at hgd
    rcases isPrimaryPrime_gOnePlusI.2.dvd_or_dvd hgd with h1 | h2'
    · exact h1
    · rcases h2' with ⟨q, hq⟩
      have hstar : star (star z) = star (gOnePlusI * q) := congrArg star hq
      rw [star_star, star_mul] at hstar
      have hsg : star gOnePlusI = (-gi) * gOnePlusI := by
        apply Zsqrtd.ext <;> simp [gOnePlusI, gi, Zsqrtd.star_mk]
      exact ⟨(-gi) * star q, by rw [hstar, hsg]; ring⟩
  · intro hd
    exact even_iff_two_dvd.2 (gnorm_gOnePlusI ▸ gnorm_dvd_of_dvd hd)

lemma exists_natPrime_dvd_of_prime {p : GaussianInt} (hp : Prime p) :
    ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : GaussianInt) := by
  have hge2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
  have hdvd_gn : p ∣ (gnorm p : GaussianInt) := ⟨star p, (mul_star_eq_gnorm p).symm⟩
  -- Strong induction on n >= 2 with p | (n : GaussianInt)
  suffices ∀ n : ℕ, 2 ≤ n → p ∣ (n : GaussianInt) → ∃ q : ℕ, Nat.Prime q ∧ p ∣ (q : GaussianInt) by
    exact this (gnorm p) hge2 hdvd_gn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hd
    by_cases hnp : Nat.Prime n
    · exact ⟨n, hnp, hd⟩
    · have hmin := Nat.minFac_prime (by omega : n ≠ 1)
      have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
      rcases hmdvd with ⟨m, hm⟩
      have hm_eq : (n : GaussianInt) = (n.minFac : GaussianInt) * (m : GaussianInt) := by
        conv_lhs => rw [hm]
        push_cast; rfl
      rw [hm_eq] at hd
      rcases hp.dvd_or_dvd hd with h1 | h2
      · exact ⟨n.minFac, hmin, h1⟩
      · have hm_lt : m < n := by
          have hmf2 : 2 ≤ n.minFac := hmin.two_le
          have hmpos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm
            omega
          nlinarith
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1 : m = 1 := by
            by_contra hmne1
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm
            omega
          rw [hm1, mul_one] at hm
          exact hnp (hm ▸ hmin)
        exact ih m hm_lt hm2 h2

/-- Every primary Gaussian prime is 1+i, a split prime of norm q = 1 mod 4, or an inert prime q = 3 mod 4. -/
lemma primaryPrime_dichotomy {p : GaussianInt} (hp : IsPrimaryPrime p) :
    p = gOnePlusI ∨
    (Nat.Prime (gnorm p) ∧ Nat.mod (gnorm p) 4 = 1) ∨
    (∃ q : ℕ, Nat.Prime q ∧ Nat.mod q 4 = 3 ∧ p = (q : GaussianInt)) := by
  obtain ⟨q, hq, hpq⟩ := exists_natPrime_dvd_of_prime hp.2
  have hgn_dvd : gnorm p ∣ q ^ 2 := by
    simpa [gnorm_natCast] using gnorm_dvd_of_dvd hpq
  have hge2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp.2
  have hcases : gnorm p = q ∨ gnorm p = q ^ 2 := by
    rw [Nat.dvd_prime_pow hq] at hgn_dvd
    rcases hgn_dvd with ⟨k, hk2, hgk⟩
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hgk; omega
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · left; simpa using hgk
    · right; exact hgk
  rcases hcases with hqeq | hqsq
  · by_cases hq2 : q = 2
    · left
      exact eq_gOnePlusI_of_isPrimary_gnorm_two hp.1 (hqeq.trans hq2)
    · right; left
      refine ⟨hqeq ▸ hq, ?_⟩
      rw [hqeq]
      have hodd : Nat.mod q 2 = 1 := by
        rcases hq.eq_two_or_odd with h2 | h1
        · exact absurd h2 hq2
        · exact h1
      have hnot3 : Nat.mod q 4 ≠ 3 := by
        intro h3
        have : Fact q.Prime := ⟨hq⟩
        have hqp : Prime (q : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q h3
        obtain ⟨r, hr⟩ := hpq
        have hru : IsUnit r := by
          rcases hqp.irreducible.isUnit_or_isUnit hr with h1 | h2
          · exact absurd h1 hp.2.not_isUnit
          · exact h2
        have hgn_eq : gnorm p = gnorm (q : GaussianInt) := by
          have := congrArg gnorm hr
          rw [gnorm_mul, gnorm_unit hru, mul_one] at this
          exact this.symm
        rw [hqeq, gnorm_natCast] at hgn_eq
        have hqge2 : 2 ≤ q := hq.two_le
        nlinarith
      have hq4 : 4 * (q / 4) + Nat.mod q 4 = q := Nat.div_add_mod q 4
      have hr4 : Nat.mod q 4 < 4 := Nat.mod_lt q (by norm_num)
      have hq2_div : 2 * (q / 2) + Nat.mod q 2 = q := Nat.div_add_mod q 2
      omega
  · right; right
    refine ⟨q, hq, ?_, ?_⟩
    · have hp_eq : p = (q : GaussianInt) := by
        obtain ⟨r, hr⟩ := hpq
        have hgn_r : gnorm r = 1 := by
          have h1 := congrArg gnorm hr
          rw [gnorm_natCast, gnorm_mul, hqsq] at h1
          have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
          nlinarith
        have hru : IsUnit r := (isUnit_iff_gnorm_eq_one r).2 hgn_r
        rcases hru with ⟨u, rfl⟩
        exact primary_unique hp.1 (isPrimary_natCast hq.pos) ⟨u, hr.symm⟩
      have : Fact q.Prime := ⟨hq⟩
      exact GaussianInt.mod_four_eq_three_of_nat_prime_of_prime q (hp_eq ▸ hp.2)
    · obtain ⟨r, hr⟩ := hpq
      have hgn_r : gnorm r = 1 := by
        have h1 := congrArg gnorm hr
        rw [gnorm_natCast, gnorm_mul, hqsq] at h1
        have hpos : 0 < q ^ 2 := pow_pos hq.pos 2
        nlinarith
      have hru : IsUnit r := (isUnit_iff_gnorm_eq_one r).2 hgn_r
      rcases hru with ⟨u, rfl⟩
      exact primary_unique hp.1 (isPrimary_natCast hq.pos) ⟨u, hr.symm⟩

/-- For every rational prime q = 1 mod 4, there are exactly 2 primary Gaussian primes of norm q. -/
lemma card_primaryPrimes_with_gnorm_split {q : ℕ} (hq : Nat.Prime q) (hq1 : Nat.mod q 4 = 1) :
    ((gPrimaryPrimes q).filter (fun p => gnorm p = q)).card = 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hne3 : Nat.mod q 4 ≠ 3 := by omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hne3
  let z0 : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  have hz0_norm : gnorm z0 = q := by
    have h : (gnorm z0 : ℤ) = (q : ℤ) := by
      rw [gnorm_eq_int]; simp only [z0]; exact_mod_cast hab
    exact Int.ofNat.inj h
  let p1 : GaussianInt := primary z0
  let p2 : GaussianInt := primary (star p1)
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
    have hu_mem : (u : GaussianInt) ∈ gUnits := (mem_gUnits_iff _).2 u.isUnit
    simp only [gUnits, mem_insert, mem_singleton] at hu_mem
    have hre1 : 0 < p1.re := hp1_pp.1.1
    have him1 : 0 ≤ p1.im := hp1_pp.1.2
    have hq_int : p1.re ^ 2 + p1.im ^ 2 = (q : ℤ) := by
      have := gnorm_eq_int p1; omega
    have hq4 : 4 * (q / 4) + Nat.mod q 4 = q := Nat.div_add_mod q 4
    rcases hu_mem with h | h | h | h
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
      omega
    · rw [h] at hu
      have hre := congrArg Zsqrtd.re hu
      simp [gi] at hre
      have hev : 2 ∣ q := by
        have h2 : (2 : ℤ) * p1.re ^ 2 = (q : ℤ) := by
          have : p1.im = -p1.re := by omega
          rw [this] at hq_int; linarith
        exact ⟨p1.re.natAbs ^ 2, by
          have : ((2 * p1.re.natAbs ^ 2 : ℕ) : ℤ) = (q : ℤ) := by
            push_cast; rw [sq_abs]; linarith
          exact_mod_cast this.symm⟩
      rcases hq.eq_one_or_self_of_dvd 2 hev with h21 | h2q
      · omega
      · omega
    · rw [h] at hu
      have hre := congrArg Zsqrtd.re hu
      simp [gi] at hre
      have hev : 2 ∣ q := by
        have h2 : (2 : ℤ) * p1.re ^ 2 = (q : ℤ) := by
          have : p1.im = p1.re := by omega
          rw [this] at hq_int; linarith
        exact ⟨p1.re.natAbs ^ 2, by
          have : ((2 * p1.re.natAbs ^ 2 : ℕ) : ℤ) = (q : ℤ) := by
            push_cast; rw [sq_abs]; linarith
          exact_mod_cast this.symm⟩
      rcases hq.eq_one_or_self_of_dvd 2 hev with h21 | h2q
      · omega
      · omega
  have hset : (gPrimaryPrimes q).filter (fun p => gnorm p = q) = {p1, p2} := by
    ext r
    simp only [mem_filter, mem_gPrimaryPrimes, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hrpp, _⟩, hrgn⟩
      have hmul_q : p1 * star p1 = (q : GaussianInt) := by
        rw [mul_star_eq_gnorm, hp1_gn]
      have hrdvd_q : r ∣ (q : GaussianInt) := ⟨star r, by rw [mul_star_eq_gnorm, hrgn]⟩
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

/-- Exact reduction of any norm-only sum over primary Gaussian primes to rational primes mod 4. -/
lemma sum_gPrimaryPrimes_of_gnorm {M : Type*} [AddCommMonoid M] (X : ℕ) (f : ℕ → M) :
    ∑ p ∈ gPrimaryPrimes X, f (gnorm p) =
      (if 2 ≤ X then f 2 else 0) +
      2 • (∑ q ∈ (Finset.range (X + 1)).filter (fun q => Nat.Prime q ∧ Nat.mod q 4 = 1), f q) +
      ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter (fun q => Nat.Prime q ∧ Nat.mod q 4 = 3),
        f (q ^ 2) := by
  let S2 := (gPrimaryPrimes X).filter (fun p => p = gOnePlusI)
  let S1 := (gPrimaryPrimes X).filter (fun p => Nat.Prime (gnorm p) ∧ Nat.mod (gnorm p) 4 = 1)
  let S3 := (gPrimaryPrimes X).filter (fun p => ∃ q : ℕ, Nat.Prime q ∧ Nat.mod q 4 = 3 ∧ p = (q : GaussianInt))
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
    have hp2 : p = gOnePlusI := (mem_filter.1 h2).2
    have hm1 : Nat.mod (gnorm p) 4 = 1 := (mem_filter.1 h1).2.2
    rw [hp2, gnorm_gOnePlusI] at hm1
    norm_num at hm1
  have hd21_3 : Disjoint (S2 ∪ S1) S3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rcases (mem_filter.1 h3).2 with ⟨q, hq, _, rfl⟩
    have hgn : gnorm (q : GaussianInt) = q ^ 2 := gnorm_natCast q
    rcases mem_union.1 h12 with h2 | h1
    · have hp2 : (q : GaussianInt) = gOnePlusI := (mem_filter.1 h2).2
      have := congrArg Zsqrtd.im hp2
      simp [gOnePlusI] at this
    · have hnp : Nat.Prime (gnorm (q : GaussianInt)) := (mem_filter.1 h1).2.1
      rw [hgn] at hnp
      have hdvd : q ∣ q ^ 2 := dvd_pow_self q (by norm_num)
      rcases hnp.eq_one_or_self_of_dvd q hdvd with hq1 | hqsq
      · exact hq.ne_one hq1
      · have := hq.two_le; nlinarith
  rw [hpart, Finset.sum_union hd21_3, Finset.sum_union hd21]
  have hS2_val : ∑ p ∈ S2, f (gnorm p) = if 2 ≤ X then f 2 else 0 := by
    by_cases h2 : 2 ≤ X
    · have hS2 : S2 = {gOnePlusI} := by
        ext p
        simp only [S2, mem_filter, mem_gPrimaryPrimes, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨⟨isPrimaryPrime_gOnePlusI, gnorm_gOnePlusI ▸ h2⟩, rfl⟩
      rw [hS2, Finset.sum_singleton, gnorm_gOnePlusI]
      simp [h2]
    · have hS2 : S2 = ∅ := by
        ext p
        simp only [S2, mem_filter, mem_gPrimaryPrimes, notMem_empty, iff_false]
        rintro ⟨⟨_, hle⟩, rfl⟩
        rw [gnorm_gOnePlusI] at hle
        exact h2 hle
      rw [hS2, Finset.sum_empty]
      simp [h2]
  have hS1_val : ∑ p ∈ S1, f (gnorm p) =
      2 • ∑ q ∈ (Finset.range (X + 1)).filter (fun q => Nat.Prime q ∧ Nat.mod q 4 = 1), f q := by
    let Q1 := (Finset.range (X + 1)).filter (fun q => Nat.Prime q ∧ Nat.mod q 4 = 1)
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
      ∑ q ∈ (Finset.range (Nat.sqrt X + 1)).filter (fun q => Nat.Prime q ∧ Nat.mod q 4 = 3),
        f (q ^ 2) := by
    symm
    refine Finset.sum_nbij (fun q => (q : GaussianInt)) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := mem_filter.1 hq
      have hqle : q ≤ Nat.sqrt X := Nat.lt_succ_iff.1 (mem_range.1 hq'.1)
      have hqsq : q ^ 2 ≤ X := by
        simpa [sq] using Nat.le_sqrt.1 hqle
      have : Fact q.Prime := ⟨hq'.2.1⟩
      have hqp : Prime (q : GaussianInt) :=
        GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq'.2.2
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
      have hle : q ^ 2 ≤ X := by
        simpa [gnorm_natCast] using (mem_gPrimaryPrimes.1 hp'.1).2
      have hqle : q ≤ Nat.sqrt X := Nat.le_sqrt.2 (by simpa [sq] using hle)
      exact ⟨q, Finset.mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by omega), hqp, hqm⟩), rfl⟩
    · intro q _; rw [gnorm_natCast]
  rw [hS2_val, hS1_val, hS3_val]

/-! ### Part 5: Shifted-disk lattice counting and harmonic/divisor bounds -/

/-- All Gaussian integers inside the closed disk of radius R around c in C. -/
def gShiftBall (c : ℂ) (R : ℝ) : Finset GaussianInt :=
  let xmin : ℤ := Int.floor (c.re - R)
  let xmax : ℤ := Int.ceil (c.re + R)
  let ymin : ℤ := Int.floor (c.im - R)
  let ymax : ℤ := Int.ceil (c.im + R)
  ((Finset.Icc xmin xmax) ×ˢ (Finset.Icc ymin ymax)).image
    (fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))
    |>.filter (fun z => ‖(z : ℂ) - c‖ ≤ R)

lemma mem_gShiftBall {c : ℂ} {R : ℝ} {z : GaussianInt} :
    z ∈ gShiftBall c R ↔ ‖(z : ℂ) - c‖ ≤ R := by
  unfold gShiftBall
  simp only [mem_filter, mem_image, mem_product, mem_Icc, Prod.exists]
  constructor
  · exact fun h => h.2
  · intro hle
    have hre_abs : |(z.re : ℝ) - c.re| ≤ R := by
      have h1 : |((z : ℂ) - c).re| ≤ ‖(z : ℂ) - c‖ := Complex.abs_re_le_norm _
      have h2 : ((z : ℂ) - c).re = (z.re : ℝ) - c.re := by
        rcases z with ⟨a, b⟩; simp
      rw [h2] at h1
      exact le_trans h1 hle
    have him_abs : |(z.im : ℝ) - c.im| ≤ R := by
      have h1 : |((z : ℂ) - c).im| ≤ ‖(z : ℂ) - c‖ := Complex.abs_im_le_norm _
      have h2 : ((z : ℂ) - c).im = (z.im : ℝ) - c.im := by
        rcases z with ⟨a, b⟩; simp
      rw [h2] at h1
      exact le_trans h1 hle
    rcases abs_le.1 hre_abs with ⟨hre1, hre2⟩
    rcases abs_le.1 him_abs with ⟨him1, him2⟩
    refine ⟨⟨z.re, z.im, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Zsqrtd.ext rfl rfl⟩, hle⟩
    · exact Int.floor_le_iff.2 (by linarith)
    · exact Int.le_ceil_iff.2 (by linarith)
    · exact Int.floor_le_iff.2 (by linarith)
    · exact Int.le_ceil_iff.2 (by linarith)

/-- Unit half-open square [a, a+1) x [b, b+1) in C attached to a Gaussian integer z = a + bi. -/
def gUnitSquare (z : GaussianInt) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (z.re : ℝ) ((z.re : ℝ) + 1) ×ˢ Set.Ico (z.im : ℝ) ((z.im : ℝ) + 1))

lemma gUnitSquare_measurableSet (z : GaussianInt) : MeasurableSet (gUnitSquare z) := by
  unfold gUnitSquare
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable

lemma volume_gUnitSquare (z : GaussianInt) : MeasureTheory.volume (gUnitSquare z) = 1 := by
  unfold gUnitSquare
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  simp

lemma gUnitSquare_pairwiseDisjoint :
    Set.PairwiseDisjoint (Set.univ : Set GaussianInt) gUnitSquare := by
  intro z1 _ z2 _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro w hw1 hw2
  simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ico] at hw1 hw2
  have hre : z1.re = z2.re := by
    have h1' : z1.re < z2.re + 1 := by
      exact_mod_cast (by push_cast; linarith [hw1.1.1, hw2.1.2] : (z1.re : ℝ) < ((z2.re + 1 : ℤ) : ℝ))
    have h2' : z2.re < z1.re + 1 := by
      exact_mod_cast (by push_cast; linarith [hw2.1.1, hw1.1.2] : (z2.re : ℝ) < ((z1.re + 1 : ℤ) : ℝ))
    omega
  have him : z1.im = z2.im := by
    have h1' : z1.im < z2.im + 1 := by
      exact_mod_cast (by push_cast; linarith [hw1.2.1, hw2.2.2] : (z1.im : ℝ) < ((z2.im + 1 : ℤ) : ℝ))
    have h2' : z2.im < z1.im + 1 := by
      exact_mod_cast (by push_cast; linarith [hw2.2.1, hw1.2.2] : (z2.im : ℝ) < ((z1.im + 1 : ℤ) : ℝ))
    omega
  exact hne (Zsqrtd.ext hre him)

lemma norm_sub_le_sqrt_two_of_mem_gUnitSquare {z : GaussianInt} {w : ℂ}
    (hw : w ∈ gUnitSquare z) : ‖w - (z : ℂ)‖ ≤ Real.sqrt 2 := by
  simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
    Set.mem_prod, Set.mem_Ico] at hw
  have hre : (w - (z : ℂ)).re = w.re - (z.re : ℝ) := by rcases z with ⟨a, b⟩; simp
  have him : (w - (z : ℂ)).im = w.im - (z.im : ℝ) := by rcases z with ⟨a, b⟩; simp
  have hnsq : Complex.normSq (w - (z : ℂ)) ≤ 2 := by
    rw [Complex.normSq_apply, hre, him]
    nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  exact Real.sqrt_le_sqrt hnsq

/-- Shifted-disk Gauss circle theorem for any center c in C and radius R >= 0. -/
lemma shifted_disk_card (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    |((gShiftBall c R).card : ℝ) - Real.pi * R ^ 2| ≤ 10 * R + 29 := by
  let S := gShiftBall c R
  have hvol_union : MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z) =
      (S.card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset]
    · simp [volume_gUnitSquare]
    · intro x _ y _ hxy
      exact gUnitSquare_pairwiseDisjoint (Set.mem_univ x) (Set.mem_univ y) hxy
    · intro x _
      exact gUnitSquare_measurableSet x
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
  -- Upper bound: union of unit squares sits inside closedBall c (R + sqrt 2)
  have hupper_set : (⋃ z ∈ S, gUnitSquare z) ⊆
      Metric.closedBall c (R + Real.sqrt 2) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨z, hz, hwz⟩ := hw
    have hzR : ‖(z : ℂ) - c‖ ≤ R := mem_gShiftBall.1 hz
    have hwd : ‖w - (z : ℂ)‖ ≤ Real.sqrt 2 := norm_sub_le_sqrt_two_of_mem_gUnitSquare hwz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - (z : ℂ)) + ((z : ℂ) - c)‖ := by ring_nf
      _ ≤ ‖w - (z : ℂ)‖ + ‖(z : ℂ) - c‖ := norm_add_le _ _
      _ ≤ Real.sqrt 2 + R := add_le_add hwd hzR
      _ = R + Real.sqrt 2 := add_comm _ _
  have hupper_enn : (S.card : ENNReal) ≤ ENNReal.ofReal (Real.pi * (R + Real.sqrt 2) ^ 2) := by
    rw [← hvol_union]
    calc MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z)
        ≤ MeasureTheory.volume (Metric.closedBall c (R + Real.sqrt 2)) :=
          MeasureTheory.measure_mono hupper_set
      _ = ENNReal.ofReal (R + Real.sqrt 2) ^ 2 * NNReal.pi := Complex.volume_closedBall c _
      _ = ENNReal.ofReal (Real.pi * (R + Real.sqrt 2) ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hupper : (S.card : ℝ) ≤ Real.pi * (R + Real.sqrt 2) ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
  -- Split on R < sqrt 2 vs R >= sqrt 2
  by_cases hRsmall : R < Real.sqrt 2
  · have hS_le : (S.card : ℝ) ≤ 29 := by
      have h1 : (R + Real.sqrt 2) ^ 2 ≤ 9 := by nlinarith
      nlinarith
    have hpiR_le : Real.pi * R ^ 2 ≤ 29 := by
      have h1 : R ^ 2 ≤ 9 / 4 := by nlinarith
      nlinarith
    have hS_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hpiR_nn : 0 ≤ Real.pi * R ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · push Not at hRsmall
    have hlower_set : Metric.closedBall c (R - Real.sqrt 2) ⊆
        ⋃ z ∈ S, gUnitSquare z := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      let z : GaussianInt := ⟨Int.floor w.re, Int.floor w.im⟩
      have hwz : w ∈ gUnitSquare z := by
        simp only [gUnitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
          Set.mem_prod, Set.mem_Ico, z]
        exact ⟨⟨Int.floor_le w.re, Int.lt_floor_add_one w.re⟩,
               ⟨Int.floor_le w.im, Int.lt_floor_add_one w.im⟩⟩
      have hwd : ‖(z : ℂ) - w‖ ≤ Real.sqrt 2 := by
        rw [norm_sub_rev]
        exact norm_sub_le_sqrt_two_of_mem_gUnitSquare hwz
      have hzS : z ∈ S := by
        rw [mem_gShiftBall]
        calc ‖(z : ℂ) - c‖ = ‖((z : ℂ) - w) + (w - c)‖ := by ring_nf
          _ ≤ ‖(z : ℂ) - w‖ + ‖w - c‖ := norm_add_le _ _
          _ ≤ Real.sqrt 2 + (R - Real.sqrt 2) := add_le_add hwd hw
          _ = R := by ring
      exact Set.mem_biUnion hzS hwz
    have hlower_enn : ENNReal.ofReal (Real.pi * (R - Real.sqrt 2) ^ 2) ≤ (S.card : ENNReal) := by
      rw [← hvol_union]
      calc ENNReal.ofReal (Real.pi * (R - Real.sqrt 2) ^ 2)
          = ENNReal.ofReal (R - Real.sqrt 2) ^ 2 * NNReal.pi := by
            rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal,
              NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        _ = MeasureTheory.volume (Metric.closedBall c (R - Real.sqrt 2)) :=
            (Complex.volume_closedBall c _).symm
        _ ≤ MeasureTheory.volume (⋃ z ∈ S, gUnitSquare z) :=
            MeasureTheory.measure_mono hlower_set
    have hlower : Real.pi * (R - Real.sqrt 2) ^ 2 ≤ (S.card : ℝ) := by
      have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top S.card) hlower_enn
      rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pis : 2 * Real.pi * Real.sqrt 2 ≤ 10 := by nlinarith
    have h2pi : 2 * Real.pi ≤ 29 := by linarith
    have hup_exp : Real.pi * (R + Real.sqrt 2) ^ 2 - Real.pi * R ^ 2 =
        (2 * Real.pi * Real.sqrt 2) * R + 2 * Real.pi := by
      have : (R + Real.sqrt 2) ^ 2 = R ^ 2 + 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
      rw [this, hsq2]; ring
    have hlo_exp : Real.pi * R ^ 2 - Real.pi * (R - Real.sqrt 2) ^ 2 =
        (2 * Real.pi * Real.sqrt 2) * R - 2 * Real.pi := by
      have : (R - Real.sqrt 2) ^ 2 = R ^ 2 - 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by ring
      rw [this, hsq2]; ring
    rw [abs_le]
    constructor <;> nlinarith

lemma norm_toComplex_eq_sqrt_gnorm (z : GaussianInt) :
    ‖(z : ℂ)‖ = Real.sqrt (gnorm z : ℝ) := by
  have h1 : (gnorm z : ℝ) = Complex.normSq (z : ℂ) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast gnorm_coe_int z
  rw [h1, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

/-- Congruence lattice counting in a disk: #{z in gBall X : d | z - a}. -/
lemma congruence_disk_card (X : ℕ) {d : GaussianInt} (hd : d ≠ 0) (a : GaussianInt) :
    |(((gBall X).filter (fun z => d ∣ z - a)).card : ℝ) -
      Real.pi * (X : ℝ) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29 := by
  let c : ℂ := -(a : ℂ) / (d : ℂ)
  let R : ℝ := Real.sqrt ((X : ℝ) / (gnorm d : ℝ))
  have hd_c : (d : ℂ) ≠ 0 := by simpa using hd
  have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
  have hcard_eq : ((gBall X).filter (fun z => d ∣ z - a)).card = (gShiftBall c R).card := by
    symm
    refine Finset.card_bij (fun q _ => a + d * q) ?_ ?_ ?_
    · intro q hq
      rw [mem_gShiftBall] at hq
      have hnorm_d : ‖(d : ℂ)‖ = Real.sqrt (gnorm d : ℝ) := norm_toComplex_eq_sqrt_gnorm d
      have hmul : ‖((a + d * q : GaussianInt) : ℂ)‖ = ‖(d : ℂ)‖ * ‖(q : ℂ) - c‖ := by
        have heq : ((a + d * q : GaussianInt) : ℂ) = (d : ℂ) * ((q : ℂ) - c) := by
          simp only [c, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
          field_simp [hd_c]
          ring
        rw [heq, norm_mul]
      have hle_sqrt : Real.sqrt (gnorm (a + d * q) : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← norm_toComplex_eq_sqrt_gnorm, hmul, hnorm_d]
        calc Real.sqrt (gnorm d : ℝ) * ‖(q : ℂ) - c‖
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
      have hnorm_z : ‖(z : ℂ)‖ ≤ Real.sqrt (X : ℝ) := by
        rw [norm_toComplex_eq_sqrt_gnorm]; exact Real.sqrt_le_sqrt hgn_le
      have hnorm_d : ‖(d : ℂ)‖ = Real.sqrt (gnorm d : ℝ) := norm_toComplex_eq_sqrt_gnorm d
      have hnorm_d_pos : 0 < ‖(d : ℂ)‖ := norm_pos_iff.2 hd_c
      have heq : (q : ℂ) - c = (z : ℂ) / (d : ℂ) := by
        rw [hz_eq]
        simp only [c, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
        field_simp [hd_c]
        ring
      dsimp only [R]
      rw [heq, norm_div, hnorm_d, Real.sqrt_div (Nat.cast_nonneg X)]
      exact div_le_div_of_nonneg_right hnorm_z (Real.sqrt_nonneg _)
  rw [hcard_eq]
  have hsqR : R ^ 2 = (X : ℝ) / (gnorm d : ℝ) := Real.sq_sqrt (by positivity)
  have hsd := shifted_disk_card c (Real.sqrt_nonneg ((X : ℝ) / (gnorm d : ℝ)))
  simpa only [R, hsqR, mul_div_assoc] using hsd

lemma gBall_card_approx (X : ℕ) :
    |((gBall X).card : ℝ) - Real.pi * (X : ℝ)| ≤ 10 * Real.sqrt (X : ℝ) + 29 := by
  have h := congruence_disk_card X (d := 1) one_ne_zero 0
  have hfilt : (gBall X).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall X := by
    ext z; simp
  simpa [hfilt, gnorm_one] using h

lemma card_gBall_eq_succ_card_gBallPos (X : ℕ) :
    (gBall X).card = (gBallPos X).card + 1 := by
  have h0 : (0 : GaussianInt) ∈ gBall X := mem_gBall.2 (by simp [gnorm_zero])
  have hpos : gBallPos X = (gBall X).erase 0 := by
    ext z; simp [gBallPos, mem_erase, and_comm]
  rw [hpos, Finset.card_erase_of_mem h0]
  have h1 : 1 ≤ (gBall X).card := Finset.card_pos.2 ⟨0, h0⟩
  omega

lemma gPrimaryBall_card_approx (X : ℕ) :
    |((gPrimaryBall X).card : ℝ) - (Real.pi / 4) * (X : ℝ)| ≤ 3 * Real.sqrt (X : ℝ) + 8 := by
  have hball := gBall_card_approx X
  have hrel : ((gBall X).card : ℝ) = 4 * ((gPrimaryBall X).card : ℝ) + 1 := by
    have h1 := card_gBall_eq_succ_card_gBallPos X
    have h2 := card_gBallPos X
    exact_mod_cast (by omega : (gBall X).card = 4 * (gPrimaryBall X).card + 1)
  rw [hrel] at hball
  rw [abs_le] at hball ⊢
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  constructor <;> linarith

lemma card_gPrimaryBall_le_linear (X : ℕ) :
    ((gPrimaryBall X).card : ℝ) ≤ 4 * (X : ℝ) + 11 := by
  have h := gPrimaryBall_card_approx X
  rw [abs_le] at h
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) + 1 := by
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (X : ℝ)]
  nlinarith

lemma card_gPrimaryBall_le_twenty {X : ℕ} (hX : 1 ≤ X) :
    ((gPrimaryBall X).card : ℝ) ≤ 20 * (X : ℝ) := by
  have h := card_gPrimaryBall_le_linear X
  have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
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
lemma sum_gPrimaryBall_divisors_le (X : ℕ) (f g : GaussianInt → ℝ)
    (hf : ∀ a ∈ gPrimaryBall X, 0 ≤ f a) (hg : ∀ a ∈ gPrimaryBall X, 0 ≤ g a) :
    ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a, f d * g (primary (a / d)) ≤
      (∑ d ∈ gPrimaryBall X, f d) * (∑ e ∈ gPrimaryBall X, g e) := by
  let P := (gPrimaryBall X).sigma (fun a => gDivisors a)
  let φ : (Σ _ : GaussianInt, GaussianInt) → GaussianInt × GaussianInt :=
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
  have hinj : Set.InjOn φ (P : Set (Σ _ : GaussianInt, GaussianInt)) := by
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
end GaussianChen
