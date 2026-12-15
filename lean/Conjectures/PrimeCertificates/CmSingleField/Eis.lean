import Mathlib

namespace CmSingleFieldAux

structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Eis

theorem ext {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Zero Eis := ⟨⟨0, 0⟩⟩
instance : One Eis := ⟨⟨1, 0⟩⟩
instance : Add Eis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Eis := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Eis := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul Eis := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

@[simp] theorem zero_a : (0 : Eis).a = 0 := rfl
@[simp] theorem zero_b : (0 : Eis).b = 0 := rfl
@[simp] theorem one_a : (1 : Eis).a = 1 := rfl
@[simp] theorem one_b : (1 : Eis).b = 0 := rfl
@[simp] theorem add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : Eis) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Eis) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Eis) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Eis) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing Eis :=
  { zero_add := fun x => by apply Eis.ext <;> simp
    , add_assoc := fun x y z => by apply Eis.ext <;> simp <;> ring
    , add_zero := fun x => by apply Eis.ext <;> simp
    , nsmul := nsmulRec
    , zsmul := zsmulRec
    , neg_add_cancel := fun x => by apply Eis.ext <;> simp
    , add_comm := fun x y => by apply Eis.ext <;> simp <;> ring
    , mul_assoc := fun x y z => by apply Eis.ext <;> simp <;> ring
    , left_distrib := fun x y z => by apply Eis.ext <;> simp <;> ring
    , right_distrib := fun x y z => by apply Eis.ext <;> simp <;> ring
    , zero_mul := fun x => by apply Eis.ext <;> simp
    , mul_zero := fun x => by apply Eis.ext <;> simp
    , one_mul := fun x => by apply Eis.ext <;> simp
    , mul_one := fun x => by apply Eis.ext <;> simp
    , mul_comm := fun x y => by apply Eis.ext <;> simp <;> ring
    , sub_eq_add_neg := fun x y => by apply Eis.ext <;> simp [sub_eq_add_neg] }

@[simp] theorem natCast_a (n : ℕ) : (n : Eis).a = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.cast_succ, ih]

@[simp] theorem natCast_b (n : ℕ) : (n : Eis).b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.cast_succ, ih]

@[simp] theorem intCast_a (n : ℤ) : (n : Eis).a = n := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [Int.cast_negSucc]
    simp [Int.negSucc_eq]

@[simp] theorem intCast_b (n : ℤ) : (n : Eis).b = 0 := by
  cases n with
  | ofNat m => simp
  | negSucc m => rw [Int.cast_negSucc]; simp

@[simp] theorem two_a : (2 : Eis).a = 2 := rfl
@[simp] theorem two_b : (2 : Eis).b = 0 := rfl
@[simp] theorem three_a : (3 : Eis).a = 3 := rfl
@[simp] theorem three_b : (3 : Eis).b = 0 := rfl
@[simp] theorem four_a : (4 : Eis).a = 4 := rfl
@[simp] theorem four_b : (4 : Eis).b = 0 := rfl

def ω : Eis := ⟨0, 1⟩
def lam : Eis := ⟨1, -1⟩
def conj (z : Eis) : Eis := ⟨z.a - z.b, -z.b⟩
def normZ (z : Eis) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2
def normN (z : Eis) : ℕ := (normZ z).toNat

theorem normZ_nonneg (z : Eis) : 0 ≤ normZ z := by
  dsimp only [normZ]
  nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]

theorem normN_cast (z : Eis) : (normN z : ℤ) = normZ z :=
  Int.toNat_of_nonneg (normZ_nonneg z)

theorem normZ_mul (x y : Eis) : normZ (x * y) = normZ x * normZ y := by
  dsimp only [normZ, mul_a, mul_b]
  ring

theorem normN_mul (x y : Eis) : normN (x * y) = normN x * normN y := by
  zify
  rw [normN_cast, normN_cast, normN_cast, normZ_mul]

theorem normN_pow (x : Eis) (n : ℕ) : normN (x ^ n) = normN x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, normN_mul, ih]

theorem normZ_eq_zero {z : Eis} : normZ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    dsimp only [normZ] at h
    have h4 : (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 0 := by linarith
    have hb : z.b = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    have ha : z.a = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    exact Eis.ext ha hb
  · rintro rfl
    rfl

theorem normN_eq_zero {z : Eis} : normN z = 0 ↔ z = 0 := by
  rw [← normZ_eq_zero, ← normN_cast]
  omega

theorem normN_pos {z : Eis} (hz : z ≠ 0) : 0 < normN z :=
  Nat.pos_of_ne_zero (fun h => hz (normN_eq_zero.mp h))

theorem mul_conj (z : Eis) : z * conj z = (normZ z : Eis) := by
  apply Eis.ext
  · simp only [mul_a, conj, intCast_a, normZ]; ring
  · simp only [mul_b, conj, intCast_b]; ring

theorem conj_mul (x y : Eis) : conj (x * y) = conj x * conj y := by
  apply Eis.ext <;> simp [conj] <;> ring

theorem conj_add (x y : Eis) : conj (x + y) = conj x + conj y := by
  apply Eis.ext <;> simp [conj] <;> ring

theorem conj_sub (x y : Eis) : conj (x - y) = conj x - conj y := by
  apply Eis.ext <;> simp [conj] <;> ring

theorem conj_pow (x : Eis) (n : ℕ) : conj (x ^ n) = conj x ^ n := by
  induction n with
  | zero => apply Eis.ext <;> simp [conj]
  | succ n ih => rw [pow_succ, pow_succ, conj_mul, ih]

theorem conj_conj (z : Eis) : conj (conj z) = z := by
  apply Eis.ext <;> simp [conj]

theorem normN_conj (z : Eis) : normN (conj z) = normN z := by
  zify
  rw [normN_cast, normN_cast]
  dsimp only [normZ, conj]
  ring

theorem normN_neg (z : Eis) : normN (-z) = normN z := by
  zify
  rw [normN_cast, normN_cast]
  dsimp only [normZ, neg_a, neg_b]
  ring

theorem normN_one : normN 1 = 1 := rfl
theorem normN_omega : normN ω = 1 := rfl
theorem normN_lam : normN lam = 3 := rfl
theorem normN_two : normN 2 = 4 := rfl

theorem normN_natCast (n : ℕ) : normN (n : Eis) = n ^ 2 := by
  zify
  rw [normN_cast]
  dsimp only [normZ]
  simp [sq]

theorem omega_sq : ω ^ 2 = -1 - ω := by
  apply Eis.ext <;> simp [ω, sq]

theorem omega_cube : ω ^ 3 = 1 := by
  apply Eis.ext <;> simp [ω, pow_succ]

theorem lam_sq : lam ^ 2 = -3 * ω := by
  apply Eis.ext <;> simp [lam, ω, sq]

theorem three_eq_lam_sq : (3 : Eis) = -(ω ^ 2) * lam ^ 2 := by
  apply Eis.ext <;> simp [ω, lam, sq]

theorem conj_lam : conj lam = -(ω ^ 2) * lam := by
  apply Eis.ext <;> simp [lam, ω, conj, sq]

instance : Nontrivial Eis := ⟨⟨0, 1, by intro h; have := congrArg Eis.a h; simp at this⟩⟩

instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : normN x * normN y = 0 := by rw [← normN_mul, h]; rfl
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl (normN_eq_zero.mp hx)
    · exact Or.inr (normN_eq_zero.mp hy)

instance : IsDomain Eis := NoZeroDivisors.to_isDomain Eis

private def roundDiv (m n : ℤ) : ℤ := (2 * m + n) / (2 * n)

private theorem roundDiv_sq_bound (m n : ℤ) (hn : 0 < n) :
    4 * (m - n * roundDiv m n) ^ 2 ≤ n ^ 2 := by
  dsimp only [roundDiv]
  have h2n : 0 < 2 * n := by omega
  have hmod1 : 0 ≤ (2 * m + n) % (2 * n) := Int.emod_nonneg _ h2n.ne'
  have hmod2 : (2 * m + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos _ h2n
  have hdiv : 2 * n * ((2 * m + n) / (2 * n)) + (2 * m + n) % (2 * n) = 2 * m + n :=
    Int.mul_ediv_add_emod _ _
  have h1 : -n ≤ 2 * (m - n * ((2 * m + n) / (2 * n))) := by linarith
  have h2 : 2 * (m - n * ((2 * m + n) / (2 * n))) ≤ n := by linarith
  nlinarith

private def edivEis (x y : Eis) : Eis :=
  if y = 0 then 0 else
    let p := x * conj y
    let n := normZ y
    ⟨roundDiv p.a n, roundDiv p.b n⟩

private def emodEis (x y : Eis) : Eis := x - y * edivEis x y

private theorem emodEis_normN_lt (x : Eis) {y : Eis} (hy : y ≠ 0) :
    normN (emodEis x y) < normN y := by
  have hn_pos : 0 < normZ y := by
    have := normN_pos hy
    have := normN_cast y
    omega
  set p := x * conj y
  set n := normZ y
  set q : Eis := ⟨roundDiv p.a n, roundDiv p.b n⟩
  have hq : edivEis x y = q := by simp [edivEis, hy, q, p, n]
  have hr : emodEis x y = x - y * q := by simp [emodEis, hq]
  have hrc : (x - y * q) * conj y = ⟨p.a - n * q.a, p.b - n * q.b⟩ := by
    have hmul : y * conj y = (n : Eis) := mul_conj y
    calc (x - y * q) * conj y = x * conj y - (y * conj y) * q := by ring
      _ = p - (n : Eis) * q := by rw [hmul]
      _ = ⟨p.a - n * q.a, p.b - n * q.b⟩ := by apply Eis.ext <;> simp
  set da := p.a - n * q.a
  set db := p.b - n * q.b
  have hda : 4 * da ^ 2 ≤ n ^ 2 := roundDiv_sq_bound p.a n hn_pos
  have hdb : 4 * db ^ 2 ≤ n ^ 2 := roundDiv_sq_bound p.b n hn_pos
  have hdab : -(n ^ 2) ≤ 4 * da * db := by
    nlinarith [sq_nonneg (2 * da + 2 * db)]
  have hnorm_rc : 4 * normZ ((x - y * q) * conj y) ≤ 3 * n ^ 2 := by
    rw [hrc]
    dsimp only [normZ]
    linarith
  have hnorm_rc_lt : normZ ((x - y * q) * conj y) < n ^ 2 := by nlinarith
  rw [normZ_mul, show normZ (conj y) = n from by
    rw [← normN_cast, normN_conj, normN_cast]] at hnorm_rc_lt
  have hltZ : normZ (x - y * q) < n := by nlinarith
  rw [hr]
  zify
  rw [normN_cast, normN_cast]
  exact hltZ

noncomputable instance : EuclideanDomain Eis where
  quotient := edivEis
  remainder := emodEis
  quotient_zero x := by simp [edivEis]
  quotient_mul_add_remainder_eq x y := by
    simp only [emodEis]
    ring
  r x y := normN x < normN y
  r_wellFounded := InvImage.wf normN wellFounded_lt
  remainder_lt x y hy := emodEis_normN_lt x hy
  mul_left_not_lt x y hy := by
    show ¬ normN (x * y) < normN x
    rw [normN_mul]
    have h1 : 1 ≤ normN y := normN_pos hy
    nlinarith

theorem isUnit_iff_normN_eq_one {z : Eis} : IsUnit z ↔ normN z = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h : normN u * normN v = 1 := by rw [← normN_mul, huv]; rfl
    exact (mul_eq_one.mp h).1
  · intro hn
    have hmc : z * conj z = 1 := by
      rw [mul_conj, ← normN_cast, hn]
      simp
    exact isUnit_iff_exists_inv.mpr ⟨conj z, hmc⟩

theorem unit_cases {u : Eis} (hu : normN u = 1) :
    u = 1 ∨ u = -1 ∨ u = ω ∨ u = -ω ∨ u = ω ^ 2 ∨ u = -(ω ^ 2) := by
  have hZ : u.a ^ 2 - u.a * u.b + u.b ^ 2 = 1 := by
    have := normN_cast u
    rw [hu] at this
    exact this.symm
  have ha2 : 3 * u.a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * u.b - u.a)]
  have hb2 : 3 * u.b ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * u.a - u.b)]
  have ha : -1 ≤ u.a ∧ u.a ≤ 1 := by constructor <;> nlinarith
  have hb : -1 ≤ u.b ∧ u.b ≤ 1 := by constructor <;> nlinarith
  have h1 : u.a = -1 ∨ u.a = 0 ∨ u.a = 1 := by omega
  have h2 : u.b = -1 ∨ u.b = 0 ∨ u.b = 1 := by omega
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · right; right; right; right; left; apply Eis.ext <;> simp [ω, sq, h1, h2]
  · right; left; apply Eis.ext <;> simp [h1, h2]
  · exfalso; rw [h1, h2] at hZ; norm_num at hZ
  · right; right; right; left; apply Eis.ext <;> simp [ω, h1, h2]
  · exfalso; rw [h1, h2] at hZ; norm_num at hZ
  · right; right; left; apply Eis.ext <;> simp [ω, h1, h2]
  · exfalso; rw [h1, h2] at hZ; norm_num at hZ
  · left; apply Eis.ext <;> simp [h1, h2]
  · right; right; right; right; right; apply Eis.ext <;> simp [ω, sq, h1, h2]

theorem normN_ne_two (z : Eis) : normN z ≠ 2 := by
  intro h
  have hZ : z.a ^ 2 - z.a * z.b + z.b ^ 2 = 2 := by
    have := normN_cast z; rw [h] at this; exact this.symm
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 = 2 := by rw [hZ]; decide
  have h1 : (z.a + z.b) ^ 2 - 3 * (z.a * z.b) = z.a ^ 2 - z.a * z.b + z.b ^ 2 := by ring
  rw [← h1] at hmod
  have h2 : ((z.a + z.b) % 3) ^ 2 % 3 = 2 := by
    have : ((z.a + z.b) ^ 2 - 3 * (z.a * z.b)) % 3 = ((z.a + z.b) % 3) ^ 2 % 3 := by
      rw [Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, sq, Int.mul_emod, ← sq]
    rw [← this, hmod]
  have hr : (z.a + z.b) % 3 = 0 ∨ (z.a + z.b) % 3 = 1 ∨ (z.a + z.b) % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at h2 <;> norm_num at h2

theorem two_prime : Prime (2 : Eis) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_normN_eq_one, normN_two]; decide, ?_⟩
  intro x y hxy
  have hn : normN x * normN y = 4 := by rw [← normN_mul, ← hxy]; exact normN_two
  have hx : normN x ≠ 2 := normN_ne_two x
  have h1 : normN x = 1 ∨ normN y = 1 := by
    have hle : normN x ≤ 4 := by
      have hy1 : 1 ≤ normN y := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hn; omega)
      nlinarith
    have : normN x = 0 ∨ normN x = 1 ∨ normN x = 2 ∨ normN x = 3 ∨ normN x = 4 := by omega
    rcases this with h | h | h | h | h
    · rw [h, zero_mul] at hn; omega
    · left; exact h
    · exact absurd h hx
    · rw [h] at hn; omega
    · right; rw [h] at hn; omega
  rcases h1 with h1 | h1
  · left; exact isUnit_iff_normN_eq_one.mpr h1
  · right; exact isUnit_iff_normN_eq_one.mpr h1

theorem lam_prime : Prime lam := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨by rw [isUnit_iff_normN_eq_one, normN_lam]; decide, ?_⟩
  intro x y hxy
  have hn : normN x * normN y = 3 := by rw [← normN_mul, ← hxy]; exact normN_lam
  have hd : normN x ∣ 3 := ⟨normN y, hn.symm⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · left; exact isUnit_iff_normN_eq_one.mpr h
  · right; exact isUnit_iff_normN_eq_one.mpr (by rw [h] at hn; omega)

theorem two_dvd_iff (z : Eis) : (2 : Eis) ∣ z ↔ 2 ∣ z.a ∧ 2 ∣ z.b := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.a, by simp⟩, ⟨w.b, by simp⟩⟩
  · rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
    refine ⟨⟨ka, kb⟩, ?_⟩
    apply Eis.ext <;> simp [hka, hkb]

theorem two_dvd_of_two_dvd_normN {z : Eis} (h : 2 ∣ normN z) : (2 : Eis) ∣ z := by
  rw [two_dvd_iff]
  have hZ : (2 : ℤ) ∣ z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
    have h1 : (2 : ℤ) ∣ (normN z : ℤ) := by exact_mod_cast h
    rwa [normN_cast] at h1
  set qa := z.a / 2
  set ra := z.a % 2
  set qb := z.b / 2
  set rb := z.b % 2
  have hza : z.a = 2 * qa + ra := (Int.mul_ediv_add_emod z.a 2).symm
  have hzb : z.b = 2 * qb + rb := (Int.mul_ediv_add_emod z.b 2).symm
  have hrem : (2 : ℤ) ∣ ra ^ 2 - ra * rb + rb ^ 2 := by
    have hdiff : z.a ^ 2 - z.a * z.b + z.b ^ 2 - (ra ^ 2 - ra * rb + rb ^ 2) =
        2 * (2 * qa ^ 2 + 2 * qa * ra - 2 * qa * qb - qa * rb - ra * qb + 2 * qb ^ 2 + 2 * qb * rb) := by
      rw [hza, hzb]; ring
    have h2d : (2 : ℤ) ∣ z.a ^ 2 - z.a * z.b + z.b ^ 2 - (ra ^ 2 - ra * rb + rb ^ 2) :=
      ⟨_, hdiff⟩
    simpa using dvd_sub hZ h2d
  have ha : ra = 0 ∨ ra = 1 := by omega
  have hb : rb = 0 ∨ rb = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
  · rw [ha, hb] at hrem; norm_num at hrem
  · rw [ha, hb] at hrem; norm_num at hrem
  · rw [ha, hb] at hrem; norm_num at hrem

theorem lam_dvd_iff (z : Eis) : lam ∣ z ↔ 3 ∣ (z.a + z.b) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.b, ?_⟩
    simp [lam]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.a - k, k⟩, ?_⟩
    apply Eis.ext
    · simp [lam]
    · simp [lam]; linarith

theorem lam_dvd_of_three_dvd_normN {z : Eis} (h : 3 ∣ normN z) : lam ∣ z := by
  rw [lam_dvd_iff]
  have hZ : (3 : ℤ) ∣ z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
    have h1 : (3 : ℤ) ∣ (normN z : ℤ) := by exact_mod_cast h
    rwa [normN_cast] at h1
  have hsq : (3 : ℤ) ∣ (z.a + z.b) ^ 2 := by
    have : (z.a + z.b) ^ 2 = (z.a ^ 2 - z.a * z.b + z.b ^ 2) + 3 * (z.a * z.b) := by ring
    rw [this]
    exact dvd_add hZ (dvd_mul_right 3 _)
  exact Int.prime_three.dvd_of_dvd_pow hsq

theorem two_pow_dvd_of_normN {z : Eis} : ∀ a : ℕ, 2 ^ (2 * a) ∣ normN z → (2 : Eis) ^ a ∣ z := by
  intro a
  induction a generalizing z with
  | zero => intro _; exact one_dvd z
  | succ a ih =>
    intro h
    have h2 : 2 ∣ normN z := (dvd_pow_self 2 (by omega)).trans h
    obtain ⟨w, rfl⟩ := two_dvd_of_two_dvd_normN h2
    rw [normN_mul, normN_two] at h
    have h' : 2 ^ (2 * a) ∣ normN w := by
      have hexp : 2 ^ (2 * (a + 1)) = 4 * 2 ^ (2 * a) := by
        rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]; ring
      rw [hexp] at h
      exact (mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0)).mp h
    obtain ⟨u, hu⟩ := ih h'
    exact ⟨u, by rw [hu, pow_succ']; ring⟩

theorem lam_pow_dvd_of_normN {z : Eis} : ∀ m : ℕ, 3 ^ m ∣ normN z → lam ^ m ∣ z := by
  intro m
  induction m generalizing z with
  | zero => intro _; exact one_dvd z
  | succ m ih =>
    intro h
    have h3 : 3 ∣ normN z := (dvd_pow_self 3 (by omega)).trans h
    obtain ⟨w, rfl⟩ := lam_dvd_of_three_dvd_normN h3
    rw [normN_mul, normN_lam] at h
    have h' : 3 ^ m ∣ normN w := by
      rw [pow_succ'] at h
      exact (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp h
    obtain ⟨u, hu⟩ := ih h'
    exact ⟨u, by rw [hu, pow_succ']; ring⟩

theorem alpha_associated (a c : ℕ) :
    Associated (((2 ^ a * 3 ^ c : ℕ) : Eis) * lam) ((2 : Eis) ^ a * lam ^ (2 * c + 1)) := by
  have hu : (-(ω ^ 2)) * (-ω) = 1 := by apply Eis.ext <;> simp [ω, sq]
  have hunit : IsUnit ((-ω) ^ c) :=
    (isUnit_iff_exists_inv.mpr ⟨-(ω ^ 2), by rw [mul_comm]; exact hu⟩).pow c
  obtain ⟨u, hu_eq⟩ := hunit
  refine ⟨u, ?_⟩
  rw [hu_eq]
  push_cast
  rw [three_eq_lam_sq, mul_pow, ← pow_mul, pow_succ]
  calc (2 : Eis) ^ a * ((-(ω ^ 2)) ^ c * lam ^ (2 * c)) * lam * (-ω) ^ c
      = (2 : Eis) ^ a * (lam ^ (2 * c) * lam) * ((-(ω ^ 2)) * (-ω)) ^ c := by rw [mul_pow]; ring
    _ = (2 : Eis) ^ a * (lam ^ (2 * c) * lam) := by rw [hu, one_pow, mul_one]

theorem isRelPrime_two_lam : IsRelPrime (2 : Eis) lam := by
  intro d hd2 hd3
  rw [isUnit_iff_normN_eq_one]
  obtain ⟨w2, hw2⟩ := hd2
  obtain ⟨w3, hw3⟩ := hd3
  have h1 : normN d ∣ 4 := ⟨normN w2, by rw [← normN_mul, ← hw2, normN_two]⟩
  have h2 : normN d ∣ 3 := ⟨normN w3, by rw [← normN_mul, ← hw3, normN_lam]⟩
  have hgcd : normN d ∣ Nat.gcd 4 3 := Nat.dvd_gcd h1 h2
  exact Nat.dvd_one.mp (by simpa using hgcd)

theorem alpha_dvd_of_normN {a c : ℕ} {z : Eis}
    (h : 3 * (2 ^ a * 3 ^ c) ^ 2 ∣ normN z) :
    ((2 ^ a * 3 ^ c : ℕ) : Eis) * lam ∣ z := by
  have h2 : 2 ^ (2 * a) ∣ normN z := by
    have : 2 ^ (2 * a) ∣ 3 * (2 ^ a * 3 ^ c) ^ 2 := by
      refine ⟨3 * 3 ^ (2 * c), ?_⟩
      rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    exact this.trans h
  have h3 : 3 ^ (2 * c + 1) ∣ normN z := by
    have : 3 ^ (2 * c + 1) ∣ 3 * (2 ^ a * 3 ^ c) ^ 2 := by
      refine ⟨2 ^ (2 * a), ?_⟩
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ']; ring
    exact this.trans h
  have hd2 : (2 : Eis) ^ a ∣ z := two_pow_dvd_of_normN a h2
  have hd3 : lam ^ (2 * c + 1) ∣ z := lam_pow_dvd_of_normN (2 * c + 1) h3
  have hcop : IsRelPrime ((2 : Eis) ^ a) (lam ^ (2 * c + 1)) :=
    (isRelPrime_two_lam.pow_left).pow_right
  have hprod : (2 : Eis) ^ a * lam ^ (2 * c + 1) ∣ z := hcop.mul_dvd hd2 hd3
  exact (alpha_associated a c).dvd.trans hprod

noncomputable def ωC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem ωC_sq : ωC ^ 2 = -1 - ωC := by
  apply Complex.ext
  · simp only [sq, ωC, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [sq, ωC, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im]
    ring

noncomputable def toC : Eis →+* ℂ where
  toFun z := (z.a : ℂ) + (z.b : ℂ) * ωC
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hsq : ωC * ωC = -1 - ωC := by rw [← sq]; exact ωC_sq
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * hsq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_a, add_b, Int.cast_add]
    ring

theorem norm_toC_sq (z : Eis) : ‖toC z‖ ^ 2 = (normN z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (toC z).re = (z.a : ℝ) - (z.b : ℝ) / 2 := by
    simp only [toC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ωC, Complex.add_re,
      Complex.intCast_re, Complex.mul_re, Complex.intCast_im, zero_mul, sub_zero]
    ring
  have him : (toC z).im = (z.b : ℝ) * (Real.sqrt 3 / 2) := by
    simp only [toC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ωC, Complex.add_im,
      Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul, add_zero, zero_add]
  rw [hre, him]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcast : (normN z : ℝ) = (z.a : ℝ) ^ 2 - (z.a : ℝ) * (z.b : ℝ) + (z.b : ℝ) ^ 2 := by
    have := normN_cast z
    dsimp only [normZ] at this
    exact_mod_cast this
  rw [hcast]
  nlinarith

theorem toC_im (z : Eis) : (toC z).im = (z.b : ℝ) * (Real.sqrt 3 / 2) := by
  simp only [toC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ωC, Complex.add_im,
    Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul, add_zero, zero_add]

theorem norm_toC_ge_one {z : Eis} (hz : z ≠ 0) : (1 : ℝ) ≤ ‖toC z‖ := by
  have h1 : (1 : ℝ) ≤ ‖toC z‖ ^ 2 := by
    rw [norm_toC_sq]
    have := normN_pos hz
    exact_mod_cast this
  nlinarith [norm_nonneg (toC z)]

end Eis

end CmSingleFieldAux
