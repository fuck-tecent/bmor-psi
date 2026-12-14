import Mathlib

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical

abbrev Q21 := QuadraticAlgebra ℤ 5 1

private theorem discr_not_square : ¬ IsSquare (QuadraticAlgebra.discr (5 : ℤ) 1) := by
  rintro ⟨x, hx⟩
  change (1 : ℤ) ^ 2 + 4 * 5 = x * x at hx
  have h1 : x ≤ 4 := by
    by_contra h
    have : 5 ≤ x := by omega
    nlinarith
  have h2 : -4 ≤ x := by
    by_contra h
    have : x ≤ -5 := by omega
    nlinarith
  interval_cases x <;> norm_num at hx

instance instIsDomainQ21 : IsDomain Q21 :=
  QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square

lemma q21_norm_eq_zero_iff (z : Q21) : z.norm = 0 ↔ z = 0 := by
  simpa only [mem_nonZeroDivisors_iff_ne_zero, not_iff_not] using
    not_congr (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff (z := z))

lemma q21_norm_ne_zero {z : Q21} (hz : z ≠ 0) : z.norm ≠ 0 :=
  mt (q21_norm_eq_zero_iff z).mp hz

lemma q21_norm_def (z : Q21) : z.norm = z.re ^ 2 + z.re * z.im - 5 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma q21_mul_star (z : Q21) : z * star z = (z.norm : Q21) := by
  simpa using (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

lemma q21_isUnit_iff (z : Q21) : IsUnit z ↔ z.norm.natAbs = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]

def qnorm (z : Q21) : ℕ := z.norm.natAbs

@[simp] lemma qnorm_zero : qnorm 0 = 0 := by simp [qnorm]
@[simp] lemma qnorm_one : qnorm 1 = 1 := by simp [qnorm]
@[simp] lemma qnorm_neg (z : Q21) : qnorm (-z) = qnorm z := by
  simp [qnorm, QuadraticAlgebra.norm_def]

lemma qnorm_mul (x y : Q21) : qnorm (x * y) = qnorm x * qnorm y := by
  simp [qnorm, map_mul, Int.natAbs_mul]

lemma qnorm_pow (x : Q21) (k : ℕ) : qnorm (x ^ k) = qnorm x ^ k := by
  simp [qnorm, map_pow, Int.natAbs_pow]

lemma qnorm_eq_zero_iff (z : Q21) : qnorm z = 0 ↔ z = 0 := by
  simp [qnorm, q21_norm_eq_zero_iff]

lemma qnorm_pos_iff (z : Q21) : 0 < qnorm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, qnorm_eq_zero_iff]

lemma qnorm_eq_one_iff (z : Q21) : qnorm z = 1 ↔ IsUnit z :=
  (q21_isUnit_iff z).symm

lemma qnorm_dvd_of_dvd {a b : Q21} (h : a ∣ b) : qnorm a ∣ qnorm b := by
  rcases h with ⟨c, rfl⟩
  rw [qnorm_mul]
  exact dvd_mul_right _ _

lemma qnorm_eq_of_associated {a b : Q21} (h : Associated a b) : qnorm a = qnorm b := by
  rcases h with ⟨u, rfl⟩
  rw [qnorm_mul, (qnorm_eq_one_iff _).mpr u.isUnit, mul_one]

lemma two_le_qnorm_of_prime {p : Q21} (hp : Prime p) : 2 ≤ qnorm p := by
  have h0 : qnorm p ≠ 0 := (qnorm_eq_zero_iff p).not.mpr hp.ne_zero
  have h1 : qnorm p ≠ 1 := (qnorm_eq_one_iff p).not.mpr hp.not_isUnit
  omega

private lemma int_round_sq (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4 * (x - q * n) ^ 2 ≤ n ^ 2 := by
  have hpos : ∀ (y m : ℤ), 0 < m → ∃ q : ℤ, 4 * (y - q * m) ^ 2 ≤ m ^ 2 := by
    intro y m hm
    set r := Int.emod y m
    have hr0 : 0 ≤ r := Int.emod_nonneg y (ne_of_gt hm)
    have hrm : r < m := Int.emod_lt_of_pos y hm
    have hdiv : m * (y / m) + r = y := Int.mul_ediv_add_emod y m
    by_cases hle : 2 * r ≤ m
    · refine ⟨y / m, ?_⟩
      have hsub : y - (y / m) * m = r := by linarith
      rw [hsub]; nlinarith
    · refine ⟨y / m + 1, ?_⟩
      have hsub : y - (y / m + 1) * m = r - m := by linarith
      rw [hsub]; nlinarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases hpos x (-n) (by omega) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have heq : x - -q * n = x - q * -n := by ring
    rw [heq]; nlinarith
  · exact hpos x n hgt

private def near21 (n x y : ℤ) : Prop :=
  ∃ i j : ℤ, |(x - (2*i+j)*n)^2 - 21*(y-j*n)^2| < 4*n^2

private lemma near21_pos (n x y : ℤ) (hn : 0 < n) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ n) (hy : 2*y ≤ n) : near21 n x y := by
  have hn2 : 0 < n^2 := sq_pos_of_pos hn
  have hx2 : x^2 ≤ n^2 := by nlinarith
  have hy2 : 4*y^2 ≤ n^2 := by nlinarith
  by_cases a : 21*y^2 < 4*n^2+x^2
  · refine ⟨0, 0, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> nlinarith only [a, hx2, hn2, sq_nonneg y]
  have hband : n^2 ≤ (2*n-x)^2 ∧ (2*n-x)^2 ≤ 4*n^2 := by
    constructor <;> nlinarith
  by_cases b : 21*y^2 < 4*n^2+(2*n-x)^2
  · refine ⟨1, 0, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> nlinarith only [b, a, hband.2, hn2, sq_nonneg x]
  have hu : 2*n ≤ 3*x := by
    by_contra! h
    have hs : (4*n)^2 ≤ (3*(2*n-x))^2 := by nlinarith
    nlinarith only [hs, b, hy2, hn2]
  have hv : 9*n ≤ 20*y := by
    by_contra! h
    have hs : (20*y)^2 ≤ (9*n)^2 := by nlinarith
    nlinarith only [hs, b, hband.1, hn2]
  have hu1 : (5*n)^2 ≤ (3*(x+n))^2 := by nlinarith
  have hu2 : (x+n)^2 ≤ (2*n)^2 := by nlinarith
  have hv1 : (20*(n-y))^2 ≤ (11*n)^2 := by nlinarith
  have hv2 : n^2 ≤ (2*(n-y))^2 := by nlinarith
  refine ⟨-1, 1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> nlinarith only [hu1, hu2, hv1, hv2, hn2]

private lemma near21_any (n x y : ℤ) (hn : n ≠ 0) (hx : x^2 ≤ n^2)
    (hy : 4*y^2 ≤ n^2) : near21 n x y := by
  have hu : |x| ≤ |n| := sq_le_sq.mp hx
  have hv : 2*|y| ≤ |n| := by
    have he : |2*y| ≤ |n| := sq_le_sq.mp (by nlinarith)
    simpa [abs_mul] using he
  have ha := near21_pos |n| |x| |y| (abs_pos.mpr hn) (abs_nonneg _) (abs_nonneg _) hu hv
  have hb : near21 n |x| |y| := by
    rcases le_total 0 n with h | h
    · rwa [abs_of_nonneg h] at ha
    rw [abs_of_nonpos h] at ha
    obtain ⟨i,j,hij⟩ := ha
    refine ⟨-i, -j, ?_⟩
    ring_nf at hij ⊢
    exact hij
  have hc : near21 n x |y| := by
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h] at hb
    rw [abs_of_nonpos h] at hb
    obtain ⟨i,j,hij⟩ := hb
    refine ⟨-i-j, j, ?_⟩
    ring_nf at hij ⊢
    exact hij
  rcases le_total 0 y with h | h
  · rwa [abs_of_nonneg h] at hc
  rw [abs_of_nonpos h] at hc
  obtain ⟨i,j,hij⟩ := hc
  refine ⟨i+j, -j, ?_⟩
  ring_nf at hij ⊢
  exact hij

private lemma q21_round (a b n : ℤ) (hn : n ≠ 0) :
    ∃ u v : ℤ, |(a-u*n)^2+(a-u*n)*(b-v*n)-5*(b-v*n)^2| < n^2 := by
  obtain ⟨v,hv⟩ := int_round_sq b n hn
  obtain ⟨u,hu⟩ := int_round_sq (2*a+(b-v*n)) (2*n) (by omega)
  obtain ⟨i,j,hij⟩ := near21_any n (2*a+(b-v*n)-u*(2*n)) (b-v*n) hn
    (by nlinarith only [hu]) hv
  refine ⟨u+i,v+j,?_⟩
  rw [abs_lt] at hij ⊢
  constructor <;> nlinarith only [hij.1,hij.2]

lemma q21_div_rem (a b : Q21) (hb : b ≠ 0) :
    ∃ q r : Q21, a = b * q + r ∧ qnorm r < qnorm b := by
  set n : ℤ := b.norm
  have hn : n ≠ 0 := q21_norm_ne_zero hb
  set c : Q21 := a * star b
  obtain ⟨q1, q2, hq⟩ := q21_round c.re c.im n hn
  set q : Q21 := ⟨q1, q2⟩
  set r : Q21 := a - b * q
  refine ⟨q, r, by ring, ?_⟩
  have hrb : r * star b = ⟨c.re - q1 * n, c.im - q2 * n⟩ := by
    have h1 : r * star b = c - (b * star b) * q := by dsimp [r, c]; ring
    rw [h1, q21_mul_star]
    ext <;> simp <;> ring
  have hnorm_lhs : (r * star b).norm = r.norm * n := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  have hlt_sq : |r.norm * n| < n ^ 2 := by
    rw [← hnorm_lhs, hrb, q21_norm_def]
    exact hq
  have hlt_abs : |r.norm| * |n| < |n| * |n| := by
    rw [← abs_mul, ← sq, sq_abs]; exact hlt_sq
  have hrlt : |r.norm| < |n| := lt_of_mul_lt_mul_right hlt_abs (abs_pos.mpr hn).le
  dsimp [qnorm]
  zify
  simpa [Int.natCast_natAbs] using hrlt

noncomputable instance instEuclideanDomainQ21 : EuclideanDomain Q21 where
  quotient := fun a b =>
    if hb : b = 0 then 0 else Classical.choose (q21_div_rem a b hb)
  remainder := fun a b =>
    if hb : b = 0 then a else Classical.choose (Classical.choose_spec (q21_div_rem a b hb))
  quotient_zero := fun a => by simp
  quotient_mul_add_remainder_eq := fun a b => by
    by_cases hb : b = 0
    · simp [hb]
    · simp only [dite_eq_right hb]
      exact (Classical.choose_spec (Classical.choose_spec (q21_div_rem a b hb))).1.symm
  r := fun a b => qnorm a < qnorm b
  r_wellFounded := InvImage.wf qnorm wellFounded_lt
  remainder_lt := fun a b hb => by
    simp only [dite_eq_right hb]
    exact (Classical.choose_spec (Classical.choose_spec (q21_div_rem a b hb))).2
  mul_left_not_lt := fun a b hb => by
    show ¬ qnorm (a * b) < qnorm a
    rw [qnorm_mul]
    have hbp : 1 ≤ qnorm b := (qnorm_pos_iff b).mpr hb
    nlinarith

lemma q21_norm_zero : (0 : Q21).norm = 0 := QuadraticAlgebra.norm_zero
lemma q21_norm_one : (1 : Q21).norm = 1 := QuadraticAlgebra.norm_one
lemma q21_norm_natCast (n : ℕ) : (n : Q21).norm = (n : ℤ)^2 := QuadraticAlgebra.norm_natCast n
lemma q21_norm_intCast (n : ℤ) : (n : Q21).norm = n^2 := by
  simpa using (QuadraticAlgebra.norm_intCast (R := ℤ) (a := 5) (b := 1) n)

lemma q21_re_zero : (0 : Q21).re = 0 := rfl
lemma q21_im_zero : (0 : Q21).im = 0 := rfl
lemma q21_re_one : (1 : Q21).re = 1 := rfl
lemma q21_im_one : (1 : Q21).im = 0 := rfl
lemma q21_re_natCast (n : ℕ) : (n : Q21).re = n := rfl
lemma q21_im_natCast (n : ℕ) : (n : Q21).im = 0 := rfl
lemma q21_re_intCast (n : ℤ) : (n : Q21).re = n := by simp
lemma q21_im_intCast (n : ℤ) : (n : Q21).im = 0 := rfl

end Q21Mitsui
