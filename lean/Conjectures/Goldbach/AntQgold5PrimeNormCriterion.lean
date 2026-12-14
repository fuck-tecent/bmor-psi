import Mathlib

/-! The rounding and Bézout construction adapt the proof in
`Conjectures/Goldbach/Zsqrt2InertPrime.lean` (goldbach-proofs, Apache-2.0). -/

namespace Dot.QGold5

private abbrev QGold := QuadraticAlgebra ℤ 1 1

private local instance : IsDomain QGold := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  norm_num [QuadraticAlgebra.discr]

open scoped nonZeroDivisors in
private lemma qgold5_norm_eq_zero_iff (z : QGold) : z.norm = 0 ↔ z = 0 := by
  simpa only [mem_nonZeroDivisors_iff_ne_zero, not_iff_not] using
    not_congr (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff (z := z))

private lemma qgold5_mul_star (z : QGold) :
    z * star z = (z.norm : QGold) := by
  simpa using (QuadraticAlgebra.algebraMap_norm_eq_mul_star z).symm

private lemma qgold5_isUnit_iff (z : QGold) :
    IsUnit z ↔ z.norm.natAbs = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]

private lemma int_round_sq (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4 * (x - q * n) ^ 2 ≤ n ^ 2 := by
  have hpos : ∀ (y m : ℤ), 0 < m → ∃ q : ℤ, 4 * (y - q * m) ^ 2 ≤ m ^ 2 := by
    intro y m hm
    set r := y % m
    have hr0 : 0 ≤ r := Int.emod_nonneg y (ne_of_gt hm)
    have hrm : r < m := Int.emod_lt_of_pos y hm
    have hdiv : m * (y / m) + r = y := Int.mul_ediv_add_emod y m
    by_cases hle : 2 * r ≤ m
    · refine ⟨y / m, ?_⟩
      have hsub : y - (y / m) * m = r := by linarith
      rw [hsub]
      nlinarith
    · refine ⟨y / m + 1, ?_⟩
      have hsub : y - (y / m + 1) * m = r - m := by linarith
      rw [hsub]
      nlinarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases hpos x (-n) (by omega) with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have heq : x - -q * n = x - q * -n := by ring
    rw [heq]
    nlinarith
  · exact hpos x n hgt

private lemma qgold5_div_rem (a b : QGold) (hb : b ≠ 0) :
    ∃ q r : QGold, a = b * q + r ∧ r.norm.natAbs < b.norm.natAbs := by
  set n : ℤ := b.norm
  have hn : n ≠ 0 := by
    intro h
    exact hb ((qgold5_norm_eq_zero_iff b).mp h)
  set c : QGold := a * star b
  rcases int_round_sq c.re n hn with ⟨q1, hq1⟩
  rcases int_round_sq c.im n hn with ⟨q2, hq2⟩
  set q : QGold := ⟨q1, q2⟩
  set r : QGold := a - b * q
  refine ⟨q, r, by ring, ?_⟩
  have hrb : r * star b = ⟨c.re - q1 * n, c.im - q2 * n⟩ := by
    have h1 : r * star b = c - (b * star b) * q := by
      dsimp [r, c]
      ring
    rw [h1, qgold5_mul_star]
    ext <;> simp <;> ring
  have hnorm_lhs : (r * star b).norm = r.norm * n := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  let X := c.re - q1 * n
  let Y := c.im - q2 * n
  have hnorm_rhs : (r * star b).norm = X^2 + X*Y - Y^2 := by
    rw [hrb]
    simp [QuadraticAlgebra.norm_def, X, Y]
    ring
  have hn2 : (0 : ℤ) < n ^ 2 := sq_pos_of_ne_zero hn
  have hlt_sq : |r.norm * n| < n ^ 2 := by
    rw [← hnorm_lhs, hnorm_rhs, abs_lt]
    have hx : 4 * X^2 ≤ n^2 := hq1
    have hy : 4 * Y^2 ≤ n^2 := hq2
    constructor <;> nlinarith only [hx, hy, hn2, sq_nonneg (X+Y), sq_nonneg (X-Y),
      sq_nonneg X, sq_nonneg Y]
  have hlt_abs : |r.norm| * |n| < |n| * |n| := by
    rw [← abs_mul, ← sq, sq_abs]
    exact hlt_sq
  have hnpos : (0 : ℤ) < |n| := abs_pos.mpr hn
  have hrlt : |r.norm| < |n| := lt_of_mul_lt_mul_right hlt_abs (le_of_lt hnpos)
  zify
  simpa [Int.natCast_natAbs] using hrlt

private lemma qgold5_exists_gcd (a b : QGold) (hb : b ≠ 0) :
    ∃ g x y : QGold, g = a * x + b * y ∧ g ∣ a ∧ g ∣ b := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ x y : QGold, a * x + b * y ≠ 0 ∧ (a * x + b * y).norm.natAbs = m
  have hne : ∃ m, P m :=
    ⟨b.norm.natAbs, 0, 1, by simpa using hb, by simp⟩
  let m0 := Nat.find hne
  rcases Nat.find_spec hne with ⟨x0, y0, hg0, hgnorm⟩
  set g : QGold := a * x0 + b * y0
  refine ⟨g, x0, y0, rfl, ?_, ?_⟩
  · rcases qgold5_div_rem a g hg0 with ⟨q, r, hqr, hlt⟩
    have hr0 : r = 0 := by
      by_contra hne_r
      have hrcomb : r = a * (1 - x0 * q) + b * (-y0 * q) := by
        have : r = a - g * q := eq_sub_of_add_eq' hqr.symm
        rw [this]
        dsimp [g]
        ring
      have hmem : P r.norm.natAbs :=
        ⟨1 - x0 * q, -y0 * q, by rw [← hrcomb]; exact hne_r, by rw [← hrcomb]⟩
      have hmin := Nat.find_min hne (m := r.norm.natAbs) (by rw [← hgnorm]; exact hlt)
      exact hmin hmem
    rw [hr0, add_zero] at hqr
    exact ⟨q, hqr⟩
  · rcases qgold5_div_rem b g hg0 with ⟨q, r, hqr, hlt⟩
    have hr0 : r = 0 := by
      by_contra hne_r
      have hrcomb : r = a * (-x0 * q) + b * (1 - y0 * q) := by
        have : r = b - g * q := eq_sub_of_add_eq' hqr.symm
        rw [this]
        dsimp [g]
        ring
      have hmem : P r.norm.natAbs :=
        ⟨-x0 * q, 1 - y0 * q, by rw [← hrcomb]; exact hne_r, by rw [← hrcomb]⟩
      have hmin := Nat.find_min hne (m := r.norm.natAbs) (by rw [← hgnorm]; exact hlt)
      exact hmin hmem
    rw [hr0, add_zero] at hqr
    exact ⟨q, hqr⟩

theorem prime_of_norm_prime (z : QuadraticAlgebra ℤ 1 1) (hp : z.norm.natAbs.Prime) :
    Prime z := by
  have hz : z ≠ 0 := by
    intro h
    subst z
    exact hp.ne_zero rfl
  refine ⟨hz, fun h => hp.ne_one ((qgold5_isUnit_iff z).mp h), ?_⟩
  intro a b hab
  by_cases hza : z ∣ a
  · exact Or.inl hza
  right
  rcases qgold5_exists_gcd a z hz with ⟨g, x, y, hg, hga, hgz⟩
  rcases hgz with ⟨d, hd⟩
  have hn : z.norm.natAbs = g.norm.natAbs * d.norm.natAbs := by
    rw [hd, map_mul, Int.natAbs_mul]
  have hgdiv : g.norm.natAbs ∣ z.norm.natAbs := ⟨_, hn⟩
  rcases (Nat.dvd_prime hp).mp hgdiv with hgu | hgz
  · rcases (qgold5_isUnit_iff g).mpr hgu with ⟨⟨u,v,huv,_⟩, h⟩
    change u = g at h
    subst u
    rcases hab with ⟨c,hc⟩
    refine ⟨c * (x * v) + b * (y * v), ?_⟩
    calc
      b = b * (g * v) := by rw [huv, mul_one]
      _ = (a * b) * (x * v) + z * (b * (y * v)) := by rw [hg]; ring
      _ = _ := by rw [hc]; ring
  · exfalso
    have hdu : d.norm.natAbs = 1 := by
      have : z.norm.natAbs * 1 = z.norm.natAbs * d.norm.natAbs := by
        simpa only [mul_one, hgz] using hn
      exact (mul_left_cancel₀ hp.ne_zero this).symm
    rcases (qgold5_isUnit_iff d).mpr hdu with ⟨⟨u,v,huv,_⟩, h⟩
    change u = d at h
    subst u
    rcases hga with ⟨c,hc⟩
    apply hza
    refine ⟨v*c, ?_⟩
    calc
      a = g*c := hc
      _ = (g*d)*(v*c) := by rw [mul_assoc g, ← mul_assoc d, huv, one_mul]
      _ = z*(v*c) := by rw [← hd]

end Dot.QGold5


namespace Dot.GoldFiveCriterion

abbrev G := QuadraticAlgebra ℤ 1 1
abbrev Mod (p : ℕ) := QuadraticAlgebra (ZMod p) 1 1

private theorem goldDiscrNotSquare : ¬ IsSquare (QuadraticAlgebra.discr (1 : ℤ) 1) := by
  rintro ⟨x, hx⟩
  change (1 : ℤ)^2 + 4*1 = x*x at hx
  have hu : x ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ x := by omega
    nlinarith
  have hl : -2 ≤ x := by
    by_contra h
    have h3 : x ≤ -3 := by omega
    nlinarith
  interval_cases x <;> norm_num at hx

theorem norm_ne_zero {z : G} (h : z ≠ 0) : z.norm ≠ 0 := by
  letI : IsDomain G := QuadraticAlgebra.Int.isDomain_iff.mpr goldDiscrNotSquare
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr h))

theorem nat_dvd_coordinates (p : ℕ) (z : G) :
    (p : G) ∣ z ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  rw [← map_natCast (algebraMap ℤ G) p]
  exact QuadraticAlgebra.algebraMap_dvd_iff

def reduce (p : ℕ) (z : G) : Mod p := ⟨z.re, z.im⟩

theorem reduce_mul (p : ℕ) (x y : G) : reduce p (x*y) = reduce p x * reduce p y := by
  ext <;> simp [reduce, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem reduce_eq_zero_iff (p : ℕ) (z : G) :
    reduce p z = 0 ↔ (p : G) ∣ z := by
  rw [nat_dvd_coordinates, QuadraticAlgebra.ext_iff]
  change ((z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0) ↔
    (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem rational_prime_of_noZero {p : ℕ} (hp : p.Prime)
    (h : ∀ x y : Mod p, x*y = 0 → x = 0 ∨ y = 0) : Prime (p : G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hr := congrArg (fun z : G => z.re) hz
    simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero] at hr
    exact hp.ne_zero (by exact_mod_cast hr)
  · intro hu
    have hn := Int.isUnit_iff_natAbs_eq.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu)
    rw [QuadraticAlgebra.norm_natCast] at hn
    simp [pow_two, Int.natAbs_mul] at hn
    nlinarith [hp.two_le]
  · intro a b hab
    have hh := (reduce_eq_zero_iff p (a*b)).mpr hab
    rw [reduce_mul] at hh
    exact (h _ _ hh).imp ((reduce_eq_zero_iff p a).mp) ((reduce_eq_zero_iff p b).mp)

theorem two_prime : Prime (2 : G) := by
  apply rational_prime_of_noZero Nat.prime_two
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h1 := congrArg (fun z : Mod 2 => z.re) h
  have h2 := congrArg (fun z : Mod 2 => z.im) h
  change a*c + 1*b*d = 0 at h1
  change a*d+b*c+1*b*d = 0 at h2
  have key : ∀ a b c d : ZMod 2, a*c + 1*b*d = 0 → a*d+b*c+1*b*d = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by decide
  simpa [QuadraticAlgebra.ext_iff] using key a b c d h1 h2

theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with he | he
  · exact hp.ne_one he
  · exact hp2 he

theorem rational_prime_of_nonsquare {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hs : ¬ IsSquare (5 : ZMod p)) : Prime (p : G) := by
  letI : NeZero (2 : ZMod p) := ⟨two_ne_zero_zmod Fact.out hp2⟩
  letI : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ZMod p) 1)) := ⟨by
    rw [show QuadraticAlgebra.discr (1 : ZMod p) 1 = 5 by
      unfold QuadraticAlgebra.discr
      ring]
    exact hs⟩
  letI : Field (Mod p) := inferInstanceAs (Field (QuadraticAlgebra (ZMod p) 1 1))
  exact rational_prime_of_noZero Fact.out (fun _ _ => mul_eq_zero.mp)

theorem rational_not_prime_of_square {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hs : IsSquare (5 : ZMod p)) : ¬ Prime (p : G) := by
  intro hprime
  have htwo := two_ne_zero_zmod Fact.out hp2
  obtain ⟨s, hs⟩ := hs
  let r : ZMod p := (1+s)/2
  have hr : r*r-r-1 = 0 := by
    dsimp [r]
    field_simp [htwo]
    linear_combination -hs
  let t : ℤ := r.val
  have ht : (t : ZMod p) = r := by
    change ((r.val : ℤ) : ZMod p) = r
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hreal : (((-t)*(t-1)+1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [ht]
    linear_combination -hr
  let u : G := ⟨-t, 1⟩
  let v : G := ⟨t-1, 1⟩
  have huv : (p : G) ∣ u*v := by
    apply (nat_dvd_coordinates p _).mpr
    constructor
    · change (p : ℤ) ∣ (-t)*(t-1)+1*1*1
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hreal
    · change (p : ℤ) ∣ (-t)*1+1*(t-1)+1*1*1
      rw [show (-t)*1+1*(t-1)+1*1*1 = 0 by ring]
      exact dvd_zero _
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rcases hprime.dvd_or_dvd huv with hu | hv
  · exact hpZ.not_dvd_one ((nat_dvd_coordinates p u).mp hu).2
  · exact hpZ.not_dvd_one ((nat_dvd_coordinates p v).mp hv).2

private theorem square_mod_five (p : ℕ) :
    IsSquare (p : ZMod 5) ↔ p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val (p : ZMod 5), ZMod.val_natCast]
  have h := Nat.mod_lt p (by decide : 0 < 5)
  generalize p % 5 = r at h ⊢
  change (∃ a : ZMod 5, (r : ZMod 5) = a*a) ↔ r = 0 ∨ r = 1 ∨ r = 4
  interval_cases r <;> decide

theorem rational_prime_iff {p : ℕ} (hp : p.Prime) :
    Prime (p : G) ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  by_cases hp2 : p = 2
  · subst p
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact two_prime
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := p) (by decide) hp2
  have hsq : IsSquare (5 : ZMod p) ↔ p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
    simpa using hrec.symm.trans (square_mod_five p)
  constructor
  · intro h
    by_contra hn
    have h0 : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4 := by omega
    exact rational_not_prime_of_square hp2 (hsq.mpr h0) h
  · intro h
    apply rational_prime_of_nonsquare hp2
    intro hbad
    have ho := hsq.mp hbad
    omega

theorem some_rational_prime_dvd {z : G} (hz : Prime z) (n : ℕ)
    (hn : 0 < n) (hd : z ∣ (n : G)) :
    ∃ p : ℕ, p.Prime ∧ z ∣ (p : G) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn1 : n ≠ 1 := by
      intro he
      subst n
      exact hz.not_dvd_one (by simpa using hd)
    obtain ⟨p, hp, m, hnm⟩ := Nat.exists_prime_and_dvd hn1
    have hm0 : 0 < m := by
      by_contra hm
      have hzero : m = 0 := by omega
      simp [hzero] at hnm
      omega
    have hmn : m < n := by
      rw [hnm]
      nlinarith [hp.two_le]
    rw [hnm, Nat.cast_mul] at hd
    rcases hz.dvd_or_dvd hd with h | h
    · exact ⟨p, hp, h⟩
    · exact ih m hmn hm0 h

theorem absNorm_dvd {x y : G} (h : x ∣ y) : x.norm.natAbs ∣ y.norm.natAbs := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.norm.natAbs, by rw [map_mul, Int.natAbs_mul]⟩

theorem associated_of_dvd_and_absNorm {x y : G} (h : x ∣ y)
    (hn : x.norm.natAbs = y.norm.natAbs) (hx : x.norm.natAbs ≠ 0) : Associated x y := by
  obtain ⟨w, hw⟩ := h
  have he := congrArg (fun t : G => t.norm.natAbs) hw
  change y.norm.natAbs = (QuadraticAlgebra.norm (x*w)).natAbs at he
  rw [map_mul, Int.natAbs_mul, ← hn] at he
  have hwN : w.norm.natAbs = 1 :=
    (mul_left_cancel₀ hx (show x.norm.natAbs * 1 = x.norm.natAbs * w.norm.natAbs by
      simpa using he)).symm
  obtain ⟨u, hu⟩ := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (Int.isUnit_iff_natAbs_eq.mpr hwN)
  exact ⟨u, by simpa [hu] using hw.symm⟩

theorem absNorm_natCast (p : ℕ) : (p : G).norm.natAbs = p^2 := by
  rw [QuadraticAlgebra.norm_natCast]
  simp [pow_two, Int.natAbs_mul]

theorem norm_cast_eq_mul_star (z : G) : ((z.norm : ℤ) : G) = z * star z := by
  change algebraMap ℤ G z.norm = z * star z
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star z

theorem dvd_absNorm_natCast (z : G) : z ∣ (z.norm.natAbs : G) := by
  have h : z ∣ (z.norm : G) := by rw [norm_cast_eq_mul_star]; exact dvd_mul_right _ _
  have hs : z.norm = (z.norm.natAbs : ℤ) ∨ z.norm = -(z.norm.natAbs : ℤ) := by omega
  rcases hs with he | he
  · rw [he, Int.cast_natCast] at h
    exact h
  · rw [he, Int.cast_neg, Int.cast_natCast, dvd_neg] at h
    exact h

theorem prime_imp_criterion (z : G) (hz : Prime z) :
    z.norm.natAbs.Prime ∨
      ∃ p : ℕ, p.Prime ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ z.norm.natAbs = p^2 := by
  have hn0 : z.norm.natAbs ≠ 0 := fun h => norm_ne_zero hz.ne_zero (Int.natAbs_eq_zero.mp h)
  obtain ⟨p, hp, hd⟩ := some_rational_prime_dvd hz _ (Nat.pos_of_ne_zero hn0) (dvd_absNorm_natCast z)
  have hdN := absNorm_dvd hd
  rw [absNorm_natCast] at hdN
  obtain ⟨i, hi, hNi⟩ := (Nat.dvd_prime_pow hp).mp hdN
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact False.elim (hz.not_isUnit (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (Int.isUnit_iff_natAbs_eq.mpr (by simpa using hNi))))
  · exact Or.inl (by simpa [hNi] using hp)
  · have ha : Associated z (p : G) := associated_of_dvd_and_absNorm hd
      (hNi.trans (absNorm_natCast p).symm) hn0
    exact Or.inr ⟨p, hp, (rational_prime_iff hp).mp (ha.prime_iff.mp hz), hNi⟩

theorem prime_of_inert_square_norm {z : G} {p : ℕ} (hp : p.Prime)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) (hn : z.norm.natAbs = p^2) : Prime z := by
  have hP := (rational_prime_iff hp).mpr hmod
  have hsign : z.norm = (z.norm.natAbs : ℤ) ∨ z.norm = -(z.norm.natAbs : ℤ) := by omega
  have hdn : (p : ℤ) ∣ z.norm := by
    rcases hsign with h | h <;> rw [h, hn, Nat.cast_pow] <;>
      simp [pow_two, dvd_mul_right]
  have hNorm : (p : G) ∣ z * star z := by
    rw [← norm_cast_eq_mul_star]
    exact map_dvd (Int.castRingHom G) hdn
  have hd : (p : G) ∣ z := by
    rcases hP.dvd_or_dvd hNorm with h | h
    · exact h
    · obtain ⟨hr, hi⟩ := (nat_dvd_coordinates p (star z)).mp h
      have hi' : (p : ℤ) ∣ z.im := by simpa [QuadraticAlgebra.im_star] using hi
      have hr' : (p : ℤ) ∣ z.re + z.im := by simpa [QuadraticAlgebra.re_star] using hr
      exact (nat_dvd_coordinates p z).mpr ⟨by simpa using dvd_sub hr' hi', hi'⟩
  have hA := associated_of_dvd_and_absNorm hd
    ((absNorm_natCast p).trans hn.symm) (by rw [absNorm_natCast]; exact pow_ne_zero _ hp.ne_zero)
  exact hA.prime_iff.mp hP

end Dot.GoldFiveCriterion


theorem Conjectures.Goldbach.AntQgold5PrimeNormCriterion : (by
  classical
  exact ∀ z : QuadraticAlgebra ℤ 1 1,
    Prime z ↔
      ((QuadraticAlgebra.norm z).natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
          (QuadraticAlgebra.norm z).natAbs = p ^ 2)) := by
  intro z
  constructor
  · exact Dot.GoldFiveCriterion.prime_imp_criterion z
  · intro h
    rcases h with hp | ⟨p, hp, hm, hn⟩
    · exact Dot.QGold5.prime_of_norm_prime z hp
    · exact Dot.GoldFiveCriterion.prime_of_inert_square_norm hp hm hn
