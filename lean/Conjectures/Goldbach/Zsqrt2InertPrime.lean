import Mathlib

private lemma nat_sq_eq_two_mul_sq_zero :
    ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      exact ⟨rfl, by nlinarith⟩
    · have h2a : 2 ∣ a := by
        apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
        exact ⟨b ^ 2, h⟩
      rcases h2a with ⟨a', rfl⟩
      have hb2 : b ^ 2 = 2 * a' ^ 2 := by linarith
      have h2b : 2 ∣ b := by
        apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
        exact ⟨a' ^ 2, hb2⟩
      rcases h2b with ⟨b', rfl⟩
      have ha' : a' ^ 2 = 2 * b' ^ 2 := by linarith
      have hlt : a' < 2 * a' := by omega
      have ⟨h1, _⟩ := ih a' hlt b' ha'
      omega

private lemma zsqrt2_norm_eq_zero_iff (z : Zsqrtd 2) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hre : z.re * z.re = 2 * (z.im * z.im) := by
      have hdef : z.norm = z.re * z.re - 2 * z.im * z.im := rfl
      linarith
    have hnat : z.re.natAbs ^ 2 = 2 * z.im.natAbs ^ 2 := by
      zify
      simpa [sq, mul_assoc] using hre
    have ⟨h1, h2⟩ := nat_sq_eq_two_mul_sq_zero z.re.natAbs z.im.natAbs hnat
    ext
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  · rintro rfl
    rfl

private lemma zsqrt2_mul_star (z : Zsqrtd 2) :
    z * star z = (z.norm : Zsqrtd 2) := by
  ext <;> simp [Zsqrtd.norm] <;> ring

private lemma zsqrt2_isUnit_iff (z : Zsqrtd 2) :
    IsUnit z ↔ z.norm.natAbs = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h1 : (u * v).norm = 1 := by
      rw [huv]
      rfl
    rw [Zsqrtd.norm_mul] at h1
    have h2 : u.norm.natAbs * v.norm.natAbs = 1 := by
      rw [← Int.natAbs_mul, h1]
      rfl
    exact (mul_eq_one.mp h2).1
  · intro h
    rcases Int.natAbs_eq_iff.mp h with h1 | h1
    · refine ⟨⟨z, star z, ?_, ?_⟩, rfl⟩
      · rw [zsqrt2_mul_star, h1]
        rfl
      · rw [mul_comm, zsqrt2_mul_star, h1]
        rfl
    · refine ⟨⟨z, -star z, ?_, ?_⟩, rfl⟩
      · rw [mul_neg, zsqrt2_mul_star, h1]
        ext <;> simp
      · rw [neg_mul, mul_comm, zsqrt2_mul_star, h1]
        ext <;> simp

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

private lemma zsqrt2_div_rem (a b : Zsqrtd 2) (hb : b ≠ 0) :
    ∃ q r : Zsqrtd 2, a = b * q + r ∧ r.norm.natAbs < b.norm.natAbs := by
  set n : ℤ := b.norm
  have hn : n ≠ 0 := by
    intro h
    exact hb ((zsqrt2_norm_eq_zero_iff b).mp h)
  set c : Zsqrtd 2 := a * star b
  rcases int_round_sq c.re n hn with ⟨q1, hq1⟩
  rcases int_round_sq c.im n hn with ⟨q2, hq2⟩
  set q : Zsqrtd 2 := ⟨q1, q2⟩
  set r : Zsqrtd 2 := a - b * q
  refine ⟨q, r, by ring, ?_⟩
  have hrb : r * star b = ⟨c.re - q1 * n, c.im - q2 * n⟩ := by
    have h1 : r * star b = c - (b * star b) * q := by
      dsimp [r, c]
      ring
    rw [h1, zsqrt2_mul_star]
    ext <;> simp <;> ring
  have hnorm_lhs : (r * star b).norm = r.norm * n := by
    rw [Zsqrtd.norm_mul]
    have hstar : (star b).norm = b.norm := by
      change b.re * b.re - 2 * (-b.im) * (-b.im) = b.re * b.re - 2 * b.im * b.im
      ring
    rw [hstar]
  have hnorm_rhs :
      (r * star b).norm = (c.re - q1 * n) ^ 2 - 2 * (c.im - q2 * n) ^ 2 := by
    rw [hrb]
    change (c.re - q1 * n) * (c.re - q1 * n) - 2 * (c.im - q2 * n) * (c.im - q2 * n) =
      (c.re - q1 * n) ^ 2 - 2 * (c.im - q2 * n) ^ 2
    ring
  have hn2 : (0 : ℤ) < n ^ 2 := sq_pos_of_ne_zero hn
  have hlt_sq : |r.norm * n| < n ^ 2 := by
    rw [← hnorm_lhs, hnorm_rhs, abs_lt]
    constructor <;> nlinarith
  have hlt_abs : |r.norm| * |n| < |n| * |n| := by
    rw [← abs_mul, ← sq, sq_abs]
    exact hlt_sq
  have hnpos : (0 : ℤ) < |n| := abs_pos.mpr hn
  have hrlt : |r.norm| < |n| := lt_of_mul_lt_mul_right hlt_abs (le_of_lt hnpos)
  zify
  simpa [Int.natCast_natAbs] using hrlt

private lemma zsqrt2_exists_gcd (a b : Zsqrtd 2) (hb : b ≠ 0) :
    ∃ g x y : Zsqrtd 2, g = a * x + b * y ∧ g ∣ a ∧ g ∣ b := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ x y : Zsqrtd 2, a * x + b * y ≠ 0 ∧ (a * x + b * y).norm.natAbs = m
  have hne : ∃ m, P m :=
    ⟨b.norm.natAbs, 0, 1, by simpa using hb, by simp⟩
  let m0 := Nat.find hne
  rcases Nat.find_spec hne with ⟨x0, y0, hg0, hgnorm⟩
  set g : Zsqrtd 2 := a * x0 + b * y0
  refine ⟨g, x0, y0, rfl, ?_, ?_⟩
  · rcases zsqrt2_div_rem a g hg0 with ⟨q, r, hqr, hlt⟩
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
  · rcases zsqrt2_div_rem b g hg0 with ⟨q, r, hqr, hlt⟩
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

theorem Conjectures.Goldbach.Zsqrt2InertPrime : (by
    classical
    exact ∀ p : ℕ, p.Prime → 2 < p →
      (∀ z : Zsqrtd 2, z.norm ≠ (p : ℤ) ∧ z.norm ≠ -(p : ℤ)) →
      Prime (p : Zsqrtd 2)) := by
  intro p hp hp2 hno
  set P : Zsqrtd 2 := (p : Zsqrtd 2)
  have hPnorm : P.norm = (p : ℤ) ^ 2 := by
    change (p : ℤ) * (p : ℤ) - 2 * 0 * 0 = (p : ℤ) ^ 2
    ring
  have hPnorm_nat : P.norm.natAbs = p ^ 2 := by
    rw [hPnorm]
    norm_cast
  have hPne0 : P ≠ 0 := by
    intro h0
    have hre : P.re = 0 := congrArg Zsqrtd.re h0
    have hp0 : (p : ℤ) = 0 := hre
    exact hp.ne_zero (Int.ofNat_eq_zero.mp hp0)
  have hPnotUnit : ¬ IsUnit P := by
    rw [zsqrt2_isUnit_iff, hPnorm_nat]
    nlinarith
  refine ⟨hPne0, hPnotUnit, ?_⟩
  intro a b hab
  by_cases hPa : P ∣ a
  · exact Or.inl hPa
  · right
    rcases zsqrt2_exists_gcd a P hPne0 with ⟨g, x, y, hg, hga, hgP⟩
    rcases hgP with ⟨h, hPgh⟩
    have hnorm_mul : g.norm.natAbs * h.norm.natAbs = p ^ 2 := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hPgh, hPnorm_nat]
    have hgdvd : g.norm.natAbs ∣ p ^ 2 := ⟨h.norm.natAbs, hnorm_mul.symm⟩
    rcases (Nat.dvd_prime_pow hp).mp hgdvd with ⟨k, hk2, hgk⟩
    interval_cases k
    · have hgu : IsUnit g := (zsqrt2_isUnit_iff g).mpr (by simpa using hgk)
      rcases hgu with ⟨⟨u, v, huv, _⟩, hgu_eq⟩
      change u = g at hgu_eq
      subst hgu_eq
      rcases hab with ⟨c, hc⟩
      refine ⟨c * (x * v) + b * (y * v), ?_⟩
      calc
        b = b * 1 := (mul_one b).symm
        _ = b * (u * v) := by rw [huv]
        _ = b * ((a * x + P * y) * v) := by rw [hg]
        _ = (a * b) * (x * v) + P * (b * (y * v)) := by ring
        _ = (P * c) * (x * v) + P * (b * (y * v)) := by rw [hc]
        _ = P * (c * (x * v) + b * (y * v)) := by ring
    · exfalso
      have hgp : g.norm.natAbs = p := by simpa using hgk
      rcases Int.natAbs_eq_iff.mp hgp with h1 | h1
      · exact (hno g).1 h1
      · exact (hno g).2 h1
    · exfalso
      have hgp2 : g.norm.natAbs = p ^ 2 := by simpa using hgk
      have hh1 : h.norm.natAbs = 1 := by
        rw [hgp2] at hnorm_mul
        have hp2pos : 0 < p ^ 2 := by positivity
        nlinarith
      have hhu : IsUnit h := (zsqrt2_isUnit_iff h).mpr hh1
      rcases hhu with ⟨⟨u, v, huv, _⟩, hhu_eq⟩
      change u = h at hhu_eq
      subst hhu_eq
      rcases hga with ⟨c, hc⟩
      apply hPa
      refine ⟨v * c, ?_⟩
      calc
        a = g * c := hc
        _ = g * (1 * c) := by ring
        _ = g * ((u * v) * c) := by rw [huv]
        _ = (g * u) * (v * c) := by ring
        _ = P * (v * c) := by rw [← hPgh]
