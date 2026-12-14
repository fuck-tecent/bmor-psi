import Mathlib
import Conjectures.Erdos.Beal3Part4PNodalSignAndV2Exclusion

namespace BealEight

def Dyadic : Prop := (
by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → 2 ∣ x ∧ ¬ 4 ∣ x
)

def Three : Prop := (
by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → 3 ∣ x
)

def Nine : Prop := (
by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → y^2 % 9 = 1 ∨ y^2 % 9 = 7
)

def Target : Prop := (
by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 →
    (∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x*y*z ≠ 0 → x^3 + y^4 = z^p →
      (2 ∣ x ∧ ¬ 4 ∣ x) ∧ 3 ∣ x ∧ ¬ 2 ∣ y ∧
      (y^2 % 9 = 1 ∨ y^2 % 9 = 7) ∧ Nat.Coprime z.natAbs 6) ∧
    ∀ r m k : ℕ, 2 ≤ r → 1 ≤ m → 1 ≤ k →
    ∀ a b c : ℤ, Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 →
      a*b*c ≠ 0 → ∀ u v w : ℤ, |u| = 1 → |v| = 1 → |w| = 1 →
      u*a^(3*r) + v*b^(4*m) + w*c^(p*k) ≠ 0
)

private lemma no_common {x y z : ℤ}
    (h : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    {d : ℤ} (hd : Prime d) (hx : d ∣ x) (hy : d ∣ y) (hz : d ∣ z) : False := by
  have hdiv := Nat.dvd_gcd (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hx)
    (Int.natAbs_dvd_natAbs.mpr hy)) (Int.natAbs_dvd_natAbs.mpr hz)
  rw [h] at hdiv
  exact (Int.prime_iff_natAbs_prime.mp hd).not_dvd_one hdiv

private lemma no_right {x y z : ℤ} {p : ℕ} (hp : 1 ≤ p)
    (h : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (e : x^3 + y^4 = z^p) {d : ℤ} (hd : Prime d) (hx : d ∣ x) : ¬ d ∣ z := by
  intro hz
  have hy : d ∣ y^4 := by
    rw [show y^4 = z^p - x^3 by linear_combination e]
    exact dvd_sub (dvd_pow hz (by omega)) (dvd_pow hx (by decide))
  exact no_common h hd hx (hd.dvd_of_dvd_pow hy) hz

private lemma signs {x y z : ℤ} (h : x+y+z = 0) :
    |x| + |y| = |z| ∨ |x| + |z| = |y| ∨ |y| + |z| = |x| := by
  simp only [abs_eq_max_neg]
  omega

theorem assemble (hd : Dyadic) (ht : Three) (hn : Nine) : Target := by
  intro p hp hc
  constructor
  · intro x y z h nonzero e
    have dx := hd p hp hc x y z h nonzero e
    have tx := ht p hp hc x y z h nonzero e
    have p2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have p3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have z2 := no_right hp.pos h e p2 dx.1
    have z3 := no_right hp.pos h e p3 tx
    refine ⟨dx, tx, ?_, hn p hp hc x y z h nonzero e, ?_⟩
    · intro hy
      apply z2
      apply p2.dvd_of_dvd_pow (n := p)
      rw [← e]
      exact dvd_add (dvd_pow dx.1 (by decide)) (dvd_pow hy (by decide))
    · have a : ¬ 2 ∣ z.natAbs := fun h => z2 (Int.natAbs_dvd_natAbs.mp h)
      have b : ¬ 3 ∣ z.natAbs := fun h => z3 (Int.natAbs_dvd_natAbs.mp h)
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr a).symm).mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr b).symm
  · intro r m k hr hm hk a b c h hne u v w hu hv hw he
    have ha : 0 < |a| := abs_pos.mpr (by intro hz; simp [hz] at hne)
    have hb : 0 < |b| := abs_pos.mpr (by intro hz; simp [hz] at hne)
    have hc' : 0 < |c| := abs_pos.mpr (by intro hz; simp [hz] at hne)
    have hg : Int.gcd |a| (Int.gcd |b| |c|) = 1 := by
      have habs (x : ℤ) : (|x| : ℤ).natAbs = x.natAbs := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx, Int.natAbs_neg]
      simpa [Int.gcd, Nat.gcd_assoc, habs] using h
    have odd : Odd p := ⟨p/2, by omega⟩
    have s := signs he
    simp only [abs_mul, abs_pow, hu, hv, hw, one_mul] at s
    apply (Conjectures.Erdos.Beal3Part4PNodalSignAndV2Exclusion.1
      r m k p |a| |b| |c| (by omega) hm hk odd ha hb hc' hg).2 hr _ s
    rintro x y z ⟨hx,hy,hz,hxy,_,_,e⟩
    have hf : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 := by
      change Nat.gcd (Int.gcd x y) z.natAbs = 1
      rw [hxy, Nat.gcd_one_left]
    have hv2 := hd p hp hc x y z hf (mul_ne_zero (mul_ne_zero hx hy) hz) e
    omega

#print axioms assemble
end BealEight
