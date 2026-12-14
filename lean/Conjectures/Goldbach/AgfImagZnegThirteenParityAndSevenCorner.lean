import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith

-- Multiplication by the element with coordinates (1,1) detects even coordinate sums.
private theorem two_dvd_diagonal {d : ℤ} (ho : Odd d) (z : Zsqrtd d)
    (hz : (2 : ℤ) ∣ z.re + z.im) :
    ((2 : ℤ) : Zsqrtd d) ∣ z * ⟨1, 1⟩ := by
  rw [Zsqrtd.intCast_dvd, Zsqrtd.re_mul, Zsqrtd.im_mul]
  simp only [mul_one]
  refine ⟨?_, hz⟩
  obtain ⟨m, hm⟩ := ho
  obtain ⟨n, hn⟩ := hz
  exact ⟨n + m * z.im, by linarith only [hn, congrArg (fun a => a * z.im) hm]⟩

private theorem odd_sum_of_prime {d : ℤ} (hd : d ≤ -5) (ho : Odd d)
    (p : Zsqrtd d) (hp : Prime p) : Odd (p.re + p.im) := by
  let s : Zsqrtd d := ⟨1, 1⟩
  have hneg : d < 0 := by omega
  rw [Int.odd_iff, ← Int.two_dvd_ne_zero]
  intro he
  obtain ⟨x, hx⟩ := two_dvd_diagonal ho p he
  change p * s = _ at hx
  have hprod : p ∣ ((2 : ℤ) : Zsqrtd d) * x := ⟨s, hx.symm⟩
  rcases hp.dvd_or_dvd hprod with htwo | ⟨y, rfl⟩
  · -- A divisor of two has norm at most four, so its second coordinate vanishes.
    have hn : p.norm ∣ (2 : ℤ) * 2 := by
      rw [← Zsqrtd.norm_intCast (d := d)]
      exact map_dvd Zsqrtd.normMonoidHom htwo
    have hb := Int.le_of_dvd (by decide) hn
    have hi : p.im = 0 := by
      by_contra h
      have hs : 1 ≤ p.im * p.im := by
        have := mul_self_pos.mpr h
        omega
      rw [Zsqrtd.norm_def] at hb
      nlinarith [mul_le_mul_of_nonneg_right hd (mul_self_nonneg p.im), mul_self_nonneg p.re]
    have hs : p ∣ s * s := htwo.trans (two_dvd_diagonal ho s (by change (2 : ℤ) ∣ 1 + 1; decide))
    have hps : p ∣ s := or_self_iff.mp (hp.dvd_or_dvd hs)
    have heq : p = (p.re : Zsqrtd d) := Zsqrtd.ext (by simp) (by simp [hi])
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [heq, Zsqrtd.intCast_dvd] at hps ⊢
    exact ⟨hps.1, by simp⟩
  · -- Cancel the prime using multiplicativity and positive definiteness of the norm.
    have hz : p * (s - ((2 : ℤ) : Zsqrtd d) * y) = 0 := by
      rw [mul_sub, hx, mul_left_comm, sub_self]
    have ht := congrArg Zsqrtd.norm hz
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff hneg, Zsqrtd.norm_eq_zero_iff hneg, sub_eq_zero] at ht
    have hs : ((2 : ℤ) : Zsqrtd d) ∣ s := ⟨y, ht.resolve_left hp.ne_zero⟩
    have : (2 : ℤ) ∣ 1 := ((Zsqrtd.intCast_dvd 2 s).mp hs).1
    omega

-- Taking real coordinates after multiplying by the conjugate gives an integer test.
private theorem norm_dvd_re {d a : ℤ} {p : Zsqrtd d} (ha : p ∣ (a : Zsqrtd d)) :
    p.norm ∣ a * p.re := by
  obtain ⟨w, hw⟩ := ha
  have he : (a : Zsqrtd d) * star p = (p.norm : Zsqrtd d) * w := by
    rw [hw, Zsqrtd.norm_eq_mul_conj, mul_right_comm]
  exact ⟨w.re, by simpa using congrArg Zsqrtd.re he⟩

private abbrev passes (x y : ℤ) : Prop :=
  let n := x * x + 13 * y * y
  ∀ a ∈ ([7, 9, 11, 17, 19] : List ℤ), n = a * (n / a) →
    n ∣ a * x ∨ n ∣ (n / a) * x

private theorem prime_passes (p : Zsqrtd (-13)) (hp : Prime p) : passes p.re p.im := by
  dsimp only [passes]
  have hn : p.re * p.re + 13 * p.im * p.im = p.norm := by
    rw [Zsqrtd.norm_def]
    ring
  rw [hn]
  intro a _ ha
  have hd : p ∣ (p.norm : Zsqrtd (-13)) := by
    rw [Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have he : (p.norm : Zsqrtd (-13)) =
      (a : Zsqrtd (-13)) * ((p.norm / a : ℤ) : Zsqrtd (-13)) := by
    rw [← Int.cast_mul]
    exact congrArg Int.cast ha
  rw [he] at hd
  exact (hp.dvd_or_dvd hd).imp norm_dvd_re norm_dvd_re

private theorem corner :
    ∀ x ∈ ([1,2,3,4,5,6] : List ℤ), ∀ y ∈ ([1,2,3,4,5,6] : List ℤ),
      Odd (x + y) → passes x y → ¬ passes (7 - x) (7 - y) := by
  decide +kernel

theorem Conjectures.Goldbach.AgfImagZnegThirteenParityAndSevenCorner : (by
  classical
  exact (∀ π : Zsqrtd (-13), Prime π → Odd (π.re + π.im)) ∧
    (¬ ∃ p q : Zsqrtd (-13),
      Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
      p + q = ⟨7, 7⟩)) := by
  have h := odd_sum_of_prime (d := -13) (by decide) (by decide)
  refine ⟨h, ?_⟩
  rintro ⟨p, q, hp, hq, hp₁, hp₂, hq₁, hq₂, he⟩
  have hr : p.re + q.re = 7 := congrArg Zsqrtd.re he
  have hi : p.im + q.im = 7 := congrArg Zsqrtd.im he
  apply corner p.re (by simp; omega) p.im (by simp; omega) (h p hp) (prime_passes p hp)
  rw [show 7 - p.re = q.re by omega, show 7 - p.im = q.im by omega]
  exact prime_passes q hq
