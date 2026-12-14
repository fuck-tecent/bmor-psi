import Mathlib

private lemma not_dvd_prime_of_norm_lt {p π : Zsqrtd 3}
    (hp : Prime p) (hnorm : π.norm.natAbs < p.norm.natAbs) (hπ : 1 < π.norm.natAbs)
    (hdvd : π ∣ p) : False := by
  rcases hdvd with ⟨w, hw⟩
  have hpdvd : p ∣ π * w := ⟨1, by rw [mul_one, hw]⟩
  rcases hp.dvd_or_dvd hpdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hn := congrArg (fun z : Zsqrtd 3 => z.norm.natAbs) ht
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
    have hle : p.norm.natAbs ∣ π.norm.natAbs := ⟨t.norm.natAbs, hn⟩
    have hpos : 0 < π.norm.natAbs := by omega
    have := Nat.le_of_dvd hpos hle
    omega
  · have hn := congrArg (fun z : Zsqrtd 3 => z.norm.natAbs) hw
    rw [ht] at hn
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
    have hpos : 0 < p.norm.natAbs := by omega
    have hmul : π.norm.natAbs * t.norm.natAbs = 1 := by nlinarith
    have := Nat.eq_one_of_mul_eq_one_right hmul
    omega

private lemma z3_norm_ne_two_three (z : Zsqrtd 3) : z.norm ≠ 2 ∧ z.norm ≠ 3 := by
  have hdef : z.norm = z.re * z.re - 3 * z.im * z.im := rfl
  constructor
  · intro h2
    set qx := z.re / 3
    set rx := z.re % 3
    have hrx : z.re = 3 * qx + rx := by omega
    have hsq : z.norm = rx * rx + 3 * (3 * qx ^ 2 + 2 * qx * rx - z.im * z.im) := by
      rw [hdef, hrx]; ring
    have h1 : (rx * rx) % 3 = 2 := by omega
    have hx : rx = 0 ∨ rx = 1 ∨ rx = 2 := by omega
    rcases hx with h | h | h <;> rw [h] at h1 <;> norm_num at h1
  · intro h3
    set qx := z.re / 4
    set qy := z.im / 4
    set rx := z.re % 4
    set ry := z.im % 4
    have hrx : z.re = 4 * qx + rx := by omega
    have hry : z.im = 4 * qy + ry := by omega
    have hsq : z.norm = (rx * rx - 3 * (ry * ry)) +
        4 * (4 * qx ^ 2 + 2 * qx * rx - 3 * (4 * qy ^ 2 + 2 * qy * ry)) := by
      rw [hdef, hrx, hry]; ring
    have h1 : (rx * rx - 3 * (ry * ry)) % 4 = 3 := by omega
    have hx : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 := by omega
    have hy : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      rw [hx, hy] at h1 <;> norm_num at h1

private lemma tp_prime_props {π : Zsqrtd 3} (hπ : Prime π) (hre : 0 < π.re) (hnorm : 0 < π.norm) :
    (π.re + π.im) % 2 = 1 ∧ 4 ≤ π.re := by
  have hdef : π.norm = π.re * π.re - 3 * π.im * π.im := rfl
  have hne1 : π.norm ≠ 1 := by
    intro h1
    have hu : IsUnit π := by
      refine ⟨⟨π, ⟨π.re, -π.im⟩, ?_, ?_⟩, rfl⟩
      · ext
        · change π.re * π.re + 3 * π.im * (-π.im) = 1; linarith
        · change π.re * (-π.im) + π.im * π.re = 0; ring
      · ext
        · change π.re * π.re + 3 * (-π.im) * π.im = 1; linarith
        · change π.re * π.im + (-π.im) * π.re = 0; ring
    exact hπ.not_isUnit hu
  have ⟨hne2, hne3⟩ := z3_norm_ne_two_three π
  have hge4 : 4 ≤ π.norm := by omega
  have hgt3 : 3 < π.norm.natAbs := by omega
  have hpar : (π.re + π.im) % 2 = 1 := by
    by_contra hne
    have hdvd : (⟨1, 1⟩ : Zsqrtd 3) ∣ π := by
      refine ⟨⟨2 * π.im - (π.re + π.im) / 2, (π.re + π.im) / 2 - π.im⟩, ?_⟩
      ext
      · change π.re = 1 * (2 * π.im - (π.re + π.im) / 2) + 3 * 1 * ((π.re + π.im) / 2 - π.im)
        omega
      · change π.im = 1 * ((π.re + π.im) / 2 - π.im) + 1 * (2 * π.im - (π.re + π.im) / 2)
        omega
    have hn2 : (⟨1, 1⟩ : Zsqrtd 3).norm.natAbs = 2 := by decide
    exact not_dvd_prime_of_norm_lt hπ (by omega) (by omega) hdvd
  have hmod3 : π.re % 3 ≠ 0 := by
    intro h3
    have hdvd : (⟨0, 1⟩ : Zsqrtd 3) ∣ π := by
      refine ⟨⟨π.im, π.re / 3⟩, ?_⟩
      ext
      · change π.re = 0 * π.im + 3 * 1 * (π.re / 3)
        omega
      · change π.im = 0 * (π.re / 3) + 1 * π.im
        omega
    have hn3 : (⟨0, 1⟩ : Zsqrtd 3).norm.natAbs = 3 := by decide
    exact not_dvd_prime_of_norm_lt hπ (by omega) (by omega) hdvd
  have hnorm_mod3 : π.norm % 3 = 1 := by
    set qx := π.re / 3
    set rx := π.re % 3
    have hrx : π.re = 3 * qx + rx := by omega
    have hsq : π.norm = rx * rx + 3 * (3 * qx ^ 2 + 2 * qx * rx - π.im * π.im) := by
      rw [hdef, hrx]; ring
    have hx : rx = 1 ∨ rx = 2 := by omega
    rcases hx with hx | hx <;> rw [hx] at hsq <;> omega
  have hnorm_mod4 : π.norm % 4 = 1 := by
    set qx := π.re / 4
    set qy := π.im / 4
    set rx := π.re % 4
    set ry := π.im % 4
    have hrx : π.re = 4 * qx + rx := by omega
    have hry : π.im = 4 * qy + ry := by omega
    have hsq : π.norm = (rx * rx - 3 * (ry * ry)) +
        4 * (4 * qx ^ 2 + 2 * qx * rx - 3 * (4 * qy ^ 2 + 2 * qy * ry)) := by
      rw [hdef, hrx, hry]; ring
    have hx : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 := by omega
    have hy : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      (try omega) <;> rw [hx, hy] at hsq <;> omega
  have hge13 : 13 ≤ π.norm := by omega
  have hre4 : 4 ≤ π.re := by
    by_contra hlt
    have him_nn : 0 ≤ π.im * π.im := mul_self_nonneg π.im
    have hcases : π.re = 1 ∨ π.re = 2 ∨ π.re = 3 := by omega
    rcases hcases with h | h | h <;> rw [h] at hdef <;> linarith
  exact ⟨hpar, hre4⟩

-- unit parity
private lemma z3_unit_parity {u : Zsqrtd 3} (h : u.norm = 1) : (u.re + u.im) % 2 = 1 := by
  have hdef : u.norm = u.re * u.re - 3 * u.im * u.im := rfl
  set qx := u.re / 2
  set qy := u.im / 2
  set rx := u.re % 2
  set ry := u.im % 2
  have hrx : u.re = 2 * qx + rx := by omega
  have hry : u.im = 2 * qy + ry := by omega
  have hsq : u.norm = (rx * rx - 3 * (ry * ry)) + 2 * (2 * qx ^ 2 + 2 * qx * rx - 3 * (2 * qy ^ 2 + 2 * qy * ry)) := by
    rw [hdef, hrx, hry]; ring
  have hx : rx = 0 ∨ rx = 1 := by omega
  have hy : ry = 0 ∨ ry = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy] at hsq <;> rw [hrx, hry, hx, hy] <;> omega

theorem Conjectures.Goldbach.AgfRomanoffZsqrtThreeEvenParityAndSixtyoneLock : (by
  classical
  exact
    let isTPPrime3 : Zsqrtd 3 → Prop := fun p => 0 < p.re ∧ 0 < p.norm ∧ Prime p
    let isTPUnit3 : Zsqrtd 3 → Prop := fun u => 0 < u.re ∧ 0 < u.norm ∧ IsUnit u
    (∀ z : Zsqrtd 3, Even (z.re + z.im) →
      ¬ ∃ p₁ p₂ u : Zsqrtd 3, isTPPrime3 p₁ ∧ isTPPrime3 p₂ ∧ isTPUnit3 u ∧ p₁ + p₂ + u = z) ∧
    ((⟨8, 1⟩ : Zsqrtd 3).norm = 61 ∧
      ¬ ∃ p₁ p₂ u : Zsqrtd 3, isTPPrime3 p₁ ∧ isTPPrime3 p₂ ∧ isTPUnit3 u ∧ p₁ + p₂ + u = ⟨8, 1⟩)) := by
  classical
  dsimp only
  constructor
  · intro z hz h
    obtain ⟨p₁, p₂, u, ⟨h1re, h1n, h1p⟩, ⟨h2re, h2n, h2p⟩, ⟨hure, hun, hu⟩, heq⟩ := h
    obtain ⟨h1par, -⟩ := tp_prime_props h1p h1re h1n
    obtain ⟨h2par, -⟩ := tp_prime_props h2p h2re h2n
    have hunit : u.norm = 1 := by
      have h1 : IsUnit u.norm := (Zsqrtd.isUnit_iff_norm_isUnit u).mp hu
      rw [Int.isUnit_iff] at h1
      rcases h1 with h1 | h1
      · exact h1
      · omega
    have hupar : (u.re + u.im) % 2 = 1 := z3_unit_parity hunit
    obtain ⟨k, hk⟩ := hz
    rw [← heq] at hk
    simp only [Zsqrtd.re_add, Zsqrtd.im_add] at hk
    omega
  · constructor
    · decide
    · rintro ⟨p₁, p₂, u, ⟨h1re, h1n, h1p⟩, ⟨h2re, h2n, h2p⟩, ⟨hure, hun, hu⟩, heq⟩
      obtain ⟨-, h1ge⟩ := tp_prime_props h1p h1re h1n
      obtain ⟨-, h2ge⟩ := tp_prime_props h2p h2re h2n
      have hre : p₁.re + p₂.re + u.re = 8 := by
        have h := congrArg Zsqrtd.re heq
        simpa using h
      omega
