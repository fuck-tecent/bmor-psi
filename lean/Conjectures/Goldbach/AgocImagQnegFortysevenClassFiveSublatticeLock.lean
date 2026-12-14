import Mathlib

namespace FortySevenAux

open QuadraticAlgebra

abbrev S := QuadraticAlgebra ℤ (-12) 1

lemma lower (x : S) (hi : x.im ≠ 0) : 9 ≤ x.norm := by
  rw [norm_def]
  have hb := mul_self_pos.mpr hi
  nlinarith [sq_nonneg (2 * x.re + x.im)]

lemma zeroNorm (x : S) (h : x.norm = 0) : x = 0 := by
  by_cases hi : x.im = 0
  · rw [norm_def, hi] at h
    apply QuadraticAlgebra.ext
    · rw [re_zero]
      by_contra hn
      nlinarith [mul_self_pos.mpr hn]
    · exact hi
  · have := lower x hi
    omega

lemma rangeNorm (x : S) : x.norm = 0 ∨ x.norm = 1 ∨ x.norm = 4 ∨ 9 ≤ x.norm := by
  by_cases hi : x.im = 0
  · simp only [norm_def, hi, mul_zero, add_zero, sub_zero]
    by_cases h : x.re ≤ -3 ∨ 3 ≤ x.re
    · right; right; right
      rcases h with h | h <;> nlinarith
    · have : x.re = -2 ∨ x.re = -1 ∨ x.re = 0 ∨ x.re = 1 ∨ x.re = 2 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
  · exact Or.inr (Or.inr (Or.inr (lower x hi)))

lemma irr (x : S) (h : x.norm = 4 ∨ x.norm = 32) : Irreducible x := by
  refine ⟨fun hu => ?_, ?_⟩
  · have := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu)
    omega
  · intro a b he
    rw [he, map_mul] at h
    rw [isUnit_iff_norm_isUnit, isUnit_iff_norm_isUnit, Int.isUnit_iff, Int.isUnit_iff]
    rcases rangeNorm a with ha | ha | ha | ha <;>
      rcases rangeNorm b with hb | hb | hb | hb <;> first
        | omega
        | rw [ha] at h; omega
        | rw [hb] at h; omega
        | rcases h with h | h <;> nlinarith

lemma avoid {p d u v : S} (hp : Prime p) (hd : Irreducible d)
    (hu : ¬ d ∣ u) (hv : ¬ d ∣ v) (hm : d ∣ u * v) : ¬ d ∣ p * u := by
  have hpd : ¬ p ∣ d := by
    rintro ⟨w, hw⟩
    have hw' := (hd.isUnit_or_isUnit hw).resolve_left hp.not_isUnit
    have hdp : d ∣ p := hw.symm ▸ (associated_mul_unit_right p w hw').symm.dvd
    rcases hp.dvd_or_dvd (dvd_trans ⟨w, hw⟩ hm) with h | h
    · exact hu (dvd_trans hdp h)
    · exact hv (dvd_trans hdp h)
  rintro ⟨a, ha⟩
  obtain ⟨b, rfl⟩ := (hp.dvd_or_dvd (show p ∣ d * a from ⟨u, ha.symm⟩)).resolve_left hpd
  apply hu
  refine ⟨b, ?_⟩
  have hz : p * (u - d * b) = 0 := by rw [mul_sub, ha, mul_left_comm d p, sub_self]
  have h := congrArg QuadraticAlgebra.norm hz
  rw [map_mul, QuadraticAlgebra.norm_zero] at h
  exact sub_eq_zero.mp (zeroNorm _ ((mul_eq_zero.mp h).resolve_left
    (fun e => hp.ne_zero (zeroNorm _ e))))

lemma parity (p : S) (hp : Prime p) : Odd p.re ∧ Even p.im := by
  have hu : ¬ (⟨2,0⟩ : S) ∣ (⟨0,1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg QuadraticAlgebra.im hw
    change (1 : ℤ) = 2 * w.im + 0 * w.re + 1 * 0 * w.im at this
    omega
  have hv : ¬ (⟨2,0⟩ : S) ∣ (⟨1,-1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg QuadraticAlgebra.im hw
    change (-1 : ℤ) = 2 * w.im + 0 * w.re + 1 * 0 * w.im at this
    omega
  have hd := irr ⟨2,0⟩ (Or.inl rfl)
  have h₁ := avoid hp hd hu hv ⟨⟨6,0⟩, by decide⟩
  have h₂ := avoid hp hd hv hu ⟨⟨6,0⟩, by decide⟩
  rw [Int.odd_iff, Int.even_iff]
  have ha : p.re % 2 = 1 := by
    by_contra he
    apply h₂
    refine ⟨⟨p.re / 2 + 6 * p.im, -(p.re / 2)⟩, ?_⟩
    apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul] <;> omega
  refine ⟨ha, ?_⟩
  by_contra he
  apply h₁
  refine ⟨⟨-6 * p.im, (p.re + p.im) / 2⟩, ?_⟩
  apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul] <;> omega

end FortySevenAux

open FortySevenAux

theorem Conjectures.Goldbach.AgocImagQnegFortysevenClassFiveSublatticeLock : (by
  classical
  exact
    let R47 := QuadraticAlgebra ℤ (-12) 1
    let nm47 : R47 → ℤ := fun z => z.re ^ 2 + z.re * z.im + 12 * z.im ^ 2
    (∀ z : R47, nm47 z ≠ 2 ∧ nm47 z ≠ 3) ∧
    ((⟨4, 1⟩ : R47) * ⟨5, -1⟩ = ⟨32, 0⟩ ∧ Irreducible (⟨4, 1⟩ : R47)) ∧
    (∀ π : R47, Prime π → Odd π.re ∧ Even π.im) ∧
    (∀ z : R47, (∃ p q : R47, Prime p ∧ Prime q ∧ p + q = z) → Even z.re ∧ Even z.im)) := by
  refine ⟨?_, ⟨by decide, irr _ (Or.inr rfl)⟩, parity, ?_⟩
  · intro z
    have h := rangeNorm z
    rw [QuadraticAlgebra.norm_def] at h
    change z.re ^ 2 + z.re * z.im + 12 * z.im ^ 2 ≠ 2 ∧
      z.re ^ 2 + z.re * z.im + 12 * z.im ^ 2 ≠ 3
    constructor <;> intro e <;> rcases h with h | h | h | h <;> nlinarith
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    exact ⟨(parity p hp).1.add_odd (parity q hq).1, (parity p hp).2.add (parity q hq).2⟩
