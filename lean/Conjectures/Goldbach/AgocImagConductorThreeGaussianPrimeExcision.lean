import Mathlib

namespace ConductorThreeAux

open Zsqrtd

abbrev S := Zsqrtd (-9)

lemma small (x : S) (h : x.norm ≠ 0) (hu : ¬ IsUnit x) : 4 ≤ x.norm := by
  rw [← norm_eq_one_iff' (by decide : (-9 : ℤ) ≤ 0)] at hu
  rw [norm_def] at h hu ⊢
  by_cases hi : x.im = 0
  · simp only [hi, mul_zero, sub_zero] at h hu ⊢
    have ha : x.re ≤ -2 ∨ 2 ≤ x.re := by
      by_contra hc
      have : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
      rcases this with e | e | e <;> simp [e] at h hu
    rcases ha with ha | ha <;> nlinarith
  · have hb := mul_self_pos.mpr hi
    nlinarith [mul_self_nonneg x.re]

lemma irr (x : S) (h : 2 ≤ x.norm) (k : x.norm < 16) : Irreducible x := by
  refine ⟨fun hu => ?_, ?_⟩
  · have := (norm_eq_one_iff' (by decide : (-9 : ℤ) ≤ 0) x).mpr hu
    omega
  · intro a b he
    rw [he, norm_mul] at h k
    by_contra! hn
    have ha := small a (by intro e; rw [e, zero_mul] at h; omega) hn.1
    have hb := small b (by intro e; rw [e, mul_zero] at h; omega) hn.2
    nlinarith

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
  have h := congrArg Zsqrtd.norm hz
  rw [norm_mul, norm_zero] at h
  exact sub_eq_zero.mp ((norm_eq_zero_iff (by decide) _).mp
    ((mul_eq_zero.mp h).resolve_left (fun e => hp.ne_zero ((norm_eq_zero_iff (by decide) _).mp e))))

lemma atThree (p : S) (hp : Prime p) : ¬ (3 : ℤ) ∣ p.re := by
  have hu : ¬ (⟨3,0⟩ : S) ∣ (⟨0,1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg Zsqrtd.im hw
    change (1 : ℤ) = 3 * w.im + 0 * w.re at this
    omega
  have hn := avoid hp (irr ⟨3,0⟩ (by decide) (by decide)) hu hu ⟨⟨-3,0⟩, by decide⟩
  rintro ⟨k, hk⟩
  apply hn
  refine ⟨⟨-3 * p.im, k⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [re_mul, im_mul, hk]
  ring

lemma parity (p : S) (hp : Prime p) : Odd (p.re + p.im) := by
  have hu : ¬ (⟨2,0⟩ : S) ∣ (⟨1,1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg Zsqrtd.im hw
    change (1 : ℤ) = 2 * w.im + 0 * w.re at this
    omega
  have hn := avoid hp (irr ⟨2,0⟩ (by decide) (by decide)) hu hu ⟨⟨-4,1⟩, by decide⟩
  rw [Int.odd_iff]
  by_contra he
  apply hn
  refine ⟨⟨(p.re - 9 * p.im) / 2, (p.re + p.im) / 2⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [re_mul, im_mul] <;> omega

end ConductorThreeAux

open ConductorThreeAux

theorem Conjectures.Goldbach.AgocImagConductorThreeGaussianPrimeExcision : (by
  classical
  exact
    (Irreducible (⟨3, 0⟩ : Zsqrtd (-9)) ∧ ¬ Prime (⟨3, 0⟩ : Zsqrtd (-9))) ∧
    (Irreducible (⟨1, 1⟩ : Zsqrtd (-9)) ∧ (⟨1, 1⟩ : Zsqrtd (-9)) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨5, 0⟩) ∧
    (∀ π : Zsqrtd (-9), Prime π → Odd (π.re + π.im) ∧ ¬ (3 : ℤ) ∣ π.re) ∧
    (∀ z : Zsqrtd (-9), (∃ p q : Zsqrtd (-9), Prime p ∧ Prime q ∧ p + q = z) → Even (z.re + z.im))) := by
  refine ⟨⟨irr _ (by decide) (by decide), fun h => atThree _ h (by decide)⟩,
    ⟨irr _ (by decide) (by decide), by decide⟩, fun p hp => ⟨parity p hp, atThree p hp⟩, ?_⟩
  rintro _ ⟨p, q, hp, hq, rfl⟩
  rw [Zsqrtd.re_add, Zsqrtd.im_add, add_add_add_comm]
  exact (parity p hp).add_odd (parity q hq)
