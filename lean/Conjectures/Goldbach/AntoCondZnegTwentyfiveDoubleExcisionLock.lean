import Mathlib

-- Adapted from AgocImagConductorThreeGaussianPrimeExcision
namespace ConductorFiveAux

open Zsqrtd

abbrev S := Zsqrtd (-25)

lemma small (x : S) (h : x.norm ≠ 0) (hu : ¬ IsUnit x) : 4 ≤ x.norm := by
  rw [← norm_eq_one_iff' (by decide : (-25 : ℤ) ≤ 0)] at hu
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

lemma irr (x : S) (h : x.norm = 4 ∨ x.norm = 25) (k : x.norm ≤ 25) : Irreducible x := by
  refine ⟨fun hu => ?_, ?_⟩
  · have := (norm_eq_one_iff' (by decide : (-25 : ℤ) ≤ 0) x).mpr hu
    omega
  · intro a b he
    have pos : 2 ≤ x.norm := by omega
    rw [he, norm_mul] at h k pos
    by_contra! hn
    have ha := small a (by intro e; rw [e, zero_mul] at pos; omega) hn.1
    have hb := small b (by intro e; rw [e, mul_zero] at pos; omega) hn.2
    have ub : a.norm ≤ 6 := by nlinarith
    have vb : b.norm ≤ 6 := by nlinarith
    have low (z : S) (hz : z.norm ≤ 6) : z.norm ≤ 4 := by
      rw [norm_def] at hz ⊢
      by_cases e : z.im = 0
      · simp only [e, mul_zero, sub_zero] at hz ⊢
        have hl : -2 ≤ z.re := by by_contra! h; nlinarith
        have hr : z.re ≤ 2 := by by_contra! h; nlinarith
        nlinarith
      · nlinarith [mul_self_pos.mpr e, mul_self_nonneg z.re]
    rcases h with h | h <;> nlinarith [low a ub, low b vb]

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

lemma atFive (p : S) (hp : Prime p) : ¬ (5 : ℤ) ∣ p.re := by
  have hu : ¬ (⟨5,0⟩ : S) ∣ (⟨0,1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg Zsqrtd.im hw
    change (1 : ℤ) = 5 * w.im + 0 * w.re at this
    omega
  have hn := avoid hp (irr ⟨5,0⟩ (by decide) (by decide)) hu hu ⟨⟨-5,0⟩, by decide⟩
  rintro ⟨k, hk⟩
  apply hn
  refine ⟨⟨-5 * p.im, k⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [re_mul, im_mul, hk]
  ring

lemma parity (p : S) (hp : Prime p) : Odd (p.re + p.im) := by
  have hu : ¬ (⟨2,0⟩ : S) ∣ (⟨1,1⟩ : S) := by
    rintro ⟨w, hw⟩
    have := congrArg Zsqrtd.im hw
    change (1 : ℤ) = 2 * w.im + 0 * w.re at this
    omega
  have hn := avoid hp (irr ⟨2,0⟩ (by decide) (by decide)) hu hu ⟨⟨-12,1⟩, by decide⟩
  rw [Int.odd_iff]
  by_contra he
  apply hn
  refine ⟨⟨(p.re - 25 * p.im) / 2, (p.re + p.im) / 2⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [re_mul, im_mul] <;> omega

end ConductorFiveAux

open ConductorFiveAux

theorem Conjectures.Goldbach.AntoCondZnegTwentyfiveDoubleExcisionLock : (by
  classical
  exact
    let R25 := Zsqrtd (-25)
    (Irreducible (⟨5, 0⟩ : R25) ∧ ¬ Prime (⟨5, 0⟩ : R25)) ∧
    ((⟨1, 1⟩ : R25) * ⟨1, -1⟩ = ⟨2, 0⟩ * ⟨13, 0⟩ ∧ Irreducible (⟨2, 0⟩ : R25) ∧ ¬ Prime (⟨2, 0⟩ : R25)) ∧
    (∀ π : R25, Prime π → Odd (π.re + π.im) ∧ ¬ ((5 : ℤ) ∣ π.re)) ∧
    (∀ z : R25, (∃ p q : R25, Prime p ∧ Prime q ∧ p + q = z) → Even (z.re + z.im))) := by
  refine ⟨⟨irr _ (by decide) (by decide), fun h => atFive _ h (by decide)⟩,
    ⟨by decide, irr _ (by decide) (by decide), fun h => ?_⟩,
    fun p hp => ⟨parity p hp, atFive p hp⟩, ?_⟩
  · have hh := parity _ h
    rw [Int.odd_iff] at hh
    exact absurd hh (by decide)
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    rw [Zsqrtd.re_add, Zsqrtd.im_add, add_add_add_comm]
    exact (parity p hp).add_odd (parity q hq)
