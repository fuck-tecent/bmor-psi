import Mathlib

private lemma sqrt_dvd (z : Zsqrtd 2) :
    (⟨0, 1⟩ : Zsqrtd 2) ∣ z ↔ (2:ℤ) ∣ z.re := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.im, by simp [Zsqrtd.re_mul]⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im, k⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

private lemma nonsquareTwo : Zsqrtd.Nonsquare 2 := by
  constructor
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn

private lemma sqrt_prime : Prime (⟨0, 1⟩ : Zsqrtd 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hi := congrArg Zsqrtd.im h
    norm_num at hi
  · intro h
    have hd := (sqrt_dvd 1).mp (isUnit_iff_dvd_one.mp h)
    norm_num at hd
  · intro a b hab
    have hd := (sqrt_dvd (a*b)).mp hab
    have hp : (2:ℤ) ∣ a.re*b.re := by
      rcases hd with ⟨k,hk⟩
      refine ⟨k-a.im*b.im, ?_⟩
      simp only [Zsqrtd.re_mul] at hk
      nlinarith
    have htwo : Prime (2:ℤ) := by norm_num
    exact (htwo.dvd_or_dvd hp).imp (sqrt_dvd a).mpr (sqrt_dvd b).mpr

theorem Conjectures.Goldbach.Zsqrt2BinaryParityObstruction : (by
    classical
    exact ∀ p q : Zsqrtd 2, Prime p → Prime q →
      ¬ Associated p ⟨0, 1⟩ → ¬ Associated q ⟨0, 1⟩ →
      ∃ w : Zsqrtd 2, p + q = ⟨0, 1⟩ * w) := by
  letI : Zsqrtd.Nonsquare 2 := nonsquareTwo
  letI : IsDomain (Zsqrtd 2) := @Zsqrtd.instIsDomainCastInt 2 nonsquareTwo
  intro p q hp hq hpa hqa
  have hpd : ¬ (2:ℤ) ∣ p.re := by
    intro hd
    exact hpa (sqrt_prime.associated_of_dvd hp ((sqrt_dvd p).mpr hd)).symm
  have hqd : ¬ (2:ℤ) ∣ q.re := by
    intro hd
    exact hqa (sqrt_prime.associated_of_dvd hq ((sqrt_dvd q).mpr hd)).symm
  have he : (2:ℤ) ∣ (p+q).re := by
    simp only [Zsqrtd.re_add]
    omega
  exact (sqrt_dvd (p+q)).mpr he
