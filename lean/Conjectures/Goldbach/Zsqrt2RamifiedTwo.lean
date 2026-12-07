import Mathlib

namespace RamifiedTwoProof

lemma sqrt_dvd (z : Zsqrtd 2) :
    (⟨0, 1⟩ : Zsqrtd 2) ∣ z ↔ (2:ℤ) ∣ z.re := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.im, by simp [Zsqrtd.re_mul]⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im, k⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

lemma sqrt_prime : Prime (⟨0, 1⟩ : Zsqrtd 2) := by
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
      rcases hd with ⟨k, hk⟩
      refine ⟨k-a.im*b.im, ?_⟩
      simp only [Zsqrtd.re_mul] at hk
      nlinarith
    have htwo : Prime (2:ℤ) := by norm_num
    exact (htwo.dvd_or_dvd hp).imp (sqrt_dvd a).mpr (sqrt_dvd b).mpr

end RamifiedTwoProof

theorem Conjectures.Goldbach.Zsqrt2RamifiedTwo : (by
    classical
    exact Prime (⟨0, 1⟩ : Zsqrtd 2) ∧
      (⟨0, 1⟩ : Zsqrtd 2) * ⟨0, 1⟩ = ⟨2, 0⟩ ∧
      (⟨0, 1⟩ : Zsqrtd 2).norm = -2) := by
  refine ⟨RamifiedTwoProof.sqrt_prime, ?_, ?_⟩
  · ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · norm_num [Zsqrtd.norm_def]
