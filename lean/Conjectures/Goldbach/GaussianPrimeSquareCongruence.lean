import Mathlib

theorem Conjectures.Goldbach.GaussianPrimeSquareCongruence : (by
    classical
    exact ∀ p : GaussianInt, Prime p → ¬ ((⟨1, 1⟩ : GaussianInt)) ∣ p →
      ((⟨1, 1⟩ : GaussianInt)) ^ 2 ∣ (p ^ 2 - 1)) := by
  intro p _ hp
  have hne : p.re % 2 ≠ p.im % 2 := by
    intro heq
    apply hp
    refine ⟨⟨(p.re+p.im)/2, (p.im-p.re)/2⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  have hcases : (p.re % 2=0 ∧ p.im % 2=1) ∨ (p.re % 2=1 ∧ p.im % 2=0) := by omega
  have hd : 2 ∣ p.re*p.re-p.im*p.im-1 := by
    apply Int.dvd_of_emod_eq_zero
    rcases hcases with h | h <;>
      norm_num [Int.sub_emod, Int.mul_emod, h.1, h.2]
  rcases hd with ⟨k,hk⟩
  refine ⟨⟨p.re*p.im,-k⟩, ?_⟩
  ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> nlinarith
