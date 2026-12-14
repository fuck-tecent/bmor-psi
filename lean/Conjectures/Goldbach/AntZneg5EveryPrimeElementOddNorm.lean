import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma zneg5_prime_odd (π : Zsqrtd (-5)) (hπ : Prime π) :
    π.norm % 2 ≠ 0 ∧ (π.re + π.im) % 2 ≠ 0 := by
  have hn : π.norm = π.re ^ 2 + 5 * π.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
  have hpar : π.norm % 2 = 0 ↔ (π.re + π.im) % 2 = 0 := by
    rw [hn]
    have h1 : (π.re * π.re) % 2 = ((π.re % 2) * (π.re % 2)) % 2 := Int.mul_emod π.re π.re 2
    have h2 : (π.im * π.im) % 2 = ((π.im % 2) * (π.im % 2)) % 2 := Int.mul_emod π.im π.im 2
    have hr : π.re % 2 = 0 ∨ π.re % 2 = 1 := by omega
    have hi : π.im % 2 = 0 ∨ π.im % 2 = 1 := by omega
    have hsq : π.re ^ 2 + 5 * π.im ^ 2 = π.re * π.re + 5 * (π.im * π.im) := by ring
    rw [hsq]
    rcases hr with hr | hr <;> rcases hi with hi | hi <;> (rw [hr] at h1; rw [hi] at h2; omega)
  suffices h : (π.re + π.im) % 2 ≠ 0 by
    exact ⟨fun h0 => h (hpar.mp h0), h⟩
  intro hev
  let w : Zsqrtd (-5) := ⟨(π.re - 5 * π.im) / 2, (π.re + π.im) / 2⟩
  have hmul : (⟨2, 0⟩ : Zsqrtd (-5)) * w = (⟨1, 1⟩ : Zsqrtd (-5)) * π := by
    ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_mul]; dsimp [w]; omega
    · rw [Zsqrtd.im_mul, Zsqrtd.im_mul]; dsimp [w]; omega
  have hdvd : π ∣ (⟨2, 0⟩ : Zsqrtd (-5)) * w := ⟨⟨1, 1⟩, by rw [hmul, mul_comm]⟩
  rcases hπ.dvd_or_dvd hdvd with h2 | hw
  · rcases h2 with ⟨t, ht⟩
    have hnm : π.norm * t.norm = 4 := by
      have h4 : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by simp [Zsqrtd.norm_def]
      rw [← Zsqrtd.norm_mul, ← ht, h4]
    have hnn : 0 ≤ π.norm := by rw [hn]; positivity
    have hne1 : π.norm ≠ 1 := fun h1 =>
      hπ.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by decide : (-5 : ℤ) ≤ 0) π).mp h1)
    have hne0 : π.norm ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hnm; norm_num at hnm
    have hne2 : π.norm ≠ 2 := by
      intro h2'
      rw [hn] at h2'
      have him0 : π.im = 0 := by
        by_contra hc
        have : 1 ≤ π.im ^ 2 := by nlinarith [sq_abs π.im, Int.one_le_abs hc]
        nlinarith [sq_nonneg π.re]
      rw [him0] at h2'
      have hre : π.re = -1 ∨ π.re = 0 ∨ π.re = 1 := by
        have : π.re ≤ 1 ∧ -1 ≤ π.re := by constructor <;> nlinarith
        omega
      rcases hre with hr | hr | hr <;> rw [hr] at h2' <;> norm_num at h2'
    have hle4 : π.norm ≤ 4 := by
      have htpos : 1 ≤ t.norm := by
        have ht0 : 0 ≤ t.norm := by
          have : t.norm = t.re ^ 2 + 5 * t.im ^ 2 := by simp [Zsqrtd.norm_def]; ring
          rw [this]; positivity
        by_contra hc
        have htzero : t.norm = 0 := by omega
        rw [htzero, mul_zero] at hnm; norm_num at hnm
      nlinarith
    have hne3 : π.norm ≠ 3 := by
      intro h3; rw [h3] at hnm; omega
    have h4 : π.norm = 4 := by omega
    have h6 : (⟨2, 0⟩ : Zsqrtd (-5)) ∣ (⟨1, 1⟩ : Zsqrtd (-5)) * (⟨1, -1⟩ : Zsqrtd (-5)) := by
      refine ⟨⟨3, 0⟩, ?_⟩
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rcases hπ.dvd_or_dvd (dvd_trans ⟨t, ht⟩ h6) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hnq : 4 * q.norm = 6 := by
        have h1 : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by simp [Zsqrtd.norm_def]
        rw [← h1, hq, Zsqrtd.norm_mul, h4]
      omega
    · have hnq : 4 * q.norm = 6 := by
        have h1 : (⟨1, -1⟩ : Zsqrtd (-5)).norm = 6 := by simp [Zsqrtd.norm_def]
        rw [← h1, hq, Zsqrtd.norm_mul, h4]
      omega
  · rcases hw with ⟨t, ht⟩
    rw [ht] at hmul
    have hnorm_eq : (4 * t.norm) * π.norm = 6 * π.norm := by
      have h1 : ((⟨2, 0⟩ : Zsqrtd (-5)) * (π * t)).norm = ((⟨1, 1⟩ : Zsqrtd (-5)) * π).norm :=
        congrArg Zsqrtd.norm hmul
      have h2 : (⟨2, 0⟩ : Zsqrtd (-5)).norm = 4 := by simp [Zsqrtd.norm_def]
      have h3 : (⟨1, 1⟩ : Zsqrtd (-5)).norm = 6 := by simp [Zsqrtd.norm_def]
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul, h2, h3] at h1
      linarith
    have hπn0 : π.norm ≠ 0 := by
      intro h0
      have : π = 0 := (Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0) π).mp h0
      exact hπ.ne_zero this
    have hnt : 4 * t.norm = 6 := mul_right_cancel₀ hπn0 hnorm_eq
    omega

theorem Conjectures.Goldbach.AntZneg5EveryPrimeElementOddNorm : (by
  classical
  exact ∀ π : Zsqrtd (-5),
    Prime π → π.norm % 2 ≠ 0 ∧ (π.re + π.im) % 2 ≠ 0) := by
  classical
  exact zneg5_prime_odd
