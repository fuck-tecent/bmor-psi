import Mathlib

theorem Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux (x : GaussianInt) (h : (Zsqrtd.norm x).natAbs.Prime) : Prime x := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at h
    exact Nat.not_prime_one h
  · intro a b hab
    have hn : (Zsqrtd.norm x).natAbs = (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rw [hn] at h
    rcases Nat.prime_mul_iff.mp h with ⟨_, hb1⟩ | ⟨_, ha1⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)

theorem Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle : (by
  classical
  exact
    (∀ p q : GaussianInt, Odd (p.re + p.im) → Odd (q.re + q.im) → Even ((p + q).re + (p + q).im)) ∧
    (∃ p q : GaussianInt, Prime p ∧ Prime q ∧ p + q = ⟨4, 1⟩ ∧ Odd ((⟨4, 1⟩ : GaussianInt).re + (⟨4, 1⟩ : GaussianInt).im)) ∧
    (Prime (⟨1, 1⟩ : GaussianInt) ∧ Prime (⟨1, 2⟩ : GaussianInt) ∧ Prime (⟨-2, -3⟩ : GaussianInt) ∧
      (⟨1, 1⟩ : GaussianInt) + ⟨1, 2⟩ + ⟨-2, -3⟩ = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, ?_⟩
    show (p.re + q.re) + (p.im + q.im) = (a + b + 1) + (a + b + 1)
    linarith
  · refine ⟨⟨3, 2⟩, ⟨1, -1⟩, Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux _ (by norm_num [Zsqrtd.norm_def]),
      Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux _ (by norm_num [Zsqrtd.norm_def]),
      Zsqrtd.ext (by decide) (by decide), ⟨2, by decide⟩⟩
  · exact ⟨Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux _ (by norm_num [Zsqrtd.norm_def]),
      Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux _ (by norm_num [Zsqrtd.norm_def]),
      Conjectures.Goldbach.AgfCayleyGaussianOddBipartiteVsRamifiedTriangle_aux _ (by norm_num [Zsqrtd.norm_def]),
      Zsqrtd.ext (by decide) (by decide)⟩
