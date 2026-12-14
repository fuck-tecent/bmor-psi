import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace QnegFifteenLock

private abbrev R := QuadraticAlgebra ℤ (-4) 1
private abbrev w : R := ⟨0, 1⟩
private abbrev v : R := ⟨1, -1⟩

-- Completing the square excludes norms two and three.
private lemma norm_gap (z : R) :
    z.norm = 0 ∨ z.norm = 1 ∨ 4 ≤ z.norm := by
  rw [QuadraticAlgebra.norm_def]
  by_cases hy : z.im = 0
  · rw [hy]
    rcases (show z.re ≤ -2 ∨ z.re = -1 ∨ z.re = 0 ∨ z.re = 1 ∨ 2 ≤ z.re by omega) with
      h | h | h | h | h
    · right; right; nlinarith
    · right; left; rw [h]; norm_num
    · left; rw [h]; norm_num
    · right; left; rw [h]; norm_num
    · right; right; nlinarith
  · right; right
    have hsq : 1 ≤ z.im ^ 2 := by
      rcases (show z.im ≤ -1 ∨ 1 ≤ z.im by omega) with h | h <;> nlinarith
    have h := sq_nonneg (2 * z.re + z.im)
    have : 15 ≤ 4 * (z.re * z.re + 1 * z.re * z.im - -4 * z.im * z.im) := by
      linarith only [h, hsq]
    omega

private lemma irred_four {z : R} (hz : z.norm = 4) : Irreducible z := by
  constructor
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hz, Int.isUnit_iff_natAbs_eq]
    decide
  · intro a b hab
    rw [hab, map_mul] at hz
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit]
    rcases norm_gap a with ha | ha | ha
    · simp [ha] at hz
    · exact Or.inl (ha.symm ▸ isUnit_one)
    rcases norm_gap b with hb | hb | hb
    · simp [hb] at hz
    · exact Or.inr (hb.symm ▸ isUnit_one)
    · nlinarith

private lemma split_two : w * v = (2 : R) * 2 := by
  ext <;> norm_num [w, v]

private lemma two_dvd (z : R) :
    (2 : R) ∣ z ↔ (2 : ℤ) ∣ z.re ∧ (2 : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [two_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    exact ⟨⟨a.re, (two_mul _).symm⟩, ⟨a.im, (two_mul _).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    rw [two_mul] at ha hb ⊢
    exact QuadraticAlgebra.ext ha hb

private lemma two_not_prime : ¬ Prime (2 : R) := by
  intro hp
  have hd : (2 : R) ∣ w * v := split_two.symm ▸ dvd_mul_right (2 : R) 2
  rcases hp.dvd_or_dvd hd with h | h
  · have hi := ((two_dvd w).mp h).2
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hi
  · have hr := ((two_dvd v).mp h).1
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hr

private lemma w_not_prime : ¬ Prime w := by
  intro hp
  have hd : w ∣ (2 : R) * 2 := ⟨v, split_two.symm⟩
  obtain ⟨t, ht⟩ := (hp.dvd_or_dvd hd).elim id id
  have hr := congrArg QuadraticAlgebra.re ht
  change (2 : ℤ) = 0 * t.re + (-4) * 1 * t.im at hr
  norm_num at hr
  omega

-- A prime cannot divide two. Thus a factor of two in p times any
-- element must already divide that element after cancellation.
private lemma prime_coords (p : R) (hp : Prime p) : Odd p.re ∧ Even p.im := by
  let _ : IsDomain R := QuadraticAlgebra.Int.isDomain_iff.mpr (by
    rintro ⟨t, ht⟩
    norm_num [QuadraticAlgebra.discr_def] at ht
    nlinarith [sq_nonneg t])
  have h2 : ¬ p ∣ (2 : R) := by
    intro h
    have hir : Irreducible (2 : R) := irred_four (by rfl)
    exact two_not_prime ((hp.irreducible.associated_of_dvd hir h).prime hp)
  have cancel (u : R) (h : (2 : R) ∣ p * u) : (2 : R) ∣ u := by
    obtain ⟨a, ha⟩ := h
    have hpa : p ∣ (2 : R) * a := ⟨u, ha.symm⟩
    obtain ⟨b, hb⟩ := (hp.dvd_or_dvd hpa).resolve_left h2
    refine ⟨b, mul_left_cancel₀ hp.ne_zero ?_⟩
    rw [ha, hb, mul_left_comm]
  have hr : ¬ (2 : ℤ) ∣ p.re := by
    intro h
    have hd := cancel v (by rw [two_dvd]; simp [v]; constructor <;> omega)
    exact (by decide : ¬ (2 : ℤ) ∣ 1) ((two_dvd v).mp hd).1
  have hs : ¬ (2 : ℤ) ∣ p.re + p.im := by
    intro h
    have hd := cancel w (by rw [two_dvd]; simp [w]; constructor <;> omega)
    exact (by decide : ¬ (2 : ℤ) ∣ 1) ((two_dvd w).mp hd).2
  rw [Int.odd_iff, Int.even_iff]
  omega

end QnegFifteenLock

open QnegFifteenLock

theorem Conjectures.Goldbach.AgfImagQnegFifteenSplitTwoIndexFourLock : (by
  classical
  exact (∀ π : QuadraticAlgebra ℤ (-4) 1, Prime π → Odd π.re ∧ Even π.im) ∧
    (∀ z : QuadraticAlgebra ℤ (-4) 1,
      (∃ p q : QuadraticAlgebra ℤ (-4) 1, Prime p ∧ Prime q ∧ p + q = z) →
      Even z.re ∧ Even z.im) ∧
    (Irreducible (⟨0, 1⟩ : QuadraticAlgebra ℤ (-4) 1) ∧ ¬ Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-4) 1))) := by
  refine ⟨prime_coords, ?_, irred_four (by norm_num [QuadraticAlgebra.norm_def]), w_not_prime⟩
  rintro z ⟨p, q, hp, hq, rfl⟩
  obtain ⟨hpr, hpi⟩ := prime_coords p hp
  obtain ⟨hqr, hqi⟩ := prime_coords q hq
  exact ⟨hpr.add_odd hqr, hpi.add hqi⟩
