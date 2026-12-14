import Mathlib

private lemma not_prime_of_three_dvd_ge {n : ℤ} (hge : 4 ≤ n) (hdvd : (3 : ℤ) ∣ n) :
    ¬ n.natAbs.Prime := by
  intro hp
  rcases hdvd with ⟨t, ht⟩
  have hnat : n.natAbs = 3 * t.natAbs := by omega
  rcases hp.eq_one_or_self_of_dvd 3 ⟨t.natAbs, hnat⟩ with h1 | h3
  · omega
  · omega

private lemma sq_mod_three_of_one_or_two {x : ℤ} (hx : x = 1 ∨ x = 2) :
    ∃ t : ℤ, x ^ 2 = 3 * t + 1 := by
  rcases hx with rfl | rfl
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩

private lemma sq_mod_three_of_not_dvd {x : ℤ} (hx : ¬ ((3 : ℤ) ∣ x)) :
    ∃ t : ℤ, x ^ 2 = 3 * t + 1 := by
  have hrem : ∃ q : ℤ, x = 3 * q + 1 ∨ x = 3 * q + 2 := by
    refine ⟨x / 3, ?_⟩
    have h0 : x ≠ 3 * (x / 3) := fun h => hx ⟨x / 3, h⟩
    omega
  rcases hrem with ⟨q, rfl | rfl⟩
  · exact ⟨3 * q ^ 2 + 2 * q, by ring⟩
  · exact ⟨3 * q ^ 2 + 4 * q + 1, by ring⟩

theorem Conjectures.Goldbach.AgfQuatOneFiveTripleModulusRayObstruction : (by
  classical
  exact
    let isPosPrime15 : QuaternionAlgebra ℤ (-1) 0 (-5) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.re ^ 2 + q.imI ^ 2 + 5 * q.imJ ^ 2 + 5 * q.imK ^ 2).natAbs.Prime
    ∀ m : ℤ, ¬ ((3 : ℤ) ∣ m) →
      ¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-5), isPosPrime15 p ∧ isPosPrime15 q ∧ p + q = ⟨3, 3, 3, m⟩) := by
  dsimp only
  intro m hm
  rintro ⟨p, q, ⟨hp1, hp2, hp3, hp4, hpp⟩, ⟨hq1, hq2, hq3, hq4, hqp⟩, hsum⟩
  have hre : p.re + q.re = 3 := by
    have h := congrArg QuaternionAlgebra.re hsum
    simpa using h
  have himI : p.imI + q.imI = 3 := by
    have h := congrArg QuaternionAlgebra.imI hsum
    simpa using h
  have himJ : p.imJ + q.imJ = 3 := by
    have h := congrArg QuaternionAlgebra.imJ hsum
    simpa using h
  have himK : p.imK + q.imK = m := by
    have h := congrArg QuaternionAlgebra.imK hsum
    simpa using h
  by_cases hpK : (3 : ℤ) ∣ p.imK
  · have hqK : ¬ ((3 : ℤ) ∣ q.imK) := by
      intro hqd
      rcases hpK with ⟨a, ha⟩
      rcases hqd with ⟨b, hb⟩
      exact hm ⟨a + b, by omega⟩
    obtain ⟨t1, ht1⟩ := sq_mod_three_of_one_or_two (by omega : q.re = 1 ∨ q.re = 2)
    obtain ⟨t2, ht2⟩ := sq_mod_three_of_one_or_two (by omega : q.imI = 1 ∨ q.imI = 2)
    obtain ⟨t3, ht3⟩ := sq_mod_three_of_one_or_two (by omega : q.imJ = 1 ∨ q.imJ = 2)
    obtain ⟨t4, ht4⟩ := sq_mod_three_of_not_dvd hqK
    have hge : 4 ≤ q.re ^ 2 + q.imI ^ 2 + 5 * q.imJ ^ 2 + 5 * q.imK ^ 2 := by nlinarith
    have hdvd : (3 : ℤ) ∣ (q.re ^ 2 + q.imI ^ 2 + 5 * q.imJ ^ 2 + 5 * q.imK ^ 2) :=
      ⟨t1 + t2 + 5 * t3 + 5 * t4 + 4, by linarith⟩
    exact not_prime_of_three_dvd_ge hge hdvd hqp
  · obtain ⟨t1, ht1⟩ := sq_mod_three_of_one_or_two (by omega : p.re = 1 ∨ p.re = 2)
    obtain ⟨t2, ht2⟩ := sq_mod_three_of_one_or_two (by omega : p.imI = 1 ∨ p.imI = 2)
    obtain ⟨t3, ht3⟩ := sq_mod_three_of_one_or_two (by omega : p.imJ = 1 ∨ p.imJ = 2)
    obtain ⟨t4, ht4⟩ := sq_mod_three_of_not_dvd hpK
    have hge : 4 ≤ p.re ^ 2 + p.imI ^ 2 + 5 * p.imJ ^ 2 + 5 * p.imK ^ 2 := by nlinarith
    have hdvd : (3 : ℤ) ∣ (p.re ^ 2 + p.imI ^ 2 + 5 * p.imJ ^ 2 + 5 * p.imK ^ 2) :=
      ⟨t1 + t2 + 5 * t3 + 5 * t4 + 4, by linarith⟩
    exact not_prime_of_three_dvd_ge hge hdvd hpp
