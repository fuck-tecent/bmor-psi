import Mathlib

private lemma odd_iff_of_two_mul_sub {x y : ℤ} (h : ∃ t : ℤ, x - y = 2 * t) :
    Odd x ↔ Odd y := by
  rcases h with ⟨t, ht⟩
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - t, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + t, by linarith⟩

private lemma sq_sub_self_two_mul (x : ℤ) : ∃ t : ℤ, x ^ 2 - x = 2 * t := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩

theorem Conjectures.Goldbach.AgfQuatOneThreeNormMulAndParity : (by
  classical
  exact
    let nm13 : QuaternionAlgebra ℤ (-1) 0 (-3) → ℤ :=
      fun q => q.re ^ 2 + q.imI ^ 2 + 3 * q.imJ ^ 2 + 3 * q.imK ^ 2
    (∀ p q : QuaternionAlgebra ℤ (-1) 0 (-3), nm13 (p * q) = nm13 p * nm13 q) ∧
    (∀ q : QuaternionAlgebra ℤ (-1) 0 (-3), Odd (nm13 q) ↔ Odd (q.re + q.imI + q.imJ + q.imK))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro p q
    simp
    ring
  · intro q
    apply odd_iff_of_two_mul_sub
    obtain ⟨ta, hta⟩ := sq_sub_self_two_mul q.re
    obtain ⟨tb, htb⟩ := sq_sub_self_two_mul q.imI
    obtain ⟨tc, htc⟩ := sq_sub_self_two_mul q.imJ
    obtain ⟨td, htd⟩ := sq_sub_self_two_mul q.imK
    exact ⟨ta + tb + tc + q.imJ ^ 2 + td + q.imK ^ 2, by linarith⟩
