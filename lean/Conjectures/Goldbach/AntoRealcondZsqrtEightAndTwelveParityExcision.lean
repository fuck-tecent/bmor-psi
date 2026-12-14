import Mathlib

theorem Conjectures.Goldbach.AntoRealcondZsqrtEightAndTwelveParityExcision : (by
  classical
  exact
    (∀ x y : ℤ, x ^ 2 - 8 * y ^ 2 ≠ 2 ∧ x ^ 2 - 8 * y ^ 2 ≠ -2) ∧
    (¬ Prime (⟨2, 0⟩ : Zsqrtd 8) ∧ ∀ π : Zsqrtd 8, Prime π → Odd π.re) ∧
    (∀ x y : ℤ, x ^ 2 - 12 * y ^ 2 ≠ 2 ∧ x ^ 2 - 12 * y ^ 2 ≠ -2) ∧
    (¬ Prime (⟨2, 0⟩ : Zsqrtd 12) ∧ ∀ π : Zsqrtd 12, Prime π → Odd π.re)) := by
  haveI : IsDomain (Zsqrtd 8) := by
    haveI : Zsqrtd.Nonsquare 8 := ⟨by intro n h; by_cases hn : n ≤ 2 <;> nlinarith⟩
    exact inferInstanceAs (IsDomain (Zsqrtd ((8 : ℕ) : ℤ)))
  haveI : IsDomain (Zsqrtd 12) := by
    haveI : Zsqrtd.Nonsquare 12 := ⟨by intro n h; by_cases hn : n ≤ 3 <;> nlinarith⟩
    exact inferInstanceAs (IsDomain (Zsqrtd ((12 : ℕ) : ℤ)))
  have aux (d : ℤ) [IsDomain (Zsqrtd d)] (k : ℤ) (hd : d = 4*k) :
      ¬ Prime (⟨2,0⟩ : Zsqrtd d) ∧ ∀ p : Zsqrtd d, Prime p → Odd p.re := by
    subst d
    suffices h : ∀ p : Zsqrtd (4*k), Prime p → Odd p.re from
      ⟨fun hp => by obtain ⟨m, hm⟩ := h _ hp; change (2 : ℤ) = _ at hm; omega, h⟩
    intro p hp
    by_contra hn
    obtain ⟨a, ha⟩ := Int.not_odd_iff_even.mp hn
    let b : Zsqrtd (4*k) := ⟨2*k*p.im,a⟩
    have hb : p ∣ b * b := by
      refine ⟨p * (⟨k,0⟩ : Zsqrtd (4*k)), ?_⟩
      ext <;> simp [b, Zsqrtd.re_mul, Zsqrtd.im_mul, ha] <;> ring
    obtain ⟨c,hc⟩ := (hp.dvd_or_dvd hb).elim id id
    have e : (⟨0,1⟩ : Zsqrtd (4*k)) = c + c := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [mul_add, ← hc]
      ext <;> simp [b, Zsqrtd.re_mul, Zsqrtd.im_mul, ha]
      all_goals ring
    have hi := congrArg Zsqrtd.im e
    change (1 : ℤ) = c.im + c.im at hi
    omega
  have sq (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rcases Int.even_or_odd x with ⟨m,hm⟩ | ⟨m,hm⟩
    · rw [hm, show (m+m)^2 = 4*m^2 by ring]; omega
    · rw [hm, show (2*m+1)^2 = 4*(m^2+m)+1 by ring]; omega
  refine ⟨?_, aux 8 2 rfl, ?_, aux 12 3 rfl⟩ <;> intro x y <;> have := sq x <;> omega

