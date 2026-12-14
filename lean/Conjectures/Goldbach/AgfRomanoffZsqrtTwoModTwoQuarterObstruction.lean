import Mathlib

theorem Conjectures.Goldbach.AgfRomanoffZsqrtTwoModTwoQuarterObstruction : (by
  classical
  exact ∀ z : Zsqrtd 2,
    Odd z.re → Even z.im →
    ¬ ∃ (p : Zsqrtd 2) (k : ℕ),
      Prime p ∧ p + (⟨3, 2⟩ : Zsqrtd 2) ^ k = z) := by
  classical
  intro z hzr hzi
  rintro ⟨p, k, hp, hpk⟩
  have hns : ∀ n : ℤ, (2 : ℤ) ≠ n * n := by
    intro n hn
    have hle : n ≤ 2 := by nlinarith [hn]
    have hge : -2 ≤ n := by nlinarith [hn]
    interval_cases n <;> norm_num at hn
  have hnozd : ∀ a b : Zsqrtd 2, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    have h : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp h with h1 | h1
    · exact Or.inl ((Zsqrtd.norm_eq_zero hns a).mp h1)
    · exact Or.inr ((Zsqrtd.norm_eq_zero hns b).mp h1)
  have hcan : ∀ a b c : Zsqrtd 2, a ≠ 0 → a * b = a * c → b = c := by
    intro a b c ha hbc
    have h2 : a * (b - c) = 0 := by rw [mul_sub, hbc, sub_self]
    rcases hnozd a (b - c) h2 with h3 | h3
    · exact absurd h3 ha
    · exact sub_eq_zero.mp h3
  have hene : (⟨0, 1⟩ : Zsqrtd 2) ≠ 0 := by
    intro h
    have hh := congrArg (fun w : Zsqrtd 2 => w.im) h
    simp at hh
  have he1 : ∀ c : Zsqrtd 2, (⟨0, 1⟩ : Zsqrtd 2) * c ≠ 1 := by
    intro c hc
    have hh := congrArg (fun w : Zsqrtd 2 => w.re) hc
    have h2 : 2 * c.im = 1 := by simpa [Zsqrtd.re_mul] using hh
    omega
  have hpar : ∀ n : ℕ, ∃ a b : ℤ, ((⟨3, 2⟩ : Zsqrtd 2) ^ n) = ⟨2 * a + 1, 2 * b⟩ := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, by ext <;> simp⟩
    | succ n ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨3 * a + 4 * b + 1, 2 * a + 3 * b + 1, ?_⟩
      rw [pow_succ, h]
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨a, b, hk⟩ := hpar k
  obtain ⟨c, hc⟩ := hzr
  obtain ⟨d, hd⟩ := hzi
  have hp_eq : p = z - (⟨3, 2⟩ : Zsqrtd 2) ^ k := by
    rw [← hpk]
    ring
  have hpr : p.re = 2 * (c - a) := by
    rw [hp_eq, Zsqrtd.re_sub, hk]
    simp [hc]
    ring
  have hpi : p.im = 2 * (d - b) := by
    rw [hp_eq, Zsqrtd.im_sub, hk]
    simp [hd]
    ring
  have hP : p = (⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) := by
    have h2 : (⟨2, 0⟩ : Zsqrtd 2) = (⟨0, 1⟩ : Zsqrtd 2) * (⟨0, 1⟩ : Zsqrtd 2) := by
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    have hp2 : p = (⟨2, 0⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2) := by
      ext <;> simp [hpr, hpi, Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [hp2, h2]
    ring
  rw [hP] at hp
  rcases hp.dvd_or_dvd (dvd_refl ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)))) with hcase | hcase
  · obtain ⟨cc, hcc⟩ := hcase
    have h4 : (⟨0, 1⟩ : Zsqrtd 2) = (⟨0, 1⟩ : Zsqrtd 2) * (((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) * cc) := by
      calc (⟨0, 1⟩ : Zsqrtd 2) = ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2))) * cc := hcc
        _ = (⟨0, 1⟩ : Zsqrtd 2) * (((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) * cc) := by ring
    have h1 : (⟨0, 1⟩ : Zsqrtd 2) * 1 = (⟨0, 1⟩ : Zsqrtd 2) * (((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) * cc) := by
      rw [mul_one]
      exact h4
    have h2 : (1 : Zsqrtd 2) = ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) * cc := hcan _ _ _ hene h1
    exact he1 ((⟨c - a, d - b⟩ : Zsqrtd 2) * cc) (by rw [h2]; ring)
  · obtain ⟨cc, hcc⟩ := hcase
    have h4 : ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2))) * 1
        = ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2))) * ((⟨0, 1⟩ : Zsqrtd 2) * cc) := by
      rw [mul_one]
      calc ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)))
          = (⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2)) := rfl
        _ = (⟨0, 1⟩ : Zsqrtd 2) * (((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2))) * cc) := by exact congrArg (fun t => (⟨0, 1⟩ : Zsqrtd 2) * t) hcc
        _ = ((⟨0, 1⟩ : Zsqrtd 2) * ((⟨0, 1⟩ : Zsqrtd 2) * (⟨c - a, d - b⟩ : Zsqrtd 2))) * ((⟨0, 1⟩ : Zsqrtd 2) * cc) := by ring
    have h2 : (1 : Zsqrtd 2) = (⟨0, 1⟩ : Zsqrtd 2) * cc := hcan _ _ _ hp.ne_zero h4
    exact he1 cc h2.symm