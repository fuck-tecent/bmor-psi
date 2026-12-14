import Mathlib

theorem Conjectures.Goldbach.AntParamZneg2LineTwoModThreeObstruction : (by
  classical
  exact ∀ m : ℤ, 4 ≤ m → m % 3 = 1 →
    ¬ ∃ p q : Zsqrtd (-2),
      Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
      p + q = ⟨2 * m, 2⟩) := by
  have key : ∀ (p : Zsqrtd (-2)), Prime p → 0 < p.re → p.im = 1 →
      p.re = 1 ∨ p.re % 3 = 0 := by
    intro p hp hre him
    have hdv : ∀ x : Zsqrtd (-2), p ∣ x → p.norm ∣ x.norm := by
      rintro x ⟨t, rfl⟩
      rw [Zsqrtd.norm_mul]
      exact dvd_mul_right _ _
    have hnp : p.norm = p.re * p.re + 2 := by
      simp [Zsqrtd.norm_def, him]
    have hpos : ∀ x : Zsqrtd (-2), 0 ≤ x.norm := fun x => Zsqrtd.norm_nonneg (by norm_num) x
    have h3 : p.re % 3 = 0 ∨ p.re % 3 = 1 ∨ p.re % 3 = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inr h
    · left
      obtain ⟨k, hk⟩ : ∃ k, p.re = 3 * k + 1 := ⟨p.re / 3, by omega⟩
      have hfac : p = (⟨1, 1⟩ : Zsqrtd (-2)) * ⟨k + 1, -k⟩ := by
        ext <;> simp [hk, him] <;> ring
      have hd : p ∣ (⟨1, 1⟩ : Zsqrtd (-2)) * ⟨k + 1, -k⟩ := hfac ▸ dvd_refl p
      rcases hp.dvd_or_dvd hd with h1 | h1
      · have := hdv _ h1
        rw [hnp] at this
        have h3' : Zsqrtd.norm (⟨1, 1⟩ : Zsqrtd (-2)) = 3 := by simp [Zsqrtd.norm_def]
        rw [h3'] at this
        have := Int.le_of_dvd (by norm_num) this
        nlinarith
      · have := hdv _ h1
        have hn2 : p.norm = 3 * Zsqrtd.norm (⟨k + 1, -k⟩ : Zsqrtd (-2)) := by
          conv_lhs => rw [hfac]
          rw [Zsqrtd.norm_mul]; simp [Zsqrtd.norm_def]
        rw [hn2] at this
        have hp0 : 0 < Zsqrtd.norm (⟨k + 1, -k⟩ : Zsqrtd (-2)) := by
          simp [Zsqrtd.norm_def]; nlinarith
        have := Int.le_of_dvd hp0 this
        omega
    · left
      obtain ⟨k, hk⟩ : ∃ k, p.re = 3 * k + 2 := ⟨p.re / 3, by omega⟩
      have hfac : p = (⟨1, -1⟩ : Zsqrtd (-2)) * ⟨k, k + 1⟩ := by
        ext <;> simp [hk, him] <;> ring
      have hd : p ∣ (⟨1, -1⟩ : Zsqrtd (-2)) * ⟨k, k + 1⟩ := hfac ▸ dvd_refl p
      rcases hp.dvd_or_dvd hd with h1 | h1
      · have := hdv _ h1
        rw [hnp] at this
        have h3' : Zsqrtd.norm (⟨1, -1⟩ : Zsqrtd (-2)) = 3 := by simp [Zsqrtd.norm_def]
        rw [h3'] at this
        have := Int.le_of_dvd (by norm_num) this
        nlinarith
      · have := hdv _ h1
        have hn2 : p.norm = 3 * Zsqrtd.norm (⟨k, k + 1⟩ : Zsqrtd (-2)) := by
          conv_lhs => rw [hfac]
          rw [Zsqrtd.norm_mul]; simp [Zsqrtd.norm_def]
        rw [hn2] at this
        have hp0 : 0 < Zsqrtd.norm (⟨k, k + 1⟩ : Zsqrtd (-2)) := by
          simp [Zsqrtd.norm_def]; nlinarith
        have := Int.le_of_dvd hp0 this
        omega
  intro m hm hm3 ⟨p, q, hp, hq, hpr, hpi, hqr, hqi, hsum⟩
  have hre : p.re + q.re = 2 * m := by
    have := congrArg Zsqrtd.re hsum
    simpa using this
  have him : p.im + q.im = 2 := by
    have := congrArg Zsqrtd.im hsum
    simpa using this
  have hp1 : p.im = 1 := by omega
  have hq1 : q.im = 1 := by omega
  rcases key p hp hpr hp1 with h1 | h1 <;> rcases key q hq hqr hq1 with h2 | h2 <;> omega
