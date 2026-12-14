import Mathlib

theorem Conjectures.Goldbach.FixedEvenLeastPrimeToCompleteVariableRow : (by
  classical
  exact ∀ (x r p : ℕ) (A B : ℝ), 1 < r → p.Prime → Squarefree (p*r) →
    x < 2*(p*r) → p*r ≤ x → 0 < A → A < B →
    let X := (x : ℝ)/(r : ℝ)
    let S := p = (p*r).minFac ∧ A ≤ (p : ℝ) ∧ (p : ℝ) < B
    let T := X < (r.minFac : ℝ) ∧ A < X ∧ X < B
    (T → p = (p*r).minFac) ∧
    (T → ∀ (q s : ℕ), q = (q*s).minFac → p*r = q*s → (p = q ∧ r = s)) ∧
    (¬ (S ↔ T) →
      (A/2 < (p : ℝ) ∧ (p : ℝ) ≤ A) ∨
      (B/2 < (p : ℝ) ∧ (p : ℝ) < B) ∨
      (S ∧ ∃ q : ℕ, q.Prime ∧ q ∣ r ∧ p < q ∧ q < 2*p))) := by
  intro x r p A B hr hp hsf hx hx' _ha _hab X S T
  have hr' : (0:ℝ) < r := by positivity
  have lo : (p:ℝ) ≤ X := (le_div_iff₀ hr').mpr (by exact_mod_cast hx')
  have hi : X < 2*(p:ℝ) := (div_lt_iff₀ hr').mpr (by rw [mul_assoc]; exact_mod_cast hx)
  have hmin := Nat.minFac_prime (show p*r ≠ 1 from ne_of_gt (one_lt_mul_of_lt_of_le hp.one_lt hr.le))
  have hpr : (p*r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
  have tr (ht : T) : p = (p*r).minFac := by
    rcases hmin.dvd_mul.mp (Nat.minFac_dvd (p*r)) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hmin hp).mp h).symm
    · have hh := Nat.minFac_le_of_dvd hmin.two_le h
      exact False.elim ((not_lt_of_ge (show (r.minFac:ℝ) ≤ p by exact_mod_cast hh.trans hpr)) (lo.trans_lt ht.1))
  refine ⟨tr, ?_, ?_⟩
  · intro ht q s he eq
    have e : p = q := by rw [tr ht,eq,← he]
    subst q
    exact ⟨rfl, mul_left_cancel₀ hp.ne_zero eq⟩
  · intro hn
    by_cases hs : S
    · have nt : ¬ T := fun h => hn (iff_of_true hs h)
      by_cases ax : X ≤ A
      · exact Or.inl ⟨by linarith [hs.2.1], lo.trans ax⟩
      by_cases bx : B ≤ X
      · exact Or.inr (Or.inl ⟨by linarith,hs.2.2⟩)
      have hq := Nat.minFac_prime hr.ne'
      have qx : (r.minFac:ℝ) ≤ X := le_of_not_gt (fun h => nt ⟨h,lt_of_not_ge ax,lt_of_not_ge bx⟩)
      have pq : p ≤ r.minFac := hs.1.le.trans (Nat.minFac_le_of_dvd hq.two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd r) p))
      have ne : p ≠ r.minFac := by
        intro he
        have dv : p ∣ r := he.symm ▸ Nat.minFac_dvd r
        exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsf)) dv
      exact Or.inr (Or.inr ⟨hs,r.minFac,hq,Nat.minFac_dvd r,lt_of_le_of_ne pq ne,
        by exact_mod_cast qx.trans_lt hi⟩)
    · have ht : T := by by_contra h; exact hn (iff_of_false hs h)
      have pa : (p:ℝ) ≤ A := le_of_not_gt (fun h => hs ⟨tr ht,h.le,lo.trans_lt ht.2.2⟩)
      exact Or.inl ⟨by linarith [ht.2.1],pa⟩
