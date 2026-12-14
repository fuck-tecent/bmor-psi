import Mathlib

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AgocHighdegZzetaSixteenRamifiedTwoParityLock : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
    let π₂ : Polynomial ℤ ⧸ I := Ideal.Quotient.mk I (1 - Polynomial.X)
    let mk16 : (Fin 8 → ℤ) → Polynomial ℤ ⧸ I := fun a =>
      Ideal.Quotient.mk I (∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))
    (∀ a : (Fin 8 → ℤ), (π₂ ∣ mk16 a ↔ Even (∑ k : Fin 8, a k))) ∧
    (∀ a : Fin 8 → ℤ, Prime (mk16 a) → ¬ (π₂ ∣ mk16 a) → Odd (∑ k : Fin 8, a k)) ∧
    (∀ a : Fin 8 → ℤ,
      (∃ b c : Fin 8 → ℤ,
        Prime (mk16 b) ∧ ¬ (π₂ ∣ mk16 b) ∧
        Prime (mk16 c) ∧ ¬ (π₂ ∣ mk16 c) ∧ mk16 b + mk16 c = mk16 a) →
      Even (∑ k : Fin 8, a k))) := by
  classical
  let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 8 + 1}
  let q := Ideal.Quotient.mk I
  let P (a : Fin 8 → ℤ) := ∑ k : Fin 8, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)
  have ev (a : Fin 8 → ℤ) : (P a).eval 1 = ∑ k, a k := by
    simp [P, Polynomial.eval_finsetSum]
  have crit (p : Polynomial ℤ) : q (1 - Polynomial.X) ∣ q p ↔ Even (p.eval 1) := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change q p = q (1 - Polynomial.X) * q r at hy
      rw [← map_mul] at hy
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
      have h := congrArg (Polynomial.eval (1 : ℤ)) hs
      simp at h
      exact ⟨s.eval 1, by omega⟩
    · rintro ⟨n, hn⟩
      have hd : Polynomial.X - Polynomial.C (1 : ℤ) ∣
          p - (Polynomial.X ^ 8 + 1) * Polynomial.C n := by
        apply Polynomial.dvd_iff_isRoot.mpr
        simp [Polynomial.IsRoot, hn, two_mul]
      obtain ⟨r, hr⟩ := hd
      refine ⟨q (-r), ?_⟩
      rw [← map_mul]
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      refine ⟨Polynomial.C n, ?_⟩
      rw [Polynomial.C_1] at hr
      linear_combination hr
  have lock (a : Fin 8 → ℤ) : q (1 - Polynomial.X) ∣ q (P a) ↔ Even (∑ k, a k) := by
    rw [crit, ev]
  have oddSum (a : Fin 8 → ℤ) (h : ¬ q (1 - Polynomial.X) ∣ q (P a)) :
      Odd (∑ k, a k) := Int.not_even_iff_odd.mp (mt (lock a).mpr h)
  refine ⟨lock, fun a _ => oddSum a, ?_⟩
  rintro a ⟨b, c, _, hb, _, hc, he⟩
  apply (lock a).mp
  change q (P b) + q (P c) = q (P a) at he
  rw [← he, ← map_add, crit, Polynomial.eval_add, ev, ev]
  exact (oddSum b hb).add_odd (oddSum c hc)
