import Mathlib

theorem Conjectures.Goldbach.TgfqtProgression : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    ∀ (j : ℕ) (C : Polynomial K), j ≤ n → M j C → Set.BijOn (fun b => h+C*b) {b | M (n-j) b} {f | M n f ∧ C ∣ f-h}) := by
  intro K _ _ q M n h _ hh j C hj hC
  obtain ⟨mc, dc⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · rintro b ⟨mb, db⟩
    have d : (C * b).natDegree = n := by
      rw [Polynomial.natDegree_mul mc.ne_zero mb.ne_zero, dc, db, Nat.add_sub_of_le hj]
    have lt : h.natDegree < (C * b).natDegree := d.symm ▸ hh
    refine ⟨⟨(mc.mul mb).add_of_right (Polynomial.degree_lt_degree lt),
      (Polynomial.natDegree_add_eq_right_of_natDegree_lt lt).trans d⟩, b, ?_⟩
    exact add_sub_cancel_left h (C * b)
  · intro b _ b' _ he
    exact mul_left_cancel₀ mc.ne_zero (add_left_cancel he)
  · rintro f ⟨⟨mf, df⟩, b, he⟩
    have lt : h.natDegree < f.natDegree := df.symm ▸ hh
    have mp := mf.sub_of_left (Polynomial.degree_lt_degree lt)
    rw [he] at mp
    have mb := mc.of_mul_monic_left mp
    refine ⟨b, ⟨mb, ?_⟩, ?_⟩
    · have d := (Polynomial.natDegree_sub_eq_left_of_natDegree_lt lt).trans df
      rw [he, Polynomial.natDegree_mul mc.ne_zero mb.ne_zero, dc] at d
      omega
    · change h + C * b = f
      rw [← he, add_sub_cancel]
