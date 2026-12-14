import Mathlib

theorem Conjectures.TwinPrimes.VaughanMobiusSampledMeanIdentity : (by
  classical
  exact
    ∀ N l u q r a : ℕ, 0<q → 0<r → r.Coprime q → a.Coprime q →
        let I := Finset.Ioc l (min u (N/r))
        let T := I.filter (fun m => m.Coprime q)
        let H := I.filter (fun m => (m*r) % q=a % q)
        let z := (∑ m ∈ T, (ArithmeticFunction.moebius m : ℝ))/(T.card : ℝ)
        (∑ m ∈ I, (ArithmeticFunction.moebius m : ℝ)*
            ((if (m*r) % q=a % q then (1 : ℝ) else 0)-(if (m*r).Coprime q then (1 : ℝ)/q.totient else 0))) =
          (∑ m ∈ H, ((ArithmeticFunction.moebius m : ℝ)-z)) + z*((H.card : ℝ)-(T.card : ℝ)/q.totient)) := by
  classical
  intro N l u q r a hq hr hrq haq I T H z
  have hcop : ∀ m : ℕ, (m * r).Coprime q ↔ m.Coprime q := by
    intro m
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.1, fun h => ⟨h, hrq⟩⟩
  have hL : (∑ m ∈ I, (ArithmeticFunction.moebius m : ℝ) *
      ((if (m * r) % q = a % q then (1 : ℝ) else 0) -
        (if (m * r).Coprime q then (1 : ℝ) / q.totient else 0))) =
      (∑ m ∈ H, (ArithmeticFunction.moebius m : ℝ)) -
        (1 / (q.totient : ℝ)) * ∑ m ∈ T, (ArithmeticFunction.moebius m : ℝ) := by
    simp only [H, T, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : (m * r) % q = a % q <;> by_cases h2 : m.Coprime q
    · simp only [if_pos h1, if_pos ((hcop m).mpr h2), if_pos h2]
      ring
    · simp only [if_pos h1, if_neg (fun h => h2 ((hcop m).mp h)), if_neg h2]
      ring
    · simp only [if_neg h1, if_pos ((hcop m).mpr h2), if_pos h2]
      ring
    · simp only [if_neg h1, if_neg (fun h => h2 ((hcop m).mp h)), if_neg h2]
      ring
  have hT : (∑ m ∈ T, (ArithmeticFunction.moebius m : ℝ)) = z * (T.card : ℝ) := by
    by_cases h0 : T.card = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp h0
      rw [hTe]
      simp
    · have hne : (T.card : ℝ) ≠ 0 := by exact_mod_cast h0
      simp only [z]
      rw [div_mul_cancel₀ _ hne]
  rw [hL, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT]
  ring
