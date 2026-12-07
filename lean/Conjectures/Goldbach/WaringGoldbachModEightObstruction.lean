import Mathlib

theorem Conjectures.Goldbach.WaringGoldbachModEightObstruction : (by
    classical
    exact ∀ (n s : ℕ) (f : Fin s → ℕ), (∀ i, (f i).Prime ∧ Odd (f i)) →
      n = ∑ i : Fin s, (f i) ^ 2 → n % 8 = 0 → s % 8 = 0) := by
  intro n s f h hn hn0
  have hsq : ∀ i : Fin s, (f i) ^ 2 ≡ 1 [MOD 8] := by
    intro i
    obtain ⟨hp, ho⟩ := h i
    obtain ⟨k, hk⟩ := ho
    have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    obtain ⟨m, hm⟩ := h2
    have h3 : (f i) ^ 2 = 8 * m + 1 := by
      rw [hk]
      calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        _ = 4 * (2 * m) + 1 := by rw [hm]
        _ = 8 * m + 1 := by ring
    change (f i) ^ 2 % 8 = 1 % 8
    rw [h3]
    omega
  have hsum : (∑ i : Fin s, (f i) ^ 2) ≡ (∑ i : Fin s, 1) [MOD 8] :=
    Nat.ModEq.sum (s := Finset.univ) (f := fun i : Fin s => (f i) ^ 2) (g := fun _ => 1)
      (fun i _ => hsq i)
  have hmod : (∑ i : Fin s, (f i) ^ 2) % 8 = s % 8 := by
    simpa [Nat.ModEq] using hsum
  subst n
  omega
