import Mathlib
open scoped BigOperators
namespace DavenportFourthPowersLower
private theorem fourth_residue (x : ℕ) : (x ^ 4) % 16 = x % 2 := by
  have hx : x % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (show 2 ∣ 16 by decide)]
  generalize x % 16 = r at *
  interval_cases r <;> decide

private theorem sum_residue (x : Fin 15 → ℕ) :
    (∑ i, (x i)^4) % 16 = ∑ i, x i % 2 := by
  have hle : (∑ i, x i % 2) ≤ 15 := by
    calc
      _ ≤ ∑ _ : Fin 15, (1 : ℕ) := Finset.sum_le_sum (by
        intro i _
        have := Nat.mod_lt (x i) (show 0 < 2 by decide)
        omega)
      _ = 15 := by simp
  rw [Finset.sum_nat_mod]
  simp_rw [fourth_residue]
  exact Nat.mod_eq_of_lt (by omega)

private theorem no_sum (k : ℕ) (x : Fin 15 → ℕ)
    (hx : (∑ i, (x i)^4) = 16^k * 31) : False := by
  induction k generalizing x with
  | zero =>
    have h31 : (∑ i, (x i)^4) = 31 := by simpa using hx
    have hr := sum_residue x
    rw [h31] at hr
    norm_num at hr
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 15)), x i % 2 ≤ 1 := by
      intro i _
      have := Nat.mod_lt (x i) (show 0 < 2 by decide)
      omega
    have hsum : (∑ i, x i % 2) = ∑ _ : Fin 15, (1 : ℕ) := by
      simpa using hr.symm
    have h1 : ∀ i, x i = 1 := by
      intro i
      have hodd : x i % 2 = 1 :=
        (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
      have hi := Finset.single_le_sum (f := fun j : Fin 15 => (x j)^4)
        (fun j _ => Nat.zero_le ((x j)^4)) (Finset.mem_univ i)
      rw [h31] at hi
      have hlt : x i < 3 := by
        by_contra! hge
        have hp := Nat.pow_le_pow_left hge 4
        norm_num at hp
        omega
      omega
    simp [h1] at h31
  | succ k ih =>
    have hstep : (16 : ℕ)^(k+1)*31 = 16*(16^k*31) := by rw [pow_succ]; ring
    rw [hstep] at hx
    have hr := sum_residue x
    rw [hx, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)] at hr
    have h2 : ∀ i, 2 ∣ x i := by
      intro i
      exact Nat.dvd_of_mod_eq_zero
        (Finset.sum_eq_zero_iff.mp hr.symm i (Finset.mem_univ i))
    choose y hy using h2
    have hxs : (∑ i, (x i)^4) = 16 * ∑ i, (y i)^4 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hy i]
      ring
    rw [hxs] at hx
    exact ih y (by omega)

theorem davenport_fourth_power_lower :
    ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
      ¬∃ xs : Fin 15 → ℕ, Finset.sum Finset.univ (fun i : Fin 15 => xs i ^ 4) = N := by
  intro N0
  have hb (k : ℕ) : k + 1 ≤ (16 : ℕ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  refine ⟨16^N0*31, ?_, ?_⟩
  · have := hb N0
    omega
  · rintro ⟨x, hx⟩
    exact no_sum N0 x hx
end DavenportFourthPowersLower

