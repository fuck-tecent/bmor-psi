import Mathlib.Data.Nat.Choose.Central
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB51SatoTateCatalanMomentRecurrenceAndRatio : (letI := Classical.propDecidable;
∀ (k : ℕ),
  let m : ℕ → ℝ := fun n => ((Nat.choose (2 * n) n : ℝ) / (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ n))
  let u : ℕ → ℝ := fun n => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)
  m (k + 1) = (((2 * k + 1 : ℕ) : ℝ) / (2 * ((k + 2 : ℕ) : ℝ))) * m k ∧
  0 < m (k + 1) ∧ m (k + 1) < m k ∧
  (1 ≤ k → m k < u k)) := by
  classical
  intro k m u
  have hrec (j : ℕ) : m (j + 1) =
      (((2 * j + 1 : ℕ) : ℝ) / (2 * ((j + 2 : ℕ) : ℝ))) * m j := by
    have hnat := Nat.succ_mul_centralBinom_succ j
    simp only [Nat.centralBinom_eq_two_mul_choose] at hnat
    have hreal : (((j + 1 : ℕ) : ℝ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ)) =
        (2 * ((2 * j + 1 : ℕ) : ℝ)) * (Nat.choose (2 * j) j : ℝ) := by exact_mod_cast hnat
    have hchoose : (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) =
        ((2 * ((2 * j + 1 : ℕ) : ℝ)) * (Nat.choose (2 * j) j : ℝ)) /
          ((j + 1 : ℕ) : ℝ) :=
      (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
    dsimp only [m]
    rw [hchoose, pow_succ, show j + 1 + 1 = j + 2 by omega]
    field_simp
    ring
  have hpos (j : ℕ) : 0 < m j := by
    apply div_pos
    · exact_mod_cast Nat.choose_pos (show j ≤ 2 * j by omega)
    · positivity
  have hratio (j : ℕ) : (((2 * j + 1 : ℕ) : ℝ) / (2 * ((j + 2 : ℕ) : ℝ))) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    push_cast
    linarith
  have hbound (j : ℕ) : m (j + 1) < u (j + 1) := by
    induction j with
    | zero => norm_num [m, u, Nat.choose]
    | succ j ih =>
      rw [hrec (j + 1)]
      calc
        _ < (((2 * (j + 1) + 1 : ℕ) : ℝ) / (2 * ((j + 1 + 2 : ℕ) : ℝ))) *
            u (j + 1) := mul_lt_mul_of_pos_left ih (by positivity)
        _ = 1 / (2 * ((j + 1 + 2 : ℕ) : ℝ)) := by
          dsimp only [u]
          field_simp
        _ < u (j + 1 + 1) := by
          dsimp only [u]
          apply one_div_lt_one_div_of_lt (by positivity)
          push_cast
          linarith
  refine ⟨hrec k, hpos (k + 1), ?_, ?_⟩
  · rw [hrec k]
    simpa using mul_lt_mul_of_pos_right (hratio k) (hpos k)
  · intro hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hbound j
