import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser

namespace Dyadic2k.RI
noncomputable section

open Finset Filter

private theorem rosserGridModulus_le {N : ℕ} (hN : 0 < N) (r : ℕ) :
    rosserGridModulus N r ≤ (6 * (r + 4)) ^ 3 * N ^ 3 := by
  let R := r + 4
  let X := R * N
  have hRX : R ≤ X := Nat.le_mul_of_pos_right _ hN
  have hNX : N ≤ X := Nat.le_mul_of_pos_left _ (by dsimp only [R]; omega)
  have hX : 1 ≤ X := by omega
  have hU : rosserGridScale N r ≤ 2 * X := by
    change R * (N + 1) ≤ 2 * X
    rw [Nat.mul_add_one]
    change X + R ≤ 2 * X
    omega
  have huN := Nat.mul_le_mul hU hNX
  have hx2 : X ≤ X ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hX
  have hmid : 3 * (rosserGridScale N r * N + 1) + 2 * N + 1 ≤ 12 * X ^ 2 := by
    nlinarith only [huN, hNX, hx2, hX]
  have hq := Nat.mul_le_mul hRX hmid
  have hx3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  change R * (3 * (rosserGridScale N r * N + 1) + 2 * N + 1) + 2 ≤ (6 * R) ^ 3 * N ^ 3
  rw [show (6 * R) ^ 3 * N ^ 3 = 216 * X ^ 3 by dsimp only [X]; ring]
  nlinarith only [hq, hx3]

theorem rosserExpansionCost_dyadic (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    rosserExpansionCost (2 ^ k) r ≤ C * (1 + (k : ℝ)) ^ ((r + 1) ^ 2) := by
  let M : ℝ := ((6 * (r + 4) : ℕ) : ℝ) ^ 3
  let A := 3 + 2 * Real.log M + 6 * Real.log 2
  have hM : 1 ≤ M := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ (6 * (r + 4) : ℕ) by omega)
  have hlogM := Real.log_nonneg hM
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  let m := Fintype.card (RosserRow r)
  refine ⟨4 * A ^ m, by positivity, ?_⟩
  intro k
  have hgrid : (rosserGridModulus (2 ^ k) r : ℝ) ≤ M * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    dsimp [M]
    exact_mod_cast rosserGridModulus_le (N := 2 ^ k) (by positivity) r
  have hq : (0 : ℝ) < rosserGridModulus (2 ^ k) r := by exact_mod_cast NeZero.pos _
  have hl := Real.log_le_log hq hgrid
  rw [Real.log_mul (zero_lt_one.trans_le hM).ne' (by positivity), Real.log_pow (((2 ^ k : ℕ) : ℝ)) 3,
    Nat.cast_pow] at hl
  change Real.log (rosserGridModulus (2 ^ k) r : ℝ) ≤ Real.log M + 3 * Real.log ((2 : ℝ) ^ k) at hl
  rw [Real.log_pow (2 : ℝ) k] at hl
  have hlog : 3 + 2 * Real.log (rosserGridModulus (2 ^ k) r : ℝ) ≤ A * (1 + (k : ℝ)) := by
    dsimp [A]
    nlinarith only [hl, hlogM, hlog2, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg hlogM (Nat.cast_nonneg (α := ℝ) k)]
  have hnon : 0 ≤ 3 + 2 * Real.log (rosserGridModulus (2 ^ k) r : ℝ) := by
    linarith only [Real.log_natCast_nonneg (rosserGridModulus (2 ^ k) r)]
  have hcard : r + m = (r + 1) ^ 2 := by
    dsimp [m, RosserRow]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    ring
  unfold rosserExpansionCost
  rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ)), Nat.cast_add, Nat.cast_one, add_comm (k : ℝ) 1]
  change _ ≤ 4 * A ^ m * (1 + (k : ℝ)) ^ ((r + 1) ^ 2)
  calc
    _ ≤ (1 + (k : ℝ)) ^ r * (4 * (A * (1 + (k : ℝ))) ^ m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hlog _) (by norm_num)) (by positivity)
    _ = _ := by rw [← hcard, mul_pow, pow_add]; ring

theorem rosserWholeCost_dyadic (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val) ≤
      C * (1 + (k : ℝ)) ^ ((R + 1) ^ 2) := by
  classical
  choose C hC hbound using rosserExpansionCost_dyadic
  refine ⟨∑ r : Fin (R + 1), C r.val, sum_nonneg (fun _ _ => hC _), ?_⟩
  intro k
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  exact (hbound r.val k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ 1 + (k : ℝ))
      (Nat.pow_le_pow_left (by have := r.isLt; omega) 2)) (hC _))

end
end Dyadic2k.RI
