import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem Conjectures.TriangleLogSaving.Y061 : (∀ (X : ℕ) (hX : 2 ≤ X),
  let k : ℕ := ⌈Real.log (X : ℝ)⌉₊
  let norm2k : (Fin X → ℝ) → ℝ := fun f =>
    Real.rpow ((1 / (X : ℝ)) * ∑ i : Fin X, |f i| ^ (2 * k)) (1 / (2 * (k : ℝ)))
  (∀ (f : Fin X → ℝ) (i : Fin X),
    |f i| ≤ Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) * norm2k f) ∧
  Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) ≤ Real.sqrt (Real.exp 1) ∧
  (let δ0 : Fin X → ℝ := fun i => if i.1 = 0 then 1 else 0;
    |δ0 ⟨0, by omega⟩| = Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) * norm2k δ0)) := by
  intro X hX k norm2k
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXp : 0 < (X : ℝ) := lt_trans zero_lt_one hX1
  have hk : 0 < k := Nat.ceil_pos.mpr (Real.log_pos hX1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 2 * k ≠ 0 := by omega
  -- Absorb the normalization into the factor outside the root.
  have cancel (f : Fin X → ℝ) :
      Real.rpow (X : ℝ) (1 / (2 * (k : ℝ))) * norm2k f =
        (∑ i : Fin X, |f i| ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) := by
    dsimp only [norm2k, Real.rpow_eq_pow]
    rw [← Real.mul_rpow hXp.le (by positivity), ← mul_assoc,
      one_div, mul_inv_cancel₀ hXp.ne', one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro f i
    rw [cancel]
    have hsum : |f i| ^ (2 * k) ≤ ∑ j : Fin X, |f j| ^ (2 * k) :=
      Finset.single_le_sum (f := fun j : Fin X => |f j| ^ (2 * k))
        (fun j _ => pow_nonneg (abs_nonneg (f j)) _) (Finset.mem_univ i)
    calc
      |f i| = (|f i| ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) := by
        simpa [one_div] using (Real.pow_rpow_inv_natCast (abs_nonneg (f i)) hp).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hsum (by positivity)
  · have hlog : Real.log (X : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hXp, Real.sqrt_eq_rpow,
      ← Real.exp_mul, Real.exp_le_exp, ← mul_div_assoc, mul_one, one_mul,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro δ0
    let z : Fin X := ⟨0, by omega⟩
    have hz : δ0 z = 1 := by simp [δ0, z]
    change |δ0 z| = _
    rw [cancel, Finset.sum_eq_single z, hz, abs_one, one_pow, Real.one_rpow]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [δ0, hne, hp]
    · simp
