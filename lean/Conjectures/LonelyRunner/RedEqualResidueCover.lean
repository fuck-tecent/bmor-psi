import Mathlib

/-!
We center the phases in the m intervals of length 1/m. The same argument
works for every positive N and m with N < 2m. The integer relation follows
after expanding each fractional part and using the linear relation on speeds.
-/

namespace RedEqualPhase

theorem near_integer {y δ : ℝ} (k : ℤ) (h₁ : y - k < δ) (h₂ : (k:ℝ) - y < δ) :
    min (Int.fract y) (1 - Int.fract y) < δ := by
  unfold Int.fract
  rcases le_or_gt k ⌊y⌋ with h|h
  · have hx : (k : ℝ) ≤ ⌊y⌋ := by exact_mod_cast h
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have hx : (⌊y⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (show ⌊y⌋ + 1 ≤ k by omega)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

end RedEqualPhase

theorem Conjectures.LonelyRunner.RedEqualResidueCover : (by
  classical
  exact
    let dist := fun x : ℝ => min (Int.fract x) (1-Int.fract x)
    ∀ N : ℕ, 20 ≤ N →
      let m := N-1-2*N/5

      (∃ θ : Fin m → ℝ, ∀ x : ℝ, ∃ i, dist (θ i+x) < 1/(N : ℝ)) ∧
      (∀ v : Fin m → ℕ, ∀ a : Fin m → ℤ, (∑ i, a i*(v i : ℤ))=0 →
        ∀ t : ℝ, ∃ z : ℤ, (∑ i, (a i : ℝ)*Int.fract ((v i : ℝ)*t)) = z)) := by
  dsimp only
  intro N hN
  let m := N-1-2*N/5
  have hmp : 0 < m := by unfold m; omega
  have hb : N < 2*m := by unfold m; omega
  have hm : (0:ℝ) < m := by exact_mod_cast hmp
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  constructor
  · change ∃ θ : Fin m → ℝ, ∀ x : ℝ, ∃ i,
      min (Int.fract (θ i+x)) (1-Int.fract (θ i+x)) < 1/(N : ℝ)
    refine ⟨fun i => -((i.val:ℝ)+1/2) / m, fun x => ?_⟩
    let z := (m:ℝ) * Int.fract x
    have hz : 0 ≤ z := mul_nonneg hm.le (Int.fract_nonneg _)
    have hlt : z < m := by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hm
    have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz
    have hf' : ⌊z⌋ < (m:ℤ) := by
      exact_mod_cast (Int.floor_le z).trans_lt hlt
    let i : Fin m := ⟨⌊z⌋.toNat, by omega⟩
    have hi : (i.val:ℝ) = (⌊z⌋:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hf
    have h1 : (i.val:ℝ) ≤ z := by rw [hi]; exact Int.floor_le z
    have h2 : z < (i.val:ℝ)+1 := by rw [hi]; exact Int.lt_floor_add_one z
    have hn' : (N:ℝ) < 2*m := by exact_mod_cast hb
    have h3 : (1:ℝ)/2 < m * (1/(N:ℝ)) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hn]
      linarith
    have h4 : ((-((i.val:ℝ)+1/2) / m) * (m:ℝ)) = -((i.val:ℝ)+1/2) :=
      div_mul_cancel₀ _ hm.ne'
    unfold z Int.fract at h1 h2
    refine ⟨i, RedEqualPhase.near_integer ⌊x⌋ ?_ ?_⟩
    · apply (mul_lt_mul_iff_left₀ hm).mp
      linarith only [h1,h2,h3,h4]
    · apply (mul_lt_mul_iff_left₀ hm).mp
      linarith only [h1,h2,h3,h4]
  · intro v a h t
    refine ⟨-(∑ i, a i * ⌊(v i : ℝ)*t⌋), ?_⟩
    have ha : (∑ i, (a i:ℝ) * (v i:ℝ)) = 0 := by exact_mod_cast h
    unfold Int.fract
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, ha,
      zero_mul, zero_sub, Int.cast_neg, Int.cast_sum, Int.cast_mul]
