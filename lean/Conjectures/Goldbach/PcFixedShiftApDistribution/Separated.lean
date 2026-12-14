import Conjectures.Goldbach.PcFixedShiftApDistribution.Cells

noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b H : ℕ} {m : ℕ → ℕ}

theorem separated (hb : 100 ≤ b) (hm : Valid b m H)
    (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (b:ℝ)^H * |x i - x j|) :
    ∑ j ∈ s, A b m H (x j) ≤ ((b:ℝ)^(12/25:ℝ))^H := by
  have hbp : (0:ℝ) < b := by positivity
  induction H generalizing m s x with
  | zero =>
    have hcard : s.card ≤ 1 := by
      rw [card_le_one_iff]
      intro i j hi hj
      by_contra hn
      have he := hsep i hi j hj hn
      rw [pow_zero,one_mul] at he
      exact not_lt_of_ge he (abs_lt.mpr ⟨by linarith [hx i hi,hx j hj],
        by linarith [hx i hi,hx j hj]⟩)
    simpa [A] using (show (s.card:ℝ) ≤ 1 by exact_mod_cast hcard)
  | succ H ih =>
    let bin := fun j => ⌊(b:ℝ)*x j⌋₊
    have hmem (j : ℕ) (hj : j ∈ s) : bin j ∈ range b := by
      obtain ⟨h1,h2⟩ := hx j hj
      exact mem_range.mpr ((Nat.floor_lt (by positivity)).mpr (by nlinarith))
    have hbi (i : ℕ) (j : ℕ) (hj : j ∈ s) (he : bin j = i) :
        (i:ℝ) ≤ b*x j ∧ (b:ℝ)*x j < i+1 := by
      rw [← he]
      exact ⟨Nat.floor_le (mul_nonneg hbp.le (hx j hj).1),Nat.lt_floor_add_one _⟩
    have hrow (i : ℕ) (_hi : i ∈ range b) :
        ∑ j ∈ s.filter (fun j => bin j = i), A b m (H+1) (x j) ≤
          cap b i * ((b:ℝ)^(12/25:ℝ))^H := by
      let t := s.filter (fun j => bin j = i)
      let y := fun j => (b:ℝ)*x j-i
      have hy (j : ℕ) (hj : j ∈ t) : 0 ≤ y j ∧ y j < 1 := by
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
        dsimp [y]
        obtain ⟨hh,hk⟩ := hbi i j h₁ h₂
        constructor <;> linarith
      have hs (j : ℕ) (hj : j ∈ t) (l : ℕ) (hl : l ∈ t) (hjl : j ≠ l) :
          1 ≤ (b:ℝ)^H * |y j-y l| := by
        have h := hsep j (mem_filter.mp hj).1 l (mem_filter.mp hl).1 hjl
        dsimp [y]
        rwa [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hbp,
          ← mul_assoc,← pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (valid_one hm) t y hy hs) (cap_nn b i))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      obtain ⟨hl,hu⟩ := hbi i j h₁ h₂
      have he : (b:ℝ)*x j = y j + (↑(i:ℤ):ℝ) := by simp [y]
      rw [A_succ,he,A_per]
      exact mul_le_mul_of_nonneg_right
        (cap_le (hm 0 (by omega)) (hx j h₁).1 (hx j h₁).2 hl hu) (A_nn _ _ _ _)
    rw [← sum_fiberwise_of_maps_to hmem]
    refine (sum_le_sum hrow).trans ?_
    rw [← sum_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right (sum_cap hb) (by positivity)

end PCDist
