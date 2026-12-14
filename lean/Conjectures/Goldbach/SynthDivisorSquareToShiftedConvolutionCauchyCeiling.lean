import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthDivisorSquareToShiftedConvolutionCauchyCeiling : (letI := Classical.propDecidable;
∀ (X h : ℕ) (C_W : ℝ), 3 ≤ X → 1 ≤ h → h ≤ X → 0 < C_W → Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) ^ 2) ≤ C_W * (X : ℝ) * (Real.log (X : ℝ)) ^ 3 → Finset.sum (Finset.Icc 1 (X + h)) (fun m => ((Nat.divisors m).card : ℝ) ^ 2) ≤ C_W * ((X + h : ℕ) : ℝ) * (Real.log ((X + h : ℕ) : ℝ)) ^ 3 → Finset.sum (Finset.Icc 1 X) (fun n => ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + h)).card : ℝ)) ≤ 2 * C_W * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 3) := by

  classical
  intro X h C_W hX hh hhX hC h1 h2
  let A : ℕ → ℝ := fun n => ((Nat.divisors n).card : ℝ)
  let I := Finset.Icc 1 X
  let J := Finset.Icc 1 (X+h)
  let L := Real.log (2*(X:ℝ))
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hxh : (0:ℝ) < (X+h:ℕ) := by exact_mod_cast (by omega : 0 < X+h)
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hxh1 : (1:ℝ) ≤ (X+h:ℕ) := by exact_mod_cast (by omega : 1 ≤ X+h)
  have hxb : ((X+h:ℕ):ℝ) ≤ 2*(X:ℝ) := by
    push_cast
    have h' : (h:ℝ) ≤ X := by exact_mod_cast hhX
    linarith
  have hl0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hl1 : Real.log (X:ℝ) ≤ L := Real.log_le_log hx (by linarith)
  have hl2 : Real.log ((X+h:ℕ):ℝ) ≤ L := Real.log_le_log hxh hxb
  have hlog1 := pow_le_pow_left₀ (Real.log_nonneg hx1) hl1 3
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg hxh1) hl2 3
  have hShift : (∑ n ∈ I, A (n+h)^2) ≤ ∑ m ∈ J, A m^2 := by
    have hcast : I.image (fun n => n+h) ⊆ J := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hni := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      _ = ∑ m ∈ I.image (fun n => n+h), A m^2 := by
        symm
        apply Finset.sum_image
        intro x _ y _ hxy
        change x+h=y+h at hxy
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcast (by
        intro i _ _
        exact sq_nonneg _)
  have hb1 : C_W*(X:ℝ)*(Real.log (X:ℝ))^3 ≤ 2*C_W*(X:ℝ)*L^3 := by
    calc
      _ ≤ C_W*(X:ℝ)*L^3 := mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ C_W*(X:ℝ)*L^3 by positivity]
  have hb2 : C_W*((X+h:ℕ):ℝ)*(Real.log ((X+h:ℕ):ℝ))^3 ≤ 2*C_W*(X:ℝ)*L^3 := by
    calc
      _ ≤ C_W*((X+h:ℕ):ℝ)*L^3 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ C_W*(2*(X:ℝ))*L^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxb hC.le) (by positivity)
      _ = _ := by ring
  have hsum1 : (∑ n ∈ I, A n^2) ≤ 2*C_W*(X:ℝ)*L^3 := h1.trans hb1
  have hsum2 : (∑ n ∈ I, A (n+h)^2) ≤ 2*C_W*(X:ℝ)*L^3 := hShift.trans (h2.trans hb2)
  have hab : (∑ n ∈ I, 2*(A n*A (n+h))) ≤ ∑ n ∈ I, (A n^2+A (n+h)^2) := by
    exact Finset.sum_le_sum (fun n _ => by nlinarith only [sq_nonneg (A n-A (n+h))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hab
  change (∑ n ∈ I, A n*A (n+h)) ≤ 2*C_W*(X:ℝ)*L^3
  linarith only [hab, hsum1, hsum2]
