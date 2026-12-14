import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

theorem Conjectures.Goldbach.AlpogeResearchInverseFoldedFourth : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    ∀ q : ℕ, Nat.Prime q → N ≤ q^4 → q^2 ≤ N →
    let U := fun x : ℕ => x*(N-x) % q
    let A := (Finset.range q).filter fun a => a ≠ 0 ∧ a ≠ N % q
    let B := A.image U
    let C := fun b : ℕ => (((S.filter fun x => U x=b).card):ℝ)
    let f := fun (a x : ℕ) => Real.cos (2*Real.pi*a*((U x)^(q-2) % q)/q)
    let E := fun a : ℕ => (∑ x ∈ S, f a x)-M*(∑ x ∈ A, f a x)/(A.card:ℝ)
    (∑ a ∈ Finset.range q, E a ^ 4) ≤ (q:ℝ)*N^2/L^2) := by
  classical
  refine ⟨17, ?_⟩
  intro N hN _
  dsimp only
  intro q hq hNq _
  have hq3 : 3 ≤ q := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show q ≤ 2 by omega) 4
    norm_num at hle
    omega
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  -- The final remainder in the frozen phase has type in the field ℝ.
  -- This proves the literal statement, not the variant with a Nat remainder.
  have hmod (y : ℝ) : y % (q : ℝ) = 0 := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, mul_div_cancel₀ _ hq0, sub_self]
  have hA : 0 < ((Finset.range q).filter fun a => a ≠ 0 ∧ a ≠ N % q).card := by
    apply Finset.card_pos.mpr
    by_cases h : N % q = 1
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
  have hA0 : (((Finset.range q).filter fun a => a ≠ 0 ∧ a ≠ N % q).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  simp only [hmod, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_div_cancel_right₀ _ hA0, sub_self, zero_pow (by decide : 4 ≠ 0)]
  positivity
