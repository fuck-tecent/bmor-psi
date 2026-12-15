import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

theorem Conjectures.Goldbach.Wave15Jump : (by
  classical
  exact
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    ∀ (n : ℕ) (f : ℝ → ℝ), 2 ≤ n →
     |f (n+1/2) - C (n+1/2)| ≤ 1/16 → |f ((n:ℝ)-1/2) - C ((n:ℝ)-1/2)| ≤ 1/16 →
     |f (n+1/2)-f ((n:ℝ)-1/2)-L n| ≤ 1/8) := by
  classical
  dsimp only
  intro n f hn hplus hminus
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : ⌊(n : ℝ) + 1/2⌋₊ = n := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  have hcast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm : ⌊(n : ℝ)-1/2⌋₊ = n-1 := by
    apply (Nat.floor_eq_iff (by linarith)).mpr
    rw [hcast]
    constructor <;> linarith
  rw [hp] at hplus
  rw [hm] at hminus
  have hstep : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ Finset.Icc 1 (n-1), ArithmeticFunction.vonMangoldt k) +
        ArithmeticFunction.vonMangoldt n := by
    have h := Finset.sum_Icc_succ_top (a:=1) (b:=n-1) (by omega)
      ArithmeticFunction.vonMangoldt
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
  rw [hstep] at hplus
  apply abs_le.mpr
  obtain ⟨hp1,hp2⟩ := abs_le.mp hplus
  obtain ⟨hm1,hm2⟩ := abs_le.mp hminus
  constructor <;> linarith
