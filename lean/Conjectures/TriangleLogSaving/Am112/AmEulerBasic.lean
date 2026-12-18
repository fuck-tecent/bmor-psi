import Conjectures.TriangleLogSaving.Am112.AmSpec
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace PairBudget
open Finset
noncomputable section

def cutFactor (p : ℕ) : ℝ := 1 - 1/(p:ℝ)^2

theorem cut_pos {p : ℕ} (hp : 2 ≤ p) : 0 < cutFactor p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  unfold cutFactor
  have hs : 1 < (p:ℝ)^2 := by nlinarith
  exact sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)];nlinarith)

theorem cut_le_one (p : ℕ) : cutFactor p ≤ 1 := sub_le_self _ (by positivity)

theorem integer_cut_prod {y : ℕ} (hy : 1 ≤ y) :
    ∏ p ∈ Icc 2 y, cutFactor p = ((y:ℝ)+1)/(2*y) := by
  induction y with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n; norm_num
    · have h1 : 1 ≤ n := by omega
      have hb : Icc 2 (n+1)=insert (n+1) (Icc 2 n) := by
        ext k; simp only [mem_Icc,mem_insert];omega
      rw [hb, prod_insert (by simp), ih h1]
      unfold cutFactor
      have hnp : (0:ℝ) < n := by exact_mod_cast h1
      push_cast
      field_simp
      ring

theorem prime_cut_prod {y : ℕ} (hy : 1 ≤ y) :
    (1/2:ℝ) ≤ ∏ p ∈ y.primesLE, cutFactor p := by
  have hsub : y.primesLE ⊆ Icc 2 y := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le,Nat.le_of_mem_primesLE hp⟩
  have hmul : ∏ p ∈ Icc 2 y, cutFactor p ≤ ∏ p ∈ y.primesLE, cutFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp;exact (cut_pos (mem_Icc.mp hp).1).le
    · intro p hp _;exact cut_le_one p
  apply le_trans _ hmul
  rw [integer_cut_prod hy,le_div_iff₀]
  · ring_nf; norm_num
  · positivity

theorem corr_le : ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, corrMass y.primesLE ≤ C * mass y.primesLE := by
  refine ⟨4,by norm_num,fun y => ?_⟩
  by_cases hy : 1 ≤ y
  · let P := y.primesLE
    have hlocal (p : ℕ) (hp : p ∈ P) :
        (1 + wt p + 2/(p:ℝ)^2)*cutFactor p^2 ≤ 1+wt p := by
      let t := 1/(p:ℝ)
      have ht₀ : 0 ≤ t := by dsimp [t];positivity
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hp0 : (0:ℝ)<p := by linarith
      have ht₂ : t ≤ 1/2 := by dsimp [t];rw [div_le_iff₀ hp0];nlinarith
      have ht : t^2 ≤ 1 := by nlinarith
      have he : wt p = 2*t := by simp only [wt,t];ring
      have ht' : 2/(p:ℝ)^2=2*t^2 := by dsimp [t]; ring
      have he' : cutFactor p = 1-t^2 := by dsimp [cutFactor,t];ring
      rw [he,ht',he']
      have H₁ : (1+2*t+2*t^2)*(1-t^2)^2 ≤ (1+2*t)*(1+2*t^2)*(1-t^2)^2 := by
        have hx : 0 ≤ 4*t^3 := by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have H₂ : (1+2*t^2)*(1-t^2)^2 ≤ 1 := by
        have hh := mul_nonneg (sq_nonneg (t^2)) (show 0 ≤ 3-2*t^2 by linarith)
        nlinarith only [hh]
      calc
        _ ≤ _ := H₁
        _ = (1+2*t)*((1+2*t^2)*(1-t^2)^2) := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left H₂ (by positivity : 0 ≤ 1+2*t)
    have hB : corrMass P * (∏ p ∈ P, cutFactor p)^2 ≤ mass P := by
      unfold corrMass mass
      rw [← prod_pow, ← prod_mul_distrib]
      exact prod_le_prod₀ (by intro p hp; unfold wt; positivity) hlocal
    have hC := prime_cut_prod hy
    have hn : 0 ≤ corrMass P := by unfold corrMass wt; positivity
    have he : (1/4:ℝ) ≤ (∏ p ∈ P, cutFactor p)^2 := by
      have ht : (1/2:ℝ) ≤ ∏ p ∈ P, cutFactor p := hC
      nlinarith
    have hm := (mul_le_mul_of_nonneg_left he hn).trans hB
    change corrMass P ≤ 4*mass P
    linarith
  · have h : y=0 := by omega
    subst y
    simp [corrMass,mass,Nat.primesLE]

end
end PairBudget
