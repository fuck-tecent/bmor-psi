import Mathlib
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution

/-
Problem source: https://github.com/OurGoldbachProofs/anon-manuscript/blob/aeb26a6674b2d262d095a3f4cb25ee00309d50a7/16-beal-darmon-big-image-witt2-and-concrete-closures/paper/main.tex#L105
We use Preda Mihăilescu's theorem on consecutive perfect powers, via
Yao Xu's formalization following Yuri Bilu's exposition.
Source: https://github.com/cadamcat/catalan-lean4/tree/7088db731e4c3e30f865ab0cb6d7c7b361571249.
Goldbach community result:
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/be1dd5a8f0610dae2489bf9332189e8a5a9e8945/lean/Conjectures/Goldbach/Mihailescu2004CatalanConjectureUniqueSolution.lean
-/

theorem Conjectures.Goldbach.BealUnitAddend : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → 1 < x ∧ 1 < y) := by
  intro x y z a b c hx hy hz ha hb hc he
  have no_succ (u v m n : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hm : 3 ≤ m) (hn : 3 ≤ n) (eq : u ^ m + 1 = v ^ n) : False := by
    have hv2 : 2 ≤ v := by
      by_contra! h
      have h1 : v = 1 := by omega
      rw [h1, one_pow] at eq
      have hpos : 0 < u ^ m := pow_pos hu _
      omega
    have hu2 : 2 ≤ u := by
      by_contra! h
      have h1 : u = 1 := by omega
      rw [h1, one_pow] at eq
      have hs : (2 : ℕ)^2 ≤ v^n :=
        (Nat.pow_le_pow_left hv2 2).trans (Nat.pow_le_pow_right hv (show 2 ≤ n by omega))
      omega
    have e : (v : ℤ)^n - (u : ℤ)^m = 1 := by
      have h : (u : ℤ)^m + 1 = (v : ℤ)^n := by exact_mod_cast eq
      omega
    obtain ⟨_, _, hn2, _⟩ :=
      Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution
        v u n m hv2 hu2 (by omega) (by omega) e
    omega
  constructor
  · by_contra! h
    rw [show x = 1 by omega, one_pow, Nat.add_comm] at he
    exact no_succ y z b c hy hz hb hc he
  · by_contra! h
    rw [show y = 1 by omega, one_pow] at he
    exact no_succ x z a c hx hz ha hc he
