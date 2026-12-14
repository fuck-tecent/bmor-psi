import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

/-- A reduced child of `N₁ = ⟨1⟩ ⊥ [2,1;1,4]`. -/
def childMatrix (b c k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(1 : ℤ), 0, 0, 0;
     0, 2, 1, b;
     0, 1, 4, c;
     0, b, c, k]

theorem evalQ_childMatrix (b c k : ℤ) (v : Fin 4 → ℤ) :
    evalQ (childMatrix b c k) v =
      v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 1 * v 2 + 4 * v 2 ^ 2 +
        2 * b * v 1 * v 3 + 2 * c * v 2 * v 3 + k * v 3 ^ 2 := by
  simp [childMatrix, evalQ, Fin.sum_univ_four]
  ring

theorem universal_F0_1 : IsUniversal (childMatrix 0 0 1) := by
  have h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,14]
      (childMatrix 0 0 1) :=
    ⟨!![-1,0,0,0;0,0,0,-1;0,-1,0,0;0,-1,2,0], by decide⟩
  exact h.isUniversal n1Target_D112c14

theorem universal_F0_2 : IsUniversal (childMatrix 0 0 2) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,4]
      (childMatrix 0 0 2) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1;0,-1,1,0], by decide⟩
  exact h.isUniversal n1Target_XA122k4

theorem universal_F0_4 : IsUniversal (childMatrix 0 0 4) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,14]
      (childMatrix 0 0 4) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1;0,-1,2,0], by decide⟩
  exact h.isUniversal n1Target_D124c14

theorem universal_F1_1 : IsUniversal (childMatrix 1 0 1) := by
  have h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,3]
      (childMatrix 1 0 1) :=
    ⟨!![-1,0,0,0;0,-1,0,1;0,0,0,-1;0,-1,1,1], by decide⟩
  exact h.isUniversal n1Target_D111c3

theorem universal_F1_2 : IsUniversal (childMatrix 1 0 2) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,6]
      (childMatrix 1 0 2) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,-1,1,1;0,-1,0,2], by decide⟩
  exact h.isUniversal n1Target_P02k6

theorem universal_F1_5 : IsUniversal (childMatrix 1 0 5) := by
  have h : EmbedsGram !![1,0,0,0;0,2,1,1;0,1,5,1;0,1,1,4]
      (childMatrix 1 0 5) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,-1,0,1;0,0,-1,0], by decide⟩
  exact h.isUniversal n1Target_CN3k4

theorem universal_F2_1 : IsUniversal (childMatrix 0 1 1) := by
  have h : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,10]
      (childMatrix 0 1 1) :=
    ⟨!![-1,0,0,0;0,0,0,-1;0,-1,0,0;0,-1,2,-2], by decide⟩
  exact h.isUniversal n1Target_D112c10

theorem universal_F2_3 : IsUniversal (childMatrix 0 1 3) := by
  have h : EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,3]
      (childMatrix 0 1 3) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,-1,1,-1;0,0,0,-1], by decide⟩
  exact h.isUniversal n1Target_CN2k3

theorem universal_F2_4 : IsUniversal (childMatrix 0 1 4) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,14]
      (childMatrix 0 1 4) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1;0,-1,2,-1], by decide⟩
  exact h.isUniversal n1Target_P02k14

theorem universal_F3_2 : IsUniversal (childMatrix 0 2 2) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,6]
      (childMatrix 0 2 2) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1;0,-1,2,-2], by decide⟩
  exact h.isUniversal n1Target_D122c6

theorem universal_F3_4 : IsUniversal (childMatrix 0 2 4) := by
  have h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,10]
      (childMatrix 0 2 4) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1;0,-1,2,-1], by decide⟩
  exact h.isUniversal n1Target_D124c10

theorem universal_F3_5 : IsUniversal (childMatrix 0 2 5) := by
  have h : EmbedsGram !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,4]
      (childMatrix 0 2 5) :=
    ⟨!![-1,0,0,0;0,-1,0,0;0,-1,1,-1;0,-1,1,0], by decide⟩
  exact h.isUniversal n1Target_CN4k4

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
