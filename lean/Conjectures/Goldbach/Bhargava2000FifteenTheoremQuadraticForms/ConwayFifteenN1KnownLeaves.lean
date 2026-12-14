import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Phantoms
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Final

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem embeds_trans {a b c : ℕ}
    {P : Matrix (Fin a) (Fin a) ℤ} {Q : Matrix (Fin b) (Fin b) ℤ}
    {R : Matrix (Fin c) (Fin c) ℤ}
    (hPQ : EmbedsGram P Q) (hQR : EmbedsGram Q R) : EmbedsGram P R := by
  obtain ⟨U, hU⟩ := hPQ
  obtain ⟨V, hV⟩ := hQR
  refine ⟨U * V, ?_⟩
  calc
    (U * V) * R * (U * V).transpose =
        U * (V * R * V.transpose) * U.transpose := by
      simp [Matrix.mul_assoc]
    _ = U * Q * U.transpose := by rw [hV]
    _ = P := hU

private theorem embeds_123_F0_3 :
    EmbedsGram !![1,0,0;0,2,0;0,0,3] (childMatrix 0 0 3) :=
  ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1], by decide⟩

private theorem embeds_123_F3_3 :
    EmbedsGram !![1,0,0;0,2,0;0,0,3] (childMatrix 0 2 3) :=
  ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1], by decide⟩

theorem universal_of_F0_3 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hp : IsPositiveQ Q)
    (hemb : EmbedsGram (childMatrix 0 0 3) Q) (h10 : Represents Q 10) :
    IsUniversal Q :=
  nodeClosed_123 hs hp (embeds_trans embeds_123_F0_3 hemb) h10

theorem universal_of_F3_3 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hp : IsPositiveQ Q)
    (hemb : EmbedsGram (childMatrix 0 2 3) Q) (h10 : Represents Q 10) :
    IsUniversal Q :=
  nodeClosed_123 hs hp (embeds_trans embeds_123_F3_3 hemb) h10

private theorem embeds_125_F0_5 :
    EmbedsGram !![1,0,0;0,2,0;0,0,5] (childMatrix 0 0 5) :=
  ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1], by decide⟩

private theorem embeds_125_F1_3 :
    EmbedsGram !![1,0,0;0,2,0;0,0,5] (childMatrix 1 0 3) :=
  ⟨!![-1,0,0,0;0,-1,0,0;0,-1,1,1], by decide⟩

private theorem embeds_125_F2_5 :
    EmbedsGram !![1,0,0;0,2,0;0,0,5] (childMatrix 0 1 5) :=
  ⟨!![-1,0,0,0;0,-1,0,0;0,0,0,-1], by decide⟩

private theorem represents15_F0_5 : Represents (childMatrix 0 0 5) 15 := by
  refine ⟨![-1, -1, 2, 0], ?_⟩
  rw [evalQ_childMatrix]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]

private theorem represents15_F1_3 : Represents (childMatrix 1 0 3) 15 := by
  refine ⟨![-1, -1, 2, 0], ?_⟩
  rw [evalQ_childMatrix]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]

private theorem represents15_F2_5 : Represents (childMatrix 0 1 5) 15 := by
  refine ⟨![-2, -2, 1, -1], ?_⟩
  rw [evalQ_childMatrix]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]

theorem universal_of_F0_5 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hp : IsPositiveQ Q)
    (hemb : EmbedsGram (childMatrix 0 0 5) Q) (h10 : Represents Q 10) :
    IsUniversal Q :=
  nodeClosed_125 hs hp (embeds_trans embeds_125_F0_5 hemb) h10
    (hemb.represents represents15_F0_5)

theorem universal_of_F1_3 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hp : IsPositiveQ Q)
    (hemb : EmbedsGram (childMatrix 1 0 3) Q) (h10 : Represents Q 10) :
    IsUniversal Q :=
  nodeClosed_125 hs hp (embeds_trans embeds_125_F1_3 hemb) h10
    (hemb.represents represents15_F1_3)

theorem universal_of_F2_5 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hp : IsPositiveQ Q)
    (hemb : EmbedsGram (childMatrix 0 1 5) Q) (h10 : Represents Q 10) :
    IsUniversal Q :=
  nodeClosed_125 hs hp (embeds_trans embeds_125_F2_5 hemb) h10
    (hemb.represents represents15_F2_5)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
