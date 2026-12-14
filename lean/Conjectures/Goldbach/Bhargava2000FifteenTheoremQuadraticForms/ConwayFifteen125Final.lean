import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.CoreBase
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Reducer

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

set_option maxHeartbeats 2000000 in
private theorem universal_family_00 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (_hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 0 0 k) Q)
    (hrep10 : Represents (childMatrix 0 0 k) (10 : ℤ))
    (h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_1)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_3)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_4)
  · exact universal_of_embeds_almost15 hemb
      (represents_childMatrix_of_rep_except15 represents_00_5_except15) h15
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_6)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_7)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_8)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_9)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_00_10)

set_option maxHeartbeats 2000000 in
private theorem universal_family_01 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (_hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 0 1 k) Q)
    (hrep10 : Represents (childMatrix 0 1 k) (10 : ℤ))
    (_h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_1)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_3)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_4)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_5)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_6)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_7)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_8)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_9)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_01_10)

set_option maxHeartbeats 2000000 in
private theorem universal_family_02 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (_hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 0 2 k) Q)
    (hrep10 : Represents (childMatrix 0 2 k) (10 : ℤ))
    (_h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_1)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_3)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_4)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_5)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_6)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_7)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_8)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_9)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_02_10)

set_option maxHeartbeats 2000000 in
private theorem universal_family_10 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (_hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 1 0 k) Q)
    (hrep10 : Represents (childMatrix 1 0 k) (10 : ℤ))
    (_h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_1)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_3)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_4)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_5)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_6)
  · exact False.elim (phantom_10_7 hrep10)
  · exact False.elim (phantom_10_8 hrep10)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_9)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_10_10)

set_option maxHeartbeats 2000000 in
private theorem universal_family_11 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (_hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 1 1 k) Q)
    (hrep10 : Represents (childMatrix 1 1 k) (10 : ℤ))
    (h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_1)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_3)
  · exact False.elim (phantom_11_4 hrep10)
  · exact universal_of_embeds_almost15 hemb
      (represents_childMatrix_of_rep_except15 represents_11_5_except15) h15
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_6)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_7)
  · exact False.elim (phantom_11_8 hrep10)
  · exact universal_of_embeds_almost15 hemb
      (represents_childMatrix_of_rep_except15 represents_11_9_except15) h15
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_11_10)

set_option maxHeartbeats 2000000 in
private theorem universal_family_12 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℕ} (hpos : IsPositiveQ Q) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix 1 2 k) Q)
    (hrep10 : Represents (childMatrix 1 2 k) (10 : ℤ))
    (h15 : Represents Q 15) : IsUniversal Q := by
  interval_cases k
  · exfalso
    obtain ⟨W, hW⟩ := hemb
    have hv : 0 ≤ evalQ (childMatrix 1 2 1) ![0, -5, -4, 10] := by
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    rw [evalQ_childMatrix] at hv
    norm_num [childPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons] at hv
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_2)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_3)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_4)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_5)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_6)
  · exact False.elim (phantom_12_7 hrep10)
  · exact universal_of_embeds_almost15 hemb
      (represents_childMatrix_of_rep_except15 represents_12_8_except15) h15
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_9)
  · exact hemb.isUniversal
      (isUniversal_childMatrix_of_rep represents_12_10)

set_option maxHeartbeats 2000000 in
theorem universal_of_child_index {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {rb rc k : ℕ} (hpos : IsPositiveQ Q)
    (hrb : rb ≤ 1) (hrc : rc ≤ 2) (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hemb : EmbedsGram (childMatrix rb rc k) Q)
    (hrep10 : Represents (childMatrix rb rc k) (10 : ℤ))
    (h15 : Represents Q 15) :
    IsUniversal Q := by
  interval_cases rb <;> interval_cases rc
  · exact universal_family_00 hpos hk1 hk10 hemb hrep10 h15
  · exact universal_family_01 hpos hk1 hk10 hemb hrep10 h15
  · exact universal_family_02 hpos hk1 hk10 hemb hrep10 h15
  · exact universal_family_10 hpos hk1 hk10 hemb hrep10 h15
  · exact universal_family_11 hpos hk1 hk10 hemb hrep10 h15
  · exact universal_family_12 hpos hk1 hk10 hemb hrep10 h15

/-- **The ⟨1,2,5⟩ node is fully closed.** -/
theorem universal_of_embeds_125 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,5] Q)
    (h10 : Represents Q 10) (h15 : Represents Q 15) :
    IsUniversal Q := by
  obtain ⟨rb, rc, k, hrb, hrc, hk1, hk10, hemb, hrep10⟩ :=
    embeds_child_of_125 hs hpos h h10
  exact universal_of_child_index hpos hrb hrc hk1 hk10 hemb hrep10 h15

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

/-- The completed two-truant closure at ⟨1,2,5⟩. -/
theorem nodeClosed_125 :
    NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15 :=
  fun hs hpos h h10 h15 =>
    Node125.universal_of_embeds_125 hs hpos h h10 h15

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
