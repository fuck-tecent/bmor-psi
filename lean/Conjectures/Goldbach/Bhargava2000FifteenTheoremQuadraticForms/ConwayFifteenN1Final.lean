import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Reducer
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1KnownLeaves
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1SevenNeighbors
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F16
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F27Affine
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1F37

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

theorem universal_F3_7 : IsUniversal (childMatrix 0 2 7) :=
  isUniversal_of_poly (by simpa [q37] using represents_F3_7)

theorem universal_F2_7 : IsUniversal (childMatrix 0 1 7) :=
  isUniversal_of_poly (by simpa [q27a] using represents_F2_7)

private theorem close_family0 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q) (h10 : Represents Q 10)
    {K : ℤ} (hK0 : 0 ≤ K) (hK7 : K ≤ 7)
    (hemb : EmbedsGram (childMatrix 0 0 K) Q)
    (hrep7 : Represents (childMatrix 0 0 K) (7 : ℤ)) :
    IsUniversal Q := by
  interval_cases K
  · exact False.elim (phantom_F0_0 hrep7)
  · exact hemb.isUniversal universal_F0_1
  · exact hemb.isUniversal universal_F0_2
  · exact universal_of_F0_3 hs hpos hemb h10
  · exact hemb.isUniversal universal_F0_4
  · exact universal_of_F0_5 hs hpos hemb h10
  · exact hemb.isUniversal universal_F0_6
  · exact hemb.isUniversal universal_F0_7

private theorem close_family1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q) (h10 : Represents Q 10)
    {K : ℤ} (hK1 : 1 ≤ K) (hK7 : K ≤ 7)
    (hemb : EmbedsGram (childMatrix 1 0 K) Q) : IsUniversal Q := by
  interval_cases K
  · exact hemb.isUniversal universal_F1_1
  · exact hemb.isUniversal universal_F1_2
  · exact universal_of_F1_3 hs hpos hemb h10
  · exact hemb.isUniversal universal_F1_4
  · exact hemb.isUniversal universal_F1_5
  · exact hemb.isUniversal universal_F1_6
  · exact hemb.isUniversal universal_F1_7

private theorem close_family2 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q) (h10 : Represents Q 10)
    {K : ℤ} (hK1 : 1 ≤ K) (hK7 : K ≤ 7)
    (hemb : EmbedsGram (childMatrix 0 1 K) Q)
    (hrep7 : Represents (childMatrix 0 1 K) (7 : ℤ)) :
    IsUniversal Q := by
  interval_cases K
  · exact hemb.isUniversal universal_F2_1
  · exact False.elim (phantom_F2_2 hrep7)
  · exact hemb.isUniversal universal_F2_3
  · exact hemb.isUniversal universal_F2_4
  · exact universal_of_F2_5 hs hpos hemb h10
  · exact hemb.isUniversal universal_F2_6
  · exact hemb.isUniversal universal_F2_7

private theorem close_family3 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q) (h10 : Represents Q 10)
    {K : ℤ} (hK2 : 2 ≤ K) (hK7 : K ≤ 7)
    (hemb : EmbedsGram (childMatrix 0 2 K) Q) : IsUniversal Q := by
  interval_cases K
  · exact hemb.isUniversal universal_F3_2
  · exact universal_of_F3_3 hs hpos hemb h10
  · exact hemb.isUniversal universal_F3_4
  · exact hemb.isUniversal universal_F3_5
  · exact hemb.isUniversal universal_F3_6
  · exact hemb.isUniversal universal_F3_7

/-- **The `N₁` node is fully closed.**  The discriminant-seven reducer
produces exactly 28 escalator endpoints; the two phantom endpoints contradict
the inherited representation of `7`, and every other endpoint is one of the
universal leaves proved in the preceding files. -/
theorem universal_of_embeds_N1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,1;0,1,4] Q)
    (h7 : Represents Q 7) (h10 : Represents Q 10) : IsUniversal Q := by
  rcases reduced_child_of_N1 hs hpos h h7 with
    ⟨K, hK0, hK7, hemb, hrep7⟩ |
    ⟨K, hK1, hK7, hemb, _hrep7⟩ |
    ⟨K, hK1, hK7, hemb, hrep7⟩ |
    ⟨K, hK2, hK7, hemb, _hrep7⟩
  · exact close_family0 hs hpos h10 hK0 hK7 hemb hrep7
  · exact close_family1 hs hpos h10 hK1 hK7 hemb
  · exact close_family2 hs hpos h10 hK1 hK7 hemb hrep7
  · exact close_family3 hs hpos h10 hK2 hK7 hemb

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

/-- The completed two-truant closure at `N₁`. -/
theorem nodeClosed_N1 :
    NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10 :=
  fun hs hpos h h7 h10 =>
    NodeN1.universal_of_embeds_N1 hs hpos h h7 h10

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
