import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.StrongStructure
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DiracMotzkinCubic
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DiracMotzkinConic

open Conjectures.Goldbach.GreenTao2013

theorem Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin : (letI := Classical.propDecidable;
∃ N0 : ℕ,
  ∀ P : Finset (ℝ × ℝ), N0 ≤ P.card →
    let lineOf (p q : ℝ × ℝ) : Finset (ℝ × ℝ) :=
      P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1));
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → lineOf p q ≠ P) →
    P.card ≤ 2 * (((P.offDiag.image (fun pq => lineOf pq.1 pq.2)).filter (fun l => l.card = 2)).card)) := by
  obtain ⟨N_str, C, hstr⟩ := strong_structure_prop_6_13 1
  obtain ⟨N_cub, hcub⟩ := dirac_motzkin_cubic_case C
  obtain ⟨N_con, hcon⟩ := dirac_motzkin_conic_case C
  refine ⟨max (max (max N_str N_cub) (max N_con (4 * C + 1))) 2, fun P hP hnc => ?_⟩
  set Q : Finset RP2 := P.image affineToRP2 with hQdef
  have hQcard : Q.card = P.card := Finset.card_image_of_injective P affineToRP2_injective
  have hord_eq := affine_ordinary_lines_card_eq P
  rw [hord_eq, ← hQdef, ← hQcard]
  have hncQ : ∀ l : RP2, linePoints Q l ≠ Q :=
    affine_noncollinear_to_RP2 P (by omega) hnc
  by_cases hord : (ordinaryLines Q).card ≤ Q.card
  · have hord1 : (ordinaryLines Q).card ≤ 1 * Q.card := by simpa using hord
    rcases hstr Q (by omega) hncQ hord1 with
      ⟨F, hF, hnear⟩ | ⟨Qf, hQf, l, hoff, hbal1, hbal2⟩ | ⟨l, hnear⟩
    · exact hcub Q F (by omega) hF hnear hord
    · exact hcon Q Qf l (by omega) hQf hoff hbal1 hbal2
    · exact dirac_motzkin_line_case (by omega) hncQ hnear
  · omega
