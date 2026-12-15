import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveRows
import Conjectures.Goldbach.FnsTwistsAtTwo.GoodRows
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalRows

open Conjectures.Goldbach.FnsTwistsAtTwoAux

theorem Conjectures.Goldbach.FnsTwistsAtTwo :
by
  classical
  exact
    ∀ p : ℕ, p.Prime → 11 ≤ p → ∀ a b c : ℤ,
    a*b*c ≠ 0 → Nat.Coprime a.natAbs b.natAbs → a^2 + b^3 = c^p →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    let E (d : ℤ) : WeierstrassCurve ℚ :=
      ⟨0,0,0,3*((d:ℚ)^2*(b:ℚ)),-2*((d:ℚ)^3*(a:ℚ))⟩
    let F : Fin 7 → WeierstrassCurve ℚ :=
      ![⟨0,0,1,0,-7⟩,⟨0,0,0,189,702⟩,⟨0,1,0,-2,0⟩,⟨0,0,0,3,0⟩,
        ⟨0,0,0,-3,6⟩,⟨0,0,0,-24,48⟩,⟨0,0,0,24,-16⟩]
    let fits (d : ℤ) (i : Fin 7) : Prop :=
      d ∣ 6 ∧ ∃ u : T (E d) →+ T (F i), Function.Bijective u ∧
        ∀ g P, u (act (E d) g P) = act (F i) g (u P)
    let parity (d : ℤ) : Prop :=
      (b % 4 = 1 ∧ (d = 1 ∨ d = -1 ∨ d = 3 ∨ d = -3)) ∨
      (b % 4 = 3 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6))
    (∃ d i, fits d i) → ∃ d i, fits d i ∧
      ((a % 4 = 1 ∧ b % 8 = 7 ∧ (d = 1 ∨ d = -3) ∧ i = 1) ∨
       (a % 4 = 3 ∧ b % 8 = 7 ∧ (d = -1 ∨ d = 3) ∧ i = 1) ∨
       (a % 4 = 0 ∧ parity d ∧ (i = 3 ∨ i = 4 ∨ i = 5)) ∨
       (a % 4 = 2 ∧ parity d ∧ (i = 2 ∨ i = 6)) ∨
       (a % 4 = 1 ∧ b % 8 = 0 ∧ (d = -2 ∨ d = 6) ∧ i = 0) ∨
       (a % 4 = 3 ∧ b % 8 = 0 ∧ (d = 2 ∨ d = -6) ∧ i = 0) ∨
       (a % 2 = 1 ∧ b % 8 = 2 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6) ∧ (i = 2 ∨ i = 6)) ∨
       (a % 2 = 1 ∧ b % 8 = 6 ∧ (d = 2 ∨ d = -2 ∨ d = 6 ∨ d = -6) ∧ (i = 3 ∨ i = 4 ∨ i = 5))) := by
  classical
  intro p hp hp₁₁ a b c habc hab heq
  dsimp only
  rintro ⟨d, i, hd, hfit⟩
  have h : TorsionCongruent p (freyCurve a b d) (referenceCurve i) := hfit
  obtain ⟨V, h₂⟩ := exists_place_at_two
  let v := V.valuation
  have hc₀ : c ≠ 0 := fun hh => habc (by rw [hh, mul_zero])
  have hp₃ : 3 < p := by omega
  refine ⟨d, i, ⟨hd, hfit⟩, ?_⟩
  by_cases hc : c % 2 = 0
  · obtain ⟨hb, hi, hs⟩ := nodal_row_of_congruence v h₂ hp hp₁₁ hc₀ hab heq hc hd h
    rcases hs with ⟨ha, ht⟩ | ⟨ha, ht⟩
    · exact Or.inl ⟨ha, hb, ht, hi⟩
    · exact Or.inr (Or.inl ⟨ha, hb, ht, hi⟩)
  · have hodd := odd_sum_of_odd_c heq (by omega : c % 2 = 1)
    have hpar := parity_of_odd_sum hodd
    by_cases hb : (4 : ℤ) ∣ b
    · have ha : a % 2 = 1 := by omega
      obtain ⟨hb₈, hi, hs⟩ := good_row_of_congruence v h₂ hp hp₁₁ ha hb hd h
      right
      right
      right
      right
      rcases hs with ⟨ha₄, ht⟩ | ⟨ha₄, ht⟩
      · exact Or.inl ⟨ha₄, hb₈, ht, hi⟩
      · exact Or.inr (Or.inl ⟨ha₄, hb₈, ht, hi⟩)
    · have hpar' : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)) := by
        omega
      have hr := additive_row_of_any_congruence v h₂ hp hp₃ hd hodd hpar' h
      rcases hr with h₀ | h₂' | h₂'' | h₆
      · exact Or.inr (Or.inr (Or.inl h₀))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h₂')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₂''))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₆))))))
