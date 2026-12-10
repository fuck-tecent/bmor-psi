import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27Surface
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceCoordinates

open Algebra MvPolynomial

namespace ParshinThickness.Surface

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (i : Fin (n+1))
    (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable abbrev coordinate (l : Fin (n+1+1)) : LocalSurface P i a j :=
  algebraMap (Ambient P i) _ (Ideal.Quotient.mk _ (X l))

noncomputable abbrev planeCoords : Fin 2 → LocalSurface P i a j :=
  ![coordinate P i a j a, coordinate P i a j (a.succAbove j)]

private def combine (v : (Unit ⊕ Fin n) ⊕ Fin 2) : Unit ⊕ Fin (n+1+1) :=
  match v with
  | .inl (.inl x) => .inl x
  | .inl (.inr l) => .inr (a.succAbove (j.succAbove l))
  | .inr s => .inr (![a, a.succAbove j] s)

private theorem combine_bijective : Function.Bijective (combine a j) := by
  constructor
  · rintro (⟨⟨⟩ | l⟩ | b) (⟨⟨⟩ | m⟩ | c) h
    all_goals first | rfl | contradiction | skip
    all_goals first | (fin_cases b <;> fin_cases c) | fin_cases b | fin_cases c | skip
    all_goals simp_all [combine, Fin.succAbove_ne, ne_comm]
  · rintro (b | c)
    · exact ⟨.inl (.inl b),rfl⟩
    by_cases e : c = a
    · exact ⟨.inr 0, by simp [combine, e]⟩
    obtain ⟨d,rfl⟩ := Fin.exists_succAbove_eq e
    by_cases e' : d = j
    · exact ⟨.inr 1, by simp [combine, e']⟩
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq e'
    exact ⟨.inl (.inr v),rfl⟩

theorem etale_planeCoords : (aeval (R := A) (planeCoords P i a j)).Etale := by
  let F := ambientPresentation P i a j
  let T := LocalSurface P i a j
  let Q := SubmersivePresentation.localizationAway T F.jacobian
  let W : SubmersivePresentation A T (Unit ⊕ Fin (n+1+1)) (Unit ⊕ Fin n) :=
    { Q.toPreSubmersivePresentation.comp F with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul Q.jacobian_isUnit }
  let e := Equiv.ofBijective (combine a j) (combine_bijective a j)
  have h := etale_selected W e (by rintro (⟨⟩ | l) <;> rfl)
  have eq : (fun b => W.val (e (.inr b))) = planeCoords P i a j := by
    funext b
    fin_cases b <;> rfl
  rwa [eq] at h

end ParshinThickness.Surface
