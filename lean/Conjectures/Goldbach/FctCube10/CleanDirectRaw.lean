import Conjectures.Goldbach.FctCube10.CleanDirectNormalize
import Conjectures.Goldbach.FctCube10.CleanDirectInterpolate

open Polynomial
namespace FctCube10.DirectHalf
variable {K : Type*} [Field K]

theorem pre_raw {f A B : K[X]} (hf : f.natDegree = 5) (hi : Irreducible f)
    (hA : A.natDegree = 2) (hs : Squarefree A) (hB : A ∣ B^2-f)
    (hx : IsSquare (AdjoinRoot.mk f A)) :
    ∃ W Q : K[X], W.natDegree ≤ 3 ∧ W^2 - f = A * Q^2 ∧ A ∣ W + B := by
  obtain ⟨T,hT⟩ := square_lift hx
  obtain ⟨W,Q,hW,_,he,hv⟩ := interpolate hf hA (coprime hf hi hA) hB hT (no_kernel hA hs)
  exact ⟨W,Q,hW,he,hv⟩

theorem raw_shift [CharZero K] {L : Type*} [Field L] [Algebra K L] [CharZero L]
    {f : K[X]} (e : AdjoinRoot f ≃ₐ[K] L) {θ : L} (he : e (AdjoinRoot.root f) = θ)
    (hf : f.natDegree = 5) (hi : Irreducible f) {α δ : K} (hδ : δ ≠ 0)
    {B : K[X]} (hB : quad (-8*α) (16*(α^2-δ)) ∣ B^2-f)
    (hs : IsSquare ((θ/4 - algebraMap K L α)^2 - algebraMap K L δ)) :
    ∃ a b c t : K, ∃ Z : K[X],
      quad a b ∣ (lin c t)^2 - f ∧ Z.natDegree = 3 ∧
      Z^2 - f = C (Z.leadingCoeff^2) * ((quad a b)^2 * quad (-8*α) (16*(α^2-δ))) ∧
      quad (-8*α) (16*(α^2-δ)) ∣ Z + B ∧ quad a b ∣ Z - lin c t := by
  obtain ⟨W,Q,hW,heq,hv⟩ := pre_raw hf hi (quad_degree _ _) (quad_squarefree hδ)
    hB (shift_square e he hs)
  exact normalize hf (quad_degree _ _) (quad_monic _ _) hW heq hv

end FctCube10.DirectHalf
