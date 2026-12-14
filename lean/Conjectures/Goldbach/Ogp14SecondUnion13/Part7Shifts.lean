import Conjectures.Goldbach.Ogp14FirstUnion13.Part7Shifts
import Conjectures.Goldbach.Ogp14SecondUnion13.Part1Base

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Filter Real
noncomputable section
namespace SecondUnion

theorem elliptic : (W.map (Int.castRingHom ℚ)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  norm_num [WeierstrassCurve.map_Δ, W, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem nonCM : @Artin.NonCM W elliptic := by
  norm_num [Artin.NonCM, Artin.Rational, WeierstrassCurve.j_eq, WeierstrassCurve.map_Δ,
    WeierstrassCurve.map_c₄, W, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma not_ok {P : Fin 6 → E.Point} {p l : ℕ} (h : fails P p l) :
    ¬ Cutoff.ok (W := W) P l p := by
  obtain ⟨hp,_,Q,hQ,hf⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  have he : Q = fun i => FiniteLevel.canonical (W := W) p (P i) := by
    exact funext fun i => ((FiniteLevel.reduces_iff (W := W) _ _).mp (hQ i)).2
  rintro ⟨_,ho⟩
  exact hf (he.symm ▸ ho)

end SecondUnion
end
