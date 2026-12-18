import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Field

/-!
The constant term detects units. For irreducibility we only use the forward
implication from the coefficient ring to power series.
-/

namespace Disc35
open PowerSeries

def AllplaneIrreducible (A : Type*) [CommRing A] : Prop :=
  ∀ z : A, ∃ a b : A, Irreducible a ∧ Irreducible b ∧ a + b = z

theorem series_irred {A : Type*} [CommRing A] {f : PowerSeries A}
    (h : Irreducible (constantCoeff f)) : Irreducible f := by
  refine ⟨fun hu => h.not_isUnit (isUnit_iff_constantCoeff.mp hu), ?_⟩
  intro a b hab
  rw [hab, map_mul] at h
  exact (h.isUnit_or_isUnit rfl).imp isUnit_iff_constantCoeff.mpr
    isUnit_iff_constantCoeff.mpr

theorem lift_pair {A : Type*} [CommRing A] (f : PowerSeries A)
    {a b : A} (ha : Irreducible a) (hb : Irreducible b) (hs : a + b = constantCoeff f) :
    ∃ g h : PowerSeries A, Irreducible g ∧ Irreducible h ∧ g + h = f := by
  refine ⟨C a, f - C a, series_irred ?_, series_irred ?_, by abel⟩
  · rwa [constantCoeff_C]
  · rwa [map_sub, constantCoeff_C, ← hs, add_sub_cancel_left]

theorem zero_pair : Irreducible w ∧ Irreducible (-w) ∧ w + (-w) = 0 := by
  refine ⟨w_irreducible, ⟨fun h => w_irreducible.not_isUnit (by simpa using h.neg), ?_⟩, add_neg_cancel _⟩
  intro a b e
  exact (w_irreducible.isUnit_or_isUnit (show w = -a * b by rw [neg_mul, ← e, neg_neg])).imp
    (fun h => by simpa using h.neg) id

theorem allplane_of_nonzero
    (h : ∀ z : R35, z ≠ 0 → ∃ a b : R35, Irreducible a ∧ Irreducible b ∧ a + b = z) :
    AllplaneIrreducible R35 := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact ⟨w, -w, zero_pair⟩
  exact h z hz

theorem powerSeriesBridge : AllplaneIrreducible R35 →
    ∀ f : PowerSeries (QuadraticAlgebra ℤ (-9) 1),
      ∃ g h : PowerSeries (QuadraticAlgebra ℤ (-9) 1),
        Irreducible g ∧ Irreducible h ∧ g + h = f := by
  intro H f
  obtain ⟨a,b,ha,hb,hs⟩ := H (constantCoeff f)
  exact lift_pair f ha hb hs

end Disc35
