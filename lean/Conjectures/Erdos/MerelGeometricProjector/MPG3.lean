import Mathlib

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry

lemma dim_down {Y X : Scheme.{0}} (f : Y ⟶ X) [UniversallyClosed f] [Surjective f]
    {h : ℕ} (hy : topologicalKrullDim Y = h) :
    topologicalKrullDim X ≤ (h : ℕ) := by
  let _ : PartialOrder Y := specializationOrder Y
  let _ : PartialOrder X := specializationOrder X
  have drop (x : Y) (z : X) (hz : z < f x) : ∃ y < x, f y = z := by
    have hh : z ∈ closure ({f x} : Set X) := specializes_iff_mem_closure.mp hz.le
    obtain ⟨y,hy,he⟩ := f.isClosedMap.specializingMap.closure_singleton_subset x hh
    refine ⟨y,lt_of_le_of_ne (specializes_iff_mem_closure.mpr hy) ?_,he⟩
    intro e
    exact hz.ne (he.symm.trans (congrArg f e))
  have ht (n : ℕ) (x : Y) (hx : Order.height x ≤ n) : Order.height (f x) ≤ n := by
    induction n generalizing x with
    | zero =>
      apply Order.height_le_coe_iff.mpr
      intro z hz
      obtain ⟨y,hy,rfl⟩ := drop x z hz
      have h' := Order.height_le_coe_iff.mp hx y hy
      exact (not_lt_of_ge (show (0 : ENat) ≤ Order.height y from bot_le) h').elim
    | succ n ih =>
      apply Order.height_le_coe_iff.mpr
      intro z hz
      obtain ⟨y,hy,rfl⟩ := drop x z hz
      have h' := Order.height_le_coe_iff.mp hx y hy
      rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at h' ⊢
      exact ih y h'
  unfold topologicalKrullDim at hy ⊢
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] at hy
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_iSup_height]
  refine iSup_le fun z => ?_
  obtain ⟨x,rfl⟩ := ((surjective_iff f).mp inferInstance) z
  have h' := Order.height_le_krullDim x
  rw [hy,← WithBot.coe_natCast] at h'
  rw [← WithBot.coe_natCast]
  exact WithBot.coe_le_coe.mpr (ht h x (WithBot.coe_le_coe.mp h'))

end MGPAuxMerelFamily
