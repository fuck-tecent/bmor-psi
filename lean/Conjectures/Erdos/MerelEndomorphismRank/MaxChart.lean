import Mathlib

namespace MERLocalChart

open CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 1500000 in
private lemma attained {α : Type} [PartialOrder α] {g : ℕ}
    (hd : Order.krullDim α = g) :
    ∃ x : α, Order.coheight x = g := by
  have hn : Nonempty α := Order.krullDim_ne_bot_iff.mp (by
    rw [hd, ← WithBot.coe_natCast]
    exact WithBot.coe_ne_bot)
  rw [Order.krullDim_eq_iSup_coheight_of_nonempty, ← WithBot.coe_natCast,
    WithBot.coe_inj] at hd
  obtain ⟨x,hx⟩ := ENat.sSup_mem_of_nonempty_of_lt_top (hd ▸ ENat.natCast_lt_top _)
  use x
  simpa [hx] using! hd

set_option maxHeartbeats 1500000 in
lemma maxChart {K : Type} [Field K] (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom]
    (g : ℕ) (hd : topologicalKrullDim X.left = g) :
    ∃ (A : Type) (_c : CommRing A) (_nt : Nontrivial A) (_alg : Algebra K A)
      (_ft : Algebra.FiniteType K A) (j : Spec (CommRingCat.of A) ⟶ X.left),
      IsOpenImmersion j ∧ j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) ∧
        ringKrullDim A = g := by
  let _ : PartialOrder X.left := specializationOrder X.left
  have hx : Order.krullDim X.left = g := by
    rw [← hd, topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.left))]
  obtain ⟨x,hx'⟩ := attained hx
  let U := X.left.affineOpenCover
  let A := U.X (U.idx x)
  let j : Spec A ⟶ X.left := U.f (U.idx x)
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  obtain ⟨y,hy⟩ := (show x ∈ Set.range j from U.covers x)
  have hn : Nontrivial A := (show PrimeSpectrum A from y).nontrivial
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ X.hom)
  have hf : LocallyOfFiniteType (Spec.map a) := by rw [ha]; infer_instance
  have hfa : RingHom.FiniteType a.hom := HasRingHomProperty.Spec_iff.mp hf
  let _ : Algebra K A := a.hom.toAlgebra
  have hft : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp hfa
  refine ⟨A, inferInstance, hn, inferInstance, hft, j, hj, ha.symm, ?_⟩
  have hA : topologicalKrullDim (Spec A) = ringKrullDim A :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := A)
  rw [← hA]
  refine le_antisymm (j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd.le) ?_
  let _ : PartialOrder (Spec A) := specializationOrder (Spec A)
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := Spec A))]
  have hy' : Order.coheight y = g := by
    rw [← Topology.IsOpenEmbedding.coheight_eq (x := y) j j.isOpenEmbedding, hy, hx']
  have le := Order.coheight_le_krullDim y
  rw [hy',WithBot.coe_natCast] at le
  exact le

end MERLocalChart
