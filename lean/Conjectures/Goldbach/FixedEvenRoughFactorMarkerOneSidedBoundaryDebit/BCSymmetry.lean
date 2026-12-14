import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSOrdered
open MeasureTheory Filter Finset Real
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {d k x : ℕ} {A B : Finset (Fin d)}

lemma permutation (h : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin d), A.map σ.toEmbedding = B := by
  let e : {i // i ∈ A} ≃ {i // i ∈ B} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,?_⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact e.extendSubtype_mem i hi
  rw [card_map,h]

lemma perm_card (h : A.card = B.card) (x : ℕ) (b : ℝ) :
    (ordered (face B ν b) x).card ≤ (ordered (face A ν b) x).card := by
  obtain ⟨σ,he⟩ := permutation h
  apply card_le_card_of_injOn (fun p => p ∘ σ)
  · intro p hp
    obtain ⟨hpr,hn,hf⟩ := mem_ordered.mp hp
    obtain ⟨hh,hc,hu⟩ := face_iff.mp hf
    have ht : num (p ∘ σ) = num p := Equiv.prod_comp σ p
    apply mem_ordered.mpr
    rw [ht]
    refine ⟨fun i => hpr (σ i),hn,face_iff.mpr ⟨fun i => hh (σ i),?_,?_⟩⟩
    · exact (Equiv.sum_comp σ (coords p (num p))).trans hc
    rw [← he,sum_map] at hu
    exact hu
  intro p hp q hq he
  funext i
  simpa using congrFun he (σ.symm i)

lemma mass_sym {A B : Finset (Fin (k+1))} (h : A.card = B.card) (b : ℝ) :
    mass (face A ν b) = mass (face B ν b) := by
  have he (x : ℕ) : units x (ordered (face A ν b) x) =
      units x (ordered (face B ν b) x) := by
    unfold units
    rw [le_antisymm (perm_card h.symm x b) (perm_card h x b)]
  exact tendsto_nhds_unique (unit_limit (A:=A) (b:=b) ν_pos)
    ((unit_limit (A:=B) (b:=b) ν_pos).congr fun x => (he x).symm)

lemma block_sym {j : ℕ} (A : Finset (Fin (k+1))) (h : A.card = j) (b : ℝ) :
    block k j b = ((k+1).choose j:ℝ) * mass (face A ν b) := by
  unfold block
  rw [sum_congr (s₂:=univ.powersetCard j) rfl
    (fun B hB => mass_sym ((mem_powersetCard.mp hB).2.trans h.symm) b)]
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

end Marker
end
