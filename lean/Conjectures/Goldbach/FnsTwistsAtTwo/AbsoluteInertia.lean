import Conjectures.Goldbach.FnsTwistsAtTwo.FiniteInertiaLift

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

variable {F K Γ₀ : Type*} [Field F] [NumberField F] [Field K] [Algebra F K]
  [IsGalois F K] [LinearOrderedCommGroupWithZero Γ₀]

/-- An automorphism of a finite subextension in inertia lifts to an absolute
automorphism acting as the identity on every integral residue. -/
theorem exists_absolute_inertia_lift (v : Valuation K Γ₀) (h2 : v 2 < 1)
    (M₀ : FiniteGaloisIntermediateField F K) (g₀ : M₀ ≃ₐ[F] M₀)
    (hg₀ : g₀ ∈ (valuationPrime (v.comap (algebraMap M₀ K))).inertia (M₀ ≃ₐ[F] M₀)) :
    ∃ g : K ≃ₐ[F] K, AlgEquiv.restrictNormalHom M₀ g = g₀ ∧
      ∀ x : K, v x ≤ 1 → v (g x - x) < 1 := by
  classical
  let M := M₀.toIntermediateField
  have : NumberField M := NumberField.of_module_finite F M
  let t (s : Finset K) : Set (K ≃ₐ[F] K) :=
    {g | AlgEquiv.restrictNormalHom M g = g₀} ∩
      ⋂ x ∈ s, {g | v x ≤ 1 → v (g x - x) < 1}
  have hclosedx (x : K) : IsClosed {g : K ≃ₐ[F] K | v x ≤ 1 → v (g x - x) < 1} := by
    let L₀ := FiniteGaloisIntermediateField.adjoin F ({x} : Set K)
    let L := L₀.toIntermediateField
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin F {x} (by simp)⟩
    let S : Set (L ≃ₐ[F] L) := {f | v x ≤ 1 → v ((f y : L) - x) < 1}
    have hS : IsClosed S := isClosed_discrete _
    convert hS.preimage (InfiniteGalois.restrictNormalHom_continuous L) using 1
    ext g
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, AlgEquiv.restrictNormalHom_apply]
    rfl
  have hclosed (s : Finset K) : IsClosed (t s) := by
    apply IsClosed.inter
    · exact IsClosed.preimage (InfiniteGalois.restrictNormalHom_continuous M)
        (isClosed_singleton (x := g₀))
    · exact isClosed_iInter fun x => isClosed_iInter fun _ => hclosedx x
  have hne (s : Finset K) : (t s).Nonempty := by
    let N₀ := M₀ ⊔ FiniteGaloisIntermediateField.adjoin F (s : Set K)
    let N := N₀.toIntermediateField
    have hMN : M ≤ N := le_sup_left
    let : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq' rfl
    have : NumberField N := NumberField.of_module_finite F N
    let w := v.comap (algebraMap N K)
    have hw2 : w 2 < 1 := by simpa only [w, Valuation.comap_apply, map_ofNat] using h2
    obtain ⟨gN, hgN, he⟩ := exists_valuationPrime_inertia_lift w g₀ hg₀
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective K gN
    have hr : AlgEquiv.restrictNormalHom M g = g₀ := by
      rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply M N, hg, he]
    refine ⟨g, hr, ?_⟩
    apply Set.mem_iInter.mpr
    intro x
    apply Set.mem_iInter.mpr
    intro hx
    have hxN : x ∈ N := (show (FiniteGaloisIntermediateField.adjoin F (s : Set K)).toIntermediateField ≤ N
      from le_sup_right) (FiniteGaloisIntermediateField.subset_adjoin F (s : Set K) hx)
    let y : N := ⟨x, hxN⟩
    intro hv
    have hh := (mem_valuationPrime_inertia_iff w hw2 gN).mp hgN y (show w y ≤ 1 from hv)
    rw [← hg] at hh
    have hy : algebraMap N K ((AlgEquiv.restrictNormalHom N g) y) = g x :=
      AlgEquiv.restrictNormal_commutes g N y
    simpa only [w, Valuation.comap_apply, map_sub, hy, show algebraMap N K y = x from rfl] using hh
  have hd : Directed (· ⊇ ·) t := by
    intro s s'
    have hsub {a b : Finset K} (hab : a ⊆ b) : t b ⊆ t a := by
      intro g hg
      exact ⟨hg.1, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx =>
        Set.mem_iInter.mp (Set.mem_iInter.mp hg.2 x) (hab hx)⟩
    exact ⟨s ∪ s', hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd hne
    (fun s => (hclosed s).isCompact) hclosed
  refine ⟨g, (Set.mem_iInter.mp hg ∅).1, fun x hx => ?_⟩
  exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hg {x}).2 x) (by simp) hx

end Conjectures.Goldbach.FnsTwistsAtTwoAux
