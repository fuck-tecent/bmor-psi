import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.GlueSmoothGA

/-! Scheme-level pointwise descent of smoothness from a geometric fibre. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace ParshinFibre

theorem Descent.stalk_spec_iff {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (Q : PrimeSpectrum T) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R T))).stalkMap Q).hom.FormallySmooth ↔
      Algebra.IsSmoothAt R Q.asIdeal := by
  let p := Q.asIdeal.comap (algebraMap R T)
  have : Q.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p Q.asIdeal
  trans Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime Q.asIdeal)
  · rw [← RingHom.formallySmooth_algebraMap]
    exact RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R T)) Q)
  · exact Algebra.FormallySmooth.iff_restrictScalars.symm

/-- Cancel an open immersion on the source side of a stalk map composite. -/
theorem Descent.fs_comp_iff {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) [IsOpenImmersion a]
    (x : X) :
    ((a ≫ b).stalkMap x).hom.FormallySmooth ↔ (b.stalkMap (a x)).hom.FormallySmooth := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _

theorem smooth_of_geometric_smooth {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [Flat f] [LocallyOfFinitePresentation f]
    (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A)) (y' : ↥(pullback f o))
    (h : ((pullback.snd f o).stalkMap y').hom.FormallySmooth) :
    (f.stalkMap (pullback.fst f o y')).hom.FormallySmooth := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (pullback.fst f o y'))
      isOpen_univ
  replace hU : IsAffineOpen U := hU
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  obtain ⟨φo, rfl⟩ := Spec.map_surjective o
  let S : Type := Γ(X, U)
  letI : Algebra A S := ψ.hom.toAlgebra
  letI : Algebra A k := φo.hom.toAlgebra
  let f' : Spec (.of S) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A S))
  have hf' : f' = hU.fromSpec ≫ f := hψ
  have : Flat f' := by rw [hf']; infer_instance
  have : LocallyOfFinitePresentation f' := by rw [hf']; infer_instance
  have : Module.Flat A S := (HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹Flat f'›
  have : Algebra.FinitePresentation A S := by
    have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
      (φ := CommRingCat.ofHom (algebraMap A S))).mp ‹_›
    exact this
  let o := Spec.map (CommRingCat.ofHom (algebraMap A k))
  change (f.stalkMap (pullback.fst f o y')).hom.FormallySmooth
  change ((pullback.snd f o).stalkMap y').hom.FormallySmooth at h
  let j : pullback o f' ⟶ pullback o f :=
    pullback.map o f' o f (𝟙 _) hU.fromSpec (𝟙 _) (by simp) (by rw [Category.comp_id, hf'])
  have key : ∀ w : ↥(pullback o f), w ∈ Set.range j →
      ((pullback.fst o f).stalkMap w).hom.FormallySmooth →
      (f.stalkMap (pullback.snd o f w)).hom.FormallySmooth := by
    rintro w ⟨z, rfl⟩ hw
    have h2 : ((pullback.fst o f').stalkMap z).hom.FormallySmooth := by
      have e : pullback.fst o f' = j ≫ pullback.fst o f := by simp [j]
      rw [e, Descent.fs_comp_iff]
      exact hw
    let e := pullbackSpecIso A k S
    have h3 : ((Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[A] S)))).stalkMap
        (e.hom z)).hom.FormallySmooth := by
      have := (Descent.fs_comp_iff e.hom
        (Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[A] S)))) z).mp
      rw [pullbackSpecIso_hom_fst'] at this
      exact this h2
    have := (e.hom z).isPrime
    have h4 : Algebra.IsSmoothAt k (e.hom z).asIdeal := (Descent.stalk_spec_iff _).mp h3
    have h5 := Descent.isSmoothAt_of_tensor (e.hom z).asIdeal h4
    have hb := congrArg (fun g => g z) (pullbackSpecIso_hom_snd A k S)
    have h6 : ((Spec.map (CommRingCat.ofHom (algebraMap A S))).stalkMap
        (pullback.snd o f' z)).hom.FormallySmooth := by
      refine (Descent.stalk_spec_iff (R := A) (T := S) _).mpr ?_
      rw [← hb]
      exact h5
    have h7 : (f.stalkMap (hU.fromSpec (pullback.snd o f' z))).hom.FormallySmooth := by
      rw [← Descent.fs_comp_iff, ← hf']
      exact h6
    have h8 : hU.fromSpec (pullback.snd o f' z) = pullback.snd o f (j z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      congr 1
      simp [j]
    rw [← h8]
    exact h7
  have hsym : pullback.snd f o = (pullbackSymmetry f o).hom ≫ pullback.fst o f :=
    (pullbackSymmetry_hom_comp_fst f o).symm
  rw [hsym, Descent.fs_comp_iff] at h
  have hpt : pullback.snd o f ((pullbackSymmetry f o).hom y') = pullback.fst f o y' := by
    rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]
  rw [← hpt]
  refine key _ ?_ h
  rw [Scheme.Pullback.range_map]
  refine ⟨⟨_, rfl⟩, ?_⟩
  change pullback.snd o f ((pullbackSymmetry f o).hom y') ∈ Set.range hU.fromSpec
  rw [hpt, hU.range_fromSpec]
  exact hyU

end ParshinFibre
