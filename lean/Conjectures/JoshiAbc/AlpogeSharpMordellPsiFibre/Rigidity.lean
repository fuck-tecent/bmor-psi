import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.TripleAction

namespace PsiFibre
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {F : Type} [Field F]

theorem affineEndOfFixInfinity (i : PolyLine F ≅ PolyLine F) (h : infinity F ≫ i.hom = infinity F) :
    ∃ φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (Polynomial F),
      Spec.map φ ≫ affinePolynomial F = affinePolynomial F ≫ i.hom := by
  let j := affinePolynomial F
  have hsub : Set.range (j ≫ i.hom) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    by_contra hnot
    have eq := (outside_finite_chart (i.hom (j z))).1 hnot
    have hinf : i.hom (centre (infinity F)) = centre (infinity F) :=
      congrArg centre h
    have hz := i.hom.homeomorph.injective (eq.trans hinf.symm)
    have hnon := (outside_finite_chart (j z)).2 hz
    exact hnon ⟨z,rfl⟩
  let l := IsOpenImmersion.lift j (j ≫ i.hom) hsub
  refine ⟨Spec.preimage l, ?_⟩
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac .. 

theorem polyEnd_constants {i : PolyLine F ≅ PolyLine F} (hi : i.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F)
    (φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (Polynomial F))
    (hφ : Spec.map φ ≫ affinePolynomial F = affinePolynomial F ≫ i.hom) :
    ∀ a : F, φ (Polynomial.C a) = Polynomial.C a := by
  have h := congrArg (fun k : PolySpec F ⟶ PolyLine F => k ≫ PolyLine F ↘ SpecK F) hφ
  simp only [Category.assoc, affinePolynomial_over, hi, ← Spec.map_comp] at h
  exact fun a => congrArg (fun k : CommRingCat.of F ⟶ CommRingCat.of (Polynomial F) => k a) (Spec.map_injective h)

theorem polyEnd_eval (φ : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (Polynomial F))
    (hc : ∀ a : F, φ (Polynomial.C a) = Polynomial.C a) (p : Polynomial F) :
    φ p = p.comp (φ Polynomial.X) := by
  have eq : φ.hom = Polynomial.eval₂RingHom Polynomial.C (φ Polynomial.X) := by
    apply Polynomial.ringHom_ext
    · intro a; simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using hc a
    · simp
  exact congrArg (fun e : Polynomial F →+* Polynomial F => e p) eq

theorem rigidTriple (i : PolyLine F ≅ PolyLine F) (hi : i.hom ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F)
    (hfix : ∀ k : Fin 3, standardMark F k ≫ i.hom = standardMark F k) : i.hom = 𝟙 _ := by
  have hInfty : infinity F ≫ i.hom = infinity F := hfix 2
  have hinv : infinity F ≫ i.inv = infinity F := by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, i.inv_hom_id, Category.comp_id,hInfty]
  obtain ⟨φ, hφ⟩ := affineEndOfFixInfinity i hInfty
  obtain ⟨ψ, hψ⟩ := affineEndOfFixInfinity i.symm hinv
  have hep : Spec.map φ ≫ Spec.map ψ = 𝟙 _ := by
    apply (cancel_mono (affinePolynomial F)).mp
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc]
    simp
  have hv : ψ ≫ φ = 𝟙 _ := by apply Spec.map_injective; rw [Spec.map_comp, Spec.map_id, hep]
  have hc := polyEnd_constants hi φ hφ
  have hci : i.inv ≫ PolyLine F ↘ SpecK F = PolyLine F ↘ SpecK F := (Iso.inv_comp_eq i).mpr hi.symm
  have hcψ := polyEnd_constants (i := i.symm) hci ψ hψ
  have ep (a : F) (ha : point a ≫ i.hom = point a) : (φ Polynomial.X).eval a = a := by
    have e : evalSpec a ≫ Spec.map φ = evalSpec a := by
      apply (cancel_mono (affinePolynomial F)).mp
      rw [Category.assoc, hφ, ← Category.assoc]
      exact ha
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) ≫ Spec.map φ = _ at e
    rw [← Spec.map_comp] at e
    exact (congrArg (fun e : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of F => e Polynomial.X)
      (Spec.map_injective e)).trans Polynomial.eval_X
  have hPQ : (ψ Polynomial.X).comp (φ Polynomial.X) = Polynomial.X :=
    (polyEnd_eval φ hc (ψ Polynomial.X)).symm.trans
      (congrArg (fun e : CommRingCat.of (Polynomial F) ⟶ CommRingCat.of (Polynomial F) => e Polynomial.X) hv)
  have hd := congrArg Polynomial.natDegree hPQ
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hd
  have hdeg : (φ Polynomial.X).natDegree ≤ 1 :=
    Nat.le_of_dvd Nat.zero_lt_one ⟨_,(mul_comm .. |>.trans hd).symm⟩
  have P := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have h0 := ep 0 (hfix 0)
  have h1 := ep 1 (hfix 1)
  have hc0 := (φ Polynomial.X).coeff_zero_eq_eval_zero.trans h0
  have hc1 : (φ Polynomial.X).coeff 1 = 1 := by
    have he := congrArg (Polynomial.eval 1) P
    simpa [h1,hc0] using he.symm
  have hX : φ Polynomial.X = Polynomial.X := by simpa [hc0,hc1] using P
  have hid : φ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · exact hc
    · exact hX
  have : IsIntegral (PolyLine F) := line_integral F
  have := Scheme.IsSeparated.psiFibre_of_isSeparated (PolyLine F ↘ SpecK F)
  have : IsDominant (affinePolynomial F) := ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono
    (Set.singleton_subset_iff.mpr ⟨_,genericPoint_eq_of_isOpenImmersion _⟩)⟩
  apply ext_of_isDominant (ι := affinePolynomial F)
  rw [← hφ, hid, Spec.map_id, Category.id_comp, Category.comp_id]

end
end PsiFibre
