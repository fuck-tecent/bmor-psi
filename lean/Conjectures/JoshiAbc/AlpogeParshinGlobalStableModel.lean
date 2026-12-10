import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel.Curve

theorem Conjectures.JoshiAbc.AlpogeParshinGlobalStableModel : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
(∃ (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of ℚ)) (_ : AlgebraicGeometry.SmoothOfRelativeDimension 1 t) (_ : AlgebraicGeometry.IsProper t) (_ : AlgebraicGeometry.GeometricallyIntegral t), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra ℚ C.functionField := ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of ℚ)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra; let forms := (⨅ x : C, let A := (algebraMap (C.presheaf.stalk x) C.functionField).range; Submodule.span ℚ {s : KaehlerDifferential ℚ C.functionField | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D ℚ C.functionField u}); ∃ (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (NumberField.RingOfIntegers ℚ))) (i : C ⟶ X), 2 ≤ Module.finrank ℚ forms ∧ model t f i ∧ ∀ y, ∃ n > 0, ∃ (ω : TensorPower C.functionField n (KaehlerDifferential ℚ C.functionField)) (W : X.Opens), y ∈ W ∧ AlgebraicGeometry.IsAffineOpen W ∧ ∀ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential ℚ C.functionField), let res := (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom; (∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D ℚ C.functionField (res a) = res (δ a) • ϑ) → ∃ a, ω = res a • PiTensorProduct.tprod C.functionField (fun _ : Fin n => ϑ) ∧ U ⊓ W = X.basicOpen a)) := by
  intro jac sec pre chart model
  refine ⟨GS.C, GS.t, GS.t_smooth, GS.t_proper, GS.t_geomIntegral, ?_⟩
  refine ⟨GS.𝒳, GS.f, GS.i, GS.genus_ge_two, ⟨GS.fibre, GS.f_isProper, GS.f_flat, GS.f_geomReduced, GS.nodes⟩, ?_⟩
  intro y
  have hy : y ∈ GS.UZ ⊔ GS.UX := by rw [GS.cover]; trivial
  refine ⟨1, Nat.one_pos, ?_⟩
  rcases hy with hy | hy
  · exact ⟨_, GS.UZ, hy, GS.UZ_affine, fun U h ϑ hg => GS.stable_Z U h ϑ hg⟩
  · exact ⟨_, GS.UX, hy, GS.UX_affine, fun U h ϑ hg => GS.stable_X U h ϑ hg⟩
