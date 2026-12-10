import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B1
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B2
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B3
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4a
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4b

open AlgebraicGeometry CategoryTheory

theorem Conjectures.JoshiAbc.AlpogeParshinPluriformRank : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ AlgebraicGeometry.Spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
let pw := (fun {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (ω : KaehlerDifferential E K) => PiTensorProduct.tprod K (fun _ : Fin m => ω));
let gen := (fun {E : Type} [Field E] {C X T : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ T) (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) => ∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ);
let gs := (fun {E : Type} [Field E] [NumberField E] {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) => (⨅ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) (_ : gen f i U h ϑ), Submodule.span (ints E) (Set.range fun a => res i U h a • pw m ϑ) : Submodule (ints E) (TensorPower C.functionField m (KaehlerDifferential E C.functionField))));
let genus := (fun {E : Type} [Field E] (C : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] => Module.finrank E ↥(⨅ x : C, let A := (algebraMap (C.presheaf.stalk x) C.functionField).range; Submodule.span E {s : KaehlerDifferential E C.functionField | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D E C.functionField u} : Submodule E (KaehlerDifferential E C.functionField)));
(∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : AlgebraicGeometry.Scheme) (t : C ⟶ AlgebraicGeometry.Spec (.of F)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 t] [AlgebraicGeometry.IsProper t] [AlgebraicGeometry.GeometricallyIntegral t] (D : AlgebraicGeometry.Scheme) (u : D ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 u] [AlgebraicGeometry.IsProper u] [AlgebraicGeometry.GeometricallyIntegral u] (p : D ⟶ C) (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : D ⟶ X), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton t; letI : Algebra F C.functionField := alg t; letI : AlgebraicGeometry.IsIntegral D := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton u; letI : Algebra E D.functionField := alg u; CategoryTheory.IsPullback p u t (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap F E))) → model u f i → 2 ≤ genus (E := F) C → Module.finrank (ints E) (gs f i 1) = genus (E := F) C ∧ ∀ m ≥ 2, Module.finrank (ints E) (gs f i m) = (2 * m - 1) * (genus (E := F) C - 1))) := by
  have hFS := Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan
  dsimp only at hFS
  intro jac sec pre chart model ints alg res pw gen gs genus
  intro F E _ _ _ _ _ C t _ _ _ D u _ _ _ p X f i
  intro hpb hmodel hg
  letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton t
  letI : Algebra F C.functionField := alg t
  letI : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton u
  letI : Algebra E D.functionField := alg u
  have hD := fun m hm => hFS E D u X f i m hmodel hm
  have hreg : ∀ m, 0 < m → (⨅ (y : D) (_ : y ∉ (∅ : Set D)), Submodule.span E {ω : TensorPower D.functionField m (KaehlerDifferential E D.functionField) | let A := (algebraMap (D.presheaf.stalk y) D.functionField).range; ∃ c ∈ A, ∃ u : Fin m → D.functionField, (∀ j, u j ∈ A) ∧ ω = c • PiTensorProduct.tprod D.functionField (fun j => KaehlerDifferential.D E D.functionField (u j))}) = PluriRank.regPluri E D m := by
    intro m _
    simp only [Set.mem_empty_iff_false, not_false_eq_true, iInf_pos]
    rfl
  have hrank : ∀ m, 0 < m → _ := fun m hm => by
    have h1 := PluriRank.B1_rank _ (hD m hm).1
    rw [(hD m hm).2, hreg m hm, PluriRank.B2_baseChange F E C t D u p m hpb] at h1
    exact h1
  obtain ⟨hFF, hpl⟩ := PluriRank.B4a_toFF F C t
  have hg1 : Module.finrank F (PluriRank.regPluri F C 1) = genus C := PluriRank.B3_one F C
  refine ⟨?_, fun m hm => ?_⟩
  · rw [hrank 1 one_pos, hg1]
  · rw [hrank m (by omega), ← hg1, hpl m (by omega), hpl 1 one_pos]
    rw [← hg1, hpl 1 one_pos] at hg
    exact PluriRank.B4b_RR F C.functionField hFF hg m hm
