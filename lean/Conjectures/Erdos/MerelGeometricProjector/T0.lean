import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D5

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {K E D₀ Ω : Type} [Field K] [Field E] [Field D₀] [Field Ω]

lemma epi_field (F E : Type) [Field F] [Field E] [Algebra F E]
    (h : Epi (CommRingCat.ofHom (algebraMap F E))) : Function.Surjective (algebraMap F E) := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:E) ≠ 0)
  intro x
  refine ⟨l x,?_⟩
  have ht := (Algebra.isEpi_iff_forall_one_tmul_eq F E).mp
    (CommRingCat.epi_iff_epi.mp h) x
  have hm := congrArg (fun t => TensorProduct.lid F E
    (TensorProduct.map l (LinearMap.id : E →ₗ[F] E) t)) ht
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    hl, Algebra.smul_def, map_one, one_mul, mul_one] using hm.symm

def Together (u : CommRingCat.of K ⟶ CommRingCat.of E)
    (v : CommRingCat.of D₀ ⟶ CommRingCat.of E) : Prop :=
  ∀ {A : CommRingCat.{0}} (f g : CommRingCat.of E ⟶ A),
    u ≫ f = u ≫ g → v ≫ f = v ≫ g → f = g

lemma algebraic_joint (u : CommRingCat.of K ⟶ CommRingCat.of E)
    (v : CommRingCat.of D₀ ⟶ CommRingCat.of E) (h : Together u v)
    (hv : ∀ V : ValuationSubring E, (∀ x : K, u x ∈ V) → ∀ y : D₀, v y ∈ V) :
    let _ := u.hom.toAlgebra; Algebra.IsAlgebraic K E := by
  let _ := u.hom.toAlgebra
  let F := algebraicClosure K E
  let e : K ≃+* u.hom.range := RingEquiv.ofBijective u.hom.rangeRestrict
    ⟨fun _ _ h => u.hom.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  have hd (y : D₀) : v y ∈ F := by
    have hi : IsIntegral u.hom.range (v y) := integral_by_tests _ _ fun V hV =>
      hv V (fun x => hV ⟨x,rfl⟩) y
    exact mem_algebraicClosure_iff'.mpr
      ((e.isIntegral_iff (S := E) (RingHom.ext fun _ => rfl) (v y)).mpr hi)
  let d : CommRingCat.of D₀ ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (v.hom.codRestrict F.toSubring hd)
  have hep : Epi (CommRingCat.ofHom (algebraMap F E)) := by
    refine ⟨fun {A} f g he => h f g ?_ ?_⟩
    · exact congrArg (fun c => CommRingCat.ofHom (algebraMap K F) ≫ c) he
    · exact congrArg (fun c => d ≫ c) he
  refine ⟨fun x => mem_algebraicClosure_iff.mp ?_⟩
  obtain ⟨t,rfl⟩ := epi_field F E hep x
  exact t.property

lemma finite_embeddings [Algebra K E] [Algebra.IsAlgebraic K E]
    [Algebra K Ω] [IsAlgClosed Ω] [Algebra.EssFiniteType K E] :
    Finite (E →ₐ[K] Ω) := by
  classical
  let I := Algebra.EssFiniteType.finset K E
  let A (x : I) := Set.range (fun f : E →ₐ[K] Ω => f x.val)
  have h (x : I) : (A x).Finite := by
    unfold A
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly]
    exact Polynomial.rootSet_finite _ _
  let _ (x : I) : Finite (A x) := h x
  let c : (E →ₐ[K] Ω) → ∀ x : I, A x := fun f x => ⟨f x.val, f, rfl⟩
  apply Finite.of_injective c
  intro f g hfg
  apply Algebra.EssFiniteType.algHom_ext
  intro x hx
  exact congrArg Subtype.val (congrFun hfg ⟨x,hx⟩)

end
end MGPAuxMerelDifferential.Trace
