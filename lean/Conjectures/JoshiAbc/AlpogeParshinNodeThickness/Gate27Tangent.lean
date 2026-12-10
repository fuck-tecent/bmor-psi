import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26JacobianIdeal
import Mathlib.LinearAlgebra.Isomorphisms

open MvPolynomial

namespace ParshinThickness

variable {R U K σ : Type*} [CommRing R] [CommRing U] [CommRing K]
  [Algebra R U] [Algebra R K] [Algebra U K] [IsScalarTower R U K] [Fintype σ]

noncomputable def direction (g : MvPolynomial σ R →ₐ[R] K) (v : σ → K) :
    MvPolynomial σ R →ₗ[R] K :=
  ∑ i, v i • g.toLinearMap.comp (pderiv i).toLinearMap

theorem direction_apply (g : MvPolynomial σ R →ₐ[R] K) (v : σ → K) (p : MvPolynomial σ R) :
    direction g v p = ∑ i, v i * g (pderiv i p) := by simp [direction]

theorem direction_mul (g : MvPolynomial σ R →ₐ[R] K) (v : σ → K) (p q : MvPolynomial σ R) :
    direction g v (p*q) = g p * direction g v q + g q * direction g v p := by
  simp only [direction_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tangent_zero_of_unramified_quotient (f : MvPolynomial σ R →ₐ[R] U)
    (hf : Function.Surjective f) (T : Set (MvPolynomial σ R))
    (hker : Ideal.span T = RingHom.ker f.toRingHom) [Algebra.FormallyUnramified R U]
    (v : σ → K) (hT : ∀ p ∈ T, direction ((IsScalarTower.toAlgHom R U K).comp f) v p = 0) :
    v = 0 := by
  classical
  let g := (IsScalarTower.toAlgHom R U K).comp f
  let d := direction g v
  have hkill : ∀ p ∈ Ideal.span T, d p = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp => exact hT p hp
    | zero => exact map_zero d
    | add p q _ _ hp hq => rw [map_add, hp, hq, zero_add]
    | smul p q hq hdq =>
      have hfq : f q = 0 := show q ∈ RingHom.ker f.toRingHom from hker ▸ hq
      have hgq : g q = 0 := by change algebraMap U K (f q) = 0; rw [hfq, map_zero]
      change direction g v (p*q) = 0
      rw [direction_mul, hgq, hdq, zero_mul, mul_zero, zero_add]
  have hh : LinearMap.ker f.toLinearMap ≤ LinearMap.ker d := fun p hp =>
    hkill p (hker.symm ▸ (show p ∈ RingHom.ker f.toRingHom from hp))
  let l := f.toLinearMap.liftOfSurjective hf ⟨d,hh⟩
  have hl (p : MvPolynomial σ R) : l (f p) = d p :=
    LinearMap.equivOfSurjective_apply hf hh
  let D : Derivation R U K := {
    toLinearMap := l
    map_one_eq_zero' := by
      rw [← map_one f, hl]
      simp [d, direction_apply]
    leibniz' := by
      intro a b
      obtain ⟨p,rfl⟩ := hf a
      obtain ⟨q,rfl⟩ := hf b
      change l (f p * f q) = f p • l (f q) + f q • l (f p)
      rw [← map_mul, hl, hl, hl, Algebra.smul_def, Algebra.smul_def]
      exact direction_mul g v p q }
  have hz (p : MvPolynomial σ R) : d p = 0 := by
    rw [← hl]
    change D (f p) = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D]
    rw [Subsingleton.elim (KaehlerDifferential.D R U (f p)) 0, map_zero]
  funext i
  simpa [d, direction_apply, pderiv_X, Pi.single_apply, eq_comm] using hz (X i)

section Chart
variable {A B F : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra A B] [Algebra A F] {n : ℕ}

noncomputable def minorPolynomial27 (P : Algebra.Presentation A B (Fin (n+1)) (Fin n))
    (j : Fin (n+1)) : MvPolynomial (Fin (n+1)) A :=
  (Matrix.of fun (i t : Fin n) => pderiv (j.succAbove t) (P.relation i)).det

theorem tangent_zero_of_chart_minor_derivatives (P : Algebra.Presentation A B (Fin (n+1)) (Fin n))
    (q : B →ₐ[A] F) (hq : ∀ j, q (maximalMinor P j) = 0)
    (hun : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P))))
    (v : Fin (n+1) → F)
    (hr : ∀ i, direction (q.comp (aeval P.val)) v (P.relation i) = 0)
    (hm : ∀ j, direction (q.comp (aeval P.val)) v (minorPolynomial27 P j) = 0) : v = 0 := by
  let I := Ideal.span (Set.range (maximalMinor P))
  let U := B ⧸ I
  let a := aeval (R := A) P.val
  let f := (Ideal.Quotient.mkₐ A I).comp a
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp P.aeval_val_surjective
  have hIq : I ≤ RingHom.ker q.toRingHom := Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hq j)
  let q' : U →+* F := Ideal.Quotient.lift I q.toRingHom hIq
  let := q'.toAlgebra
  have : IsScalarTower A U F := IsScalarTower.of_algebraMap_eq (R := A) (S := U) (A := F)
    (fun r => (q.commutes r).symm)
  have : Algebra.FormallyUnramified A U := hun
  let J := Ideal.span (Set.range (minorPolynomial27 P))
  have hI : J.map a.toRingHom = I := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK : RingHom.ker f.toRingHom = I.comap a.toRingHom := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrel : RingHom.ker a.toRingHom = Ideal.span (Set.range P.relation) :=
    P.ker_eq_ker_aeval_val.symm.trans P.span_range_relation_eq_ker.symm
  have hker : Ideal.span (Set.range (minorPolynomial27 P) ∪ Set.range P.relation) =
      RingHom.ker f.toRingHom := by
    rw [hK, ← hI, Ideal.comap_map_of_surjective' a.toRingHom P.aeval_val_surjective,
      hrel, Ideal.span_union]
  apply tangent_zero_of_unramified_quotient f hf _ hker v
  rintro p (⟨j,rfl⟩ | ⟨i,rfl⟩)
  · exact hm j
  · exact hr i

end Chart
end ParshinThickness
