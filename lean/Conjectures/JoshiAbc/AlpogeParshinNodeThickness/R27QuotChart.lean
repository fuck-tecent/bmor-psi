import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26BaseChart
import Mathlib.RingTheory.Ideal.Quotient.Operations

open AlgebraicGeometry CategoryTheory Limits GoldbachNode

namespace ParshinThickness

variable {R S : Type} [CommRing R] [CommRing S]
variable (g : R →+* S) (I : Ideal R) (J : Ideal S) (eqI : I.map g = J)

noncomputable abbrev onQuotients : R ⧸ I →+* S ⧸ J :=
  Ideal.quotientMap J g (Ideal.map_le_iff_le_comap.mp eqI.le)

private abbrev QuotCoc := PushoutCocone (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom g)

private noncomputable def extendQuot (s : QuotCoc g I) : S ⧸ J →+* s.pt :=
  Ideal.Quotient.lift J s.inr.hom (by
    change J ≤ RingHom.ker s.inr.hom
    rw [← eqI, Ideal.map_le_iff_le_comap]
    intro a ha
    change s.inr.hom (g a) = 0
    have h := congrArg (fun j : CommRingCat.of R ⟶ s.pt => j.hom a) s.condition
    change s.inl.hom (Ideal.Quotient.mk I a) = s.inr.hom (g a) at h
    rw [← h, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])

theorem quotients_pushout : IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom g)
    (CommRingCat.ofHom (onQuotients g I J eqI)) (CommRingCat.ofHom (Ideal.Quotient.mk J)) where
  w := rfl
  isColimit' := ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom (extendQuot g I J eqI s))
    (fun s => CommRingCat.hom_ext <| RingHom.ext fun x => by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (congrArg (fun j : CommRingCat.of R ⟶ s.pt => j.hom a) s.condition).symm)
    (fun _ => rfl)
    (fun s m _ hr => CommRingCat.hom_ext <| RingHom.ext fun x => by
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (fun j : CommRingCat.of S ⟶ s.pt => j.hom a) hr)⟩

theorem etale_spec_quotient [Etale (Spec.map (CommRingCat.ofHom g))] :
    Etale (Spec.map (CommRingCat.ofHom (onQuotients g I J eqI))) := by
  have pb := isPullback_SpecMap_of_isPushout _ _ _ _ (quotients_pushout g I J eqI)
  exact MorphismProperty.of_isPullback (P := @Etale) pb.flip inferInstance

/-- A common étale chart of the two ambient surfaces induces a chart of their
curve sections whenever the two fibre equations define the same ideal. -/
theorem node_of_ambient_chart {A T : Type} [CommRing A] [CommRing T] [Algebra A R]
    (b : A) (l : R →+* T) (r : MvPolynomial (Fin 2) A →+* T)
    [Etale (Spec.map (CommRingCat.ofHom l))] [Etale (Spec.map (CommRingCat.ofHom r))]
    (compat : l.comp (algebraMap A R) = r.comp MvPolynomial.C)
    (I : Ideal R) (J : Ideal T) (h₁ : I.map l = J) (h₂ : (nodeIdeal b).map r = J)
    (z : PrimeSpectrum (T ⧸ J))
    (hc : ∀ i, Ideal.Quotient.mk J (r (MvPolynomial.X i)) ∈ z.asIdeal) :
    Node (Spec.map (CommRingCat.ofHom (algebraMap A (R ⧸ I))))
      (Spec.map (CommRingCat.ofHom (onQuotients l I J h₁)) z) b := by
  refine ⟨Spec (.of (T ⧸ J)), Spec.map (CommRingCat.ofHom (onQuotients l I J h₁)),
    Spec.map (CommRingCat.ofHom (onQuotients r (nodeIdeal b) J h₂)), z,
    etale_spec_quotient .., etale_spec_quotient .., ?_, rfl, hc⟩
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact congrArg (Ideal.Quotient.mk J) (DFunLike.congr_fun compat a)

end ParshinThickness
