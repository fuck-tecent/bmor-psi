import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26JacobianIdeal
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnramCrit
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeUnramSmooth

/-!
# N3 assembly (PG4): `UnramStmt` from the node core
-/

open MvPolynomial

namespace ParshinFibre.NodeUnram

/-- The node core statement (N3). -/
def NodeCoreStmt : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (g : B) {m : ℕ}
    (Pr : Algebra.Presentation A (Localization.Away g) (Fin (m+2)) (Fin (m+1)))
    (Q : Ideal B) [Q.IsPrime] (_ : g ∉ Q) (_ : ParshinFibre.NodeSpec.GeomNodeAt A B Q),
    ∃ (L : Type) (_ : Field L) (σL : Localization.Away g →+* L),
      RingHom.ker σL = Q.map (algebraMap B (Localization.Away g)) ∧
      ∀ [Algebra (Localization.Away g) L] [Algebra A L]
        [IsScalarTower A (Localization.Away g) L],
        algebraMap (Localization.Away g) L = σL →
        ∀ D : Derivation A (Localization.Away g) L,
          (∀ j, D (ParshinThickness.maximalMinor Pr j) = 0) →
          (∀ j, σL (ParshinThickness.maximalMinor Pr j) = 0) → D = 0

theorem maximalMinor_zero {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (Pr : Algebra.Presentation A S (Fin 1) (Fin 0)) (j : Fin 1) :
    ParshinThickness.maximalMinor Pr j = 1 := by
  simp [ParshinThickness.maximalMinor]

theorem unramStmt_of_nodeCore (hcore : NodeCoreStmt) : ParshinFibre.NodeSpec.UnramStmt := by
  intro E A B _ _ _ _ _ _ _ _ hset g n Pr hpts
  obtain ⟨_, hfp⟩ := hset
  have hftB : Algebra.FiniteType A B := inferInstance
  set S := Localization.Away g
  set J : Ideal S := Ideal.span (Set.range (ParshinJacobian.descended Pr)) with hJ
  have hftS : Algebra.FiniteType A S := Pr.toGenerators.finiteType
  have hftT : Algebra.FiniteType A (S ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A J)
      (Ideal.Quotient.mkₐ_surjective A J)
  apply unram_of_derivations
  intro q _ D
  -- primes of `S` and `B`
  let mk : S →+* S ⧸ J := Ideal.Quotient.mk J
  let QS : Ideal S := q.comap mk
  have hQS : QS.IsPrime := Ideal.comap_isPrime mk q
  have hJQS : J ≤ QS := by
    intro x hx
    change mk x ∈ q
    rw [show mk x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q.zero_mem
  let Q : Ideal B := QS.comap (algebraMap B S)
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ QS
  have hg : g ∉ Q := by
    intro hgQ
    have hu : IsUnit (algebraMap B S g) := IsLocalization.Away.algebraMap_isUnit g
    exact hQS.ne_top (Ideal.eq_top_of_isUnit_mem _ hgQ hu)
  have hmap : Q.map (algebraMap B S) = QS :=
    IsLocalization.map_under (Submonoid.powers g) S QS
  rcases n with _ | m
  · exfalso
    have h1 : (1 : S) ∈ J := by
      have := ParshinThickness.signed_minor_on_coordinate Pr 0
      rw [maximalMinor_zero] at this
      simp only [Fin.val_zero, pow_zero, mul_one] at this
      rw [← this]
      exact Ideal.subset_span ⟨_, rfl⟩
    exact hQS.ne_top ((Ideal.eq_top_iff_one _).mpr (hJQS h1))
  have hJ' : J = Ideal.span (Set.range (ParshinThickness.maximalMinor Pr)) :=
    ParshinThickness.chart_ideal_eq_maximal_minors Pr (ParshinJacobian.descended Pr)
      (ParshinJacobian.descended_aeval Pr)
  have hminJ : ∀ j, ParshinThickness.maximalMinor Pr j ∈ J := fun j => by
    rw [hJ']; exact Ideal.subset_span ⟨j, rfl⟩
  rcases hpts Q hg with hs | hnode
  · exfalso
    obtain ⟨j, hj⟩ := smooth_minor_not_mem_core g Pr Q hg hs.2
    apply hj
    rw [hmap]
    exact hJQS (hminJ j)
  · obtain ⟨L, _, σL, hker, H⟩ := hcore g Pr Q hg hnode
    rw [hmap] at hker
    have hJker : J ≤ RingHom.ker σL := hker ▸ hJQS
    let _ : Algebra S L := σL.toAlgebra
    let _ : Algebra A L := (σL.comp (algebraMap A S)).toAlgebra
    have _ := IsScalarTower.of_algebraMap_eq (R := A) (S := S) (A := L) fun _ => rfl
    let _ : Algebra (S ⧸ J) L := (Ideal.Quotient.lift J σL hJker).toAlgebra
    have _ := IsScalarTower.of_algebraMap_eq (R := A) (S := S ⧸ J) (A := L) fun _ => rfl
    have _ := IsScalarTower.of_algebraMap_eq (R := S) (S := S ⧸ J) (A := L) fun _ => rfl
    refine derivations_zero_of_field A (S ⧸ J) q L ?_ ?_ D
    · ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker]
      change σL s = 0 ↔ s ∈ QS
      rw [← RingHom.mem_ker, hker]
    · intro D'
      have hD'' : D'.compAlgebraMap S = 0 := by
        refine H rfl _ (fun j => ?_) (fun j => hJker (hminJ j))
        change D' (mk (ParshinThickness.maximalMinor Pr j)) = 0
        rw [show mk (ParshinThickness.maximalMinor Pr j) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (hminJ j)]
        exact D'.map_zero
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (fun E : Derivation A S L => E s) hD''

end ParshinFibre.NodeUnram
