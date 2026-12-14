import Conjectures.Erdos.MerelFrobeniusDegree.D01
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Noetherian

-- Intersection.FamilyDegree
section

/-!
# Flatness of regular intersections in a family

The local algebra of Stacks 00MG. We use the equational criterion for flatness,
Noetherian induction on ideals of the base and Nakayama's lemma. The ambient
local algebra need not be finite as a module over the base.
-/

namespace MerelFD.Intersection

open RingTheory.Sequence IsLocalRing
open scoped Pointwise

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A flat extension commutes with taking the ideal quotient by one element. -/
theorem map_colon_singleton [IsNoetherianRing R] [Module.Flat R S] (I : Ideal R) (a : R) :
    (I.colon {a}).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon {algebraMap R S a} := by
  let φ := algebraMap R S
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro r hr
    change φ r ∈ (I.map φ).colon {φ a}
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    exact Ideal.mem_map_of_mem φ (Submodule.mem_colon_singleton.mp hr)
  intro w hw
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hw
  obtain ⟨n, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  rw [Ideal.submodule_span_eq] at hf
  rw [← hf, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, hc⟩ := hw
  let u : Option (Fin n) → R := fun i => Option.elim i a (fun j => -f j)
  let v : Option (Fin n) → S := fun i => Option.elim i w c
  have hrel : ∑ i, u i • v i = 0 := by
    simp only [Fintype.sum_option, u, v, Option.elim_none, Option.elim_some,
      Algebra.smul_def, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← hc]
    simp only [Function.comp_apply, mul_comm, add_neg_cancel]
  obtain ⟨k, b, y, hv, hu⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  change v none ∈ _
  rw [hv none]
  apply Ideal.sum_mem
  intro j _
  have hj := hu j
  simp only [Fintype.sum_option, u, Option.elim_none, Option.elim_some, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hj
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_right
  apply Ideal.mem_map_of_mem
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hj, ← hf]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ Ideal.mem_span_range_self)

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  [IsLocalHom (algebraMap R S)]

/-- If x acts injectively on the closed fibre, it acts injectively modulo
every extended ideal. The induction step uses I + (a) and (I : a) for a in
the maximal ideal outside I. When (I : a) = I, Nakayama kills the kernel. -/
theorem regular_mod_map [Module.Flat R S] (x : S)
    (hx : IsSMulRegular (S ⧸ (maximalIdeal R).map (algebraMap R S)) x) (I : Ideal R) :
    IsSMulRegular (S ⧸ I.map (algebraMap R S)) x := by
  let φ := algebraMap R S
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases ht : I = ⊤
    · rw [ht, Ideal.map_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
      exact fun _ _ => Submodule.mem_top
    by_cases hm : I = maximalIdeal R
    · rwa [hm]
    obtain ⟨a, ha, haI⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne (le_maximalIdeal ht) hm)
    let D := Ideal.map φ I
    let N := D.colon {x}
    have hN : N ≤ D := by
      apply Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal S)
        N.fg_of_isNoetherianRing (le_of_eq (ringJacobson_eq_maximalIdeal S).symm)
      intro y hy
      have hxy : y * x ∈ D := Submodule.mem_colon_singleton.mp hy
      have hj : I < Ideal.span {a} ⊔ I := by
        refine lt_of_le_of_ne le_sup_right fun e => haI ?_
        exact e.symm ▸ (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton a)) :
          a ∈ Ideal.span {a} ⊔ I)
      have hy' : y ∈ (Ideal.span {a} ⊔ I).map φ :=
        mem_of_isSMulRegular_quotient_of_smul_mem (ih _ hj)
          (by rw [smul_eq_mul, mul_comm]; exact Ideal.map_mono hj.le hxy)
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hy'
      obtain ⟨z, u, hu, rfl⟩ := Ideal.mem_span_singleton_sup.mp hy'
      have hz : z * x ∈ (I.colon {a}).map φ := by
        rw [map_colon_singleton, Submodule.mem_colon_singleton, smul_eq_mul, mul_right_comm]
        rw [add_mul] at hxy
        exact (D.add_mem_iff_left (D.mul_mem_right x hu)).mp hxy
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left hu)
      rcases (Ideal.le_colon (I := I) (S := {a})).eq_or_lt with he | hlt
      · rw [← he] at hz
        have hz' : z ∈ N := Submodule.mem_colon_singleton.mpr hz
        rw [mul_comm]
        exact Submodule.mem_sup_right (Submodule.smul_mem_smul (map_nonunit φ a ha) hz')
      · have hz' : z ∈ (I.colon {a}).map φ :=
          mem_of_isSMulRegular_quotient_of_smul_mem (ih _ hlt)
            (by rw [smul_eq_mul, mul_comm]; exact hz)
        rw [map_colon_singleton] at hz'
        exact Submodule.mem_sup_left (Submodule.mem_colon_singleton.mp hz')
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro y hy
    exact hN (Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact hy))

/-- The one-equation case of the fibre criterion. Lift a relation from S/(x)
to S. Injectivity of x modulo the coefficient ideal makes the error divisible
by x with coefficients in that same ideal, so the lifts can be corrected. -/
theorem flat_quotient_of_regular_fibre [Module.Flat R S] (x : S)
    (hx : IsSMulRegular (S ⧸ (maximalIdeal R).map (algebraMap R S)) x) :
    Module.Flat R (S ⧸ Ideal.span {x}) := by
  let π := Ideal.Quotient.mkₐ R (Ideal.span {x})
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v hv
  choose y hy using fun i => Ideal.Quotient.mkₐ_surjective R (Ideal.span {x}) (v i)
  have hm : ∑ i, f i • y i ∈ Ideal.span {x} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (∑ i, f i • y i) = 0
    simp only [map_sum, map_smul, π, hy, hv]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
  let I := Ideal.span (Set.range f)
  have hz' : z ∈ I.map (algebraMap R S) := by
    apply mem_of_isSMulRegular_quotient_of_smul_mem (regular_mod_map x hx I)
    rw [smul_eq_mul, ← hz]
    exact Ideal.sum_mem _ fun i _ => by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ Ideal.mem_span_range_self)
  unfold I at hz'
  rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨c, hc⟩ := hz'
  let w (i : Fin n) := y i - x * c i
  have hw : ∑ i, f i • w i = 0 := by
    simp only [w, smul_sub, Finset.sum_sub_distrib, hz]
    rw [← hc, Finset.mul_sum]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl fun i _ => by
      rw [Algebra.smul_def, Function.comp_apply, mul_comm (algebraMap R S (f i)), mul_assoc]
  obtain ⟨k, a, b, hw', ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hw
  refine ⟨k, a, fun j => π (b j), fun i => ?_, ha⟩
  have hπ : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
  have hi : π (w i) = v i := by
    unfold w
    rw [map_sub, map_mul, hπ, zero_mul, sub_zero]
    exact hy i
  rw [← hi, hw' i, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul π _ _

/-- Injectivity on the closed fibre lifts to the ambient local ring. -/
theorem regular_of_regular_fibre [Module.Flat R S] (x : S)
    (hx : IsSMulRegular (S ⧸ (maximalIdeal R).map (algebraMap R S)) x) :
    IsSMulRegular S x := by
  have h := regular_mod_map x hx ⊥
  rw [Ideal.map_bot] at h
  exact ((AlgEquiv.quotientBot S S).toLinearEquiv.isSMulRegular_congr x).mp h

omit [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalHom (algebraMap R S)] in
/-- Forming the fibre and imposing the previous equations commute. -/
private theorem regular_fibre_swap (J : Ideal S) (x : S)
    (h : IsSMulRegular ((S ⧸ (maximalIdeal R).map (algebraMap R S)) ⧸
      (J • ⊤ : Submodule S (S ⧸ (maximalIdeal R).map (algebraMap R S)))) x) :
    IsSMulRegular ((S ⧸ J) ⧸ (maximalIdeal R).map (algebraMap R (S ⧸ J)))
      (Ideal.Quotient.mk J x) := by
  let I := (maximalIdeal R).map (algebraMap R S)
  let e := (DoubleQuot.quotQuotEquivCommₐ S I J).toLinearEquiv
  rw [Ideal.smul_top_eq_map] at h
  rw [IsScalarTower.algebraMap_eq R S (S ⧸ J), ← Ideal.map_map]
  exact (e.isSMulRegular_congr x).mp h

/-- Adding one equation after an arbitrary initial segment. -/
private theorem flat_more_cut (J : Ideal S) (x : S) [Module.Flat R (S ⧸ J)]
    (h : IsSMulRegular ((S ⧸ (maximalIdeal R).map (algebraMap R S)) ⧸
      (J • ⊤ : Submodule S (S ⧸ (maximalIdeal R).map (algebraMap R S)))) x) :
    IsSMulRegular (S ⧸ J) x ∧ Module.Flat R (S ⧸ J ⊔ Ideal.span {x}) := by
  let π := Ideal.Quotient.mk J
  let e := (DoubleQuot.quotQuotEquivQuotSupₐ R J (Ideal.span {x})).symm.toLinearEquiv
  suffices H : IsSMulRegular (S ⧸ J) x ∧ Module.Flat R ((S ⧸ J) ⧸ (Ideal.span {x}).map π) by
    have : Module.Flat R ((S ⧸ J) ⧸ (Ideal.span {x}).map (Ideal.Quotient.mkₐ R J)) := H.2
    exact ⟨H.1, Module.Flat.of_linearEquiv e⟩
  rw [Ideal.map_span, Set.image_singleton]
  rcases subsingleton_or_nontrivial (S ⧸ J) with h0 | h0
  · refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    apply Module.Flat.of_forall_isTrivialRelation
    intro n f v _
    exact ⟨0, 0, 0, fun _ => Subsingleton.elim _ _, fun j => Fin.elim0 j⟩
  have := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R (S ⧸ J)) := RingHom.isLocalHom_comp π (algebraMap R S)
  have h' := regular_fibre_swap J x h
  exact ⟨regular_of_regular_fibre (π x) h', flat_quotient_of_regular_fibre (π x) h'⟩

/-- Successive regular cuts on the fibre lift and give a flat quotient.
The weak version includes empty intersections and possible unit equations. -/
theorem flat_cut_of_weaklyRegular_fibre [Module.Flat R S] (xs : List S)
    (h : IsWeaklyRegular (S ⧸ (maximalIdeal R).map (algebraMap R S)) xs) :
    IsWeaklyRegular S xs ∧ Module.Flat R (S ⧸ Ideal.ofList xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [Ideal.ofList_nil]
    exact ⟨.nil _ _, Module.Flat.of_linearEquiv (AlgEquiv.quotientBot R S).toLinearEquiv⟩
  | append_singleton xs x ih =>
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at h
    obtain ⟨hxs, hf⟩ := ih h.1
    have hs := flat_more_cut (R := R) (Ideal.ofList xs) x h.2
    rw [weaklyRegular_append_iff_quot, isWeaklyRegular_singleton_iff,
      Ideal.ofList_append, Ideal.ofList_singleton]
    exact ⟨⟨hxs, hs.1⟩, hs.2⟩

/-- Stacks 00MG. A regular sequence after reduction modulo the maximal
ideal of the base is regular upstairs, and its quotient is flat over the base. -/
theorem flat_cut_of_regular_fibre [Module.Flat R S] (xs : List S)
    (h : RingTheory.Sequence.IsRegular (S ⧸ (maximalIdeal R).map (algebraMap R S))
      (xs.map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))))) :
    RingTheory.Sequence.IsRegular S xs ∧ Module.Flat R (S ⧸ Ideal.ofList xs) := by
  let I := (maximalIdeal R).map (algebraMap R S)
  have hw : IsWeaklyRegular (S ⧸ I) xs :=
    (isWeaklyRegular_map_algebraMap_iff (S := S ⧸ I) _ xs).mp h.1
  obtain ⟨hxs, hf⟩ := flat_cut_of_weaklyRegular_fibre (R := R) xs hw
  refine ⟨⟨hxs, ?_⟩, hf⟩
  rw [smul_eq_mul, Ideal.mul_top]
  intro ht
  apply h.2
  rw [← Ideal.map_ofList, ← ht, Ideal.map_top, smul_eq_mul, Ideal.top_mul]

/-- A presentation by fibrewise regular equations gives flatness of the actual
local algebra, without requiring it to be definitionally a quotient. -/
theorem flat_of_regular_presentation [Module.Flat R S]
    {T : Type*} [CommRing T] [Algebra R T] (π : S →ₐ[R] T) (hs : Function.Surjective π)
    (xs : List S) (hk : RingHom.ker π = Ideal.ofList xs)
    (h : IsWeaklyRegular (S ⧸ (maximalIdeal R).map (algebraMap R S)) xs) :
    Module.Flat R T := by
  have := (flat_cut_of_weaklyRegular_fibre (R := R) xs h).2
  let e := (Ideal.quotientKerAlgEquivOfSurjective hs).symm.trans (Ideal.quotientEquivAlgOfEq R hk)
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

end MerelFD.Intersection

end

-- Intersection.FamilyDegreeRank
section

/-!
# Comparing the degrees of two finite intersection fibres

A local presentation records the ambient flat local ring and the cutting
equations, not flatness of the cut. Apply the local criterion to the stalks
and use the rank of a finite flat family to compare the two weighted degrees.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingTheory.Sequence

universe u

/-- Local equations for a stalk map. The presentation is over the actual base
stalk and the equations need only be weakly regular on the closed fibre. -/
def HasRegularPresentation {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R]
    (g : R →+* T) : Prop :=
  let _ : Algebra R T := g.toAlgebra
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : IsLocalRing S)
    (_ : IsNoetherianRing S) (_ : IsLocalHom (algebraMap R S)) (_ : Module.Flat R S)
    (π : S →ₐ[R] T) (xs : List S), Function.Surjective π ∧
      RingHom.ker π = Ideal.ofList xs ∧
      IsWeaklyRegular (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) xs

theorem flat_of_presentation {R T : Type u} [CommRing R] [CommRing T] [IsLocalRing R]
    [IsNoetherianRing R] {g : R →+* T} (h : HasRegularPresentation g) : g.Flat := by
  let _ : Algebra R T := g.toAlgebra
  obtain ⟨S, hS, hA, hL, hN, hφ, hf, π, xs, hπ, hk, hr⟩ := h
  exact flat_of_regular_presentation π hπ xs hk hr

variable {Z B : Scheme.{u}}

/-- Apply the local fibre criterion everywhere on the chosen open family. -/
theorem flat_family_of_stalk_presentations [IsLocallyNoetherian B] (f : Z ⟶ B)
    (h : ∀ z : Z, HasRegularPresentation (f.stalkMap z).hom) : Flat f := by
  rw [Flat.iff_flat_stalkMap]
  exact fun z => flat_of_presentation (h z)

/-- The length-weighted degree of an affine fibre is the rank at its parameter.
The residue field used to describe the point can be further extended. -/
theorem cycleDegree_of_pullback (f : Z ⟶ B) [Flat f] [IsFinite f]
    {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    (t : Spec (.of K) ⟶ B) (i : Spec (.of A) ⟶ Z)
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap K A))) f t)
    (p : PrimeSpectrum K) :
    cycleDegree K A = (f.finrank (t p) : ℕ∞) := by
  rw [cycleDegree_eq_finrank, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ h p,
    Scheme.Hom.finrank_SpecMap_algebraMap K A p, Module.rankAtStalk_eq_finrank_of_free]
  rfl

/-- Compare fibres even at points rational over different fields. -/
theorem cycleDegree_eq_of_preconnected (f : Z ⟶ B) [PreconnectedSpace B]
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    {K L A C : Type u} [Field K] [Field L] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra L C] [Module.Finite K A] [Module.Finite L C]
    {t : Spec (.of K) ⟶ B} {s : Spec (.of L) ⟶ B}
    {i : Spec (.of A) ⟶ Z} {j : Spec (.of C) ⟶ Z}
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap K A))) f t)
    (h' : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap L C))) f s) :
    cycleDegree K A = cycleDegree L C := by
  rw [cycleDegree_of_pullback f t i h (IsLocalRing.closedPoint K),
    cycleDegree_of_pullback f s j h' (IsLocalRing.closedPoint L),
    f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace (t (IsLocalRing.closedPoint K))
      (s (IsLocalRing.closedPoint L))]

/-- Rank is unchanged on passing to a smaller open. Only the larger
restriction needs to be finite and flat. -/
theorem finrank_restrict_le (f : Z ⟶ B) {W U : B.Opens} (e : W ≤ U)
    [Flat (f ∣_ U)] [IsFinite (f ∣_ U)] (z : W) :
    (f ∣_ W).finrank z = (f ∣_ U).finrank (B.homOfLE e z) := by
  have h : IsPullback (Z.homOfLE (f.preimage_mono e)) (f ∣_ W) (f ∣_ U) (B.homOfLE e) := by
    refine IsPullback.of_right ?_ (morphismRestrict_homOfLE f W U e).symm
      (isPullback_morphismRestrict f U).flip
    simpa only [Scheme.homOfLE_ι] using (isPullback_morphismRestrict f W).flip
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ h z

/-- The comparison needs no finiteness or flatness off the two neighbourhoods.
A point in their overlap need not be rational over the ground field. -/
theorem finrank_eq_of_two_opens [PreirreducibleSpace B] (f : Z ⟶ B)
    (U V : B.Opens) [Flat (f ∣_ U)] [Flat (f ∣_ V)]
    [IsFinite (f ∣_ U)] [IsFinite (f ∣_ V)]
    [LocallyOfFinitePresentation (f ∣_ U)] [LocallyOfFinitePresentation (f ∣_ V)]
    (u : U) (v : V) : (f ∣_ U).finrank u = (f ∣_ V).finrank v := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.2 V.2 ⟨u.val, u.property⟩ ⟨v.val, v.property⟩
  let z : ↥(U ⊓ V) := ⟨x, hx⟩
  have : PreirreducibleSpace U.toScheme := U.ι.isOpenEmbedding.preirreducibleSpace
  have : PreirreducibleSpace V.toScheme := V.ι.isOpenEmbedding.preirreducibleSpace
  calc
    _ = (f ∣_ U).finrank (B.homOfLE inf_le_left z) :=
      (f ∣_ U).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _
    _ = (f ∣_ (U ⊓ V)).finrank z := (finrank_restrict_le f inf_le_left z).symm
    _ = (f ∣_ V).finrank (B.homOfLE inf_le_right z) := finrank_restrict_le f inf_le_right z
    _ = _ := (f ∣_ V).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

/-- Application to two endpoint charts in a possibly singular family.
Only the ambient local algebras in the presentations are assumed flat. -/
theorem cycleDegree_eq_of_regular_opens [PreirreducibleSpace B] [IsLocallyNoetherian B]
    (f : Z ⟶ B) (U V : B.Opens) [IsFinite (f ∣_ U)] [IsFinite (f ∣_ V)]
    (hU : ∀ z, HasRegularPresentation ((f ∣_ U).stalkMap z).hom)
    (hV : ∀ z, HasRegularPresentation ((f ∣_ V).stalkMap z).hom)
    {K L A C : Type u} [Field K] [Field L] [CommRing A] [CommRing C]
    [Algebra K A] [Algebra L C] [Module.Finite K A] [Module.Finite L C]
    {t : Spec (.of K) ⟶ U.toScheme} {s : Spec (.of L) ⟶ V.toScheme}
    {i : Spec (.of A) ⟶ (f ⁻¹ᵁ U).toScheme} {j : Spec (.of C) ⟶ (f ⁻¹ᵁ V).toScheme}
    (h : IsPullback i (Spec.map (CommRingCat.ofHom (algebraMap K A))) (f ∣_ U) t)
    (h' : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap L C))) (f ∣_ V) s) :
    cycleDegree K A = cycleDegree L C := by
  have := flat_family_of_stalk_presentations (f ∣_ U) hU
  have := flat_family_of_stalk_presentations (f ∣_ V) hV
  have : LocallyOfFinitePresentation (f ∣_ U) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (f ∣_ V) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [cycleDegree_of_pullback _ t i h (IsLocalRing.closedPoint K),
    cycleDegree_of_pullback _ s j h' (IsLocalRing.closedPoint L)]
  exact congrArg (Nat.cast : ℕ → ℕ∞) (finrank_eq_of_two_opens f U V _ _)

section Affine

open scoped TensorProduct
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]

/-- On a single affine base, test only the local rings over the specified
parameter. Maximal ideals of the finite algebra over Rₚ lie over its closed point. -/
def RegularOver (p : PrimeSpectrum R) : Prop :=
  let Rp := Localization.AtPrime p.asIdeal
  ∀ (q : Ideal (Rp ⊗[R] S)) [q.IsMaximal],
    HasRegularPresentation (R := Rp) (T := Localization.AtPrime q)
      (algebraMap Rp (Localization.AtPrime q))

/-- Pointwise regular equations suffice to put the parameter in the open
free locus, with no assumption on the other fibres. -/
theorem mem_freeLocus_of_regularOver (p : PrimeSpectrum R) (h : RegularOver S p) :
    p ∈ Module.freeLocus R S := by
  let Rp := Localization.AtPrime p.asIdeal
  let A := Rp ⊗[R] S
  have : Module.Flat Rp A := by
    refine Module.flat_of_isLocalized_maximal A A
      (fun q _ => Localization.AtPrime q)
      (fun q _ => Algebra.linearMap A (Localization.AtPrime q)) ?_
    intro q hq
    exact RingHom.flat_algebraMap_iff.mp (flat_of_presentation (h q))
  rw [Module.mem_freeLocus_iff_tensor p Rp]
  exact Module.free_of_flat_of_isLocalRing

omit [IsNoetherianRing R] in
/-- Specialize the rank formula on the free locus alone. The tensor comparison
adapts Andrew Yang's `Module.rankAtStalk_eq` (Mathlib, Apache-2.0, revision
fc4f59e, RingTheory/Spectrum/Prime/FreeLocus.lean) to a single free stalk. -/
theorem fibreDegree_eq_rankAtStalk (p : PrimeSpectrum R) (h : p ∈ Module.freeLocus R S) :
    cycleDegree p.asIdeal.ResidueField (p.asIdeal.Fiber S) =
      (Module.rankAtStalk (R := R) S p : ℕ∞) := by
  let k := p.asIdeal.ResidueField
  let Rp := Localization.AtPrime p.asIdeal
  have : Module.Free Rp (Rp ⊗[R] S) := (Module.mem_freeLocus_iff_tensor p Rp).mp h
  let e : k ⊗[Rp] (Rp ⊗[R] S) ≃ₗ[k] k ⊗[R] S :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange _ _ _ _ _
  rw [cycleDegree_eq_finrank, ← e.finrank_eq, Module.finrank_baseChange,
    Module.rankAtStalk_eq_finrank_tensorProduct]

/-- It is enough to verify regular equations at the two endpoint fibres in a
finite affine family over a Noetherian irreducible base. -/
theorem cycleDegree_eq_of_regularOver [PreirreducibleSpace (PrimeSpectrum R)]
    (p q : PrimeSpectrum R) (hp : RegularOver S p) (hq : RegularOver S q) :
    cycleDegree p.asIdeal.ResidueField (p.asIdeal.Fiber S) =
      cycleDegree q.asIdeal.ResidueField (q.asIdeal.Fiber S) := by
  have := Module.finitePresentation_of_finite R S
  have hp' := mem_freeLocus_of_regularOver S p hp
  have hq' := mem_freeLocus_of_regularOver S q hq
  have : PreirreducibleSpace (Module.freeLocus R S) :=
    (Module.isOpen_freeLocus (R := R) (M := S)).isOpenEmbedding_subtypeVal.preirreducibleSpace
  rw [fibreDegree_eq_rankAtStalk S p hp', fibreDegree_eq_rankAtStalk S q hq']
  exact congrArg (Nat.cast : ℕ → ℕ∞)
    (Module.isLocallyConstant_rankAtStalk_freeLocus.apply_eq_of_preconnectedSpace
      ⟨p, hp'⟩ ⟨q, hq'⟩)

end Affine

end MerelFD.Intersection

end
