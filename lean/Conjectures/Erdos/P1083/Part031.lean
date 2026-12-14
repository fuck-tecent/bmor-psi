import Mathlib
import Conjectures.Erdos.P1083.Part019
import Conjectures.Erdos.P1083.Part027
import Conjectures.Erdos.P1083.Part029

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.Polynomials.HomogeneousListHistory
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open scoped BigOperators Classical
local instance ddLocal135x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u
variable {k σ : Type u} [Field k]
noncomputable def homogeneousListPrefix
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i)) (j : ℕ) :
    HomogeneousPolynomialIdeal k σ :=
  ⟨Ideal.ofList (gs.take j), PiExponentSiegel.W20.prefixIdeal_homogeneous gs degrees hhom j⟩
theorem homogeneousListPrefix_succ
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (j : ℕ) (hj : j < gs.length) :
    (homogeneousListPrefix gs degrees hhom (j+1)).val =
      (homogeneousListPrefix gs degrees hhom j).val ⊔ Ideal.span {gs[j]} := by
  simpa only [homogeneousListPrefix, Fin.getElem_fin, sup_comm] using
    PiExponentSiegel.W20.prefixIdeal_succ gs ⟨j,hj⟩
theorem local_regular_list_avoids_parent
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime]
    (gs : List (MvPolynomial σ k))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (j : ℕ) (hj : j < gs.length)
    (P : Ideal (MvPolynomial σ k))
    (hP : P ∈ (Ideal.ofList (gs.take j)).minimalPrimes) (hPT : P ≤ T) : gs[j] ∉ P := by
  have hregular : IsSMulRegular
      (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take j)).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T)))
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T) gs[j]) :=
    W16.regularPrefix_quotientMul_injective T T le_rfl gs hreg j hj
  exact PiExponentSiegel.W17.IsolatedIntersection.local_regular_avoids_retained_minimalPrime
    (Ideal.ofList (gs.take j)) T hP hPT hregular
variable [Fintype σ]
theorem actualHP_zero_natDegree
    (v : σ) (hbot : (⊥ : Ideal (MvPolynomial σ k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k)) :
    (actualHP ⊥ hbot).natDegree = Fintype.card σ - 1 := by
  let degrees : Fin ([] : List (MvPolynomial σ k)).length → ℕ := fun i => Fin.elim0 i
  have hhom : ∀ i : Fin ([] : List (MvPolynomial σ k)).length,
      ([] : List (MvPolynomial σ k))[i].IsHomogeneous (degrees i) := fun i => Fin.elim0 i
  have hreg := RingTheory.Sequence.IsRegular.nil (MvPolynomial σ k) (MvPolynomial σ k)
  have hlen : ([] : List (MvPolynomial σ k)).length < Fintype.card σ :=
    Fintype.card_pos_iff.mpr ⟨v⟩
  have hnil : (Ideal.ofList ([] : List (MvPolynomial σ k))).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) := by simpa only [Ideal.ofList_nil] using hbot
  simpa only [Ideal.ofList_nil, List.length_nil, Nat.sub_zero] using
    actualHP_regular_sequence_natDegree [] degrees hhom hreg hlen hnil
theorem homogeneous_prefix_hilbert_degree
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ P : RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom j).val T,
      (actualHP P.val (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom j).property v hv P).homogeneous).natDegree =
          Fintype.card σ - j - 1 := by
  induction j with
  | zero =>
    intro P
    have hPbot : P.val ∈ (⊥ : Ideal (MvPolynomial σ k)).minimalPrimes := by
      simpa only [homogeneousListPrefix, List.take_zero, Ideal.ofList_nil] using P.property.1
    have heq : P.val = ⊥ := le_antisymm (hPbot.2 ⟨inferInstance,le_rfl⟩ bot_le) bot_le
    have hbot := Ideal.IsHomogeneous.bot (MvPolynomial.homogeneousSubmodule σ k)
    exact (congrArg Polynomial.natDegree (actualHP_congr _ hbot heq)).trans
      (by simpa only [Nat.sub_zero] using actualHP_zero_natDegree v hbot)
  | succ j ih =>
    intro Q
    have hjlt : j < gs.length := by omega
    have hprev := ih (by omega)
    let S := homogeneousListPrefix gs degrees hhom j
    let C := actualMultiplicityCycle S.val S.property T v hv
    let s := Fintype.card σ - j - 2
    have hparent : ∀ P : RetainedMinimalPrime S.val T,
        (actualHP P.val (C.component P).homogeneous).natDegree = s+1 := by
      intro P
      rw [hprev P]
      dsimp [s]
      omega
    have havoid : ∀ P : RetainedMinimalPrime S.val T, gs[j] ∉ P.val := fun P =>
      local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
    have hQcut : Q.val ∈ (S.val ⊔ Ideal.span {gs[j]}).minimalPrimes := by
      have heq := homogeneousListPrefix_succ gs degrees hhom j hjlt
      simpa only [heq] using Q.property.1
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQcut.1.2)
    let P' : RetainedMinimalPrime S.val T := ⟨P,hP,hPQ.trans Q.property.2⟩
    have hQP : Q.val ∈ (Ideal.span {gs[j]} ⊔ P).minimalPrimes := by
      simpa only [sup_comm] using minimal_cut_of_intermediate_parent S.val P Q.val gs[j]
        hQcut hP.1.2 hPQ
    have hdim := RetainedPrimeCycle.retainedChild_dimension C gs[j] havoid s hparent T P'
      ⟨Q.val,hQP,Q.property.2⟩
    have hdeg := actualHP_natDegree_of_prime_dimension Q.val
      (RetainedMinimalPrime.toComponent
        (homogeneousListPrefix gs degrees hhom (j+1)).property v hv Q).homogeneous
      v (fun hx => hv (Q.property.2 hx)) s hdim
    have hs : s = Fintype.card σ - (j+1) - 1 := by dsimp [s]; omega
    exact hs ▸ hdeg
theorem homogeneous_list_actual_history
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ) (j : ℕ) (hj : j ≤ gs.length) :
    ActualRegularCutHistory T v hv (zeroHomogeneousIdeal (k := k) (σ := σ))
      (homogeneousListPrefix gs degrees hhom j)
      (∏ i ∈ Finset.range j, degreeAt degrees i) := by
  induction j with
  | zero =>
    have hzero : homogeneousListPrefix gs degrees hhom 0 = zeroHomogeneousIdeal := by
      apply Subtype.ext
      simp only [homogeneousListPrefix, zeroHomogeneousIdeal, List.take_zero, Ideal.ofList_nil]
    rw [hzero]
    simpa only [Finset.range_zero, Finset.prod_empty] using
      (ActualRegularCutHistory.nil (T := T) (v := v) (hv := hv)
        (S₀ := zeroHomogeneousIdeal (k := k) (σ := σ)))
  | succ j ih =>
    have hjlt : j < gs.length := by omega
    let S := homogeneousListPrefix gs degrees hhom j
    let F : RegularPrefixCut T v hv S :=
      { polynomial := gs[j]
        polynomialDegree := degrees ⟨j,hjlt⟩
        positiveDegree := homogeneous_degrees_pos_of_local_regular T gs degrees hhom hreg ⟨j,hjlt⟩
        homogeneous := by simpa only [Fin.getElem_fin] using hhom ⟨j,hjlt⟩
        avoidsParent := fun P =>
          local_regular_list_avoids_parent T gs hreg j hjlt P.val P.property.1 P.property.2
        dimensionIndex := Fintype.card σ - j - 2
        parentDegree := by
          intro P
          rw [homogeneous_prefix_hilbert_degree T v hv gs degrees hhom hreg hlen j (by omega) P]
          omega
        localDimension := fun Q => W29.regularPrefix_local_cut_dimension_one T Q.val Q.property.2
          gs hreg j hjlt Q.property.1
        regularAtChild := fun Q => W16.regularPrefix_quotientMul_injective T Q.val Q.property.2
          gs hreg j hjlt }
    have hnext : F.next = homogeneousListPrefix gs degrees hhom (j+1) := by
      apply Subtype.ext
      exact (homogeneousListPrefix_succ gs degrees hhom j hjlt).symm
    have hs := ActualRegularCutHistory.step (ih (by omega)) F
    rw [hnext] at hs
    simpa only [Finset.prod_range_succ, degreeAt, dite_eq_left hjlt] using hs
theorem homogeneous_local_regular_bezout
    (T : Ideal (MvPolynomial σ k)) [T.IsPrime] (v : σ) (hv : MvPolynomial.X v ∉ T)
    (gs : List (MvPolynomial σ k)) (degrees : Fin gs.length → ℕ)
    (hhom : ∀ i : Fin gs.length, gs[i].IsHomogeneous (degrees i))
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime T)
      (gs.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (hlen : gs.length < Fintype.card σ)
    (hT : T ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime T)
      (Localization.AtPrime T ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) := by
  have hh := homogeneous_list_actual_history T v hv gs degrees hhom hreg hlen gs.length le_rfl
  have hT' : T ∈ (homogeneousListPrefix gs degrees hhom gs.length).val.minimalPrimes := by
    simpa only [homogeneousListPrefix, List.take_length] using hT
  have hbound := hh.local_length_bound (⟨T,hT',le_rfl⟩ :
    RetainedMinimalPrime (homogeneousListPrefix gs degrees hhom gs.length).val T)
  change Module.length (Localization.AtPrime T)
    (Localization.AtPrime T ⧸ (Ideal.ofList (gs.take gs.length)).map
      (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))) ≤
      ((∏ i ∈ Finset.range gs.length, degreeAt degrees i : ℕ) : ℕ∞) at hbound
  have hlength := congrArg
    (fun js : List (MvPolynomial σ k) =>
      Module.length (Localization.AtPrime T)
        (Localization.AtPrime T ⧸ (Ideal.ofList js).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime T))))
    (List.take_length (l := gs))
  exact hlength.symm.le.trans hbound
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.AffineLocalRegularBezout
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open PiExponentJets.W64
open PiExponentSiegel.W17.ConeLocalLength
open scoped BigOperators Classical
theorem span_range_list_get {R : Type*} [CommSemiring R] (gs : List R) :
    Ideal.span (Set.range gs.get) = Ideal.ofList gs := by
  congr 1
  ext x
  exact List.mem_iff_get.symm
theorem span_range_map_list_get {R S : Type*} [CommSemiring S]
    (gs : List R) (f : R → S) :
    Ideal.span (Set.range (fun i => f (gs.get i))) = Ideal.ofList (gs.map f) := by
  congr 1
  ext x
  change (∃ i, f (gs.get i) = x) ↔ x ∈ gs.map f
  constructor
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨gs.get i,List.mem_iff_get.mpr ⟨i,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i,rfl⟩
theorem finiteLength_localized_minimal_quotient
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I P : Ideal R) [P.IsPrime] (hP : P ∈ I.minimalPrimes) :
    IsFiniteLength (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  let L := Localization.AtPrime P
  let J := I.map (algebraMap R L)
  have hrad : J.radical = IsLocalRing.maximalIdeal L :=
    localized_radical_eq_maximal_of_mem_minimalPrimes I P hP
  let : J.radical.IsPrime := by rw [hrad]; infer_instance
  have hmin : IsLocalRing.maximalIdeal L ∈ J.minimalPrimes := by
    rw [← hrad]
    exact radical_mem_minimalPrimes J
  let : IsArtinianRing (L ⧸ J) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
  apply Module.length_ne_top_iff.mp
  rw [Module.length_eq_of_surjective (M := L ⧸ J)
    (show Function.Surjective (algebraMap L (L ⧸ J)) from Ideal.Quotient.mk_surjective)]
  exact Module.length_ne_top
theorem affine_local_regular_list_bezout
    {k : Type} [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (gs : List (MvPolynomial (Fin n) k)) (D : ℕ)
    (hdegree : ∀ g ∈ gs, g.totalDegree ≤ D)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime P)
      (gs.map (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))))
    (hlen : gs.length ≤ n) (hP : P ∈ (Ideal.ofList gs).minimalPrimes) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.ofList gs).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ gs.length : ℕ) : ℕ∞) := by
  let hs := gs.map homogenize
  let degrees : Fin hs.length → ℕ := fun i =>
    (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt)).totalDegree
  have hhom : ∀ i : Fin hs.length, hs[i].IsHomogeneous (degrees i) := by
    intro i
    simpa only [hs, List.getElem_map, Fin.getElem_fin, degrees] using
      homogenize_isHomogeneous (gs[i.val]'(by simpa only [hs,List.length_map] using i.isLt))
  have hconeReg := homogenized_list_regular_at_cone k (Fin n) P gs hreg
  have hget : P ∈ (Ideal.span (Set.range gs.get)).minimalPrimes := by
    simpa only [span_range_list_get] using hP
  have hconeMin := conePrime_minimal_over_homogenized k (Fin n) P gs.get hget
  rw [span_range_map_list_get] at hconeMin
  have hconeLen : hs.length < Fintype.card (Option (Fin n)) := by
    simp only [hs,List.length_map,Fintype.card_option,Fintype.card_fin]
    omega
  have hbound := homogeneous_local_regular_bezout (conePrime k (Fin n) P) none
    (homogenizing_coordinate_not_mem_conePrime k (Fin n) P)
    hs degrees hhom hconeReg hconeLen hconeMin
  have hfinite := finiteLength_localized_minimal_quotient
    (Ideal.span (Set.range gs.get)) P hget
  have hlength := homogenized_cone_local_length_eq k (Fin n) P gs.get hfinite
  rw [span_range_list_get, span_range_map_list_get] at hlength
  have hprod : (∏ i ∈ Finset.range hs.length, degreeAt degrees i) ≤ D ^ gs.length := by
    calc
      _ ≤ ∏ _i ∈ Finset.range hs.length, D := by
        apply Finset.prod_le_prod
        intro i hi
        have hi' : i < hs.length := Finset.mem_range.mp hi
        simp only [degreeAt,dite_eq_left hi',degrees]
        exact hdegree _ (List.getElem_mem _)
      _ = D ^ gs.length := by simp only [Finset.prod_const,Finset.card_range,hs,List.length_map]
  calc
    _ = Module.length (Localization.AtPrime (conePrime k (Fin n) P))
      (Localization.AtPrime (conePrime k (Fin n) P) ⧸ (Ideal.ofList hs).map
        (algebraMap (MvPolynomial (Option (Fin n)) k)
          (Localization.AtPrime (conePrime k (Fin n) P)))) := hlength.symm
    _ ≤ ((∏ i ∈ Finset.range hs.length, degreeAt degrees i : ℕ) : ℕ∞) := hbound
    _ ≤ _ := by exact_mod_cast hprod
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalBezout
noncomputable section
namespace OAI
namespace PiExponent
open PiExponentJets.W22
theorem localIsolatedBezout
    (k : Type) [Field k] [Infinite k] (n : ℕ)
    {J : Type*} (f : J → MvPolynomial (Fin n) k) (D h : ℕ)
    (hdegree : ∀ j, (f j).totalDegree ≤ D)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (hminimal : P ∈ (Ideal.span (Set.range f)).minimalPrimes)
    (hheight : P.height = (h : ℕ∞)) (hbound : h ≤ n) :
    Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (Ideal.span (Set.range f)).map
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P))) ≤
      ((D ^ h : ℕ) : ℕ∞) := by
  have hrad := localized_radical_eq_maximal_of_mem_minimalPrimes
    (Ideal.span (Set.range f)) P hminimal
  obtain ⟨cs, _hcslength, hgslen, hgsdegree, hgscontained, hgsreg, hgsrad⟩ :=
    PiExponentSiegel.W58.polynomialLocal_exists_degree_bounded_regular_parameters
      k n P f D h hdegree hheight hrad
  let gs := cs.map (Finsupp.linearCombination k f)
  have hlen : gs.length = h := hgslen
  have hgsmin : P ∈ (Ideal.ofList gs).minimalPrimes :=
    mem_minimalPrimes_of_localized_radical (Ideal.ofList gs) P hgsrad
  have hselected := affine_local_regular_list_bezout n P gs D
    hgsdegree hgsreg (hlen.le.trans hbound) hgsmin
  have htransfer := ideal_quotient_length_le_of_bound
    (Ideal.map_mono hgscontained) hselected
  simpa only [hlen] using htransfer
end PiExponent
end OAI
end

-- DistinctDistances.Foundations.PointLocal
noncomputable section
namespace DistinctDistances
noncomputable section
def pointIdeal {n : ℕ} (x : Point n) : Ideal (Poly n) :=
  MvPolynomial.vanishingIdeal ℂ {x}
instance pointIdeal_isMaximal {n : ℕ} (x : Point n) : (pointIdeal x).IsMaximal :=
  inferInstanceAs ((MvPolynomial.vanishingIdeal ℂ {x} : Ideal (Poly n)).IsMaximal)
abbrev PointLocalRing {n : ℕ} (x : Point n) := Localization.AtPrime (pointIdeal x)
def localizedIdeal {n : ℕ} (I : Ideal (Poly n)) (x : Point n) : Ideal (PointLocalRing x) :=
  I.map (algebraMap (Poly n) (PointLocalRing x))
noncomputable def localLengthAt {n : ℕ} (I : Ideal (Poly n)) (x : Point n) : ℕ∞ :=
  Module.length (PointLocalRing x) (PointLocalRing x ⧸ localizedIdeal I x)
namespace AffineVariety
variable {n : ℕ}
noncomputable def localHilbert (V : AffineVariety n) (x : Point n) (t : ℕ) : ℕ∞ :=
  localLengthAt (V.ideal ⊔ pointIdeal x ^ (t+1)) x
end AffineVariety
end
end DistinctDistances
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Topology
abbrev FieldPoint (n : ℕ) (F : Type*) := Fin n → F
abbrev FieldPoly (n : ℕ) (F : Type*) [CommSemiring F] := MvPolynomial (Fin n) F
def pointIdealOver {n : ℕ} {F : Type*} [Field F] (x : FieldPoint n F) :
    Ideal (FieldPoly n F) := MvPolynomial.vanishingIdeal F {x}
instance pointIdealOver_isMaximal {n : ℕ} {F : Type*} [Field F] (x : FieldPoint n F) :
    (pointIdealOver x).IsMaximal :=
  inferInstanceAs ((MvPolynomial.vanishingIdeal F {x} : Ideal (FieldPoly n F)).IsMaximal)
abbrev CarrierLocalRing {n : ℕ} (V : AffineVariety n) (x : Point n) :=
  PointLocalRing x ⧸ localizedIdeal V.ideal x
def localClass {n : ℕ} (V : AffineVariety n) (x : Point n) (f : Poly n) : CarrierLocalRing V x :=
  Ideal.Quotient.mk (localizedIdeal V.ideal x) (algebraMap (Poly n) (PointLocalRing x) f)
def carrierMaximalIdeal {n : ℕ} (V : AffineVariety n) (x : Point n) :
    Ideal (CarrierLocalRing V x) :=
  (pointIdeal x).map ((Ideal.Quotient.mk (localizedIdeal V.ideal x)).comp
    (algebraMap (Poly n) (PointLocalRing x)))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PointJetSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open MvPolynomial
abbrev PlaneJetIndex (t : ℕ) := {d : Fin 2 →₀ ℕ // d.degree < t}
instance planeJetIndex_fintype (t : ℕ) : Fintype (PlaneJetIndex t) := by
  have hh : {d : Fin 2 →₀ ℕ | d.degree < t}.Finite :=
    (OAI.QuarticPowerFree.simplexExponents 2 t).finite_toSet.subset (by
      intro d hd
      exact (OAI.QuarticPowerFree.mem_simplexExponents d).mpr hd.le)
  exact hh.fintype
theorem planeJetIndex_card (t : ℕ) : Fintype.card (PlaneJetIndex t) = (t+1).choose 2 := by
  by_cases ht : t = 0
  · subst t
    haveI : IsEmpty (PlaneJetIndex 0) := ⟨fun d => by have := d.property; omega⟩
    simp
  let e : PlaneJetIndex t ≃ (OAI.QuarticPowerFree.simplexExponents 2 (t-1)) :=
    Equiv.subtypeEquivRight (fun d => by
      rw [OAI.QuarticPowerFree.mem_simplexExponents]
      omega)
  rw [Fintype.card_congr e, Fintype.card_coe, OAI.QuarticPowerFree.card_simplexExponents]
  congr 1
  omega
def planeJetProjection (t : ℕ) : Poly 2 →ₗ[ℂ] (PlaneJetIndex t →₀ ℂ) :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
@[simp] theorem planeJetProjection_apply (t : ℕ) (p : Poly 2) (d : PlaneJetIndex t) :
    planeJetProjection t p d = p.coeff d.val := rfl
theorem planeJetProjection_kernel (t : ℕ) :
    LinearMap.ker (planeJetProjection t) =
      ((MvPolynomial.idealOfVars (Fin 2) ℂ)^t).restrictScalars ℂ := by
  ext p
  rw [LinearMap.mem_ker]
  change planeJetProjection t p = 0 ↔ p ∈ MvPolynomial.idealOfVars (Fin 2) ℂ ^ t
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    have hh := congrArg (fun q : PlaneJetIndex t →₀ ℂ => q ⟨d,hd⟩) h
    exact hh
  · intro h
    ext d
    exact h d.val d.property
theorem planeJetProjection_surjective (t : ℕ) : Function.Surjective (planeJetProjection t) := by
  intro q
  let p : Poly 2 := (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
    ((Finsupp.lmapDomain ℂ ℂ Subtype.val) q)
  refine ⟨p, ?_⟩
  ext d
  simp [p, planeJetProjection, Finsupp.lcomapDomain, Finsupp.lmapDomain,
    Finsupp.comapDomain_apply, Finsupp.mapDomain_injective Subtype.val_injective]
def planeJetQuotientEquiv (t : ℕ) :
    (Poly 2 ⧸ MvPolynomial.idealOfVars (Fin 2) ℂ ^ t) ≃ₗ[ℂ] (PlaneJetIndex t →₀ ℂ) := by
  let I := MvPolynomial.idealOfVars (Fin 2) ℂ ^ t
  exact (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.trans
    ((Submodule.quotEquivOfEq (I.restrictScalars ℂ) (LinearMap.ker (planeJetProjection t))
      (planeJetProjection_kernel t).symm).trans
        (LinearMap.quotKerEquivOfSurjective (planeJetProjection t) (planeJetProjection_surjective t)))
instance plane_jet_quotient_finite (t : ℕ) :
    Module.Finite ℂ (Poly 2 ⧸ MvPolynomial.idealOfVars (Fin 2) ℂ ^ t) :=
  (planeJetQuotientEquiv t).symm.finiteDimensional
theorem plane_jet_quotient_finrank (t : ℕ) :
    Module.finrank ℂ (Poly 2 ⧸ MvPolynomial.idealOfVars (Fin 2) ℂ ^ t) = (t+1).choose 2 := by
  rw [(planeJetQuotientEquiv t).finrank_eq, Module.finrank_finsupp,
    Module.finrank_self, mul_one, planeJetIndex_card]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SeparatorTranslationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open MvPolynomial OAI.PiExponent.WeightedBezout
theorem separator_translation_eval {F : Type*} [Field F] {c : ℕ}
    (z y : FieldPoint c F) (p : FieldPoly c F) :
    eval y (translationEquiv z p) = eval (z+y) p := by
  have h : (eval y).comp (translationEquiv z).toRingHom = eval (z+y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval y (translationEquiv z (C a)) = eval (z+y) (C a)
      simp [translationEquiv, translation]
    · intro i
      change eval y (translationEquiv z (X i)) = eval (z+y) (X i)
      simp [translationEquiv, translation, Pi.add_apply]
  exact RingHom.congr_fun h p
theorem separator_translation_degree {F : Type*} [Field F] {c : ℕ}
    (z : FieldPoint c F) (p : FieldPoly c F) :
    (translationEquiv z p).totalDegree ≤ p.totalDegree := by
  have hg (i : Fin c) : (C (z i)+X i : FieldPoly c F).totalDegree ≤ 1 := by
    simpa only [totalDegree_C, totalDegree_X, Nat.zero_max] using totalDegree_add (C (z i)) (X i)
  simpa only [translationEquiv, AlgEquiv.ofAlgHom_apply, translation, weightedTotalDegree_one]
    using totalDegree_aeval_le_weighted (1 : Fin c → ℕ) (fun i => C (z i)+X i) hg p
theorem separator_translation_pointIdeal {F : Type*} [Field F] {c : ℕ}
    (z : FieldPoint c F) :
    (pointIdealOver z).map (translationEquiv z).toRingHom = pointIdealOver (0 : FieldPoint c F) := by
  have hcomap : (pointIdealOver (0 : FieldPoint c F)).comap
      (translationEquiv z).toRingHom = pointIdealOver z := by
    ext p
    simp only [Ideal.mem_comap, pointIdealOver, mem_vanishingIdeal_singleton_iff]
    simp only [MvPolynomial.aeval_eq_eval]
    change eval 0 (translationEquiv z p) = 0 ↔ eval z p = 0
    rw [separator_translation_eval, add_zero]
  rw [← hcomap]
  have hsurj : Function.Surjective (translationEquiv z).toRingHom := (translationEquiv z).surjective
  exact Ideal.map_comap_of_surjective (translationEquiv z).toRingHom hsurj _
theorem separator_translation_minimal {F : Type*} [Field F] {c : ℕ}
    (z : FieldPoint c F) (E : Set (FieldPoly c F))
    (hmin : pointIdealOver z ∈ (Ideal.span E).minimalPrimes) :
    pointIdealOver (0 : FieldPoint c F) ∈
      (Ideal.span ((translationEquiv z) '' E)).minimalPrimes := by
  rw [← separator_translation_pointIdeal z, ← Ideal.map_span]
  change (pointIdealOver z).map (translationEquiv z).toRingHom ∈
    ((Ideal.span E).map (translationEquiv z).toRingHom).minimalPrimes
  have hsurj : Function.Surjective (translationEquiv z).toRingHom := (translationEquiv z).surjective
  rw [Ideal.minimalPrimes_map_of_surjective hsurj]
  have hker : RingHom.ker (translationEquiv z).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (translationEquiv z).toRingHom).mp (translationEquiv z).injective
  simp only [hker, sup_bot_eq]
  exact Set.mem_image_of_mem _ hmin
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PointPowerLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open MvPolynomial IsLocalRing
theorem pointIdeal_origin_eq_vars (n : ℕ) :
    pointIdeal (0 : Point n) = MvPolynomial.idealOfVars (Fin n) ℂ := by
  ext p
  rw [pointIdeal, mem_vanishingIdeal_singleton_iff, aeval_eq_eval,
    eval_zero, ← pow_one (MvPolynomial.idealOfVars (Fin n) ℂ), mem_pow_idealOfVars_iff']
  constructor
  · intro hp d hd
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst d
    exact hp
  · intro hp
    exact hp 0 (by simp)
def pointQuotientEquiv {n : ℕ} (p : Point n) : (Poly n ⧸ pointIdeal p) ≃ₐ[ℂ] ℂ := by
  have hker : pointIdeal p = RingHom.ker (MvPolynomial.aeval p : Poly n →ₐ[ℂ] ℂ) := by
    ext f
    rw [pointIdeal, mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  have hsurj : Function.Surjective (MvPolynomial.aeval p : Poly n →ₐ[ℂ] ℂ) := by
    intro a
    exact ⟨C a, by simp⟩
  exact (Ideal.quotientEquivAlgOfEq ℂ hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)
def pointResidueEquiv {n : ℕ} (p : Point n) :
    IsLocalRing.ResidueField (PointLocalRing p) ≃ₐ[ℂ] ℂ := by
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow (pointIdeal p) (PointLocalRing p) 1).restrictScalars ℂ
  let e₁ : (Poly n ⧸ pointIdeal p) ≃ₐ[ℂ] IsLocalRing.ResidueField (PointLocalRing p) := by
    exact ((Ideal.quotientEquivAlgOfEq ℂ (pow_one (pointIdeal p)).symm).trans e).trans
      (Ideal.quotientEquivAlgOfEq ℂ (pow_one (maximalIdeal (PointLocalRing p))))
  exact e₁.symm.trans (pointQuotientEquiv p)
theorem point_local_length_eq_complex_length {n : ℕ} (p : Point n)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (PointLocalRing p) M]
    [IsScalarTower ℂ (PointLocalRing p) M] :
    Module.length (PointLocalRing p) M = Module.length ℂ M := by
  let R := PointLocalRing p
  letI : IsLocalHom (algebraMap ℂ R) := ⟨fun a ha =>
    isUnit_iff_ne_zero.mpr (fun hz => ha.ne_zero (by rw [hz, map_zero]))⟩
  have hres : Function.Surjective (algebraMap ℂ (ResidueField R)) := by
    intro a
    refine ⟨pointResidueEquiv p a, ?_⟩
    apply (pointResidueEquiv p).injective
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      (pointResidueEquiv p).commutes (pointResidueEquiv p a)
  have hres' : Function.Surjective (algebraMap (ResidueField ℂ) (ResidueField R)) := by
    intro a
    obtain ⟨c, hc⟩ := hres a
    refine ⟨IsLocalRing.residue ℂ c, ?_⟩
    change algebraMap (ResidueField ℂ) (ResidueField R) (algebraMap ℂ (ResidueField ℂ) c) = a
    rw [← IsScalarTower.algebraMap_apply, hc]
  have hfactor : Module.length (ResidueField ℂ) (ResidueField R) = 1 := by
    rw [Module.length_eq_of_surjective hres', Module.length_eq_one]
  have hh := IsLocalRing.length_restrictScalars ℂ R M
  rw [hfactor, mul_one] at hh
  exact hh.symm
def planePointPowerQuotientEquiv (p : Point 2) (t : ℕ) :
    (Poly 2 ⧸ pointIdeal p ^ t) ≃ₐ[ℂ]
      (Poly 2 ⧸ MvPolynomial.idealOfVars (Fin 2) ℂ ^ t) := by
  let e := OAI.PiExponent.WeightedBezout.translationEquiv p
  have hp : (pointIdeal p).map e.toRingHom = MvPolynomial.idealOfVars (Fin 2) ℂ := by
    have hh := separator_translation_pointIdeal p
    change (pointIdeal p).map e.toRingHom = pointIdeal (0 : Point 2) at hh
    exact hh.trans (pointIdeal_origin_eq_vars 2)
  have hpow : (pointIdeal p^t).map e.toRingHom = MvPolynomial.idealOfVars (Fin 2) ℂ ^t := by
    rw [Ideal.map_pow e.toRingHom (pointIdeal p) t, hp]
  exact Ideal.quotientEquivAlg (pointIdeal p^t) _ e hpow.symm
theorem plane_point_power_length (p : Point 2) (t : ℕ) :
    Module.length (PointLocalRing p)
      (PointLocalRing p ⧸ IsLocalRing.maximalIdeal (PointLocalRing p)^t) =
        ((t+1).choose 2 : ℕ∞) := by
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow (pointIdeal p) (PointLocalRing p) t).restrictScalars ℂ
  let e₀ := planePointPowerQuotientEquiv p t
  letI : Module.Finite ℂ (Poly 2 ⧸ pointIdeal p^t) := e₀.toLinearEquiv.symm.finiteDimensional
  letI : Module.Finite ℂ (PointLocalRing p ⧸ maximalIdeal (PointLocalRing p)^t) :=
    e.toLinearEquiv.finiteDimensional
  rw [point_local_length_eq_complex_length p, Module.length_eq_finrank,
    ← e.toLinearEquiv.finrank_eq, e₀.toLinearEquiv.finrank_eq, plane_jet_quotient_finrank]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HypersurfaceJetsSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open MvPolynomial
abbrev PointJetIndex (n t : ℕ) := {d : Fin n →₀ ℕ // d.degree < t}
instance pointJetIndex_fintype (n t : ℕ) : Fintype (PointJetIndex n t) := by
  have hh : {d : Fin n →₀ ℕ | d.degree < t}.Finite :=
    (OAI.QuarticPowerFree.simplexExponents n t).finite_toSet.subset (by
      intro d hd
      exact (OAI.QuarticPowerFree.mem_simplexExponents d).mpr hd.le)
  exact hh.fintype
theorem pointJetIndex_card (n t : ℕ) :
    Fintype.card (PointJetIndex n (t+1)) = (t+n).choose n := by
  let e : PointJetIndex n (t+1) ≃ (OAI.QuarticPowerFree.simplexExponents n t) :=
    Equiv.subtypeEquivRight (fun d => by
      rw [OAI.QuarticPowerFree.mem_simplexExponents]
      omega)
  rw [Fintype.card_congr e, Fintype.card_coe, OAI.QuarticPowerFree.card_simplexExponents]
def pointJetProjection (n t : ℕ) : Poly n →ₗ[ℂ] (PointJetIndex n t →₀ ℂ) :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
@[simp] theorem pointJetProjection_apply (n t : ℕ) (p : Poly n) (d : PointJetIndex n t) :
    pointJetProjection n t p d = p.coeff d.val := rfl
theorem pointJetProjection_kernel (n t : ℕ) :
    LinearMap.ker (pointJetProjection n t) =
      ((MvPolynomial.idealOfVars (Fin n) ℂ)^t).restrictScalars ℂ := by
  ext p
  rw [LinearMap.mem_ker]
  change pointJetProjection n t p = 0 ↔ p ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ t
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    exact congrArg (fun q : PointJetIndex n t →₀ ℂ => q ⟨d,hd⟩) h
  · intro h
    ext d
    exact h d.val d.property
theorem pointJetProjection_surjective (n t : ℕ) : Function.Surjective (pointJetProjection n t) := by
  intro q
  let p : Poly n := (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
    ((Finsupp.lmapDomain ℂ ℂ Subtype.val) q)
  refine ⟨p, ?_⟩
  ext d
  simp [p, pointJetProjection, Finsupp.lcomapDomain, Finsupp.lmapDomain,
    Finsupp.comapDomain_apply, Finsupp.mapDomain_injective Subtype.val_injective]
def pointJetQuotientEquiv (n t : ℕ) :
    (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ t) ≃ₗ[ℂ] (PointJetIndex n t →₀ ℂ) := by
  let I := MvPolynomial.idealOfVars (Fin n) ℂ ^ t
  exact (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.trans
    ((Submodule.quotEquivOfEq (I.restrictScalars ℂ) (LinearMap.ker (pointJetProjection n t))
      (pointJetProjection_kernel n t).symm).trans
        (LinearMap.quotKerEquivOfSurjective (pointJetProjection n t) (pointJetProjection_surjective n t)))
instance point_jet_quotient_finite (n t : ℕ) :
    Module.Finite ℂ (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ t) :=
  (pointJetQuotientEquiv n t).symm.finiteDimensional
theorem point_jet_quotient_finrank (n t : ℕ) :
    Module.finrank ℂ (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1)) = (t+n).choose n := by
  rw [(pointJetQuotientEquiv n (t+1)).finrank_eq, Module.finrank_finsupp,
    Module.finrank_self, mul_one, pointJetIndex_card]
theorem mem_vars_power_iff_series_order {n : ℕ} (f : Poly n) (t : ℕ) :
    f ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ↔
      (t : ℕ∞) ≤ (f : MvPowerSeries (Fin n) ℂ).order := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact MvPowerSeries.nat_le_order (by simpa only [MvPolynomial.coeff_coe] using h)
  · intro h d hd
    exact MvPowerSeries.coeff_of_lt_order ((WithTop.coe_lt_coe.mpr hd).trans_le h)
theorem vars_power_mul_detect {n : ℕ} (f : Poly n) (s : ℕ)
    (hs : (f : MvPowerSeries (Fin n) ℂ).order = (s : ℕ∞)) (t : ℕ) (hst : s ≤ t)
    (a : Poly n) :
    f*a ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ↔
      a ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t-s) := by
  rw [mem_vars_power_iff_series_order, MvPolynomial.coe_mul, MvPowerSeries.order_mul, hs,
    mem_vars_power_iff_series_order]
  by_cases ha : a = 0
  · subst a
    simp
  · have ha' : (a : MvPowerSeries (Fin n) ℂ) ≠ 0 := by
      intro h
      apply ha
      apply MvPolynomial.coe_injective (Fin n) ℂ
      simpa only [MvPolynomial.coe_zero] using h
    have hf := MvPowerSeries.ne_zero_iff_order_finite.mp ha'
    rw [← hf]
    norm_cast
    omega
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CurveLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical Pointwise
theorem curve_length_le_add_of_exact {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.length R N ≤ Module.length R M + Module.length R P := by
  have h := Module.length_eq_add_of_exact (LinearMap.range f).subtype g
    (Submodule.subtype_injective _) hg (by
      rw [LinearMap.exact_iff, Submodule.range_subtype]
      exact LinearMap.exact_iff.mp hex)
  rw [h]
  exact add_le_add (Module.length_le_of_surjective f.rangeRestrict
    (LinearMap.surjective_rangeRestrict f)) le_rfl
theorem curve_length_span_product_le (R : Type*) [CommRing R] (a b : R) :
    Module.length R (R ⧸ Ideal.span {a*b}) ≤
      Module.length R (R ⧸ Ideal.span {a}) + Module.length R (R ⧸ Ideal.span {b}) := by
  have h := curve_length_le_add_of_exact (Ideal.mulQuot b (Ideal.span {a}))
    (Ideal.quotOfMul b (Ideal.span {a})) (Ideal.quotOfMul_surjective _)
    (Ideal.exact_mulQuot_quotOfMul _)
  have he : b • Ideal.span {a} = Ideal.span {b*a} := by
    have h₁ : (({b} : Set R) • Ideal.span {a}) = Ideal.span {b*a} := by
      simp [← Ideal.submodule_span_eq, Submodule.set_smul_span]
    have h₂ : (({b} : Set R) • Ideal.span {a}) = b • Ideal.span {a} :=
      Submodule.singleton_set_smul (Ideal.span {a}) b
    rwa [h₂] at h₁
  rw [he, mul_comm b a] at h
  exact h
theorem curve_length_span_pow_le (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    Module.length R (R ⧸ Ideal.span {a^j}) ≤
      (j : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) := by
  induction j with
  | zero => simp [Module.length_eq_zero_iff]
  | succ j ih =>
    rw [pow_succ]
    calc
      Module.length R (R ⧸ Ideal.span {a^j*a}) ≤
          Module.length R (R ⧸ Ideal.span {a^j}) + Module.length R (R ⧸ Ideal.span {a}) :=
        curve_length_span_product_le R (a^j) a
      _ ≤ (j : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) +
          Module.length R (R ⧸ Ideal.span {a}) := add_le_add ih le_rfl
      _ = ((j+1 : ℕ) : ℕ∞) * Module.length R (R ⧸ Ideal.span {a}) := by
        simp [add_mul]
theorem curve_length_quot_sup (R : Type*) [CommRing R] (I J : Ideal R) :
    Module.length R (R ⧸ I ⊔ J) =
      Module.length (R ⧸ I) ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  let e : ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) ≃ₐ[R] (R ⧸ I ⊔ J) :=
    { __ := DoubleQuot.quotQuotEquivQuotSup I J
      commutes' := by intro r; rfl }
  rw [← e.toLinearEquiv.length_eq]
  exact Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
theorem curve_carrier_quotient_length {n : ℕ} (C : AffineVariety n) (p : Point n)
    (J : Ideal (Poly n)) :
    localLengthAt (C.ideal ⊔ J) p =
      Module.length (CarrierLocalRing C p)
        (CarrierLocalRing C p ⧸ J.map ((Ideal.Quotient.mk (localizedIdeal C.ideal p)).comp
          (algebraMap (Poly n) (PointLocalRing p)))) := by
  unfold localLengthAt localizedIdeal
  rw [Ideal.map_sup, curve_length_quot_sup]
  rw [Ideal.map_map]
  rfl
theorem curve_localHilbert_carrier {n : ℕ} (C : AffineVariety n) (p : Point n) (t : ℕ) :
    C.localHilbert p t = Module.length (CarrierLocalRing C p)
      (CarrierLocalRing C p ⧸ carrierMaximalIdeal C p ^ (t+1)) := by
  rw [AffineVariety.localHilbert, curve_carrier_quotient_length]
  have he : (pointIdeal p ^ (t+1)).map
      ((Ideal.Quotient.mk (localizedIdeal C.ideal p)).comp
        (algebraMap (Poly n) (PointLocalRing p))) = carrierMaximalIdeal C p ^ (t+1) :=
    Ideal.map_pow ((Ideal.Quotient.mk (localizedIdeal C.ideal p)).comp
      (algebraMap (Poly n) (PointLocalRing p))) (pointIdeal p) (t+1)
  exact congrArg (fun J : Ideal (CarrierLocalRing C p) =>
    Module.length (CarrierLocalRing C p) (CarrierLocalRing C p ⧸ J)) he
theorem curve_cut_length_carrier {n : ℕ} (C : AffineVariety n) (p : Point n) (f : Poly n) :
    localLengthAt (C.ideal ⊔ Ideal.span {f}) p =
      Module.length (CarrierLocalRing C p)
        (CarrierLocalRing C p ⧸ Ideal.span {localClass C p f}) := by
  rw [curve_carrier_quotient_length, Ideal.map_span, Set.image_singleton]
  rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalHilbertFiniteSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open IsLocalRing
def pointPowerQuotientEquiv {n : ℕ} (p : Point n) (t : ℕ) :
    (Poly n ⧸ pointIdeal p ^ t) ≃ₐ[ℂ]
      (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ t) := by
  let e := OAI.PiExponent.WeightedBezout.translationEquiv p
  have hp : (pointIdeal p).map e.toRingHom = MvPolynomial.idealOfVars (Fin n) ℂ := by
    have h := separator_translation_pointIdeal p
    change (pointIdeal p).map e.toRingHom = pointIdeal (0 : Point n) at h
    exact h.trans (pointIdeal_origin_eq_vars n)
  have hpow : (pointIdeal p^t).map e.toRingHom =
      MvPolynomial.idealOfVars (Fin n) ℂ ^ t := by
    rw [Ideal.map_pow e.toRingHom (pointIdeal p) t, hp]
  exact Ideal.quotientEquivAlg _ _ e hpow.symm
theorem point_power_length {n : ℕ} (p : Point n) (t : ℕ) :
    Module.length (PointLocalRing p)
      (PointLocalRing p ⧸ maximalIdeal (PointLocalRing p)^(t+1)) =
        ((t+n).choose n : ℕ∞) := by
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow
    (pointIdeal p) (PointLocalRing p) (t+1)).restrictScalars ℂ
  let e₀ := pointPowerQuotientEquiv p (t+1)
  letI : Module.Finite ℂ (Poly n ⧸ pointIdeal p^(t+1)) :=
    e₀.toLinearEquiv.symm.finiteDimensional
  letI : Module.Finite ℂ (PointLocalRing p ⧸ maximalIdeal (PointLocalRing p)^(t+1)) :=
    e.toLinearEquiv.finiteDimensional
  rw [point_local_length_eq_complex_length p, Module.length_eq_finrank,
    ← e.toLinearEquiv.finrank_eq, e₀.toLinearEquiv.finrank_eq, point_jet_quotient_finrank]
theorem localLengthAt_antitone {n : ℕ} (I J : Ideal (Poly n)) (p : Point n)
    (hIJ : I ≤ J) : localLengthAt J p ≤ localLengthAt I p := by
  let R := PointLocalRing p
  let h := Ideal.map_mono (f := algebraMap (Poly n) R) hIJ
  let π := Ideal.Quotient.factorₐ R h
  apply Module.length_le_of_surjective π.toLinearMap
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩
theorem localHilbert_le_point_jets {n : ℕ} (V : AffineVariety n) (p : Point n)
    (t : ℕ) : V.localHilbert p t ≤ ((t+n).choose n : ℕ∞) := by
  have h := localLengthAt_antitone (pointIdeal p^(t+1))
    (V.ideal ⊔ pointIdeal p^(t+1)) p le_sup_right
  change V.localHilbert p t ≤ _ at h
  unfold localLengthAt localizedIdeal at h
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal, point_power_length] at h
  exact h
theorem localHilbert_finite_value {n : ℕ} (V : AffineVariety n) (p : Point n)
    (t : ℕ) : ∃ a : ℕ, V.localHilbert p t = (a : ℕ∞) ∧ a ≤ (t+n).choose n := by
  have h := localHilbert_le_point_jets V p t
  have hne : V.localHilbert p t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  refine ⟨(V.localHilbert p t).toNat, ?_, ?_⟩
  · exact (ENat.natCast_toNat hne).symm
  · have hc : ((V.localHilbert p t).toNat : ℕ∞) ≤ ((t+n).choose n : ℕ∞) := by
      rwa [ENat.natCast_toNat hne]
    exact_mod_cast hc
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalHilbertGrowthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem localHilbert_polynomial_degree_le {n : ℕ} (V : AffineVariety n)
    (p : Point n) (P : Polynomial ℚ)
    (hP : ∀ᶠ t : ℕ in Filter.atTop,
      P.eval (t : ℚ) = ((V.localHilbert p t).toNat : ℚ)) :
    P.natDegree ≤ n := by
  let Q : Polynomial ℚ := (Polynomial.X + Polynomial.C (n : ℚ))^n
  have hbounds : ∀ᶠ t : ℕ in Filter.atTop,
      0 ≤ P.eval (t : ℚ) ∧ P.eval (t : ℚ) ≤ Q.eval (t : ℚ) := by
    filter_upwards [hP] with t ht
    obtain ⟨a, ha, hbound⟩ := localHilbert_finite_value V p t
    rw [ha, ENat.toNat_natCast] at ht
    rw [ht]
    refine ⟨Nat.cast_nonneg a, ?_⟩
    simp only [Q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact_mod_cast hbound.trans (Nat.choose_le_pow (t+n) n)
  have hdegree : Q.natDegree ≤ n := by
    exact Polynomial.natDegree_pow_le.trans
      (by rw [Polynomial.natDegree_X_add_C]; simp)
  exact (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds P Q
    (hbounds.mono (fun _ h => h.1)) (hbounds.mono (fun _ h => h.2))).trans hdegree
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalHilbertCarrierSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open IsLocalRing
theorem carrierLocalRing_noetherian {n : ℕ} (V : AffineVariety n) (p : Point n) :
    IsNoetherianRing (CarrierLocalRing V p) := by
  infer_instance
theorem carrierMaximalIdeal_isMaximal {n : ℕ} (V : AffineVariety n)
    (p : Point n) (hp : p ∈ V.points) : (carrierMaximalIdeal V p).IsMaximal := by
  have hVP : V.ideal ≤ pointIdeal p := by
    intro f hf
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff p f).mpr (hp f hf)
  have hpoint : (pointIdeal p).map (algebraMap (Poly n) (PointLocalRing p)) =
      maximalIdeal (PointLocalRing p) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal p) (PointLocalRing p)
  have hlocal : localizedIdeal V.ideal p ≤ maximalIdeal (PointLocalRing p) := by
    have h := Ideal.map_mono (f := algebraMap (Poly n) (PointLocalRing p)) hVP
    rwa [hpoint] at h
  unfold carrierMaximalIdeal
  rw [← Ideal.map_map, hpoint]
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le
    (Ideal.Quotient.mk_surjective (I := localizedIdeal V.ideal p))
  simpa using hlocal
theorem localHilbert_zero_off {n : ℕ} (V : AffineVariety n)
    (p : Point n) (hp : p ∉ V.points) (t : ℕ) : V.localHilbert p t = 0 := by
  have hnot : ¬ ∀ f ∈ V.ideal, MvPolynomial.aeval p f = 0 := hp
  push Not at hnot
  obtain ⟨f, hf, hfp⟩ := hnot
  have hfnot : f ∉ pointIdeal p := by
    intro h
    exact hfp ((MvPolynomial.mem_vanishingIdeal_singleton_iff p f).mp h)
  have htop : localizedIdeal (V.ideal ⊔ pointIdeal p^(t+1)) p = ⊤ := by
    exact Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hf))
      ((IsLocalization.AtPrime.isUnit_to_map_iff (PointLocalRing p) (pointIdeal p) f).mpr hfnot)
  unfold AffineVariety.localHilbert localLengthAt
  rw [htop]
  simp
theorem carrier_power_length_finite {n : ℕ} (V : AffineVariety n) (p : Point n)
    (t : ℕ) : ∃ a : ℕ,
      Module.length (CarrierLocalRing V p)
        (CarrierLocalRing V p ⧸ carrierMaximalIdeal V p^(t+1)) = (a : ℕ∞) ∧
      a ≤ (t+n).choose n := by
  obtain ⟨a, ha, hbound⟩ := localHilbert_finite_value V p t
  rw [curve_localHilbert_carrier] at ha
  exact ⟨a, ha, hbound⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Foundations.LocalHilbert
noncomputable section
namespace DistinctDistances
noncomputable section
namespace AffineVariety
variable {n : ℕ}
theorem localHilbert_eventually_polynomial (V : AffineVariety n) (x : Point n) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧ ∃ N : ℕ, ∀ t ≥ N,
      ∃ a : ℕ, V.localHilbert x t = (a : ℕ∞) ∧ P.eval (t : ℚ) = (a : ℚ) := by
  classical
  by_cases hx : x ∈ V.points
  · letI := TrackA.carrierLocalRing_noetherian V x
    letI := TrackA.carrierMaximalIdeal_isMaximal V x hx
    obtain ⟨P, hP⟩ := OAI.Lech.IdealGraded.eventuallyPolynomial_length
      (R := TrackA.CarrierLocalRing V x) (TrackA.carrierMaximalIdeal V x)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
    let Q : Polynomial ℚ := P.comp (Polynomial.X + Polynomial.C 1)
    have hQ (t : ℕ) (ht : N ≤ t) :
        Q.eval (t : ℚ) = ((V.localHilbert x t).toNat : ℚ) := by
      calc
        Q.eval (t : ℚ) = P.eval ((t+1 : ℕ) : ℚ) := by simp [Q]
        _ = ((Module.length (TrackA.CarrierLocalRing V x)
            (TrackA.CarrierLocalRing V x ⧸ TrackA.carrierMaximalIdeal V x^(t+1))).toNat : ℚ) :=
          (hN (t+1) (by omega)).symm
        _ = ((V.localHilbert x t).toNat : ℚ) := by
          rw [TrackA.curve_localHilbert_carrier]
    refine ⟨Q, TrackA.localHilbert_polynomial_degree_le V x Q
      (Filter.eventually_atTop.2 ⟨N, hQ⟩), N, ?_⟩
    intro t ht
    obtain ⟨a, ha, _⟩ := TrackA.localHilbert_finite_value V x t
    refine ⟨a, ha, ?_⟩
    simpa only [ha, ENat.toNat_natCast] using hQ t ht
  · refine ⟨0, by simp, 0, ?_⟩
    intro t _
    exact ⟨0, TrackA.localHilbert_zero_off V x hx t, by simp⟩
noncomputable def localHilbertPolynomial (V : AffineVariety n) (x : Point n) : Polynomial ℚ :=
  (localHilbert_eventually_polynomial V x).choose
noncomputable def localDimension (V : AffineVariety n) (x : Point n) : ℕ :=
  (V.localHilbertPolynomial x).natDegree
noncomputable def multiplicity (V : AffineVariety n) (x : Point n) : ℚ :=
  (V.localDimension x).factorial * (V.localHilbertPolynomial x).coeff (V.localDimension x)
theorem multiplicity_pos (V : AffineVariety n) (x : Point n) (hx : x ∈ V) :
    0 < V.multiplicity x := by
  classical
  have hxvan : ∀ f ∈ V.ideal, MvPolynomial.aeval x f = 0 := by
    change x ∈ MvPolynomial.zeroLocus ℂ V.ideal at hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    intro f hf
    simpa [MvPolynomial.aeval_eq_eval] using hx f hf
  have hVle : V.ideal ≤ pointIdeal x := by
    intro f hf
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).2 (hxvan f hf)
  have hlength_pos (t : ℕ) : 0 < V.localHilbert x t := by
    have hpow : pointIdeal x ^ (t + 1) ≤ pointIdeal x :=
      Ideal.pow_le_self (by omega)
    have hsum : V.ideal ⊔ pointIdeal x ^ (t + 1) ≤ pointIdeal x := sup_le hVle hpow
    have hlocal_le : localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x ≤
        (pointIdeal x).map (algebraMap (Poly n) (PointLocalRing x)) :=
      Ideal.map_mono hsum
    have hmax : ((pointIdeal x).map
        (algebraMap (Poly n) (PointLocalRing x))).IsMaximal := by
      infer_instance
    have hlocal_ne : localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x ≠ ⊤ := by
      intro htop
      have hMtop : (pointIdeal x).map (algebraMap (Poly n) (PointLocalRing x)) = ⊤ := by
        apply top_unique
        simpa [htop] using hlocal_le
      exact hmax.ne_top hMtop
    have hquot : Nontrivial
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
      Ideal.Quotient.nontrivial_iff.mpr hlocal_ne
    change 0 < Module.length (PointLocalRing x)
      (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
    exact Module.length_pos_iff.mpr hquot
  let P : Polynomial ℚ := V.localHilbertPolynomial x
  obtain ⟨N, hN⟩ := (V.localHilbert_eventually_polynomial x).choose_spec.2
  have hPeval_pos (t : ℕ) (ht : N ≤ t) : 0 < P.eval (t : ℚ) := by
    obtain ⟨a, ha, heval⟩ := hN t ht
    have ha_pos : 0 < a := by
      have hpos : (0 : ℕ∞) < (a : ℕ∞) := by
        rw [← ha]
        exact hlength_pos t
      exact_mod_cast hpos
    have heval' : P.eval (t : ℚ) = (a : ℚ) := by
      simpa [P, AffineVariety.localHilbertPolynomial] using heval
    rw [heval']
    exact_mod_cast ha_pos
  have hlead_pos : 0 < P.leadingCoeff := by
    by_cases hdeg0 : P.natDegree = 0
    · have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hpos := hPeval_pos N le_rfl
      rw [hconst] at hpos ⊢
      simpa [Polynomial.leadingCoeff] using hpos
    · have hdeg : 0 < P.degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg0)
      by_contra hnot
      have hnonpos : P.leadingCoeff ≤ 0 := le_of_not_gt hnot
      have hbot := P.tendsto_atBot_of_leadingCoeff_nonpos hdeg hnonpos
      have hneg : ∀ᶠ t : ℚ in Filter.atTop, P.eval t < 0 :=
        hbot.eventually_lt_atBot 0
      have hnegNat : ∀ᶠ t : ℕ in Filter.atTop, P.eval (t : ℚ) < 0 :=
        tendsto_natCast_atTop_atTop.eventually hneg
      have hfalse : ∀ᶠ t : ℕ in Filter.atTop, False :=
        (Filter.eventually_atTop.mpr ⟨N, fun t ht => hPeval_pos t ht⟩).and hnegNat |>.mono
          (fun _ ⟨hpos, hneg⟩ => (not_lt_of_ge hpos.le) hneg)
      obtain ⟨t, ht⟩ := hfalse.exists
      exact ht
  have hcoeff_pos : 0 < P.coeff P.natDegree := by
    change 0 < P.coeff P.natDegree at hlead_pos
    exact hlead_pos
  have hfactorial_pos : (0 : ℚ) < (P.natDegree.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos P.natDegree
  change 0 < (P.natDegree.factorial : ℚ) * P.coeff P.natDegree
  exact mul_pos hfactorial_pos hcoeff_pos
theorem multiplicity_eq_zero_off (V : AffineVariety n) (x : Point n) (hx : x ∉ V) :
    V.multiplicity x = 0 := by
  classical
  have hx' : x ∉ V.points := hx
  have hnotforall : ¬ ∀ f, f ∈ V.ideal → MvPolynomial.aeval x f = 0 := by
    simpa [AffineVariety.points, MvPolynomial.mem_zeroLocus_iff] using hx'
  push Not at hnotforall
  obtain ⟨f, hf, hfx⟩ := hnotforall
  have hfnot : f ∉ pointIdeal x := by
    intro h
    change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n)) at h
    exact hfx ((MvPolynomial.mem_vanishingIdeal_singleton_iff x f).1 h)
  have hlocal_top (t : ℕ) :
      localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t+1)) x = ⊤ := by
    exact Ideal.eq_top_of_isUnit_mem
      (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t+1)) x)
      (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left hf))
      ((IsLocalization.AtPrime.isUnit_to_map_iff (PointLocalRing x) (pointIdeal x) f).2 hfnot)
  have hlocal_zero (t : ℕ) : V.localHilbert x t = 0 := by
    unfold localHilbert localLengthAt
    rw [hlocal_top]
    simp
  have hpoly : V.localHilbertPolynomial x = 0 := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    obtain ⟨N, hN⟩ := (V.localHilbert_eventually_polynomial x).choose_spec.2
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun t ht => hN t ht⟩] with t ht
    obtain ⟨a, ha, heval⟩ := ht
    rw [hlocal_zero t] at ha
    have hcast : (a : ℚ) = 0 := by exact_mod_cast ha.symm
    have heval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := by
      simpa [AffineVariety.localHilbertPolynomial] using heval
    simpa using heval'.trans hcast
  simp [multiplicity, localDimension, hpoly]
end AffineVariety
open scoped BigOperators
noncomputable def differential {n : ℕ} (f : Poly n) (x : Point n) : Point n →ₗ[ℂ] ℂ :=
  ∑ i : Fin n, (MvPolynomial.aeval x (MvPolynomial.pderiv i f)) • LinearMap.proj i
def AffineVariety.tangentSpace {n : ℕ} (V : AffineVariety n) (x : Point n) :
    Submodule ℂ (Point n) :=
  ⨅ f : V.ideal, LinearMap.ker (differential f.val x)
def AffineVariety.IsSmoothAt {n : ℕ} (V : AffineVariety n) (x : Point n) : Prop :=
  x ∈ V ∧ Module.finrank ℂ (V.tangentSpace x) = V.localDimension x
def chartPullback {n : ℕ} (i : Fin (n+1)) : Poly (n+1) →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (Fin.insertNth i (MvPolynomial.C 1) MvPolynomial.X)
def ProjectiveVariety.affineChart {n : ℕ} (V : ProjectiveVariety (n+1))
    (i : Fin (n+1)) : AffineVariety n :=
  AffineVariety.ofIdeal (V.ideal.map (chartPullback i).toRingHom)
def chartCoordinates {n : ℕ} (i : Fin (n+1)) (p : ProjectivePoint (n+1)) : Point n :=
  fun j => p.rep (i.succAbove j) / p.rep i
theorem exists_nonzero_coordinate {n : ℕ} (p : ProjectivePoint n) :
    ∃ i : Fin n, p.rep i ≠ 0 := by
  by_contra h
  apply p.rep_nonzero
  funext i
  exact not_not.mp (fun hi => h ⟨i, hi⟩)
def chartIndex {n : ℕ} (p : ProjectivePoint n) : Fin n :=
  (exists_nonzero_coordinate p).choose
theorem chartIndex_nonzero {n : ℕ} (p : ProjectivePoint n) : p.rep (chartIndex p) ≠ 0 :=
  (exists_nonzero_coordinate p).choose_spec
def ProjectiveVariety.multiplicity {n : ℕ} (V : ProjectiveVariety (n+1))
    (p : ProjectivePoint (n+1)) : ℚ :=
  (V.affineChart (chartIndex p)).multiplicity (chartCoordinates (chartIndex p) p)
theorem ProjectiveVariety.chart_mem_iff {n : ℕ} (V : ProjectiveVariety (n+1))
    (p : ProjectivePoint (n+1)) (i : Fin (n+1)) (hi : p.rep i ≠ 0) :
    chartCoordinates i p ∈ V.affineChart i ↔ p ∈ V := by
  let q : Point (n+1) := Fin.insertNth i 1 (chartCoordinates i p)
  have hq : q ≠ 0 := by
    intro h
    have hzero := congrFun h i
    simpa [q] using hzero
  have hscale : q = (p.rep i)⁻¹ • p.rep := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with hij | ⟨k, hk⟩
    · subst j
      simp [q, hi]
    · subst j
      simp [q, chartCoordinates, div_eq_mul_inv, mul_comm]
  have hproj : Projectivization.mk ℂ q hq = p := by
    rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' ℂ q p.rep hq p.rep_nonzero).2
      ⟨(p.rep i)⁻¹, hscale.symm⟩
  have hchart : chartCoordinates i p ∈ V.affineChart i ↔ q ∈ V.affineCone.points := by
    change chartCoordinates i p ∈
      (AffineVariety.ofIdeal (V.ideal.map (chartPullback i).toRingHom)).points ↔ _
    rw [AffineVariety.points_ofIdeal]
    calc
      chartCoordinates i p ∈
          MvPolynomial.zeroLocus ℂ (V.ideal.map (chartPullback i).toRingHom) ↔
          V.ideal.map (chartPullback i).toRingHom ≤
            RingHom.ker (MvPolynomial.aeval (chartCoordinates i p)).toRingHom := by
        change (∀ f ∈ V.ideal.map (chartPullback i).toRingHom,
            MvPolynomial.aeval (chartCoordinates i p) f = 0) ↔
          ∀ f, f ∈ V.ideal.map (chartPullback i).toRingHom →
            (MvPolynomial.aeval (chartCoordinates i p)).toRingHom f = 0
        exact Iff.rfl
      _ ↔ V.ideal ≤ Ideal.comap (chartPullback i).toRingHom
          (RingHom.ker (MvPolynomial.aeval (chartCoordinates i p)).toRingHom) :=
        Ideal.map_le_iff_le_comap
      _ ↔ q ∈ V.affineCone.points := by
        simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker,
          AffineVariety.points, ProjectiveVariety.affineCone,
          MvPolynomial.mem_zeroLocus_iff]
        have heval (f : Poly (n+1)) :
            MvPolynomial.aeval (chartCoordinates i p) (chartPullback i f) =
              MvPolynomial.aeval q f := by
          rw [chartPullback, MvPolynomial.comp_aeval_apply]
          apply congrArg (fun z : Point (n+1) => MvPolynomial.eval z f)
          funext j
          rcases Fin.eq_self_or_eq_succAbove i j with hij | ⟨k, hk⟩
          · subst j
            simp [q]
          · subst j
            simp [q]
        constructor
        · intro h f hf
          rw [← heval f]
          exact h (x := f) hf
        · intro h f hf
          change MvPolynomial.aeval (chartCoordinates i p) (chartPullback i f) = 0
          rw [heval f]
          exact h f hf
  constructor
  · intro hx
    have hqV := hchart.mp hx
    have hpq : Projectivization.mk ℂ q hq ∈ V :=
      (ProjectiveVariety.mem_points_mk_iff V q hq).2 hqV
    rw [hproj] at hpq
    exact hpq
  · intro hp
    have hpq : Projectivization.mk ℂ q hq ∈ V := hproj.symm ▸ hp
    exact hchart.mpr ((ProjectiveVariety.mem_points_mk_iff V q hq).mp hpq)
end
end DistinctDistances
end

-- DistinctDistances.TrackA.ChartAmbientSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical Ring
open MvPolynomial
def pointLocalEvaluation {n : ℕ} (p : Point n) : PointLocalRing p →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := (pointIdeal p).primeCompl) (f := MvPolynomial.aeval p)
    (fun s => isUnit_iff_ne_zero.mpr (fun h =>
      s.property ((MvPolynomial.mem_vanishingIdeal_singleton_iff p s.val).mpr h)))
@[simp] theorem pointLocalEvaluation_map {n : ℕ} (p : Point n) (f : Poly n) :
    pointLocalEvaluation p (algebraMap (Poly n) (PointLocalRing p) f) =
      MvPolynomial.aeval p f := by
  exact IsLocalization.lift_eq _ f
instance pointLocalEvaluation_isLocalHom {n : ℕ} (p : Point n) :
    IsLocalHom (pointLocalEvaluation p).toRingHom := by
  constructor
  intro a ha
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (pointIdeal p).primeCompl a
  apply (IsLocalization.AtPrime.isUnit_mk'_iff (PointLocalRing p) (pointIdeal p) r s).mpr
  intro hr
  have hrzero : MvPolynomial.aeval p r = 0 :=
    (MvPolynomial.mem_vanishingIdeal_singleton_iff p r).mp hr
  have hsnonzero : MvPolynomial.aeval p s.val ≠ 0 := by
    intro h
    exact s.property ((MvPolynomial.mem_vanishingIdeal_singleton_iff p s.val).mpr h)
  have he := congrArg (pointLocalEvaluation p)
    (IsLocalization.mk'_spec (PointLocalRing p) r s)
  simp only [map_mul, pointLocalEvaluation_map, hrzero] at he
  exact ha.ne_zero ((mul_eq_zero.mp he).resolve_right hsnonzero)
def chartAmbientCoordinate {n : ℕ} (j k : Fin (n+1)) : Poly n :=
  Fin.insertNth (α := fun _ => Poly n) j 1 MvPolynomial.X k
@[simp] theorem chartAmbientCoordinate_eval {n : ℕ} (j k : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hj : p.rep j ≠ 0) :
    MvPolynomial.aeval (chartCoordinates j p) (chartAmbientCoordinate j k) =
      p.rep k / p.rep j := by
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨a, rfl⟩
  · simp [chartAmbientCoordinate, hj]
  · simp [chartAmbientCoordinate, chartCoordinates]
theorem chartAmbientCoordinate_isUnit {n : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    IsUnit (algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
      (chartAmbientCoordinate j i)) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff
    (PointLocalRing (chartCoordinates j p)) (pointIdeal (chartCoordinates j p)) _).mpr
  intro h
  have hz := (MvPolynomial.mem_vanishingIdeal_singleton_iff
    (chartCoordinates j p) (chartAmbientCoordinate j i)).mp h
  rw [chartAmbientCoordinate_eval j i p hj] at hz
  exact div_ne_zero hi hj hz
def chartAmbientPullback {n : ℕ} (i j : Fin (n+1)) (p : ProjectivePoint (n+1)) :
    Poly n →ₐ[ℂ] PointLocalRing (chartCoordinates j p) :=
  MvPolynomial.aeval (fun k =>
    algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
      (chartAmbientCoordinate j (i.succAbove k)) *
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
        (chartAmbientCoordinate j i))⁻¹ʳ)
theorem chartAmbientPullback_eval {n : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0)
    (f : Poly n) :
    pointLocalEvaluation (chartCoordinates j p) (chartAmbientPullback i j p f) =
      MvPolynomial.aeval (chartCoordinates i p) f := by
  suffices he : (pointLocalEvaluation (chartCoordinates j p)).comp
      (chartAmbientPullback i j p) = MvPolynomial.aeval (chartCoordinates i p) from
    congrArg (fun h : Poly n →ₐ[ℂ] ℂ => h f) he
  ext k
  simp only [AlgHom.comp_apply, chartAmbientPullback, MvPolynomial.aeval_X, map_mul]
  rw [pointLocalEvaluation_map, chartAmbientCoordinate_eval j (i.succAbove k) p hj]
  let d := algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
    (chartAmbientCoordinate j i)
  have hd := chartAmbientCoordinate_isUnit i j p hi hj
  have hinv : pointLocalEvaluation (chartCoordinates j p) d⁻¹ʳ =
      (p.rep i / p.rep j)⁻¹ := by
    have he := congrArg (pointLocalEvaluation (chartCoordinates j p)) (Ring.mul_inverse_cancel d hd)
    simp only [map_mul, map_one] at he
    have hed : pointLocalEvaluation (chartCoordinates j p) d = p.rep i / p.rep j := by
      simpa only [d, pointLocalEvaluation_map] using chartAmbientCoordinate_eval j i p hj
    rw [hed] at he
    exact eq_inv_of_mul_eq_one_right he
  rw [hinv]
  change p.rep (i.succAbove k) / p.rep j * (p.rep i / p.rep j)⁻¹ =
    p.rep (i.succAbove k) / p.rep i
  field_simp
def chartPointLocalHom {n : ℕ} (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    PointLocalRing (chartCoordinates i p) →ₐ[ℂ] PointLocalRing (chartCoordinates j p) :=
  IsLocalization.liftAlgHom (M := (pointIdeal (chartCoordinates i p)).primeCompl)
    (f := chartAmbientPullback i j p) (fun s =>
      isUnit_of_map_unit (pointLocalEvaluation (chartCoordinates j p)).toRingHom
        (chartAmbientPullback i j p s.val)
        (isUnit_iff_ne_zero.mpr (by
          change pointLocalEvaluation (chartCoordinates j p)
            (chartAmbientPullback i j p s.val) ≠ 0
          rw [chartAmbientPullback_eval i j p hi hj]
          intro h
          exact s.property ((MvPolynomial.mem_vanishingIdeal_singleton_iff
            (chartCoordinates i p) s.val).mpr h))))
@[simp] theorem chartPointLocalHom_map {n : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) (f : Poly n) :
    chartPointLocalHom i j p hi hj
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates i p)) f) =
      chartAmbientPullback i j p f := by
  exact IsLocalization.lift_eq _ f
theorem algHom_map_ring_inverse {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (a : A) (ha : IsUnit a) :
    f a⁻¹ʳ = (f a)⁻¹ʳ := by
  obtain ⟨u, rfl⟩ := ha
  change f (u : A)⁻¹ʳ = ((Units.map f.toMonoidHom u : Bˣ) : B)⁻¹ʳ
  rw [Ring.inverse_unit, Ring.inverse_unit]
  change (↑(Units.map f.toMonoidHom u⁻¹) : B) =
    (↑((Units.map f.toMonoidHom u)⁻¹) : B)
  rw [map_inv]
theorem chartPointLocalHom_coordinate {n : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0)
    (k : Fin (n+1)) :
    chartPointLocalHom i j p hi hj
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates i p))
        (chartAmbientCoordinate i k)) =
      algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
        (chartAmbientCoordinate j k) *
        (algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
          (chartAmbientCoordinate j i))⁻¹ʳ := by
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨a, hk⟩
  · subst k
    simp only [chartAmbientCoordinate, Fin.insertNth_apply_same, map_one]
    exact (Ring.mul_inverse_cancel _ (chartAmbientCoordinate_isUnit i j p hi hj)).symm
  · subst k
    rw [chartPointLocalHom_map]
    simp [chartAmbientPullback, chartAmbientCoordinate]
theorem chartPointLocalHom_comp {n : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    (chartPointLocalHom j i p hj hi).comp (chartPointLocalHom i j p hi hj) =
      AlgHom.id ℂ (PointLocalRing (chartCoordinates i p)) := by
  apply IsLocalization.algHom_ext (pointIdeal (chartCoordinates i p)).primeCompl
  ext k
  change chartPointLocalHom j i p hj hi
    (chartPointLocalHom i j p hi hj
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates i p)) (MvPolynomial.X k))) =
    algebraMap (Poly n) (PointLocalRing (chartCoordinates i p)) (MvPolynomial.X k)
  have hX : MvPolynomial.X k = chartAmbientCoordinate i (i.succAbove k) := by
    simp [chartAmbientCoordinate]
  rw [hX, chartPointLocalHom_coordinate, map_mul,
    algHom_map_ring_inverse _ _ (chartAmbientCoordinate_isUnit i j p hi hj),
    chartPointLocalHom_coordinate, chartPointLocalHom_coordinate]
  have hself : chartAmbientCoordinate i i = 1 := by simp [chartAmbientCoordinate]
  rw [hself, map_one, one_mul]
  rw [Ring.inverse_inverse (chartAmbientCoordinate_isUnit j i p hj hi),
    Ring.inverse_mul_cancel_right _ _ (chartAmbientCoordinate_isUnit j i p hj hi)]
def chartPointLocalEquiv {n : ℕ} (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    PointLocalRing (chartCoordinates i p) ≃ₐ[ℂ] PointLocalRing (chartCoordinates j p) :=
  AlgEquiv.ofAlgHom (chartPointLocalHom i j p hi hj) (chartPointLocalHom j i p hj hi)
    (chartPointLocalHom_comp j i p hj hi) (chartPointLocalHom_comp i j p hi hj)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveChartSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal254x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def projectiveLinearSlice {n : ℕ} (V : ProjectiveVariety n) (ℓ : Poly n) :
    AffineVariety n := AffineVariety.ofIdeal (V.ideal ⊔ Ideal.span {ℓ - 1})
theorem linearSlice_points {n : ℕ} (V : ProjectiveVariety n) (ℓ : Poly n)
    (x : Point n) :
    x ∈ (projectiveLinearSlice V ℓ).points ↔
      x ∈ V.affineCone.points ∧ MvPolynomial.eval x ℓ = 1 := by
  rw [projectiveLinearSlice, AffineVariety.points_ofIdeal]
  constructor
  · intro hx
    refine ⟨fun f hf => hx f (Ideal.mem_sup_left hf), ?_⟩
    have h := hx (ℓ - 1) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    simpa only [map_sub, map_one, sub_eq_zero, MvPolynomial.aeval_eq_eval] using h
  · rintro ⟨hx, hℓ⟩
    have hI : V.ideal ≤ MvPolynomial.vanishingIdeal ℂ {x} := by
      intro f hf
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).2 (hx f hf)
    have hℓI : Ideal.span {ℓ - 1} ≤ MvPolynomial.vanishingIdeal ℂ {x} := by
      apply Ideal.span_le.mpr
      rintro f rfl
      apply (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).2
      simpa only [MvPolynomial.aeval_eq_eval, map_sub, map_one, hℓ, sub_self]
    intro f hf
    exact (sup_le hI hℓI hf) x rfl
theorem cone_smul_mem {n : ℕ} (V : ProjectiveVariety n) (x : Point n)
    (hx : x ∈ V.affineCone.points) (c : ℂ) : c • x ∈ V.affineCone.points := by
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  simp only [map_sum, MvPolynomial.aeval_eq_eval]
  apply Finset.sum_eq_zero
  intro d hd
  rw [Bridges.homogeneous_eval_smul _ (MvPolynomial.homogeneousComponent_isHomogeneous d f)]
  have hfI := MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hf d
  have hz := hx (MvPolynomial.homogeneousComponent d f) hfI
  have hz' : MvPolynomial.eval x (MvPolynomial.homogeneousComponent d f) = 0 := by
    simpa only [MvPolynomial.aeval_eq_eval] using hz
  rw [hz', mul_zero]
def chartHomogenize {n : ℕ} (ℓ : Poly n) (D : ℕ) (f : Poly n) : Poly n :=
  ∑ i ∈ Finset.range (D + 1), ℓ ^ (D-i) * MvPolynomial.homogeneousComponent i f
theorem chartHomogenize_homogeneous {n D : ℕ} (ℓ f : Poly n)
    (hℓ : ℓ.IsHomogeneous 1) : (chartHomogenize ℓ D f).IsHomogeneous D := by
  unfold chartHomogenize
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp := hℓ.pow (D-i)
  have hf := MvPolynomial.homogeneousComponent_isHomogeneous i f
  convert hp.mul hf using 1 <;> omega
theorem chart_components_sum {n D : ℕ} (f : Poly n) (hf : f.totalDegree ≤ D) :
    ∑ i ∈ Finset.range (D+1), MvPolynomial.homogeneousComponent i f = f := by
  calc
    _ = ∑ i ∈ Finset.range (f.totalDegree+1), MvPolynomial.homogeneousComponent i f := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hf))
      intro i hi hnot
      have hnot' := (Finset.mem_range.not).mp hnot
      exact MvPolynomial.homogeneousComponent_eq_zero i f (by omega)
    _ = f := MvPolynomial.sum_homogeneousComponent f
theorem chartHomogenize_mod {n D : ℕ} (ℓ f : Poly n) (hf : f.totalDegree ≤ D)
    (I : Ideal (Poly n)) (hℓ : ℓ - 1 ∈ I) :
    Ideal.Quotient.mk I (chartHomogenize ℓ D f) = Ideal.Quotient.mk I f := by
  have hℓq : Ideal.Quotient.mk I ℓ = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hℓ
    simpa only [map_sub, map_one, sub_eq_zero] using h
  simp only [chartHomogenize, map_sum, map_mul, map_pow, hℓq, one_pow, one_mul]
  rw [← map_sum, chart_components_sum f hf]
theorem chartHomogenize_eval {n D : ℕ} (ℓ f : Poly n) (hf : f.totalDegree ≤ D)
    (x : Point n) (hℓ : MvPolynomial.eval x ℓ = 1) :
    MvPolynomial.eval x (chartHomogenize ℓ D f) = MvPolynomial.eval x f := by
  simp only [chartHomogenize, map_sum, map_mul, map_pow, hℓ, one_pow, one_mul]
  rw [← map_sum, chart_components_sum f hf]
theorem homogeneous_mem_linearSlice_iff {n d : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ f : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) (hf : f.IsHomogeneous d) :
    f ∈ (projectiveLinearSlice V ℓ).ideal ↔ f ∈ V.ideal := by
  constructor
  · intro hfs
    by_contra hfV
    have hprod : ℓ * f ∉ V.ideal := by
      intro h
      exact (hV.mem_or_mem h).elim hℓV hfV
    change ℓ * f ∉ V.affineCone.ideal at hprod
    rw [← AffineVariety.vanishingIdeal_points V.affineCone] at hprod
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hprod
    push Not at hprod
    obtain ⟨x, hx, hxf⟩ := hprod
    have hne : MvPolynomial.eval x ℓ * MvPolynomial.eval x f ≠ 0 := by
      simpa only [map_mul, MvPolynomial.aeval_eq_eval] using hxf
    have hxℓ : MvPolynomial.eval x ℓ ≠ 0 := (mul_ne_zero_iff.mp hne).1
    have hxf' : MvPolynomial.eval x f ≠ 0 := (mul_ne_zero_iff.mp hne).2
    let c : ℂ := (MvPolynomial.eval x ℓ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hxℓ
    have hy : c • x ∈ (projectiveLinearSlice V ℓ).points := by
      apply (linearSlice_points V ℓ _).2
      refine ⟨cone_smul_mem V x hx c, ?_⟩
      rw [Bridges.homogeneous_eval_smul ℓ hℓ]
      simpa only [pow_one, c] using inv_mul_cancel₀ hxℓ
    have hz := hy f hfs
    have hz' : c ^ d * MvPolynomial.eval x f = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval,
        Bridges.homogeneous_eval_smul f hf] using hz
    exact (mul_ne_zero (pow_ne_zero d hc) hxf') hz'
  · intro hfV
    exact Ideal.le_radical (Ideal.mem_sup_left hfV)
theorem chartHomogenize_mem_iff {n D : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ f : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) (hf : f.totalDegree ≤ D) :
    f ∈ (projectiveLinearSlice V ℓ).ideal ↔ chartHomogenize ℓ D f ∈ V.ideal := by
  rw [← homogeneous_mem_linearSlice_iff V hV ℓ _ hℓ hℓV
    (chartHomogenize_homogeneous ℓ f hℓ)]
  have hmod := chartHomogenize_mod ℓ f hf (projectiveLinearSlice V ℓ).ideal
    (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))))
  simp only [← Ideal.Quotient.eq_zero_iff_mem, hmod]
theorem linearSlice_ideal {n : ℕ} (V : ProjectiveVariety n) (hV : V.IsIrreducible)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hℓV : ℓ ∉ V.ideal) :
    (projectiveLinearSlice V ℓ).ideal = V.ideal ⊔ Ideal.span {ℓ - 1} := by
  apply le_antisymm
  · intro f hf
    have hpad := (chartHomogenize_mem_iff V hV ℓ f hℓ hℓV le_rfl).1 hf
    let I := V.ideal ⊔ Ideal.span {ℓ - 1}
    have hmod := chartHomogenize_mod ℓ f le_rfl I
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hmod]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hpad)
  · exact Ideal.le_radical
theorem linearSlice_irreducible {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) : (projectiveLinearSlice V ℓ).IsIrreducible := by
  refine ⟨?_, ?_⟩
  · intro htop
    have hone : (1 : Poly n) ∈ (projectiveLinearSlice V ℓ).ideal := by
      rw [htop]
      trivial
    exact hV.one_notMem ((homogeneous_mem_linearSlice_iff V hV ℓ 1 hℓ hℓV
      (MvPolynomial.isHomogeneous_one _ _)).1 hone)
  · intro f g hfg
    let f' := chartHomogenize ℓ f.totalDegree f
    let g' := chartHomogenize ℓ g.totalDegree g
    have hf' : f'.IsHomogeneous f.totalDegree := chartHomogenize_homogeneous ℓ f hℓ
    have hg' : g'.IsHomogeneous g.totalDegree := chartHomogenize_homogeneous ℓ g hℓ
    have hfg' : f' * g' ∈ (projectiveLinearSlice V ℓ).ideal := by
      rw [← AffineVariety.vanishingIdeal_points]
      intro x hx
      have hxℓ := ((linearSlice_points V ℓ x).1 hx).2
      have hz := hx (f*g) hfg
      change MvPolynomial.eval x (f'*g') = 0
      dsimp [f', g']
      rw [map_mul, chartHomogenize_eval ℓ f le_rfl x hxℓ,
        chartHomogenize_eval ℓ g le_rfl x hxℓ]
      simpa only [map_mul, MvPolynomial.aeval_eq_eval] using hz
    have hfgI := (homogeneous_mem_linearSlice_iff V hV ℓ _ hℓ hℓV (hf'.mul hg')).1 hfg'
    rcases hV.mem_or_mem hfgI with hf | hg
    · exact Or.inl ((chartHomogenize_mem_iff V hV ℓ f hℓ hℓV le_rfl).2 hf)
    · exact Or.inr ((chartHomogenize_mem_iff V hV ℓ g hℓ hℓV le_rfl).2 hg)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ChartIdealSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem chartPullback_rename {n : ℕ} (i : Fin (n+1)) (f : Poly n) :
    chartPullback i (MvPolynomial.rename i.succAbove f) = f := by
  have h : (chartPullback i).comp (MvPolynomial.rename i.succAbove) =
      AlgHom.id ℂ (Poly n) := by
    ext j
    simp [chartPullback]
  exact congrArg (fun F : Poly n →ₐ[ℂ] Poly n => F f) h
theorem chartPullback_eval {n : ℕ} (i : Fin (n+1)) (f : Poly (n+1)) (x : Point n) :
    MvPolynomial.eval x (chartPullback i f) =
      MvPolynomial.eval (Fin.insertNth i 1 x) f := by
  change MvPolynomial.aeval x (MvPolynomial.aeval
    (Fin.insertNth i (MvPolynomial.C 1) MvPolynomial.X) f) = _
  rw [MvPolynomial.comp_aeval_apply]
  have hcoords : (fun j : Fin (n+1) => MvPolynomial.aeval x
      (Fin.insertNth (α := fun _ => Poly n) i (MvPolynomial.C 1) MvPolynomial.X j)) =
      Fin.insertNth i 1 x := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩ <;> simp
  rw [hcoords, MvPolynomial.aeval_eq_eval]
theorem chart_points_from_cone {n : ℕ} (C : ProjectiveVariety (n+1))
    (i : Fin (n+1)) (y : Point (n+1)) (hy : y ∈ C.affineCone.points)
    (hyi : y i = 1) : (fun j => y (i.succAbove j)) ∈ (C.affineChart i).points := by
  have hsurj : Function.Surjective (chartPullback i) := fun f =>
    ⟨MvPolynomial.rename i.succAbove f, chartPullback_rename i f⟩
  have hvec : Fin.insertNth i 1 (fun j => y (i.succAbove j)) = y := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩ <;> simp [hyi]
  change (fun j => y (i.succAbove j)) ∈
    (AffineVariety.ofIdeal (C.ideal.map (chartPullback i).toRingHom)).points
  rw [AffineVariety.points_ofIdeal]
  intro f hf
  obtain ⟨g, hg, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective (chartPullback i).toRingHom hsurj).mp hf
  change MvPolynomial.eval (fun j => y (i.succAbove j)) (chartPullback i g) = 0
  rw [chartPullback_eval, hvec]
  simpa only [MvPolynomial.aeval_eq_eval] using hy g hg
theorem affineChart_ideal_exact {n : ℕ} (C : ProjectiveVariety (n+1)) (i : Fin (n+1)) :
    (C.affineChart i).ideal = C.ideal.map (chartPullback i).toRingHom := by
  apply le_antisymm
  · intro g hg
    let h : Poly (n+1) := MvPolynomial.rename i.succAbove g
    let D := g.totalDegree + 1
    let G := chartHomogenize (MvPolynomial.X i) D h
    have hhdegree : h.totalDegree < D :=
      (MvPolynomial.totalDegree_rename_le i.succAbove g).trans_lt (Nat.lt_succ_self _)
    have hhom : G.IsHomogeneous D :=
      chartHomogenize_homogeneous _ _ (MvPolynomial.isHomogeneous_X ℂ i)
    have hGmap : chartPullback i G = g := by
      have hXi : chartPullback i (MvPolynomial.X i) = 1 := by simp [chartPullback]
      simp only [G, chartHomogenize, map_sum, map_mul, map_pow, hXi, one_pow, one_mul]
      rw [← map_sum, chart_components_sum h hhdegree.le, chartPullback_rename]
    have hGideal : G ∈ C.ideal := by
      change G ∈ C.affineCone.ideal
      rw [← AffineVariety.vanishingIdeal_points]
      intro x hx
      change MvPolynomial.eval x G = 0
      by_cases hxi : x i = 0
      · simp only [G, chartHomogenize, map_sum, map_mul, map_pow, MvPolynomial.eval_X, hxi]
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hjD : j < D
        · rw [zero_pow (by omega : D-j ≠ 0), zero_mul]
        · rw [MvPolynomial.homogeneousComponent_eq_zero j h (by omega)]
          simp
      · let c : ℂ := (x i)⁻¹
        let y := c • x
        have hycone : y ∈ C.affineCone.points := cone_smul_mem C x hx c
        have hyi : y i = 1 := by simp [y, c, hxi]
        have hychart := chart_points_from_cone C i y hycone hyi
        have hgzero : MvPolynomial.eval (fun j => y (i.succAbove j)) g = 0 := by
          simpa only [MvPolynomial.aeval_eq_eval] using hychart g hg
        have hGzero : MvPolynomial.eval y G = 0 := by
          rw [chartHomogenize_eval _ h hhdegree.le y (by simpa using hyi)]
          rw [MvPolynomial.eval_rename]
          exact hgzero
        have hscale : c^D * MvPolynomial.eval x G = 0 := by
          rw [← Bridges.homogeneous_eval_smul G hhom c x]
          exact hGzero
        exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ (inv_ne_zero hxi))
    have hmap := Ideal.mem_map_of_mem (chartPullback i).toRingHom hGideal
    change chartPullback i G ∈ C.ideal.map (chartPullback i).toRingHom at hmap
    rwa [hGmap] at hmap
  · exact Ideal.le_radical
theorem chartPullback_nonzero {n : ℕ} (i : Fin (n+1)) (f : Poly (n+1))
    (hf : f ≠ 0) (d : ℕ) (hhom : f.IsHomogeneous d) : chartPullback i f ≠ 0 := by
  intro hzero
  have hprod : MvPolynomial.X i * f = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hxi : x i = 0
    · rw [hxi, zero_mul]
    · let c : ℂ := (x i)⁻¹
      let z : Point n := fun j => x (i.succAbove j) / x i
      have hvec : Fin.insertNth i 1 z = c • x := by
        funext j
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩
        · simp [c, hxi]
        · simp [z, c, div_eq_mul_inv, mul_comm]
      have hn : MvPolynomial.eval (c • x) f = 0 := by
        rw [← hvec, ← chartPullback_eval, hzero, map_zero]
      rw [Bridges.homogeneous_eval_smul f hhom] at hn
      have hxf := (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (inv_ne_zero hxi))
      rw [hxf, mul_zero]
  exact (mul_ne_zero (MvPolynomial.X_ne_zero i) hf) hprod
theorem principal_chart_equation {n : ℕ} (C : ProjectiveVariety (n+1))
    (f : Poly (n+1)) (hf : f ≠ 0) (hhom : f.IsHomogeneous f.totalDegree)
    (hC : C.ideal = Ideal.span {f}) (i : Fin (n+1)) :
    chartPullback i f ≠ 0 ∧ (C.affineChart i).ideal = Ideal.span {chartPullback i f} := by
  refine ⟨chartPullback_nonzero i f hf _ hhom, ?_⟩
  rw [affineChart_ideal_exact, hC, Ideal.map_span, Set.image_singleton]
  rfl
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ChartCarrierTransportSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical Ring
open MvPolynomial IsLocalRing
theorem chartPointLocalHom_homogeneous {n D : ℕ} (i j : Fin (n+1))
    (p : ProjectivePoint (n+1)) (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0)
    (f : Poly (n+1)) (hf : f.IsHomogeneous D) :
    chartPointLocalHom i j p hi hj
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates i p)) (chartPullback i f)) =
      (algebraMap (Poly n) (PointLocalRing (chartCoordinates j p))
        (chartAmbientCoordinate j i))⁻¹ʳ^D *
      algebraMap (Poly n) (PointLocalRing (chartCoordinates j p)) (chartPullback j f) := by
  let a : Fin (n+1) → PointLocalRing (chartCoordinates j p) := fun k =>
    algebraMap (Poly n) (PointLocalRing (chartCoordinates j p)) (chartAmbientCoordinate j k)
  let c := (a i)⁻¹ʳ
  have hcoords : (fun k : Fin (n+1) => chartAmbientPullback i j p
      (Fin.insertNth (α := fun _ => Poly n) i (MvPolynomial.C 1) MvPolynomial.X k)) =
      (fun k => c * a k) := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨l, hk⟩
    · subst k
      simp only [Fin.insertNth_apply_same, MvPolynomial.C_1, map_one]
      exact (Ring.inverse_mul_cancel _ (chartAmbientCoordinate_isUnit i j p hi hj)).symm
    · subst k
      simp only [Fin.insertNth_apply_succAbove, chartAmbientPullback, MvPolynomial.aeval_X]
      exact mul_comm _ _
  have hb : algebraMap (Poly n) (PointLocalRing (chartCoordinates j p)) (chartPullback j f) =
      MvPolynomial.aeval a f := by
    change (Algebra.algHom ℂ (Poly n) (PointLocalRing (chartCoordinates j p)))
      (MvPolynomial.aeval (Fin.insertNth j (MvPolynomial.C 1) MvPolynomial.X) f) = _
    rw [MvPolynomial.comp_aeval_apply]
    congr 1
  rw [chartPointLocalHom_map]
  change MvPolynomial.aeval _
    (MvPolynomial.aeval (Fin.insertNth i (MvPolynomial.C 1) MvPolynomial.X) f) = _
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.aeval (fun k => chartAmbientPullback i j p
      (Fin.insertNth (α := fun _ => Poly n) i (MvPolynomial.C 1) MvPolynomial.X k)) f = _
  rw [hcoords, hb]
  have hscale := GenericFiber.aeval_scale_of_isWeightedHomogeneous hf a c
  simpa only [Pi.one_apply, pow_one] using hscale
theorem chartPointLocalHom_carrier_le {n : ℕ} (V : ProjectiveVariety (n+1))
    (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    (localizedIdeal (V.affineChart i).ideal (chartCoordinates i p)).map
        (chartPointLocalHom i j p hi hj).toRingHom ≤
      localizedIdeal (V.affineChart j).ideal (chartCoordinates j p) := by
  have hgen (g : Poly (n+1)) (hg : g ∈ V.ideal) :
      chartPointLocalHom i j p hi hj
        (algebraMap (Poly n) (PointLocalRing (chartCoordinates i p)) (chartPullback i g)) ∈
      localizedIdeal (V.affineChart j).ideal (chartCoordinates j p) := by
    rw [← MvPolynomial.sum_homogeneousComponent g, map_sum, map_sum, map_sum]
    apply Ideal.sum_mem
    intro d hd
    rw [chartPointLocalHom_homogeneous i j p hi hj _
      (MvPolynomial.homogeneousComponent_isHomogeneous d g)]
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    apply Ideal.le_radical
    exact Ideal.mem_map_of_mem _
      (MvPolynomial.homogeneousComponent_mem_of_mem V.isHomogeneous hg d)
  unfold localizedIdeal
  rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro f hf
  rw [affineChart_ideal_exact] at hf
  have hsurj : Function.Surjective (chartPullback i).toRingHom := fun g =>
    ⟨MvPolynomial.rename i.succAbove g, chartPullback_rename i g⟩
  obtain ⟨g, hg, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective (chartPullback i).toRingHom hsurj).mp hf
  exact hgen g hg
theorem chartPointLocalEquiv_carrier {n : ℕ} (V : ProjectiveVariety (n+1))
    (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) :
    (localizedIdeal (V.affineChart i).ideal (chartCoordinates i p)).map
        (chartPointLocalEquiv i j p hi hj).toRingHom =
      localizedIdeal (V.affineChart j).ideal (chartCoordinates j p) := by
  apply le_antisymm (chartPointLocalHom_carrier_le V i j p hi hj)
  intro a ha
  let e := chartPointLocalEquiv i j p hi hj
  have hb : e.symm a ∈ localizedIdeal (V.affineChart i).ideal (chartCoordinates i p) :=
    chartPointLocalHom_carrier_le V j i p hj hi
      (Ideal.mem_map_of_mem e.symm.toRingHom ha)
  have hc := Ideal.mem_map_of_mem e.toRingHom hb
  change e (e.symm a) ∈
    (localizedIdeal (V.affineChart i).ideal (chartCoordinates i p)).map e.toRingHom at hc
  change a ∈
    (localizedIdeal (V.affineChart i).ideal (chartCoordinates i p)).map e.toRingHom
  simpa only [AlgEquiv.apply_symm_apply] using hc
theorem chartPointLocalEquiv_hilbert_ideal {n : ℕ} (V : ProjectiveVariety (n+1))
    (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) (t : ℕ) :
    (localizedIdeal ((V.affineChart i).ideal ⊔ pointIdeal (chartCoordinates i p)^(t+1))
      (chartCoordinates i p)).map (chartPointLocalEquiv i j p hi hj).toRingHom =
      localizedIdeal ((V.affineChart j).ideal ⊔ pointIdeal (chartCoordinates j p)^(t+1))
        (chartCoordinates j p) := by
  have hexpr (k : Fin (n+1)) :
      localizedIdeal ((V.affineChart k).ideal ⊔ pointIdeal (chartCoordinates k p)^(t+1))
        (chartCoordinates k p) =
      localizedIdeal (V.affineChart k).ideal (chartCoordinates k p) ⊔
        maximalIdeal (PointLocalRing (chartCoordinates k p))^(t+1) := by
    unfold localizedIdeal
    rw [Ideal.map_sup, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal (pointIdeal (chartCoordinates k p))
        (PointLocalRing (chartCoordinates k p))]
  rw [hexpr i, hexpr j, Ideal.map_sup, Ideal.map_pow,
    chartPointLocalEquiv_carrier V i j p hi hj]
  have hmax : (maximalIdeal (PointLocalRing (chartCoordinates i p))).map
      (chartPointLocalEquiv i j p hi hj).toRingHom =
      maximalIdeal (PointLocalRing (chartCoordinates j p)) :=
    IsLocalRing.map_ringEquiv_maximalIdeal (chartPointLocalEquiv i j p hi hj).toRingEquiv
  rw [hmax]
theorem affineChart_localHilbert_eq {n : ℕ} (V : ProjectiveVariety (n+1))
    (i j : Fin (n+1)) (p : ProjectivePoint (n+1))
    (hi : p.rep i ≠ 0) (hj : p.rep j ≠ 0) (t : ℕ) :
    (V.affineChart i).localHilbert (chartCoordinates i p) t =
      (V.affineChart j).localHilbert (chartCoordinates j p) t := by
  let e := Ideal.quotientEquivAlg _ _ (chartPointLocalEquiv i j p hi hj)
    (chartPointLocalEquiv_hilbert_ideal V i j p hi hj t).symm
  unfold AffineVariety.localHilbert localLengthAt
  rw [point_local_length_eq_complex_length (chartCoordinates i p),
    point_local_length_eq_complex_length (chartCoordinates j p)]
  exact e.toLinearEquiv.length_eq
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.LocalPolynomialComparisonSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
theorem localHilbertPolynomial_eventually {n : ℕ} (V : AffineVariety n) (p : Point n) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (V.localHilbertPolynomial p).eval (t : ℚ) = ((V.localHilbert p t).toNat : ℚ) := by
  obtain ⟨N, hN⟩ := (V.localHilbert_eventually_polynomial p).choose_spec.2
  filter_upwards [Filter.eventually_atTop.2 ⟨N, hN⟩] with t ht
  obtain ⟨a, ha, he⟩ := ht
  simpa only [AffineVariety.localHilbertPolynomial, ha, ENat.toNat_natCast] using he
theorem localHilbertPolynomial_eq_of_eventually {n m : ℕ}
    (V : AffineVariety n) (p : Point n) (W : AffineVariety m) (q : Point m)
    (h : ∀ᶠ t : ℕ in Filter.atTop, V.localHilbert p t = W.localHilbert q t) :
    V.localHilbertPolynomial p = W.localHilbertPolynomial q := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [localHilbertPolynomial_eventually V p,
    localHilbertPolynomial_eventually W q, h] with t hV hW ht
  rw [hV, hW, ht]
theorem multiplicity_eq_of_localHilbert_eq {n m : ℕ}
    (V : AffineVariety n) (p : Point n) (W : AffineVariety m) (q : Point m)
    (h : ∀ t, V.localHilbert p t = W.localHilbert q t) :
    V.multiplicity p = W.multiplicity q := by
  have hP := localHilbertPolynomial_eq_of_eventually V p W q (Filter.Eventually.of_forall h)
  simp only [AffineVariety.multiplicity, AffineVariety.localDimension, hP]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Foundations.Local
noncomputable section
namespace DistinctDistances
noncomputable section
namespace AffineVariety
variable {n : ℕ}
theorem ideal_le_pointIdeal_of_mem {V : AffineVariety n} {x : Point n}
    (hx : x ∈ V) : V.ideal ≤ pointIdeal x := by
  classical
  have hxvan : ∀ f ∈ V.ideal, MvPolynomial.aeval x f = 0 := by
    change x ∈ MvPolynomial.zeroLocus ℂ V.ideal at hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    intro f hf
    simpa [MvPolynomial.aeval_eq_eval] using hx f hf
  intro f hf
  change f ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
  exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).2 (hxvan f hf)
theorem dimension_eq_trdeg_toNat (V : AffineVariety n) [V.ideal.IsPrime] :
    V.dimension = (Algebra.trdeg ℂ (Poly n ⧸ V.ideal)).toNat := by
  have h := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg (K := ℂ)
    V.ideal (OAI.QuarticPowerFree.coordinateHilbert V.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal)
  change ((OAI.QuarticPowerFree.coordinateHilbert V.ideal).natDegree : Cardinal) = _ at h
  have h2 := congrArg Cardinal.toNat h
  simpa [AffineVariety.dimension, OAI.QuarticPowerFree.affineDimension] using h2
theorem krullDim_quotient_pointIdeal (x : Point n) :
    ringKrullDim (Poly n ⧸ pointIdeal x) = (0 : WithBot ℕ∞) := by
  classical
  have hker : RingHom.ker (MvPolynomial.aeval x : Poly n →ₐ[ℂ] ℂ).toRingHom
      = pointIdeal x := by
    ext f
    simp [pointIdeal, MvPolynomial.aeval_eq_eval]
  have hsurj : Function.Surjective
      (MvPolynomial.aeval x : Poly n →ₐ[ℂ] ℂ).toRingHom := by
    intro c
    exact ⟨MvPolynomial.C c, by simp⟩
  have e : (Poly n ⧸ pointIdeal x) ≃ₐ[ℂ] ℂ :=
    hker ▸ Ideal.quotientKerAlgEquivOfSurjective
      (f := (MvPolynomial.aeval x : Poly n →ₐ[ℂ] ℂ)) hsurj
  have h := e.ringKrullDim
  rw [ringKrullDim_eq_zero_of_field ℂ] at h
  exact h
theorem krullDim_local_eq_global (V : AffineVariety n) (x : Point n)
    [hprime : V.ideal.IsPrime] (hle : V.ideal ≤ pointIdeal x) :
    ringKrullDim (PointLocalRing x ⧸ localizedIdeal V.ideal x) =
      ringKrullDim (Poly n ⧸ V.ideal) := by
  classical
  have : (pointIdeal x).IsPrime := (pointIdeal_isMaximal x).isPrime
  have hpair := OAI.PiExponentJets.W24.polynomial_prime_pair_local_dimension
    (k := ℂ) (σ := Fin n) V.ideal (pointIdeal x) hle
  have hres : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ pointIdeal x) = (0 : WithBot ℕ∞) :=
    krullDim_quotient_pointIdeal x
  rw [hres, add_zero] at hpair
  have heq : localizedIdeal V.ideal x =
      OAI.PiExponentSiegel.W23.parameterLocalizedIdeal V.ideal (pointIdeal x) := rfl
  rw [heq]
  exact hpair
theorem dimension_cast_eq_krullDim (V : AffineVariety n) [V.ideal.IsPrime] :
    (V.dimension : WithBot ℕ∞) = ringKrullDim (Poly n ⧸ V.ideal) := by
  have hdim := dimension_eq_trdeg_toNat V
  have hkrull := OAI.PiExponentJets.W24.finiteType_domain_krullDim_eq_trdeg
    (k := ℂ) (B := (Poly n ⧸ V.ideal))
  rw [hdim, hkrull]
noncomputable def transGen (x : Point n) (i : Fin n) : Poly n :=
  MvPolynomial.X i - MvPolynomial.C (x i)
theorem totalDegree_transGen_le (x : Point n) (i : Fin n) :
    (transGen x i).totalDegree ≤ 1 := by
  unfold transGen
  calc (MvPolynomial.X i - MvPolynomial.C (x i)).totalDegree
      ≤ max (MvPolynomial.X i).totalDegree (MvPolynomial.C (x i)).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ 1 := by
        simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
theorem transGen_mem_pointIdeal (x : Point n) (i : Fin n) :
    transGen x i ∈ pointIdeal x := by
  change transGen x i ∈ MvPolynomial.vanishingIdeal ℂ ({x} : Set (Point n))
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simp only [Set.mem_singleton_iff] at hy
  subst hy
  unfold transGen
  simp
theorem transAeval_surjective (x : Point n) :
    Function.Surjective (MvPolynomial.aeval (fun i => transGen x i) :
      Poly n →ₐ[ℂ] Poly n) := by
  classical
  have hX : ∀ i : Fin n, MvPolynomial.X i ∈
      (MvPolynomial.aeval (fun i => transGen x i) : Poly n →ₐ[ℂ] Poly n).range := by
    intro i
    refine ⟨MvPolynomial.X i + MvPolynomial.C (x i), ?_⟩
    simp [transGen, map_add]
  have hrange : (MvPolynomial.aeval (fun i => transGen x i) :
      Poly n →ₐ[ℂ] Poly n).range = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hX i
  intro y
  have hy : y ∈ (MvPolynomial.aeval (fun i => transGen x i) :
    Poly n →ₐ[ℂ] Poly n).range := hrange ▸ Algebra.mem_top
  exact hy
theorem totalDegree_transMonomial_le (x : Point n) (d : Fin n →₀ ℕ) :
    ((∏ i ∈ d.support, (transGen x i) ^ (d i) : Poly n)).totalDegree ≤
      d.sum (fun _ e => e) := by
  calc ((∏ i ∈ d.support, (transGen x i) ^ (d i) : Poly n)).totalDegree
      ≤ ∑ i ∈ d.support, ((transGen x i) ^ (d i)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ d.support, (d i) * 1 := by
        apply Finset.sum_le_sum
        intro i _
        calc ((transGen x i) ^ (d i)).totalDegree
            ≤ (d i) * (transGen x i).totalDegree := MvPolynomial.totalDegree_pow _ _
          _ ≤ (d i) * 1 := Nat.mul_le_mul_left _ (totalDegree_transGen_le x i)
    _ = d.sum (fun _ e => e) := by
        simp [Finsupp.sum]
theorem pointIdeal_finsetProd_pow (x : Point n) (d : Fin n →₀ ℕ)
    (s : Finset (Fin n)) :
    (∏ i ∈ s, pointIdeal x ^ (d i) : Ideal (Poly n)) =
      pointIdeal x ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pow_add, ih]
theorem transMonomial_mem_pow (x : Point n) (d : Fin n →₀ ℕ) :
    (∏ i ∈ d.support, (transGen x i) ^ (d i) : Poly n) ∈
      pointIdeal x ^ (d.sum (fun _ e => e)) := by
  classical
  have hmem : ∀ i ∈ d.support, (transGen x i) ^ (d i) ∈ pointIdeal x ^ (d i) :=
    fun i _ => Ideal.pow_mem_pow (transGen_mem_pointIdeal x i) (d i)
  have hprod : (∏ i ∈ d.support, (transGen x i) ^ (d i) : Poly n) ∈
      ∏ i ∈ d.support, pointIdeal x ^ (d i) := Ideal.prod_mem_prod hmem
  have hpow : (∏ i ∈ d.support, pointIdeal x ^ (d i) : Ideal (Poly n)) =
      pointIdeal x ^ (∑ i ∈ d.support, d i) :=
    pointIdeal_finsetProd_pow x d d.support
  have hsum : (∑ i ∈ d.support, d i) = d.sum (fun _ e => e) := by
    simp [Finsupp.sum]
  rwa [hpow, hsum] at hprod
theorem transDecomp (x : Point n) (t : ℕ) (f : Poly n) :
    ∃ low high : Poly n, f = low + high ∧ low.totalDegree ≤ t ∧
      high ∈ pointIdeal x ^ (t + 1) := by
  classical
  obtain ⟨g, hg⟩ := transAeval_surjective x f
  let lowSet := g.support.filter (fun d => d.sum (fun _ e => e) ≤ t)
  let highSet := g.support.filter (fun d => t < d.sum (fun _ e => e))
  have hdisj : Disjoint lowSet highSet := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [lowSet, highSet, Finset.mem_filter] at hd1 hd2
    omega
  have hunion : lowSet ∪ highSet = g.support := by
    ext d
    simp only [lowSet, highSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases h : d.sum (fun _ e => e) ≤ t
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, by omega⟩
  have hgEq : g = (∑ d ∈ lowSet, MvPolynomial.monomial d (g.coeff d)) +
      (∑ d ∈ highSet, MvPolynomial.monomial d (g.coeff d)) := by
    rw [← Finset.sum_union hdisj, hunion]
    exact MvPolynomial.as_sum g
  have haeval_eq : ∀ d : Fin n →₀ ℕ, ∀ c : ℂ,
      (MvPolynomial.aeval (fun i => transGen x i) : Poly n →ₐ[ℂ] Poly n)
        (MvPolynomial.monomial d c) =
        MvPolynomial.C c * (∏ i ∈ d.support, (transGen x i) ^ (d i)) := by
    intro d c
    rw [MvPolynomial.aeval_monomial]
    simp [Finsupp.prod]
  refine ⟨(MvPolynomial.aeval (fun i => transGen x i) :
      Poly n →ₐ[ℂ] Poly n) (∑ d ∈ lowSet, MvPolynomial.monomial d (g.coeff d)),
    (MvPolynomial.aeval (fun i => transGen x i) :
      Poly n →ₐ[ℂ] Poly n) (∑ d ∈ highSet, MvPolynomial.monomial d (g.coeff d)),
    by rw [← map_add, ← hgEq, hg], ?_, ?_⟩
  · rw [map_sum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro d hd
    simp only [lowSet, Finset.mem_filter] at hd
    rw [haeval_eq]
    calc (MvPolynomial.C (g.coeff d) *
        (∏ i ∈ d.support, (transGen x i) ^ (d i))).totalDegree
        ≤ (MvPolynomial.C (g.coeff d)).totalDegree +
          (∏ i ∈ d.support, (transGen x i) ^ (d i)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + t := by
          apply Nat.add_le_add _ _
          · rw [MvPolynomial.totalDegree_C]
          · exact (totalDegree_transMonomial_le x d).trans hd.2
      _ = t := Nat.zero_add t
  · rw [map_sum]
    apply Ideal.sum_mem
    intro d hd
    simp only [highSet, Finset.mem_filter] at hd
    rw [haeval_eq]
    apply Ideal.mul_mem_left
    have hmem := transMonomial_mem_pow x d
    have hle : pointIdeal x ^ (d.sum (fun _ e => e)) ≤ pointIdeal x ^ (t + 1) :=
      Ideal.pow_le_pow_right (by omega : t + 1 ≤ d.sum (fun _ e => e))
    exact hle hmem
theorem finrank_quotient_le_hilbert (V : AffineVariety n) (x : Point n)
    (t : ℕ) :
    Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) ≤ V.hilbert t := by
  classical
  let K : Ideal (Poly n) := V.ideal ⊔ pointIdeal x ^ (t + 1)
  have hIK : V.ideal ≤ K := le_sup_left
  let q : (Poly n ⧸ V.ideal) →ₗ[ℂ] (Poly n ⧸ K) :=
    (Ideal.Quotient.factorₐ ℂ hIK).toLinearMap
  let f : V.restrictionSpace t →ₗ[ℂ] (Poly n ⧸ K) :=
    { toFun := fun y => q y.val
      map_add' := fun a b => q.map_add a.val b.val
      map_smul' := fun c a => q.map_smul c a.val }
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨low, high, hgh, hlow_deg, hhigh_mem⟩ := transDecomp x t g
    have hlow_mem : low ∈ OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t := by
      rwa [OAI.QuarticPowerFree.mem_totalSpace]
    have hsub : g - low ∈ K := by
      have h_eq : g - low = high := by linear_combination hgh
      rw [h_eq]
      exact Ideal.mem_sup_right hhigh_mem
    have himg : q ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap low) =
        Ideal.Quotient.mk K g := by
      have hQ : (Ideal.Quotient.factorₐ ℂ hIK)
          ((Ideal.Quotient.mkₐ ℂ V.ideal) low) =
          (Ideal.Quotient.mkₐ ℂ K) low := rfl
      have hQlin : q ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap low) =
          (Ideal.Quotient.mkₐ ℂ K) low := hQ
      rw [hQlin]
      show Ideal.Quotient.mk K low = Ideal.Quotient.mk K g
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      have h_neg : low - g = -(g - low) := by abel
      rw [h_neg]
      exact neg_mem hsub
    refine ⟨⟨(Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap low,
      ⟨low, hlow_mem, rfl⟩⟩, ?_⟩
    show q ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap low) = _
    rw [himg]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj
theorem isUnit_quotient_of_not_mem_pointIdeal (x : Point n)
    (K : Ideal (Poly n)) (t : ℕ) (hKsup : pointIdeal x ^ (t + 1) ≤ K)
    (b : Poly n) (hb : b ∉ pointIdeal x) :
    IsUnit (Ideal.Quotient.mk K b) := by
  classical
  have hp_max := pointIdeal_isMaximal x
  have hJ : K ⊔ Ideal.span {b} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpow_mem : pointIdeal x ^ (t + 1) ≤ m :=
      hKsup.trans (le_trans le_sup_left hle)
    have hp_le : pointIdeal x ≤ m := by
      intro a ha
      have hmem : a ^ (t + 1) ∈ m := hpow_mem (Ideal.pow_mem_pow ha _)
      exact hm_max.isPrime.mem_of_pow_mem _ hmem
    have hmp : m = pointIdeal x := (hp_max.eq_of_le hm_max.ne_top hp_le).symm
    have hbm : b ∈ m := hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton b)))
    rw [hmp] at hbm
    exact hb hbm
  have h1 : (1 : Poly n) ∈ K ⊔ Ideal.span {b} := by
    rw [hJ]
    exact Submodule.mem_top
  obtain ⟨k, hkK, y, hy, hky⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
  have hunit : Ideal.Quotient.mk K b * Ideal.Quotient.mk K r = 1 := by
    have h1eq : k + y = 1 := hky
    have hmk : Ideal.Quotient.mk K (k + y) = Ideal.Quotient.mk K 1 := by
      rw [h1eq]
    rw [map_add] at hmk
    have hkz : Ideal.Quotient.mk K k = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hkK
    rw [hkz, zero_add] at hmk
    rw [← hr] at hmk
    rw [map_mul] at hmk
    rw [mul_comm] at hmk
    simpa using hmk
  exact isUnit_iff_exists.mpr ⟨Ideal.Quotient.mk K r, hunit, by
    rw [mul_comm]; exact hunit⟩
theorem locQuotient_finrank_le (V : AffineVariety n) (x : Point n)
    (hle : V.ideal ≤ pointIdeal x) (t : ℕ) :
    Module.finrank ℂ (PointLocalRing x ⧸ localizedIdeal
      (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) ≤
      Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) := by
  classical
  let p : Ideal (Poly n) := pointIdeal x
  let K : Ideal (Poly n) := V.ideal ⊔ p ^ (t + 1)
  have hKsup : p ^ (t + 1) ≤ K := le_sup_right
  have hKle : K ≤ p := sup_le hle (Ideal.pow_le_self (by omega : t + 1 ≠ 0))
  let φ : Poly n →ₐ[ℂ] PointLocalRing x :=
    IsScalarTower.toAlgHom ℂ (Poly n) (PointLocalRing x)
  have hφK : ∀ a : Poly n, a ∈ K →
      (Ideal.Quotient.mkₐ ℂ (localizedIdeal K x)) (φ a) = 0 := by
    intro a ha
    show Ideal.Quotient.mk (localizedIdeal K x) (φ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let g : Poly n →ₐ[ℂ] (PointLocalRing x ⧸ localizedIdeal K x) :=
    (Ideal.Quotient.mkₐ ℂ (localizedIdeal K x)).comp φ
  let F : (Poly n ⧸ K) →ₐ[ℂ] (PointLocalRing x ⧸ localizedIdeal K x) :=
    Ideal.Quotient.liftₐ K g hφK
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (M := p.primeCompl)
      (S := PointLocalRing x) s
    have hb_notmem : (b : Poly n) ∉ p := b.property
    have hunit : IsUnit (Ideal.Quotient.mk K (b : Poly n)) :=
      isUnit_quotient_of_not_mem_pointIdeal x K t hKsup _ hb_notmem
    obtain ⟨u, hu⟩ := isUnit_iff_exists.mp hunit
    refine ⟨Ideal.Quotient.mk K a * u, ?_⟩
    have hFb : F (Ideal.Quotient.mk K (b : Poly n)) = g (b : Poly n) := rfl
    have hFa : F (Ideal.Quotient.mk K a) = g a := rfl
    have hsu : Ideal.Quotient.mk (localizedIdeal K x) s *
        Ideal.Quotient.mk (localizedIdeal K x) (φ (b : Poly n)) =
        Ideal.Quotient.mk (localizedIdeal K x) (φ a) := by
      have hhab : s * φ (b : Poly n) = φ a := hab
      have := congrArg (Ideal.Quotient.mk (localizedIdeal K x)) hhab
      rwa [map_mul] at this
    have hFu : g (b : Poly n) * F u = 1 := by
      have h1 : F (Ideal.Quotient.mk K (b : Poly n) * u) = 1 := by
        rw [hu.1]; simp
      rw [map_mul, hFb] at h1
      exact h1
    calc F (Ideal.Quotient.mk K a * u)
        = F (Ideal.Quotient.mk K a) * F u := map_mul _ _ _
      _ = g a * F u := by rw [hFa]
      _ = (Ideal.Quotient.mk _ s * g (b : Poly n)) * F u := by
            have : g a = Ideal.Quotient.mk _ s * g (b : Poly n) := by
              have h2 : g a = Ideal.Quotient.mk (localizedIdeal K x) (φ a) := rfl
              have h3 : g (b : Poly n) =
                  Ideal.Quotient.mk (localizedIdeal K x) (φ (b : Poly n)) := rfl
              rw [h2, h3, ← hsu]
            rw [this]
      _ = Ideal.Quotient.mk _ s * (g (b : Poly n) * F u) := by ring
      _ = Ideal.Quotient.mk _ s := by
            rw [hFu, mul_one]
  haveI hTSfin : Module.Finite ℂ
      ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t) :=
    OAI.QuarticPowerFree.totalSpace_finite t
  have hfin : Module.Finite ℂ (Poly n ⧸ K) := by
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mkₐ ℂ K).toLinearMap.domRestrict
          (OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t)) := by
      intro y
      obtain ⟨gg, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨low, high, hgh, hlow_deg, hhigh_mem⟩ := transDecomp x t gg
      have hlow_mem : low ∈ OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t := by
        rwa [OAI.QuarticPowerFree.mem_totalSpace]
      have hsub : gg - low ∈ K := by
        have h_eq : gg - low = high := by linear_combination hgh
        rw [h_eq]
        exact hKsup hhigh_mem
      refine ⟨⟨low, hlow_mem⟩, ?_⟩
      show (Ideal.Quotient.mkₐ ℂ K) low = Ideal.Quotient.mk K gg
      have : Ideal.Quotient.mk K low = Ideal.Quotient.mk K gg := by
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
        have h_neg : low - gg = -(gg - low) := by abel
        rw [h_neg]
        exact neg_mem hsub
      simpa using this
    exact Module.Finite.of_surjective _ hsurj
  exact LinearMap.finrank_le_finrank_of_surjective (f := F.toLinearMap)
    (by simpa using hFsurj)
theorem localHilbert_le_hilbert (V : AffineVariety n) (x : Point n) (hx : x ∈ V)
    (t : ℕ) :
    V.localHilbert x t ≤ ((V.hilbert t : ℕ) : ℕ∞) := by
  classical
  have hle : V.ideal ≤ pointIdeal x := ideal_le_pointIdeal_of_mem hx
  have hKsup : pointIdeal x ^ (t + 1) ≤ V.ideal ⊔ pointIdeal x ^ (t + 1) :=
    le_sup_right
  haveI hTSfin : Module.Finite ℂ
      ↥(OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t) :=
    OAI.QuarticPowerFree.totalSpace_finite t
  have hfinR : Module.Finite ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) := by
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mkₐ ℂ (V.ideal ⊔ pointIdeal x ^ (t + 1))).toLinearMap.domRestrict
          (OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t)) := by
      intro y
      obtain ⟨gg, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨low, high, hgh, hlow_deg, hhigh_mem⟩ := transDecomp x t gg
      have hlow_mem : low ∈ OAI.QuarticPowerFree.totalSpace (σ := Fin n) (K := ℂ) t := by
        rwa [OAI.QuarticPowerFree.mem_totalSpace]
      have hsub : gg - low ∈ V.ideal ⊔ pointIdeal x ^ (t + 1) := by
        have h_eq : gg - low = high := by linear_combination hgh
        rw [h_eq]
        exact hKsup hhigh_mem
      refine ⟨⟨low, hlow_mem⟩, ?_⟩
      show (Ideal.Quotient.mkₐ ℂ (V.ideal ⊔ pointIdeal x ^ (t + 1))) low =
        Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) gg
      have : Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) low =
          Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) gg := by
        apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
        have h_neg : low - gg = -(gg - low) := by abel
        rw [h_neg]
        exact neg_mem hsub
      simpa using this
    exact Module.Finite.of_surjective _ hsurj
  let φ : Poly n →ₐ[ℂ] PointLocalRing x :=
    IsScalarTower.toAlgHom ℂ (Poly n) (PointLocalRing x)
  have hφK : ∀ a : Poly n, a ∈ V.ideal ⊔ pointIdeal x ^ (t + 1) →
      (Ideal.Quotient.mkₐ ℂ
        (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)) (φ a) = 0 := by
    intro a ha
    show Ideal.Quotient.mk (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
      (φ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ ha
  let g : Poly n →ₐ[ℂ]
      (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
    (Ideal.Quotient.mkₐ ℂ
      (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)).comp φ
  let F : (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) →ₐ[ℂ]
      (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
    Ideal.Quotient.liftₐ (V.ideal ⊔ pointIdeal x ^ (t + 1)) g hφK
  have hFsurj : Function.Surjective F := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (M := (pointIdeal x).primeCompl)
      (S := PointLocalRing x) s
    have hb_notmem : (b : Poly n) ∉ pointIdeal x := b.property
    have hunit : IsUnit
        (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) (b : Poly n)) :=
      isUnit_quotient_of_not_mem_pointIdeal x
        (V.ideal ⊔ pointIdeal x ^ (t + 1)) t hKsup _ hb_notmem
    obtain ⟨u, hu⟩ := isUnit_iff_exists.mp hunit
    refine ⟨Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) a * u, ?_⟩
    have hFb : F (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) (b : Poly n)) =
        g (b : Poly n) := rfl
    have hFa : F (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) a) = g a :=
      rfl
    have hsu : Ideal.Quotient.mk
          (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) s *
        Ideal.Quotient.mk
          (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) (φ (b : Poly n)) =
        Ideal.Quotient.mk
          (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) (φ a) := by
      have hhab : s * φ (b : Poly n) = φ a := hab
      have := congrArg
        (Ideal.Quotient.mk
          (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)) hhab
      rwa [map_mul] at this
    have hFu : g (b : Poly n) * F u = 1 := by
      have h1 : F (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1))
          (b : Poly n) * u) = 1 := by
        rw [hu.1]; simp
      rw [map_mul, hFb] at h1
      exact h1
    calc F (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) a * u)
        = F (Ideal.Quotient.mk (V.ideal ⊔ pointIdeal x ^ (t + 1)) a) * F u :=
          map_mul _ _ _
      _ = g a * F u := by rw [hFa]
      _ = (Ideal.Quotient.mk _ s * g (b : Poly n)) * F u := by
            have : g a = Ideal.Quotient.mk _ s * g (b : Poly n) := by
              have h2 : g a = Ideal.Quotient.mk
                  (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) (φ a) :=
                rfl
              have h3 : g (b : Poly n) =
                  Ideal.Quotient.mk
                    (localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
                    (φ (b : Poly n)) := rfl
              rw [h2, h3, ← hsu]
            rw [this]
      _ = Ideal.Quotient.mk _ s * (g (b : Poly n) * F u) := by ring
      _ = Ideal.Quotient.mk _ s := by
            rw [hFu, mul_one]
  haveI := hfinR
  have hfinS : Module.Finite ℂ
      (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
    Module.Finite.of_surjective F.toLinearMap hFsurj
  haveI := hfinS
  have h_unfold : V.localHilbert x t =
      Module.length (PointLocalRing x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
    rfl
  have h_alg_surj : Function.Surjective
      (algebraMap (PointLocalRing x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)) := by
    simpa only [Ideal.Quotient.algebraMap_eq] using
      (Ideal.Quotient.mk_surjective
        (I := localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x))
  have h_len_eq : Module.length (PointLocalRing x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) =
      Module.length
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
    Module.length_eq_of_surjective h_alg_surj
  have h_le : Module.length
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) ≤
      Module.length ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) := by
    have h0 := Submodule.length_le_length_restrictScalars (ℂ)
      (⊤ : Submodule
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x))
    rwa [Module.length_top, Submodule.restrictScalars_top, Module.length_top] at h0
  have h_fin_eq : Module.length ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) =
      ((Module.finrank ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :
        ℕ) : ℕ∞) :=
    Module.length_eq_finrank ℂ _
  have h_loc_le_fin : V.localHilbert x t ≤
      ((Module.finrank ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :
        ℕ) : ℕ∞) := by
    calc V.localHilbert x t
        = Module.length (PointLocalRing x)
          (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
            h_unfold
      _ = Module.length
          (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x)
          (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
            h_len_eq
      _ ≤ Module.length ℂ
          (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :=
            h_le
      _ = ((Module.finrank ℂ
          (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :
          ℕ) : ℕ∞) := h_fin_eq
  have h_fin_le : Module.finrank ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) ≤
      Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) :=
    locQuotient_finrank_le V x hle t
  have h_glob : Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) ≤
      V.hilbert t :=
    finrank_quotient_le_hilbert V x t
  calc V.localHilbert x t
      ≤ ((Module.finrank ℂ
        (PointLocalRing x ⧸ localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t + 1)) x) :
        ℕ) : ℕ∞) := h_loc_le_fin
    _ ≤ ((Module.finrank ℂ (Poly n ⧸ (V.ideal ⊔ pointIdeal x ^ (t + 1))) : ℕ) :
        ℕ∞) := by exact_mod_cast h_fin_le
    _ ≤ ((V.hilbert t : ℕ) : ℕ∞) := by exact_mod_cast h_glob
theorem localDimension_le_dimension (V : AffineVariety n) (x : Point n) (hx : x ∈ V) :
    V.localDimension x ≤ V.dimension := by
  classical
  obtain ⟨_, N1, hP⟩ := (V.localHilbert_eventually_polynomial x).choose_spec
  have hQev : ∀ᶠ D : ℕ in Filter.atTop,
      ((V.hilbert D : ℕ) : ℚ) = V.hilbertPolynomial.eval (D : ℚ) :=
    V.hilbert_eventually
  have hPnonneg : ∀ᶠ T : ℕ in Filter.atTop,
      0 ≤ (V.localHilbertPolynomial x).eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩] with t ht
    obtain ⟨a, _, heval⟩ := ht
    have heval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := heval
    rw [heval']
    positivity
  have hPle : ∀ᶠ T : ℕ in Filter.atTop,
      (V.localHilbertPolynomial x).eval (T : ℚ) ≤
        V.hilbertPolynomial.eval (T : ℚ) := by
    filter_upwards [Filter.eventually_atTop.mpr ⟨N1, fun t ht => hP t ht⟩, hQev]
      with t ht hQt
    obtain ⟨a, ha, heval⟩ := ht
    have heval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := heval
    have h_per : V.localHilbert x t ≤ ((V.hilbert t : ℕ) : ℕ∞) :=
      localHilbert_le_hilbert V x hx t
    rw [ha] at h_per
    have h_aH : a ≤ V.hilbert t := by exact_mod_cast h_per
    have h_aH_Q : (a : ℚ) ≤ ((V.hilbert t : ℕ) : ℚ) := by exact_mod_cast h_aH
    rw [heval', ← hQt]
    exact h_aH_Q
  have h_deg : (V.localHilbertPolynomial x).natDegree ≤
      V.hilbertPolynomial.natDegree :=
    OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hPnonneg hPle
  exact h_deg
theorem maxIdeal_eq_localized_pointIdeal (x : Point n) :
    IsLocalRing.maximalIdeal (PointLocalRing x) =
      localizedIdeal (pointIdeal x) x := by
  have h := Localization.AtPrime.map_eq_maximalIdeal (R := Poly n)
    (I := pointIdeal x)
  exact h.symm
theorem localized_sup_pow_eq (V : AffineVariety n) (x : Point n) (t : ℕ) :
    localizedIdeal (V.ideal ⊔ pointIdeal x ^ (t+1)) x =
      localizedIdeal V.ideal x ⊔
        (IsLocalRing.maximalIdeal (PointLocalRing x)) ^ (t+1) := by
  classical
  rw [maxIdeal_eq_localized_pointIdeal]
  rw [localizedIdeal, localizedIdeal, localizedIdeal]
  rw [Ideal.map_sup]
  congr 1
  rw [Ideal.map_pow]
theorem quot_nontrivial_of_mem (V : AffineVariety n) (x : Point n) (hx : x ∈ V) :
    Nontrivial (PointLocalRing x ⧸ localizedIdeal V.ideal x) := by
  classical
  have hle : V.ideal ≤ pointIdeal x := ideal_le_pointIdeal_of_mem hx
  have hmax : ((pointIdeal x).map (algebraMap (Poly n) (PointLocalRing x))).IsMaximal := by
    infer_instance
  have hJle : localizedIdeal V.ideal x ≤
      (pointIdeal x).map (algebraMap (Poly n) (PointLocalRing x)) :=
    Ideal.map_mono hle
  have hJne : localizedIdeal V.ideal x ≠ ⊤ := by
    intro htop
    have htop' : (pointIdeal x).map (algebraMap (Poly n) (PointLocalRing x)) = ⊤ := by
      apply top_unique
      simpa [htop] using hJle
    exact hmax.ne_top htop'
  exact Ideal.Quotient.nontrivial_iff.mpr hJne
theorem quot_isLocalRing_of_mem (V : AffineVariety n) (x : Point n) (hx : x ∈ V) :
    IsLocalRing (PointLocalRing x ⧸ localizedIdeal V.ideal x) := by
  classical
  haveI := quot_nontrivial_of_mem V x hx
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
theorem localHilbert_eq_quotient_length (V : AffineVariety n) (x : Point n)
    (hx : x ∈ V) (t : ℕ) :
    V.localHilbert x t =
      Module.length (PointLocalRing x ⧸ localizedIdeal V.ideal x)
        ((PointLocalRing x ⧸ localizedIdeal V.ideal x) ⧸
          (Ideal.map (Ideal.Quotient.mk (localizedIdeal V.ideal x))
            (IsLocalRing.maximalIdeal (PointLocalRing x))) ^ (t+1)) := by
  classical
  unfold AffineVariety.localHilbert localLengthAt
  rw [localized_sup_pow_eq V x t]
  rw [OAI.Lech.FrobeniusGrowth.quotient_power_length]
  rw [sup_comm]
theorem localHilbert_eq_colength (V : AffineVariety n) (x : Point n)
    (hx : x ∈ V) (t : ℕ)
    [IsLocalRing (PointLocalRing x ⧸ localizedIdeal V.ideal x)] :
    V.localHilbert x t =
      ((OAI.Lech.colength (PointLocalRing x ⧸ localizedIdeal V.ideal x) (t+1) : ℕ) : ℕ∞) := by
  classical
  have hmax_eq : IsLocalRing.maximalIdeal
      (PointLocalRing x ⧸ localizedIdeal V.ideal x) =
      Ideal.map (Ideal.Quotient.mk (localizedIdeal V.ideal x))
        (IsLocalRing.maximalIdeal (PointLocalRing x)) := by
    have hle : V.ideal ≤ pointIdeal x := ideal_le_pointIdeal_of_mem hx
    have hmax_eq2 : IsLocalRing.maximalIdeal (PointLocalRing x) =
        localizedIdeal (pointIdeal x) x :=
      maxIdeal_eq_localized_pointIdeal x
    have hJle : localizedIdeal V.ideal x ≤ IsLocalRing.maximalIdeal (PointLocalRing x) := by
      rw [hmax_eq2]
      exact Ideal.map_mono hle
    have hmax_img : (Ideal.map (Ideal.Quotient.mk (localizedIdeal V.ideal x))
        (IsLocalRing.maximalIdeal (PointLocalRing x))).IsMaximal := by
      apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      rw [Ideal.mk_ker]
      exact hJle
    exact (IsLocalRing.eq_maximalIdeal hmax_img).symm
  rw [localHilbert_eq_quotient_length V x hx t]
  rw [OAI.Lech.colength_cast]
  rw [hmax_eq]
theorem eventual_colength_eq_poly (V : AffineVariety n) (x : Point n)
    (hx : x ∈ V)
    [IsLocalRing (PointLocalRing x ⧸ localizedIdeal V.ideal x)] :
    ∀ᶠ t : ℕ in Filter.atTop,
      ((OAI.Lech.colength (PointLocalRing x ⧸ localizedIdeal V.ideal x) (t+1) : ℕ) : ℚ) =
        (V.localHilbertPolynomial x).eval (t : ℚ) := by
  classical
  obtain ⟨_, N, hN⟩ := (V.localHilbert_eventually_polynomial x).choose_spec
  filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun t ht => hN t ht⟩] with t ht
  obtain ⟨a, ha_len, ha_eval⟩ := ht
  have hcol : V.localHilbert x t =
      ((OAI.Lech.colength (PointLocalRing x ⧸ localizedIdeal V.ideal x) (t+1) : ℕ) : ℕ∞) :=
    localHilbert_eq_colength V x hx t
  rw [ha_len] at hcol
  have haC : a = OAI.Lech.colength (PointLocalRing x ⧸ localizedIdeal V.ideal x) (t+1) := by
    exact_mod_cast hcol
  have ha_eval' : (V.localHilbertPolynomial x).eval (t : ℚ) = (a : ℚ) := ha_eval
  rw [← haC]
  exact ha_eval'.symm
theorem localDimension_eq_dimension (V : AffineVariety n) (x : Point n)
    (hV : V.IsIrreducible) (hx : x ∈ V) : V.localDimension x = V.dimension := by
  classical
  haveI : V.ideal.IsPrime := hV
  haveI := quot_nontrivial_of_mem V x hx
  haveI := quot_isLocalRing_of_mem V x hx
  set A : Type := PointLocalRing x ⧸ localizedIdeal V.ideal x with hA
  set P : Polynomial ℚ := V.localHilbertPolynomial x with hP
  have hloc_dim : V.localDimension x = P.natDegree := rfl
  have hev_shift := eventual_colength_eq_poly V x hx
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_shift
  set P' : Polynomial ℚ := P.comp (Polynomial.X - Polynomial.C (1 : ℚ)) with hP'
  have hP'_deg : P'.natDegree = P.natDegree := by
    rw [hP', Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  have hA_event : ∀ᶠ N in Filter.atTop,
      ((OAI.Lech.colength A N : ℕ) : ℚ) = P'.eval (N : ℚ) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨max (N₀ + 1) 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (Nat.le_max_right _ _) hN
    have hN0k : N - 1 ≥ N₀ := by omega
    have hNk : N ≥ 1 := hN1
    have hev := hN₀ (N - 1) hN0k
    have hshift : (P.comp (Polynomial.X - Polynomial.C (1 : ℚ))).eval
        (N : ℚ) = P.eval (((N - 1 : ℕ) : ℚ)) := by
      rw [Polynomial.eval_comp]
      have hqeval : (Polynomial.X - Polynomial.C (1 : ℚ)).eval (N : ℚ) =
          (((N - 1 : ℕ) : ℚ)) := by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hcast : (((N - 1 : ℕ) : ℚ)) = (N : ℚ) - (1 : ℚ) := by
          simpa using Nat.cast_sub hN1
        rw [hcast]
      rw [hqeval]
    have hcol : OAI.Lech.colength A N =
        OAI.Lech.colength A ((N - 1) + 1) := by
      have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN1
      rw [hN_eq]
    rw [hcol, hP']
    have hev' : (((OAI.Lech.colength A ((N - 1) + 1) : ℕ) : ℚ)) =
        P.eval (((N - 1 : ℕ) : ℚ)) := by
      have hev2 := hev
      exact hev2
    calc ((OAI.Lech.colength A ((N - 1) + 1) : ℕ) : ℚ)
        = P.eval (((N - 1 : ℕ) : ℚ)) := hev'
      _ = (P.comp (Polynomial.X - Polynomial.C (1 : ℚ))).eval (N : ℚ) :=
          hshift.symm
  have hdim_le : OAI.Lech.dimension A ≤ P'.natDegree :=
    dimension_le_natDegree_of_eventual A P' hA_event
  have hVdim_eq : V.dimension = OAI.Lech.dimension A := by
    have h1 := dimension_cast_eq_krullDim V
    have hle : V.ideal ≤ pointIdeal x := ideal_le_pointIdeal_of_mem hx
    have h2 := krullDim_local_eq_global V x hle
    have h3 := OAI.Lech.dimension_cast A
    have hcast_eq : ((V.dimension : ℕ) : WithBot ℕ∞) =
        ((OAI.Lech.dimension A : ℕ) : WithBot ℕ∞) := by
      rw [h1, ← h2, ← h3]
    exact_mod_cast hcast_eq
  have hlower : V.dimension ≤ V.localDimension x := by
    rw [hloc_dim, ← hP'_deg, hVdim_eq]
    exact hdim_le
  exact le_antisymm (localDimension_le_dimension V x hx) hlower
end AffineVariety
theorem ProjectiveVariety.multiplicity_chart {n : ℕ} (V : ProjectiveVariety (n+1))
    (p : ProjectivePoint (n+1)) (i : Fin (n+1)) (hi : p.rep i ≠ 0) :
    V.multiplicity p = (V.affineChart i).multiplicity (chartCoordinates i p) := by
  unfold ProjectiveVariety.multiplicity
  exact TrackA.multiplicity_eq_of_localHilbert_eq
    (V.affineChart (chartIndex p)) (chartCoordinates (chartIndex p) p)
    (V.affineChart i) (chartCoordinates i p)
    (fun t => TrackA.affineChart_localHilbert_eq V (chartIndex p) i p
      (chartIndex_nonzero p) hi t)
end
end DistinctDistances
end
