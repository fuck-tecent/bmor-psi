import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25NoNode
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

open GoldbachNode

namespace ParshinNodeThickness

variable {R : Type*} [CommRing R]

noncomputable abbrev parameters (b : R) : Ideal R := Ideal.span {b}
noncomputable abbrev crossing (b : R) : Ideal (NodeRing b) := Ideal.span (Set.range (coord b))

noncomputable def origin (b : R) : NodeRing b →+* R ⧸ parameters b :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Ideal.Quotient.mk (parameters b)) (fun _ => 0)) (by
    change nodeIdeal b ≤ RingHom.ker _
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    change _ = 0
    simp [parameters])

@[simp] theorem origin_scalar (b r : R) : origin b (scalar b r) = Ideal.Quotient.mk _ r := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C r) = _
  simp

@[simp] theorem origin_coord (b : R) (i : Fin 2) : origin b (coord b i) = 0 := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
  simp

theorem crossing_le_ker_origin (b : R) : crossing b ≤ RingHom.ker (origin b) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact origin_coord b j

theorem scalar_param_mem (b : R) : scalar b b ∈ crossing b := by
  rw [← coord_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self 1))

noncomputable def constantAtCrossing (b : R) : R ⧸ parameters b →+* NodeRing b ⧸ crossing b :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (scalar b)) (by
    change parameters b ≤ RingHom.ker _
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (scalar_param_mem b))

theorem origin_recovers_class (b : R) :
    (constantAtCrossing b).comp (origin b) = Ideal.Quotient.mk (crossing b) := by
  let j := Ideal.Quotient.mk (nodeIdeal b)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices h : (((constantAtCrossing b).comp (origin b)).comp j) =
      (Ideal.Quotient.mk (crossing b)).comp j from DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    change constantAtCrossing b (origin b (scalar b r)) = _
    rw [origin_scalar]
    rfl
  · intro i
    change constantAtCrossing b (origin b (coord b i)) = Ideal.Quotient.mk _ (coord b i)
    rw [origin_coord, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))).symm

theorem crossing_eq_ker_origin (b : R) : crossing b = RingHom.ker (origin b) := by
  refine le_antisymm (crossing_le_ker_origin b) ?_
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← origin_recovers_class b, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

theorem scalar_comap_crossing (b : R) : (crossing b).comap (scalar b) = parameters b := by
  ext r
  change scalar b r ∈ crossing b ↔ _
  rw [crossing_eq_ker_origin, RingHom.mem_ker, origin_scalar, Ideal.Quotient.eq_zero_iff_mem]

/-- The same computation at a prime of the standard node whose local
denominators stay invertible in the base modulo the smoothing parameter. -/
theorem scalar_comap_local_crossing (b : R) (Q : Ideal (NodeRing b)) [Q.IsPrime]
    (hQ : ∀ x : Q.primeCompl, IsUnit (origin b x)) :
    ((crossing b).map (algebraMap _ (Localization.AtPrime Q))).comap
      ((algebraMap _ (Localization.AtPrime Q)).comp (scalar b)) = parameters b := by
  let l := algebraMap (NodeRing b) (Localization.AtPrime Q)
  let e : Localization.AtPrime Q →+* R ⧸ parameters b := IsLocalization.lift hQ
  have he (z : NodeRing b) : e (l z) = origin b z := IsLocalization.lift_eq hQ z
  ext r
  change l (scalar b r) ∈ (crossing b).map l ↔ _
  constructor
  · intro h
    have hl : (crossing b).map l ≤ RingHom.ker e := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      change e (l z) = 0
      rw [he]
      exact crossing_le_ker_origin b hz
    have hz := RingHom.mem_ker.mp (hl h)
    rw [he, origin_scalar, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact hz
  · intro h
    apply Ideal.mem_map_of_mem l
    exact (show r ∈ (crossing b).comap (scalar b) from (scalar_comap_crossing b).symm ▸ h)

theorem units_at_crossing [IsLocalRing R] (b : R) (Q : Ideal (NodeRing b))
    (hcross : crossing b ≤ Q) (hbase : IsLocalRing.maximalIdeal R ≤ Q.comap (scalar b))
    [Q.IsPrime] (x : Q.primeCompl) : IsUnit (origin b x) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (origin b x)
  have he : (x : NodeRing b) - scalar b r ∈ crossing b := by
    rw [crossing_eq_ker_origin, RingHom.mem_ker, map_sub, origin_scalar, hr, sub_self]
  have hu : IsUnit r := by
    by_contra hn
    have h' : scalar b r ∈ Q := hbase ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    exact x.2 ((Q.sub_mem_iff_left h').mp (hcross he))
  rw [← hr]
  exact hu.map _

/-- Pulling the coordinate ideal through a faithfully flat local chart still
recovers precisely the principal ideal of the parameter on the base. -/
theorem contraction_on_common_chart [IsLocalRing R] (b : R) (Q : Ideal (NodeRing b))
    [Q.IsPrime] (hcross : crossing b ≤ Q) (hbase : IsLocalRing.maximalIdeal R ≤ Q.comap (scalar b))
    (S : Type*) [CommRing S] [Algebra (Localization.AtPrime Q) S]
    [Module.FaithfullyFlat (Localization.AtPrime Q) S] :
    (((crossing b).map (algebraMap _ (Localization.AtPrime Q))).map (algebraMap _ S)).comap
      ((algebraMap (Localization.AtPrime Q) S).comp ((algebraMap _ (Localization.AtPrime Q)).comp
        (scalar b))) = parameters b := by
  rw [← Ideal.comap_comap, Ideal.comap_map_eq_self_of_faithfullyFlat
    (B := S) ((crossing b).map (algebraMap _ (Localization.AtPrime Q)))]
  exact scalar_comap_local_crossing b Q (units_at_crossing b Q hcross hbase)

theorem thickness_eq_of_equal_parameters [IsDomain R] [IsDiscreteValuationRing R]
    {π τ : R} (hπ : Irreducible π) (hτ : Irreducible τ) {m n : ℕ}
    (h : parameters (π ^ m) = parameters (τ ^ n)) : m = n := by
  change Ideal.span {π ^ m} = Ideal.span {τ ^ n} at h
  rw [← IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible m hπ,
      ← IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible n hτ] at h
  exact ENat.natCast_inj.mp ((IsDiscreteValuationRing.idealOrderIsoENat R).symm.injective h)

/-- Map the crossing point to the chosen local base, reduced modulo the
smoothing parameter.  This works even for a nonprincipal prime of the base. -/
noncomputable def localizedOrigin (b : R) (P : Ideal R) [P.IsPrime] :
    NodeRing b →+* Localization.AtPrime P ⧸ parameters (algebraMap R _ b) := by
  let j := algebraMap R (Localization.AtPrime P)
  let c := (Ideal.Quotient.mk (parameters (j b))).comp j
  let g : R ⧸ parameters b →+* Localization.AtPrime P ⧸ parameters (j b) :=
    Ideal.Quotient.lift _ c (by
      change parameters b ≤ RingHom.ker c
      refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  exact g.comp (origin b)

@[simp] theorem localizedOrigin_scalar (b : R) (P : Ideal R) [P.IsPrime] (r : R) :
    localizedOrigin b P (scalar b r) = Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime P) r) := by
  unfold localizedOrigin
  rw [RingHom.comp_apply, origin_scalar]
  rfl

theorem crossing_le_ker_localizedOrigin (b : R) (P : Ideal R) [P.IsPrime] :
    crossing b ≤ RingHom.ker (localizedOrigin b P) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change localizedOrigin b P (coord b i) = 0
  simp [localizedOrigin]

theorem localizedOrigin_unit (b : R) (P : Ideal R) [P.IsPrime]
    (Q : Ideal (NodeRing b)) [Q.IsPrime] (hcross : crossing b ≤ Q)
    (hbase : P ≤ Q.comap (scalar b)) (x : Q.primeCompl) : IsUnit (localizedOrigin b P x) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (origin b x)
  have he : (x : NodeRing b) - scalar b r ∈ crossing b := by
    rw [crossing_eq_ker_origin, RingHom.mem_ker, map_sub, origin_scalar, hr, sub_self]
  have hrP : r ∉ P := fun h => x.2 ((Q.sub_mem_iff_left (hbase h)).mp (hcross he))
  have hz := RingHom.mem_ker.mp (crossing_le_ker_localizedOrigin b P he)
  rw [map_sub, sub_eq_zero] at hz
  rw [hz, localizedOrigin_scalar]
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P r).mpr hrP).map _

theorem local_base_contraction (b : R) (P : Ideal R) [P.IsPrime]
    (Q : Ideal (NodeRing b)) [Q.IsPrime] (hcross : crossing b ≤ Q)
    (hbase : P ≤ Q.comap (scalar b))
    (ρ : Localization.AtPrime P →+* Localization.AtPrime Q)
    (hρ : ∀ r : R, ρ (algebraMap R _ r) = algebraMap _ _ (scalar b r)) :
    ((crossing b).map (algebraMap _ (Localization.AtPrime Q))).comap ρ =
      parameters (algebraMap R (Localization.AtPrime P) b) := by
  let j := algebraMap R (Localization.AtPrime P)
  let l := algebraMap (NodeRing b) (Localization.AtPrime Q)
  have hu := localizedOrigin_unit b P Q hcross hbase
  let e : Localization.AtPrime Q →+* Localization.AtPrime P ⧸ parameters (j b) := IsLocalization.lift hu
  have he (z : NodeRing b) : e (l z) = localizedOrigin b P z := IsLocalization.lift_eq hu z
  have her : e.comp ρ = Ideal.Quotient.mk (parameters (j b)) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext
    intro r
    change e (ρ (algebraMap R (Localization.AtPrime P) r)) = _
    rw [hρ]
    change e (l (scalar b r)) = _
    rw [he, localizedOrigin_scalar]
    rfl
  apply le_antisymm
  · intro r hr
    have hl : (crossing b).map l ≤ RingHom.ker e := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      change e (l z) = 0
      rw [he]
      exact crossing_le_ker_localizedOrigin b P hz
    have hz : (e.comp ρ) r = 0 := RingHom.mem_ker.mp (hl hr)
    rw [her, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact hz
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change ρ (algebraMap R (Localization.AtPrime P) b) ∈ (crossing b).map l
    rw [hρ]
    exact Ideal.mem_map_of_mem _ (scalar_param_mem b)

private theorem contract_image {T S : Type*} [CommRing T] [CommRing S]
    (α : T →+* S) (hα : α.FaithfullyFlat) (J : Ideal T) : (J.map α).comap α = J := by
  let := α.toAlgebra
  let : Module.FaithfullyFlat T S := hα
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) J

private theorem compare_contractions {D T S U : Type*} [CommRing D] [CommRing T]
    [CommRing S] [CommRing U] (φ : D →+* T) (ρ : D →+* U)
    (α : T →+* S) (β : U →+* S) (hα : α.FaithfullyFlat) (hβ : β.FaithfullyFlat)
    (hcomm : α.comp φ = β.comp ρ) (J : Ideal T) (K : Ideal U) (hJ : J.map α = K.map β) :
    J.comap φ = K.comap ρ := by
  calc
    J.comap φ = (J.map α).comap (α.comp φ) := by
      rw [← Ideal.comap_comap, contract_image α hα J]
    _ = (K.map β).comap (β.comp ρ) := by rw [hJ, hcomm]
    _ = K.comap ρ := by rw [← Ideal.comap_comap, contract_image β hβ K]

/-- At an étale comparison chart, contract an intrinsic ideal of the local ring
at the original point. The two vertical maps may have different source rings. -/
theorem parameter_from_intrinsic_ideal (b : R) (P : Ideal R) [P.IsPrime]
    (Q : Ideal (NodeRing b)) [Q.IsPrime] (hcross : crossing b ≤ Q)
    (hbase : P ≤ Q.comap (scalar b))
    (ρ : Localization.AtPrime P →+* Localization.AtPrime Q)
    (hρ : ∀ r : R, ρ (algebraMap R _ r) = algebraMap _ _ (scalar b r))
    {T S : Type*} [CommRing T] [CommRing S]
    (φ : Localization.AtPrime P →+* T)
    (α : T →+* S) (β : Localization.AtPrime Q →+* S)
    (hα : α.FaithfullyFlat) (hβ : RingHom.FaithfullyFlat (R := Localization.AtPrime Q) (S := S) β)
    (hcomm : α.comp φ = β.comp ρ)
    (J : Ideal T) (hJ : J.map α = ((crossing b).map (algebraMap _ _)).map β) :
    J.comap φ = parameters (algebraMap R (Localization.AtPrime P) b) := by
  rw [← local_base_contraction b P Q hcross hbase ρ hρ]
  exact compare_contractions (D := Localization.AtPrime P) (U := Localization.AtPrime Q)
    φ ρ α β hα hβ hcomm J _ hJ

end ParshinNodeThickness
