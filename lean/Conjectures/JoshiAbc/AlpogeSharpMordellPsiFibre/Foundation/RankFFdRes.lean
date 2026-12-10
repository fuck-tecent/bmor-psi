import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFdRes at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

section Res

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra k K]
  {A : Type} [CommRing A] [Algebra A K]
  {S : Type} [CommRing S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
  [IsIntegralClosure S A K] [IsFractionRing S K] [IsDedekindDomain S]

variable (S) in
include S in
/-- residue fields of places over A are algebraic and separable over k, in polynomial form -/
theorem residue_sep [CharZero k] {R : ValuationSubring K} (hR : PlA A R)
    (hk : ∀ c : k, algebraMap k K c ∈ R)
    {z : K} (hzR : z ∈ R) (hz : ∃ q : k[X], q ≠ 0 ∧ aeval z q ∈ R.nonunits)
    (hA : ∀ a : A, ∃ P Q : k[X], aeval z Q ∉ R.nonunits ∧
      algebraMap A K a * aeval z Q = aeval z P) :
    ∀ y ∈ R, ∃ P : k[X], aeval y P ∈ R.nonunits ∧ aeval y (derivative P) ∉ R.nonunits := by
  let : Algebra k R := ((algebraMap k K).codRestrict R hk).toAlgebra
  have : IsScalarTower k R K := .of_algebraMap_eq (fun _ => rfl)
  set I := IsLocalRing.maximalIdeal R
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let ρ : R →ₐ[k] R ⧸ I := Ideal.Quotient.mkₐ k I
  have hρ0 : ∀ y : R, ρ y = 0 ↔ (y : K) ∈ R.nonunits := by
    intro y
    rw [ValuationSubring.coe_mem_nonunits_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have haev : ∀ (y : R) (P : k[X]), ((aeval y P : R) : K) = aeval (y : K) P := by
    intro y P
    exact (Polynomial.aeval_algebraMap_apply K y P).symm
  have hraev : ∀ (y : R) (P : k[X]), ρ (aeval y P) = aeval (ρ y) P := by
    intro y P
    exact (Polynomial.aeval_algHom_apply ρ y P).symm
  set L := algebraicClosure k (R ⧸ I)
  have hLaev : ∀ x ∈ L, ∀ P : k[X], aeval x P ∈ L := by
    intro x hx P
    have : aeval x P = ((aeval (⟨x, hx⟩ : L) P : L) : R ⧸ I) :=
      (Polynomial.aeval_algebraMap_apply (R ⧸ I) (⟨x, hx⟩ : L) P)
    rw [this]; exact SetLike.coe_mem _
  -- step 1
  set z' : R := ⟨z, hzR⟩
  have h1 : ρ z' ∈ L := by
    obtain ⟨q, hq0, hq⟩ := hz
    rw [mem_algebraicClosure_iff]
    refine ⟨q, hq0, ?_⟩
    rw [← hraev, hρ0, haev]; exact hq
  -- step 2
  let φA : A →+* R := (algebraMap A K).codRestrict R hR.2
  have h2 : ∀ a : A, ρ (φA a) ∈ L := by
    intro a
    obtain ⟨P, Q, hQ, he⟩ := hA a
    have hQ' : ρ (aeval z' Q) ≠ 0 := by
      rw [Ne, hρ0, haev]; exact hQ
    have he' : φA a * aeval z' Q = aeval z' P := by
      apply Subtype.ext
      show algebraMap A K a * ((aeval z' Q : R) : K) = ((aeval z' P : R) : K)
      rw [haev, haev]; exact he
    have : ρ (φA a) = aeval (ρ z') P / aeval (ρ z') Q := by
      rw [eq_div_iff (by rwa [← hraev]), ← hraev, ← hraev, ← map_mul, he']
    rw [this]
    exact L.div_mem (hLaev _ h1 P) (hLaev _ h1 Q)
  -- step 3
  have h3 : ∀ s : S, ρ ⟨algebraMap S K s, S_mem_of_PlA hR s⟩ ∈ L := by
    intro s
    obtain ⟨f, hfm, hf⟩ := IsIntegralClosure.isIntegral A K s
    set s' : R := ⟨algebraMap S K s, S_mem_of_PlA hR s⟩
    have hev : f.eval₂ φA s' = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ f φA R.subtype s'
      simp only [ValuationSubring.coe_subtype] at this
      rw [this]
      have hcomp : R.subtype.comp φA = (algebraMap S K).comp (algebraMap A S) := by
        ext a; exact IsScalarTower.algebraMap_apply A S K a
      rw [hcomp, ← Polynomial.hom_eval₂, hf, map_zero]
      rfl
    let ψ : A →+* L := (ρ.toRingHom.comp φA).codRestrict L.toSubalgebra (fun a => h2 a)
    have hint : IsIntegral L (ρ s') := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap L (R ⧸ I)).comp ψ = ρ.toRingHom.comp φA := by ext a; rfl
      rw [hc]
      calc _ = ρ.toRingHom (f.eval₂ φA s') := (Polynomial.hom_eval₂ f φA ρ.toRingHom s').symm
        _ = 0 := by rw [hev, map_zero]
    rw [mem_algebraicClosure_iff']
    exact isIntegral_trans _ hint
  -- step 4
  have h4 : ∀ y : R, ρ y ∈ L := by
    intro y
    obtain ⟨a, u, hu, he⟩ := (mem_iff_exists_frac (S := S) hR (y : K)).1 y.2
    have huK : algebraMap S K u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 (fun h0 => hu (h0 ▸ Ideal.zero_mem _))
    set u' : R := ⟨algebraMap S K u, S_mem_of_PlA hR u⟩
    set a' : R := ⟨algebraMap S K a, S_mem_of_PlA hR a⟩
    have hyu : y * u' = a' := by
      apply Subtype.ext
      show (y : K) * algebraMap S K u = algebraMap S K a
      rw [he]; field_simp
    have hu' : ρ u' ≠ 0 := by rw [Ne, hρ0]; exact hu
    have : ρ y = ρ a' / ρ u' := by
      rw [eq_div_iff hu', ← map_mul, hyu]
    rw [this]
    exact L.div_mem (h3 a) (h3 u)
  -- step 5
  intro y hy
  set y' : R := ⟨y, hy⟩
  have hint : IsIntegral k (ρ y') := (mem_algebraicClosure_iff').1 (h4 y')
  refine ⟨minpoly k (ρ y'), ?_, ?_⟩
  · have : ρ (aeval y' (minpoly k (ρ y'))) = 0 := by rw [hraev, minpoly.aeval]
    rw [hρ0, haev] at this; exact this
  · have hsep : (minpoly k (ρ y')).Separable := (minpoly.irreducible hint).separable
    have := hsep.aeval_derivative_ne_zero (minpoly.aeval k (ρ y'))
    rw [← hraev, Ne, hρ0, haev] at this
    exact this

end Res

end

end PsiFibrePluriRank
