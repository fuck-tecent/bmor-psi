import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26BaseChart
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Normalize
import Mathlib.RingTheory.Filtration

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace ParshinThickness

/-- This factorization does not assume that the local ring is a domain. -/
theorem unit_mul_power_of_principal_maximal {L : Type*} [CommRing L] [IsLocalRing L]
    [IsNoetherianRing L] (π h : L) (hp : maximalIdeal L = Ideal.span {π}) (hn : h ≠ 0) :
    ∃ m : ℕ, Associated h (π^m) := by
  classical
  let M := maximalIdeal L
  have hs : ∃ n : ℕ, h ∉ M^n := by
    by_contra! H
    have hh : h ∈ ⨅ n : ℕ, M^n := Ideal.mem_iInf.mpr H
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal L).ne_top] at hh
    exact hn hh
  have hN := Nat.find_spec hs
  generalize he : Nat.find hs = N at hN
  cases N with
  | zero => exact False.elim (hN (by simp))
  | succ n =>
    have hprev : h ∈ M^n := by
      by_contra hx
      have := Nat.find_min' hs hx
      omega
    change h ∈ (maximalIdeal L)^n at hprev
    rw [hp,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hprev
    obtain ⟨u,hu⟩ := hprev
    have huu : IsUnit u := by
      by_contra hbad
      have hm : u ∈ maximalIdeal L := (mem_maximalIdeal _).mpr hbad
      rw [hp,Ideal.mem_span_singleton] at hm
      obtain ⟨v,hv⟩ := hm
      apply hN
      change h ∈ (maximalIdeal L)^(n+1)
      rw [hu,hv,hp,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ]
      exact ⟨v, by ring⟩
    obtain ⟨v,hv⟩ := huu
    exact ⟨n, Associated.symm ⟨v,by rw [hv,←hu]⟩⟩

theorem same_parameter_of_local_associated {B : Type} [CommRing B] {X : Scheme.{0}}
    {g : X ⟶ Spec (.of B)} {w : X} (h b : B)
    (H : letI : (g w).asIdeal.IsPrime := (g w).isPrime
         Associated (algebraMap B (Localization.AtPrime (g w).asIdeal) h) (algebraMap B _ b)) :
    Node g w h → Node g w b := by
  let Q : Ideal B := (g w).asIdeal
  have : Q.IsPrime := (g w).isPrime
  let L := Localization.AtPrime Q
  let f := algebraMap B L
  obtain ⟨u,hu⟩ := H
  obtain ⟨⟨c,d⟩,hcd⟩ := IsLocalization.surj Q.primeCompl (u:L)
  have hc : c ∈ Q.primeCompl :=
    (IsLocalization.AtPrime.isUnit_to_map_iff L Q c).mp (hcd ▸ u.isUnit.mul (IsLocalization.map_units L d))
  have equality : f (c*h) = f ((d:B)*b) := by
    change algebraMap B L _ = algebraMap B L _
    rw [map_mul,map_mul,← hcd,← hu]
    ring
  obtain ⟨e,he⟩ := (IsLocalization.eq_iff_exists Q.primeCompl L).mp equality
  have eq : ((e:B)*c)*h = ((e:B)*(d:B))*b := by simpa only [mul_assoc] using he
  intro hn
  exact (node_iff_scale _ _ (Q.primeCompl.mul_mem e.2 d.2)).mpr
    (eq ▸ (node_iff_scale _ _ (Q.primeCompl.mul_mem e.2 hc)).mp hn)

theorem node_descends_etale_dedekind {A B : Type} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [Algebra A B] [Algebra.Etale A B]
    {X : Scheme.{0}} {g : X ⟶ Spec (.of B)} {w : X} {h : B}
    (hP : (g w).asIdeal.under A ≠ ⊥) (hn : Node g w h) :
    ∃ b : A, Node (g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) w b := by
  let Q : Ideal B := (g w).asIdeal
  have : Q.IsPrime := (g w).isPrime
  let P := Q.under A
  have : P.IsPrime := Ideal.IsPrime.under A Q
  let L := Localization.AtPrime Q
  let V := Localization.AtPrime P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hP
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A B L
  have : Algebra.EssFiniteType V L := Algebra.EssFiniteType.of_comp A V L
  have : Algebra.FormallyUnramified A L := Algebra.FormallyUnramified.comp A B L
  have : Algebra.FormallyUnramified V L := Algebra.FormallyUnramified.of_restrictScalars A V L
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance
  have reduce (b : A)
      (H : Associated (algebraMap B L h) (algebraMap B L (algebraMap A B b))) :
      Node (g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) w b :=
    node_comp_etale_base _ _ _ _ (same_parameter_of_local_associated _ _ H hn)
  by_cases hz : algebraMap B L h = 0
  · exact ⟨0,reduce 0 (by rw [hz,map_zero,map_zero])⟩
  obtain ⟨π,hπ,hπ₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP ‹P.IsPrime›.ne_top 1
  rw [pow_one] at hπ
  have hirr := uniformizer_at_prime P hπ hπ₂
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr
  have heq : maximalIdeal L = Ideal.span {algebraMap A L π} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := V),hmax,Ideal.map_span,
      Set.image_singleton,← IsScalarTower.algebraMap_apply]
  obtain ⟨n,H⟩ := unit_mul_power_of_principal_maximal _ _ heq hz
  exact ⟨π^n,reduce _ (by rwa [map_pow,map_pow,← IsScalarTower.algebraMap_apply])⟩

end ParshinThickness
