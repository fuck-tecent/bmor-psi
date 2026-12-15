import Conjectures.Goldbach.Anon16Fermat5p13.A052
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.LocalRing.Quotient

/- Adapted from Anon16Fermat5p11.Part060 by bangbangcow. -/
namespace F513Half.Infinity
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem principalMaxImpliesPIR {v : R} (hm : maximalIdeal R = Ideal.span {v}) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hp hne
  have hle := IsLocalRing.le_maximalIdeal hp.ne_top
  rw [hm] at hle
  by_cases h : v ∈ P
  · exact ⟨v, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
  exfalso
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {v}) P (IsNoetherian.noetherian P)
  · intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hx)
    change x ∈ Ideal.span {v}*P
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨y,(hp.mem_or_mem (hy ▸ hx)).resolve_left h,hy.symm⟩
  · rw [← hm,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _

theorem specialPIR {π v : R} (hm : maximalIdeal R = Ideal.span {π,v}) :
    IsPrincipalIdealRing (R ⧸ Ideal.span {π}) := by
  let p := Ideal.span {π}
  have hp : p ≤ maximalIdeal R := by rw [hm];exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have : p ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hp
  let _ : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk p
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := IsLocalRing.of_surjective' q hs
  let _ := IsLocalHom.of_surjective q hs
  change IsPrincipalIdealRing (R ⧸ p)
  apply principalMaxImpliesPIR (v:=q v)
  have hq : (maximalIdeal (R ⧸ p)).comap q = maximalIdeal R := by
    ext x
    simp only [Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  have h0 : q π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← (maximalIdeal (R ⧸ p)).map_comap_of_surjective q hs,hq,hm,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,h0,Ideal.span_insert_zero]

theorem localPrincipal {π v : R} (hm : maximalIdeal R = Ideal.span {π,v})
    (L : Ideal R) (hsat : ∀ x : R, π*x ∈ L → x ∈ L) : L.IsPrincipal := by
  let _ := specialPIR hm
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let y := Submodule.IsPrincipal.generator (L.map q)
  obtain ⟨a,ha,h⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (show y ∈ L.map q from Submodule.IsPrincipal.generator_mem _)
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=Ideal.span {π}) (IsNoetherian.noetherian L)
  · rw [← Ideal.jacobson_bot]
    apply le_trans _ (maximalIdeal_le_jacobson _)
    rw [hm]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  intro x hx
  obtain ⟨b,hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (L.map q)).mp
    (Ideal.mem_map_of_mem q hx)
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) b
  have h0 : q (x-a*z)=0 := by rw [map_sub,map_mul,h]; exact sub_eq_zero.mpr hb
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hw' : w ∈ L := hsat w (by rw [← hw]; exact L.sub_mem hx (L.mul_mem_right _ ha))
  change x ∈ Ideal.span {a} ⊔ Ideal.span {π}*L
  exact Submodule.mem_sup.mpr ⟨a*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),π*w,
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hw', by linear_combination -hw⟩

end F513Half.Infinity
