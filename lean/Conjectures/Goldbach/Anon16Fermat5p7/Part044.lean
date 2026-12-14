import Conjectures.Goldbach.Anon16Fermat5p7.Part023
import Conjectures.Goldbach.Anon16Fermat5p7.Part036
import Conjectures.Goldbach.Anon16Fermat5p7.Part037
import Conjectures.Goldbach.Anon16Fermat5p7.Part038
import Conjectures.Goldbach.Anon16Fermat5p7.Part039
import Conjectures.Goldbach.Anon16Fermat5p7.Part040
import Conjectures.Goldbach.Anon16Fermat5p7.Part041
import Conjectures.Goldbach.Anon16Fermat5p7.Part042
import Conjectures.Goldbach.Anon16Fermat5p7.Part043

noncomputable section
namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField

local instance dprimeClass : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

theorem coverage : Coverage 2 11465 :=
  cover0.trans (cover1.trans (cover2.trans (cover3.trans
    (cover4.trans (cover5.trans (cover6.trans cover7))))))

theorem d7_class_one : NumberField.classNumber D7Field = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hp hp' P hP hn
  have hbound := minkowski_bound
  have hpL := (Finset.mem_Icc.mp hp).2.trans hbound
  let hPr : P.IsPrime := hP.1
  let hOv : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hm : (p : 𝓞 D7Field) ∈ P := by
    have h := (Ideal.mem_of_liesOver P (Ideal.span {(p:ℤ)}) (p:ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa using h
  have hne : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact hp'.ne_zero (by exact_mod_cast hm)
  let hM := hPr.isMaximal hne
  let _ := Ideal.Quotient.field P
  have hzero : (p : (𝓞 D7Field) ⧸ P) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  let _ : CharP ((𝓞 D7Field) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp').mpr hzero
  have hc : Nat.card ((𝓞 D7Field) ⧸ P) = p^P.inertiaDeg ℤ := by
    rw [←Ideal.absNorm_eq_natCard]
    simpa using (Ideal.natAbs_pow_inertiaDeg (p:ℤ) P).symm
  let hi : Finite ((𝓞 D7Field) ⧸ P) :=
    (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp'.pos _)).2
  let hf := Fintype.ofFinite ((𝓞 D7Field) ⧸ P)
  rw [Nat.card_eq_fintype_card] at hc
  have hpos : 0 < P.inertiaDeg ℤ := by
    by_contra! h
    have ht := Fintype.one_lt_card (α := (𝓞 D7Field) ⧸ P)
    rw [hc, show P.inertiaDeg ℤ = 0 by omega, pow_zero] at ht
    omega
  obtain ⟨r,hr⟩ := coverage p (P.inertiaDeg ℤ) hp' hp'.two_le (by omega) hpos (hn.trans hbound)
  rw [← hc] at hr
  obtain ⟨c,hc',hz⟩ := Row.sound (Ideal.Quotient.mk P) hp' r hr
  rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard] at hc'
  exact Cert.principal c hc' (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem d7_pid : IsPrincipalIdealRing (𝓞 D7Field) :=
  NumberField.classNumber_eq_one_iff.mp d7_class_one

end Fermat57.DSeptic
