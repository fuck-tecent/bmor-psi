import Conjectures.Goldbach.Anon16Fermat5p7.Part093
import Conjectures.Goldbach.Anon16Fermat5p7.Part017

noncomputable section
namespace Fermat57.Septic
open NumberField Polynomial Module Algebra
open scoped NumberField Real

variable {K : Type} [Field K] [NumberField K]

private theorem principal_of_witness {P : Ideal (𝓞 K)} (hP : P.IsPrime) {p : ℕ} (hp : p.Prime)
    {x : 𝓞 K} (hx : x^7=2) (hd : finrank ℚ K = 7)
    (hg : Nat.gcd (p^7) (2-(rootOf p : ℤ)^7).natAbs = p)
    (hw : Witness (Ideal.Quotient.mk P) x p) : Submodule.IsPrincipal P := by
  obtain ⟨z,hz,hdp,hdr⟩ := hw
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hl := (Ideal.span_singleton_le_iff_mem P).mpr hm
  have hN : Ideal.absNorm (Ideal.span {z}) ∣ p := by
    have hp' := map_dvd (Algebra.norm ℤ) hdp
    have hr' := map_dvd (Algebra.norm ℤ) hdr
    rw [Algebra.norm_natCast, RingOfIntegers.rank, hd] at hp'
    rw [linearNorm hx hd] at hr'
    rw [Ideal.absNorm_span_singleton, ← hg]
    have ha := Int.natAbs_dvd_natAbs.mpr hp'
    rw [Int.natAbs_pow,Int.natAbs_natCast] at ha
    exact Nat.dvd_gcd ha (Int.natAbs_dvd_natAbs.mpr hr')
  have hN' : Ideal.absNorm (Ideal.span {z}) = p := by
    rcases hp.eq_one_or_self_of_dvd _ hN with ho | he
    · rw [Ideal.absNorm_eq_one_iff.mp ho] at hl
      exact (hP.ne_top (top_unique hl)).elim
    · exact he
  have hpr : Prime z :=
    Ideal.prime_of_irreducible_absNorm_span (by rw [hN']; exact hp)
  have hmax := ((Ideal.span_singleton_prime hpr.ne_zero).mpr hpr).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hpr.ne_zero)
  rw [← hmax.eq_of_le hP.ne_top hl]
  exact ⟨z, rfl⟩

theorem class_one {x : 𝓞 K} (hx : x^7=2) (hd : finrank ℚ K = 7) :
    NumberField.classNumber K = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hp hp' P hP hn
  have hbound := minkowski_bound hx hd
  have hp92 := (Finset.mem_Icc.mp hp).2.trans hbound
  let hPr : P.IsPrime := hP.1
  let hOv : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hm : (p : 𝓞 K) ∈ P := by
    have h := (Ideal.mem_of_liesOver P (Ideal.span {(p:ℤ)}) (p:ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa using h
  have hne : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact hp'.ne_zero (by exact_mod_cast hm)
  let hM := hPr.isMaximal hne
  let _ := Ideal.Quotient.field P
  have hzero : (p : (𝓞 K) ⧸ P) = 0 := by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  let _ : CharP ((𝓞 K) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp').mpr hzero
  have hc : Nat.card ((𝓞 K) ⧸ P) = p^P.inertiaDeg ℤ := by
    rw [←Ideal.absNorm_eq_natCard]
    simpa using (Ideal.natAbs_pow_inertiaDeg (p:ℤ) P).symm
  let hi : Finite ((𝓞 K) ⧸ P) :=
    (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp'.pos _)).2
  let hf := Fintype.ofFinite ((𝓞 K) ⧸ P)
  rw [Nat.card_eq_fintype_card] at hc
  have hroot : (Ideal.Quotient.mk P x)^7 = 2 := by rw [← map_pow, hx, map_ofNat]
  obtain ⟨hcand,hr⟩ := smallRoot hp' hc hp92 (hn.trans hbound) hroot
  obtain ⟨hg,hw⟩ := certificates (Ideal.Quotient.mk P) hx hcand hzero hr
  exact principal_of_witness hPr hp' hx hd hg hw

end Fermat57.Septic
