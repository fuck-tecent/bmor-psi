import Conjectures.Goldbach.Anon16Fermat5p31.Part1Parity

namespace Fermat531.Certificate
open NumberField Ideal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {P : (Ideal (𝓞 K))⁰} {v : ℕ}

/-- The special case of the cofactor criterion with multiplier one. -/
theorem relation_of_small {a : 𝓞 K} (ha : a ∈ (P:Ideal (𝓞 K)))
    (hn : 0 < (Algebra.norm ℤ a).natAbs)
    (hu : (Algebra.norm ℤ a).natAbs < absNorm (P:Ideal (𝓞 K))^2) :
    Relation P := by
  refine Or.inr ⟨1,a,?_,by simpa only [OneMemClass.coe_one,one_pow,mul_one] using ha,?_⟩
  · rintro rfl
    simp at hn
  · simpa only [OneMemClass.coe_one,map_one,one_pow,mul_one] using hu

/-- A residue of the pure generator in the prime field forces degree one. -/
theorem linear_norm (hd : Module.finrank ℚ K = 31) {b : 𝓞 K} (hb : b^31 = radicand v)
    (h : Candidate v P) (r : ℕ) (he : b - (r:𝓞 K) ∈ (P:Ideal (𝓞 K))) :
    Nat.Prime (absNorm (P:Ideal (𝓞 K))) := by
  obtain ⟨hP,h31,hr,p,f,hp,hm,hn,_⟩ := h
  let I := (P:Ideal (𝓞 K))
  have : I.IsMaximal :=
    (Ideal.isPrime_of_prime hP).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (𝓞 K ⧸ I) = p^f := by
    rw [←hn,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  let j := Ideal.Quotient.mk I
  have h31' : (31:𝓞 K ⧸ I) ≠ 0 := by
    rw [←map_ofNat j 31]
    exact fun e => h31 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [←map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hroot : j b = (r : 𝓞 K ⧸ I) := by
    rw [←map_natCast j, ←sub_eq_zero, ←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  have hf : f ∣ 1 := by
    apply degree_dvd hp hc
    apply fixes_quotient hd hb j Ideal.Quotient.mk_surjective h31' hr' (iterateFrobenius _ p 1)
    rw [hroot,map_natCast]
  rw [hn,Nat.eq_one_of_dvd_one hf,pow_one]
  exact hp

theorem high_not_linear (hd : Module.finrank ℚ K = 31) {b : 𝓞 K} (hb : b^31 = radicand v)
    (h : Candidate v P) (hn : highNorm (absNorm (P:Ideal (𝓞 K)))) (r : ℕ) :
    b - (r:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
  intro he
  have hp := linear_norm hd hb h r he
  rcases hn with e|e|e|e|e|e <;> rw [e] at hp <;>
    exact not_prime_pow (by decide) (Nat.prime_iff.mp hp)

end Fermat531.Certificate
