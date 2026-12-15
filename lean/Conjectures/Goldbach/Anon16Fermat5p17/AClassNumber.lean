import Conjectures.Goldbach.Anon16Fermat5p17.NAggregate
import Conjectures.Goldbach.Anon16Fermat5p17.A043
import Conjectures.Goldbach.Anon16Fermat5p17.AGenerator
import Conjectures.Goldbach.Anon16Fermat5p17.EGeometry

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part062. -/
namespace Fermat517.NormCert

open NumberField

theorem finite_field_coverage {F : Type*} [Field F] [Fintype F] (x : F) (hx : x^17 = 2)
    (hb : Fintype.card F ≤ 6250000) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ Fintype.card F ∧ valAt x u.2 = 0 := by
  obtain ⟨n,hp,hq⟩ := FiniteField.card F (ringChar F)
  let f := (n:ℕ).pred
  have hpow : Fintype.card F = (ringChar F) ^ (f+1) := by
    rw [show f + 1 = (n:ℕ) from Nat.succ_pred_eq_of_pos n.pos]
    exact hq
  have hn : ringChar F < 6250001 := by
    have h := Nat.le_self_pow (n := (n:ℕ)) n.pos.ne' (ringChar F)
    omega
  obtain ⟨us,_,hvs,hc⟩ := full_coverage (ringChar F) hp hp.two_le hn f (hpow ▸ hb)
  rw [← hpow] at hc
  obtain ⟨u,hu,hb',hz⟩ := covered_root hx hc
  exact ⟨u,hvs u hu,hb',hz⟩

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_coverage {b : 𝓞 K} (hb : b^17 = 2) (P : Ideal (𝓞 K))
    (hP : P ≠ ⊥) (hp : P.IsPrime) (hN : P.absNorm ≤ 6250000) :
    ∃ u : ℕ × List ℤ, validNorm u = true ∧ u.1 ≤ P.absNorm ∧ valAt b u.2 ∈ P := by
  let : P.IsMaximal := hp.isMaximal hP
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hq : P.absNorm = Fintype.card (𝓞 K ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hx : (Ideal.Quotient.mk P b)^17 = 2 := by rw [← map_pow,hb,map_ofNat]
  obtain ⟨u,hv,hu,hz⟩ := finite_field_coverage (Ideal.Quotient.mk P b) hx (hq ▸ hN)
  have hz' : valAt b u.2 ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [valAt_map,hz]
  exact ⟨u,hv,hq.symm ▸ hu,hz'⟩

theorem class_one_general (pb : PowerBasis ℚ K) (hd : pb.dim = 17)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^17 = 2) :
    NumberField.classNumber K = 1 := by
  apply Fermat517.Field.class_one_of_certificates (pb.finrank.trans hd)
    (field_discr_bound pb hd b hgen hb)
  intro P hP hp hN
  obtain ⟨u,hv,hu,hz⟩ := ideal_coverage hb P hP hp hN
  obtain ⟨hpos,hval⟩ := witness_norm pb hd b hgen hb u hv
  exact ⟨valAt b u.2,hz,hval.symm ▸ hpos,hval.symm ▸ hu⟩

theorem class_one : NumberField.classNumber (AdjoinRoot binomial) = 1 :=
  class_one_general genBasis genBasis_dim theta genBasis_gen theta_pow

theorem principal_ring : IsPrincipalIdealRing (𝓞 (AdjoinRoot binomial)) :=
  NumberField.classNumber_eq_one_iff.mp class_one

end Fermat517.NormCert
end

section
/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part070. -/
namespace Fermat517.NormCert
open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem class_one_of_seventeenth_root (hd : Module.finrank ℚ K = 17)
    {x : K} (hx : x^17=2) : NumberField.classNumber K = 1 := by
  obtain ⟨pb,hpd,hpg⟩ := has_power_basis hd hx
  let b : 𝓞 K := ⟨x,integral_generator hx⟩
  have hb : b^17 = 2 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
      map_pow,map_ofNat]
    exact hx
  exact class_one_general pb hpd b hpg hb

theorem class_one_of_twist (hd : Module.finrank ℚ K = 17)
    {x : K} (hx : x^17 = -(5^17/4)) : NumberField.classNumber K = 1 :=
  class_one_of_seventeenth_root hd (twist_to_pure hx)

theorem pid_of_twist (hd : Module.finrank ℚ K = 17)
    {x : K} (hx : x^17 = -(5^17/4)) : IsPrincipalIdealRing (𝓞 K) :=
  NumberField.classNumber_eq_one_iff.mp (class_one_of_twist hd hx)

end Fermat517.NormCert
end
