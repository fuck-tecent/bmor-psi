import Conjectures.Goldbach.Anon16Fermat5p31.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p31.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLSound
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock3
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock9219
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock21507
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock34307
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock47619
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock61443
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock75267
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock89091
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock103427
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock117251
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock132099
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock146435
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock160771
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock175619
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock190467
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock205315
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock220675
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock235523
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock250371
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock265731
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock281091
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock296963
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock312835
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock327683
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock343555
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock359427
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock375811
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock391171
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock407043
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock422403
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock438275
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock454147
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock470019
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DLBlock485891

namespace Fermat531.DLinearCert

/- Every odd integer in the range has a checked entry. For each possible
   prime the entries contain a witness for the unique root or for each
   of the 31 distinct roots. The search used PARI principal generators,
   units and multipliers of norm less than p. Only the resulting scaled
   polynomial, its value at the root, and its norm bound are used. -/
theorem linear_coverage : Covered 3 500001 :=
  (merge
    (merge
      (merge
        (merge (merge block3 block9219) (merge block21507 block34307))
        (merge (merge block47619 block61443) (merge block75267 block89091)))
      (merge
        (merge (merge block103427 block117251) (merge block132099 block146435))
        (merge
          (merge block160771 block175619)
          (merge block190467 (merge block205315 block220675)))))
    (merge
      (merge
        (merge (merge block235523 block250371) (merge block265731 block281091))
        (merge (merge block296963 block312835) (merge block327683 block343555)))
      (merge
        (merge (merge block359427 block375811) (merge block391171 block407043))
        (merge
          (merge block422403 block438275)
          (merge block454147 (merge block470019 block485891))))))

end Fermat531.DLinearCert

noncomputable section
namespace Fermat531.D31
open NumberField Ideal Fermat531.Certificate Fermat531.DLinearCert
open scoped nonZeroDivisors

/- Adapted from quietsmile’s Anon16Fermat5p29.Part7DUnits. -/
set_option maxHeartbeats 1200000 in
theorem linear_relations
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 18 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 500000)
    (hp : (absNorm (P : Ideal (𝓞 K))).Prime) : Relation P := by
  obtain ⟨hprime,h31,hrad,p,f,hpr,hm,hn,_,_,_,ha⟩ := hc
  let I := (P:Ideal (𝓞 K))
  have hP := Ideal.isPrime_of_prime hprime
  have h5 : (5:𝓞 K) ∉ I := by
    intro h
    apply hrad
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    exact I.mul_mem_left _ (Ideal.pow_mem_of_mem I h 18 (by decide))
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 (by simpa using hm)
  have hp31 : p ≠ 31 := by
    rintro rfl
    exact h31 (by simpa using hm)
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hrad
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    exact I.mul_mem_right _ (by simpa using hm)
  have : I.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hpr).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  let j := Ideal.Quotient.mk I
  have hx : (j lambda)^31 = 2 * 5^18 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [hn] at hp hle
  obtain rfl := Nat.Prime.eq_one_of_pow hp
  rw [pow_one] at ha hn hle
  have hcard : Fintype.card (𝓞 K ⧸ I) = p := by
    rw [←hn,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  obtain ⟨vs,hvs⟩ := DLinearCert.linear_coverage p (by have := hpr.two_le; omega) (by omega)
    (Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left hp2))
  obtain ⟨t,hv,hz⟩ := check_hit hpr hp5 hp31 ha hvs hcard hx
  apply of_vector hP h5 hn hv
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [Fermat511.NormCert.valAt_map]
  exact hz

end Fermat531.D31
end
