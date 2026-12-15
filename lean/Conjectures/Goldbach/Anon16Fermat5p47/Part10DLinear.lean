import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable3
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable1203
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable2403
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable4203
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable6003
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable7803
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable9603
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable11703
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable13503
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable15603
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable17703
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable22903
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable28435
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable34017
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable38417
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable44269
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable50269
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable56269
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable62269
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable68631
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable74953
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable81353
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable87353
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable93315
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable99715
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable106447
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable112779
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable119579
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable125579
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable132379
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable139179
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable145579
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable151901
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable159101
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable165901
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable172701
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable179773
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable186885
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable194067
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable201267
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable208439
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable215639
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable222839
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable230039
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable236839
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable243639
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable250839
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable258331
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable265913
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable272713
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable280313
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable287885
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLTable295485
import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLSound
import Conjectures.Goldbach.Anon16Fermat5p47.Part10Tools

namespace Fermat547.DLinearCert

/- The tables partition the odd integers into consecutive half-open intervals.
   The first ten use principal generators. Later rows also allow a cofactor
   of norm below the prime to reduce the coefficient widths. In each case
   certify checks the line, the norm bound and the composite exclusions. -/
theorem linear_coverage : Covered 3 300001 := by
  exact (merge
    (merge
      (merge
        (merge
          (merge dTable3 (merge dTable1203 dTable2403))
          (merge dTable4203 (merge dTable6003 dTable7803)))
        (merge
          (merge dTable9603 (merge dTable11703 dTable13503))
          (merge (merge dTable15603 dTable17703) (merge dTable22903 dTable28435))))
      (merge
        (merge
          (merge dTable34017 (merge dTable38417 dTable44269))
          (merge dTable50269 (merge dTable56269 dTable62269)))
        (merge
          (merge dTable68631 (merge dTable74953 dTable81353))
          (merge (merge dTable87353 dTable93315) (merge dTable99715 dTable106447)))))
    (merge
      (merge
        (merge
          (merge dTable112779 (merge dTable119579 dTable125579))
          (merge dTable132379 (merge dTable139179 dTable145579)))
        (merge
          (merge dTable151901 (merge dTable159101 dTable165901))
          (merge (merge dTable172701 dTable179773) (merge dTable186885 dTable194067))))
      (merge
        (merge
          (merge dTable201267 (merge dTable208439 dTable215639))
          (merge (merge dTable222839 dTable230039) (merge dTable236839 dTable243639)))
        (merge
          (merge dTable250839 (merge dTable258331 dTable265913))
          (merge (merge dTable272713 dTable280313) (merge dTable287885 dTable295485))))))

end Fermat547.DLinearCert

noncomputable section
namespace Fermat547.D47
open NumberField Ideal Fermat547.Certificate Fermat547.DLinearCert
open scoped nonZeroDivisors

/- Adapted from quietsmile’s Anon16Fermat5p29.Part7DUnits. -/
set_option maxHeartbeats 1200000 in
theorem linear_relations (rows : Covered 3 300001)
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 26 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 300000)
    (hp : (absNorm (P : Ideal (𝓞 K))).Prime) : Relation P := by
  obtain ⟨hprime,h47,hrad,p,f,hpr,hm,hn,_,_,_,ha⟩ := hc
  let I := (P:Ideal (𝓞 K))
  have hP := Ideal.isPrime_of_prime hprime
  have h5 : (5:𝓞 K) ∉ I := by
    intro h
    apply hrad
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    exact I.mul_mem_left _ (Ideal.pow_mem_of_mem I h 26 (by decide))
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 (by simpa using hm)
  have hp47 : p ≠ 47 := by
    rintro rfl
    exact h47 (by simpa using hm)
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
  have hx : (j lambda)^47 = 2 * 5^26 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [hn] at hp hle
  obtain rfl := Nat.Prime.eq_one_of_pow hp
  rw [pow_one] at ha hn hle
  have hcard : Fintype.card (𝓞 K ⧸ I) = p := by
    rw [←hn,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  obtain ⟨vs,hvs⟩ := rows p (by have := hpr.two_le; omega) (by omega)
    (Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left hp2))
  obtain ⟨t,hv,hz⟩ := check_hit hpr hp5 hp47 ha hvs hcard hx
  apply of_vector hP h5 hn hv
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [Fermat511.NormCert.valAt_map]
  exact hz

end Fermat547.D47
end
