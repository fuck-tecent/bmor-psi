import Conjectures.Goldbach.Anon16Fermat5p41.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLSound
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock3
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock2563
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock6147
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock9731
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock13315
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock16899
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock20995
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock25091
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock29187
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock32771
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock36355
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock40451
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock44035
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock48131
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock52227
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock56323
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock60419
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock65027
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock69635
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock74243
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock78851
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock82947
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock87555
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock91651
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock95747
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock100355
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock104963
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock109571
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock114179
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock118275
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock122883
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock127491
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock132099
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock136707
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock141315
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock145411
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock150019
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock154115
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock158723
import Conjectures.Goldbach.Anon16Fermat5p41.Part10DLBlock162819

namespace Fermat541.DLinearCert

/- For the search we used products of sparse elements in the basis
   λ^i / 5^⌊23i/41⌋. Integer elimination on their ideal factorizations and
   reduction by units gave a generator at each of the 15435 roots.
   Each block verifies its own interval, including proper divisors at
   composite entries, the power test at nonsplit exceptional primes,
   and the complete list of distinct roots at each split prime.
   Only positivity and the bound below p² on the unscaled absolute norm
   are needed for the ideal relation. -/
theorem linear_coverage : Covered 3 166465 :=
  (merge (merge (merge (merge (merge block3 block2563) (merge block6147 (merge block9731 block13315))) (merge (merge block16899 block20995) (merge block25091 (merge block29187 block32771)))) (merge (merge (merge block36355 block40451) (merge block44035 (merge block48131 block52227))) (merge (merge block56323 block60419) (merge block65027 (merge block69635 block74243))))) (merge (merge (merge (merge block78851 block82947) (merge block87555 (merge block91651 block95747))) (merge (merge block100355 block104963) (merge block109571 (merge block114179 block118275)))) (merge (merge (merge block122883 block127491) (merge block132099 (merge block136707 block141315))) (merge (merge block145411 block150019) (merge block154115 (merge block158723 block162819))))))

end Fermat541.DLinearCert

noncomputable section
namespace Fermat541.D41
open NumberField Ideal Fermat541.Certificate Fermat541.DLinearCert
open scoped nonZeroDivisors

/- Adapted from quietsmile’s degree 29 proof and the degree 31 draft. -/
set_option maxHeartbeats 1200000 in
theorem linear_relations
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 23 P)
    (hle : absNorm (P : Ideal (𝓞 K)) ≤ 166464)
    (hp : (absNorm (P : Ideal (𝓞 K))).Prime) : Relation P := by
  obtain ⟨hprime,h41,hrad,p,f,hpr,hm,hn,_,_,_,ha⟩ := hc
  let I := (P:Ideal (𝓞 K))
  have hP := Ideal.isPrime_of_prime hprime
  have h5 : (5:𝓞 K) ∉ I := by
    intro h
    apply hrad
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    exact I.mul_mem_left _ (Ideal.pow_mem_of_mem I h 23 (by decide))
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 (by simpa using hm)
  have hp41 : p ≠ 41 := by
    rintro rfl
    exact h41 (by simpa using hm)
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
  have hx : (j lambda)^41 = 2 * 5^23 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [hn] at hp hle
  obtain rfl := Nat.Prime.eq_one_of_pow hp
  rw [pow_one] at ha hn hle
  have hcard : Fintype.card (𝓞 K ⧸ I) = p := by
    rw [←hn,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  obtain ⟨vs,hvs⟩ := DLinearCert.linear_coverage p (by have := hpr.two_le; omega) (by omega)
    (Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left hp2))
  obtain ⟨t,hv,hz⟩ := check_hit hpr hp5 hp41 ha hvs hcard hx
  apply of_vector hP h5 hn hv
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [Fermat511.NormCert.valAt_map]
  exact hz

end Fermat541.D41
end
