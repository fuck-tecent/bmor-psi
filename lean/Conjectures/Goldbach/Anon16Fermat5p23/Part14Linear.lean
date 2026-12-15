import Conjectures.Goldbach.Anon16Fermat5p23.Part11Reduce
import Conjectures.Goldbach.Anon16Fermat5p23.Part12Norm
import Conjectures.Goldbach.Anon16Fermat5p23.Part12Sound

/- A checked line provides a polynomial in the prime ideal. Divide out
   the common denominator of the integral basis, then compare the norm
   with the lower bound for a minimal nonsquare ideal. -/
namespace Fermat523.Pack
open Fermat523.D23.Certificate Fermat511.NormCert NumberField Ideal
open scoped nonZeroDivisors

variable {v n p : ℕ} {E : Type} [Field E] [NumberField E] {x : 𝓞 E}
variable {P : (Ideal (𝓞 E))⁰}

lemma pack_weight (v i : ℕ) (a : List ℤ) :
    weight v i a = weighted v i a := by
  induction a generalizing i with
  | nil => rfl
  | cons c a ih => rw [weight,weighted,ih]

theorem exclude_vector (hd : Module.finrank ℚ E = 23) (hx : x^23 = radicand v)
    (hv : v = 0 ∨ v = 14) (h : Obstruction P)
    (h5 : (5:𝓞 E) ∉ (P:Ideal (𝓞 E))) (hq : absNorm (P:Ideal (𝓞 E)) = p)
    {t : ℕ} (ht : valid v p t = true)
    (hm : valAt x (vector v t) ∈ (P:Ideal (𝓞 E))) : False := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hdvd : (5:𝓞 E)^v ∣ valAt x (vector v t) := by
    rw [vector,pack_weight]
    simpa only [pow_zero,one_mul] using weighted_dvd hx 0 (expand (2^(t % 128)) 23 (t/128))
  obtain ⟨a,ha⟩ := hdvd
  have hP := Ideal.isPrime_of_prime h.prime
  rw [ha] at hm
  have ham := (hP.mem_or_mem hm).resolve_left (fun h' => h5 (hP.mem_of_pow_mem v h'))
  have he := size_eq hd hx hv (vector v t) ht.1.1
  rw [ha,map_mul,Int.natAbs_mul,←absNorm_span_singleton,
    show (5:𝓞 E)^v = ((5^v:ℕ):𝓞 E) by rw [Nat.cast_pow,Nat.cast_ofNat],
    absNorm_span_natCast,RingOfIntegers.rank,hd] at he
  have hne : a ≠ 0 := by
    intro ha0
    rw [ha0,Algebra.norm_zero,Int.natAbs_zero,mul_zero] at he
    exact (ne_of_gt ht.1.2) he
  have hlow := h.norm_lower 1 a hne (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using ham)
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,hq] at hlow
  exact ht.2.not_ge (he.symm ▸ Nat.mul_le_mul_left ((5^v)^23) hlow)

set_option maxHeartbeats 800000 in
theorem linear (hv : v = 0 ∨ v = 14) (cov : Covered v 139 (n+1)) : Linear v n := by
  intro E _ _ x hd hx P h p hp hl hu hm hq ha
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨vs,hc⟩ := cov p (by omega) (by omega) ho
  let I := (P:Ideal (𝓞 E))
  have : I.IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 E ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 E ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 E ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 E ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have hf : Fintype.card (𝓞 E ⧸ I) = p := by
    rw [← hq,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  have hb : (Ideal.Quotient.mk I x)^23 = 2 * 5^v := by
    rw [← map_pow,hx,map_intCast,radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
  obtain ⟨t,ht,he⟩ := check_hit hp (by omega) (by omega) ha hc hf hb
  have h5 : (5:𝓞 E) ∉ I := by
    intro hm5
    have hz := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr hm5
    rw [map_ofNat] at hz
    have hdv := (CharP.cast_eq_zero_iff (𝓞 E ⧸ I) p 5).mp (by simpa using hz)
    exact (by omega : ¬ p ≤ 5) (Nat.le_of_dvd (by decide) hdv)
  apply exclude_vector hd hx hv h h5 hq ht
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [valAt_map,he]

end Fermat523.Pack
