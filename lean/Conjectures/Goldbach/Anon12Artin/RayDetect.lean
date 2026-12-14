import Conjectures.Goldbach.Anon12Artin.GaussianData
import Conjectures.Goldbach.Anon12Artin.GaussianReduction

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open Selberg NumberField Module GaussianChen OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

variable {p q d : ℕ} {either : Bool}

lemma odd_abs (z : ℤ) : (z : ZMod 2) = 1 ↔ Odd z.natAbs := by
  have he : (z : ZMod 2) = (z.natAbs : ZMod 2) := by
    rcases Int.natAbs_eq z with h | h
    · rw [← Int.cast_natCast,← h]
    · rw [← Int.cast_natCast,← neg_eq_iff_eq_neg.mpr h,Int.cast_neg]
      exact (show ∀ x : ZMod 2, x = -x by decide) _
  rw [he,← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.odd_iff]

lemma prime_coordinates {x y : ℕ} (hp : p.Prime) (hlarge : 2 < p) (he : x^2+y^2 = p) :
    Odd x ↔ Even y := by
  have ho := hp.odd_of_ne_two hlarge.ne'
  rw [← he,Nat.odd_add,Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0),← Nat.not_odd_iff_even,
    Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0),Nat.not_odd_iff_even] at ho
  exact ho

lemma test_mod (hp : p.Prime) (hlarge : 2 < p) (h : rayTest either q d p) : (p : ZMod 4) = 1 := by
  obtain ⟨_,x,y,hx,he,_⟩ := h
  obtain ⟨b,hb⟩ := (prime_coordinates hp hlarge he).mp hx
  obtain ⟨a,ha⟩ := hx
  have he' : p = 4*(a^2+a+b^2)+1 := by rw [← he,ha,hb]; ring
  rw [he',Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]

lemma test_iff {x y : ℕ} (hp : p.Prime) (hlarge : 2 < p) (hx : Odd x) (he : x^2+y^2 = p) :
    rayTest either q d p ↔ q ∣ p-1 ∧ (d ∣ y ∨ either = true ∧ d ∣ x) := by
  refine ⟨?_,fun h => ⟨h.1,x,y,hx,he,h.2⟩⟩
  rintro ⟨hq,u,v,hu,huv,hdiv⟩
  obtain ⟨rfl,rfl⟩ := unique_odd hp hlarge hx hu he huv
  exact ⟨hq,hdiv⟩

lemma ComesFrom.detect {u : Source q d} {z : GaussianInt} (hu : ComesFrom u z)
    (hp : p.Prime) (hlarge : 2 < p) (hn : gnorm z = p) (either : Bool) :
    project either q d u = 1 ↔ rayTest either q d p := by
  have hn' : z.re.natAbs^2 + z.im.natAbs^2 = p := by
    rw [sq,sq,← GaussianInt.natAbs_norm_eq]; exact hn
  have hq : (project either q d u).1 = 1 ↔ q ∣ p-1 := by
    rw [Units.ext_iff,hu.norm,← gnorm_coe_int,hn,Int.cast_natCast,Units.val_one,
      ← Nat.cast_one (R := ZMod q),eq_comm,ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd' hp.one_le]
  change project either q d u = ((1,1) : Target either q d) ↔ _
  rw [Prod.ext_iff,hq,hu.line_test]
  simp only [Int.natCast_dvd]
  split
  next h => exact (test_iff hp hlarge ((odd_abs _).mp h) hn').symm
  next h =>
    have hy : Odd z.im.natAbs := Nat.not_even_iff_odd.mp
      (mt (prime_coordinates hp hlarge hn').mpr (mt (odd_abs _).mpr h))
    exact (test_iff hp hlarge hy ((add_comm ..).trans hn')).symm

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [IsPrincipalIdealRing (𝓞 K)]
variable [NeZero d]

lemma criterion (S : Setup K q d) (hk : GK K = (modCyc 4).ker) (hle : K ≤ L)
    (hker : GKrel K L = (S.data either).artin.ker) (hp : p.Prime) (hlarge : 4 < p)
    (hn : ¬ p ∣ 2*(q*d)) : SplitsCompletely L p ↔ rayTest either q d p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [(S.data either).split hle hker hn]
  constructor
  · rintro ⟨hs,h⟩
    let ι : qbar →+* Qpbar p := Classical.arbitrary _
    have he := Ideal.span_singleton_generator (finPlace K ι).asIdeal
    have hu := (S.data either).valid he (by rwa [resPrime_finPlace])
    exact ((S.coming either hu).detect hp (by omega) (generator_norm S.equiv hs ι _ he) either).mp
      (h ι _ he hu)
  · intro h
    have hs := base_split hk (Nat.not_dvd_of_pos_of_lt (by decide) hlarge) (test_mod hp (by omega) h)
    exact ⟨hs,fun ι z he hu => ((S.coming either hu).detect hp (by omega)
      (generator_norm S.equiv hs ι z he) either).mpr h⟩

lemma degree_formula [NeZero q] (hq : q.Prime) (hd : Squarefree d) (hr : ∀ r ∈ d.primeFactors, 3 < r)
    (hdeg : finrank ℚ L = Nat.card (Target either q d) * 2) :
    finrank ℚ L ≤ (q*d)^3 ∧ invDegree L =
      (if either = true ∧ d ≠ 1 then 2 else 1) * localMass (probability false) d / (2*((q : ℝ)-1)) := by
  rw [Nat.card_prod,unit_size,Nat.totient_prime hq] at hdeg
  constructor
  · rw [hdeg,mul_assoc,mul_comm _ 2,← mul_assoc,mul_pow]
    have hq3 : (q-1)*2 ≤ q^3 := by
      have := hq.two_le
      exact (Nat.mul_le_mul (Nat.sub_le _ _) (by omega : 2 ≤ q)).trans
        (by rw [← sq]; exact Nat.pow_le_pow_right hq.pos (by decide))
    exact Nat.mul_le_mul hq3 ((line_le either d).trans (Nat.pow_le_pow_right (NeZero.pos d) (by decide)))
  · rw [invDegree,hdeg,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.one_le,Nat.cast_one,Nat.cast_ofNat,
      mul_inv,mul_inv,line_card either hd hr,div_eq_mul_inv,mul_inv]
    ring

theorem gaussian_fields : GaussianFields := by
  intro q d hq hlarge hd hc hr either
  have : NeZero d := ⟨hd.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hodd : Nat.Coprime 2 (q*d) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro h
    rcases Nat.prime_two.dvd_mul.mp h with hh | hh
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hh; omega
    · have := hr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hh,hd.ne_zero⟩); omega
  obtain ⟨K,hK,hg,e,hdeg,hk⟩ := gaussian_base
  have : IsPrincipalIdealRing (𝓞 K) := IsPrincipalIdealRing.of_surjective e e.surjective
  let S : Setup K q d := ⟨e,hq,hd.ne_zero,hc.symm,hodd⟩
  let D := S.data either
  obtain ⟨L,hL,hle,hker⟩ := D.exists_field
  have hgL := D.galois hle hker (S.stable either)
  have he := D.degree hle hker
  rw [hdeg] at he
  obtain ⟨hs,hi⟩ := degree_formula hq hd hr he
  refine ⟨L,hL,hgL,D.abelian hker hdeg,D.roots hle hker (S.records either),hs,?_,hi,?_⟩
  · intro p hp hpdiv
    have : Fact p.Prime := ⟨hp⟩
    by_contra hn
    have hp2 : ¬ p ∣ 2 := fun h => hn (dvd_mul_of_dvd_left h _)
    have hp4 : ¬ p ∣ 4 := by
      rw [show 4 = 2*2 by rfl,hp.dvd_mul]
      exact fun h => h.elim hp2 hp2
    exact D.unramified_over hker hn (base_unramified hk hp4) hpdiv
  · intro p hp hpast
    have hmin := Nat.le_mul_of_pos_right q (NeZero.pos d)
    have hle' : 2*(q*d) < p := by
      refine lt_of_le_of_lt ?_ hpast
      exact (Nat.mul_le_mul_right _ (show 2 ≤ q*d by omega)).trans
        (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
    rw [prime_split_iff _ hp]
    exact criterion S hk hle hker hp (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) hle')

end Conjectures.Goldbach.Anon12Artin_aux.Ray
