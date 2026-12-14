import Conjectures.Goldbach.Anon12Artin.IdealBound
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal2

namespace Conjectures.Goldbach.Anon12Artin_aux

open Module NumberField Beal55Split OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local

lemma prime_split_iff (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) : isSplitPrime K p ↔ SplitsCompletely K p := by
  rw [isSplitPrime_iff_forall_e_f_one K hp]
  constructor
  · intro hall
    refine ⟨hp, fun P hP hmem => ?_⟩
    have hn : P ≠ ⊥ := by
      intro he
      rw [he,Ideal.mem_bot,Nat.cast_eq_zero] at hmem
      exact hp.ne_zero hmem
    let place : FinPlace K := ⟨P,hP,hn⟩
    exact hall place (mem_pPlaces.mpr ((place.prime_mem_iff p hp).mp hmem))
  · intro hsplit place hplace
    exact hsplit.2 place.asIdeal place.isPrime ((place.prime_mem_iff p hp).mpr (mem_pPlaces.mp hplace))

lemma split_join (A K : IntermediateField ℚ ℂ) [NumberField A] [NumberField K]
    [IsGalois ℚ A] [IsGalois ℚ K] [IsGalois ℚ ↥(A ⊔ K)] {p : ℕ} (hp : p.Prime) :
    isSplitPrime ↥(A ⊔ K) p ↔ isSplitPrime A p ∧ isSplitPrime K p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [prime_split_iff _ hp,prime_split_iff _ hp,prime_split_iff _ hp]
  exact ⟨fun h => ⟨h.of_hom (IntermediateField.inclusion le_sup_left).toRingHom,
    h.of_hom (IntermediateField.inclusion le_sup_right).toRingHom⟩,fun h => h.1.sup h.2⟩

lemma supported_join (A K : IntermediateField ℚ ℂ) [NumberField A] [NumberField K]
    {p : ℕ} (hp : p.Prime) (h : (p : ℤ) ∣ discr ↥(A ⊔ K)) :
    (p : ℤ) ∣ discr A ∨ (p : ℤ) ∣ discr K := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hn
  have hi := (not_dvd_discr_iff p A).mp hn.1
  have hj := (not_dvd_discr_iff p K).mp hn.2
  refine (not_dvd_discr_iff p (A ⊔ K)).mpr ?_ h
  intro emb σ hσ
  rw [mem_localGal,GK_sup]
  exact ⟨(mem_localGal ..).mp (hi emb hσ), (mem_localGal ..).mp (hj emb hσ)⟩

lemma offender_of_split {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {b : ℤ} {p q : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hq : q.Prime) (hq2 : 2 < q)
    (hb : 1 < b.natAbs) (hbsmall : b.natAbs < p) {z x : K}
    (hz : IsPrimitiveRoot z q) (hx : x^q = (b.natAbs : K)) (hs : BK.SplitP K p) :
    offender b q p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨htor,⟨reduce⟩⟩ := BK.ofSplit hp hp7 hs
  have hd := (BK.torsionDvd hq.pos hz).trans htor
  obtain ⟨rad,_,hrad⟩ := BK.integralPow hq.pos hx
  have hred : (reduce rad)^q = (b.natAbs : ZMod p) := by rw [← map_pow,hrad,map_natCast]
  have hu : ¬ p ∣ b.natAbs := Nat.not_dvd_of_pos_of_lt (by omega) hbsmall
  have hne : reduce rad ≠ 0 := by
    intro he
    rw [he,zero_pow hq.ne_zero] at hred
    exact hu ((ZMod.natCast_eq_zero_iff _ _).mp hred.symm)
  have hn : (b.natAbs : ZMod p)^((p-1)/q) = 1 := by
    rw [← hred,← pow_mul,Nat.mul_div_cancel' hd]
    exact ZMod.pow_card_sub_one_eq_one hne
  have htwo : 2 ∣ p-1 := by
    have := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
    omega
  have hev : Even ((p-1)/q) := even_iff_two_dvd.mpr (Nat.dvd_div_of_mul_dvd
    (((Nat.coprime_primes hq Nat.prime_two).mpr hq2.ne').mul_dvd_of_dvd_of_dvd hd htwo))
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hn
  have hpow : (b : ZMod p)^((p-1)/q) = 1 := by
    rcases le_total 0 b with hpos | hneg
    · rwa [abs_of_nonneg hpos] at hn
    · rwa [abs_of_nonpos hneg, Int.cast_neg, hev.neg_pow] at hn
  refine ⟨fun h => hu (by simpa using Int.natAbs_dvd_natAbs.mpr h),Nat.dvd_div_of_mul_dvd ?_⟩
  rw [mul_comm]
  exact Nat.mul_dvd_of_dvd_div hd (orderOf_dvd_of_pow_eq_one hpow)

end Conjectures.Goldbach.Anon12Artin_aux
