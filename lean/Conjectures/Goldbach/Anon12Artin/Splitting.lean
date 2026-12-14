import Conjectures.Goldbach.Anon12Artin.Basic
import Conjectures.Goldbach.Anon12Artin.Kummer

namespace Conjectures.Goldbach.Anon12Artin_aux

open Module NumberField Ideal
open scoped NumberField

def offender (b : ℤ) (q p : ℕ) := ¬ (p : ℤ) ∣ b ∧ q ∣ index b p

lemma order_divisibility {b : ℤ} {q p : ℕ} (hp : p.Prime) (h : offender b q p) :
    q ∣ p-1 ∧ orderOf (b : ZMod p) ∣ (p-1)/q := by
  have : Fact p.Prime := ⟨hp⟩
  have hu := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h.1
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  have hmul := Nat.mul_dvd_of_dvd_div hd h.2
  rw [mul_comm] at hmul
  exact ⟨dvd_of_mul_right_dvd hmul, Nat.dvd_div_of_mul_dvd hmul⟩

lemma abs_power {b : ℤ} {q p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hq2 : 2 < q) (h : offender b q p) : (b.natAbs : ZMod p)^((p-1)/q) = 1 := by
  obtain ⟨hd, hord⟩ := order_divisibility hp h
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hord
  have htwo : 2 ∣ p-1 := by
    have := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two hp2.ne')
    omega
  have hev : Even ((p-1)/q) := even_iff_two_dvd.mpr (Nat.dvd_div_of_mul_dvd
    (((Nat.coprime_primes hq Nat.prime_two).mpr hq2.ne').mul_dvd_of_dvd_of_dvd hd htwo))
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 b with hb | hb
  · rwa [abs_of_nonneg hb]
  · rwa [abs_of_nonpos hb, Int.cast_neg, hev.neg_pow]

lemma split_map {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {F : Type} [Field F] {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) [CharP F p]
    (reduce : 𝓞 K →+* F) {z x : K} (hz : IsPrimitiveRoot z q) (hx : x^q = (n : K))
    (hgen : Algebra.adjoin ℚ ({z,x} : Set K) = ⊤) (hd : q ∣ p-1)
    (hpow : (n : ZMod p)^((p-1)/q) = 1) : BK.SplitP K p := by
  have : Fact p.Prime := ⟨hp⟩
  let primesOver := fun emb : Gal(K/ℚ) =>
    (RingHom.ker reduce).comap (galRestrict ℤ ℚ K (𝓞 K) emb)
  apply BK.splitOfInj hp primesOver
  · intro left right heq
    have hgal := BK.galEq (p := p) reduce left right heq
    have he : left.toAlgHom = right.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hgal _ q 1 (by simp [hz.pow_eq_one]) hq.pos hd (by simp)
      · exact hgal _ q n hx hq.pos hd hpow
    exact AlgEquiv.ext fun y => DFunLike.congr_fun he y
  · intro emb
    have := RingHom.ker_isPrime reduce
    refine ⟨Ideal.comap_isPrime _ _, ?_⟩
    dsimp only [primesOver]
    rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast, CharP.cast_eq_zero F p]

lemma split_of_offender {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {b : ℤ} {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime) (hq2 : 2 < q)
    {z x : K} (hz : IsPrimitiveRoot z q) (hx : x^q = (b.natAbs : K))
    (hgen : Algebra.adjoin ℚ ({z,x} : Set K) = ⊤) (h : offender b q p) : BK.SplitP K p := by
  obtain ⟨ideal,hprime,hmem⟩ := BK.existsP K hp
  have hne : ideal ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot, Nat.cast_eq_zero] at hmem
    exact hp.ne_zero hmem
  have := hprime.isMaximal hne
  let := Ideal.Quotient.field ideal
  have : CharP ((𝓞 K) ⧸ ideal) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk ideal), Ideal.Quotient.eq_zero_iff_mem]
    exact hmem)
  exact split_map hp hq (Ideal.Quotient.mk ideal) hz hx hgen (order_divisibility hp h).1
    (abs_power hp hp2 hq hq2 h)

end Conjectures.Goldbach.Anon12Artin_aux
