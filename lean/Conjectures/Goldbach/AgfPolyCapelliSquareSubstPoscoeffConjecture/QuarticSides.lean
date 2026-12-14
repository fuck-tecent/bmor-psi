import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.QuarticTest
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Low

/-! The endpoint choices for quartics. The parity transfer is adapted
from Tiny in AlgfPolyPoscoeffEqualDegreeConjecture, with a wider range
of allowed endpoints certified by the integer quartic test. -/

namespace CapelliSplit.Four
open Polynomial PosSplit PosSplit.Tiny PosSplit.BitPoly

def NS (x : ℤ) : Prop := ∀ z : ℤ, x ≠ z^2

structure Margins (f : ℤ[X]) (n a b : ℕ) : Prop where
  pos : 0 < a ∧ 0 < b
  lo : (a : ℤ) < f.coeff 0
  hi : (b : ℤ) < f.coeff n
  first : (f.coeff 0 : F) - (a : F) = 1
  last : (f.coeff n : F) - (b : F) = 1
  avoid : NS (f.coeff 0 - a) ∨ NS (f.coeff n - b)

variable {n a b m w : ℕ} {f : ℤ[X]}

private theorem parity (hn : 2 ≤ n) (hf : Good f n) (he : Margins f n a b)
    (hm : Fits f n m) (hp : decode (code n m w) ∈ primes n) :
    red (f - lift n a b w) = decode (code n m w) := by
  obtain ⟨hmon, hd⟩ := mem_monics.mp (mem_primes.mp hp).1
  have hn' : 0 < n := by omega
  ext i
  rw [coeff_red, coeff_sub, Int.cast_sub]
  by_cases hi : i ≤ n
  · by_cases hi0 : i = 0
    · rw [hi0, prime_zero hn hp, coeff_lift_zero, Int.cast_natCast]
      exact he.first
    by_cases hin : i = n
    · have htop : (decode (code n m w)).coeff n = 1 := by
        rw [Monic.def, leadingCoeff, hd] at hmon
        exact hmon
      rw [hin, htop, coeff_lift_last hn', Int.cast_natCast]
      exact he.last
    have hi' : i < n := lt_of_le_of_ne hi hin
    have hi₀ : 0 < i := Nat.pos_of_ne_zero hi0
    rw [hm i hi₀ hi', coeff_lift, digit, ite_eq_right hi0, ite_eq_right hin, ite_eq_left hi',
      coeff_decode, code_bit hi₀ hi']
    cases m.testBit (i-1) <;> cases w.testBit (i-1) <;> decide
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by rw [hf.1]; omega),
      coeff_eq_zero_of_natDegree_lt (show (lift n a b w).natDegree < i by
        rw [degree_lift hn' he.pos.2]; omega),
      coeff_eq_zero_of_natDegree_lt (show (decode (code n m w)).natDegree < i by rw [hd]; omega)]
    simp

private theorem viaWord (hn : 2 ≤ n) (hf : Good f n) (he : Margins f n a b)
    (hm : Fits f n m) (hp : decode (code n m w) ∈ primes n)
    (hirr : Irreducible (lift n a b w)) : Candidate f n (lift n a b w) := by
  have hn' : 0 < n := by omega
  have hc := parity hn hf he hm hp
  refine ⟨degree_lift hn' he.pos.2, ?_, hirr, by rw [hc]; exact
    (mem_monics.mp (mem_primes.mp hp).1).2, by rw [hc]; exact (mem_primes.mp hp).2⟩
  intro i hi
  by_cases hi0 : i = 0
  · rw [hi0, coeff_lift_zero]
    exact ⟨by have := he.pos.1; omega, he.lo⟩
  by_cases hin : i = n
  · rw [hin, coeff_lift_last hn']
    exact ⟨by have := he.pos.2; omega, he.hi⟩
  have h1 := binary_lift n a b w i (by omega) (by omega)
  have h2 := hf.2 i hi
  omega



def goodFour (a b m w : ℕ) : Bool :=
  check 4 (code 4 m w) &&
    test a (digit 4 a b w 1) (digit 4 a b w 2) (digit 4 a b w 3) b

def pairCheck (a b : ℕ) : Bool :=
  (a == 2 || a == 3 || b == 2 || b == 3) &&
    (List.range 8).all fun m => (List.range 8).any fun w =>
      goodFour a b m w && (List.range 8).any fun v => w != v && goodFour a b m v

private theorem checkGood (hf : Good f 4) (he : Margins f 4 a b) (hm : Fits f 4 m)
    (h : goodFour a b m w = true) :
    Candidate f 4 (lift 4 a b w) ∧ decode (code 4 m w) ∈ primes 4 := by
  obtain ⟨hg,hq⟩ := Bool.and_eq_true_iff.mp h
  have hp := check_sound hg
  refine ⟨viaWord (by decide) hf he hm hp ?_,hp⟩
  refine testSound (degree_lift (by decide : 0 < 4) he.pos.2) ?_
  rw [coeff_lift_zero,coeff_lift_last (by decide : 0 < 4),coeff_lift,coeff_lift,coeff_lift]
  exact hq

private theorem complete (hf : Good f 4) (he : Margins f 4 a b)
    (hedge : a = 2 ∨ a = 3 ∨ b = 2 ∨ b = 3)
    (hc : Candidate f 4 (lift 4 a b w))
    (hp : (f-lift 4 a b w).IsPrimitive) : Solved f 4 := by
  have hn : 0 < 4 := by decide
  refine finish hc hf (smallEdge hc.irred hc.deg ?_)
    (strongOfEnds (candidateIrred hc hf hp) (candidatePositive hc (by decide)) ?_ ?_)
  · rw [coeff_lift_zero,coeff_lift_last hn]
    have := he.pos
    omega
  · rw [leadingCoeff,candidateDegree hc hf]
    exact candidatePositive hc le_rfl
  · intro x y hx hy _
    rw [coeff_sub,coeff_lift_zero] at hx
    rw [leadingCoeff,candidateDegree hc hf,coeff_sub,coeff_lift_last hn] at hy
    exact he.avoid.elim (fun h => h x hx) (fun h => h y hy)

theorem byMargins (hf : Good f 4) (hs : ∃ k ≤ 4, f.coeff k ≤ 6)
    (he : Margins f 4 a b) (hc : pairCheck a b = true) : Solved f 4 := by
  obtain ⟨m,hl,hm⟩ := exists_fits f 4
  rw [pairCheck,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨hedge,h⟩ := hc
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at hedge
  have hw := h m (List.mem_range.mpr hl)
  simp only [List.any_eq_true,Bool.and_eq_true,bne_iff_ne] at hw
  obtain ⟨w,_,h₁,v,_,hne,h₂⟩ := hw
  obtain ⟨cw,pw⟩ := checkGood hf he hm h₁
  obtain ⟨cv,pv⟩ := checkGood hf he hm h₂
  by_cases hwp : (f-lift 4 a b w).IsPrimitive
  · exact complete hf he hedge cw hwp
  by_cases hvp : (f-lift 4 a b v).IsPrimitive
  · exact complete hf he hedge cv hvp
  have hEq := equalNonprimitive cw cv hs (adjacent_words (by decide)) hwp hvp
  apply False.elim
  apply Low.code_ne (n := 4) (t := m) hne
  apply decode_injective
  rw [← parity (by decide) hf he hm pw,hEq,parity (by decide) hf he hm pv]

theorem ok12 : pairCheck 1 2 = true := by decide +kernel
theorem ok13 : pairCheck 1 3 = true := by decide +kernel
theorem ok22 : pairCheck 2 2 = true := by decide +kernel
theorem ok24 : pairCheck 2 4 = true := by decide +kernel
theorem ok32 : pairCheck 3 2 = true := by decide +kernel

end CapelliSplit.Four
