import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Encoded
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Tiny

/-! A common criterion for small degrees. The endpoint choices and the
binary lifts follow the Tiny module of AlgfPolyPoscoeffEqualDegreeConjecture.
For any one forbidden code we require a pair of surviving codes whose
square tests are inconsistent. -/

namespace CapelliSplit.Low
open Polynomial PosSplit PosSplit.BitPoly PosSplit.Tiny PosSplit.Slab

theorem code_ne {n t p q : ℕ} (h : p ≠ q) : code n t p ≠ code n t q := by
  intro he
  rw [Tiny.code, Tiny.code, Nat.bit_true_apply, Nat.bit_true_apply] at he
  have hx : 2^(n-1) ^^^ (t ^^^ p) = 2^(n-1) ^^^ (t ^^^ q) := by omega
  have hy := congrArg (fun w => t ^^^ ((2^(n-1)) ^^^ w)) hx
  simp only [Nat.xor_xor_cancel_left] at hy
  exact h hy

theorem endpoint_mode {n : ℕ} {f : Polynomial ℤ} (hf : Good f n) :
    ∃ k < 4, Ends f n (left k) (right k) ∧ (left k = 2 → right k ≠ 4) := by
  have h₀ := hf.2 0 (by omega)
  have h₁ := hf.2 n le_rfl
  rcases binary_cases (f.coeff 0 : F) with ha | ha <;>
    rcases binary_cases (f.coeff n : F) with hb | hb
  · have he := Int.even_iff.mp ((even_cast _).mpr hb)
    refine ⟨2, by decide, ?_, by decide⟩
    change Ends f n 1 3
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨0, by decide, ?_, by decide⟩
    change Ends f n 1 2
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨1, by decide, ?_, by decide⟩
    change Ends f n 2 1
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨3, by decide, ?_, by decide⟩
    change Ends f n 2 2
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩



variable {n a b m u v : ℕ} {f : ℤ[X]}

def Choice (n a b m w : ℕ) : Prop :=
  decode (code n m w) ∈ primes n ∧ Irreducible (lift n a b w)

def Duo (n a b m e : ℕ) : Prop :=
  ∃ u v : ℕ, Choice n a b m u ∧ Choice n a b m v ∧
    code n m u ≠ e ∧ code n m v ≠ e ∧
    matchesSq (fingerprint (code n m u)) (fingerprint (code n m v)) = false

theorem choiceStrong (hn : 2 ≤ n) (he : Ends f n a b)
    (h : Choice n a b m u) : Strong (lift n a b u) := by
  have hn' : 0 < n := by omega
  refine smallEdge h.2 (degree_lift hn' he.pos.2) ?_
  rw [coeff_lift_zero,coeff_lift_last hn']
  have := he.edges
  unfold Edges at this
  omega

private theorem bounded {x : ℕ} (hn : n < 128) (h : decode x ∈ primes n) : x < 2^128 := by
  by_cases hx : x = 0
  · rw [hx]; positivity
  have he := (mem_monics.mp (mem_primes.mp h).1).2
  have hdeg := (decode_degree (Nat.log2_self_le hx) (Nat.lt_log2_self (n := x))).2
  exact (Nat.lt_log2_self (n := x)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem avoid (hn : 2 ≤ n) (hf : Good f n) (small : ∃ k ≤ n, f.coeff k ≤ 6)
    (he : Ends f n a b) (hm : Fits f n m) :
    ∃ e : ℕ, ∀ w, Choice n a b m w → code n m w ≠ e →
      (f-lift n a b w).IsPrimitive := by
  by_cases hx : ∃ w, Choice n a b m w ∧ ¬ (f-lift n a b w).IsPrimitive
  · obtain ⟨w,hw,hnp⟩ := hx
    refine ⟨code n m w, ?_⟩
    intro i hi hne
    by_contra hb
    exact distinct_words hn hf he hm hi.1 hw.1 hne
      (equalNonprimitive (candidate_of_word hn hf he hm hi.1 hi.2)
        (candidate_of_word hn hf he hm hw.1 hw.2) small (adjacent_words (by omega)) hb hnp)
  · exact ⟨0,fun w hw _ => Classical.byContradiction fun hp => hx ⟨w,hw,hp⟩⟩

theorem ofDuo (hn : 2 ≤ n) (hu : n < 128) (hf : Good f n)
    (small : ∃ k ≤ n, f.coeff k ≤ 6) (he : Ends f n a b) (hm : Fits f n m)
    (hd : ∀ e, Duo n a b m e) : Solved f n := by
  obtain ⟨e,hok⟩ := avoid hn hf small he hm
  obtain ⟨u,v,h₁,h₂,hu',hv',hne⟩ := hd e
  by_contra hno
  have hc := compatible_of_failure (candidate_of_word hn hf he hm h₁.1 h₁.2)
    (candidate_of_word hn hf he hm h₂.1 h₂.2) hf (choiceStrong hn he h₁)
    (choiceStrong hn he h₂) hno (adjacent_words (by omega)) (hok _ h₁ hu') (hok _ h₂ hv')
  rw [Tiny.red_complement hn hf he hm h₁.1, Tiny.red_complement hn hf he hm h₂.1] at hc
  have := matchesSound (bounded hu h₁.1) (bounded hu h₂.1) hc
  simp [hne] at this

end CapelliSplit.Low
