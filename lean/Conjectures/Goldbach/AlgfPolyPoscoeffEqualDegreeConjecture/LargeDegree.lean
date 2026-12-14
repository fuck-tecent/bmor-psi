import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Exceptional
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Hamming
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Lifting
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.UpperPrime

/-! Combining the three exceptional sets gives two distinct usable primes. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

open scoped Classical

private theorem exp_gap (n : ℕ) (hn : 20 ≤ n) : 1 < (1/1000:ℝ) * 2^n / n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have aux : 1000*n < 2^n := by
    clear hp
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have he : 1000 * (n:ℝ) < 2^n := by exact_mod_cast aux
  rw [lt_div_iff₀ hp]
  linarith

theorem large_degree128 {n : ℕ} (hn : 128 ≤ n) {f : Polynomial ℤ} (hf : Good f n)
    (hs : ∃ k ≤ n, f.coeff k ≤ 6) : Split f n := by
  obtain ⟨a,b,ha,hb,hab,h⟩ := good_pair (red f) n
  have hd : (red f).natDegree ≤ n := natDegree_map_le.trans hf.1.le
  let A := pairBase n a b
  let B := A.filter (fun G => badRev (red f - G))
  let C := A.filter (fun G => (liftH f n G).eval (-1) = 0)
  let D := A.filter (fun G => (liftH f n G).reverse = liftH f n G)
  have hA := pairBase_lower (show 64 ≤ n by omega) ha hb hab
  have hB := badRev_bound_of_upper (fun hn hm b => small_prime_upper hn hm b) hn hd h
  have hC := badEval_bound128 f hn a b
  have hD := symm_bound f hn a b
  have hcard : A.card ≤ (A \ (B ∪ C ∪ D)).card + B.card + C.card + D.card := by
    have h₁ : A.card ≤ (A \ (B ∪ C ∪ D)).card + (B ∪ C ∪ D).card :=
      card_le_card_sdiff_add_card
    have h₂ := card_union_le B C
    have h₃ := card_union_le (B ∪ C) D
    omega
  have hbig : 1 < (A \ (B ∪ C ∪ D)).card := by
    have hc : (A.card:ℝ) ≤ ((A \ (B ∪ C ∪ D)).card:ℝ) + B.card + C.card + D.card := by
      exact_mod_cast hcard
    have hg := exp_gap n (by omega)
    have hgoal : 1 < ((A \ (B ∪ C ∪ D)).card:ℝ) := by
      dsimp only [A,B,C,D] at hc ⊢
      rw [mul_div_assoc] at hA hB hC hD hg
      linarith only [hA,hB,hC,hD,hg,hc]
    exact_mod_cast hgoal
  have use (G : R) (hG : G ∈ A \ (B ∪ C ∪ D)) : Usable f n G := by
    obtain ⟨hg,h'⟩ := mem_sdiff.mp hG
    refine ⟨(mem_pairBase.mp hg).1, ?_, ?_, fun _ _ => ?_⟩
    · intro hb'
      exact h' (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg,hb'⟩)))
    · intro hc'
      exact h' (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,hc'⟩)))
    · intro hd'
      exact h' (mem_union_right _ (mem_filter.mpr ⟨hg,hd'⟩))
  obtain ⟨G,hG,J,hJ,hne⟩ := one_lt_card.mp hbig
  exact split_two (by omega) hf hs (use G hG) (use J hJ) hne

end PosSplit

end
