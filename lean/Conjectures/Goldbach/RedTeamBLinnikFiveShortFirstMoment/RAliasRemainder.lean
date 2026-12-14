import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAliasNodes
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitControl

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
BlueLinnikSubpowerTripleVariance.AliasRemainder (Apache-2.0).
The unit average uses the Ramanujan sum evaluation of yanze6767’s
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8.
-/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

private theorem alias_twist {q v a : ℕ} (hs : Squarefree (q*v)) (ha : a.Coprime q) :
    (∑ r ∈ openNumerators (q*v), phase ((r:ℝ)*((a:ℝ)/q))) =
      (ArithmeticFunction.moebius q:ℂ) * (v.totient:ℂ) := by
  obtain ⟨hc,hq,hv⟩ := Nat.squarefree_mul_iff.mp hs
  have hq0 := Nat.pos_of_ne_zero hq.ne_zero
  have hv0 := Nat.pos_of_ne_zero hv.ne_zero
  have ht : (∑ r ∈ openNumerators (q*v), phase ((r:ℝ)*((a:ℝ)/q))) =
      reducedTwist (q*v) ((a*v:ℕ):ℤ) := by
    unfold reducedTwist
    refine sum_congr rfl fun r _ => ?_
    have he : ((r:ℝ)*((a:ℝ)/q)) = (((a*v:ℕ):ℤ):ℝ)*((r:ℝ)/(q*v:ℕ)) := by
      push_cast
      field_simp
    rw [he]
    rfl
  rw [ht, reducedTwist_squarefree hs, Int.natAbs_natCast,
    Nat.primeFactors_mul hq.ne_zero hv.ne_zero, prod_union hc.disjoint_primeFactors]
  congr 1
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hq,
      ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq.ne_zero).mpr hq,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Int.cast_pow, Int.cast_neg,
      Int.cast_one, ← prod_const]
    refine prod_congr rfl fun p hp => ?_
    have hnd : ¬p ∣ a*v := by
      intro hp'
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,
        hp',Nat.dvd_of_mem_primeFactors hp⟩ (ha.mul_left hc.symm)
    rw [ite_eq_right hnd, zero_sub]
  · have he := Nat.totient_mul_prod_primeFactors v
    rw [Nat.prod_primeFactors_of_squarefree hv, mul_comm] at he
    rw [Nat.eq_of_mul_eq_mul_left hv0 he, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [ite_eq_left ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left v a)),
      Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem kernelCoeff_mean {Q q a : ℕ} (hs : Squarefree Q) (hq : q ∣ Q)
    (ha : a ∈ openNumerators q) :
    (∑ r ∈ openNumerators Q, kernelCoeff q a r) / (Q.totient:ℂ) = 1 / (q.totient:ℂ)^2 := by
  obtain ⟨v,rfl⟩ := hq
  obtain ⟨hc,hq,hv⟩ := Nat.squarefree_mul_iff.mp hs
  have hv0 : (v.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  have hμ : (ArithmeticFunction.moebius q:ℂ)^2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
  unfold kernelCoeff
  rw [← mul_sum, alias_twist hs (mem_filter.mp ha).2, Nat.totient_mul hc, Nat.cast_mul,
    div_mul_eq_mul_div, ← mul_assoc, ← sq, hμ, one_mul, div_div, ← mul_assoc, ← sq]
  simpa only [one_mul] using mul_div_mul_right (1:ℂ) ((q.totient:ℂ)^2) hv0

theorem aliasD_mean_eq {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) (j : ℕ) :
    (∑ r ∈ openNumerators Q, aliasD Q d j r) / (Q.totient:ℝ) =
      ∑ q ∈ Q.divisors, tailMoment q j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, aliasD_eq ho hs h2]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm, sum_div, tailMoment, AliasPack.prim, sum_div, Complex.ofReal_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_mul, mul_div_right_comm, kernelCoeff_mean hs (Nat.dvd_of_mem_divisors hq) ha,
    Complex.ofReal_div, one_div, inv_mul_eq_div]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]

theorem aliasD_mean_of_first
    (hfirst : ∀ S : Finset ℕ, (∀ q ∈ S, Odd q ∧ Squarefree q) →
      (∑ q ∈ S, tailMoment q 1) ≤ 1.27915)
    {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (∑ r ∈ openNumerators Q, aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606 := by
  let S := Q.divisors ∪ oddSquarefreeDenominators 16383
  have hS (q : ℕ) (hq : q ∈ S) : Odd q ∧ Squarefree q := by
    rcases mem_union.mp hq with h|h
    · have hd := Nat.dvd_of_mem_divisors h
      exact ⟨Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr ho).of_dvd_right hd),
        hs.squarefree_of_dvd hd⟩
    exact (mem_filter.mp h).2.symm
  have hgap : 0.26309 ≤ ∑ q ∈ S, (tailMoment q 1 - tailMoment q 3) := by
    simp only [tailMoment, ← sub_div]
    exact AliasPack.head_saving.trans (sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun q _ _ => div_nonneg (AliasPack.prim_gap_nonneg q) (sq_nonneg _)))
  rw [sum_sub_distrib] at hgap
  rw [aliasD_mean_eq ho hs h2]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show Q.divisors ⊆ S from subset_union_left)
    (fun q _ _ => tailMoment_nonneg q 3)) ?_
  linarith only [hgap, hfirst S hS]

theorem baseWeight_mean {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    (𝔼 r : ZMod Q, baseWeight Q r * f r.val) =
      (∑ r ∈ openNumerators Q, f r) / (Q.totient:ℝ) := by
  have he : (Q:ℝ) / (Q.totient:ℝ) * (∑ r ∈ openNumerators Q, f r) =
      ∑ r : ZMod Q, baseWeight Q r * f r.val := by
    rw [mul_sum, openNumerators, sum_filter]
    refine sum_bij (fun r _ => (r:ZMod Q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro r hr s hs heq
      have h := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hr),
        Nat.mod_eq_of_lt (mem_range.mp hs)] using h
    · intro r _
      exact ⟨r.val, mem_range.mpr r.val_lt, ZMod.natCast_zmod_val r⟩
    · intro r hr
      simp only [baseWeight, ZMod.isUnit_iff_coprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (mem_range.mp hr)]
      split <;> simp
  rw [Fintype.expect_eq_sum_div_card, ← he, ZMod.card, div_mul_eq_mul_div, div_right_comm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q))]

end GBLin.Alias
