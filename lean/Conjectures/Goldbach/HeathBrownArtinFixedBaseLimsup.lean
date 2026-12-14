import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.Transfer
import Main

/-!
## A fixed base along an unbounded sequence of powers of two

We apply a three-base sieve directly on the progression 53 modulo 120.
The supporting modules include our dyadic sieve argument to keep
this proof independent of any other pending submissions.
By retaining the dyadic cutoffs we keep twice the constant available
for general cutoffs. The chosen base is independent of the cutoff.
-/
noncomputable section
namespace FixedArtin
open Finset Filter
open scoped Classical

def classCount (a X : ℕ) : ℝ :=
  ((Icc 2 X).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
     orderOf (a : ZMod p) = p - 1)).card

private theorem goodPrimes_le (X : ℕ) :
    ((goodPrimes X).card : ℝ) ≤ classCount 2 X + classCount 3 X + classCount 5 X := by
  let T (a : ℕ) := (Icc 2 X).filter (fun p => p.Prime ∧ p % 120 = 53 ∧
     orderOf (a : ZMod p) = p - 1)
  have hs : goodPrimes X ⊆ T 2 ∪ T 3 ∪ T 5 := by
    intro p hp
    obtain ⟨hi,hp,hc,h⟩ := mem_filter.mp hp
    rcases h with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hp,hc,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hp,hc,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp,hc,h⟩)
  have hh : (goodPrimes X).card ≤ (T 2).card + (T 3).card + (T 5).card :=
    (card_le_card hs).trans <| (card_union_le _ _).trans <|
      Nat.add_le_add_right (card_union_le _ _) _
  unfold classCount
  exact_mod_cast hh

theorem one_fixed_base :
    ∃ a : ℕ, (a = 2 ∨ a = 3 ∨ a = 5) ∧
      ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
        (1/525:ℝ) * mass (2^k) ≤ classCount a (2^k) := by
  by_contra hno
  push Not at hno
  obtain ⟨B₂,h₂⟩ := hno 2 (Or.inl rfl)
  obtain ⟨B₃,h₃⟩ := hno 3 (Or.inr (Or.inl rfl))
  obtain ⟨B₅,h₅⟩ := hno 5 (Or.inr (Or.inr rfl))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (dyadic_count LFunction_eq_zero_re)
  let k := max K (max B₂ (max B₃ B₅))
  have hkk : K ≤ k := by unfold k; omega
  have hlo := (hK k hkk).trans (goodPrimes_le _)
  have hi := add_lt_add (add_lt_add (h₂ k (by unfold k; omega))
    (h₃ k (by unfold k; omega))) (h₅ k (by unfold k; omega))
  linarith only [hlo,hi]

end FixedArtin

open FixedArtin Finset

theorem Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup : (by
  classical
  exact
    ∃ a : ℕ, (a=2 ∨ a=3 ∨ a=5) ∧ ∃ c : ℝ, 0<c ∧
        ∀ B : ℕ, ∃ X : ℕ, max 3 B ≤ X ∧
          c*(X : ℝ)/(Real.log (X : ℝ))^2 ≤
            ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ orderOf (a : ZMod p)=p-1)).card) := by
  obtain ⟨a,ha,h⟩ := one_fixed_base
  refine ⟨a,ha,1/525,by norm_num,?_⟩
  intro B
  obtain ⟨k,hk,hp⟩ := h (max 3 B)
  have hsub : classCount a (2^k) ≤
      (((Icc 2 (2^k)).filter (fun p => p.Prime ∧ orderOf (a : ZMod p) = p - 1)).card:ℝ) := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro p hp
    obtain ⟨hi,hp,_,hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hi,hp,hh⟩
  refine ⟨2^k,hk.trans (Nat.lt_two_pow_self (n := k)).le,?_⟩
  rw [mul_div_assoc]
  exact hp.trans hsub
