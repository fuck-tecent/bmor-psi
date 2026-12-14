import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CompletePrincipal
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

open Finset
namespace SignedArcs

theorem finite_cutoff_tsum_difference (A : ℕ → ℂ) (hs : Summable A)
    {Q N : ℕ} (hQN : Q≤N) :
    (∑ q∈Finset.Ioc Q N,A q) -
      (∑' j : ℕ,A (j+Q+1)) = -(∑' j : ℕ,A (j+N+1)) := by
  have hsub : range (Q+1) ⊆ range (N+1) := Finset.range_subset_range.mpr (by omega)
  have he : range (N+1) \ range (Q+1) = Ioc Q N := by
    ext q
    simp only [mem_sdiff,mem_range,mem_Ioc]
    omega
  have h := Finset.sum_sdiff (f:=A) hsub
  rw [he] at h
  have h1 := hs.sum_add_tsum_nat_add (Q+1)
  have h2 := hs.sum_add_tsum_nat_add (N+1)
  simp only [← Nat.add_assoc] at h1 h2
  linear_combination h + h2 - h1

theorem cutoff_tsum_completion_bound (A : ℕ → ℂ)
    (hs : Summable (fun q => ‖A q‖)) {Q N : ℕ} (hQN : Q≤N) {H : ℝ}
    (hH : (∑' j : ℕ, ‖A (j+N+1)‖)≤H) :
    ‖(∑ q∈Ioc Q N,A q)-(∑' j : ℕ,A (j+Q+1))‖≤H := by
  rw [finite_cutoff_tsum_difference A hs.of_norm hQN,norm_neg]
  have hi : Function.Injective (fun j : ℕ => j+N+1) := by
    intro a b h; change a+N+1=b+N+1 at h; omega
  exact (norm_tsum_le_tsum_norm (hs.comp_injective hi)).trans hH

end SignedArcs

namespace SignedArcs

theorem finite_tail_norm_le_tsum (A : ℕ → ℂ) (S : Finset ℕ) (P : ℕ)
    (hs : Summable (fun q => ‖A q‖)) :
    (∑ q∈S.filter (P<·), ‖A q‖) ≤ ∑' j : ℕ, ‖A (j+P+1)‖ := by
  let B : ℕ → ℝ := fun q => if P<q then ‖A q‖ else 0
  have hp : ∀ q, 0≤B q := by intro q; unfold B; split <;> positivity
  have hsum : Summable B := hs.of_nonneg_of_le hp (fun q => by
    unfold B; split; exact le_rfl; exact norm_nonneg _)
  have ht := hsum.sum_add_tsum_nat_add (P+1)
  have hz : (∑ i∈range (P+1),B i)=0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    simp [B,show ¬ (P < i) from by omega]
  rw [hz,zero_add] at ht
  rw [sum_filter]
  change (∑ q∈S,B q)≤_
  apply (hsum.sum_le_tsum S (fun q _ => hp q)).trans_eq
  rw [← ht]
  apply tsum_congr
  intro j
  have h : P<j+(P+1) := by omega
  simp [B,h,Nat.add_assoc]

end SignedArcs
