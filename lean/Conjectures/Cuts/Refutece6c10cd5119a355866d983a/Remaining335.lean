import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SStep672
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.High
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Patterns

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672
open Step672 Finset

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem all_high {k q : ℕ} (hk : 4 ≤ k) (hq : 53 ≤ q) :
    NoPower k q := by
  rcases le_or_gt k 34 with h|h
  · intro a d ha hd hc y; exact high_power ha hd hc hk h hq y
  · exact prime_range (by omega) (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def exponents : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def remaining : Finset (ℕ × ℕ) :=
  ((Icc 5 109) ×ˢ {2}) ∪ ((Icc 4 38) ×ˢ {3}) ∪ ((Icc 4 34) ×ˢ exponents)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem remaining_size : remaining.card = 543 := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
lemma classification (q : ℕ) (p : q.Prime) (h : q < 53) :
    q = 2 ∨ q = 3 ∨ q ∈ exponents := by
  have e : ∀ i : Fin 53, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val ∈ exponents :=
    by decide +kernel
  exact e ⟨q,h⟩ p

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
def Residual : Prop := ∀ z ∈ remaining, NoPower z.1 z.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem prime_or_small (k q : ℕ) (hk : 4 ≤ k) (p : q.Prime) :
    (k,q) ∈ remaining ∨ NoPower k q := by
  by_cases hq : 53 ≤ q
  · exact .inr (all_high hk hq)
  rcases classification q p (by omega) with eq|eq|e
  · subst q
    by_cases l : 110 ≤ k
    · exact .inr (prime_range (by omega) (by omega) (by omega))
    by_cases m : k = 4
    · subst k
      right
      intro a d ha hd _ y
      exact four_square ha hd y
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inl (.inl ⟨by omega,trivial⟩)
  · subst q
    by_cases l : 39 ≤ k
    · exact .inr (prime_range (by omega) (by omega) (by omega))
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inl (.inr ⟨by omega,trivial⟩)
  · have q5 : 5 ≤ q := by simp [exponents] at e; omega
    by_cases l : 35 ≤ k
    · exact .inr (prime_range l (by omega) (by omega))
    left
    simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton]
    exact .inr ⟨by omega,e⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem from_remaining (hr : Residual) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply of_dvd hd
  exact (prime_or_small k q hk hp).elim (hr (k,q)) id

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem finset_of_remaining (hr : Residual) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (from_remaining hr hk hl).toFinset,fun _ => trivial⟩

end Next672

end

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem uniform_medium {k q : ℕ} (hk : 4 ≤ k) (hq : AP.needed (k-1) ≤ q) :
    NoPower k q := by
  rcases le_or_gt k 34 with h|h
  · intro a d ha hd hc y; exact medium_power ha hd hc hk h hq y
  · unfold AP.needed at hq
    split_ifs at hq <;> exact Step672.prime_range (by omega) (by omega) (by omega)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem from_37 {k q : ℕ} (hk : 4 ≤ k) (hq : 37 ≤ q) : NoPower k q :=
  uniform_medium hk (by unfold AP.needed;split_ifs <;> omega)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem from_23 {k q : ℕ} (hk : 10 ≤ k) (hq : 23 ≤ q) : NoPower k q :=
  uniform_medium (by omega) (by unfold AP.needed;split_ifs <;> omega)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def shortList : Finset (ℕ × ℕ) :=
  remaining.filter fun p => p.2 < AP.needed (p.1-1)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem shortList_size : shortList.card = 335 := by decide +kernel

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Remaining335 : Prop := ∀ z ∈ shortList, NoPower z.1 z.2

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem all_of_335 (hr : Remaining335) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  apply from_remaining _ hk hl
  intro z hz
  rcases lt_or_ge z.2 (AP.needed (z.1-1)) with m|m
  · exact hr z (mem_filter.mpr ⟨hz,m⟩)
  · have four : 4 ≤ z.1 := by
      simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton] at hz
      omega
    exact uniform_medium four m

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem finset_of_335 (hr : Remaining335) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (all_of_335 hr hk hl).toFinset,fun _ => trivial⟩

end Next672

end
