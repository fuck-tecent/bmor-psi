import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Remaining335
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TinyUpper
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.MediumPrime
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierSquare

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem any_from_23 {k q : ℕ} (hk : 4 ≤ k) (hq : 23 ≤ q) : NoPower k q := by
  rcases le_or_gt 10 k with h|h
  · exact from_23 h hq
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  rcases le_or_gt P.n 4 with s|s
  · exact P.tiny_lower hq s hp
  · exact P.tiny_upper hq (by omega) (by dsimp [P];omega) hp

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def pairs326 : Finset (ℕ × ℕ) := remaining.filter fun p => p.2 < 23

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem pairs326_size : pairs326.card = 326 := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def Remaining326 : Prop := ∀ z ∈ pairs326, NoPower z.1 z.2

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem ranges326 : pairs326 =
    ((Icc 5 109) ×ˢ {2}) ∪ ((Icc 4 38) ×ˢ {3}) ∪ ((Icc 4 34) ×ˢ {5,7,11,13,17,19}) := by
  ext z
  simp only [pairs326,mem_filter,remaining,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton,exponents]
  omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem all_of_326 (hr : Remaining326) {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    NoPower k l := by
  apply from_remaining _ hk hl
  intro z hz
  rcases lt_or_ge z.2 23 with m|m
  · exact hr z (mem_filter.mpr ⟨hz,m⟩)
  · have four : 4 ≤ z.1 := by
      simp only [remaining,mem_union,mem_product,mem_Icc,mem_singleton] at hz
      omega
    exact any_from_23 four m

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem finset_of_326 (hr : Remaining326) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  ⟨fun _ _ _ hl hk => (all_of_326 hr hk hl).toFinset,fun _ => trivial⟩
end Next672

end

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem small_complete {k q : ℕ} (hk : k=4 ∨ k=5)
    (hp : q.Prime) (h : k=4 → q≠3) : NoPower k q := by
  rcases lt_or_ge q 23 with l|l
  · have cases : q=2 ∨ q=3 ∨ Listed q := by
      have f : ∀ j : Fin 23, j.val.Prime →
          j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 ∨ j.val=17 ∨ j.val=19 :=
        by decide +kernel
      exact f ⟨q,l⟩ hp
    rcases cases with rfl|rfl|z
    · rcases hk with rfl|rfl
      · intro a d ha hd _ y
        exact four_square ha hd y
      · exact five_small (.inl rfl)
    · have : k=5 := by omega
      rw [this]
      exact five_small (.inr rfl)
    · exact small_listed hk z
  · exact any_from_23 (by omega) l

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem five_complete {l : ℕ} (hl : 2≤l) : NoPower 5 l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  exact Step672.of_dvd hd (small_complete (.inr rfl) hp (by omega))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem four_complete (barrier : Sextic) {l : ℕ} (hl : 2≤l) : NoPower 4 l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd hd
  by_cases h : q=3
  · rw [h]; exact four_of_sextic barrier
  · exact small_complete (.inl rfl) hp (fun _ => h)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
def pairs312 : Finset (ℕ × ℕ) :=
  pairs326.filter fun z => 6≤z.1 ∨ z=(4,3)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem pairs312_size : pairs312.card=312 := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem ranges312 : pairs312 =
    ((Icc 6 109) ×ˢ {2}) ∪ (((Icc 6 38) ∪ {4}) ×ˢ {3}) ∪
    ((Icc 6 34) ×ˢ {5,7,11,13,17,19}) := by
  ext z
  simp only [pairs312,mem_filter,ranges326,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton,Prod.ext_iff]
  omega

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
def Remaining312 := ∀ z ∈ pairs312, NoPower z.1 z.2

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem reduction312 (hr : Remaining312) : Remaining326 := by
  intro z hz
  by_cases h : 6≤z.1 ∨ z=(4,3)
  · exact hr z (mem_filter.mpr ⟨hz,h⟩)
  simp only [ranges326,mem_union,mem_product,mem_Icc,mem_insert,mem_singleton] at hz
  have pr : z.2.Prime := by
    have v : z.2=2 ∨ z.2=3 ∨ Listed z.2 := by unfold Listed;omega
    rcases v with e|e|(e|e|e|e|e|e) <;> rw [e] <;> decide
  apply small_complete (by omega) pr
  intro e f
  exact h (.inr (Prod.ext e f))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 100000 in
theorem finset_of_312 (hr : Remaining312) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_326 (reduction312 hr)
end Next672

end

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
def InTier (k q : ℕ) : Prop :=
    (q=2 ∧ 86≤k) ∨ (q=3 ∧ 30≤k) ∨ (5≤q ∧ 17≤k) ∨ (7≤q ∧ 15≤k) ∨
    (11≤q ∧ 14≤k) ∨ (13≤q ∧ 13≤k)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
instance (k q : ℕ) : Decidable (InTier k q) := by unfold InTier;infer_instance

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem new_range {k q : ℕ} (hk : InTier k q) : NoPower k q := by
  unfold InTier at hk
  by_cases lg : (q=2 ∧ 110≤k) ∨ (q=3 ∧ 39≤k) ∨ (5≤q ∧ 35≤k)
  · exact Step672.prime_range (by omega) (by omega) (by omega)
  intro a d ha hd hc y e
  let P : AP := ⟨a,d,k-1,ha,hd,by omega,hc⟩
  have hp : P.IsPower q :=
    ⟨y,by simpa [AP.total,AP.term,P,Nat.sub_add_cancel (show 1 ≤ k by omega)] using e⟩
  by_cases q2 : q=2
  · subst q
    exact P.tier_square hp (by dsimp [P];omega) (by dsimp [P];omega)
  exact P.tier_odd hp (by dsimp [P];omega) (by dsimp [P];omega)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem above_85 {k l : ℕ} (hk : 86≤k) (hl : 2≤l) : NoPower k l := by
  obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  have q4 : q ≠ 4 := by rintro rfl;revert hp;decide
  exact Step672.of_dvd hd (new_range (by unfold InTier;have := hp.two_le;omega))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
def pairs154 : Finset (ℕ × ℕ) :=
  pairs312.filter fun z => ¬InTier z.1 z.2

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem pairs154_size : pairs154.card=154 := by decide +kernel
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem ranges154 : pairs154 =
    (Icc 6 85 ×ˢ {2}) ∪ ((Icc 6 29 ∪ {4}) ×ˢ {3}) ∪ (Icc 6 16 ×ˢ {5}) ∪
    (Icc 6 14 ×ˢ {7}) ∪ (Icc 6 13 ×ˢ {11}) ∪ (Icc 6 12 ×ˢ {13,17,19}) := by
  ext ⟨k,q⟩
  simp only [pairs154,mem_filter,InTier,ranges312,mem_union,mem_product,mem_Icc,
    mem_insert,mem_singleton]
  by_cases h : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
  · simp only [not_or] at h
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
def Remaining154 := ∀ z ∈ pairs154, NoPower z.1 z.2

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem reduction154 (hr : Remaining154) : Remaining312 := by
  intro z hz
  by_cases h : InTier z.1 z.2
  · exact new_range h
  · exact hr z (mem_filter.mpr ⟨hz,h⟩)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 100000 in
theorem finset_of_154 (hr : Remaining154) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_312 (reduction154 hr)
end Next672

end
