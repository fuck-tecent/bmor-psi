import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Order.Antichain
import Mathlib.Tactic.NormNum

/-
Erdos Problem 776 (Threshold for r-fold antichains with n-3 distinct set sizes)
Adapted from lefttosolve2/open-math-agents (commit 7971efbe87a31156644158706d42d8b286ac02ff,
file proofs/erdos-776.lean), Copyright 2026 The Left to Solve Contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Split into modular files and adapted for v4.36.0 and Conjectures.Erdos.P776.
-/

/-!
# Generic finite antichain infrastructure

The extremal problem uses finite families of finite sets on several different
ground-set types.  These definitions are intentionally independent of `Fin n`
so that constructions can add named points using sum types and transport the
result to a numerical ground set only at the end.
-/


theorem Erdos776.decreasingInduction' {P : ℕ → Prop} {m n : ℕ}
    (h : ∀ k < n, m ≤ k → P (k + 1) → P k) (hmn : m ≤ n) (hn : P n) : P m := by
  have aux : ∀ d k, m ≤ k → k + d = n → P k := by
    intro d
    induction d with
    | zero =>
      intro k _ hk
      have hkn : k = n := by omega
      subst hkn
      exact hn
    | succ d ih =>
      intro k hmk hkd
      exact h k (by omega) hmk (ih (k + 1) (by omega) (by omega))
  exact aux (n - m) m le_rfl (by omega)

namespace Erdos776.Antichain

open Finset

/-- A finite family of finite subsets of `α`. -/
abbrev Family (α : Type*) := Finset (Finset α)

/-- The Sperner/antichain property under set inclusion. -/
def IsSperner {α : Type*} (F : Family α) : Prop :=
  IsAntichain (· ⊆ ·) (F : Set (Finset α))

/-- The members of `F` on level `i`. -/
def level {α : Type*} [DecidableEq α] (F : Family α) (i : ℕ) : Family α :=
  F.filter fun s => s.card = i

@[simp] theorem mem_level {α : Type*} [DecidableEq α]
    {F : Family α} {i : ℕ} {s : Finset α} :
    s ∈ level F i ↔ s ∈ F ∧ s.card = i := by
  simp [level]

theorem level_mono {α : Type*} [DecidableEq α]
    {F G : Family α} (hFG : F ⊆ G) (i : ℕ) :
    level F i ⊆ level G i := by
  intro s hs
  exact mem_level.mpr ⟨hFG (mem_level.mp hs).1, (mem_level.mp hs).2⟩

/-- `F` contains at least `r` members on level `i`. -/
def HasMultiplicityAt {α : Type*} [DecidableEq α]
    (F : Family α) (r i : ℕ) : Prop :=
  r ≤ (level F i).card

/-- `F` contains at least `r` members on every level from `lo` through `hi`. -/
def HasMultiplicities {α : Type*} [DecidableEq α]
    (F : Family α) (r lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → HasMultiplicityAt F r i

/-- A set which contains no member of `F`. -/
def FreeFor {α : Type*} (F : Family α) (d : Finset α) : Prop :=
  ∀ c ∈ F, ¬ c ⊆ d

/-- Every member of `D` is free for `F`. -/
def IsFreeFamily {α : Type*} (F D : Family α) : Prop :=
  ∀ d ∈ D, FreeFor F d

/-- Map every set in a family along an embedding of ground sets. -/
def mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (F : Family α) : Family β :=
  F.map (Finset.mapEmbedding e).toEmbedding

@[simp] theorem mem_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ↪ β} {F : Family α} {t : Finset β} :
    t ∈ mapFamily e F ↔ ∃ s ∈ F, s.map e = t := by
  simp only [mapFamily, mem_map]
  constructor
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, (Finset.mapEmbedding_apply (f := e) (s := s)).symm.trans hst⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, (Finset.mapEmbedding_apply (f := e) (s := s)).trans hst⟩

@[simp] theorem card_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (F : Family α) :
    (mapFamily e F).card = F.card := by
  simp [mapFamily]

theorem level_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (F : Family α) (i : ℕ) :
    level (mapFamily e F) i = mapFamily e (level F i) := by
  ext t
  constructor
  · intro ht
    obtain ⟨htF, htcard⟩ := mem_level.mp ht
    obtain ⟨s, hs, hst⟩ := mem_mapFamily.mp htF
    subst t
    apply mem_mapFamily.mpr
    exact ⟨s, mem_level.mpr ⟨hs, by simpa using htcard⟩, rfl⟩
  · intro ht
    obtain ⟨s, hs, hst⟩ := mem_mapFamily.mp ht
    subst t
    apply mem_level.mpr
    exact ⟨mem_mapFamily.mpr ⟨s, (mem_level.mp hs).1, rfl⟩,
      by simpa using (mem_level.mp hs).2⟩

@[simp] theorem card_level_mapFamily
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (F : Family α) (i : ℕ) :
    (level (mapFamily e F) i).card = (level F i).card := by
  rw [level_mapFamily, card_mapFamily]

theorem isSperner_mapFamily
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ↪ β} {F : Family α} (hF : IsSperner F) :
    IsSperner (mapFamily e F) := by
  intro s hs t ht hst hsub
  obtain ⟨u, hu, rfl⟩ := mem_mapFamily.mp hs
  obtain ⟨v, hv, rfl⟩ := mem_mapFamily.mp ht
  have huv : u ⊆ v := Finset.map_subset_map.mp hsub
  have huv_eq : u = v := hF.eq hu hv huv
  apply hst
  rw [huv_eq]

theorem freeFor_map
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {e : α ↪ β} {F : Family α} {d : Finset α}
    (hd : FreeFor F d) :
    FreeFor (mapFamily e F) (d.map e) := by
  intro t ht htd
  obtain ⟨s, hs, rfl⟩ := mem_mapFamily.mp ht
  exact hd s hs (Finset.map_subset_map.mp htd)

end Erdos776.Antichain


/-!
# Numerical binomial cascades

This file defines the numerical objects used in the cascade formulation of
Kruskal--Katona.  The colex/set-family semantics are added in
`CascadeFamily.lean`; keeping the arithmetic representation separate makes it
possible to test the indexing conventions before introducing finite sets.
-/

namespace Erdos776.KruskalKatona

/--
The value of digits `aₖ, aₖ₋₁, ...` placed at consecutive lower indices
`k, k-1, ...`.
-/
def cascadeValue : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, a :: digits => a.choose k + cascadeValue (k - 1) digits

@[simp] theorem cascadeValue_nil (k : ℕ) : cascadeValue k [] = 0 := rfl

@[simp] theorem cascadeValue_cons (k a : ℕ) (digits : List ℕ) :
    cascadeValue k (a :: digits) = a.choose k + cascadeValue (k - 1) digits := rfl

theorem cascadeValue_append (k : ℕ) (xs ys : List ℕ) :
    cascadeValue k (xs ++ ys) =
      cascadeValue k xs + cascadeValue (k - xs.length) ys := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
      simp only [List.cons_append, cascadeValue_cons, List.length_cons]
      rw [ih]
      rw [show k - (xs.length + 1) = k - 1 - xs.length by omega]
      omega

/-- The value obtained by lowering every lower binomial index by one. -/
def cascadeShadowValue (k : ℕ) (digits : List ℕ) : ℕ :=
  cascadeValue (k - 1) digits

@[simp] theorem cascadeShadowValue_nil (k : ℕ) :
    cascadeShadowValue k [] = 0 := rfl

@[simp] theorem cascadeShadowValue_cons (k a : ℕ) (digits : List ℕ) :
    cascadeShadowValue k (a :: digits) =
      a.choose (k - 1) + cascadeValue (k - 2) digits := by
  simp only [cascadeShadowValue, cascadeValue_cons]
  rw [show k - 1 - 1 = k - 2 by omega]

theorem cascadeShadowValue_append (k : ℕ) (xs ys : List ℕ) :
    cascadeShadowValue k (xs ++ ys) =
      cascadeShadowValue k xs +
        cascadeValue (k - 1 - xs.length) ys := by
  unfold cascadeShadowValue
  rw [cascadeValue_append]

/--
`digits` is a canonical `k`-cascade: every digit is at least its lower index,
the lower indices are consecutive and positive, and the upper digits strictly
decrease.  Consecutive lower indices are built into the recursion.
-/
def IsCanonical : ℕ → List ℕ → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | k + 1, a :: digits =>
      k + 1 ≤ a ∧ (∀ b ∈ digits, b < a) ∧ IsCanonical k digits

@[simp] theorem isCanonical_nil (k : ℕ) : IsCanonical k [] := by
  cases k <;> trivial

@[simp] theorem isCanonical_zero_cons (a : ℕ) (digits : List ℕ) :
    ¬ IsCanonical 0 (a :: digits) := by simp [IsCanonical]

@[simp] theorem isCanonical_succ_cons (k a : ℕ) (digits : List ℕ) :
    IsCanonical (k + 1) (a :: digits) ↔
      k + 1 ≤ a ∧ (∀ b ∈ digits, b < a) ∧ IsCanonical k digits := by
  rfl

theorem isCanonical_cons_of_pos {k a : ℕ} {digits : List ℕ} (hk : 0 < k) :
    IsCanonical k (a :: digits) ↔
      k ≤ a ∧ (∀ b ∈ digits, b < a) ∧ IsCanonical (k - 1) digits := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem IsCanonical.length_le {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) : digits.length ≤ k := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          simp only [isCanonical_succ_cons] at h
          simp only [List.length_cons, Nat.add_le_add_iff_right]
          exact ih h.2.2

theorem IsCanonical.head_le {k a : ℕ} {digits : List ℕ}
    (h : IsCanonical k (a :: digits)) : k ≤ a := by
  cases k with
  | zero => simp at h
  | succ k => exact h.1

theorem isCanonical_singleton {k a : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    IsCanonical k [a] := by
  cases k with
  | zero => omega
  | succ k => simp [IsCanonical, hka]

theorem IsCanonical.tail {k a : ℕ} {digits : List ℕ}
    (h : IsCanonical k (a :: digits)) : IsCanonical (k - 1) digits := by
  cases k with
  | zero => simp at h
  | succ k => exact h.2.2

theorem IsCanonical.tail_lt_head {k a : ℕ} {digits : List ℕ}
    (h : IsCanonical k (a :: digits)) {b : ℕ} (hb : b ∈ digits) : b < a := by
  cases k with
  | zero => simp at h
  | succ k => exact h.2.1 b hb

theorem IsCanonical.all_lt_of_head {k b : ℕ} {digits : List ℕ}
    (h : IsCanonical k (b :: digits)) {n : ℕ}
    (hb : b < n) : ∀ a ∈ b :: digits, a < n := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hb
  · exact (h.tail_lt_head ha).trans hb

/-- Lowering every occupied cascade position preserves canonicity. -/
theorem IsCanonical.lowerIndex
    {k k' : ℕ} {digits : List ℕ} (h : IsCanonical k digits)
    (hkk : k' ≤ k) (hlen : digits.length ≤ k') :
    IsCanonical k' digits := by
  induction digits generalizing k k' with
  | nil => simp
  | cons a digits ih =>
      cases k' with
      | zero => simp at hlen
      | succ k' =>
          cases k with
          | zero => simp at h
          | succ k =>
              simp only [isCanonical_succ_cons] at h ⊢
              refine ⟨hkk.trans h.1, h.2.1, ?_⟩
              apply ih h.2.2 (by omega)
              simpa using hlen

/-- Concatenate two canonical cascades whose digits are separated. -/
theorem isCanonical_append
    {k : ℕ} {xs ys : List ℕ}
    (hxs : IsCanonical k xs)
    (hys : IsCanonical (k - xs.length) ys)
    (hcross : ∀ a ∈ xs, ∀ b ∈ ys, b < a) :
    IsCanonical k (xs ++ ys) := by
  induction xs generalizing k with
  | nil => simpa using hys
  | cons a xs ih =>
      cases k with
      | zero => simp at hxs
      | succ k =>
          simp only [List.cons_append, isCanonical_succ_cons] at hxs ⊢
          refine ⟨hxs.1, ?_, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb | hb
            · exact hxs.2.1 b hb
            · exact hcross a List.mem_cons_self b hb
          · apply ih hxs.2.2
              (by simpa [List.length_cons] using hys)
            intro c hc b hb
            exact hcross c (List.mem_cons_of_mem a hc) b hb

/-! ### Diagonal (unary) runs -/

/-- `a, a-1, ...` with the requested number of terms. -/
def diagonalDigits : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, len + 1 => a :: diagonalDigits (a - 1) len

@[simp] theorem diagonalDigits_zero (a : ℕ) : diagonalDigits a 0 = [] := rfl

@[simp] theorem diagonalDigits_succ (a len : ℕ) :
    diagonalDigits a (len + 1) = a :: diagonalDigits (a - 1) len := rfl

theorem mem_diagonalDigits_le {a len d : ℕ}
    (hd : d ∈ diagonalDigits a len) : d ≤ a := by
  induction len generalizing a with
  | zero => simp at hd
  | succ len ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_rfl
      · exact (ih hd).trans (Nat.sub_le a 1)

theorem isCanonical_diagonalDigits {a len : ℕ} (hlen : len ≤ a) :
    IsCanonical a (diagonalDigits a len) := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
      cases a with
      | zero => omega
      | succ a =>
          simp only [diagonalDigits_succ, Nat.add_sub_cancel,
            isCanonical_succ_cons]
          refine ⟨le_rfl, ?_, ih (by omega)⟩
          intro d hd
          exact lt_of_le_of_lt (mem_diagonalDigits_le hd) (Nat.lt_succ_self a)

theorem cascadeValue_diagonalDigits {a len : ℕ} (hlen : len ≤ a) :
    cascadeValue a (diagonalDigits a len) = len := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
      cases a with
      | zero => omega
      | succ a =>
          have hi := ih (a := a) (by omega)
          simp only [diagonalDigits_succ, cascadeValue_cons, Nat.add_sub_cancel,
            Nat.choose_self]
          rw [hi]
          omega

/-- The lowered value of the full diagonal run is `1 + ... + a`. -/
theorem cascadeShadowValue_diagonalDigits_full (a : ℕ) :
    cascadeShadowValue a (diagonalDigits a a) = (a + 1).choose 2 := by
  induction a with
  | zero => simp [cascadeShadowValue]
  | succ a ih =>
      simp only [diagonalDigits_succ, cascadeShadowValue_cons,
        Nat.add_sub_cancel, show a + 1 - 2 = a - 1 by omega]
      rw [show cascadeValue (a - 1) (diagonalDigits a a) =
          cascadeShadowValue a (diagonalDigits a a) by rfl, ih]
      have hp : (a + 1 + 1).choose 2 = a + 1 + (a + 1).choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ (a + 1) 1
      rw [hp]
      simp

/-- The lowered value of an arbitrary initial diagonal run. -/
theorem cascadeShadowValue_diagonalDigits {a len : ℕ} (hlen : len ≤ a) :
    cascadeShadowValue a (diagonalDigits a len) =
      (a + 1).choose 2 - (a + 1 - len).choose 2 := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
      cases a with
      | zero => omega
      | succ a =>
          have hlen' : len ≤ a := by omega
          have hi := ih (a := a) hlen'
          simp only [diagonalDigits_succ, cascadeShadowValue_cons,
            Nat.add_sub_cancel, show a + 1 - 2 = a - 1 by omega]
          rw [show cascadeValue (a - 1) (diagonalDigits a len) =
              cascadeShadowValue a (diagonalDigits a len) by rfl,
            hi]
          have hp : (a + 2).choose 2 = a + 1 + (a + 1).choose 2 := by
            simpa [Nat.choose_one_right] using Nat.choose_succ_succ (a + 1) 1
          rw [show (a + 1).choose a = a + 1 by
              exact Nat.choose_succ_self_right a,
            hp]
          have hidx : a + 1 + 1 - (len + 1) = a + 1 - len := by omega
          rw [hidx]
          have hchoose : (a + 1 - len).choose 2 ≤ (a + 1).choose 2 :=
            Nat.choose_le_choose 2 (Nat.sub_le (a + 1) len)
          omega

/-- The lowered value of the diagonal run ending at digit `2`. -/
theorem cascadeShadowValue_diagonalDigits_drop_one (a : ℕ) :
    cascadeShadowValue a (diagonalDigits a (a - 1)) =
      (a + 1).choose 2 - 1 := by
  induction a with
  | zero => simp [cascadeShadowValue]
  | succ a ih =>
      cases a with
      | zero => simp [cascadeShadowValue]
      | succ a =>
          simp only [diagonalDigits_succ,
            cascadeShadowValue_cons,
            show a + 1 + 1 - 1 = a + 1 by omega,
            show a + 1 + 1 - 2 = a by omega]
          rw [show cascadeValue a (diagonalDigits (a + 1) a) =
              cascadeShadowValue (a + 1) (diagonalDigits (a + 1) a) by rfl]
          have hi : cascadeShadowValue (a + 1) (diagonalDigits (a + 1) a) =
              (a + 2).choose 2 - 1 := by simpa using ih
          rw [hi]
          have hp : (a + 3).choose 2 = a + 2 + (a + 2).choose 2 := by
            simpa [Nat.choose_one_right] using Nat.choose_succ_succ (a + 2) 1
          have hpos : 1 ≤ (a + 2).choose 2 := Nat.choose_pos (by omega)
          rw [show a + 1 + 1 + 1 = a + 3 by omega,
            show (a + 1 + 1).choose (a + 1) = a + 2 by
              exact Nat.choose_succ_self_right (a + 1), hp]
          omega

end Erdos776.KruskalKatona


/-!
# Set families represented by numerical cascades

For canonical digits `aₖ > aₖ₋₁ > ...`, `cascadeFamily k digits` is the
recursive colex family consisting of all `k`-subsets below `aₖ`, followed by
sets containing `aₖ` whose remainders belong to the tail family.
-/

namespace Erdos776.KruskalKatona

open Finset

/-- The concrete finite family encoded by a list of cascade digits. -/
def cascadeFamily : ℕ → List ℕ → Finset (Finset ℕ)
  | _, [] => ∅
  | 0, _ :: _ => {∅}
  | k + 1, a :: digits =>
      (range a).powersetCard (k + 1) ∪
        (cascadeFamily k digits).image (insert a)

@[simp] theorem cascadeFamily_nil (k : ℕ) : cascadeFamily k [] = ∅ := by
  cases k <;> rfl

@[simp] theorem cascadeFamily_zero_cons (a : ℕ) (digits : List ℕ) :
    cascadeFamily 0 (a :: digits) = {∅} := rfl

@[simp] theorem cascadeFamily_succ_cons (k a : ℕ) (digits : List ℕ) :
    cascadeFamily (k + 1) (a :: digits) =
      (range a).powersetCard (k + 1) ∪
      (cascadeFamily k digits).image (insert a) := rfl

/--
The diagonal cascade of length `len` consists of the first `len` colex
`a`-sets: the sets obtained from `range (a+1)` by deleting one of its final
`len` points.
-/
theorem erase_range_mem_cascadeFamily_diagonalDigits
    {a len j : ℕ} (hlen : len ≤ a)
    (hjlow : a + 1 - len ≤ j) (hjhigh : j ≤ a) :
    (range (a + 1)).erase j ∈
      cascadeFamily a (diagonalDigits a len) := by
  induction len generalizing a j with
  | zero => omega
  | succ len ih =>
      cases a with
      | zero => omega
      | succ a =>
          simp only [diagonalDigits_succ, cascadeFamily_succ_cons]
          by_cases hja : j = a + 1
          · subst j
            apply mem_union_left
            apply mem_powersetCard.mpr
            have heq : (range (a + 1 + 1)).erase (a + 1) = range (a + 1) := by
              ext x
              simp
              omega
            rw [heq]
            simp
          · apply mem_union_right
            apply mem_image.mpr
            refine ⟨(range (a + 1)).erase j, ?_, ?_⟩
            · apply ih (by omega) (by omega) (by omega)
            · ext x
              simp
              omega

/-- Every point used by the family is below some cascade digit. -/
theorem mem_cascadeFamily_lt_of_digits_lt
    {k A : ℕ} {digits : List ℕ} {s : Finset ℕ}
    (hdigits : ∀ d ∈ digits, d < A)
    (hs : s ∈ cascadeFamily k digits) : ∀ x ∈ s, x < A := by
  induction k generalizing digits s with
  | zero =>
      cases digits with
      | nil => simp at hs
      | cons =>
          simp at hs
          subst s
          simp
  | succ k ih =>
      cases digits with
      | nil => simp at hs
      | cons a digits =>
          simp only [cascadeFamily_succ_cons, mem_union, mem_powersetCard,
            mem_image] at hs
          intro x hx
          rcases hs with hs | ⟨t, ht, hst⟩
          · exact (Finset.mem_range.mp (hs.1 hx)).trans
              (hdigits a (List.mem_cons_self))
          · subst s
            rcases mem_insert.mp hx with hxa | hx
            · subst x
              exact hdigits a (List.mem_cons_self)
            · exact ih (fun d hd => hdigits d (List.mem_cons_of_mem a hd)) ht x hx

/-- Tail-family members do not contain the preceding canonical digit. -/
theorem IsCanonical.head_notMem_tail_family
    {k a : ℕ} {digits : List ℕ} (h : IsCanonical (k + 1) (a :: digits))
    {s : Finset ℕ} (hs : s ∈ cascadeFamily k digits) : a ∉ s := by
  intro ha
  exact (Nat.lt_irrefl a) <|
    mem_cascadeFamily_lt_of_digits_lt h.2.1 hs a ha

/-- Every member has the lower index prescribed by the cascade. -/
theorem sized_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    (cascadeFamily k digits : Set (Finset ℕ)).Sized k := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          intro s hs
          rw [cascadeFamily_succ_cons, mem_coe, mem_union] at hs
          rcases hs with hs | hs
          · exact (mem_powersetCard.mp hs).2
          · obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
            rw [card_insert_of_notMem (h.head_notMem_tail_family ht)]
            exact congrArg (· + 1) (ih h.2.2 ht)

/-- The full block of `k+1`-sets below `a` shadows to the full `k`-block. -/
theorem shadow_powersetCard_range {k a : ℕ} (hka : k + 1 ≤ a) :
    Finset.shadow ((range a).powersetCard (k + 1)) =
      (range a).powersetCard k := by
  ext t
  simp only [mem_shadow_iff, mem_powersetCard]
  constructor
  · rintro ⟨s, hs, x, hx, rfl⟩
    refine ⟨fun y hy => hs.1 (mem_of_mem_erase hy), ?_⟩
    rw [card_erase_of_mem hx, hs.2]
    omega
  · rintro ⟨htrange, htcard⟩
    have hcard : t.card < (range a).card := by
      simp only [card_range, htcard]
      omega
    obtain ⟨x, hx⟩ := sdiff_nonempty_of_card_lt_card hcard
    have hxrange : x ∈ range a := (mem_sdiff.mp hx).1
    have hxnot : x ∉ t := (mem_sdiff.mp hx).2
    refine ⟨insert x t, ?_, x, mem_insert_self x t, erase_insert hxnot⟩
    refine ⟨?_, ?_⟩
    · exact insert_subset hxrange htrange
    · rw [card_insert_of_notMem hxnot, htcard]

/--
Shadowing one recursive colex block: removing the new largest point either
lands in the full lower block, or removes a point from the tail family.
-/
theorem shadow_fullBlock_union_insert
    {k a : ℕ} {T : Finset (Finset ℕ)}
    (hka : k + 1 ≤ a)
    (hsize : (T : Set (Finset ℕ)).Sized k)
    (hbound : ∀ s ∈ T, s ⊆ range a) :
    Finset.shadow
        ((range a).powersetCard (k + 1) ∪ T.image (insert a)) =
      (range a).powersetCard k ∪ (Finset.shadow T).image (insert a) := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, x, hx, hxt⟩ := mem_shadow_iff.mp ht
    rcases mem_union.mp hs with hs | hs
    · apply mem_union_left
      rw [← shadow_powersetCard_range hka]
      exact hxt ▸ erase_mem_shadow hs hx
    · obtain ⟨u, hu, hsu⟩ := mem_image.mp hs
      subst s
      have hau : a ∉ u := by
        intro ha
        exact (Finset.mem_range.mp (hbound u hu ha)).false
      rcases mem_insert.mp hx with hxa | hxu
      · subst x
        rw [erase_insert hau] at hxt
        subst t
        apply mem_union_left
        exact mem_powersetCard.mpr ⟨hbound u hu, hsize hu⟩
      · have hxa : a ≠ x := fun h => hau (h ▸ hxu)
        rw [erase_insert_of_ne hxa] at hxt
        subst t
        apply mem_union_right
        exact mem_image.mpr ⟨u.erase x, erase_mem_shadow hu hxu, rfl⟩
  · intro ht
    rcases mem_union.mp ht with ht | ht
    · have ht' : t ∈ Finset.shadow ((range a).powersetCard (k + 1)) := by
        rwa [shadow_powersetCard_range hka]
      exact shadow_mono subset_union_left ht'
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      obtain ⟨u, hu, x, hxu, hxv⟩ := mem_shadow_iff.mp hv
      have hau : a ∉ u := by
        intro ha
        exact (Finset.mem_range.mp (hbound u hu ha)).false
      have hax : a ≠ x := fun h => hau (h ▸ hxu)
      apply mem_shadow_iff.mpr
      refine ⟨insert a u, mem_union.mpr (Or.inr (mem_image.mpr ⟨u, hu, rfl⟩)),
        x, mem_insert_of_mem hxu, ?_⟩
      rw [erase_insert_of_ne hax, hxv]

/-- A canonical cascade shadows term by term. -/
theorem shadow_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    Finset.shadow (cascadeFamily k digits) =
      cascadeFamily (k - 1) digits := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          have htail : IsCanonical k digits := h.2.2
          have hbound : ∀ s ∈ cascadeFamily k digits, s ⊆ range a := by
            intro s hs x hx
            exact mem_range.mpr <| mem_cascadeFamily_lt_of_digits_lt h.2.1 hs x hx
          rw [cascadeFamily_succ_cons,
            shadow_fullBlock_union_insert h.1 (sized_cascadeFamily htail) hbound]
          cases k with
          | zero =>
              cases digits with
              | nil => simp
              | cons => simp at htail
          | succ k =>
              rw [ih htail]
              rfl

/-- `cascadeFamily` has exactly the cardinality represented by its digits. -/
theorem card_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    (cascadeFamily k digits).card = cascadeValue k digits := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          have htail : IsCanonical k digits := h.2.2
          have hnot : ∀ s ∈ cascadeFamily k digits, a ∉ s :=
            fun s hs => h.head_notMem_tail_family hs
          have hinj : Set.InjOn (insert a) (cascadeFamily k digits : Set (Finset ℕ)) := by
            intro s hs t ht hst
            have hs' := hnot s hs
            have ht' := hnot t ht
            have herase := congrArg (erase · a) hst
            simpa [hs', ht'] using herase
          have hdisjoint :
              Disjoint ((range a).powersetCard (k + 1))
                ((cascadeFamily k digits).image (insert a)) := by
            rw [Finset.disjoint_left]
            intro s hs hsi
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hsi
            have ha_range := (mem_powersetCard.mp hs).1 (mem_insert_self a t)
            simp at ha_range
          rw [cascadeFamily_succ_cons, card_union_of_disjoint hdisjoint,
            card_powersetCard, card_range, card_image_of_injOn hinj, ih htail]
          rfl

/-- The lowered family has the cardinality obtained by lowering every index. -/
theorem card_lowered_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    (cascadeFamily (k - 1) digits).card = cascadeValue (k - 1) digits := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          have htail : IsCanonical k digits := h.2.2
          cases k with
          | zero =>
              cases digits with
              | nil => simp [cascadeValue]
              | cons => simp at htail
          | succ k =>
              have hnot : ∀ s ∈ cascadeFamily k digits, a ∉ s := by
                intro s hs ha
                exact (Nat.lt_irrefl a) <|
                  mem_cascadeFamily_lt_of_digits_lt h.2.1 hs a ha
              have hinj :
                  Set.InjOn (insert a) (cascadeFamily k digits : Set (Finset ℕ)) := by
                intro s hs t ht hst
                have herase := congrArg (erase · a) hst
                simpa [hnot s hs, hnot t ht] using herase
              have hdisjoint :
                  Disjoint ((range a).powersetCard (k + 1))
                    ((cascadeFamily k digits).image (insert a)) := by
                rw [Finset.disjoint_left]
                intro s hs hsi
                obtain ⟨t, ht, rfl⟩ := mem_image.mp hsi
                have ha_range := (mem_powersetCard.mp hs).1 (mem_insert_self a t)
                simp at ha_range
              have hi :
                  (cascadeFamily k digits).card = cascadeValue k digits := by
                simpa using ih htail
              rw [show k + 1 + 1 - 1 = k + 1 by omega,
                cascadeFamily_succ_cons, card_union_of_disjoint hdisjoint,
                card_powersetCard, card_range, card_image_of_injOn hinj, hi]
              rfl

/-- The cardinal form of termwise cascade shadowing. -/
theorem card_shadow_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    (Finset.shadow (cascadeFamily k digits)).card =
      cascadeShadowValue k digits := by
  rw [shadow_cascadeFamily h, card_lowered_cascadeFamily h]
  rfl

/-- Adding a full block below `a` to a bounded initial segment preserves colex initiality. -/
theorem isInitSeg_fullBlock_union_insert
    {k a : ℕ} {T : Finset (Finset ℕ)}
    (hT : Finset.Colex.IsInitSeg T k)
    (hbound : ∀ s ∈ T, s ⊆ range a) :
    Finset.Colex.IsInitSeg
      ((range a).powersetCard (k + 1) ∪ T.image (insert a)) (k + 1) := by
  constructor
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact (mem_powersetCard.mp hs).2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      have hau : a ∉ u := by
        intro ha
        exact (mem_range.mp (hbound u hu ha)).false
      rw [card_insert_of_notMem hau, hT.1 hu]
  · intro s t hs ht
    rcases mem_union.mp hs with hs | hs
    · apply mem_union_left
      exact mem_powersetCard.mpr ⟨fun x hx => mem_range.mpr <|
        Finset.Colex.forall_lt_mono ht.1.le
          (fun y hy => mem_range.mp ((mem_powersetCard.mp hs).1 hy)) x hx, ht.2⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      have hau : a ∉ u := by
        intro ha
        exact (mem_range.mp (hbound u hu ha)).false
      by_cases hat : a ∈ t
      · apply mem_union_right
        refine mem_image.mpr ⟨t.erase a, ?_, insert_erase hat⟩
        apply hT.2 hu
        refine ⟨?_, ?_⟩
        · have hremove :=
            (Finset.Colex.toColex_sdiff_lt_toColex_sdiff
              (s := t) (t := insert a u) (u := {a})
              (by simpa using hat) (by simp)).2 ht.1
          simpa [sdiff_singleton_eq_erase, hau] using hremove
        · rw [card_erase_of_mem hat, ht.2]
          omega
      · apply mem_union_left
        refine mem_powersetCard.mpr ⟨?_, ht.2⟩
        intro x hx
        have hle : x ≤ a :=
          Finset.Colex.forall_le_mono ht.1.le (fun y hy => by
            rcases mem_insert.mp hy with rfl | hy
            · exact le_rfl
            · exact (mem_range.mp (hbound u hu hy)).le) x hx
        have hne : x ≠ a := fun hxa => hat (hxa ▸ hx)
        exact mem_range.mpr (lt_of_le_of_ne hle hne)

/-- The recursively represented canonical family is a colex initial segment. -/
theorem isInitSeg_cascadeFamily {k : ℕ} {digits : List ℕ}
    (h : IsCanonical k digits) :
    Finset.Colex.IsInitSeg (cascadeFamily k digits) k := by
  induction k generalizing digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at h
  | succ k ih =>
      cases digits with
      | nil => simp
      | cons a digits =>
          have htail : IsCanonical k digits := h.2.2
          have hbound : ∀ s ∈ cascadeFamily k digits, s ⊆ range a := by
            intro s hs x hx
            exact mem_range.mpr <| mem_cascadeFamily_lt_of_digits_lt h.2.1 hs x hx
          rw [cascadeFamily_succ_cons]
          exact isInitSeg_fullBlock_union_insert (ih htail) hbound

end Erdos776.KruskalKatona


/-!
# Greedy normal form for binomial cascades

Mathlib's Kruskal--Katona development deliberately leaves the numerical
cascade representation as a TODO.  This file supplies it: every natural
number has a canonical `k`-cascade for `k > 0`, obtained by repeatedly taking
the largest possible upper binomial index.
-/

namespace Erdos776.KruskalKatona

/-- A simple finite bound large enough to contain the greedy head digit. -/
theorem lt_choose_add (m k : ℕ) (hk : 1 ≤ k) :
    m < (m + k).choose k := by
  induction m with
  | zero =>
      simpa only [Nat.zero_add] using (Nat.choose_pos (show k ≤ k from le_rfl))
  | succ m ih =>
      have hpos : 0 < (m + k).choose (k - 1) :=
        Nat.choose_pos (by omega)
      have hp : (m + 1 + k).choose k =
          (m + k).choose (k - 1) + (m + k).choose k := by
        simpa only [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega,
          show m + k + 1 = m + 1 + k by omega] using
            Nat.choose_succ_succ (m + k) (k - 1)
      rw [hp]
      omega

/-- The largest `a ≤ m+k` with `choose a k ≤ m`. -/
def greedyHead (m k : ℕ) : ℕ :=
  Nat.findGreatest (fun a => a.choose k ≤ m) (m + k)

theorem greedyHead_spec {m k : ℕ} (hm : 0 < m) :
    (greedyHead m k).choose k ≤ m := by
  unfold greedyHead
  exact Nat.findGreatest_spec
    (P := fun a => a.choose k ≤ m) (m := k) (n := m + k)
    (by omega) (by simpa using Nat.succ_le_of_lt hm)

theorem le_greedyHead {m k : ℕ} (hm : 0 < m) :
    k ≤ greedyHead m k := by
  apply Nat.le_findGreatest
    (P := fun a => a.choose k ≤ m) (m := k) (n := m + k)
  · omega
  · simpa using Nat.succ_le_of_lt hm

theorem greedyHead_lt_bound {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    greedyHead m k < m + k := by
  have hle := Nat.findGreatest_le (P := fun a => a.choose k ≤ m) (m + k)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hspec := greedyHead_spec (k := k) hm
  rw [heq] at hspec
  exact (Nat.not_lt_of_ge hspec) (lt_choose_add m k hk)

theorem greedyHead_next_gt {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    m < (greedyHead m k + 1).choose k := by
  have hnext : greedyHead m k + 1 ≤ m + k := by
    exact greedyHead_lt_bound hm hk
  have hnot := Nat.findGreatest_is_greatest
    (P := fun a => a.choose k ≤ m)
    (Nat.lt_succ_self (greedyHead m k)) hnext
  have hnot' : ¬(greedyHead m k + 1).choose k ≤ m := by
    simpa [Nat.succ_eq_add_one] using hnot
  omega

/-- The remainder after removing the greedy head fits below the next digit. -/
theorem greedyRemainder_lt {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    m - (greedyHead m k).choose k <
      (greedyHead m k).choose (k - 1) := by
  have hnext := greedyHead_next_gt hm hk
  have hspec := greedyHead_spec (k := k) hm
  have hp : (greedyHead m k + 1).choose k =
      (greedyHead m k).choose (k - 1) +
        (greedyHead m k).choose k := by
    simpa only [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega] using
      Nat.choose_succ_succ (greedyHead m k) (k - 1)
  rw [hp] at hnext
  omega

/-- Greedy canonical digits, recursively indexed by the lower binomial index. -/
def canonicalDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, m =>
      if m = 0 then []
      else
        let a := greedyHead m (k + 1)
        a :: canonicalDigits k (m - a.choose (k + 1))

@[simp] theorem canonicalDigits_zero (m : ℕ) : canonicalDigits 0 m = [] := rfl

@[simp] theorem canonicalDigits_succ_zero (k : ℕ) :
    canonicalDigits (k + 1) 0 = [] := by
  simp [canonicalDigits]

theorem canonicalDigits_succ_of_pos {k m : ℕ} (hm : 0 < m) :
    canonicalDigits (k + 1) m =
      greedyHead m (k + 1) ::
        canonicalDigits k (m - (greedyHead m (k + 1)).choose (k + 1)) := by
  simp [canonicalDigits, hm.ne']

/-- The greedy digits represent the original value. -/
theorem cascadeValue_canonicalDigits {k m : ℕ} (hk : 1 ≤ k) :
    cascadeValue k (canonicalDigits k m) = m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
      by_cases hm : m = 0
      · subst m
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        rw [canonicalDigits_succ_of_pos hmpos, cascadeValue_cons]
        have htail :
            cascadeValue k
                (canonicalDigits k
                  (m - (greedyHead m (k + 1)).choose (k + 1))) =
              m - (greedyHead m (k + 1)).choose (k + 1) := by
          by_cases hk0 : k = 0
          · subst k
            have hrem := greedyRemainder_lt hmpos (show 1 ≤ 0 + 1 by omega)
            simp at hrem ⊢
            omega
          · exact ih (Nat.one_le_iff_ne_zero.mpr hk0)
        rw [show k + 1 - 1 = k by omega, htail]
        exact Nat.add_sub_of_le (greedyHead_spec (k := k + 1) hmpos)

/-- Every greedy digit lies below any binomial bound which already exceeds `m`. -/
theorem canonicalDigits_all_lt
    {k m A : ℕ} (hk : 1 ≤ k) (hmA : m < A.choose k) :
    ∀ d ∈ canonicalDigits k m, d < A := by
  induction k generalizing m A with
  | zero => omega
  | succ k ih =>
      by_cases hm : m = 0
      · subst m
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        rw [canonicalDigits_succ_of_pos hmpos]
        have hheadA : greedyHead m (k + 1) < A := by
          by_contra hnot
          have hchoose : A.choose (k + 1) ≤
              (greedyHead m (k + 1)).choose (k + 1) :=
            Nat.choose_le_choose (k + 1) (by omega)
          exact (Nat.not_lt_of_ge
            (hchoose.trans (greedyHead_spec (k := k + 1) hmpos))) hmA
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hheadA
        · by_cases hk0 : k = 0
          · subst k
            have hrem := greedyRemainder_lt hmpos (show 1 ≤ 0 + 1 by omega)
            simp at hrem hd
          · have hrem := greedyRemainder_lt hmpos (show 1 ≤ k + 1 by omega)
            rw [show k + 1 - 1 = k by omega] at hrem
            exact (ih (A := greedyHead m (k + 1))
                (Nat.one_le_iff_ne_zero.mpr hk0) hrem d hd).trans hheadA

/-- The greedy representation is canonical. -/
theorem isCanonical_canonicalDigits {k m : ℕ} (hk : 1 ≤ k) :
    IsCanonical k (canonicalDigits k m) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
      by_cases hm : m = 0
      · subst m
        simp
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        rw [canonicalDigits_succ_of_pos hmpos]
        rw [isCanonical_succ_cons]
        refine ⟨le_greedyHead (k := k + 1) hmpos, ?_, ?_⟩
        · by_cases hk0 : k = 0
          · subst k
            have hrem := greedyRemainder_lt hmpos (show 1 ≤ 0 + 1 by omega)
            simp at hrem
            simp [hrem]
          · have hrem := greedyRemainder_lt hmpos (show 1 ≤ k + 1 by omega)
            rw [show k + 1 - 1 = k by omega] at hrem
            exact canonicalDigits_all_lt
              (Nat.one_le_iff_ne_zero.mpr hk0) hrem
        · by_cases hk0 : k = 0
          · subst k
            simp
          · exact ih (Nat.one_le_iff_ne_zero.mpr hk0)

/-- A bounded canonical cascade is strictly below the next complete block. -/
theorem cascadeValue_lt_choose_of_all_lt
    {k A : ℕ} {digits : List ℕ}
    (hkA : k ≤ A) (hcanon : IsCanonical k digits)
    (hall : ∀ d ∈ digits, d < A) :
    cascadeValue k digits < A.choose k := by
  induction k generalizing A digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at hcanon
  | succ k ih =>
      cases digits with
      | nil =>
          simp only [cascadeValue_nil]
          exact Nat.choose_pos hkA
      | cons a digits =>
          have haA : a < A := hall a List.mem_cons_self
          have htailcanon : IsCanonical k digits := hcanon.2.2
          have htailall : ∀ d ∈ digits, d < a := hcanon.2.1
          have htail : cascadeValue k digits < a.choose k :=
            ih ((Nat.le_succ k).trans hcanon.1) htailcanon htailall
          have hp : (a + 1).choose (k + 1) =
              a.choose k + a.choose (k + 1) := by
            simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ a k
          have hmono : (a + 1).choose (k + 1) ≤ A.choose (k + 1) :=
            Nat.choose_le_choose (k + 1) (by omega)
          simp only [cascadeValue_cons, Nat.add_sub_cancel]
          omega

/-- A number bracketed by two consecutive binomials has that greedy head. -/
theorem greedyHead_eq_of_bounds
    {m k a : ℕ} (hk : 1 ≤ k) (ha : k ≤ a)
    (hle : a.choose k ≤ m) (hlt : m < (a + 1).choose k) :
    greedyHead m k = a := by
  have hm : 0 < m :=
    lt_of_lt_of_le (Nat.choose_pos ha) hle
  have habound : a ≤ m + k := by
    by_contra hnot
    have hmono : (m + k).choose k ≤ a.choose k :=
      Nat.choose_le_choose k (by omega)
    exact (Nat.not_lt_of_ge (hmono.trans hle)) (lt_choose_add m k hk)
  unfold greedyHead
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨habound, fun _ => hle, ?_⟩
  intro b hab hbbound hb
  have hmono : (a + 1).choose k ≤ b.choose k :=
    Nat.choose_le_choose k (by omega)
  omega

/-- Canonical binomial cascades are unique. -/
theorem canonicalDigits_unique
    {k m : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k digits)
    (hvalue : cascadeValue k digits = m) :
    digits = canonicalDigits k m := by
  induction k generalizing m digits with
  | zero =>
      cases digits with
      | nil => simp
      | cons => simp at hcanon
  | succ k ih =>
      by_cases hm : m = 0
      · have hvalue0 : cascadeValue (k + 1) digits = 0 := hvalue.trans hm
        have hdigits : digits = [] := by
          cases digits with
          | nil => rfl
          | cons a tail =>
              have hpos : 0 < a.choose (k + 1) := Nat.choose_pos hcanon.1
              simp only [cascadeValue_cons, Nat.add_sub_cancel] at hvalue0
              omega
        simp [hdigits, hm]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        cases digits with
        | nil =>
            simp at hvalue
            omega
        | cons a tail =>
            have htailcanon : IsCanonical k tail := hcanon.2.2
            have htaillt : cascadeValue k tail < a.choose k :=
              cascadeValue_lt_choose_of_all_lt
                ((Nat.le_succ k).trans hcanon.1) htailcanon hcanon.2.1
            have hvalue' : a.choose (k + 1) + cascadeValue k tail = m := by
              simpa only [cascadeValue_cons, Nat.add_sub_cancel] using hvalue
            have hle : a.choose (k + 1) ≤ m := by omega
            have hp : (a + 1).choose (k + 1) =
                a.choose k + a.choose (k + 1) := by
              simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ a k
            have hlt : m < (a + 1).choose (k + 1) := by omega
            have hhead : greedyHead m (k + 1) = a :=
              greedyHead_eq_of_bounds (by omega) hcanon.1 hle hlt
            have htailvalue : cascadeValue k tail = m - a.choose (k + 1) := by
              omega
            have htail : tail = canonicalDigits k (m - a.choose (k + 1)) :=
              ih htailcanon htailvalue
            rw [canonicalDigits_succ_of_pos hmpos, hhead]
            exact congrArg (List.cons a) htail

end Erdos776.KruskalKatona


/-!
# The core-to-full construction

A core antichain supplies levels `2, ..., ⌊n/2⌋-1`.  We adjoin a pivot and
private points, attach the pivot to every core member, add the private pairs,
and finally take these lower members together with their complements.  The
result supplies every level `2, ..., n-2`.

The ground set is given a named decomposition into core points, one pivot,
`r` private points, and arbitrary spare points.  This makes the construction
fully explicit and avoids cardinality-choice axioms.
-/

namespace Erdos776.Antichain

open Finset

/-- Named ground set for the core-to-full construction. -/
abbrev CoreGround (α : Type*) (r : ℕ) (γ : Type*) :=
  α ⊕ (Unit ⊕ (Fin r ⊕ γ))

variable {α γ : Type*} [Fintype α] [DecidableEq α]
  [Fintype γ] [DecidableEq γ]
variable {r : ℕ}

/-- Inclusion of the core ground set. -/
def corePointEmbedding : α ↪ CoreGround α r γ :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- The common pivot point. -/
def corePivot : CoreGround α r γ :=
  Sum.inr (Sum.inl Unit.unit)

/-- The private point indexed by `j`. -/
def privatePoint (j : Fin r) : CoreGround α r γ :=
  Sum.inr (Sum.inr (Sum.inl j))

/-- Restrict a core to the levels used by the construction. -/
def coreWindow (C : Family α) (h : ℕ) : Family α :=
  C.filter fun c => 2 ≤ c.card ∧ c.card ≤ h - 1

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_coreWindow {C : Family α} {h : ℕ} {c : Finset α} :
    c ∈ coreWindow C h ↔ c ∈ C ∧ 2 ≤ c.card ∧ c.card ≤ h - 1 := by
  simp [coreWindow]

omit [Fintype α] [DecidableEq α] in
theorem isSperner_coreWindow {C : Family α} {h : ℕ}
    (hC : IsSperner C) : IsSperner (coreWindow C h) := by
  exact hC.subset (by intro c hc; exact (mem_coreWindow.mp hc).1)

omit [Fintype α] in
theorem level_coreWindow_eq {C : Family α} {h i : ℕ}
    (hi2 : 2 ≤ i) (hih : i ≤ h - 1) :
    level (coreWindow C h) i = level C i := by
  ext c
  simp only [mem_level, mem_coreWindow]
  constructor
  · rintro ⟨⟨hc, -, -⟩, hcard⟩
    exact ⟨hc, hcard⟩
  · rintro ⟨hc, hcard⟩
    exact ⟨⟨hc, hcard ▸ hi2, hcard ▸ hih⟩, hcard⟩

/-- Attach the pivot to a core member. -/
def pivotedSet (c : Finset α) : Finset (CoreGround α r γ) :=
  insert corePivot (c.map corePointEmbedding)

/-- The pair formed by the pivot and one private point. -/
def privatePair (j : Fin r) : Finset (CoreGround α r γ) :=
  {corePivot, privatePoint j}

omit [Fintype α] [Fintype γ] in
@[simp] theorem mem_pivotedSet_core {c : Finset α} {x : α} :
    corePointEmbedding x ∈ (pivotedSet c : Finset (CoreGround α r γ)) ↔ x ∈ c := by
  simp [pivotedSet, corePointEmbedding, corePivot]

omit [Fintype α] [Fintype γ] in
@[simp] theorem pivot_mem_pivotedSet {c : Finset α} :
    (corePivot : CoreGround α r γ) ∈ pivotedSet c := by
  simp [pivotedSet]

omit [Fintype α] [Fintype γ] in
@[simp] theorem private_not_mem_pivotedSet {c : Finset α} {j : Fin r} :
    privatePoint j ∉ (pivotedSet c : Finset (CoreGround α r γ)) := by
  simp [pivotedSet, privatePoint, corePivot, corePointEmbedding]

omit [Fintype α] [Fintype γ] in
@[simp] theorem card_pivotedSet (c : Finset α) :
    (pivotedSet c : Finset (CoreGround α r γ)).card = c.card + 1 := by
  rw [pivotedSet, card_insert_of_notMem]
  · simp
  · simp [corePivot, corePointEmbedding]

omit [Fintype α] [Fintype γ] in
@[simp] theorem pivot_mem_privatePair (j : Fin r) :
    (corePivot : CoreGround α r γ) ∈ privatePair j := by
  simp [privatePair]

omit [Fintype α] [Fintype γ] in
@[simp] theorem private_mem_privatePair (j : Fin r) :
    privatePoint j ∈ (privatePair j : Finset (CoreGround α r γ)) := by
  simp [privatePair]

omit [Fintype α] [Fintype γ] in
@[simp] theorem card_privatePair (j : Fin r) :
    (privatePair j : Finset (CoreGround α r γ)).card = 2 := by
  simp [privatePair, privatePoint, corePivot]

omit [Fintype α] [Fintype γ] in
theorem pivotedSet_injective :
    Function.Injective (pivotedSet (α := α) (r := r) (γ := γ)) := by
  intro c d hcd
  ext x
  have h := congrArg
    (fun s : Finset (CoreGround α r γ) => corePointEmbedding x ∈ s) hcd
  simpa using h

omit [Fintype α] [Fintype γ] in
theorem privatePair_injective :
    Function.Injective (privatePair (α := α) (r := r) (γ := γ)) := by
  intro i j hij
  have hmem : privatePoint i ∈ (privatePair j : Finset (CoreGround α r γ)) := by
    rw [← hij]
    exact private_mem_privatePair i
  simp [privatePair, privatePoint, corePivot] at hmem
  exact hmem

def pivotedSetEmbedding :
    Finset α ↪ Finset (CoreGround α r γ) :=
  ⟨pivotedSet, pivotedSet_injective⟩

def privatePairEmbedding :
    Fin r ↪ Finset (CoreGround α r γ) :=
  ⟨privatePair, privatePair_injective⟩

/-- Pivoted members from the usable part of the core. -/
def pivotedFamily (C : Family α) (h : ℕ) : Family (CoreGround α r γ) :=
  (coreWindow C h).map pivotedSetEmbedding

/-- The `r` private pairs on level two. -/
def privatePairFamily : Family (CoreGround α r γ) :=
  (Finset.univ : Finset (Fin r)).map privatePairEmbedding

/-- The lower half before adjoining complements. -/
def lowerCoreFamily (C : Family α) (h : ℕ) : Family (CoreGround α r γ) :=
  privatePairFamily ∪ pivotedFamily C h

omit [Fintype α] [Fintype γ] in
@[simp] theorem mem_pivotedFamily {C : Family α} {h : ℕ}
    {u : Finset (CoreGround α r γ)} :
    u ∈ pivotedFamily C h ↔ ∃ c ∈ coreWindow C h, pivotedSet c = u := by
  simp [pivotedFamily, pivotedSetEmbedding]

omit [Fintype α] [Fintype γ] in
@[simp] theorem mem_privatePairFamily {u : Finset (CoreGround α r γ)} :
    u ∈ (privatePairFamily : Family (CoreGround α r γ)) ↔
      ∃ j : Fin r, privatePair j = u := by
  simp [privatePairFamily, privatePairEmbedding]

omit [Fintype α] [Fintype γ] in
@[simp] theorem card_privatePairFamily :
    (privatePairFamily : Family (CoreGround α r γ)).card = r := by
  simp [privatePairFamily]

omit [Fintype α] [Fintype γ] in
theorem privatePairFamily_sized :
    ((privatePairFamily (α := α) (r := r) (γ := γ) :
      Family (CoreGround α r γ)) : Set (Finset (CoreGround α r γ))).Sized 2 := by
  intro u hu
  obtain ⟨j, rfl⟩ := mem_privatePairFamily.mp hu
  exact card_privatePair j

omit [Fintype α] [Fintype γ] in
theorem pivotedSet_subset_iff {c d : Finset α} :
    (pivotedSet c : Finset (CoreGround α r γ)) ⊆ pivotedSet d ↔ c ⊆ d := by
  constructor
  · intro h x hx
    exact mem_pivotedSet_core.mp (h (mem_pivotedSet_core.mpr hx))
  · intro h x hx
    rcases mem_insert.mp hx with hx | hx
    · exact hx ▸ pivot_mem_pivotedSet
    · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_pivotedSet_core.mpr (h hy)

omit [Fintype α] [Fintype γ] in
theorem isSperner_pivotedFamily {C : Family α} {h : ℕ}
    (hC : IsSperner C) :
    IsSperner (pivotedFamily (r := r) (γ := γ) C h) := by
  intro u hu v hv huv hsub
  obtain ⟨c, hc, rfl⟩ := mem_pivotedFamily.mp hu
  obtain ⟨d, hd, rfl⟩ := mem_pivotedFamily.mp hv
  have hcd : c ⊆ d := pivotedSet_subset_iff.mp hsub
  have heq : c = d := (isSperner_coreWindow hC).eq hc hd hcd
  exact huv (congrArg pivotedSet heq)

omit [Fintype α] [Fintype γ] in
theorem privatePair_not_subset_pivotedSet
    (j : Fin r) (c : Finset α) :
    ¬ (privatePair j : Finset (CoreGround α r γ)) ⊆ pivotedSet c := by
  intro hsub
  exact private_not_mem_pivotedSet (hsub (private_mem_privatePair j))

omit [Fintype α] [Fintype γ] in
theorem pivotedSet_not_subset_privatePair
    {C : Family α} {h : ℕ} {c : Finset α}
    (hc : c ∈ coreWindow C h) (j : Fin r) :
    ¬ (pivotedSet c : Finset (CoreGround α r γ)) ⊆ privatePair j := by
  intro hsub
  have hcard := card_le_card hsub
  rw [card_pivotedSet, card_privatePair] at hcard
  have hc2 := (mem_coreWindow.mp hc).2.1
  omega

omit [Fintype α] [Fintype γ] in
theorem isSperner_lowerCoreFamily {C : Family α} {h : ℕ}
    (hC : IsSperner C) :
    IsSperner (lowerCoreFamily (r := r) (γ := γ) C h) := by
  have hpairs : IsSperner
      (privatePairFamily (α := α) (r := r) (γ := γ) :
        Family (CoreGround α r γ)) :=
    privatePairFamily_sized.isAntichain
  have hpivoted : IsSperner (pivotedFamily (r := r) (γ := γ) C h) :=
    isSperner_pivotedFamily hC
  unfold IsSperner lowerCoreFamily
  rw [Finset.coe_union]
  apply isAntichain_union.mpr
  refine ⟨hpairs, hpivoted, ?_⟩
  intro u hu v hv huv
  obtain ⟨j, rfl⟩ := mem_privatePairFamily.mp hu
  obtain ⟨c, hc, rfl⟩ := mem_pivotedFamily.mp hv
  exact ⟨privatePair_not_subset_pivotedSet j c,
    pivotedSet_not_subset_privatePair hc j⟩

omit [Fintype α] [Fintype γ] in
theorem level_pivotedFamily_succ {C : Family α} {h i : ℕ} :
    level (pivotedFamily (r := r) (γ := γ) C h) (i + 1) =
      (level (coreWindow C h) i).map
        (pivotedSetEmbedding (r := r) (γ := γ)) := by
  ext u
  constructor
  · intro hu
    obtain ⟨huF, hucard⟩ := mem_level.mp hu
    obtain ⟨c, hc, rfl⟩ := mem_pivotedFamily.mp huF
    apply mem_map.mpr
    refine ⟨c, mem_level.mpr ⟨hc, ?_⟩, rfl⟩
    rw [card_pivotedSet] at hucard
    omega
  · intro hu
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hu
    apply mem_level.mpr
    refine ⟨mem_pivotedFamily.mpr ⟨c, (mem_level.mp hc).1, rfl⟩, ?_⟩
    change (pivotedSet c : Finset (CoreGround α r γ)).card = i + 1
    rw [card_pivotedSet, (mem_level.mp hc).2]

omit [Fintype α] [Fintype γ] in
theorem card_level_pivotedFamily_succ {C : Family α} {h i : ℕ} :
    (level (pivotedFamily (r := r) (γ := γ) C h) (i + 1)).card =
      (level (coreWindow C h) i).card := by
  rw [level_pivotedFamily_succ, card_map]

omit [Fintype α] [Fintype γ] in
theorem level_privatePairFamily_two :
    level (privatePairFamily (α := α) (r := r) (γ := γ) :
      Family (CoreGround α r γ)) 2 =
      privatePairFamily (α := α) (r := r) (γ := γ) := by
  ext u
  constructor
  · exact fun hu => (mem_level.mp hu).1
  · intro hu
    exact mem_level.mpr ⟨hu, privatePairFamily_sized hu⟩

omit [Fintype α] [Fintype γ] in
theorem hasMultiplicities_lowerCoreFamily
    {C : Family α} {h : ℕ} (hh : 2 ≤ h)
    (hlevels : HasMultiplicities C r 2 (h - 1)) :
    HasMultiplicities (lowerCoreFamily (r := r) (γ := γ) C h) r 2 h := by
  intro i hi2 hih
  unfold HasMultiplicityAt
  by_cases hi : i = 2
  · subst i
    have hsubset :
        (privatePairFamily (α := α) (r := r) (γ := γ) :
          Family (CoreGround α r γ)) ⊆
        lowerCoreFamily (r := r) (γ := γ) C h := subset_union_left
    have hcard := card_le_card (level_mono hsubset 2)
    rw [level_privatePairFamily_two, card_privatePairFamily] at hcard
    exact hcard
  · have hi3 : 3 ≤ i := by omega
    have hsubset : pivotedFamily (r := r) (γ := γ) C h ⊆
        lowerCoreFamily (r := r) (γ := γ) C h := subset_union_right
    have hcard := card_le_card (level_mono hsubset i)
    have hpred2 : 2 ≤ i - 1 := by omega
    have hpredh : i - 1 ≤ h - 1 := by omega
    have hcore := hlevels (i - 1) hpred2 hpredh
    unfold HasMultiplicityAt at hcore
    rw [show i = (i - 1) + 1 by omega,
      card_level_pivotedFamily_succ,
      level_coreWindow_eq hpred2 hpredh] at hcard
    simpa [show i - 1 + 1 = i by omega] using hcore.trans hcard

/-! ### Complements and the full family -/

theorem level_compls {δ : Type*} [Fintype δ] [DecidableEq δ]
    (F : Family δ) {i : ℕ} (hi : i ≤ Fintype.card δ) :
    level (Finset.compls F) i =
      Finset.compls (level F (Fintype.card δ - i)) := by
  ext s
  simp only [mem_level, Finset.mem_compls]
  constructor
  · rintro ⟨hsF, hcard⟩
    refine ⟨hsF, ?_⟩
    rw [Finset.card_compl, hcard]
  · rintro ⟨hsF, hcard⟩
    refine ⟨hsF, ?_⟩
    rw [Finset.card_compl] at hcard
    have hsle : s.card ≤ Fintype.card δ := by
      simpa using card_le_card (subset_univ s)
    omega

theorem card_level_compls {δ : Type*} [Fintype δ] [DecidableEq δ]
    (F : Family δ) {i : ℕ} (hi : i ≤ Fintype.card δ) :
    (level (Finset.compls F) i).card =
      (level F (Fintype.card δ - i)).card := by
  rw [level_compls F hi, Finset.card_compls]

/-- Add the complemented upper half to the lower construction. -/
def coreToFullFamily (C : Family α) (h : ℕ) :
    Family (CoreGround α r γ) :=
  lowerCoreFamily C h ∪ Finset.compls (lowerCoreFamily C h)

omit [Fintype α] [Fintype γ] in
theorem pivot_mem_lowerCoreFamily {C : Family α} {h : ℕ}
    {u : Finset (CoreGround α r γ)}
    (hu : u ∈ lowerCoreFamily (r := r) (γ := γ) C h) :
    corePivot ∈ u := by
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨j, rfl⟩ := mem_privatePairFamily.mp hu
    exact pivot_mem_privatePair j
  · obtain ⟨c, hc, rfl⟩ := mem_pivotedFamily.mp hu
    exact pivot_mem_pivotedSet

omit [Fintype α] [Fintype γ] in
theorem card_lowerCoreFamily_le {C : Family α} {h : ℕ} (hh : 2 ≤ h)
    {u : Finset (CoreGround α r γ)}
    (hu : u ∈ lowerCoreFamily (r := r) (γ := γ) C h) :
    u.card ≤ h := by
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨j, rfl⟩ := mem_privatePairFamily.mp hu
    rw [card_privatePair]
    exact hh
  · obtain ⟨c, hc, rfl⟩ := mem_pivotedFamily.mp hu
    rw [card_pivotedSet]
    have hcupper := (mem_coreWindow.mp hc).2.2
    omega

theorem isSperner_compls {δ : Type*} [Fintype δ] [DecidableEq δ]
    {F : Family δ} (hF : IsSperner F) :
    IsSperner (Finset.compls F) := by
  unfold IsSperner at hF ⊢
  simpa only [Finset.coe_compls] using hF.image_compl

/--
The lower family and its complement are mutually incomparable because all
lower members contain the pivot and have size at most half the ground set.
-/
theorem isSperner_coreToFullFamily
    {C : Family α} {h : ℕ} (hh : 2 ≤ h)
    (hhalf : 2 * h ≤ Fintype.card (CoreGround α r γ))
    (hC : IsSperner C) :
    IsSperner (coreToFullFamily (r := r) (γ := γ) C h) := by
  have hL : IsSperner
      (lowerCoreFamily (r := r) (γ := γ) C h) :=
    isSperner_lowerCoreFamily hC
  have hLc : IsSperner
      (Finset.compls (lowerCoreFamily (r := r) (γ := γ) C h)) :=
    isSperner_compls hL
  unfold IsSperner coreToFullFamily
  rw [Finset.coe_union]
  apply isAntichain_union.mpr
  refine ⟨hL, hLc, ?_⟩
  intro a ha b hb hab
  have hbL : bᶜ ∈ lowerCoreFamily (r := r) (γ := γ) C h :=
    Finset.mem_compls.mp hb
  constructor
  · intro habsub
    have hpiva : corePivot ∈ a := pivot_mem_lowerCoreFamily ha
    have hpivb : corePivot ∈ b := habsub hpiva
    have hpivbc : corePivot ∈ bᶜ := pivot_mem_lowerCoreFamily hbL
    have hpiv_not : corePivot ∉ b := by simpa using hpivbc
    exact hpiv_not hpivb
  · intro hbasub
    have hunion : a ∪ bᶜ = (Finset.univ : Finset (CoreGround α r γ)) := by
      ext x
      simp only [mem_union, mem_compl, mem_univ, iff_true]
      by_cases hxb : x ∈ b
      · exact Or.inl (hbasub hxb)
      · exact Or.inr hxb
    have hinter : 1 ≤ (a ∩ bᶜ).card := by
      apply card_pos.mpr
      exact ⟨corePivot,
        mem_inter.mpr ⟨pivot_mem_lowerCoreFamily ha,
          pivot_mem_lowerCoreFamily hbL⟩⟩
    have hacard : a.card ≤ h := card_lowerCoreFamily_le hh ha
    have hbcard : bᶜ.card ≤ h := card_lowerCoreFamily_le hh hbL
    have hcount := card_union_add_card_inter a bᶜ
    rw [hunion, card_univ] at hcount
    omega

theorem hasMultiplicities_coreToFullFamily
    {C : Family α}
    (hn : 4 ≤ Fintype.card (CoreGround α r γ))
    (hlevels : HasMultiplicities C r 2
      (Fintype.card (CoreGround α r γ) / 2 - 1)) :
    HasMultiplicities
      (coreToFullFamily (r := r) (γ := γ) C
        (Fintype.card (CoreGround α r γ) / 2))
      r 2 (Fintype.card (CoreGround α r γ) - 2) := by
  let n := Fintype.card (CoreGround α r γ)
  let h := n / 2
  let L : Family (CoreGround α r γ) :=
    lowerCoreFamily (r := r) (γ := γ) C h
  have hh : 2 ≤ h := by
    dsimp [h, n]
    omega
  have hL : HasMultiplicities L r 2 h := by
    exact hasMultiplicities_lowerCoreFamily hh hlevels
  intro i hi2 hin
  unfold HasMultiplicityAt
  by_cases hilow : i ≤ h
  · have hsubset : L ⊆ coreToFullFamily (r := r) (γ := γ) C h :=
      subset_union_left
    exact (hL i hi2 hilow).trans (card_le_card (level_mono hsubset i))
  · have hij2 : 2 ≤ n - i := by
      dsimp [n] at hin ⊢
      omega
    have hijh : n - i ≤ h := by
      dsimp [h]
      omega
    have hi_le_n : i ≤ n := by omega
    have hcomp_subset : Finset.compls L ⊆
        coreToFullFamily (r := r) (γ := γ) C h := subset_union_right
    have hcomp_card := card_le_card (level_mono hcomp_subset i)
    have hlevel_compl := card_level_compls L hi_le_n
    have hLj := hL (n - i) hij2 hijh
    rw [hlevel_compl] at hcomp_card
    exact hLj.trans hcomp_card

/-- The manuscript's core-to-full lemma, with antichain and profile conclusions. -/
theorem coreToFull
    {C : Family α}
    (hn : 4 ≤ Fintype.card (CoreGround α r γ))
    (hC : IsSperner C)
    (hlevels : HasMultiplicities C r 2
      (Fintype.card (CoreGround α r γ) / 2 - 1)) :
    IsSperner
        (coreToFullFamily (r := r) (γ := γ) C
          (Fintype.card (CoreGround α r γ) / 2)) ∧
      HasMultiplicities
        (coreToFullFamily (r := r) (γ := γ) C
          (Fintype.card (CoreGround α r γ) / 2))
        r 2 (Fintype.card (CoreGround α r γ) - 2) := by
  have hhalf :
      2 * (Fintype.card (CoreGround α r γ) / 2) ≤
        Fintype.card (CoreGround α r γ) :=
    Nat.mul_div_le _ 2
  have hh : 2 ≤ Fintype.card (CoreGround α r γ) / 2 := by omega
  exact ⟨isSperner_coreToFullFamily hh hhalf hC,
    hasMultiplicities_coreToFullFamily hn hlevels⟩

/-- Transport the named construction to the conventional ground set `Fin n`. -/
noncomputable def coreToFullFinFamily (C : Family α) :
    Family (Fin (Fintype.card (CoreGround α r γ))) :=
  mapFamily (Fintype.equivFin (CoreGround α r γ)).toEmbedding <|
    coreToFullFamily (r := r) (γ := γ) C
      (Fintype.card (CoreGround α r γ) / 2)

/-- `coreToFull`, stated on the numerical ground set used in the manuscripts. -/
theorem coreToFull_fin
    {C : Family α}
    (hn : 4 ≤ Fintype.card (CoreGround α r γ))
    (hC : IsSperner C)
    (hlevels : HasMultiplicities C r 2
      (Fintype.card (CoreGround α r γ) / 2 - 1)) :
    IsSperner (coreToFullFinFamily (r := r) (γ := γ) C) ∧
      HasMultiplicities (coreToFullFinFamily (r := r) (γ := γ) C)
        r 2 (Fintype.card (CoreGround α r γ) - 2) := by
  obtain ⟨hanti, hprofile⟩ := coreToFull hn hC hlevels
  constructor
  · exact isSperner_mapFamily hanti
  · intro i hi hin
    unfold HasMultiplicityAt
    rw [coreToFullFinFamily, card_level_mapFamily]
    exact hprofile i hi hin

end Erdos776.Antichain


/-!
# Transporting finitely supported colex families to `Fin n`

Mathlib's Kruskal--Katona theorem is stated for families of subsets of
`Fin n`.  Our recursive cascade family is more convenient over `ℕ`; this file
provides the lossless transport for families supported below `n`.
-/

namespace Erdos776.KruskalKatona

open Finset

/-- The subset of `Fin n` whose values belong to `s`. -/
noncomputable def finify (n : ℕ) (s : Finset ℕ) : Finset (Fin n) :=
  s.preimage Fin.val Fin.val_injective.injOn

@[simp] theorem mem_finify {n : ℕ} {s : Finset ℕ} {x : Fin n} :
    x ∈ finify n s ↔ x.val ∈ s := by
  simp [finify]

/-- Mapping a bounded `finify` back to naturals recovers the original set. -/
theorem map_valEmbedding_finify {n : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < n) :
    (finify n s).map Fin.valEmbedding = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := mem_map.mp hx
    simpa [← hyx] using (mem_finify.mp hy)
  · intro hx
    exact mem_map.mpr ⟨⟨x, hs x hx⟩, mem_finify.mpr hx, rfl⟩

theorem card_finify {n : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < n) : (finify n s).card = s.card := by
  have h := congrArg Finset.card (map_valEmbedding_finify hs)
  simpa using h

/-- A family is supported on the first `n` natural numbers. -/
def BoundedFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ F, ∀ x ∈ s, x < n

/-- Apply `finify` to every member of a family. -/
noncomputable def finifyFamily (n : ℕ) (F : Finset (Finset ℕ)) :
    Finset (Finset (Fin n)) :=
  F.image (finify n)

theorem finify_injOn {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F) : Set.InjOn (finify n) (F : Set (Finset ℕ)) := by
  intro s hs t ht hst
  have := congrArg (Finset.map Fin.valEmbedding) hst
  simpa [map_valEmbedding_finify (hF s hs), map_valEmbedding_finify (hF t ht)] using this

theorem card_finifyFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F) : (finifyFamily n F).card = F.card := by
  exact card_image_of_injOn (finify_injOn hF)

theorem sized_finifyFamily {n k : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F)
    (hsize : (F : Set (Finset ℕ)).Sized k) :
    (finifyFamily n F : Set (Finset (Fin n))).Sized k := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  rw [card_finify (hF t ht), hsize ht]

theorem bounded_cascadeFamily {n k : ℕ} {a : ℕ} {digits : List ℕ}
    (h : IsCanonical k (a :: digits)) (ha : a < n) :
    BoundedFamily n (cascadeFamily k (a :: digits)) := by
  intro s hs
  exact mem_cascadeFamily_lt_of_digits_lt (h.all_lt_of_head ha) hs

/-- Colex comparison is preserved by lossless transport to `Fin n`. -/
theorem colex_finify_lt_iff {n : ℕ} {s t : Finset ℕ}
    (hs : ∀ x ∈ s, x < n) (ht : ∀ x ∈ t, x < n) :
    toColex (finify n s) < toColex (finify n t) ↔
      toColex s < toColex t := by
  have hs' : image Fin.val (finify n s) = s := by
    simpa [map_eq_image] using map_valEmbedding_finify hs
  have ht' : image Fin.val (finify n t) = t := by
    simpa [map_eq_image] using map_valEmbedding_finify ht
  constructor
  · intro hst
    have himage :=
      (Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono).mpr hst
    rwa [hs', ht'] at himage
  · intro hst
    rw [← hs', ← ht'] at hst
    exact (Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono).mp hst

/-- A bounded colex initial segment transports to an initial segment on `Fin n`. -/
theorem isInitSeg_finifyFamily {n k : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F)
    (hinit : Finset.Colex.IsInitSeg F k) :
    Finset.Colex.IsInitSeg (finifyFamily n F) k := by
  constructor
  · exact sized_finifyFamily hF hinit.1
  · intro s t hs ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    let v : Finset ℕ := t.map Fin.valEmbedding
    have hvcard : v.card = k := by
      simp [v, ht.2]
    have hvbound : ∀ x ∈ v, x < n := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact y.isLt
    have hvcolex : toColex v < toColex u := by
      have himage :=
        (Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono).mpr ht.1
      have hu' : image Fin.val (finify n u) = u := by
        simpa [map_eq_image] using map_valEmbedding_finify (hF u hu)
      simpa [v, map_eq_image, hu'] using himage
    have hvF : v ∈ F := hinit.2 hu ⟨hvcolex, hvcard⟩
    apply mem_image.mpr
    refine ⟨v, hvF, ?_⟩
    ext x
    simp only [v, finify, mem_preimage, mem_map]
    constructor
    · rintro ⟨y, hy, hval⟩
      exact Fin.val_injective hval ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩

theorem finify_erase {n : ℕ} {s : Finset ℕ} {x : ℕ}
    (hx : x < n) :
    finify n (s.erase x) = (finify n s).erase ⟨x, hx⟩ := by
  ext y
  rw [mem_finify, mem_erase, mem_erase, mem_finify]
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨fun h => hne (congrArg Fin.val h), hmem⟩
  · rintro ⟨hne, hmem⟩
    exact ⟨fun h => hne (Fin.ext h), hmem⟩

theorem BoundedFamily.shadow {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F) : BoundedFamily n (Finset.shadow F) := by
  intro t ht x hx
  obtain ⟨s, hs, y, hy, rfl⟩ := mem_shadow_iff.mp ht
  exact hF s hs x (mem_of_mem_erase hx)

/-- `finifyFamily` commutes with taking a lower shadow. -/
theorem shadow_finifyFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F) :
    Finset.shadow (finifyFamily n F) =
      finifyFamily n (Finset.shadow F) := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, x, hx, hxt⟩ := mem_shadow_iff.mp ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    have hxu : x.val ∈ u := mem_finify.mp hx
    apply mem_image.mpr
    refine ⟨u.erase x.val, erase_mem_shadow hu hxu, ?_⟩
    rw [finify_erase x.isLt]
    exact hxt
  · intro ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨u, hu, x, hxu, hxv⟩ := mem_shadow_iff.mp hv
    have hxn : x < n := hF u hu x hxu
    apply mem_shadow_iff.mpr
    refine ⟨finify n u, mem_image.mpr ⟨u, hu, rfl⟩,
      ⟨x, hxn⟩, mem_finify.mpr hxu, ?_⟩
    rw [← finify_erase hxn, hxv]

theorem card_shadow_finifyFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : BoundedFamily n F) :
    (Finset.shadow (finifyFamily n F)).card = (Finset.shadow F).card := by
  rw [shadow_finifyFamily hF, card_finifyFamily hF.shadow]

end Erdos776.KruskalKatona


/-!
# The numerical Kruskal--Katona shadow

`kkShadow n k m` is the least lower-shadow size among `m` distinct `k`-sets
on `Fin n`.  A maximal sentinel is included for impossible cardinalities; this
makes the function globally monotone without changing any feasible value.
-/

namespace Erdos776.KruskalKatona

open Finset

def uniformFamilies (n k m : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun A =>
    (∀ s ∈ A, s.card = k) ∧ A.card = m

def shadowCandidates (n k m : ℕ) : Finset ℕ :=
  insert (n.choose (k - 1)) <|
    (uniformFamilies n k m).image fun A => (Finset.shadow A).card

/-- The minimum numerical lower-shadow size, extended monotonically off range. -/
noncomputable def kkShadow (n k m : ℕ) : ℕ :=
  (shadowCandidates n k m).min' <| by
    exact ⟨n.choose (k - 1), mem_insert_self _ _⟩

theorem sentinel_mem_shadowCandidates (n k m : ℕ) :
    n.choose (k - 1) ∈ shadowCandidates n k m := by
  exact mem_insert_self _ _

theorem shadowCandidates_nonempty (n k m : ℕ) :
    (shadowCandidates n k m).Nonempty :=
  ⟨n.choose (k - 1), sentinel_mem_shadowCandidates n k m⟩

theorem mem_shadowCandidates_iff {n k m q : ℕ} :
    q ∈ shadowCandidates n k m ↔
      q = n.choose (k - 1) ∨
      ∃ A : Finset (Finset (Fin n)),
        (A : Set (Finset (Fin n))).Sized k ∧
        A.card = m ∧ (Finset.shadow A).card = q := by
  simp only [shadowCandidates, mem_insert, mem_image, uniformFamilies,
    mem_filter, mem_univ, true_and, Set.Sized]
  constructor
  · rintro (h | ⟨A, ⟨hsize, hcard⟩, hshadow⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, hsize, hcard, hshadow⟩
  · rintro (h | ⟨A, hsize, hcard, hshadow⟩)
    · exact Or.inl h
    · exact Or.inr ⟨A, ⟨hsize, hcard⟩, hshadow⟩

theorem kkShadow_le_sentinel (n k m : ℕ) :
    kkShadow n k m ≤ n.choose (k - 1) := by
  exact min'_le _ _ (sentinel_mem_shadowCandidates n k m)

/-- Global monotonicity in the number of sets. -/
theorem kkShadow_mono (n k : ℕ) : Monotone (kkShadow n k) := by
  intro x y hxy
  apply le_min' (shadowCandidates n k y) (shadowCandidates_nonempty n k y)
  intro q hq
  rcases mem_shadowCandidates_iff.mp hq with hq | hq
  · rw [hq]
    exact kkShadow_le_sentinel n k x
  · obtain ⟨A, hAsize, hAcard, rfl⟩ := hq
    obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq (hAcard ▸ hxy)
    have hBsize : (B : Set (Finset (Fin n))).Sized k := hAsize.mono hBA
    have hBcandidate : (Finset.shadow B).card ∈ shadowCandidates n k x := by
      exact mem_shadowCandidates_iff.mpr (Or.inr ⟨B, hBsize, hBcard, rfl⟩)
    exact (min'_le _ _ hBcandidate).trans
      (card_le_card (shadow_mono hBA))

/-- Every uniform family has shadow at least the numerical minimum. -/
theorem kkShadow_le_card_shadow
    {n k : ℕ} {A : Finset (Finset (Fin n))}
    (hsize : (A : Set (Finset (Fin n))).Sized k) :
    kkShadow n k A.card ≤ (Finset.shadow A).card := by
  apply min'_le
  exact mem_shadowCandidates_iff.mpr
    (Or.inr ⟨A, hsize, rfl, rfl⟩)

/--
The concrete family represented by a bounded canonical cascade realizes the
numerical minimum.  The lower bound is exactly mathlib's Kruskal--Katona
theorem applied to the transported colex initial segment.
-/
theorem kkShadow_eq_cascadeShadowValue
    {n k : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k digits)
    (hbound : BoundedFamily n (cascadeFamily k digits)) :
    kkShadow n k (cascadeValue k digits) =
      cascadeShadowValue k digits := by
  let C : Finset (Finset (Fin n)) :=
    finifyFamily n (cascadeFamily k digits)
  have hCsize : (C : Set (Finset (Fin n))).Sized k :=
    sized_finifyFamily hbound (sized_cascadeFamily hcanon)
  have hCcard : C.card = cascadeValue k digits := by
    rw [show C = finifyFamily n (cascadeFamily k digits) by rfl,
      card_finifyFamily hbound, card_cascadeFamily hcanon]
  have hCshadow : (Finset.shadow C).card = cascadeShadowValue k digits := by
    rw [show C = finifyFamily n (cascadeFamily k digits) by rfl,
      card_shadow_finifyFamily hbound, card_shadow_cascadeFamily hcanon]
  have hCinit : Finset.Colex.IsInitSeg C k :=
    isInitSeg_finifyFamily hbound (isInitSeg_cascadeFamily hcanon)
  apply le_antisymm
  · apply min'_le
    exact mem_shadowCandidates_iff.mpr (Or.inr ⟨C, hCsize, hCcard, hCshadow⟩)
  · apply le_min' (shadowCandidates n k (cascadeValue k digits))
      (shadowCandidates_nonempty n k (cascadeValue k digits))
    intro q hq
    rcases mem_shadowCandidates_iff.mp hq with hq | hq
    · rw [hq, ← hCshadow]
      exact (by
        simpa using card_le_card (subset_powersetCard_univ_iff.mpr hCsize.shadow))
    · obtain ⟨A, hAsize, hAcard, rfl⟩ := hq
      rw [← hCshadow]
      apply Finset.kruskal_katona hAsize
      · rw [hCcard, hAcard]
      · exact hCinit

/-- Convenient head-bound form of the cascade evaluation theorem. -/
theorem kkShadow_eq_cascadeShadowValue_of_head
    {n k a : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k (a :: digits)) (ha : a < n) :
    kkShadow n k (cascadeValue k (a :: digits)) =
      cascadeShadowValue k (a :: digits) :=
  kkShadow_eq_cascadeShadowValue hcanon (bounded_cascadeFamily hcanon ha)

end Erdos776.KruskalKatona


/-!
# The ground-independent numerical cascade shadow

The greedy normal form turns the finite minimum `kkShadow n k m` into a
numerical function of `k,m` alone whenever `m ≤ choose n k`.
-/

namespace Erdos776.KruskalKatona

open Finset

/-- Lower every index in the unique canonical cascade of `m`. -/
def canonicalShadow (k m : ℕ) : ℕ :=
  cascadeShadowValue k (canonicalDigits k m)

/-- Evaluate the canonical shadow through any proved canonical representation. -/
theorem canonicalShadow_eq_cascadeShadowValue
    {k m : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k digits)
    (hvalue : cascadeValue k digits = m) :
    canonicalShadow k m = cascadeShadowValue k digits := by
  unfold canonicalShadow
  rw [← canonicalDigits_unique hcanon hvalue]

/-- Closed form for the shadow of a diagonal representation of `len`. -/
theorem canonicalShadow_diagonal {a len : ℕ} (hlen : len ≤ a) :
    canonicalShadow a len =
      (a + 1).choose 2 - (a + 1 - len).choose 2 := by
  rw [canonicalShadow_eq_cascadeShadowValue
      (isCanonical_diagonalDigits hlen)
      (cascadeValue_diagonalDigits hlen),
    cascadeShadowValue_diagonalDigits hlen]

@[simp] theorem canonicalShadow_zero (k : ℕ) : canonicalShadow k 0 = 0 := by
  cases k with
  | zero => simp [canonicalShadow, cascadeShadowValue]
  | succ k => simp [canonicalShadow, cascadeShadowValue]

theorem bounded_cascadeFamily_canonicalDigits_of_lt
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m < n.choose k) :
    BoundedFamily n (cascadeFamily k (canonicalDigits k m)) := by
  intro s hs
  exact mem_cascadeFamily_lt_of_digits_lt
    (canonicalDigits_all_lt hk hm) hs

theorem bounded_cascadeFamily_singleton_digit
    {n k : ℕ} (hk : 1 ≤ k) :
    BoundedFamily n (cascadeFamily k [n]) := by
  cases k with
  | zero => omega
  | succ k =>
      intro s hs x hx
      simp only [cascadeFamily_succ_cons, cascadeFamily_nil, image_empty,
        union_empty, mem_powersetCard] at hs
      exact mem_range.mp (hs.1 hx)

theorem canonicalDigits_eq_singleton_choose
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    canonicalDigits k (n.choose k) = [n] := by
  symm
  apply canonicalDigits_unique
  · cases k with
    | zero => omega
    | succ k => simp [IsCanonical, hkn]
  · simp [cascadeValue]

/-- The shadow of a complete numerical level is the complete lower level. -/
theorem canonicalShadow_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    canonicalShadow k (n.choose k) = n.choose (k - 1) := by
  rw [canonicalShadow, canonicalDigits_eq_singleton_choose hk hkn,
    cascadeShadowValue_cons, cascadeValue_nil, Nat.add_zero]

theorem bounded_cascadeFamily_canonicalDigits
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    BoundedFamily n (cascadeFamily k (canonicalDigits k m)) := by
  by_cases hm0 : m = 0
  · subst m
    have hdigits : canonicalDigits k 0 = [] := by
      cases k with
      | zero => omega
      | succ k => simp
    rw [hdigits, cascadeFamily_nil]
    intro s hs
    simp at hs
  · rcases lt_or_eq_of_le hm with hlt | heq
    · exact bounded_cascadeFamily_canonicalDigits_of_lt hk hlt
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hkn : k ≤ n := by
        by_contra hnot
        rw [heq, Nat.choose_eq_zero_of_lt (by omega)] at hmpos
        omega
      rw [heq, canonicalDigits_eq_singleton_choose hk hkn]
      exact bounded_cascadeFamily_singleton_digit hk

/--
For every feasible cardinality, the finite minimum shadow equals the cascade
shadow of the unique numerical normal form.
-/
theorem kkShadow_eq_canonicalShadow
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    kkShadow n k m = canonicalShadow k m := by
  have hcanon : IsCanonical k (canonicalDigits k m) :=
    isCanonical_canonicalDigits hk
  by_cases hm0 : m = 0
  · subst m
    have hdigits : canonicalDigits k 0 = [] := by
      cases k with
      | zero => omega
      | succ k => simp
    have heval := kkShadow_eq_cascadeShadowValue hcanon
      (show BoundedFamily n (cascadeFamily k (canonicalDigits k 0)) by
        rw [hdigits, cascadeFamily_nil]
        intro s hs
        simp at hs)
    rw [cascadeValue_canonicalDigits hk] at heval
    simpa [canonicalShadow] using heval
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    rcases lt_or_eq_of_le hm with hlt | heq
    · have heval := kkShadow_eq_cascadeShadowValue hcanon
        (bounded_cascadeFamily_canonicalDigits hk hlt.le)
      rw [cascadeValue_canonicalDigits hk] at heval
      exact heval
    · have hkn : k ≤ n := by
        by_contra hnot
        have hzero : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [heq, hzero] at hmpos
        omega
      have hsingle : IsCanonical k [n] := by
        cases k with
        | zero => omega
        | succ k => simp [IsCanonical, hkn]
      have hnormal : canonicalDigits k m = [n] := by
        symm
        apply canonicalDigits_unique hsingle
        simp [cascadeValue, heq]
      rw [heq] at hnormal ⊢
      have heval := kkShadow_eq_cascadeShadowValue hsingle
        (bounded_cascadeFamily_singleton_digit (n := n) hk)
      rw [cascadeValue_cons, cascadeValue_nil, Nat.add_zero] at heval
      simpa [canonicalShadow, hnormal] using heval

theorem canonicalShadow_eq_kkShadow
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    canonicalShadow k m = kkShadow n k m :=
  (kkShadow_eq_canonicalShadow hk hm).symm

/-- The canonical numerical shadow is monotone in the represented value. -/
theorem canonicalShadow_mono (k : ℕ) (hk : 1 ≤ k) :
    Monotone (canonicalShadow k) := by
  intro x y hxy
  let n := y + k
  have hycap : y ≤ n.choose k := by
    exact (lt_choose_add y k hk).le
  have hxcap : x ≤ n.choose k := hxy.trans hycap
  rw [canonicalShadow_eq_kkShadow hk hxcap,
    canonicalShadow_eq_kkShadow hk hycap]
  exact kkShadow_mono n k hxy

@[simp] theorem canonicalShadow_one (k : ℕ) (hk : 1 ≤ k) :
    canonicalShadow k 1 = k := by
  have hdigits : canonicalDigits k 1 = [k] := by
    simpa using canonicalDigits_eq_singleton_choose hk le_rfl
  cases k with
  | zero => omega
  | succ k =>
      simp [canonicalShadow, hdigits, cascadeShadowValue,
        Nat.choose_succ_self_right]

theorem canonicalShadow_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    0 < canonicalShadow k m := by
  have hmono := canonicalShadow_mono k hk hm
  rw [canonicalShadow_one k hk] at hmono
  omega

/-- The finite sentinel extension never exceeds the true numerical shadow. -/
theorem kkShadow_le_canonicalShadow (n k m : ℕ) (hk : 1 ≤ k) :
    kkShadow n k m ≤ canonicalShadow k m := by
  by_cases hm : m ≤ n.choose k
  · rw [kkShadow_eq_canonicalShadow hk hm]
  · have hcap : n.choose k < m := by omega
    by_cases hkn : k ≤ n
    · have hmono := canonicalShadow_mono k hk hcap.le
      have hcapShadow : canonicalShadow k (n.choose k) = n.choose (k - 1) := by
        rw [canonicalShadow,
          canonicalDigits_eq_singleton_choose hk hkn,
          cascadeShadowValue_cons, cascadeValue_nil, Nat.add_zero]
      rw [hcapShadow] at hmono
      exact (kkShadow_le_sentinel n k m).trans hmono
    · by_cases hpred : k - 1 ≤ n
      · have hsucc : k = n + 1 := by omega
        have hsentinel : n.choose (k - 1) = 1 := by
          rw [hsucc]
          simp
        have hkk : kkShadow n k m ≤ 1 := by
          simpa [hsentinel] using kkShadow_le_sentinel n k m
        exact hkk.trans (canonicalShadow_pos hk (by omega))
      · have hsentinel : n.choose (k - 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have hkk : kkShadow n k m ≤ 0 := by
          simpa [hsentinel] using kkShadow_le_sentinel n k m
        exact hkk.trans (Nat.zero_le _)

/-- Feasible ground sets give the same numerical shadow value. -/
theorem kkShadow_eq_kkShadow_of_feasible
    {n₁ n₂ k m : ℕ} (hk : 1 ≤ k)
    (h₁ : m ≤ n₁.choose k) (h₂ : m ≤ n₂.choose k) :
    kkShadow n₁ k m = kkShadow n₂ k m := by
  rw [kkShadow_eq_canonicalShadow hk h₁,
    kkShadow_eq_canonicalShadow hk h₂]

end Erdos776.KruskalKatona


/-!
# Diagonal cascade transfer

This file proves identity (16.1) of `UNIFORM_THEOREM.md`.  A diagonal run of
binomial digits can be placed above an arbitrary canonical tail; one shadow
step lowers the shell and applies the ordinary canonical shadow to the tail.
-/

namespace Erdos776.KruskalKatona

@[simp] theorem length_diagonalDigits (a len : ℕ) :
    (diagonalDigits a len).length = len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
      simp [diagonalDigits, ih]

theorem choose_diagonal_mono (A b t : ℕ) :
    A.choose b ≤ (A + t).choose (b + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hp := Nat.choose_succ_succ (A + t) (b + t)
      rw [show A + (t + 1) = A + t + 1 by omega,
        show b + (t + 1) = b + t + 1 by omega, hp]
      omega

/-- The value of the diagonal shell before attaching its residual tail. -/
theorem cascadeValue_diagonal_shell (A b t : ℕ) :
    cascadeValue (b + t) (diagonalDigits (A + t - 1) t) =
      (A + t).choose (b + t) - A.choose b := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hAt : A + (t + 1) - 1 = A + t := by omega
      rw [hAt, diagonalDigits_succ, cascadeValue_cons,
        show b + (t + 1) - 1 = b + t by omega, ih]
      have hp := Nat.choose_succ_succ (A + t) (b + t)
      rw [show A + (t + 1) = A + t + 1 by omega,
        show b + (t + 1) = b + t + 1 by omega, hp]
      have hmono := choose_diagonal_mono A b t
      simp only [Nat.succ_eq_add_one]
      omega

/-- The same shell after lowering every lower binomial index once. -/
theorem cascadeValue_diagonal_shell_shadow
    (A b t : ℕ) (hb : 1 ≤ b) :
    cascadeValue (b + t - 1) (diagonalDigits (A + t - 1) t) =
      (A + t).choose (b + t - 1) - A.choose (b - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hAt : A + (t + 1) - 1 = A + t := by omega
      rw [hAt, diagonalDigits_succ, cascadeValue_cons,
        show b + (t + 1) - 1 - 1 = b + t - 1 by omega, ih]
      have hp : (A + t + 1).choose (b + t) =
          (A + t).choose (b + t - 1) + (A + t).choose (b + t) := by
        simpa only [Nat.succ_eq_add_one,
          show b + t - 1 + 1 = b + t by omega] using
            Nat.choose_succ_succ (A + t) (b + t - 1)
      rw [show A + (t + 1) = A + t + 1 by omega,
        show b + (t + 1) - 1 = b + t by omega, hp]
      have hmono : A.choose (b - 1) ≤
          (A + t).choose (b + t - 1) := by
        simpa [show b - 1 + t = b + t - 1 by omega] using
          choose_diagonal_mono A (b - 1) t
      omega

/-- The explicit canonical digits for the transferred shell and residual. -/
def transferDigits (A b t x : ℕ) : List ℕ :=
  diagonalDigits (A + t - 1) t ++ canonicalDigits b x

theorem cascadeValue_transferDigits
    (A b t x : ℕ) (hb : 1 ≤ b) :
    cascadeValue (b + t) (transferDigits A b t x) =
      (A + t).choose (b + t) - A.choose b + x := by
  rw [transferDigits, cascadeValue_append, length_diagonalDigits,
    show b + t - t = b by omega, cascadeValue_diagonal_shell,
    cascadeValue_canonicalDigits hb]

theorem cascadeShadowValue_transferDigits
    (A b t x : ℕ) (hb : 1 ≤ b) :
    cascadeShadowValue (b + t) (transferDigits A b t x) =
      (A + t).choose (b + t - 1) - A.choose (b - 1) +
        canonicalShadow b x := by
  unfold cascadeShadowValue canonicalShadow transferDigits
  rw [cascadeValue_append, length_diagonalDigits,
    show b + t - 1 - t = b - 1 by omega,
    cascadeValue_diagonal_shell_shadow A b t hb]
  rfl

theorem isCanonical_transferDigits
    {A b t x : ℕ} (hb : 1 ≤ b) (hbA : b < A)
    (hx : x < A.choose b) :
    IsCanonical (b + t) (transferDigits A b t x) := by
  induction t with
  | zero =>
      simpa [transferDigits] using isCanonical_canonicalDigits hb
  | succ t ih =>
      have hAt : A + (t + 1) - 1 = A + t := by omega
      rw [transferDigits, hAt, diagonalDigits_succ, List.cons_append]
      rw [show b + (t + 1) = (b + t) + 1 by omega,
        isCanonical_succ_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact (mem_diagonalDigits_le hd).trans_lt (by omega)
        · exact (canonicalDigits_all_lt hb hx d hd).trans_le (by omega)
      · simpa [transferDigits] using ih

/--
**Diagonal transfer identity (16.1).**  The strict residual bound prevents a
carry into the diagonal shell, so shadowing acts independently on the shell
and residual cascade.
-/
theorem canonicalShadow_diagonal_transfer
    {A b t x : ℕ} (hb : 1 ≤ b) (hbA : b < A)
    (hx : x < A.choose b) :
    canonicalShadow (b + t)
        ((A + t).choose (b + t) - A.choose b + x) =
      (A + t).choose (b + t - 1) - A.choose (b - 1) +
        canonicalShadow b x := by
  let digits := transferDigits A b t x
  have hcanon : IsCanonical (b + t) digits :=
    isCanonical_transferDigits hb hbA hx
  have hvalue : cascadeValue (b + t) digits =
      (A + t).choose (b + t) - A.choose b + x :=
    cascadeValue_transferDigits A b t x hb
  have hnormal : canonicalDigits (b + t)
      ((A + t).choose (b + t) - A.choose b + x) = digits :=
    (canonicalDigits_unique hcanon hvalue).symm
  rw [canonicalShadow, hnormal]
  exact cascadeShadowValue_transferDigits A b t x hb

/-- Peel one complete binomial shell followed by a subcritical residual. -/
theorem canonicalShadow_add_shell
    {B k x : ℕ} (hk : 2 ≤ k) (hkB : k ≤ B)
    (hx : x < B.choose (k - 1)) :
    canonicalShadow k (B.choose k + x) =
      B.choose (k - 1) + canonicalShadow (k - 1) x := by
  have htransfer := canonicalShadow_diagonal_transfer
    (A := B) (b := k - 1) (t := 1) (x := x)
    (by omega) (by omega) hx
  have hpIn : (B + 1).choose k =
      B.choose (k - 1) + B.choose k := by
    simpa only [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega] using
      Nat.choose_succ_succ B (k - 1)
  have hpOut : (B + 1).choose (k - 1) =
      B.choose (k - 2) + B.choose (k - 1) := by
    simpa only [Nat.succ_eq_add_one,
      show k - 2 + 1 = k - 1 by omega] using
      Nat.choose_succ_succ B (k - 2)
  have harg : (B + 1).choose k - B.choose (k - 1) + x =
      B.choose k + x := by omega
  have hout : (B + 1).choose (k - 1) - B.choose (k - 2) =
      B.choose (k - 1) := by omega
  simpa only [show k - 1 + 1 = k by omega,
    show k - 1 - 1 = k - 2 by omega, harg, hout] using htransfer

end Erdos776.KruskalKatona


/-!
# Two-point padding and persistent free sets

This is the symbolic construction used in both `TECHNICAL_NOTE.md` and
`SMALL_R_NOTE.md`.  It is stated over an arbitrary ground-set type.  Two new
points are represented by the right summand `Fin 2`; old points use the left
summand.
-/

namespace Erdos776.Antichain

open Finset

variable {α : Type*} [DecidableEq α]

/-- The left injection as a bundled embedding. -/
def oldEmbedding : α ↪ α ⊕ Fin 2 :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- The right injection of the two new points as a bundled embedding. -/
def newPointEmbedding : Fin 2 ↪ α ⊕ Fin 2 :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- Embed an old set into the enlarged ground set. -/
def oldSet (s : Finset α) : Finset (α ⊕ Fin 2) :=
  s.map oldEmbedding

/-- The pair of newly added points. -/
def addedPoints : Finset (α ⊕ Fin 2) :=
  (Finset.univ : Finset (Fin 2)).map newPointEmbedding

/-- The new member born from a free set `d`. -/
def paddedSet (d : Finset α) : Finset (α ⊕ Fin 2) :=
  oldSet d ∪ addedPoints

/-- The free set retained for the next padding stage; it uses only new point `0`. -/
def persistentSet (d : Finset α) : Finset (α ⊕ Fin 2) :=
  insert (Sum.inr (0 : Fin 2)) (oldSet d)

omit [DecidableEq α] in
@[simp] theorem mem_oldSet_inl {s : Finset α} {x : α} :
    Sum.inl x ∈ oldSet s ↔ x ∈ s := by
  simp [oldSet, oldEmbedding]

omit [DecidableEq α] in
@[simp] theorem not_mem_oldSet_inr {s : Finset α} {j : Fin 2} :
    Sum.inr j ∉ oldSet s := by
  simp [oldSet, oldEmbedding]

omit [DecidableEq α] in
@[simp] theorem mem_addedPoints_inr (j : Fin 2) :
    Sum.inr j ∈ (addedPoints : Finset (α ⊕ Fin 2)) := by
  simp [addedPoints, newPointEmbedding]

omit [DecidableEq α] in
@[simp] theorem not_mem_addedPoints_inl (x : α) :
    Sum.inl x ∉ (addedPoints : Finset (α ⊕ Fin 2)) := by
  simp [addedPoints, newPointEmbedding]

@[simp] theorem mem_paddedSet_inl {d : Finset α} {x : α} :
    Sum.inl x ∈ paddedSet d ↔ x ∈ d := by
  simp [paddedSet]

@[simp] theorem mem_paddedSet_inr {d : Finset α} (j : Fin 2) :
    Sum.inr j ∈ paddedSet d := by
  simp [paddedSet]

@[simp] theorem mem_persistentSet_inl {d : Finset α} {x : α} :
    Sum.inl x ∈ persistentSet d ↔ x ∈ d := by
  simp [persistentSet]

@[simp] theorem mem_persistentSet_zero {d : Finset α} :
    Sum.inr (0 : Fin 2) ∈ persistentSet d := by
  simp [persistentSet]

@[simp] theorem not_mem_persistentSet_one {d : Finset α} :
    Sum.inr (1 : Fin 2) ∉ persistentSet d := by
  simp [persistentSet]

theorem paddedSet_injective : Function.Injective (paddedSet (α := α)) := by
  intro d e hde
  ext x
  have h := congrArg (fun s => Sum.inl x ∈ s) hde
  simpa using h

theorem persistentSet_injective : Function.Injective (persistentSet (α := α)) := by
  intro d e hde
  ext x
  have h := congrArg (fun s => Sum.inl x ∈ s) hde
  simpa using h

/-- `paddedSet` as an embedding, used to map whole families. -/
def paddedSetEmbedding : Finset α ↪ Finset (α ⊕ Fin 2) :=
  ⟨paddedSet, paddedSet_injective⟩

/-- `persistentSet` as an embedding. -/
def persistentSetEmbedding : Finset α ↪ Finset (α ⊕ Fin 2) :=
  ⟨persistentSet, persistentSet_injective⟩

/-- The old members inside the enlarged ground set. -/
def oldFamily (C : Family α) : Family (α ⊕ Fin 2) :=
  mapFamily oldEmbedding C

/-- The family of members born in one padding step. -/
def bornFamily (D : Family α) : Family (α ⊕ Fin 2) :=
  D.map paddedSetEmbedding

/-- The complete result of one two-point padding step. -/
def twoPointPadding (C D : Family α) : Family (α ⊕ Fin 2) :=
  oldFamily C ∪ bornFamily D

/-- The family of free sets retained after the padding step. -/
def persistentFreeFamily (D : Family α) : Family (α ⊕ Fin 2) :=
  D.map persistentSetEmbedding

@[simp] theorem mem_bornFamily {D : Family α} {u : Finset (α ⊕ Fin 2)} :
    u ∈ bornFamily D ↔ ∃ d ∈ D, paddedSet d = u := by
  simp [bornFamily, paddedSetEmbedding]

@[simp] theorem mem_persistentFreeFamily
    {D : Family α} {u : Finset (α ⊕ Fin 2)} :
    u ∈ persistentFreeFamily D ↔ ∃ d ∈ D, persistentSet d = u := by
  simp [persistentFreeFamily, persistentSetEmbedding]

@[simp] theorem card_bornFamily (D : Family α) :
    (bornFamily D).card = D.card := by
  simp [bornFamily]

@[simp] theorem card_persistentFreeFamily (D : Family α) :
    (persistentFreeFamily D).card = D.card := by
  simp [persistentFreeFamily]

omit [DecidableEq α] in
theorem oldSet_disjoint_addedPoints (s : Finset α) :
    Disjoint (oldSet s) (addedPoints : Finset (α ⊕ Fin 2)) := by
  rw [Finset.disjoint_left]
  intro x hxs hxa
  obtain x | x := x
  · exact not_mem_addedPoints_inl x hxa
  · exact not_mem_oldSet_inr hxs

@[simp] theorem card_paddedSet (d : Finset α) :
    (paddedSet d).card = d.card + 2 := by
  rw [paddedSet, card_union_of_disjoint (oldSet_disjoint_addedPoints d)]
  simp [oldSet, addedPoints]

@[simp] theorem card_persistentSet (d : Finset α) :
    (persistentSet d).card = d.card + 1 := by
  rw [persistentSet, card_insert_of_notMem]
  · simp [oldSet]
  · exact not_mem_oldSet_inr

theorem bornFamily_sized {D : Family α} {s : ℕ} (hs : 1 ≤ s)
    (hD : (D : Set (Finset α)).Sized (s - 1)) :
    (bornFamily D : Set (Finset (α ⊕ Fin 2))).Sized (s + 1) := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_bornFamily.mp hu
  rw [card_paddedSet, hD hd]
  omega

theorem persistentFreeFamily_sized {D : Family α} {s : ℕ} (hs : 1 ≤ s)
    (hD : (D : Set (Finset α)).Sized (s - 1)) :
    (persistentFreeFamily D : Set (Finset (α ⊕ Fin 2))).Sized s := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_persistentFreeFamily.mp hu
  rw [card_persistentSet, hD hd]
  omega

theorem oldSet_not_subset_paddedSet
    {C D : Family α} (hfree : IsFreeFamily C D)
    {c d : Finset α} (hc : c ∈ C) (hd : d ∈ D) :
    ¬ oldSet c ⊆ paddedSet d := by
  intro hsub
  apply hfree d hd c hc
  intro x hx
  exact mem_paddedSet_inl.mp (hsub (mem_oldSet_inl.mpr hx))

theorem paddedSet_not_subset_oldSet (c d : Finset α) :
    ¬ paddedSet d ⊆ oldSet c := by
  intro hsub
  exact not_mem_oldSet_inr (hsub (mem_paddedSet_inr (d := d) 0))

/-- The set-theoretic heart of the two-point padding lemma. -/
theorem isSperner_twoPointPadding
    {C D : Family α} {s : ℕ} (hs : 1 ≤ s)
    (hC : IsSperner C)
    (hD : (D : Set (Finset α)).Sized (s - 1))
    (hfree : IsFreeFamily C D) :
    IsSperner (twoPointPadding C D) := by
  have hold : IsSperner (oldFamily C) := isSperner_mapFamily hC
  have hborn : IsSperner (bornFamily D) :=
    (bornFamily_sized hs hD).isAntichain
  unfold IsSperner twoPointPadding
  rw [Finset.coe_union]
  apply isAntichain_union.mpr
  refine ⟨hold, hborn, ?_⟩
  intro a ha b hb hab
  obtain ⟨c, hc, rfl⟩ := mem_mapFamily.mp ha
  obtain ⟨d, hd, rfl⟩ := mem_bornFamily.mp hb
  exact ⟨oldSet_not_subset_paddedSet hfree hc hd,
    paddedSet_not_subset_oldSet c d⟩

/-- Every old level survives a padding step with at least its old cardinality. -/
theorem card_level_le_twoPointPadding
    (C D : Family α) (i : ℕ) :
    (level C i).card ≤ (level (twoPointPadding C D) i).card := by
  have hsubset : oldFamily C ⊆ twoPointPadding C D := subset_union_left
  have hlevel := card_le_card (level_mono hsubset i)
  simpa [oldFamily] using hlevel

theorem level_bornFamily_eq {D : Family α} {s : ℕ} (hs : 1 ≤ s)
    (hD : (D : Set (Finset α)).Sized (s - 1)) :
    level (bornFamily D) (s + 1) = bornFamily D := by
  ext u
  constructor
  · exact fun hu => (mem_level.mp hu).1
  · intro hu
    exact mem_level.mpr ⟨hu, bornFamily_sized hs hD hu⟩

/-- The born family supplies the next level. -/
theorem card_freeFamily_le_new_level
    {C D : Family α} {s : ℕ} (hs : 1 ≤ s)
    (hD : (D : Set (Finset α)).Sized (s - 1)) :
    D.card ≤ (level (twoPointPadding C D) (s + 1)).card := by
  have hsubset : bornFamily D ⊆ twoPointPadding C D := subset_union_right
  have hlevel := card_le_card (level_mono hsubset (s + 1))
  rw [level_bornFamily_eq hs hD, card_bornFamily] at hlevel
  exact hlevel

/-- One padding step extends multiplicity support from `2..s` to `2..s+1`. -/
theorem hasMultiplicities_twoPointPadding
    {C D : Family α} {r s : ℕ} (hs : 1 ≤ s)
    (hlevels : HasMultiplicities C r 2 s)
    (hDsize : (D : Set (Finset α)).Sized (s - 1))
    (hDcard : r ≤ D.card) :
    HasMultiplicities (twoPointPadding C D) r 2 (s + 1) := by
  intro i hi his
  unfold HasMultiplicityAt
  by_cases htop : i = s + 1
  · subst i
    exact hDcard.trans (card_freeFamily_le_new_level hs hDsize)
  · have his' : i ≤ s := by omega
    exact (hlevels i hi his').trans (card_level_le_twoPointPadding C D i)

theorem oldSet_not_subset_persistentSet
    {C D : Family α} (hfree : IsFreeFamily C D)
    {c d : Finset α} (hc : c ∈ C) (hd : d ∈ D) :
    ¬ oldSet c ⊆ persistentSet d := by
  intro hsub
  apply hfree d hd c hc
  intro x hx
  exact mem_persistentSet_inl.mp (hsub (mem_oldSet_inl.mpr hx))

theorem paddedSet_not_subset_persistentSet (d e : Finset α) :
    ¬ paddedSet e ⊆ persistentSet d := by
  intro hsub
  exact not_mem_persistentSet_one
    (hsub (mem_paddedSet_inr (d := e) (1 : Fin 2)))

/-- The chosen free sets remain free after the padding step. -/
theorem isFreeFamily_persistent
    {C D : Family α} (hfree : IsFreeFamily C D) :
    IsFreeFamily (twoPointPadding C D) (persistentFreeFamily D) := by
  intro u hu
  obtain ⟨d, hd, rfl⟩ := mem_persistentFreeFamily.mp hu
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨c, hc, rfl⟩ := mem_mapFamily.mp ha
    exact oldSet_not_subset_persistentSet hfree hc hd
  · obtain ⟨e, he, rfl⟩ := mem_bornFamily.mp ha
    exact paddedSet_not_subset_persistentSet d e

/--
The complete reusable padding package: antichain, one extra occupied level,
and a same-cardinality free family ready for the next iteration.
-/
theorem twoPointPadding_with_persistent_free
    {C D : Family α} {r s : ℕ} (hs : 1 ≤ s)
    (hC : IsSperner C)
    (hlevels : HasMultiplicities C r 2 s)
    (hDsize : (D : Set (Finset α)).Sized (s - 1))
    (hDcard : r ≤ D.card)
    (hfree : IsFreeFamily C D) :
    IsSperner (twoPointPadding C D) ∧
      HasMultiplicities (twoPointPadding C D) r 2 (s + 1) ∧
      (persistentFreeFamily D : Set (Finset (α ⊕ Fin 2))).Sized s ∧
      (persistentFreeFamily D).card = D.card ∧
      IsFreeFamily (twoPointPadding C D) (persistentFreeFamily D) := by
  exact ⟨isSperner_twoPointPadding hs hC hDsize hfree,
    hasMultiplicities_twoPointPadding hs hlevels hDsize hDcard,
    persistentFreeFamily_sized hs hDsize,
    card_persistentFreeFamily D,
    isFreeFamily_persistent hfree⟩

/-! ### Arbitrarily many padding stages -/

universe u

/-- The ground type after adjoining `t` successive pairs of points. -/
def IteratedGround (α : Type u) : ℕ → Type u
  | 0 => α
  | t + 1 => IteratedGround α t ⊕ Fin 2

instance iteratedGroundDecidableEq [DecidableEq α] :
    (t : ℕ) → DecidableEq (IteratedGround α t)
  | 0 => inferInstanceAs (DecidableEq α)
  | t + 1 =>
      letI : DecidableEq (IteratedGround α t) := iteratedGroundDecidableEq t
      inferInstanceAs (DecidableEq (IteratedGround α t ⊕ Fin 2))

instance iteratedGroundFintype [Fintype α] (t : ℕ) :
    Fintype (IteratedGround α t) := by
  induction t with
  | zero => simpa [IteratedGround] using (inferInstance : Fintype α)
  | succ t ih =>
      letI : Fintype (IteratedGround α t) := ih
      change Fintype (IteratedGround α t ⊕ Fin 2)
      exact inferInstance

omit [DecidableEq α] in
@[simp] theorem card_iteratedGround [Fintype α] (t : ℕ) :
    Fintype.card (IteratedGround α t) = Fintype.card α + 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change Fintype.card (IteratedGround α t ⊕ Fin 2) =
        Fintype.card α + 2 * (t + 1)
      rw [Fintype.card_sum, ih]
      simp
      omega

/-- A family together with the free family reserved for the next stage. -/
structure PaddingState (α : Type u) where
  family : Family α
  free : Family α

/-- Iterate the explicit padding construction `t` times. -/
def iteratedPaddingState
    (C D : Family α) : (t : ℕ) → PaddingState (IteratedGround α t)
  | 0 => ⟨C, D⟩
  | t + 1 =>
      let previous := iteratedPaddingState C D t
      ⟨twoPointPadding previous.family previous.free,
        persistentFreeFamily previous.free⟩

/--
Persistent freeness really supports any finite number of padding stages, not
merely the first checked stage.
-/
theorem iteratedPaddingState_spec
    {C D : Family α} {r s : ℕ} (hs : 1 ≤ s)
    (hC : IsSperner C)
    (hlevels : HasMultiplicities C r 2 s)
    (hDsize : (D : Set (Finset α)).Sized (s - 1))
    (hDcard : r ≤ D.card)
    (hfree : IsFreeFamily C D) :
    ∀ t,
      let state := iteratedPaddingState C D t
      IsSperner state.family ∧
        HasMultiplicities state.family r 2 (s + t) ∧
        (state.free : Set (Finset (IteratedGround α t))).Sized (s + t - 1) ∧
        state.free.card = D.card ∧
        IsFreeFamily state.family state.free := by
  intro t
  induction t with
  | zero =>
      change IsSperner C ∧ HasMultiplicities C r 2 s ∧
        (D : Set (Finset α)).Sized (s - 1) ∧ D.card = D.card ∧ IsFreeFamily C D
      exact ⟨hC, hlevels, hDsize, rfl, hfree⟩
  | succ t ih =>
      dsimp only [iteratedPaddingState]
      have hst : 1 ≤ s + t := by omega
      have hcard : r ≤ (iteratedPaddingState C D t).free.card := by
        rw [ih.2.2.2.1]
        exact hDcard
      have hstep := twoPointPadding_with_persistent_free
        hst ih.1 ih.2.1 ih.2.2.1 hcard ih.2.2.2.2
      refine ⟨hstep.1, ?_, ?_, ?_, hstep.2.2.2.2⟩
      · show HasMultiplicities (twoPointPadding (iteratedPaddingState C D t).family
          (iteratedPaddingState C D t).free) r 2 (s + (t + 1))
        exact hstep.2.1
      · show (persistentFreeFamily (iteratedPaddingState C D t).free :
          Set (Finset (IteratedGround α t ⊕ Fin 2))).Sized (s + t)
        exact hstep.2.2.1
      · exact hstep.2.2.2.1.trans ih.2.2.2.1

end Erdos776.Antichain


/-!
# The necessary half of the antichain profile criterion

For a finite antichain, `cumulativeLevel F i` consists of the `i`-sets lying
below at least one member of `F`.  The shadow of level `i+1` is contained in
level `i`; moreover it is disjoint from the actual level-`i` slice of `F`.
Kruskal--Katona therefore gives the top-down profile recurrence as a lower
bound.  This is the Clements--Daykin--Godfrey--Hilton necessity argument used
by L4.
-/

namespace Erdos776.KruskalKatona

open Finset

/-- The members of a family lying on one level. -/
def levelFamily {n : ℕ} (F : Finset (Finset (Fin n))) (i : ℕ) :
    Finset (Finset (Fin n)) :=
  F.filter fun s => s.card = i

@[simp] theorem mem_levelFamily {n i : ℕ}
    {F : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ levelFamily F i ↔ s ∈ F ∧ s.card = i := by
  simp [levelFamily]

/-- The level-`i` part of the down-closure of a family. -/
def cumulativeLevel {n : ℕ} (F : Finset (Finset (Fin n))) (i : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard i).filter fun s => ∃ t ∈ F, s ⊆ t

@[simp] theorem mem_cumulativeLevel {n i : ℕ}
    {F : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ cumulativeLevel F i ↔ s.card = i ∧ ∃ t ∈ F, s ⊆ t := by
  simp [cumulativeLevel, and_comm]

theorem levelFamily_subset_cumulativeLevel {n i : ℕ}
    {F : Finset (Finset (Fin n))} :
    levelFamily F i ⊆ cumulativeLevel F i := by
  intro s hs
  exact mem_cumulativeLevel.mpr
    ⟨(mem_levelFamily.mp hs).2, s, (mem_levelFamily.mp hs).1, Subset.rfl⟩

theorem cumulativeLevel_sized {n i : ℕ}
    {F : Finset (Finset (Fin n))} :
    (cumulativeLevel F i : Set (Finset (Fin n))).Sized i := by
  intro s hs
  exact (mem_cumulativeLevel.mp hs).1

theorem card_cumulativeLevel_le_choose {n i : ℕ}
    {F : Finset (Finset (Fin n))} :
    (cumulativeLevel F i).card ≤ n.choose i := by
  calc
    (cumulativeLevel F i).card ≤ (Finset.univ.powersetCard i).card :=
      card_le_card (filter_subset _ _)
    _ = n.choose i := by simp

/-- Taking one shadow step stays in the down-closure of the original family. -/
theorem shadow_cumulativeLevel_subset {n i : ℕ}
    {F : Finset (Finset (Fin n))} :
    Finset.shadow (cumulativeLevel F (i + 1)) ⊆ cumulativeLevel F i := by
  intro s hs
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_shadow_iff.mp hs
  obtain ⟨hu_card, t, htF, hut⟩ := mem_cumulativeLevel.mp hu
  apply mem_cumulativeLevel.mpr
  constructor
  · rw [card_erase_of_mem hx, hu_card]
    omega
  · exact ⟨t, htF, (Finset.erase_subset x u).trans hut⟩

/-- Antichain members on level `i` avoid the down-closure shadow from above. -/
theorem disjoint_levelFamily_shadow_cumulativeLevel
    {n i : ℕ} {F : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    Disjoint (levelFamily F i)
      (Finset.shadow (cumulativeLevel F (i + 1))) := by
  rw [Finset.disjoint_left]
  intro s hsF hsShadow
  obtain ⟨u, hu, x, hx, hsu⟩ := mem_shadow_iff.mp hsShadow
  obtain ⟨hu_card, t, htF, hut⟩ := mem_cumulativeLevel.mp hu
  have hs_member : s ∈ F := (mem_levelFamily.mp hsF).1
  have hst : s ⊆ t := by
    rw [← hsu]
    exact (Finset.erase_subset x u).trans hut
  have heq : s = t := hanti.eq hs_member htF hst
  have hs_card : s.card = i := (mem_levelFamily.mp hsF).2
  have ht_card_ge : i + 1 ≤ t.card := by
    rw [← hu_card]
    exact card_le_card hut
  rw [heq] at hs_card
  omega

/--
One necessary profile step: a level with at least `q` antichain members,
together with the shadow forced from above, consumes at least
`q + kkShadow` sets in the current cumulative level.
-/
theorem profile_step_le_cumulativeLevel
    {n i q : ℕ} {F : Finset (Finset (Fin n))}
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))))
    (hlevel : q ≤ (levelFamily F i).card) :
    q + kkShadow n (i + 1) (cumulativeLevel F (i + 1)).card ≤
      (cumulativeLevel F i).card := by
  have hshadow :
      kkShadow n (i + 1) (cumulativeLevel F (i + 1)).card ≤
        (Finset.shadow (cumulativeLevel F (i + 1))).card :=
    kkShadow_le_card_shadow cumulativeLevel_sized
  have hunion_subset :
      levelFamily F i ∪ Finset.shadow (cumulativeLevel F (i + 1)) ⊆
        cumulativeLevel F i :=
    union_subset levelFamily_subset_cumulativeLevel shadow_cumulativeLevel_subset
  have hunion_card := card_le_card hunion_subset
  rw [card_union_of_disjoint
    (disjoint_levelFamily_shadow_cumulativeLevel hanti)] at hunion_card
  omega

end Erdos776.KruskalKatona


/-!
# Sufficiency in the prescribed-profile criterion

Given a top-down cascade recurrence which fits inside every level of `Fin n`,
this file constructs the corresponding colex antichain.  Together with
`ProfileNecessity.lean`, this supplies both mathematical directions of the
squashed-antichain profile theorem used throughout the research package.
-/

namespace Erdos776.KruskalKatona

open Finset
open Erdos776.Antichain

/-- The colex initial segment represented by the canonical cascade of `m`. -/
noncomputable def canonicalFamily (n k m : ℕ) : Family (Fin n) :=
  finifyFamily n (cascadeFamily k (canonicalDigits k m))

theorem canonicalFamily_sized
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    (canonicalFamily n k m : Set (Finset (Fin n))).Sized k := by
  exact sized_finifyFamily
    (bounded_cascadeFamily_canonicalDigits hk hm)
    (sized_cascadeFamily (isCanonical_canonicalDigits hk))

@[simp] theorem card_canonicalFamily
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    (canonicalFamily n k m).card = m := by
  rw [canonicalFamily,
    card_finifyFamily (bounded_cascadeFamily_canonicalDigits hk hm),
    card_cascadeFamily (isCanonical_canonicalDigits hk),
    cascadeValue_canonicalDigits hk]

theorem canonicalFamily_isInitSeg
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    Finset.Colex.IsInitSeg (canonicalFamily n k m) k := by
  exact isInitSeg_finifyFamily
    (bounded_cascadeFamily_canonicalDigits hk hm)
    (isInitSeg_cascadeFamily (isCanonical_canonicalDigits hk))

@[simp] theorem card_shadow_canonicalFamily
    {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    (Finset.shadow (canonicalFamily n k m)).card = canonicalShadow k m := by
  rw [canonicalFamily,
    card_shadow_finifyFamily (bounded_cascadeFamily_canonicalDigits hk hm),
    card_shadow_cascadeFamily (isCanonical_canonicalDigits hk)]
  rfl

/-- Initial colex segments are ordered by their cardinalities. -/
theorem initSeg_subset_of_card_le
    {n k : ℕ} {A B : Family (Fin n)}
    (hA : Finset.Colex.IsInitSeg A k)
    (hB : Finset.Colex.IsInitSeg B k)
    (hcard : A.card ≤ B.card) : A ⊆ B := by
  rcases hA.total hB with hAB | hBA
  · exact hAB
  · have heq : B = A := eq_of_subset_of_card_le hBA hcard
    exact heq ▸ Subset.rfl

/--
`m` is the top-down cascade recurrence for profile `f` on levels `lo..hi`.
The zero at `hi+1` makes the top-level equation uniform with all other levels.
-/
def IsProfileRecurrence
    (n lo hi : ℕ) (f m : ℕ → ℕ) : Prop :=
  m (hi + 1) = 0 ∧
    (∀ i, lo ≤ i → i ≤ hi →
      m i = f i + canonicalShadow (i + 1) (m (i + 1))) ∧
    ∀ i, lo ≤ i → i ≤ hi + 1 → m i ≤ n.choose i

/-- The members selected at level `i` after excluding the shadow from above. -/
noncomputable def selectedLayer (n : ℕ) (m : ℕ → ℕ) (i : ℕ) :
    Family (Fin n) :=
  canonicalFamily n i (m i) \
    Finset.shadow (canonicalFamily n (i + 1) (m (i + 1)))

/-- One recurrence step says that the shadow from above lies in the next segment. -/
theorem shadow_canonicalFamily_subset
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {i : ℕ} (hloi : lo ≤ i) (hihi : i ≤ hi) :
    Finset.shadow (canonicalFamily n (i + 1) (m (i + 1))) ⊆
      canonicalFamily n i (m i) := by
  have hi1 : 1 ≤ i := hlo.trans hloi
  have hcap_i : m i ≤ n.choose i := hrec.2.2 i hloi (by omega)
  have hcap_next : m (i + 1) ≤ n.choose (i + 1) :=
    hrec.2.2 (i + 1) (by omega) (by omega)
  have hcurrent := canonicalFamily_isInitSeg hi1 hcap_i
  have hnext := canonicalFamily_isInitSeg (by omega : 1 ≤ i + 1) hcap_next
  have hshadow : Finset.Colex.IsInitSeg
      (Finset.shadow (canonicalFamily n (i + 1) (m (i + 1)))) i := by
    simpa using hnext.shadow
  apply initSeg_subset_of_card_le hshadow hcurrent
  rw [card_shadow_canonicalFamily (by omega) hcap_next,
    card_canonicalFamily hi1 hcap_i, hrec.2.1 i hloi hihi]
  omega

theorem selectedLayer_sized
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {i : ℕ} (hloi : lo ≤ i) (hihi : i ≤ hi) :
    (selectedLayer n m i : Set (Finset (Fin n))).Sized i := by
  intro s hs
  have hcap : m i ≤ n.choose i := hrec.2.2 i hloi (by omega)
  exact canonicalFamily_sized (hlo.trans hloi) hcap (mem_sdiff.mp hs).1

@[simp] theorem card_selectedLayer
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {i : ℕ} (hloi : lo ≤ i) (hihi : i ≤ hi) :
    (selectedLayer n m i).card = f i := by
  have hcap_i : m i ≤ n.choose i := hrec.2.2 i hloi (by omega)
  have hcap_next : m (i + 1) ≤ n.choose (i + 1) :=
    hrec.2.2 (i + 1) (by omega) (by omega)
  rw [selectedLayer, card_sdiff_of_subset
      (shadow_canonicalFamily_subset hlo hrec hloi hihi),
    card_canonicalFamily (hlo.trans hloi) hcap_i,
    card_shadow_canonicalFamily (by omega) hcap_next,
    hrec.2.1 i hloi hihi]
  omega

/-- The antichain assembled from all selected profile layers. -/
noncomputable def profileFamily
    (n lo hi : ℕ) (m : ℕ → ℕ) : Family (Fin n) :=
  (Finset.Icc lo hi).biUnion (selectedLayer n m)

@[simp] theorem mem_profileFamily
    {n lo hi : ℕ} {m : ℕ → ℕ} {s : Finset (Fin n)} :
    s ∈ profileFamily n lo hi m ↔
      ∃ i ∈ Finset.Icc lo hi, s ∈ selectedLayer n m i := by
  simp [profileFamily]

/--
If a set from a higher canonical segment contains a lower-sized set, the
lower set belongs to the corresponding lower canonical segment.
-/
theorem subset_mem_canonicalFamily
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {i j : ℕ} (hloi : lo ≤ i) (hij : i ≤ j) (hjhi : j ≤ hi + 1)
    {u v : Finset (Fin n)}
    (hucard : u.card = i) (hvcard : v.card = j)
    (huv : u ⊆ v) (hv : v ∈ canonicalFamily n j (m j)) :
    u ∈ canonicalFamily n i (m i) := by
  induction j, hij using Nat.le_induction generalizing v with
  | base =>
      have huv_eq : u = v := eq_of_subset_of_card_le huv (by omega)
      simpa [huv_eq] using hv
  | succ j hij ih =>
      obtain ⟨w, huw, hwv, hwcard⟩ :=
        exists_subsuperset_card_eq huv (by omega) (by omega : j ≤ v.card)
      have hwshadow : w ∈ Finset.shadow (canonicalFamily n (j + 1) (m (j + 1))) := by
        apply mem_shadow_iff_exists_mem_card_add_one.mpr
        exact ⟨v, hv, hwv, by omega⟩
      have hjlo : lo ≤ j := hloi.trans hij
      have hjhi' : j ≤ hi := by omega
      have hw : w ∈ canonicalFamily n j (m j) :=
        shadow_canonicalFamily_subset hlo hrec hjlo hjhi' hwshadow
      exact ih (by omega) hwcard huw hw

/-- The selected layers are pairwise incomparable. -/
theorem isSperner_profileFamily
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m) :
    IsSperner (profileFamily n lo hi m) := by
  intro a ha b hb hab hsub
  obtain ⟨i, hiIcc, hai⟩ := mem_profileFamily.mp ha
  obtain ⟨j, hjIcc, hbj⟩ := mem_profileFamily.mp hb
  have hiBounds : lo ≤ i ∧ i ≤ hi := Finset.mem_Icc.mp hiIcc
  have hjBounds : lo ≤ j ∧ j ≤ hi := Finset.mem_Icc.mp hjIcc
  have hacard : a.card = i :=
    selectedLayer_sized hlo hrec hiBounds.1 hiBounds.2 hai
  have hbcard : b.card = j :=
    selectedLayer_sized hlo hrec hjBounds.1 hjBounds.2 hbj
  have hij : i < j := by
    have hssub : a ⊂ b := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hab⟩
    exact hacard ▸ hbcard ▸ card_lt_card hssub
  obtain ⟨u, hau, hub, hucard⟩ :=
    exists_subsuperset_card_eq (n := i + 1) hsub
      (by omega) (by omega : i + 1 ≤ b.card)
  have hbM : b ∈ canonicalFamily n j (m j) := (mem_sdiff.mp hbj).1
  have huM : u ∈ canonicalFamily n (i + 1) (m (i + 1)) :=
    subset_mem_canonicalFamily (i := i + 1) (j := j)
      hlo hrec (by omega) (by omega) (by omega)
      hucard hbcard hub hbM
  have haShadow : a ∈ Finset.shadow (canonicalFamily n (i + 1) (m (i + 1))) := by
    apply mem_shadow_iff_exists_mem_card_add_one.mpr
    exact ⟨u, huM, hau, by omega⟩
  exact (mem_sdiff.mp hai).2 haShadow

theorem level_profileFamily
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {i : ℕ} (hloi : lo ≤ i) (hihi : i ≤ hi) :
    level (profileFamily n lo hi m) i = selectedLayer n m i := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsF, hscard⟩ := mem_level.mp hs
    obtain ⟨j, hjIcc, hsj⟩ := mem_profileFamily.mp hsF
    have hjBounds : lo ≤ j ∧ j ≤ hi := Finset.mem_Icc.mp hjIcc
    have hjcard : s.card = j :=
      selectedLayer_sized hlo hrec hjBounds.1 hjBounds.2 hsj
    have : j = i := by omega
    simpa [this] using hsj
  · intro hs
    apply mem_level.mpr
    refine ⟨mem_profileFamily.mpr ⟨i, mem_Icc.mpr ⟨hloi, hihi⟩, hs⟩, ?_⟩
    exact selectedLayer_sized hlo hrec hloi hihi hs

/-- Every member of the constructed family lies on one of the requested levels. -/
theorem profileFamily_card_mem_Icc
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m)
    {s : Finset (Fin n)} (hs : s ∈ profileFamily n lo hi m) :
    s.card ∈ Finset.Icc lo hi := by
  obtain ⟨i, hiIcc, hsi⟩ := mem_profileFamily.mp hs
  have hiBounds : lo ≤ i ∧ i ≤ hi := Finset.mem_Icc.mp hiIcc
  have hcard := selectedLayer_sized hlo hrec hiBounds.1 hiBounds.2 hsi
  simpa [hcard] using hiIcc

/--
The sufficiency direction of the prescribed-profile theorem: fitting the
canonical recurrence produces an actual antichain with exactly profile `f`.
-/
theorem profile_sufficiency
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (hlo : 1 ≤ lo) (hrec : IsProfileRecurrence n lo hi f m) :
    ∃ F : Family (Fin n),
      IsSperner F ∧
        (∀ i, lo ≤ i → i ≤ hi → (level F i).card = f i) ∧
        ∀ s ∈ F, s.card ∈ Finset.Icc lo hi := by
  refine ⟨profileFamily n lo hi m, isSperner_profileFamily hlo hrec, ?_, ?_⟩
  · intro i hloi hihi
    rw [level_profileFamily hlo hrec hloi hihi,
      card_selectedLayer hlo hrec hloi hihi]
  · exact fun s hs => profileFamily_card_mem_Icc hlo hrec hs

end Erdos776.KruskalKatona


/-!
# The prescribed-profile criterion

This file packages the generic necessity and sufficiency arguments into the
exact iff statement used in the manuscripts.  It concerns profiles supported
on a nonempty interval `lo..hi` with `lo ≥ 1`.
-/

namespace Erdos776.KruskalKatona

open Finset
open Erdos776.Antichain

/-- The exact top-down recurrence associated with a profile. -/
def profileDescending (f : ℕ → ℕ) (hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
      f (hi - d) +
        canonicalShadow (hi - d + 1) (profileDescending f hi d)

/-- Reindex the descending recurrence by the actual set-size level. -/
def profileChain (f : ℕ → ℕ) (hi i : ℕ) : ℕ :=
  profileDescending f hi (hi + 1 - i)

@[simp] theorem profileChain_top (f : ℕ → ℕ) (hi : ℕ) :
    profileChain f hi (hi + 1) = 0 := by
  simp [profileChain, profileDescending]

theorem profileChain_step (f : ℕ → ℕ) {hi i : ℕ} (hi_le : i ≤ hi) :
    profileChain f hi i =
      f i + canonicalShadow (i + 1) (profileChain f hi (i + 1)) := by
  have hdist : hi + 1 - i = (hi - i) + 1 := by omega
  have hlevel : hi - (hi - i) = i := by omega
  have hnext : hi + 1 - (i + 1) = hi - i := by omega
  rw [profileChain, hdist, profileDescending, hlevel]
  rw [profileChain, hnext]

theorem levelFamily_eq_level {n i : ℕ}
    (F : Finset (Finset (Fin n))) :
    levelFamily F i = Erdos776.Antichain.level F i := by
  rfl

/--
Generic necessity: every antichain carrying at least the proposed profile
forces every state of its canonical recurrence to fit inside the corresponding
level of `Fin n`.
-/
theorem profile_necessity
    {n lo hi : ℕ} {f m : ℕ → ℕ}
    (htop : m (hi + 1) = 0)
    (hstep : ∀ i, lo ≤ i → i ≤ hi →
      m i = f i + canonicalShadow (i + 1) (m (i + 1)))
    {F : Family (Fin n)}
    (hanti : IsSperner F)
    (hprofile : ∀ i, lo ≤ i → i ≤ hi → f i ≤ (level F i).card) :
    IsProfileRecurrence n lo hi f m := by
  have hcumulative :
      ∀ i, lo ≤ i → i ≤ hi + 1 →
        m i ≤ (cumulativeLevel F i).card := by
    intro i hloi hihi
    apply Erdos776.decreasingInduction'
        (P := fun k => m k ≤ (cumulativeLevel F k).card)
        (m := i) (n := hi + 1) ?_ hihi
    · rw [htop]
      omega
    · intro k hkhi hik ih
      have hlok : lo ≤ k := hloi.trans hik
      have hkhi' : k ≤ hi := by omega
      rw [hstep k hlok hkhi']
      have hmono := canonicalShadow_mono (k + 1) (by omega) ih
      have hcap : (cumulativeLevel F (k + 1)).card ≤
          n.choose (k + 1) := card_cumulativeLevel_le_choose
      have hshadowEq := kkShadow_eq_canonicalShadow (by omega) hcap
      have hlevel : f k ≤ (levelFamily F k).card := by
        rw [levelFamily_eq_level]
        exact hprofile k hlok hkhi'
      have hprofileStep := profile_step_le_cumulativeLevel hanti hlevel
      rw [hshadowEq] at hprofileStep
      exact (Nat.add_le_add_left hmono (f k)).trans hprofileStep
  refine ⟨htop, hstep, ?_⟩
  intro i hloi hihi
  exact (hcumulative i hloi hihi).trans card_cumulativeLevel_le_choose

/-- The canonical recurrence is feasible whenever the requested antichain exists. -/
theorem profileChain_isProfileRecurrence_of_antichain
    {n lo hi : ℕ} {f : ℕ → ℕ}
    {F : Family (Fin n)}
    (hanti : IsSperner F)
    (hprofile : ∀ i, lo ≤ i → i ≤ hi → f i ≤ (level F i).card) :
    IsProfileRecurrence n lo hi f (profileChain f hi) := by
  apply profile_necessity (profileChain_top f hi)
      (fun i _ hi_i => profileChain_step f hi_i) hanti hprofile

/--
The classical prescribed-profile criterion: an exact finite antichain profile
exists iff its top-down canonical recurrence fits in every level.
-/
theorem profile_criterion
    {n lo hi : ℕ} {f : ℕ → ℕ} (hlo : 1 ≤ lo) :
    (∃ F : Family (Fin n),
      IsSperner F ∧
        (∀ i, lo ≤ i → i ≤ hi → (level F i).card = f i) ∧
        ∀ s ∈ F, s.card ∈ Finset.Icc lo hi) ↔
      ∃ m : ℕ → ℕ, IsProfileRecurrence n lo hi f m := by
  constructor
  · rintro ⟨F, hanti, hprofile, hsupport⟩
    refine ⟨profileChain f hi,
      profileChain_isProfileRecurrence_of_antichain hanti ?_⟩
    intro i hloi hihi
    rw [hprofile i hloi hihi]
  · rintro ⟨m, hrec⟩
    exact profile_sufficiency hlo hrec

end Erdos776.KruskalKatona


/-!
# L4: the reverse-envelope argument

This file isolates the order-theoretic core of L4 from the binomial-cascade
calculations.  It proves that any monotone shadow operation satisfying the
displayed reverse steps forces every feasible recurrence below `Ghat`, which
contradicts the independently forced state at level `r - 2`.

The remaining cascade layer must prove `ReverseSteps` and `TopStepIdentities`
for the Kruskal--Katona shadow.  Keeping that interface explicit prevents a
numerical checker from being mistaken for a proof of the symbolic identities.
-/

namespace Erdos776.L4

/-- The bounding sequence `Ĝ` in `docs/L4_PROOF.md`. -/
def Ghat (r i : ℕ) : ℕ :=
  if i = 2 then
    (r + 4).choose 2
  else if i = 3 then
    (r + 3).choose 3 + 3
  else if i = 4 then
    (r + 2).choose 4 + (r + 1).choose 3 + 6
  else if i = 5 then
    (r + 2).choose 5 + r.choose 4 + (r - 1).choose 3 + 10
  else if i = 6 then
    (r + 2).choose 6 + r.choose 5 + (r - 2).choose 4 +
      (r - 3).choose 3 + 21
  else if i = 7 then
    (r + 2).choose 7 + r.choose 6 + (r - 2).choose 5 +
      (r - 4).choose 4 + (r - 5).choose 3 + 120
  else
    (r + 2).choose i + r.choose (i - 1) + (r - 2).choose (i - 2) +
      (r - 4).choose (i - 3) + (r - 5).choose (i - 4) +
      (23 : ℕ).choose (i - 5)

/-- The recurrence forced by feasibility of the L4 profile. -/
def IsL4Chain (shadow : ℕ → ℕ → ℕ) (r : ℕ) (c : ℕ → ℕ) : Prop :=
  c (r + 1) = r ∧
    ∀ i, 2 ≤ i → i ≤ r → c i = r + shadow (i + 1) (c (i + 1))

/-- The reverse-step inequalities called Lemma RS in the manuscript. -/
def ReverseSteps (shadow : ℕ → ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ i, 3 ≤ i → i ≤ r - 2 →
    Ghat r (i - 1) < r + shadow i (Ghat r i + 1)

/-- The closed form for the state forced three levels below the top. -/
def forcedTopValue (r : ℕ) : ℕ :=
  (r + 2).choose 4 + r.choose 3 + (r - 2).choose 2 + (3 * r - 9)

/-- The general formula for `Ĝ` specialized to the comparison level. -/
theorem ghat_at_top (r : ℕ) (hr : 29 ≤ r) :
    Ghat r (r - 2) =
      (r + 2).choose 4 + r.choose 3 + (r - 2).choose 2 +
        (r - 4) + (r - 5) + (23 : ℕ).choose (r - 7) := by
  have h4 : (r + 2).choose (r - 2) = (r + 2).choose 4 := by
    simpa only [show r + 2 - 4 = r - 2 by omega] using
      (Nat.choose_symm (n := r + 2) (k := 4) (by omega))
  have h3 : r.choose (r - 3) = r.choose 3 := by
    simpa only using (Nat.choose_symm (n := r) (k := 3) (by omega))
  have h2 : (r - 2).choose (r - 4) = (r - 2).choose 2 := by
    simpa only [show r - 2 - 2 = r - 4 by omega] using
      (Nat.choose_symm (n := r - 2) (k := 2) (by omega))
  have h1a : (r - 4).choose (r - 5) = r - 4 := by
    have hsym := Nat.choose_symm (n := r - 4) (k := 1) (by omega)
    rw [show r - 4 - 1 = r - 5 by omega] at hsym
    simpa using hsym
  have h1b : (r - 5).choose (r - 6) = r - 5 := by
    have hsym := Nat.choose_symm (n := r - 5) (k := 1) (by omega)
    rw [show r - 5 - 1 = r - 6 by omega] at hsym
    simpa using hsym
  simp only [Ghat, if_neg (show r - 2 ≠ 2 by omega),
    if_neg (show r - 2 ≠ 3 by omega), if_neg (show r - 2 ≠ 4 by omega),
    if_neg (show r - 2 ≠ 5 by omega), if_neg (show r - 2 ≠ 6 by omega),
    if_neg (show r - 2 ≠ 7 by omega)]
  rw [show r - 2 - 1 = r - 3 by omega,
    show r - 2 - 2 = r - 4 by omega,
    show r - 2 - 3 = r - 5 by omega,
    show r - 2 - 4 = r - 6 by omega,
    show r - 2 - 5 = r - 7 by omega,
    h4, h3, h2, h1a, h1b]

/-- The tapering corrector is strictly smaller than the final margin. -/
theorem corrector_lt_r (r : ℕ) (hr : 29 ≤ r) :
    (23 : ℕ).choose (r - 7) < r := by
  rcases lt_or_eq_of_le hr with hr' | rfl
  · by_cases h30 : r = 30
    · subst r
      simp
    · have hr31 : 31 ≤ r := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      omega
  · simp

/-- The final positive margin, including the exceptional cases 29 and 30. -/
theorem ghat_lt_forcedTopValue (r : ℕ) (hr : 29 ≤ r) :
    Ghat r (r - 2) < forcedTopValue r := by
  rw [ghat_at_top r hr]
  unfold forcedTopValue
  have hc := corrector_lt_r r hr
  omega

/-- Lemma L4-T, stated as the exact value needed by the envelope argument. -/
def ForcedTop (r : ℕ) (c : ℕ → ℕ) : Prop :=
  c (r - 2) = forcedTopValue r

/-- The state one level below the top, in the proof of Lemma L4-T. -/
def topRValue (r : ℕ) : ℕ :=
  (r + 2).choose 2 + (r - 1)

/-- The state two levels below the top, in the proof of Lemma L4-T. -/
def topRm1Value (r : ℕ) : ℕ :=
  (r + 2).choose (r - 1) + r.choose 2 + r

/--
The three concrete cascade evaluations used in Lemma L4-T.  This is a
deliberately narrow interface for the future numerical-cascade module.
-/
def TopStepIdentities (shadow : ℕ → ℕ → ℕ) (r : ℕ) : Prop :=
  shadow (r + 1) r = (r + 2).choose 2 - 1 ∧
  shadow r (topRValue r) = (r + 2).choose (r - 1) + r.choose 2 ∧
  shadow (r - 1) (topRm1Value r) =
    (r + 2).choose (r - 2) + r.choose (r - 3) +
      (r - 2).choose (r - 4) + (r - 4) + (r - 5)

/-- Lemma L4-T follows from its three explicit cascade evaluations. -/
theorem forcedTop_of_topStepIdentities
    (shadow : ℕ → ℕ → ℕ) (r : ℕ) (c : ℕ → ℕ)
    (hr : 15 ≤ r)
    (hchain : IsL4Chain shadow r c)
    (htop : TopStepIdentities shadow r) : ForcedTop r c := by
  have hcr : c r = topRValue r := by
    rw [hchain.2 r (by omega) (by omega), hchain.1, htop.1]
    unfold topRValue
    have hpos : 0 < (r + 2).choose 2 := Nat.choose_pos (by omega)
    omega
  have hcrm1 : c (r - 1) = topRm1Value r := by
    have hrec := hchain.2 (r - 1) (by omega) (by omega)
    rw [show r - 1 + 1 = r by omega, hcr, htop.2.1] at hrec
    unfold topRm1Value
    omega
  have hcrm2 := hchain.2 (r - 2) (by omega) (by omega)
  rw [show r - 2 + 1 = r - 1 by omega, hcrm1, htop.2.2] at hcrm2
  unfold ForcedTop forcedTopValue
  rw [hcrm2]
  have h4 : (r + 2).choose (r - 2) = (r + 2).choose 4 := by
    simpa only [show r + 2 - 4 = r - 2 by omega] using
      (Nat.choose_symm (n := r + 2) (k := 4) (by omega))
  have h3 : r.choose (r - 3) = r.choose 3 := by
    simpa only using (Nat.choose_symm (n := r) (k := 3) (by omega))
  have h2 : (r - 2).choose (r - 4) = (r - 2).choose 2 := by
    simpa only [show r - 2 - 2 = r - 4 by omega] using
      (Nat.choose_symm (n := r - 2) (k := 2) (by omega))
  rw [h4, h3, h2]
  omega

/--
Lemma IND from the paper.  Notice that this proof uses only monotonicity,
the recurrence, the level-2 capacity, and Lemma RS.
-/
theorem chain_le_ghat
    (shadow : ℕ → ℕ → ℕ) (r : ℕ) (c : ℕ → ℕ)
    (hmono : ∀ k, Monotone (shadow k))
    (hchain : IsL4Chain shadow r c)
    (hcapacity : c 2 ≤ (r + 4).choose 2)
    (hreverse : ReverseSteps shadow r) :
    ∀ i, 2 ≤ i → i ≤ r - 2 → c i ≤ Ghat r i := by
  intro i hi hir
  induction i, hi using Nat.le_induction with
  | base =>
      simpa [Ghat] using hcapacity
  | succ i hi ih =>
      have hir' : i ≤ r := by omega
      have hrec := hchain.2 i hi hir'
      have hrs : Ghat r i < r + shadow (i + 1) (Ghat r (i + 1) + 1) := by
        simpa using hreverse (i + 1) (by omega) (by omega)
      by_contra hnot
      have hlarge : Ghat r (i + 1) + 1 ≤ c (i + 1) := by omega
      have hshadow := hmono (i + 1) hlarge
      have : Ghat r i < c i := by
        rw [hrec]
        exact lt_of_lt_of_le hrs (Nat.add_le_add_left hshadow r)
      exact (Nat.not_lt_of_ge (ih (by omega))) this

/--
The final, short logical core of L4: the reverse envelope and the forced top
state are incompatible with level-2 capacity.
-/
theorem not_l4_chain_of_forcedTop_gt
    (shadow : ℕ → ℕ → ℕ) (r : ℕ)
    (hr : 4 ≤ r)
    (hmono : ∀ k, Monotone (shadow k))
    (hreverse : ReverseSteps shadow r)
    (htop : Ghat r (r - 2) < forcedTopValue r) :
    ¬ ∃ c : ℕ → ℕ,
      IsL4Chain shadow r c ∧
      c 2 ≤ (r + 4).choose 2 ∧
      ForcedTop r c := by
  rintro ⟨c, hchain, hcapacity, hforced⟩
  have hbound := chain_le_ghat shadow r c hmono hchain hcapacity hreverse
    (r - 2) (by omega) (by omega)
  unfold ForcedTop at hforced
  rw [hforced] at hbound
  exact (Nat.not_lt_of_ge hbound) htop

/-- L4's contradiction when Lemma L4-T is already available. -/
theorem not_l4_chain_with_forcedTop
    (shadow : ℕ → ℕ → ℕ) (r : ℕ)
    (hr : 29 ≤ r)
    (hmono : ∀ k, Monotone (shadow k))
    (hreverse : ReverseSteps shadow r) :
    ¬ ∃ c : ℕ → ℕ,
      IsL4Chain shadow r c ∧
      c 2 ≤ (r + 4).choose 2 ∧
      ForcedTop r c :=
  not_l4_chain_of_forcedTop_gt shadow r (by omega) hmono hreverse
    (ghat_lt_forcedTopValue r hr)

/--
L4's contradiction reduced exactly to monotonicity and the displayed cascade
evaluations (Lemma RS and the three top steps of Lemma L4-T).
-/
theorem not_l4_chain
    (shadow : ℕ → ℕ → ℕ) (r : ℕ)
    (hr : 29 ≤ r)
    (hmono : ∀ k, Monotone (shadow k))
    (hreverse : ReverseSteps shadow r)
    (htop : TopStepIdentities shadow r) :
    ¬ ∃ c : ℕ → ℕ,
      IsL4Chain shadow r c ∧
      c 2 ≤ (r + 4).choose 2 := by
  rintro ⟨c, hchain, hcapacity⟩
  exact not_l4_chain_with_forcedTop shadow r hr hmono hreverse
    ⟨c, hchain, hcapacity, forcedTop_of_topStepIdentities shadow r c (by omega) hchain htop⟩

end Erdos776.L4


/-!
# Cascade evaluations used by L4

This file instantiates the generic numerical Kruskal--Katona bridge with the
specific cascades in `docs/L4_PROOF.md`.
-/

namespace Erdos776.L4

open Erdos776.KruskalKatona

/-- The concrete numerical shadow on the `r+4` point ground set. -/
noncomputable def l4Shadow (r : ℕ) : ℕ → ℕ → ℕ :=
  kkShadow (r + 4)

theorem l4Shadow_mono (r : ℕ) : ∀ k, Monotone (l4Shadow r k) := by
  intro k
  exact kkShadow_mono (r + 4) k

private theorem top_step_one (r : ℕ) :
    l4Shadow r (r + 1) r = (r + 2).choose 2 - 1 := by
  let digits := diagonalDigits (r + 1) r
  have hcanon : IsCanonical (r + 1) digits :=
    isCanonical_diagonalDigits (by omega)
  have hbound : BoundedFamily (r + 4) (cascadeFamily (r + 1) digits) := by
    intro s hs
    apply mem_cascadeFamily_lt_of_digits_lt _ hs
    intro d hd
    exact (mem_diagonalDigits_le hd).trans_lt (by omega)
  have heval := kkShadow_eq_cascadeShadowValue hcanon hbound
  have hvalue : cascadeValue (r + 1) digits = r :=
    cascadeValue_diagonalDigits (by omega)
  have hshadow : cascadeShadowValue (r + 1) digits = (r + 2).choose 2 - 1 := by
    simpa [digits] using cascadeShadowValue_diagonalDigits_drop_one (r + 1)
  change kkShadow (r + 4) (r + 1) r = (r + 2).choose 2 - 1
  rw [hvalue, hshadow] at heval
  exact heval

private theorem top_step_two (r : ℕ) (hr : 2 ≤ r) :
    l4Shadow r r (topRValue r) =
      (r + 2).choose (r - 1) + r.choose 2 := by
  let digits := (r + 2) :: diagonalDigits (r - 1) (r - 1)
  have htail : IsCanonical (r - 1) (diagonalDigits (r - 1) (r - 1)) :=
    isCanonical_diagonalDigits le_rfl
  have hcanon : IsCanonical r digits := by
    rw [show r = (r - 1) + 1 by omega]
    rw [isCanonical_succ_cons]
    refine ⟨by omega, ?_, htail⟩
    intro d hd
    exact lt_of_le_of_lt (mem_diagonalDigits_le hd) (by omega)
  have hsym : (r + 2).choose r = (r + 2).choose 2 := by
    simpa only [show r + 2 - 2 = r by omega] using
      (Nat.choose_symm (n := r + 2) (k := 2) (by omega))
  have hvalue : cascadeValue r digits = topRValue r := by
    simp only [digits, cascadeValue_cons]
    rw [cascadeValue_diagonalDigits le_rfl, hsym]
    rfl
  have hshadow : cascadeShadowValue r digits =
      (r + 2).choose (r - 1) + r.choose 2 := by
    simp only [digits, cascadeShadowValue_cons]
    rw [show cascadeValue (r - 2) (diagonalDigits (r - 1) (r - 1)) =
        cascadeShadowValue (r - 1) (diagonalDigits (r - 1) (r - 1)) by rfl,
      cascadeShadowValue_diagonalDigits_full]
    congr 2
    omega
  have hcanon' : IsCanonical r ((r + 2) :: diagonalDigits (r - 1) (r - 1)) := by
    simpa [digits] using hcanon
  have heval := kkShadow_eq_cascadeShadowValue_of_head hcanon' (by omega : r + 2 < r + 4)
  change kkShadow (r + 4) r (topRValue r) =
    (r + 2).choose (r - 1) + r.choose 2
  rw [← hvalue]
  change kkShadow (r + 4) r (cascadeValue r ((r + 2) :: diagonalDigits (r - 1) (r - 1))) = _
  rw [heval]
  exact hshadow

private theorem top_five_canonical (r : ℕ) (hr : 15 ≤ r) :
    IsCanonical (r - 1) [r + 2, r, r - 2, r - 4, r - 5] := by
  rw [show r - 1 = (r - 2) + 1 by omega]
  rw [isCanonical_succ_cons]
  refine ⟨by omega, ?_, ?_⟩
  · simp
    omega
  rw [show r - 2 = (r - 3) + 1 by omega]
  rw [isCanonical_succ_cons]
  refine ⟨by omega, ?_, ?_⟩
  · simp
    omega
  rw [show r - 3 = (r - 4) + 1 by omega]
  rw [isCanonical_succ_cons]
  refine ⟨by omega, ?_, ?_⟩
  · simp
    omega
  rw [show r - 4 = (r - 5) + 1 by omega]
  rw [isCanonical_succ_cons]
  refine ⟨by omega, ?_, ?_⟩
  · simp
  rw [show r - 5 = (r - 6) + 1 by omega]
  rw [isCanonical_succ_cons]
  exact ⟨by omega, by simp, by simp⟩

private theorem top_step_three (r : ℕ) (hr : 15 ≤ r) :
    l4Shadow r (r - 1) (topRm1Value r) =
      (r + 2).choose (r - 2) + r.choose (r - 3) +
        (r - 2).choose (r - 4) + (r - 4) + (r - 5) := by
  let digits := [r + 2, r, r - 2, r - 4, r - 5]
  have hcanon : IsCanonical (r - 1) digits := top_five_canonical r hr
  have hr2 : r.choose (r - 2) = r.choose 2 := by
    simpa only using (Nat.choose_symm (n := r) (k := 2) (by omega))
  have hr3 : (r - 2).choose (r - 3) = r - 2 := by
    have hsym := Nat.choose_symm (n := r - 2) (k := 1) (by omega)
    rw [show r - 2 - 1 = r - 3 by omega] at hsym
    simpa using hsym
  have hr4 : (r - 4).choose (r - 5) = r - 4 := by
    have hsym := Nat.choose_symm (n := r - 4) (k := 1) (by omega)
    rw [show r - 4 - 1 = r - 5 by omega] at hsym
    simpa using hsym
  have hr5 : (r - 5).choose (r - 6) = r - 5 := by
    have hsym := Nat.choose_symm (n := r - 5) (k := 1) (by omega)
    rw [show r - 5 - 1 = r - 6 by omega] at hsym
    simpa using hsym
  have hvalue : cascadeValue (r - 1) digits = topRm1Value r := by
    simp only [digits, cascadeValue_cons, cascadeValue_nil]
    rw [show r - 1 - 1 = r - 2 by omega,
      show r - 2 - 1 = r - 3 by omega,
      show r - 3 - 1 = r - 4 by omega,
      show r - 4 - 1 = r - 5 by omega,
      hr2, hr3, Nat.choose_self, Nat.choose_self]
    unfold topRm1Value
    omega
  have hshadow : cascadeShadowValue (r - 1) digits =
      (r + 2).choose (r - 2) + r.choose (r - 3) +
        (r - 2).choose (r - 4) + (r - 4) + (r - 5) := by
    simp only [digits, cascadeShadowValue, cascadeValue_cons, cascadeValue_nil]
    rw [show r - 1 - 1 = r - 2 by omega,
      show r - 2 - 1 = r - 3 by omega,
      show r - 3 - 1 = r - 4 by omega,
      show r - 4 - 1 = r - 5 by omega,
      show r - 5 - 1 = r - 6 by omega,
      hr4, hr5]
    omega
  have hcanon' : IsCanonical (r - 1) [r + 2, r, r - 2, r - 4, r - 5] := by
    simpa [digits] using hcanon
  have heval := kkShadow_eq_cascadeShadowValue_of_head hcanon' (by omega : r + 2 < r + 4)
  change kkShadow (r + 4) (r - 1) (topRm1Value r) = _
  rw [← hvalue]
  change kkShadow (r + 4) (r - 1)
      (cascadeValue (r - 1) [r + 2, r, r - 2, r - 4, r - 5]) = _
  rw [heval]
  exact hshadow

/-- The three exact top cascade evaluations in Lemma L4-T. -/
theorem l4_topStepIdentities (r : ℕ) (hr : 29 ≤ r) :
    TopStepIdentities (l4Shadow r) r := by
  exact ⟨top_step_one r, top_step_two r (by omega), top_step_three r (by omega)⟩

end Erdos776.L4


/-!
# The reverse-step cascade calculations in L4
-/

namespace Erdos776.L4

open Erdos776.KruskalKatona

private theorem l4Shadow_eval
    {r k a m q : ℕ} {digits : List ℕ}
    (hcanon : IsCanonical k (a :: digits))
    (ha : a < r + 4)
    (hvalue : cascadeValue k (a :: digits) = m)
    (hshadow : cascadeShadowValue k (a :: digits) = q) :
    l4Shadow r k m = q := by
  have heval := kkShadow_eq_cascadeShadowValue_of_head hcanon ha
  rw [hvalue, hshadow] at heval
  exact heval

private theorem reverse_shadow_3 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 3 (Ghat r 3 + 1) = (r + 3).choose 2 + 3 + 1 := by
  apply l4Shadow_eval (a := r + 3) (digits := [3, 1])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
  · simp [cascadeShadowValue, cascadeValue]

private theorem reverse_step_3 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 2 < r + l4Shadow r 3 (Ghat r 3 + 1) := by
  rw [reverse_shadow_3 r hr]
  have hp : (r + 4).choose 2 = r + 3 + (r + 3).choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (r + 3) 1
  simp only [Ghat, if_pos]
  omega

private theorem reverse_shadow_4 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 4 (Ghat r 4 + 1) =
      (r + 2).choose 3 + (r + 1).choose 2 + 4 + 1 := by
  apply l4Shadow_eval (a := r + 2) (digits := [r + 1, 4, 1])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
    norm_num [Nat.choose]
    omega
  · simp [cascadeShadowValue, cascadeValue]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_4 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 3 < r + l4Shadow r 4 (Ghat r 4 + 1) := by
  rw [reverse_shadow_4 r hr]
  have hp3 : (r + 3).choose 3 = (r + 2).choose 2 + (r + 2).choose 3 := by
    simpa using Nat.choose_succ_succ (r + 2) 2
  have hp2 : (r + 2).choose 2 = r + 1 + (r + 1).choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (r + 1) 1
  simp [Ghat]
  omega

private theorem reverse_shadow_5 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 5 (Ghat r 5 + 1) =
      (r + 2).choose 4 + r.choose 3 + (r - 1).choose 2 + 5 + 1 := by
  apply l4Shadow_eval (a := r + 2) (digits := [r, r - 1, 5, 1])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
    norm_num [Nat.choose]
    omega
  · simp [cascadeShadowValue, cascadeValue]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_5 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 4 < r + l4Shadow r 5 (Ghat r 5 + 1) := by
  rw [reverse_shadow_5 r hr]
  have hp3 : (r + 1).choose 3 = r.choose 2 + r.choose 3 := by
    simpa using Nat.choose_succ_succ r 2
  have hp2 : r.choose 2 = r - 1 + (r - 1).choose 2 := by
    simpa only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega,
      Nat.choose_one_right] using Nat.choose_succ_succ (r - 1) 1
  simp [Ghat]
  omega

private theorem reverse_shadow_6 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 6 (Ghat r 6 + 1) =
      (r + 2).choose 5 + r.choose 4 + (r - 2).choose 3 +
        (r - 3).choose 2 + 7 + 1 := by
  apply l4Shadow_eval (a := r + 2) (digits := [r, r - 2, r - 3, 7, 1])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
    norm_num [Nat.choose]
    omega
  · simp [cascadeShadowValue, cascadeValue]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_6 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 5 < r + l4Shadow r 6 (Ghat r 6 + 1) := by
  rw [reverse_shadow_6 r hr]
  have hp3 : (r - 1).choose 3 = (r - 2).choose 2 + (r - 2).choose 3 := by
    simpa only [Nat.succ_eq_add_one, show r - 2 + 1 = r - 1 by omega] using
      Nat.choose_succ_succ (r - 2) 2
  have hp2 : (r - 2).choose 2 = r - 3 + (r - 3).choose 2 := by
    simpa [Nat.choose_one_right, show r - 3 + 1 = r - 2 by omega] using
      Nat.choose_succ_succ (r - 3) 1
  simp [Ghat]
  omega

private theorem reverse_shadow_7 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 7 (Ghat r 7 + 1) =
      (r + 2).choose 6 + r.choose 5 + (r - 2).choose 4 +
        (r - 4).choose 3 + (r - 5).choose 2 + 16 + 1 := by
  apply l4Shadow_eval (a := r + 2)
      (digits := [r, r - 2, r - 4, r - 5, 16, 1])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
    norm_num [Nat.choose]
    omega
  · simp [cascadeShadowValue, cascadeValue]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_7 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 6 < r + l4Shadow r 7 (Ghat r 7 + 1) := by
  rw [reverse_shadow_7 r hr]
  have hp3 : (r - 3).choose 3 = (r - 4).choose 2 + (r - 4).choose 3 := by
    simpa only [Nat.succ_eq_add_one, show r - 4 + 1 = r - 3 by omega] using
      Nat.choose_succ_succ (r - 4) 2
  have hp2 : (r - 4).choose 2 = r - 5 + (r - 5).choose 2 := by
    simpa [Nat.choose_one_right, show r - 5 + 1 = r - 4 by omega] using
      Nat.choose_succ_succ (r - 5) 1
  simp [Ghat]
  omega

private theorem reverse_shadow_8 (r : ℕ) (hr : 29 ≤ r) :
    l4Shadow r 8 (Ghat r 8 + 1) =
      (r + 2).choose 7 + r.choose 6 + (r - 2).choose 5 +
        (r - 4).choose 4 + (r - 5).choose 3 + (23 : ℕ).choose 2 + 2 := by
  apply l4Shadow_eval (a := r + 2)
      (digits := [r, r - 2, r - 4, r - 5, 23, 2])
  · simp [IsCanonical]
    omega
  · omega
  · simp [Ghat, cascadeValue]
    norm_num [Nat.choose]
    omega
  · simp [cascadeShadowValue, cascadeValue]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_8 (r : ℕ) (hr : 29 ≤ r) :
    Ghat r 7 < r + l4Shadow r 8 (Ghat r 8 + 1) := by
  rw [reverse_shadow_8 r hr]
  simp [Ghat]
  norm_num [Nat.choose]
  omega

private theorem canonical_seven
    {k a b c d e f g : ℕ}
    (hk : 7 ≤ k)
    (ha : k ≤ a) (hb : k - 1 ≤ b) (hc : k - 2 ≤ c)
    (hd : k - 3 ≤ d) (he : k - 4 ≤ e) (hf : k - 5 ≤ f)
    (hg : k - 6 ≤ g)
    (hab : b < a) (hbc : c < b) (hcd : d < c)
    (hde : e < d) (hef : f < e) (hfg : g < f) :
    IsCanonical k [a, b, c, d, e, f, g] := by
  apply (isCanonical_cons_of_pos (by omega)).2
  refine ⟨ha, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 1)).2
  refine ⟨hb, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 2)).2
  refine ⟨hc, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 3)).2
  refine ⟨hd, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 4)).2
  refine ⟨he, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 5)).2
  refine ⟨hf, by simpa, ?_⟩
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 6)).2
  exact ⟨hg, by simp, by simp⟩

private theorem reverse_shadow_9_28
    (r i : ℕ) (hr : 29 ≤ r) (hi9 : 9 ≤ i) (hi28 : i ≤ 28) :
    l4Shadow r i (Ghat r i + 1) =
      (r + 2).choose (i - 1) + r.choose (i - 2) +
        (r - 2).choose (i - 3) + (r - 4).choose (i - 4) +
        (r - 5).choose (i - 5) + (23 : ℕ).choose (i - 6) + (i - 6) := by
  have hcanon :
      IsCanonical i [r + 2, r, r - 2, r - 4, r - 5, 23, i - 6] := by
    apply canonical_seven (by omega) <;> omega
  have hlast : (i - 6).choose (i - 7) = i - 6 := by
    simpa only [show i - 6 - 1 = i - 7 by omega, Nat.choose_one_right] using
      (Nat.choose_symm (n := i - 6) (k := 1) (by omega))
  apply l4Shadow_eval (a := r + 2)
      (digits := [r, r - 2, r - 4, r - 5, 23, i - 6])
  · exact hcanon
  · omega
  · simp only [cascadeValue_cons, cascadeValue_nil]
    simp only [Ghat, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
      if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
      if_neg (show i ≠ 6 by omega), if_neg (show i ≠ 7 by omega)]
    rw [show i - 1 - 1 = i - 2 by omega,
      show i - 2 - 1 = i - 3 by omega,
      show i - 3 - 1 = i - 4 by omega,
      show i - 4 - 1 = i - 5 by omega,
      show i - 5 - 1 = i - 6 by omega,
      Nat.choose_self]
    omega
  · simp only [cascadeShadowValue, cascadeValue_cons, cascadeValue_nil]
    rw [show i - 1 - 1 = i - 2 by omega,
      show i - 2 - 1 = i - 3 by omega,
      show i - 3 - 1 = i - 4 by omega,
      show i - 4 - 1 = i - 5 by omega,
      show i - 5 - 1 = i - 6 by omega,
      show i - 6 - 1 = i - 7 by omega, hlast]
    omega

private theorem reverse_step_9_28
    (r i : ℕ) (hr : 29 ≤ r) (hi9 : 9 ≤ i) (hi28 : i ≤ 28) :
    Ghat r (i - 1) < r + l4Shadow r i (Ghat r i + 1) := by
  rw [reverse_shadow_9_28 r i hr hi9 hi28]
  simp only [Ghat, if_neg (show i - 1 ≠ 2 by omega),
    if_neg (show i - 1 ≠ 3 by omega), if_neg (show i - 1 ≠ 4 by omega),
    if_neg (show i - 1 ≠ 5 by omega), if_neg (show i - 1 ≠ 6 by omega),
    if_neg (show i - 1 ≠ 7 by omega)]
  rw [show i - 1 - 1 = i - 2 by omega,
    show i - 1 - 2 = i - 3 by omega,
    show i - 1 - 3 = i - 4 by omega,
    show i - 1 - 4 = i - 5 by omega,
    show i - 1 - 5 = i - 6 by omega]
  omega

private theorem canonical_six
    {k a b c d e f : ℕ}
    (hk : 6 ≤ k)
    (ha : k ≤ a) (hb : k - 1 ≤ b) (hc : k - 2 ≤ c)
    (hd : k - 3 ≤ d) (he : k - 4 ≤ e) (hf : k - 5 ≤ f)
    (hab : b < a) (hbc : c < b) (hcd : d < c)
    (hde : e < d) (hef : f < e) :
    IsCanonical k [a, b, c, d, e, f] := by
  apply (isCanonical_cons_of_pos (by omega)).2
  refine ⟨ha, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 1)).2
  refine ⟨hb, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 2)).2
  refine ⟨hc, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 3)).2
  refine ⟨hd, ?_, ?_⟩
  · simp
    omega
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 4)).2
  refine ⟨he, by simpa, ?_⟩
  apply (isCanonical_cons_of_pos (by omega : 0 < k - 5)).2
  exact ⟨hf, by simp, by simp⟩

private theorem reverse_shadow_29 (r : ℕ) (hr : 31 ≤ r) :
    l4Shadow r 29 (Ghat r 29 + 1) =
      (r + 2).choose 28 + r.choose 27 + (r - 2).choose 26 +
        (r - 4).choose 25 + (r - 5).choose 24 + 24 := by
  have hcanon : IsCanonical 29 [r + 2, r, r - 2, r - 4, r - 5, 24] := by
    apply canonical_six <;> omega
  have hlast : (24 : ℕ).choose 23 = 24 := by
    norm_num [Nat.choose]
  apply l4Shadow_eval (a := r + 2)
      (digits := [r, r - 2, r - 4, r - 5, 24])
  · exact hcanon
  · omega
  · simp only [cascadeValue_cons, cascadeValue_nil]
    simp only [Ghat, if_neg (by decide : 29 ≠ 2), if_neg (by decide : 29 ≠ 3),
      if_neg (by decide : 29 ≠ 4), if_neg (by decide : 29 ≠ 5),
      if_neg (by decide : 29 ≠ 6), if_neg (by decide : 29 ≠ 7)]
    norm_num [Nat.choose]
    omega
  · simp only [cascadeShadowValue, cascadeValue_cons, cascadeValue_nil]
    norm_num [Nat.choose]
    omega

private theorem reverse_step_29 (r : ℕ) (hr : 31 ≤ r) :
    Ghat r 28 < r + l4Shadow r 29 (Ghat r 29 + 1) := by
  rw [reverse_shadow_29 r hr]
  norm_num [Ghat, Nat.choose]
  omega

private theorem reverse_shadow_ge_30
    (r i : ℕ) (hi : 30 ≤ i) (hir : i ≤ r - 2) :
    l4Shadow r i (Ghat r i + 1) =
      (r + 2).choose (i - 1) + r.choose (i - 2) +
        (r - 2).choose (i - 3) + (r - 4).choose (i - 4) +
        (r - 5).choose (i - 5) + (i - 5) := by
  have hcanon :
      IsCanonical i [r + 2, r, r - 2, r - 4, r - 5, i - 5] := by
    apply canonical_six <;> omega
  have hlast : (i - 5).choose (i - 6) = i - 5 := by
    simpa only [show i - 5 - 1 = i - 6 by omega, Nat.choose_one_right] using
      (Nat.choose_symm (n := i - 5) (k := 1) (by omega))
  have hzero : (23 : ℕ).choose (i - 5) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  apply l4Shadow_eval (a := r + 2)
      (digits := [r, r - 2, r - 4, r - 5, i - 5])
  · exact hcanon
  · omega
  · simp only [cascadeValue_cons, cascadeValue_nil]
    simp only [Ghat, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
      if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
      if_neg (show i ≠ 6 by omega), if_neg (show i ≠ 7 by omega)]
    rw [show i - 1 - 1 = i - 2 by omega,
      show i - 2 - 1 = i - 3 by omega,
      show i - 3 - 1 = i - 4 by omega,
      show i - 4 - 1 = i - 5 by omega,
      Nat.choose_self, hzero]
    omega
  · simp only [cascadeShadowValue, cascadeValue_cons, cascadeValue_nil]
    rw [show i - 1 - 1 = i - 2 by omega,
      show i - 2 - 1 = i - 3 by omega,
      show i - 3 - 1 = i - 4 by omega,
      show i - 4 - 1 = i - 5 by omega,
      show i - 5 - 1 = i - 6 by omega, hlast]
    omega

private theorem reverse_step_ge_30
    (r i : ℕ) (hi : 30 ≤ i) (hir : i ≤ r - 2) :
    Ghat r (i - 1) < r + l4Shadow r i (Ghat r i + 1) := by
  rw [reverse_shadow_ge_30 r i hi hir]
  have hzero : (23 : ℕ).choose (i - 6) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp only [Ghat, if_neg (show i - 1 ≠ 2 by omega),
    if_neg (show i - 1 ≠ 3 by omega), if_neg (show i - 1 ≠ 4 by omega),
    if_neg (show i - 1 ≠ 5 by omega), if_neg (show i - 1 ≠ 6 by omega),
    if_neg (show i - 1 ≠ 7 by omega)]
  rw [show i - 1 - 1 = i - 2 by omega,
    show i - 1 - 2 = i - 3 by omega,
    show i - 1 - 3 = i - 4 by omega,
    show i - 1 - 4 = i - 5 by omega,
    show i - 1 - 5 = i - 6 by omega, hzero]
  omega

/-- Every reverse-step inequality in Lemma RS for the concrete shadow. -/
theorem l4_reverseSteps (r : ℕ) (hr : 29 ≤ r) :
    ReverseSteps (l4Shadow r) r := by
  intro i hi hir
  by_cases hi8 : i ≤ 8
  · have hcases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reverse_step_3 r hr
    · exact reverse_step_4 r hr
    · exact reverse_step_5 r hr
    · exact reverse_step_6 r hr
    · exact reverse_step_7 r hr
    · exact reverse_step_8 r hr
  · have hi9 : 9 ≤ i := by omega
    by_cases hi28 : i ≤ 28
    · exact reverse_step_9_28 r i hr hi9 hi28
    · by_cases hi29 : i = 29
      · subst i
        exact reverse_step_29 r (by omega)
      · exact reverse_step_ge_30 r i (by omega) hir

/--
The fully concrete recurrence form of L4.  All monotonicity, reverse-step and
top-step premises of `not_l4_chain` have now been discharged.
-/
theorem l4_no_recurrence (r : ℕ) (hr : 29 ≤ r) :
    ¬ ∃ c : ℕ → ℕ,
      IsL4Chain (l4Shadow r) r c ∧
      c 2 ≤ (r + 4).choose 2 :=
  not_l4_chain (l4Shadow r) r hr (l4Shadow_mono r)
    (l4_reverseSteps r hr) (l4_topStepIdentities r hr)

end Erdos776.L4


/-!
# The semantic L4 theorem

This file turns the numerical recurrence contradiction into a theorem about
actual antichains.  `HasL4MultiplicityProfile r F` says that `F` is an
antichain with at least `r` members on every level `2, ..., r+1`.
-/

namespace Erdos776.L4

open Finset
open Erdos776.KruskalKatona

/-- An antichain carrying the level multiplicities ruled out by L4. -/
def HasL4MultiplicityProfile {n : ℕ} (r : ℕ)
    (F : Finset (Finset (Fin n))) : Prop :=
  IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))) ∧
    ∀ i, 2 ≤ i → i ≤ r + 1 → r ≤ (levelFamily F i).card

/-- Build the exact top-down numerical recurrence, indexed by distance from the top. -/
def l4DescendingChain (shadow : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | d + 1 => r + shadow (r + 1 - d) (l4DescendingChain shadow r d)

/-- The recurrence indexed by its set-size level. -/
def l4ProfileChain (shadow : ℕ → ℕ → ℕ) (r i : ℕ) : ℕ :=
  l4DescendingChain shadow r (r + 1 - i)

theorem isL4Chain_l4ProfileChain (shadow : ℕ → ℕ → ℕ) (r : ℕ) :
    IsL4Chain shadow r (l4ProfileChain shadow r) := by
  constructor
  · simp [l4ProfileChain, l4DescendingChain]
  · intro i hi hir
    have hdist : r + 1 - i = (r - i) + 1 := by omega
    have hlevel : r + 1 - (r - i) = i + 1 := by omega
    have hnext : r + 1 - (i + 1) = r - i := by omega
    rw [l4ProfileChain, hdist, l4DescendingChain, hlevel]
    rw [l4ProfileChain, hnext]

/--
The necessary half of the profile criterion, specialized to the constant L4
profile but valid on an arbitrary finite ground set.
-/
theorem l4_profile_forces_recurrence
    {n r : ℕ} {F : Finset (Finset (Fin n))}
    (hr : 2 ≤ r) (hF : HasL4MultiplicityProfile r F) :
    ∃ c : ℕ → ℕ,
      IsL4Chain (kkShadow n) r c ∧ c 2 ≤ n.choose 2 := by
  let c : ℕ → ℕ := l4ProfileChain (kkShadow n) r
  have hchain : IsL4Chain (kkShadow n) r c := by
    exact isL4Chain_l4ProfileChain (kkShadow n) r
  have hcumulative :
      ∀ i, 2 ≤ i → i ≤ r + 1 →
        c i ≤ (cumulativeLevel F i).card := by
    intro i hi hir
    have hstep : ∀ d k, 2 ≤ k → k + d = r + 1 → c k ≤ (cumulativeLevel F k).card := by
      intro d
      induction d with
      | zero =>
        intro k _ hk
        have hkeq : k = r + 1 := by omega
        subst hkeq
        calc
          c (r + 1) = r := hchain.1
          _ ≤ (levelFamily F (r + 1)).card := hF.2 (r + 1) (by omega) (by omega)
          _ ≤ (cumulativeLevel F (r + 1)).card :=
            card_le_card levelFamily_subset_cumulativeLevel
      | succ d ih =>
        intro k hk2 hkd
        have hkle : k ≤ r := by omega
        rw [hchain.2 k hk2 hkle]
        calc
          r + kkShadow n (k + 1) (c (k + 1)) ≤
              r + kkShadow n (k + 1) (cumulativeLevel F (k + 1)).card :=
            Nat.add_le_add_left (kkShadow_mono n (k + 1) (ih (k + 1) (by omega) (by omega))) r
          _ ≤ (cumulativeLevel F k).card :=
            profile_step_le_cumulativeLevel hF.1 (hF.2 k hk2 (by omega))
    exact hstep (r + 1 - i) i hi (by omega)
  refine ⟨c, hchain, ?_⟩
  exact (hcumulative 2 le_rfl (by omega)).trans card_cumulativeLevel_le_choose

/--
**Theorem L4.** On `r+4` points there is no antichain containing at least
`r` sets of every size from `2` through `r+1`, for any `r ≥ 29`.
-/
theorem l4_multiplicity_profile_infeasible (r : ℕ) (hr : 29 ≤ r) :
    ¬ ∃ F : Finset (Finset (Fin (r + 4))),
      HasL4MultiplicityProfile r F := by
  rintro ⟨F, hF⟩
  obtain ⟨c, hchain, hcapacity⟩ :=
    l4_profile_forces_recurrence (F := F) (by omega) hF
  apply l4_no_recurrence r hr
  exact ⟨c, by simpa [l4Shadow] using hchain, hcapacity⟩

end Erdos776.L4
