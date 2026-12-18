import Mathlib
import Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237.Finish

/- Apache-2.0. Adapted from @cole-dav (with Claude, Anthropic), proofs/oeis-a391791.lean
   https://github.com/lefttosolve2/open-math-agents/pull/303798
   Revision feee5fdc907397d1ea23ba0af4b26662b798923f. Original disproof by @cole-dav.
   Changes by Lucifer-St with Codex for Goldbach: separate modules, local game definition,
   formatting and version adjustments, and a List to Finset equivalence proof at the entry.
   Problem by Ruediger Jehn, OEIS A391791. Platform statement adapted from
   The Formal Conjectures Authors, FormalConjectures/OEIS/391791.lean (Apache-2.0).
-/

/- Notice for the adapted proof in the accompanying modules
   Left to Solve (https://lefttosolve.com)
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Copyright The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE. Proof credit: @cole-dav.
   Upstream disclosure: extensive assistance from Claude (Anthropic).
   The upstream author reports no human expert review.
-/

namespace Opening391791
open OMA.S_oeis_a391791 (U Z1)

def cont : ℕ → List ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ) (fun _ x y => max x y)
    (fun _ prev coins x y =>
      let best := fun chosen other : ℕ =>
        (coins.map fun c => prev (coins.erase c) (chosen+c) other).foldl max 0
      best x y + best y x)

def bag (n : ℕ) := (List.range n).map Nat.succ

def score (n c : ℕ) :=
  if c ∈ bag n then cont (n - 1) ((bag n).erase c) c 0 else 0

lemma fold_sup (s : List ℕ) (f : ℕ → ℕ) (b : ℕ) :
    (s.map f).foldl max b = max b (s.toFinset.sup f) := by
  induction s generalizing b with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert]
    exact max_assoc _ _ _

lemma erase_eq (s : List ℕ) (hs : s.Nodup) (c : ℕ) :
    (s.erase c).toFinset = s.toFinset.erase c := by
  rw [← List.toFinset_eq (hs.erase c), ← List.toFinset_eq hs]
  apply Finset.eq_of_veq
  rfl

lemma cont_eq (k : ℕ) (s : List ℕ) (hs : s.Nodup) (x y : ℕ) :
    cont k s x y = U k s.toFinset x y := by
  induction k generalizing s x y with
  | zero => simp [cont, U]
  | succ k ih =>
    change (s.map (fun c => cont k (s.erase c) (x+c) y)).foldl max 0 +
      (s.map (fun c => cont k (s.erase c) (y+c) x)).foldl max 0 = _
    rw [fold_sup, fold_sup, Nat.zero_max, Nat.zero_max, U]
    congr 1
    · apply congrArg s.toFinset.sup
      funext c
      rw [ih _ (hs.erase c), erase_eq _ hs]
    · apply congrArg s.toFinset.sup
      funext c
      rw [ih _ (hs.erase c), erase_eq _ hs, Z1]

lemma bag_eq (n : ℕ) : (bag n).toFinset = Finset.Icc 1 n := by
  ext i
  simp only [bag, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨i-1, by omega, by omega⟩

lemma score_eq {n c : ℕ} (hc : c ∈ Finset.Icc 1 n) :
    score n c = U (n-1) ((Finset.Icc 1 n).erase c) c 0 := by
  have hd : (bag n).Nodup := List.nodup_range.map Nat.succ_injective
  have hm : c ∈ bag n := List.mem_toFinset.mp (by rw [bag_eq]; exact hc)
  rw [score, ite_eq_left hm, cont_eq _ _ (hd.erase c), erase_eq _ hd, bag_eq]

end Opening391791

open Opening391791

theorem Conjectures.Cuts.Refute2c41be6408eb73b2ab9e9237 : ¬ (by
  classical
  exact
    let continuation : ℕ → List ℕ → ℕ → ℕ → ℕ :=
      Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ) (fun _ x y => max x y)
        (fun _ prev coins x y =>
          let best := fun chosen other : ℕ => (coins.map fun c => prev (coins.erase c) (chosen+c) other).foldl max 0
          best x y + best y x)
    let openingScore (n c : ℕ) : ℕ :=
      let coins := (List.range n).map Nat.succ
      if c ∈ coins then continuation (n - 1) (coins.erase c) c 0 else 0
    let a (n : ℕ) : ℕ := (((List.range n).map Nat.succ).map (openingScore n)).foldl max 0
    ∀ (n : ℕ) (hn : 9 < n), openingScore n ((n + 3) / 2) = a n) := by
  intro h
  apply TwoBasket.conjecture_false
  intro n hn c hc
  have hm : (n+3)/2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by omega)
  rw [← score_eq hc, ← score_eq hm]
  have he : score n ((n+3)/2) = ((bag n).map (score n)).foldl max 0 := h n hn
  rw [he, fold_sup, Nat.zero_max, bag_eq]
  exact Finset.le_sup (f := score n) hc
