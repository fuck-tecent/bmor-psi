import Mathlib

namespace FourOrbit
open Finset Relation
def jump (d : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ i ∈ range d, ∃ s ∈ ({1,d-1} : Finset ℕ),
    let j := (i+s) % d
    let z := (j+s) % d
    i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)

abbrev R (d : ℕ) := ReflTransGen (jump d)
def nextTo (d i j : ℕ) := i+1 = j ∨ (i+1 = d ∧ j = 0)

theorem mods {d i j : ℕ} (a : i < d) (b : j < d) (h : nextTo d i j) :
    (i+1) % d = j ∧ (j+(d-1)) % d = i := by
  rcases h with h|⟨h,rfl⟩
  · rw [h, Nat.mod_eq_of_lt b, show j+(d-1) = i+d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt a]
    exact ⟨rfl,rfl⟩
  · rw [h, Nat.mod_self, zero_add, show d-1 = i by omega, Nat.mod_eq_of_lt a]
    exact ⟨rfl,rfl⟩

theorem step {d : ℕ} {A B : Finset ℕ} (i j z : ℕ)
    (hi : i < d) (hj : j < d) (hz : z < d)
    (h : (nextTo d i j ∧ nextTo d j z) ∨ (nextTo d j i ∧ nextTo d z j))
    (ha : i ∈ A ∧ j ∈ A ∧ z ∉ A) (hb : B = insert z ((A.erase i).erase j)) :
    R d A B := by
  apply ReflTransGen.single
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨i,mem_range.mpr hi,1,by simp,?_⟩
    dsimp only
    rw [(mods hi hj u).1,(mods hj hz v).1]
    exact ⟨ha.1,ha.2.1,ha.2.2,hb⟩
  · refine ⟨i,mem_range.mpr hi,d-1,by simp,?_⟩
    dsimp only
    rw [(mods hj hi u).2,(mods hz hj v).2]
    exact ⟨ha.1,ha.2.1,ha.2.2,hb⟩


theorem sweep (d x b : ℕ) (h : b+1 < d) (l : x+2 ≤ b) (e : b % 2 = x % 2) :
    R d (insert (b+1) (Ico x b)) {x+2,x+3} := by
  by_cases q : b = x+2
  · subst b
    refine step x (x+1) (x+2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert (b+1) (insert b (Ico x (b-2))) : Finset ℕ)) ?_ ?_
  · refine step (b-2) (b-1) (b) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans ?_ (sweep d x (b-2) (by omega) (by omega) (by omega))
  refine step (b+1) (b) (b-1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
termination_by b
decreasing_by omega
theorem march (d x : ℕ) (l : 1 ≤ x) (h : x+3 ≤ d) (e : (d-x) % 2 = 1) :
    R d (insert 0 (insert x (Ico (x+2) d))) {d-1} := by
  by_cases q : d = x+3
  · refine ReflTransGen.trans (b := ({x,x+1} : Finset ℕ)) ?_ ?_
    · refine step 0 (x+2) (x+1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
      · simp <;> omega
      · ext t; simp <;> omega
    · refine step x (x+1) (x+2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
      · simp <;> omega
      · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert 0 (insert x (insert (x+1) (Ico (x+4) d))) : Finset ℕ)) ?_ ?_
  · refine step (x+3) (x+2) (x+1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans ?_ (march d (x+2) (by omega) (by omega) (by omega))
  refine step (x) (x+1) (x+2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
termination_by d-x
decreasing_by omega
theorem evenStart (d : ℕ) (h : 10 ≤ d) : R d (range d \ {0,4,6,8}) (insert 1 (Ico 8 d)) := by
  refine ReflTransGen.trans (b := (insert 1 (insert 4 (insert 5 (insert 7 (Ico 9 d)))) : Finset ℕ)) ?_ ?_
  · refine step (2) (3) (4) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert 1 (insert 6 (insert 7 (Ico 9 d))) : Finset ℕ)) ?_ ?_
  · refine step (4) (5) (6) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (6) (7) (8) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem oddStart (d : ℕ) (h : 9 ≤ d) : R d (range d \ {0,2,5,7}) (insert 1 (Ico 7 d)) := by
  refine ReflTransGen.trans (b := (insert 1 (insert 5 (insert 6 (Ico 8 d))) : Finset ℕ)) ?_ ?_
  · refine step (3) (4) (5) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (5) (6) (7) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem oddOther (d : ℕ) (h : 9 ≤ d) : R d (range d \ {0,2,5,7}) (insert 0 (insert 6 (Ico 8 d))) := by
  refine ReflTransGen.trans (b := (insert 1 (insert 2 (insert 6 (Ico 8 d))) : Finset ℕ)) ?_ ?_
  · refine step (4) (3) (2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (2) (1) (0) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem evenOther (d : ℕ) (h : 12 ≤ d) : R d (range d \ {0,4,6,8}) (insert 0 (insert 2 (Ico 11 d))) := by
  refine ReflTransGen.trans (b := (insert 0 (insert 3 (insert 5 (insert 7 (Ico 9 d)))) : Finset ℕ)) ?_ ?_
  · refine step (2) (1) (0) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert 0 (insert 3 (insert 5 (insert 7 (insert 8 (Ico 11 d))))) : Finset ℕ)) ?_ ?_
  · refine step (10) (9) (8) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert 0 (insert 3 (insert 5 (insert 6 (Ico 11 d)))) : Finset ℕ)) ?_ ?_
  · refine step (8) (7) (6) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert 0 (insert 3 (insert 4 (Ico 11 d))) : Finset ℕ)) ?_ ?_
  · refine step (6) (5) (4) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (4) (3) (2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem ten (d : ℕ) (h : d = 10) : R d (range d \ {0,4,6,8}) ({5}) := by
  refine ReflTransGen.trans (b := ({0,3,5,7,9} : Finset ℕ)) ?_ ?_
  · refine step (2) (1) (0) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := ({3,5,7,8} : Finset ℕ)) ?_ ?_
  · refine step (0) (9) (8) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := ({3,5,6} : Finset ℕ)) ?_ ?_
  · refine step (8) (7) (6) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := ({3,4} : Finset ℕ)) ?_ ?_
  · refine step (6) (5) (4) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (3) (4) (5) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem twelve (d : ℕ) (h : d = 12) : R d (insert 0 (insert 2 (Ico 11 d))) ({3}) := by
  refine ReflTransGen.trans (b := ({1,2} : Finset ℕ)) ?_ ?_
  · refine step (11) (0) (1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (1) (2) (3) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem extra (d : ℕ) (h : 14 ≤ d) : R d (insert 0 (insert 2 (Ico 11 d))) (insert 0 (Ico 11 (d-1))) := by
  refine ReflTransGen.trans (b := (insert 1 (insert 2 (Ico 11 (d-1))) : Finset ℕ)) ?_ ?_
  · refine step (d-1) (0) (1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (2) (1) (0) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem fourteen (d : ℕ) (h : d = 14) : R d (insert 0 (Ico 11 (d-1))) ({1}) := by
  refine ReflTransGen.trans (b := ({0,13} : Finset ℕ)) ?_ ?_
  · refine step (11) (12) (13) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (13) (0) (1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem large (d : ℕ) (h : 16 ≤ d ∧ d % 2 = 0) : R d (insert 0 (Ico 11 (d-1))) ({15}) := by
  refine ReflTransGen.trans (b := (insert 0 (insert (d-1) (Ico 11 (d-3))) : Finset ℕ)) ?_ ?_
  · refine step (d-3) (d-2) (d-1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (b := (insert (d-3+1) (Ico 11 (d-3)) : Finset ℕ)) ?_ ?_
  · refine step (0) (d-1) (d-2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine ReflTransGen.trans (sweep d 11 (d-3) (by omega) (by omega) (by omega)) ?_
  refine step (13) (14) (15) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem wrap (d x : ℕ) (h : x+2 ≤ d) (l : 3 ≤ x) :
    R d (insert 1 (Ico x d)) (insert 0 (insert 1 (Ico x (d-2)))) := by
  refine step (d-2) (d-1) (0) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem pair (d x : ℕ) (h : x+4 ≤ d) (l : 3 ≤ x) (e : d % 2 = x % 2) :
    R d (insert 1 (Ico x d)) {x+2,x+3} := by
  refine ReflTransGen.trans (wrap d x (by omega) l) ?_
  refine ReflTransGen.trans ?_ (sweep d x (d-2) (by omega) (by omega) (by omega))
  refine step (1) (0) (d-1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem nine (d : ℕ) (h : d = 9) : R d (insert 0 (insert 6 (Ico 8 d))) ({5}) := by
  refine ReflTransGen.trans (b := ({6,7} : Finset ℕ)) ?_ ?_
  · refine step (0) (8) (7) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
    · simp <;> omega
    · ext t; simp <;> omega
  refine step (7) (6) (5) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem leftEnd (d x : ℕ) (h : x+4 ≤ d) : R d {x+2,x+3} {x+1} := by
  refine step (x+3) (x+2) (x+1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem rightEnd (d x y : ℕ) (h : x+4 ≤ d) (hy : nextTo d (x+3) y) (yl : y < d) :
    R d {x+2,x+3} {y} := by
  unfold nextTo at hy
  refine step (x+2) (x+3) (y) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem smallL (d x : ℕ) (h : x+2 = d) (l : 3 ≤ x) :
    R d (insert 1 (Ico x d)) {2} := by
  refine ReflTransGen.trans (wrap d x (by omega) l) ?_
  refine step (0) (1) (2) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
theorem smallR (d x : ℕ) (h : x+2 = d) (l : 3 ≤ x) :
    R d (insert 1 (Ico x d)) {d-1} := by
  refine ReflTransGen.trans (wrap d x (by omega) l) ?_
  refine step (1) (0) (d-1) (by omega) (by omega) (by omega) (by unfold nextTo; omega) ?_ ?_
  · simp <;> omega
  · ext t; simp <;> omega
open scoped Classical
def good (d : ℕ) (A : Finset ℕ) : Prop :=
  3 ≤ ((range d).filter (fun i => R d A {i})).card

theorem three {d : ℕ} {A : Finset ℕ} (a b c : ℕ)
    (h : a < d ∧ b < d ∧ c < d ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (ha : R d A {a}) (hb : R d A {b}) (hc : R d A {c}) : good d A :=
  two_lt_card_iff.mpr ⟨a,b,c,mem_filter.mpr ⟨mem_range.mpr h.1,ha⟩,
    mem_filter.mpr ⟨mem_range.mpr h.2.1,hb⟩,mem_filter.mpr ⟨mem_range.mpr h.2.2.1,hc⟩,
    h.2.2.2⟩

theorem more {d x : ℕ} {A : Finset ℕ} (h : x+4 ≤ d) (l : 3 ≤ x)
    (e : d % 2 = x % 2) (p : R d A (insert 1 (Ico x d))) (c : ℕ)
    (hc : c < d ∧ c ≠ x+1 ∧ c ≠ x+4 ∧ c ≠ 0) (r : R d A {c}) : good d A := by
  have q := ReflTransGen.trans p (pair d x h l e)
  by_cases t : x+4 = d
  · exact three (x+1) 0 c (by omega) (q.trans (leftEnd d x h))
      (q.trans (rightEnd d x 0 h (by unfold nextTo; omega) (by omega))) r
  · exact three (x+1) (x+4) c (by omega) (q.trans (leftEnd d x h))
      (q.trans (rightEnd d x (x+4) h (by unfold nextTo; omega) (by omega))) r

theorem oddCase (d : ℕ) (h : 9 ≤ d) (e : d % 2 = 1) : good d (range d \ {0,2,5,7}) := by
  have p := oddStart d (by omega)
  by_cases t : d = 9
  · exact three 2 (d-1) 5 (by omega) (p.trans (smallL d 7 (by omega) (by omega)))
      (p.trans (smallR d 7 (by omega) (by omega))) ((oddOther d h).trans (nine d t))
  exact more (x := 7) (by omega) (by omega) (by omega) p (d-1) (by omega)
    ((oddOther d h).trans (march d 6 (by omega) (by omega) (by omega)))
theorem evenCase (d : ℕ) (h : 9 ≤ d) (e : d % 2 = 0) : good d (range d \ {0,4,6,8}) := by
  have p := evenStart d (by omega)
  by_cases t : d = 10
  · exact three 2 (d-1) 5 (by omega) (p.trans (smallL d 8 (by omega) (by omega)))
      (p.trans (smallR d 8 (by omega) (by omega))) (ten d t)
  have q := evenOther d (by omega)
  by_cases u : d = 12
  · exact more (x := 8) (by omega) (by omega) (by omega) p 3 (by omega) (q.trans (twelve d u))
  have r := q.trans (extra d (by omega))
  by_cases v : d = 14
  · exact more (x := 8) (by omega) (by omega) (by omega) p 1 (by omega) (r.trans (fourteen d v))
  exact more (x := 8) (by omega) (by omega) (by omega) p 15 (by omega) (r.trans (large d (by omega)))
end FourOrbit

open FourOrbit



theorem Conjectures.Goldbach.Gs03FourHoleOrbit : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      9 ≤ d →
      let H : Finset ℕ := if Even d then {0,4,6,8} else {0,2,5,7}
      3 ≤ (F (I \ H)).card) := by
  classical
  intro d _ I J F hd H
  change good d (Finset.range d \ H)
  dsimp only [H]
  split
  · rename_i h
    exact evenCase d hd (Nat.even_iff.mp h)
  · rename_i h
    rw [Nat.even_iff] at h
    exact oddCase d hd (by omega)
