import Mathlib

namespace Fm

open Finset

def put (n k : ℕ) (a : ZMod 3) (u : Fin (2*n-k) → ZMod 3) (i : Fin (2*n)) : ZMod 3 :=
  if i.val+1 < k then 0 else if i.val+1 = k then a else
  if h : i.val-k < 2*n-k then u ⟨i.val-k,h⟩ else 0

private def pref (n k : ℕ) : Finset (Fin (2*n) → ZMod 3) :=
  Finset.univ.filter fun u => ∀ i : Fin (2*n), i.val < k → u i = 0

private lemma read_put {n k : ℕ} (a : ZMod 3) (u : Fin (2*n-(k+1)) → ZMod 3)
    (j : Fin (2*n-(k+1))) :
    put n (k+1) a u ⟨j.val + (k+1), by omega⟩ = u j := by
  unfold put
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg u (Fin.ext (by dsimp; omega))

private lemma block (n k : ℕ) (hk : k < n) (a : ZMod 3)
    (f : (Fin (2*n) → ZMod 3) → ℚ) :
    (∑ v, f (put n (k+1) a v)) =
      ∑ u ∈ (pref n k).filter (fun u => u ⟨k, by omega⟩ = a), f u := by
  refine Finset.sum_bij (fun v _ => put n (k+1) a v) ?_ ?_ ?_ ?_
  · intro v _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro i hi
      exact ite_eq_left (show i.val+1 < k+1 by omega)
    · simp [put]
  · intro v _ w _ he
    funext j
    rw [← read_put a v j, ← read_put a w j, he]
  · intro u hu
    obtain ⟨hu, ha⟩ := mem_filter.mp hu
    have hz := (mem_filter.mp hu).2
    let v : Fin (2*n-(k+1)) → ZMod 3 := fun j => u ⟨j.val + (k+1), by omega⟩
    refine ⟨v, mem_univ _, ?_⟩
    funext i
    unfold put
    split
    · exact (hz i (by omega)).symm
    · split
      · rw [← ha]
        exact congrArg u (Fin.ext (by dsimp; omega))
      · rw [dite_eq_left (by omega)]
        exact congrArg u (Fin.ext (by dsimp; omega))
  · exact fun _ _ => rfl

private lemma pref_step (n k : ℕ) (hk : k < n) (f : (Fin (2*n) → ZMod 3) → ℚ) :
    (∑ u ∈ pref n k, f u) =
      ((∑ v, f (put n (k+1) 1 v)) + ∑ v, f (put n (k+1) (-1) v)) +
        ∑ u ∈ pref n (k+1), f u := by
  let i : Fin (2*n) := ⟨k, by omega⟩
  have he : pref n (k+1) = (pref n k).filter (fun u => u i = 0) := by
    ext u
    simp only [pref, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega), h i (by simp [i])⟩
    · rintro ⟨h, hi⟩ j hj
      by_cases h' : j.val < k
      · exact h j h'
      · have hji : j = i := Fin.ext (by dsimp [i]; omega)
        exact hji.symm ▸ hi
  rw [block n k hk 1 f, block n k hk (-1) f, he, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hd : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  change f u = ((if u i = 1 then f u else 0) + (if u i = -1 then f u else 0)) +
    (if u i = 0 then f u else 0)
  rcases hd (u i) with h | h | h <;>
    simp [h, show (1 : ZMod 3) ≠ -1 by decide, show (-1 : ZMod 3) ≠ 1 by decide]

theorem splitSum (n : ℕ) (f : (Fin (2*n) → ZMod 3) → ℚ)
    (hz : ∀ u, (∀ i : Fin (2*n), i.val < n → u i = 0) → f u = 0) :
    (∑ u, f u) = ∑ k ∈ Finset.range n,
      ((∑ v, f (put n (k+1) 1 v)) + ∑ v, f (put n (k+1) (-1) v)) := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (∑ u, f u) = (∑ k ∈ Finset.range m,
        ((∑ v, f (put n (k+1) 1 v)) + ∑ v, f (put n (k+1) (-1) v))) +
        ∑ u ∈ pref n m, f u := by
    induction m with
    | zero => simp [pref]
    | succ m ih =>
      rw [ih (by omega), pref_step n m hm f, sum_range_succ, ← add_assoc]
  have hlast : (∑ u ∈ pref n n, f u) = 0 :=
    Finset.sum_eq_zero fun u hu => hz u (Finset.mem_filter.mp hu).2
  simpa only [hlast, add_zero] using aux n le_rfl

end Fm
