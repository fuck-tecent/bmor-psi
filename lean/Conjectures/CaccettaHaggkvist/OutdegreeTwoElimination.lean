import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

open Finset

namespace TwoSuccessors

variable {V : Type} (A : V → V → Prop)

private def closed (m : ℕ) : Prop :=
  0 < m ∧ ∃ f : ℕ → V, f m = f 0 ∧ ∀ i < m, A (f i) (f (i + 1))

-- A shortest positive closed walk has no repeated vertex before its last step.
private theorem extract (loop : ∀ i, ¬ A i i) (k : ℕ)
    (h : ∃ m ≤ k, closed A m) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ ∃ g : Fin m → V, Function.Injective g ∧
      ∀ i, A (g i) (g ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  classical
  let m := Nat.find h
  obtain ⟨hm, hp, f, hf, he⟩ := (show m ≤ k ∧ closed A m from Nat.find_spec h)
  have two : 2 ≤ m := by
    by_contra! hsmall
    have eq : m = 1 := by omega
    have edge := he 0 hp
    rw [eq] at hf
    exact loop _ (hf ▸ (show A (f 0) (f 1) from edge))
  have distinct (i j : ℕ) (lt : i < j) (hj : j < m) (eq : f i = f j) : False := by
    apply Nat.find_min h (show j - i < m by omega)
    refine ⟨by omega, by omega, fun a => f (i + a), ?_, ?_⟩
    · simpa only [Nat.add_sub_of_le lt.le, Nat.add_zero] using eq.symm
    · intro a ha
      exact he (i + a) (by omega)
  refine ⟨m, two, hm, fun i => f i.val, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
    · exact (distinct _ _ hlt j.isLt hij).elim
    · exact hEq
    · exact (distinct _ _ hgt i.isLt hij.symm).elim
  · intro i
    change A (f i.val) (f ((i.val + 1) % m))
    have edge := he i.val i.isLt
    rcases Nat.lt_or_eq_of_le i.isLt with lt | eq
    · rwa [Nat.mod_eq_of_lt lt]
    · change i.val + 1 = m at eq
      rw [eq, Nat.mod_self, ← hf]
      rwa [eq] at edge

-- Following one internal edge at each step suffices in a small set.
private theorem inside (S : Finset V) (hne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ y ∈ S, A x y) : ∃ m ≤ S.card, closed A m := by
  classical
  obtain ⟨x, hx⟩ := hne
  have move (v : ↥S) : ∃ w : ↥S, A v w := by
    obtain ⟨w, hw, h⟩ := step v v.property
    exact ⟨⟨w, hw⟩, h⟩
  let next : ↥S → ↥S := fun v => Classical.choose (move v)
  let a : ℕ → ↥S := fun n => next^[n] ⟨x, hx⟩
  have path (i : ℕ) : A (a i) (a (i+1)) := by
    unfold a
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (move _)
  have repeatAt (i j : Fin (S.card + 1)) (h : i < j) (eq : a i.val = a j.val) :
      ∃ m ≤ S.card, closed A m := by
    have lt : i.val < j.val := h
    refine ⟨j.val - i.val, by omega, by omega, fun n => a (i.val + n), ?_, ?_⟩
    · dsimp only
      rw [Nat.add_sub_of_le lt.le]
      exact congrArg Subtype.val eq.symm
    · intro n _
      exact path (i.val + n)
  obtain ⟨i, j, hne', he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (S.card + 1) => a i.val) (by simp [Fintype.card_coe])
  rcases lt_or_gt_of_ne hne' with l | l
  · exact repeatAt i j l he
  · exact repeatAt j i l he.symm

variable [Fintype V]

private noncomputable def boundary (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun y => y ∉ S ∧ ∃ x ∈ S, A x y)

private theorem boundary_iff {S : Finset V} {y : V} :
    y ∈ boundary A S ↔ y ∉ S ∧ ∃ x ∈ S, A x y := by
  classical
  simp only [boundary, mem_filter, mem_univ, true_and]

private noncomputable def ball (t : V) (i : ℕ) : Finset V := by
  classical
  exact univ.filter (fun y => ∃ j ≤ i, ∃ f : ℕ → V, f 0 = t ∧ f j = y ∧
    ∀ a < j, A (f a) (f (a + 1)))

private theorem ball_iff {t y : V} {i : ℕ} :
    y ∈ ball A t i ↔ ∃ j ≤ i, ∃ f : ℕ → V, f 0 = t ∧ f j = y ∧
      ∀ a < j, A (f a) (f (a + 1)) := by
  classical
  simp only [ball, mem_filter, mem_univ, true_and]

private theorem start (t : V) (i : ℕ) : t ∈ ball A t i := by
  exact (ball_iff A).mpr ⟨0, Nat.zero_le _, fun _ => t, rfl, rfl, by simp⟩

private theorem extend {t x y : V} {i : ℕ} (hx : x ∈ ball A t i) (e : A x y) :
    y ∈ ball A t (i+1) ∧ (y = t → ∃ m ≤ i+1, closed A m) := by
  obtain ⟨j, hj, f, h0, hjx, path⟩ := (ball_iff A).mp hx
  let g (n : ℕ) := if n ≤ j then f n else y
  have g0 : g 0 = t := by simp [g, h0]
  have gl : g (j+1) = y := by simp [g]
  have gs (a : ℕ) (ha : a < j+1) : A (g a) (g (a+1)) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | rfl
    · simpa only [g, ite_eq_left h.le, ite_eq_left (show a + 1 ≤ j from h)] using path a h
    · rw [gl]
      simpa [g, hjx] using e
  exact ⟨(ball_iff A).mpr ⟨j+1, by omega, g, g0, gl, gs⟩, fun h =>
    ⟨j+1, by omega, Nat.succ_pos _, g, gl.trans (h.trans g0.symm), gs⟩⟩

-- If the ball meets S, expand its intersection with S. Its only possible
-- exit would close a walk at the root, so those new vertices stay in S.
private theorem expansion (S : Finset V) (t : V) (k : ℕ)
    (large : Fintype.card V < 2 * S.card)
    (minimal : ∀ T : Finset V, T.Nonempty → T.card < S.card → 2 ≤ (boundary A T).card)
    (entry : ∃ v ∈ S, A v t)
    (exit : ∀ y ∈ boundary A S, y = t)
    (avoid : ¬ ∃ m ≤ k, closed A m) (i : ℕ) (hi : i < k) :
    (ball A t i).card + 2 ≤ (ball A t (i+1)).card := by
  classical
  let B := ball A t i
  let C := ball A t (i+1)
  have incl : B ⊆ C := by
    intro x hx
    obtain ⟨j, hj, g, hg⟩ := (ball_iff A).mp hx
    exact (ball_iff A).mpr ⟨j, by omega, g, hg⟩
  have noReturn (x : V) (hx : x ∈ B) (e : A x t) : False := by
    obtain ⟨m, hm, hc⟩ := (extend A hx e).2 rfl
    exact avoid ⟨m, by omega, hc⟩
  have grow (T : Finset V) (sub : T ⊆ B) (hne : T.Nonempty) (lt : T.card < S.card)
      (fresh : ∀ y ∈ boundary A T, y ∉ B) : B.card + 2 ≤ C.card := by
    have d : Disjoint B (boundary A T) := disjoint_left.mpr fun y hB hy => fresh y hy hB
    have sub' : B ∪ boundary A T ⊆ C := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact incl h
      · obtain ⟨_, x, hx, e⟩ := (boundary_iff A).mp h
        exact (extend A (sub hx) e).1
    have bound := card_le_card sub'
    rw [card_union_of_disjoint d] at bound
    exact (Nat.add_le_add_left (minimal T hne lt) _).trans bound
  by_cases meet : (B ∩ S).Nonempty
  · have lt : (B ∩ S).card < S.card := by
      obtain ⟨v, hv, e⟩ := entry
      apply card_lt_card
      exact (ssubset_iff_of_subset (inter_subset_right (s₁ := B) (s₂ := S))).mpr
        ⟨v, hv, fun h => noReturn v (mem_inter.mp h).1 e⟩
    apply grow (B ∩ S) inter_subset_left meet lt
    intro y hy hB
    obtain ⟨hn, x, hx, e⟩ := (boundary_iff A).mp hy
    obtain ⟨hxB, hxS⟩ := mem_inter.mp hx
    have hyS : y ∉ S := fun h => hn (mem_inter.mpr ⟨hB, h⟩)
    have eq := exit y ((boundary_iff A).mpr ⟨hyS, x, hxS, e⟩)
    exact noReturn x hxB (eq ▸ e)
  · have empty : B ∩ S = ∅ := by_contra fun h => meet (nonempty_of_ne_empty h)
    have count := card_union_add_card_inter B S
    rw [empty, card_empty] at count
    have le := card_le_univ (B ∪ S)
    exact grow B (Subset.refl _) ⟨t, start A t i⟩ (by omega)
      (fun _ hy => ((boundary_iff A).mp hy).1)

private theorem short [Nonempty V] [DecidableRel A]
    (deg : ∀ i, 2 ≤ (univ.filter (A i)).card) (k : ℕ)
    (half : Fintype.card V ≤ 2 * k) : ∃ m ≤ k, closed A m := by
  classical
  let choices := (univ : Finset (Finset V)).filter
    (fun S => S.Nonempty ∧ (boundary A S).card ≤ 1)
  have ex : choices.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, univ_nonempty, ?_⟩⟩
    apply card_le_one.mpr
    intro x hx
    exact (((boundary_iff A).mp hx).1 (mem_univ x)).elim
  obtain ⟨S, hS, least⟩ := exists_min_image choices card ex
  obtain ⟨hne, small⟩ := (mem_filter.mp hS).2
  have minimal (T : Finset V) (ne : T.Nonempty) (lt : T.card < S.card) :
      2 ≤ (boundary A T).card := by
    by_contra! h
    exact (Nat.not_le_of_lt lt) (least T (mem_filter.mpr ⟨mem_univ _, ne, by omega⟩))
  obtain ⟨t, entry, exit⟩ : ∃ t, (∃ x ∈ S, A x t) ∧ ∀ y ∈ boundary A S, y = t := by
    by_cases h : (boundary A S).Nonempty
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, ((boundary_iff A).mp ht).2, fun y hy => card_le_one.mp small y hy t ht⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨t, ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (deg x))
      exact ⟨t, ⟨x, hx, (mem_filter.mp ht).2⟩, fun y hy => (h ⟨y, hy⟩).elim⟩
  by_cases le : S.card ≤ k
  · have step (x : V) (hx : x ∈ S) : ∃ y ∈ S, A x y := by
      obtain ⟨y, hy, ne⟩ := exists_mem_ne (deg x) t
      have e := (mem_filter.mp hy).2
      refine ⟨y, ?_, e⟩
      by_contra hn
      exact ne (exit y ((boundary_iff A).mpr ⟨hn, x, hx, e⟩))
    obtain ⟨m, hm, hc⟩ := inside A S hne step
    exact ⟨m, hm.trans le, hc⟩
  by_contra avoid
  have grows := expansion A S t k (by omega) minimal entry exit avoid
  have volume (i : ℕ) (hi : i ≤ k) : 2 * i + 1 ≤ (ball A t i).card := by
    induction i with
    | zero => exact card_pos.mpr ⟨t, start A t 0⟩
    | succ i ih =>
      have inc := grows i hi
      have prev := ih (by omega)
      omega
  have big := volume k le_rfl
  have size := card_le_univ (ball A t k)
  omega

end TwoSuccessors

theorem Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A, Prem A 2 → Target A 2)) := by
  classical
  intro V instV neV
  dsimp only
  intro A h
  obtain ⟨_, loop, deg⟩ := h
  apply TwoSuccessors.extract A loop
  exact TwoSuccessors.short A deg _ (by omega)
