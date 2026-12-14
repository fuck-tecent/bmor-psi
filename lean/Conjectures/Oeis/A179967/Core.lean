import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity

noncomputable section

namespace OMA.S_oeis_a179967

noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n + 9)) =>
    ∀ i j : Fin (2 * n + 9), j.val + 1 = i.val →
      (n : ℤ) < |((p i).val : ℤ) - ((p j).val : ℤ)|)).card

end OMA.S_oeis_a179967

namespace A179967Paths


abbrev Vertex (n : ℕ) := Fin (2*n+9)

noncomputable def Edge (n : ℕ) (u v : Vertex n) : Prop :=
  (n : ℤ) < |(u.val : ℤ) - (v.val : ℤ)|

noncomputable def AdjacentOrdering (n : ℕ) (f : Vertex n → Vertex n) : Prop :=
  ∀ k : Fin (2*n+8), Edge n (f k.succ) (f k.castSucc)

noncomputable def PermutationCondition (n : ℕ) (p : Equiv.Perm (Vertex n)) : Prop :=
  ∀ i j : Vertex n, j.val+1=i.val → Edge n (p i) (p j)

theorem consecutive_iff (n : ℕ) (f : Vertex n → Vertex n) :
    (∀ i j : Vertex n, j.val+1=i.val → Edge n (f i) (f j)) ↔
      AdjacentOrdering n f := by
  constructor
  · intro h k
    exact h k.succ k.castSucc rfl
  · intro h i j hij
    have hj : j.val < 2*n+8 := by have hi := i.isLt; omega
    let k : Fin (2*n+8) := ⟨j.val, hj⟩
    have hi : i = k.succ := Fin.ext (by simpa [k] using hij.symm)
    have hj' : j = k.castSucc := Fin.ext rfl
    rw [hi, hj']
    exact h k

/-- A directed Hamilton path is a bijective ordering with valid consecutive edges. -/
noncomputable def HamiltonOrdering (n : ℕ) :=
  {f : Vertex n → Vertex n // Function.Bijective f ∧ AdjacentOrdering n f}

noncomputable def GoodPermutation (n : ℕ) :=
  {p : Equiv.Perm (Vertex n) // PermutationCondition n p}

noncomputable instance (n : ℕ) : Fintype (HamiltonOrdering n) := by
  classical
  unfold HamiltonOrdering
  infer_instance

noncomputable instance (n : ℕ) : Fintype (GoodPermutation n) := by
  classical
  unfold GoodPermutation
  infer_instance

/-- The original permutation model and Hamilton orderings are equivalent. -/
noncomputable def permutationPathEquiv (n : ℕ) : GoodPermutation n ≃ HamiltonOrdering n where
  toFun p := ⟨p.val, p.val.bijective, (consecutive_iff n p.val).mp p.property⟩
  invFun f := ⟨Equiv.ofBijective f.val f.property.1,
    (consecutive_iff n f.val).mpr f.property.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

theorem count_eq_hamiltonOrderings (n : ℕ) :
    OMA.S_oeis_a179967.a n = Fintype.card (HamiltonOrdering n) := by
  classical
  rw [← Fintype.card_congr (permutationPathEquiv n)]
  calc
    OMA.S_oeis_a179967.a n = (Finset.univ.filter (PermutationCondition n)).card := by
      unfold OMA.S_oeis_a179967.a
      congr 1
      ext p
      simp only [Finset.mem_filter]
      rfl
    _ = Fintype.card (GoodPermutation n) :=
      (Fintype.card_subtype (PermutationCondition n)).symm

theorem edge_symm (n : ℕ) (u v : Vertex n) : Edge n u v ↔ Edge n v u := by
  dsimp [Edge]
  rw [abs_sub_comm]

noncomputable def vertices {n : ℕ} (path : HamiltonOrdering n) : List (Vertex n) := List.ofFn path.val

theorem vertices_nodup {n : ℕ} (path : HamiltonOrdering n) : (vertices path).Nodup := by
  exact List.nodup_ofFn.mpr path.property.1.1

theorem vertices_complete {n : ℕ} (path : HamiltonOrdering n) (v : Vertex n) :
    v ∈ vertices path := by
  exact List.mem_ofFn.mpr (path.property.1.2 v)

theorem vertices_length {n : ℕ} (path : HamiltonOrdering n) :
    (vertices path).length = 2*n+9 := by
  simp [vertices]

theorem vertices_isChain {n : ℕ} (path : HamiltonOrdering n) :
    (vertices path).IsChain (Edge n) := by
  rw [vertices, List.isChain_ofFn]
  intro i hi
  exact (edge_symm n _ _).mpr (path.property.2 ⟨i, by omega⟩)


end A179967Paths

namespace A179967CutList


noncomputable def cutList {α : Type*} (P : α → α → Bool) : List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    match cutList P (y :: rest) with
    | [] => [[x]]
    | p :: ps =>
      if P x y then [x] :: p :: ps
      else (x :: p) :: ps

theorem cutList_cons_exists {α : Type*} (P : α → α → Bool) (x : α) (xs : List α) :
    ∃ (p : List α) (ps : List (List α)), cutList P (x :: xs) = (x :: p) :: ps := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], rfl⟩
  | cons y rest ih =>
    rcases ih y with ⟨q, qs, hq⟩
    simp only [cutList, hq]
    cases h : P x y
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨y :: q, qs, rfl⟩
    · simp only [↓reduceIte]; exact ⟨[], (y :: q) :: qs, rfl⟩

theorem cutList_flatten {α : Type*} (P : α → α → Bool) (L : List α) :
    (cutList P L).flatten = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [List.flatten] using ih
      · simp only [↓reduceIte]
        simpa [List.flatten] using ih

theorem cutList_mem_ne_nil {α : Type*} (P : α → α → Bool) (L : List α) :
    ∀ p ∈ cutList P L, p ≠ [] := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cutList]
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact ih p (List.mem_cons_of_mem _ hp')
      · simp only [↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact ih p hp'

theorem cutList_isChain_internal {α : Type*} (P : α → α → Bool) {R : α → α → Prop}
    {L : List α} (hR : L.IsChain R) :
    ∀ p ∈ cutList P L, p.IsChain (fun a b => R a b ∧ P a b = false) := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro p hp
      simp only [cutList, List.mem_singleton] at hp
      subst hp
      simp
    | cons y rest =>
      rw [List.isChain_cons_cons] at hR
      rcases hR with ⟨hxy, hrest⟩
      have ih' := ih hrest
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih'
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [List.isChain_cons_cons]
          exact ⟨⟨hxy, h⟩, ih' (y :: q) List.mem_cons_self⟩
        · exact ih' p (List.mem_cons_of_mem _ hp')
      · simp only [↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp
        · exact ih' p hp'

theorem cutList_isChain_boundary {α : Type*} (P : α → α → Bool) (L : List α) :
    (cutList P L).IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cutList]
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases qs with
        | nil => simp
        | cons r rs =>
          rw [List.isChain_cons_cons] at ih ⊢
          rcases ih with ⟨⟨hp1, hp2, hp⟩, htail⟩
          refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
          have hlast : (x :: y :: q).getLast (List.cons_ne_nil _ _) =
              (y :: q).getLast (List.cons_ne_nil _ _) :=
            List.getLast_cons (List.cons_ne_nil _ _)
          simpa [hlast] using hp
      · simp only [↓reduceIte, List.isChain_cons_cons]
        exact ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simpa using h⟩, ih⟩

theorem cutList_flatten_eq {α : Type*} (P : α → α → Bool) (parts : List (List α))
    (hne : ∀ p ∈ parts, p ≠ [])
    (hint : ∀ p ∈ parts, p.IsChain (fun a b => P a b = false))
    (hbnd : parts.IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true)) :
    cutList P parts.flatten = parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih_ps =>
    have hp_ne : p ≠ [] := hne p List.mem_cons_self
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x xs =>
      have hint_p : (x :: xs).IsChain (fun a b => P a b = false) := hint _ List.mem_cons_self
      have hps_ne : ∀ r ∈ ps, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
      have hps_int : ∀ r ∈ ps, r.IsChain (fun a b => P a b = false) :=
        fun r hr => hint r (List.mem_cons_of_mem _ hr)
      have hps_bnd : ps.IsChain
          (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
        cases ps with
        | nil => simp
        | cons q qs => exact (List.isChain_cons_cons.mp hbnd).2
      have ih_tail : cutList P ps.flatten = ps := ih_ps hps_ne hps_int hps_bnd
      clear hne hint hp_ne ih_ps hps_int hps_bnd
      induction xs generalizing x with
      | nil =>
        cases ps with
        | nil => rfl
        | cons q qs =>
          have hq_ne : q ≠ [] := hps_ne q List.mem_cons_self
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons y ys =>
            have hPxy : P x y = true := by
              rcases (List.isChain_cons_cons.mp hbnd).1 with ⟨_, _, h⟩
              simpa using h
            have hflat : ([x] :: (y :: ys) :: qs).flatten = x :: y :: (ys ++ qs.flatten) := by
              simp [List.flatten]
            rw [hflat]
            have hcut_tail : cutList P (y :: (ys ++ qs.flatten)) = (y :: ys) :: qs := by
              simpa [List.flatten] using ih_tail
            simp only [cutList, hcut_tail, hPxy, ↓reduceIte]
      | cons y ys ih_xs =>
        rw [List.isChain_cons_cons] at hint_p
        rcases hint_p with ⟨hPxy, hy_int⟩
        have hbnd_y : ((y :: ys) :: ps).IsChain
            (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
          cases ps with
          | nil => simp
          | cons q qs =>
            rw [List.isChain_cons_cons] at hbnd ⊢
            rcases hbnd with ⟨⟨hp1, hp2, h⟩, htail⟩
            refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
            have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
                (y :: ys).getLast (List.cons_ne_nil _ _) :=
              List.getLast_cons (List.cons_ne_nil _ _)
            simpa [hlast] using h
        have hstep := ih_xs y hbnd_y hy_int
        have hflat : ((x :: y :: ys) :: ps).flatten = x :: y :: (ys ++ ps.flatten) := by
          simp [List.flatten]
        rw [hflat]
        have hcut_y : cutList P (y :: (ys ++ ps.flatten)) = (y :: ys) :: ps := by
          simpa [List.flatten] using hstep
        simp only [cutList, hcut_y, hPxy, Bool.false_eq_true, ↓reduceIte]

theorem flatten_isChain {α : Type*} {R : α → α → Prop} (parts : List (List α))
    (hne : ∀ p ∈ parts, p ≠ [])
    (hint : ∀ p ∈ parts, p.IsChain R)
    (hbnd : parts.IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq))) :
    parts.flatten.IsChain R := by
  induction parts with
  | nil => simp
  | cons p ps ih_ps =>
    have hp_ne : p ≠ [] := hne p List.mem_cons_self
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x xs =>
      have hint_p : (x :: xs).IsChain R := hint _ List.mem_cons_self
      have hps_ne : ∀ r ∈ ps, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
      have hps_int : ∀ r ∈ ps, r.IsChain R := fun r hr => hint r (List.mem_cons_of_mem _ hr)
      have hps_bnd : ps.IsChain
          (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq)) := by
        cases ps with
        | nil => simp
        | cons q qs => exact (List.isChain_cons_cons.mp hbnd).2
      have ih_tail : ps.flatten.IsChain R := ih_ps hps_ne hps_int hps_bnd
      clear hne hint hp_ne ih_ps hps_int hps_bnd
      induction xs generalizing x with
      | nil =>
        cases ps with
        | nil => simp
        | cons q qs =>
          have hq_ne : q ≠ [] := hps_ne q List.mem_cons_self
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons y ys =>
            have hRxy : R x y := by
              rcases (List.isChain_cons_cons.mp hbnd).1 with ⟨_, _, h⟩
              simpa using h
            simpa [List.flatten, List.isChain_cons_cons] using ⟨hRxy, ih_tail⟩
      | cons y ys ih_xs =>
        rw [List.isChain_cons_cons] at hint_p
        rcases hint_p with ⟨hRxy, hy_int⟩
        have hbnd_y : ((y :: ys) :: ps).IsChain
            (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq)) := by
          cases ps with
          | nil => simp
          | cons q qs =>
            rw [List.isChain_cons_cons] at hbnd ⊢
            rcases hbnd with ⟨⟨hp1, hp2, h⟩, htail⟩
            refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
            have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
                (y :: ys).getLast (List.cons_ne_nil _ _) :=
              List.getLast_cons (List.cons_ne_nil _ _)
            simpa [hlast] using h
        have hstep := ih_xs y hbnd_y hy_int
        simpa [List.flatten, List.isChain_cons_cons] using ⟨hRxy, hstep⟩


end A179967CutList
