import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.PermOrbits
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.Euler

/-!
# Rooted Spanning Trees, Dual Spanning Trees, and Combinatorial Jordan Curve Separation

Proves:
- `RootedTree M r₀`: spanning tree of `M` encoded via parent darts and strictly decreasing depth
- `tree_empty_of_even_deg`: every non-empty symmetric sub-dartset of a tree has an odd-degree vertex
- `pathDarts`, `pathVerts`, triangle inclusion `pathVerts y z ⊆ pathVerts x y ∪ pathVerts x z`,
  and depth bound `(pathVerts u w |>.erase r₀).card ≤ depth u + depth w`
- `faceCut_even_deg`: any face cut has even degree at every vertex
- `dualTree_connected` & `dualTree_cut_disconnects`: for connected planar `M`, `T* = E \ T` is a
  spanning tree of the dual graph `M*`
- `faceCut_dualIn_eq` & `jordan_cycle_sep`: every co-tree dart `d_e` separates `V \ cycleSep d_e`
  into `vertsIn d_e` and `vertsIn (M.α d_e)` with no edges crossing between them
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section RootedTrees

/-- A rooted spanning tree of a dart map `M` with root `r₀`, specified by a depth function
    and a parent dart for every non-root vertex going to a vertex of strictly smaller depth. -/
structure RootedTree (M : DartMap) (r₀ : M.V) where
  depth : M.V → ℕ
  depth_root : depth r₀ = 0
  parentDart : ∀ v : M.V, v ≠ r₀ → M.D
  parentDart_src : ∀ (v : M.V) (hv : v ≠ r₀), M.src (parentDart v hv) = v
  depth_parent_lt : ∀ (v : M.V) (hv : v ≠ r₀), depth (M.src (M.α (parentDart v hv))) < depth v

variable {M : DartMap} {r₀ : M.V}

/-- Parent vertex of a non-root vertex `v` in `T`. -/
def RootedTree.parent (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) : M.V :=
  M.src (M.α (T.parentDart v hv))

lemma RootedTree.depth_parent_lt' (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) :
    T.depth (T.parent v hv) < T.depth v :=
  T.depth_parent_lt v hv

/-- Boolean indicator of whether a dart `d` is an upward parent dart of `T`. -/
def RootedTree.isUpDartB (T : RootedTree M r₀) (d : M.D) : Bool :=
  if h : M.src d ≠ r₀ then decide (d = T.parentDart (M.src d) h) else false

/-- Boolean indicator of whether a dart `d` belongs to the tree `T` (either direction). -/
def RootedTree.inTreeB (T : RootedTree M r₀) (d : M.D) : Bool :=
  T.isUpDartB d || T.isUpDartB (M.α d)

/-- Proposition: dart `d` belongs to the spanning tree `T`. -/
def RootedTree.inTree (T : RootedTree M r₀) (d : M.D) : Prop :=
  T.inTreeB d = true

instance instDecidablePredInTree (T : RootedTree M r₀) : DecidablePred T.inTree :=
  fun d => inferInstanceAs (Decidable (T.inTreeB d = true))

lemma RootedTree.isUpDartB_iff (T : RootedTree M r₀) (d : M.D) :
    T.isUpDartB d = true ↔ ∃ hv : M.src d ≠ r₀, d = T.parentDart (M.src d) hv := by
  dsimp only [RootedTree.isUpDartB]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma RootedTree.inTree_iff (T : RootedTree M r₀) (d : M.D) :
    T.inTree d ↔
      (∃ hv : M.src d ≠ r₀, d = T.parentDart (M.src d) hv) ∨
      (∃ hv : M.src (M.α d) ≠ r₀, M.α d = T.parentDart (M.src (M.α d)) hv) := by
  simp only [RootedTree.inTree, RootedTree.inTreeB, Bool.or_eq_true, T.isUpDartB_iff]

lemma RootedTree.inTree_α (T : RootedTree M r₀) (d : M.D) :
    T.inTree (M.α d) ↔ T.inTree d := by
  simp only [RootedTree.inTree, RootedTree.inTreeB, M.α_invol, Bool.or_comm]

lemma RootedTree.parentDart_congr (T : RootedTree M r₀) {v w : M.V} (h : v = w)
    (hv : v ≠ r₀) (hw : w ≠ r₀) : T.parentDart v hv = T.parentDart w hw := by
  subst h
  rfl

lemma RootedTree.parentDart_inTree (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) :
    T.inTree (T.parentDart v hv) := by
  rw [T.inTree_iff]
  left
  exact ⟨by rw [T.parentDart_src]; exact hv, T.parentDart_congr (T.parentDart_src v hv).symm hv _⟩

lemma RootedTree.parentDart_ne_α_parentDart (T : RootedTree M r₀)
    (v w : M.V) (hv : v ≠ r₀) (hw : w ≠ r₀) :
    T.parentDart v hv ≠ M.α (T.parentDart w hw) := by
  intro heq
  have h1 : T.depth (M.src (M.α (T.parentDart v hv))) < T.depth (M.src (T.parentDart v hv)) := by
    rw [T.parentDart_src]; exact T.depth_parent_lt v hv
  have h2 : T.depth (M.src (M.α (T.parentDart w hw))) < T.depth (M.src (T.parentDart w hw)) := by
    rw [T.parentDart_src]; exact T.depth_parent_lt w hw
  rw [heq, M.α_invol] at h1
  omega

lemma RootedTree.parentDart_src_ne_α_src (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) :
    M.src (T.parentDart v hv) ≠ M.src (M.α (T.parentDart v hv)) := by
  intro heq
  have h := T.depth_parent_lt v hv
  rw [T.parentDart_src] at heq
  rw [← heq] at h
  omega

/-- Finset of all darts belonging to `T`. -/
def RootedTree.darts (T : RootedTree M r₀) : Finset M.D :=
  Finset.univ.filter (fun d => T.inTreeB d = true)

/-- Finset of all co-tree darts (outside `T`). -/
def RootedTree.coDarts (T : RootedTree M r₀) : Finset M.D :=
  Finset.univ.filter (fun d => T.inTreeB d = false)

lemma RootedTree.darts_card (T : RootedTree M r₀) :
    T.darts.card = 2 * (Fintype.card M.V - 1) := by
  let U := Finset.univ.filter (fun d : M.D => T.isUpDartB d = true)
  let D := Finset.univ.filter (fun d : M.D => T.isUpDartB (M.α d) = true)
  have hunion : T.darts = U ∪ D := by
    ext d
    simp [RootedTree.darts, RootedTree.inTreeB, U, D]
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro d hU hD
    simp only [U, D, Finset.mem_filter, Finset.mem_univ, true_and, T.isUpDartB_iff] at hU hD
    rcases hU with ⟨hv, h1⟩
    rcases hD with ⟨hw, h2⟩
    have h2' : d = M.α (T.parentDart (M.src (M.α d)) hw) := by rw [← h2, M.α_invol]
    exact T.parentDart_ne_α_parentDart _ _ hv hw (h1.symm.trans h2')
  have hU_card : U.card = Fintype.card M.V - 1 := by
    have hbij : U.card = (Finset.univ.erase r₀ : Finset M.V).card := by
      refine Finset.card_bij (fun d _ => M.src d) ?_ ?_ ?_
      · intro d hd
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, T.isUpDartB_iff] at hd
        rcases hd with ⟨hv, _⟩
        exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
      · intro d₁ hd₁ d₂ hd₂ hsrc
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, T.isUpDartB_iff] at hd₁ hd₂
        rcases hd₁ with ⟨h1, heq1⟩
        rcases hd₂ with ⟨h2, heq2⟩
        rw [heq1, heq2]
        exact T.parentDart_congr hsrc h1 h2
      · intro v hv
        have hne : v ≠ r₀ := (Finset.mem_erase.mp hv).1
        refine ⟨T.parentDart v hne, ?_, T.parentDart_src v hne⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, T.isUpDartB_iff]
        exact ⟨by rw [T.parentDart_src]; exact hne, T.parentDart_congr (T.parentDart_src v hne).symm hne _⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]
  have hD_card : D.card = U.card := by
    refine Finset.card_bij (fun d _ => M.α d) ?_ ?_ ?_
    · intro d hd
      simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd
    · intro a _ b _ h; exact M.α.injective h
    · intro d hd
      refine ⟨M.α d, ?_, M.α_invol d⟩
      simp only [D, U, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
      exact hd
  rw [hunion, Finset.card_union_of_disjoint hdisj, hD_card, hU_card]
  omega

lemma RootedTree.coDarts_card (T : RootedTree M r₀) :
    T.coDarts.card + 2 * (Fintype.card M.V - 1) = Fintype.card M.D := by
  have hdisj : Disjoint T.coDarts T.darts := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [RootedTree.coDarts, RootedTree.darts, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hunion : T.coDarts ∪ T.darts = Finset.univ := by
    ext d
    simp only [RootedTree.coDarts, RootedTree.darts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases T.inTreeB d <;> simp
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, T.darts_card] at h
  omega

/-- Acyclicity of `T`: any `M.α`-symmetric subset of `T` with even degree at every vertex is empty. -/
theorem RootedTree.tree_empty_of_even_deg (T : RootedTree M r₀) (H : Finset M.D)
    (hsub : ∀ d ∈ H, T.inTree d)
    (hsym : ∀ d : M.D, d ∈ H ↔ M.α d ∈ H)
    (heven : ∀ v : M.V, Even (H.filter (fun d => M.src d = v)).card) :
    H = ∅ := by
  by_contra hne
  have hnonempty : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨dmax, hdmax_mem, hdmax_ge⟩ :=
    Finset.exists_max_image H (fun d => T.depth (M.src d)) hnonempty
  let v := M.src dmax
  have hup_only : ∀ d ∈ H, M.src d = v → ∃ hv : v ≠ r₀, d = T.parentDart v hv := by
    intro d hd hsrc
    rcases (T.inTree_iff d).mp (hsub d hd) with ⟨hv, h1⟩ | ⟨hw, h2⟩
    · have hv' : v ≠ r₀ := hsrc ▸ hv
      exact ⟨hv', h1.trans (T.parentDart_congr hsrc hv hv')⟩
    · exfalso
      have hlt : T.depth (M.src d) < T.depth (M.src (M.α d)) := by
        have h := T.depth_parent_lt (M.src (M.α d)) hw
        rw [← h2, M.α_invol] at h
        exact h
      have hle := hdmax_ge (M.α d) ((hsym d).mp hd)
      rw [hsrc] at hlt
      dsimp only [v] at hlt
      omega
  obtain ⟨hv, hdmax_eq⟩ := hup_only dmax hdmax_mem rfl
  have hfilt : H.filter (fun d => M.src d = v) = {T.parentDart v hv} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hsrc⟩
      obtain ⟨_, heq⟩ := hup_only d hd hsrc
      exact heq
    · rintro rfl
      exact ⟨hdmax_eq ▸ hdmax_mem, T.parentDart_src v hv⟩
  have hev := heven v
  rw [hfilt, Finset.card_singleton] at hev
  exact Nat.not_even_one hev

/-- Ancestor darts on the unique path in `T` from `v` to `r₀` (both directions of each edge). -/
def RootedTree.ancDarts (T : RootedTree M r₀) (v : M.V) : Finset M.D :=
  if hv : v = r₀ then ∅
  else insert (T.parentDart v hv) (insert (M.α (T.parentDart v hv)) (T.ancDarts (T.parent v hv)))
termination_by T.depth v
decreasing_by exact T.depth_parent_lt v hv

/-- Ancestor vertices on the unique path in `T` from `v` to `r₀` (inclusive). -/
def RootedTree.ancVerts (T : RootedTree M r₀) (v : M.V) : Finset M.V :=
  if hv : v = r₀ then {r₀}
  else insert v (T.ancVerts (T.parent v hv))
termination_by T.depth v
decreasing_by exact T.depth_parent_lt v hv

lemma RootedTree.ancDarts_root (T : RootedTree M r₀) : T.ancDarts r₀ = ∅ := by
  rw [RootedTree.ancDarts]; simp

lemma RootedTree.ancDarts_of_ne (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) :
    T.ancDarts v =
      insert (T.parentDart v hv) (insert (M.α (T.parentDart v hv)) (T.ancDarts (T.parent v hv))) := by
  rw [RootedTree.ancDarts]
  simp only [hv, ↓reduceDIte]

lemma RootedTree.ancVerts_root (T : RootedTree M r₀) : T.ancVerts r₀ = {r₀} := by
  rw [RootedTree.ancVerts]; simp

lemma RootedTree.ancVerts_of_ne (T : RootedTree M r₀) (v : M.V) (hv : v ≠ r₀) :
    T.ancVerts v = insert v (T.ancVerts (T.parent v hv)) := by
  rw [RootedTree.ancVerts]
  simp only [hv, ↓reduceDIte]

lemma RootedTree.self_mem_ancVerts (T : RootedTree M r₀) (v : M.V) : v ∈ T.ancVerts v := by
  by_cases hv : v = r₀
  · rw [hv, T.ancVerts_root]; simp
  · rw [T.ancVerts_of_ne v hv]; exact Finset.mem_insert_self _ _

lemma RootedTree.root_mem_ancVerts (T : RootedTree M r₀) (v : M.V) : r₀ ∈ T.ancVerts v := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → r₀ ∈ T.ancVerts x from this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = r₀
    · rw [h, T.ancVerts_root]; simp
    · have hlt := T.depth_parent_lt x h
      omega
  | succ n ih =>
    intro x hx
    by_cases h : x = r₀
    · rw [h, T.ancVerts_root]; simp
    · rw [T.ancVerts_of_ne x h]
      exact Finset.mem_insert_of_mem (ih (T.parent x h) (by have := T.depth_parent_lt' x h; omega))

lemma RootedTree.ancDarts_sub_tree (T : RootedTree M r₀) (v : M.V) :
    ∀ d ∈ T.ancDarts v, T.inTree d := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → ∀ d ∈ T.ancDarts x, T.inTree d from
    this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · rw [T.ancDarts_of_ne x h, Finset.mem_insert, Finset.mem_insert] at hd
      rcases hd with rfl | rfl | hd'
      · exact T.parentDart_inTree x h
      · exact (T.inTree_α _).mpr (T.parentDart_inTree x h)
      · exact ih (T.parent x h) (by have := T.depth_parent_lt' x h; omega) d hd'

lemma RootedTree.ancDarts_symm (T : RootedTree M r₀) (v : M.V) (d : M.D) :
    d ∈ T.ancDarts v ↔ M.α d ∈ T.ancDarts v := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → ∀ d : M.D, d ∈ T.ancDarts x ↔ M.α d ∈ T.ancDarts x from
    this (T.depth v) v (le_refl _) d
  intro n
  induction n with
  | zero =>
    intro x hx d
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root]; simp
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx d
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root]; simp
    · rw [T.ancDarts_of_ne x h]
      have hrec := ih (T.parent x h) (by have := T.depth_parent_lt' x h; omega) d
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hd')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (M.α_invol _)
        · exact Or.inr (Or.inr (hrec.mp hd'))
      · rintro (h1 | h2 | hd')
        · exact Or.inr (Or.inl (by rw [← h1, M.α_invol]))
        · exact Or.inl (M.α.injective h2)
        · exact Or.inr (Or.inr (hrec.mpr hd'))

lemma RootedTree.ancDarts_depth_le (T : RootedTree M r₀) (v : M.V) :
    ∀ d ∈ T.ancDarts v, T.depth (M.src d) ≤ T.depth v := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → ∀ d ∈ T.ancDarts x, T.depth (M.src d) ≤ T.depth x from
    this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · rw [T.ancDarts_of_ne x h, Finset.mem_insert, Finset.mem_insert] at hd
      have hlt := T.depth_parent_lt' x h
      rcases hd with rfl | rfl | hd'
      · rw [T.parentDart_src]
      · change T.depth (T.parent x h) ≤ T.depth x; omega
      · have hle := ih (T.parent x h) (by omega) d hd'
        omega

lemma RootedTree.ancDarts_src_mem_ancVerts (T : RootedTree M r₀) (v : M.V) :
    ∀ d ∈ T.ancDarts v, M.src d ∈ T.ancVerts v := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → ∀ d ∈ T.ancDarts x, M.src d ∈ T.ancVerts x from
    this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx d hd
    by_cases h : x = r₀
    · rw [h, T.ancDarts_root] at hd; exact (Finset.notMem_empty d hd).elim
    · rw [T.ancDarts_of_ne x h, Finset.mem_insert, Finset.mem_insert] at hd
      rw [T.ancVerts_of_ne x h]
      rcases hd with rfl | rfl | hd'
      · rw [T.parentDart_src]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (T.self_mem_ancVerts (T.parent x h))
      · exact Finset.mem_insert_of_mem (ih (T.parent x h) (by have := T.depth_parent_lt' x h; omega) d hd')

lemma RootedTree.ancVerts_erase_root_card_le (T : RootedTree M r₀) (v : M.V) :
    ((T.ancVerts v).erase r₀).card ≤ T.depth v := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → ((T.ancVerts x).erase r₀).card ≤ T.depth x from
    this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = r₀
    · rw [h, T.ancVerts_root]; simp
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx
    by_cases h : x = r₀
    · rw [h, T.ancVerts_root]; simp
    · rw [T.ancVerts_of_ne x h]
      have hsub : (insert x (T.ancVerts (T.parent x h))).erase r₀ ⊆
          insert x ((T.ancVerts (T.parent x h)).erase r₀) := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_insert] at hy
        rw [Finset.mem_insert, Finset.mem_erase]
        rcases hy.2 with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr ⟨hy.1, hy'⟩
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le x ((T.ancVerts (T.parent x h)).erase r₀)
      have hlt := T.depth_parent_lt' x h
      have hrec := ih (T.parent x h) (by omega)
      omega

/-- Exact vertex-degree parity of `T.ancDarts v`: odd iff `v ≠ r₀` and `x ∈ {v, r₀}`. -/
lemma RootedTree.ancDarts_deg_odd_iff (T : RootedTree M r₀) (v x : M.V) :
    Odd ((T.ancDarts v).filter (fun d => M.src d = x)).card ↔ (v ≠ r₀ ∧ (x = v ∨ x = r₀)) := by
  suffices ∀ n : ℕ, ∀ y : M.V, T.depth y ≤ n →
      ∀ x : M.V, Odd ((T.ancDarts y).filter (fun d => M.src d = x)).card ↔
        (y ≠ r₀ ∧ (x = y ∨ x = r₀)) from
    this (T.depth v) v (le_refl _) x
  intro n
  induction n with
  | zero =>
    intro y hy x
    by_cases h : y = r₀
    · rw [h, T.ancDarts_root]; simp
    · have := T.depth_parent_lt' y h; omega
  | succ n ih =>
    intro y hy x
    by_cases h : y = r₀
    · rw [h, T.ancDarts_root]; simp
    · let p := T.parent y h
      let dp := T.parentDart y h
      have hlt : T.depth p < T.depth y := T.depth_parent_lt' y h
      have hrec := ih p (by omega) x
      have hdp_not_in : dp ∉ T.ancDarts p := by
        intro hmem
        have hle := T.ancDarts_depth_le p dp hmem
        rw [T.parentDart_src] at hle
        omega
      have hαdp_not_in : M.α dp ∉ T.ancDarts p := fun hmem =>
        hdp_not_in ((T.ancDarts_symm p dp).mpr hmem)
      have hne_yp : y ≠ p := T.parentDart_src_ne_α_src y h |> fun hne => by
        rw [T.parentDart_src] at hne; exact hne
      have hsrc_dp : M.src dp = y := T.parentDart_src y h
      have hsrc_αdp : M.src (M.α dp) = p := rfl
      rw [T.ancDarts_of_ne y h]
      by_cases hxy : x = y
      · rw [hxy] at hrec ⊢
        have hfilt : (insert dp (insert (M.α dp) (T.ancDarts p))).filter (fun d => M.src d = y) =
            insert dp ((T.ancDarts p).filter (fun d => M.src d = y)) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hm, hsrc⟩
            · exact Or.inl rfl
            · exact (hne_yp hsrc.symm).elim
            · exact Or.inr ⟨hm, hsrc⟩
          · rintro (rfl | ⟨hm, hsrc⟩)
            · exact ⟨Or.inl rfl, hsrc_dp⟩
            · exact ⟨Or.inr (Or.inr hm), hsrc⟩
        have hnot_mem : dp ∉ (T.ancDarts p).filter (fun d => M.src d = y) := fun hm =>
          hdp_not_in (Finset.mem_filter.mp hm).1
        rw [hfilt, Finset.card_insert_of_notMem hnot_mem, Nat.odd_add_one]
        have hnot_odd : ¬ Odd ((T.ancDarts p).filter (fun d => M.src d = y)).card := by
          rw [hrec]
          rintro ⟨_, h1 | h2⟩
          · exact hne_yp h1
          · exact h h2
        simp [h, hnot_odd]
      · by_cases hxp : x = p
        · rw [hxp] at hrec hxy ⊢
          have hfilt : (insert dp (insert (M.α dp) (T.ancDarts p))).filter (fun d => M.src d = p) =
              insert (M.α dp) ((T.ancDarts p).filter (fun d => M.src d = p)) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | hm, hsrc⟩
              · exact (hne_yp (hsrc_dp.symm.trans hsrc)).elim
              · exact Or.inl rfl
              · exact Or.inr ⟨hm, hsrc⟩
            · rintro (rfl | ⟨hm, hsrc⟩)
              · exact ⟨Or.inr (Or.inl rfl), hsrc_αdp⟩
              · exact ⟨Or.inr (Or.inr hm), hsrc⟩
          have hnot_mem : M.α dp ∉ (T.ancDarts p).filter (fun d => M.src d = p) := fun hm =>
            hαdp_not_in (Finset.mem_filter.mp hm).1
          rw [hfilt, Finset.card_insert_of_notMem hnot_mem, Nat.odd_add_one, hrec]
          by_cases hpr : p = r₀
          · simp [h, hpr]
          · simp [h, hpr, hxy]
        · have hfilt : (insert dp (insert (M.α dp) (T.ancDarts p))).filter (fun d => M.src d = x) =
              (T.ancDarts p).filter (fun d => M.src d = x) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | hm, hsrc⟩
              · exact (hxy (hsrc.symm.trans hsrc_dp)).elim
              · exact (hxp (hsrc.symm.trans hsrc_αdp)).elim
              · exact ⟨hm, hsrc⟩
            · rintro ⟨hm, hsrc⟩
              exact ⟨Or.inr (Or.inr hm), hsrc⟩
          rw [hfilt, hrec]
          by_cases hxr : x = r₀
          · by_cases hpr : p = r₀
            · subst hxr; exact (hxp hpr.symm).elim
            · simp [h, hpr, hxr]
          · simp [h, hxy, hxp, hxr]

lemma card_symmDiff_odd_iff {α : Type} [DecidableEq α] (A B : Finset α) :
    Odd (symmDiff A B).card ↔ (Odd A.card ↔ ¬ Odd B.card) := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have h1 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have h2 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h3 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hsum : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by omega
  have hpar : Odd (symmDiff A B).card ↔ Odd (A.card + B.card) := by
    rw [← hsum, Nat.odd_add]
    simp
  rw [hpar, Nat.odd_add, Nat.not_odd_iff_even]

/-- Tree path darts between `u` and `w` (symmetric difference of ancestor dart sets). -/
def RootedTree.pathDarts (T : RootedTree M r₀) (u w : M.V) : Finset M.D :=
  symmDiff (T.ancDarts u) (T.ancDarts w)

/-- Tree path vertices between `u` and `w` (always contains both `u` and `w`). -/
def RootedTree.pathVerts (T : RootedTree M r₀) (u w : M.V) : Finset M.V :=
  insert u ((T.pathDarts u w).image M.src)

lemma RootedTree.pathDarts_comm (T : RootedTree M r₀) (u w : M.V) :
    T.pathDarts u w = T.pathDarts w u :=
  symmDiff_comm _ _

lemma RootedTree.pathDarts_sub_tree (T : RootedTree M r₀) (u w : M.V) :
    ∀ d ∈ T.pathDarts u w, T.inTree d := by
  intro d hd
  rw [RootedTree.pathDarts, Finset.mem_symmDiff] at hd
  rcases hd with ⟨h, _⟩ | ⟨h, _⟩
  · exact T.ancDarts_sub_tree u d h
  · exact T.ancDarts_sub_tree w d h

lemma RootedTree.pathDarts_symm (T : RootedTree M r₀) (u w : M.V) (d : M.D) :
    d ∈ T.pathDarts u w ↔ M.α d ∈ T.pathDarts u w := by
  dsimp only [RootedTree.pathDarts]
  rw [Finset.mem_symmDiff, Finset.mem_symmDiff, T.ancDarts_symm u d, T.ancDarts_symm w d]

lemma RootedTree.pathDarts_deg_odd_iff (T : RootedTree M r₀) (u w x : M.V) :
    Odd ((T.pathDarts u w).filter (fun d => M.src d = x)).card ↔ (u ≠ w ∧ (x = u ∨ x = w)) := by
  have hfilt : (T.pathDarts u w).filter (fun d => M.src d = x) =
      symmDiff ((T.ancDarts u).filter (fun d => M.src d = x))
               ((T.ancDarts w).filter (fun d => M.src d = x)) := by
    ext d
    simp only [Finset.mem_filter, RootedTree.pathDarts, Finset.mem_symmDiff]
    tauto
  rw [hfilt, card_symmDiff_odd_iff, T.ancDarts_deg_odd_iff u x, T.ancDarts_deg_odd_iff w x]
  by_cases huw : u = w
  · rw [huw]; tauto
  · by_cases hxu : x = u
    · rw [hxu]
      have hne_uw : u ≠ w := huw
      by_cases hur : u = r₀
      · rw [hur]; have hwr : w ≠ r₀ := fun h => hne_uw (hur.trans h.symm); simp [hwr, hwr.symm]
      · by_cases hwr : w = r₀
        · simp [hur, hwr]
        · simp [hur, hwr, hne_uw]
    · by_cases hxw : x = w
      · rw [hxw]
        have hne_wu : w ≠ u := Ne.symm huw
        by_cases hwr : w = r₀
        · rw [hwr]; have hur : u ≠ r₀ := fun h => huw (h.trans hwr.symm); simp [hur]
        · by_cases hur : u = r₀
          · simp [hur, hwr, Ne.symm hwr]
          · simp [hur, hwr, huw, hne_wu]
      · by_cases hxr : x = r₀
        · rw [hxr] at hxu hxw ⊢
          have hur : u ≠ r₀ := Ne.symm hxu
          have hwr : w ≠ r₀ := Ne.symm hxw
          simp [hur, hwr, hxu, hxw]
        · simp [hxu, hxw, hxr]

lemma RootedTree.left_mem_pathVerts (T : RootedTree M r₀) (u w : M.V) :
    u ∈ T.pathVerts u w :=
  Finset.mem_insert_self _ _

lemma RootedTree.right_mem_pathVerts (T : RootedTree M r₀) (u w : M.V) :
    w ∈ T.pathVerts u w := by
  by_cases huw : u = w
  · rw [← huw]; exact T.left_mem_pathVerts u u
  · have hodd : Odd ((T.pathDarts u w).filter (fun d => M.src d = w)).card :=
      (T.pathDarts_deg_odd_iff u w w).mpr ⟨huw, Or.inr rfl⟩
    have hpos : 0 < ((T.pathDarts u w).filter (fun d => M.src d = w)).card := by
      rcases hodd with ⟨k, hk⟩; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hd.1, hd.2⟩)

lemma RootedTree.pathVerts_comm (T : RootedTree M r₀) (u w : M.V) :
    T.pathVerts u w = T.pathVerts w u := by
  ext x
  constructor
  · intro hx
    rw [RootedTree.pathVerts, Finset.mem_insert] at hx
    rcases hx with hxu | hx
    · rw [hxu]; exact T.right_mem_pathVerts w u
    · rw [T.pathDarts_comm] at hx
      exact Finset.mem_insert_of_mem hx
  · intro hx
    rw [RootedTree.pathVerts, Finset.mem_insert] at hx
    rcases hx with hxw | hx
    · rw [hxw]; exact T.right_mem_pathVerts u w
    · rw [T.pathDarts_comm] at hx
      exact Finset.mem_insert_of_mem hx

lemma RootedTree.pathVerts_sub_ancVerts (T : RootedTree M r₀) (u w : M.V) :
    T.pathVerts u w ⊆ T.ancVerts u ∪ T.ancVerts w := by
  intro x hx
  rw [RootedTree.pathVerts, Finset.mem_insert, Finset.mem_image] at hx
  rw [Finset.mem_union]
  rcases hx with hxu | ⟨d, hd, rfl⟩
  · rw [hxu]; exact Or.inl (T.self_mem_ancVerts u)
  · rw [RootedTree.pathDarts, Finset.mem_symmDiff] at hd
    rcases hd with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (T.ancDarts_src_mem_ancVerts u d h)
    · exact Or.inr (T.ancDarts_src_mem_ancVerts w d h)

lemma RootedTree.pathVerts_erase_root_card_le (T : RootedTree M r₀) (u w : M.V) :
    ((T.pathVerts u w).erase r₀).card ≤ T.depth u + T.depth w := by
  have hsub : (T.pathVerts u w).erase r₀ ⊆
      ((T.ancVerts u).erase r₀) ∪ ((T.ancVerts w).erase r₀) := by
    intro x hx
    rw [Finset.mem_erase] at hx
    have hmem := T.pathVerts_sub_ancVerts u w hx.2
    rw [Finset.mem_union] at hmem ⊢
    rcases hmem with h | h
    · exact Or.inl (Finset.mem_erase.mpr ⟨hx.1, h⟩)
    · exact Or.inr (Finset.mem_erase.mpr ⟨hx.1, h⟩)
  calc
    ((T.pathVerts u w).erase r₀).card
        ≤ (((T.ancVerts u).erase r₀) ∪ ((T.ancVerts w).erase r₀)).card := Finset.card_le_card hsub
    _ ≤ ((T.ancVerts u).erase r₀).card + ((T.ancVerts w).erase r₀).card := Finset.card_union_le _ _
    _ ≤ T.depth u + T.depth w :=
          Nat.add_le_add (T.ancVerts_erase_root_card_le u) (T.ancVerts_erase_root_card_le w)

/-- Triangle inclusion for tree paths: `pathVerts y z ⊆ pathVerts x y ∪ pathVerts x z`. -/
lemma RootedTree.pathVerts_triangle (T : RootedTree M r₀) (x y z : M.V) :
    T.pathVerts y z ⊆ T.pathVerts x y ∪ T.pathVerts x z := by
  intro v hv
  rw [RootedTree.pathVerts, Finset.mem_insert, Finset.mem_image] at hv
  rw [Finset.mem_union]
  rcases hv with hvy | ⟨d, hd, rfl⟩
  · rw [hvy]; exact Or.inl (T.right_mem_pathVerts x y)
  · rw [RootedTree.pathDarts, Finset.mem_symmDiff] at hd
    have htri : d ∈ T.pathDarts x y ∨ d ∈ T.pathDarts x z := by
      simp only [RootedTree.pathDarts, Finset.mem_symmDiff]
      by_cases hx : d ∈ T.ancDarts x <;> tauto
    rcases htri with h | h
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, h, rfl⟩))
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, h, rfl⟩))

/-- If `d` is a tree dart from `y` to `z`, then `pathDarts y z = {d, M.α d}`. -/
lemma RootedTree.pathDarts_of_tree_dart (T : RootedTree M r₀) (d : M.D) (hd : T.inTree d) :
    T.pathDarts (M.src d) (M.src (M.α d)) = {d, M.α d} := by
  have hsrc_ne : M.src d ≠ M.src (M.α d) := by
    rcases (T.inTree_iff d).mp hd with ⟨hv, h1⟩ | ⟨hw, h2⟩
    · have hne := T.parentDart_src_ne_α_src (M.src d) hv
      rw [← h1] at hne
      exact hne
    · have hne := T.parentDart_src_ne_α_src (M.src (M.α d)) hw
      rw [← h2, M.α_invol] at hne
      exact hne.symm
  let E : Finset M.D := {d, M.α d}
  have hE_deg : ∀ x : M.V, Odd (E.filter (fun e => M.src e = x)).card ↔
      (x = M.src d ∨ x = M.src (M.α d)) := by
    intro x
    by_cases h1 : x = M.src d
    · subst h1
      have hf : E.filter (fun e => M.src e = M.src d) = {d} := by
        ext e; simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hs⟩
          · rfl
          · exact (hsrc_ne hs.symm).elim
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hf, Finset.card_singleton]; simp
    · by_cases h2 : x = M.src (M.α d)
      · subst h2
        have hf : E.filter (fun e => M.src e = M.src (M.α d)) = {M.α d} := by
          ext e; simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · exact (h1 hs.symm).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
        rw [hf, Finset.card_singleton]; simp
      · have hf : E.filter (fun e => M.src e = x) = ∅ := by
          ext e; simp only [E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hs
          · exact h1 hs.symm
          · exact h2 hs.symm
        rw [hf, Finset.card_empty]; simp [h1, h2]
  have hempty : symmDiff (T.pathDarts (M.src d) (M.src (M.α d))) E = ∅ := by
    apply T.tree_empty_of_even_deg
    · intro e he
      rw [Finset.mem_symmDiff] at he
      rcases he with ⟨h, _⟩ | ⟨h, _⟩
      · exact T.pathDarts_sub_tree _ _ e h
      · simp only [E, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hd
        · exact (T.inTree_α d).mpr hd
    · intro e
      rw [Finset.mem_symmDiff, Finset.mem_symmDiff, T.pathDarts_symm _ _ e]
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      have hα_iff : e = d ∨ e = M.α d ↔ M.α e = d ∨ M.α e = M.α d := by
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (M.α_invol d)
        · rintro (h | h)
          · exact Or.inr (by rw [← h, M.α_invol])
          · exact Or.inl (M.α.injective h)
      tauto
    · intro x
      have hf : (symmDiff (T.pathDarts (M.src d) (M.src (M.α d))) E).filter (fun e => M.src e = x) =
          symmDiff ((T.pathDarts (M.src d) (M.src (M.α d))).filter (fun e => M.src e = x))
                   (E.filter (fun e => M.src e = x)) := by
        ext e
        rw [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_filter]
        tauto
      rw [hf, ← Nat.not_odd_iff_even, card_symmDiff_odd_iff, T.pathDarts_deg_odd_iff, hE_deg]
      have h_iff : (M.src d ≠ M.src (M.α d) ∧ (x = M.src d ∨ x = M.src (M.α d))) ↔
          (x = M.src d ∨ x = M.src (M.α d)) := by simp [hsrc_ne]
      rw [h_iff]
      tauto
  exact symmDiff_eq_bot.mp hempty

lemma RootedTree.pathVerts_step_tree (T : RootedTree M r₀) (x : M.V) (d : M.D) (hd : T.inTree d) :
    T.pathVerts x (M.src (M.α d)) ⊆ insert (M.src (M.α d)) (T.pathVerts x (M.src d)) := by
  intro v hv
  have hmem : v ∈ T.pathVerts x (M.src d) ∪ T.pathVerts (M.src d) (M.src (M.α d)) := by
    have htri' := T.pathVerts_triangle (M.src d) x (M.src (M.α d))
    have h1 := htri' hv
    rw [Finset.mem_union, T.pathVerts_comm (M.src d) x] at h1
    exact Finset.mem_union.mpr h1
  rw [Finset.mem_union] at hmem
  rcases hmem with h | h
  · exact Finset.mem_insert_of_mem h
  · rw [RootedTree.pathVerts, T.pathDarts_of_tree_dart d hd] at h
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at h
    rcases h with hv1 | ⟨e, he1 | he2, he3⟩
    · rw [hv1]; exact Finset.mem_insert_of_mem (T.right_mem_pathVerts x (M.src d))
    · rw [← he3, he1]; exact Finset.mem_insert_of_mem (T.right_mem_pathVerts x (M.src d))
    · rw [← he3, he2]; exact Finset.mem_insert_self _ _

/-- Every vertex reaches `r₀` in `deleteEdge M d₀` when `d₀ ∉ T`. -/
lemma RootedTree.deleteEdge_sameComp_root (T : RootedTree M r₀) (d₀ : M.D) (hnt : ¬ T.inTree d₀)
    (v : M.V) : (deleteEdge M d₀).SameComp v r₀ := by
  suffices ∀ n : ℕ, ∀ x : M.V, T.depth x ≤ n → (deleteEdge M d₀).SameComp x r₀ from
    this (T.depth v) v (le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = r₀
    · rw [h]; exact dm_sameComp_refl _ _
    · have := T.depth_parent_lt' x h; omega
  | succ n ih =>
    intro x hx
    by_cases h : x = r₀
    · rw [h]; exact dm_sameComp_refl _ _
    · have hrec := ih (T.parent x h) (by have := T.depth_parent_lt' x h; omega)
      have hne1 : T.parentDart x h ≠ d₀ := fun heq => hnt (heq ▸ T.parentDart_inTree x h)
      have hne2 : T.parentDart x h ≠ M.α d₀ := fun heq =>
        hnt ((T.inTree_α d₀).mp (heq ▸ T.parentDart_inTree x h))
      have hadj : (deleteEdge M d₀).Adj x (T.parent x h) :=
        (deleteEdge_adj_iff M d₀ _ _).mpr ⟨T.parentDart x h, hne1, hne2, T.parentDart_src x h, rfl⟩
      exact dm_sameComp_trans (deleteEdge M d₀) (Relation.ReflTransGen.single hadj) hrec

/-- In a planar map, every co-tree dart `d₀ ∉ T` separates two DISTINCT faces. -/
lemma RootedTree.coTree_not_sameFace (T : RootedTree M r₀) (hP : M.IsPlanar)
    (d₀ : M.D) (hnt : ¬ T.inTree d₀) : ¬ M.SameFace d₀ (M.α d₀) := by
  apply planar_not_sameFace_of_not_bridge M hP d₀
  exact dm_sameComp_trans (deleteEdge M d₀)
    (T.deleteEdge_sameComp_root d₀ hnt (M.src d₀))
    (dm_sameComp_symm (deleteEdge M d₀) (T.deleteEdge_sameComp_root d₀ hnt (M.src (M.α d₀))))

end RootedTrees

section FaceCutsAndDualTree

variable {M : DartMap} {r₀ : M.V}

/-- The face (`φ`-orbit class) of a dart `d`. -/
def faceOf (M : DartMap) (d : M.D) : Quot M.SameFace :=
  Quot.mk M.SameFace d

lemma faceOf_eq_iff (M : DartMap) (d₁ d₂ : M.D) :
    faceOf M d₁ = faceOf M d₂ ↔ M.SameFace d₁ d₂ :=
  (sameOrbit_iff_quot_eq M.φ d₁ d₂).symm

lemma faceOf_σ_eq_faceOf_α (M : DartMap) (d : M.D) :
    faceOf M (M.σ d) = faceOf M (M.α d) :=
  Quot.sound (dm_sameFace_σ_α M d)

/-- The set of darts crossing a face bipartition `A : Quot M.SameFace → Prop`. -/
def faceCut (M : DartMap) (A : Quot M.SameFace → Prop) [DecidablePred A] : Finset M.D :=
  Finset.univ.filter (fun d => decide (A (faceOf M d)) ≠ decide (A (faceOf M (M.α d))))

lemma mem_faceCut_iff (M : DartMap) (A : Quot M.SameFace → Prop) [DecidablePred A] (d : M.D) :
    d ∈ faceCut M A ↔ (A (faceOf M d) ↔ ¬ A (faceOf M (M.α d))) := by
  simp only [faceCut, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  by_cases h1 : A (faceOf M d) <;> by_cases h2 : A (faceOf M (M.α d)) <;> simp [h1, h2]

lemma faceCut_symm (M : DartMap) (A : Quot M.SameFace → Prop) [DecidablePred A] (d : M.D) :
    d ∈ faceCut M A ↔ M.α d ∈ faceCut M A := by
  simp only [faceCut, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol, ne_comm]

/-- Every face cut has EVEN degree at every vertex `v : M.V`! -/
lemma faceCut_even_deg (M : DartMap) (A : Quot M.SameFace → Prop) [DecidablePred A] (v : M.V) :
    Even ((faceCut M A).filter (fun d => M.src d = v)).card := by
  let Fv := Finset.univ.filter (fun d : M.D => M.src d = v)
  let X := Fv.filter (fun d => decide (A (faceOf M d)) = true)
  let Y := Fv.filter (fun d => decide (A (faceOf M (M.σ d))) = true)
  have hXY_card : X.card = Y.card := by
    refine Finset.card_bij (fun d _ => M.σ⁻¹ d) ?_ ?_ ?_
    · intro d hd
      simp only [X, Y, Fv, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨by rw [dm_src_σ_inv]; exact hd.1, by rw [perm_apply_inv]; exact hd.2⟩
    · intro a _ b _ h; exact M.σ⁻¹.injective h
    · intro d hd
      refine ⟨M.σ d, ?_, perm_inv_apply M.σ d⟩
      simp only [X, Y, Fv, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨by rw [M.src_σ]; exact hd.1, hd.2⟩
  have hdiff_eq : (X \ Y).card = (Y \ X).card := by
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    omega
  have hunion : (faceCut M A).filter (fun d => M.src d = v) = (X \ Y) ∪ (Y \ X) := by
    ext d
    simp only [Finset.mem_filter, faceCut, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, X, Y, Fv, faceOf_σ_eq_faceOf_α M d]
    by_cases hs : M.src d = v
    · cases decide (A (faceOf M d)) <;> cases decide (A (faceOf M (M.α d))) <;> simp [hs]
    · simp [hs]
  rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, hdiff_eq]
  exact ⟨(Y \ X).card, rfl⟩

/-- If `M` is connected and `A` is a nontrivial face bipartition, then `faceCut M A` is nonempty. -/
lemma faceCut_nonempty_of_connected (M : DartMap)
    (hconn : ∀ u v : M.V, M.SameComp u v)
    (A : Quot M.SameFace → Prop) [DecidablePred A]
    (hA1 : ∃ f, A f) (hA0 : ∃ f, ¬ A f) :
    (faceCut M A).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hα_inv : ∀ d : M.D, A (faceOf M d) ↔ A (faceOf M (M.α d)) := by
    intro d
    have hnd : d ∉ faceCut M A := by rw [hemp]; exact Finset.notMem_empty d
    rw [mem_faceCut_iff] at hnd
    tauto
  have hσ_inv : ∀ d : M.D, A (faceOf M d) ↔ A (faceOf M (M.σ d)) := by
    intro d
    rw [faceOf_σ_eq_faceOf_α]
    exact hα_inv d
  have hfib : ∀ d₁ d₂ : M.D, M.src d₁ = M.src d₂ → (A (faceOf M d₁) ↔ A (faceOf M d₂)) := by
    intro d₁ d₂ hsrc
    rcases M.σ_trans d₁ d₂ hsrc with ⟨k, hk⟩
    rw [← hk]
    clear hk hsrc
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hσ_inv _)
  obtain ⟨f1, hf1⟩ := hA1
  obtain ⟨f0, hf0⟩ := hA0
  obtain ⟨d1, rfl⟩ := Quot.exists_rep f1
  obtain ⟨d0, rfl⟩ := Quot.exists_rep f0
  have hcomp : ∀ u v : M.V, M.SameComp u v →
      ∀ (a b : M.D), M.src a = u → M.src b = v → (A (faceOf M a) ↔ A (faceOf M b)) := by
    intro u v hsc
    induction hsc with
    | refl =>
      intro a b ha hb
      exact hfib a b (ha.trans hb.symm)
    | @tail y z _ hstep ih =>
      intro a b ha hb
      rcases hstep with ⟨e, he1, he2⟩
      exact (ih a e ha he1).trans ((hα_inv e).trans (hfib (M.α e) b (he2.trans hb.symm)))
  exact hf0 ((hcomp (M.src d1) (M.src d0) (hconn _ _) d1 d0 rfl rfl).mp hf1)

/-- Dual adjacency along co-tree edges `E \ T`. -/
def RootedTree.dualAdj (T : RootedTree M r₀) (f₁ f₂ : Quot M.SameFace) : Prop :=
  ∃ d : M.D, ¬ T.inTree d ∧ faceOf M d = f₁ ∧ faceOf M (M.α d) = f₂

/-- Dual adjacency along co-tree edges excluding `{d_e, M.α d_e}`. -/
def RootedTree.dualAdjAvoid (T : RootedTree M r₀) (d_e : M.D) (f₁ f₂ : Quot M.SameFace) : Prop :=
  ∃ d : M.D, ¬ T.inTree d ∧ d ≠ d_e ∧ d ≠ M.α d_e ∧ faceOf M d = f₁ ∧ faceOf M (M.α d) = f₂

lemma RootedTree.dualAdj_symm (T : RootedTree M r₀) {f₁ f₂ : Quot M.SameFace}
    (h : T.dualAdj f₁ f₂) : T.dualAdj f₂ f₁ := by
  rcases h with ⟨d, hnt, rfl, rfl⟩
  exact ⟨M.α d, fun ht => hnt ((T.inTree_α d).mp ht), rfl, by rw [M.α_invol]⟩

lemma RootedTree.dualAdjAvoid_symm (T : RootedTree M r₀) (d_e : M.D) {f₁ f₂ : Quot M.SameFace}
    (h : T.dualAdjAvoid d_e f₁ f₂) : T.dualAdjAvoid d_e f₂ f₁ := by
  rcases h with ⟨d, hnt, h1, h2, rfl, rfl⟩
  exact ⟨M.α d, fun ht => hnt ((T.inTree_α d).mp ht),
    fun heq => h2 (by rw [← heq, M.α_invol]),
    fun heq => h1 (M.α.injective heq), rfl, by rw [M.α_invol]⟩

lemma RootedTree.dualSameComp_symm (T : RootedTree M r₀) {f₁ f₂ : Quot M.SameFace}
    (h : Relation.ReflTransGen T.dualAdj f₁ f₂) : Relation.ReflTransGen T.dualAdj f₂ f₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (T.dualAdj_symm hs)) ih

lemma RootedTree.dualAvoidComp_symm (T : RootedTree M r₀) (d_e : M.D) {f₁ f₂ : Quot M.SameFace}
    (h : Relation.ReflTransGen (T.dualAdjAvoid d_e) f₁ f₂) :
    Relation.ReflTransGen (T.dualAdjAvoid d_e) f₂ f₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (T.dualAdjAvoid_symm d_e hs)) ih

/-- For any connected `M`, the co-tree dual graph `T* = E \ T` is connected on `Quot M.SameFace`. -/
theorem RootedTree.dualTree_connected (T : RootedTree M r₀)
    (hconn : ∀ u v : M.V, M.SameComp u v) :
    ∀ f₁ f₂ : Quot M.SameFace, Relation.ReflTransGen T.dualAdj f₁ f₂ := by
  classical
  intro f₁ f₂
  by_contra hnot
  let A : Quot M.SameFace → Prop := fun f => Relation.ReflTransGen T.dualAdj f₁ f
  have hne : (faceCut M A).Nonempty :=
    faceCut_nonempty_of_connected M hconn A ⟨f₁, Relation.ReflTransGen.refl⟩ ⟨f₂, hnot⟩
  have hsub : ∀ d ∈ faceCut M A, T.inTree d := by
    intro d hd
    by_contra hnt
    rw [mem_faceCut_iff] at hd
    have hadj : T.dualAdj (faceOf M d) (faceOf M (M.α d)) := ⟨d, hnt, rfl, rfl⟩
    have hiff : A (faceOf M d) ↔ A (faceOf M (M.α d)) :=
      ⟨fun h => Relation.ReflTransGen.trans h (Relation.ReflTransGen.single hadj),
       fun h => Relation.ReflTransGen.trans h (Relation.ReflTransGen.single (T.dualAdj_symm hadj))⟩
    tauto
  have hemp : faceCut M A = ∅ :=
    T.tree_empty_of_even_deg (faceCut M A) hsub (faceCut_symm M A) (faceCut_even_deg M A)
  exact Finset.Nonempty.ne_empty hne hemp

/-- Elementary finite-graph lower bound: on a finite vertex set `W`, an `inv`-symmetric edge-dart set
    `E` of cardinality `2 * m` leaves at least `|W| - m` connected components. -/
lemma graph_comp_lower_bound {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (s : D → W) (inv : Equiv.Perm D) (hinv : ∀ d, inv (inv d) = d) (hne : ∀ d, inv d ≠ d)
    (E : Finset D) (hE : ∀ d, d ∈ E ↔ inv d ∈ E) :
    Fintype.card W ≤
      Nat.card (Quot (Relation.ReflTransGen (fun x y => ∃ d ∈ E, s d = x ∧ s (inv d) = y))) +
        E.card / 2 := by
  classical
  suffices h : ∀ k : ℕ, ∀ (F : Finset D), (∀ d, d ∈ F ↔ inv d ∈ F) → F.card = k →
      Fintype.card W ≤
        Nat.card (Quot (Relation.ReflTransGen (fun x y => ∃ d ∈ F, s d = x ∧ s (inv d) = y))) +
          F.card / 2 from h E.card E hE rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F hF hk
    by_cases hemp : F = ∅
    · subst hemp
      have hrel : ∀ x y : W,
          Relation.ReflTransGen (fun a b => ∃ d ∈ (∅ : Finset D), s d = a ∧ s (inv d) = b) x y ↔
            x = y := by
        intro x y
        constructor
        · intro h; induction h with
          | refl => rfl
          | tail _ hs _ => rcases hs with ⟨d, hd, _⟩; exact (Finset.notMem_empty d hd).elim
        · rintro rfl; exact Relation.ReflTransGen.refl
      let eqv : Quot (Relation.ReflTransGen (fun a b => ∃ d ∈ (∅ : Finset D), s d = a ∧ s (inv d) = b)) ≃ W :=
        { toFun := Quot.lift id (fun _ _ h => (hrel _ _).mp h)
          invFun := Quot.mk _
          left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Finset.card_empty]
      omega
    · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let F' := (F.erase d₀).erase (inv d₀)
      have hF'_sym : ∀ d, d ∈ F' ↔ inv d ∈ F' := by
        intro d
        simp only [F', Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, hm⟩
          exact ⟨fun heq => h2 (inv.injective heq), fun heq => h1 (by rw [← heq, hinv]), (hF d).mp hm⟩
        · rintro ⟨h1, h2, hm⟩
          exact ⟨fun heq => h2 (by rw [heq, hinv]), fun heq => h1 (by rw [heq]), (hF d).mpr hm⟩
      have hinv_mem : inv d₀ ∈ F.erase d₀ :=
        Finset.mem_erase.mpr ⟨hne d₀, (hF d₀).mp hd₀⟩
      have hcard' : F'.card + 2 = F.card := by
        have h1 := Finset.card_erase_of_mem hd₀
        have h2 := Finset.card_erase_of_mem hinv_mem
        have hpos1 : 0 < F.card := Finset.card_pos.mpr ⟨d₀, hd₀⟩
        have hpos2 : 0 < (F.erase d₀).card := Finset.card_pos.mpr ⟨inv d₀, hinv_mem⟩
        dsimp only [F']
        omega
      have hrec := ih F'.card (by omega) F' hF'_sym rfl
      -- Compare component counts of `F'` and `F`: deleting `{d₀, inv d₀}` adds at most 1 component!
      let R' := Relation.ReflTransGen (fun x y => ∃ d ∈ F', s d = x ∧ s (inv d) = y)
      let R := Relation.ReflTransGen (fun x y => ∃ d ∈ F, s d = x ∧ s (inv d) = y)
      have hR'_sym : ∀ x y, R' x y → R' y x := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ihs =>
          rcases hs with ⟨d, hd, rfl, rfl⟩
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single ⟨inv d, (hF'_sym d).mp hd, rfl, by rw [hinv]⟩) ihs
      have hR'_imp : ∀ x y, R' x y → R x y := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ihs =>
          rcases hs with ⟨d, hd, rfl, rfl⟩
          have hdF : d ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
          exact Relation.ReflTransGen.trans ihs (Relation.ReflTransGen.single ⟨d, hdF, rfl, rfl⟩)
      have hR_split : ∀ x y, R x y ↔
          R' x y ∨ (R' x (s d₀) ∧ R' (s (inv d₀)) y) ∨ (R' x (s (inv d₀)) ∧ R' (s d₀) y) := by
        intro x y
        constructor
        · intro h
          induction h with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | tail _ hs ihs =>
            rcases hs with ⟨d, hd, rfl, rfl⟩
            by_cases h1 : d = d₀
            · rw [h1] at ihs ⊢
              rcases ihs with ha | ⟨ha, _⟩ | ⟨ha, _⟩
              · exact Or.inr (Or.inl ⟨ha, Relation.ReflTransGen.refl⟩)
              · exact Or.inr (Or.inl ⟨ha, Relation.ReflTransGen.refl⟩)
              · exact Or.inl ha
            · by_cases h2 : d = inv d₀
              · rw [h2] at ihs ⊢
                rw [hinv]
                rcases ihs with ha | ⟨ha, _⟩ | ⟨ha, _⟩
                · exact Or.inr (Or.inr ⟨ha, Relation.ReflTransGen.refl⟩)
                · exact Or.inl ha
                · exact Or.inr (Or.inr ⟨ha, Relation.ReflTransGen.refl⟩)
              · have hd' : d ∈ F' :=
                  Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hd⟩⟩
                have hstep : R' (s d) (s (inv d)) := Relation.ReflTransGen.single ⟨d, hd', rfl, rfl⟩
                rcases ihs with ha | ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inl (Relation.ReflTransGen.trans ha hstep)
                · exact Or.inr (Or.inl ⟨ha, Relation.ReflTransGen.trans hb hstep⟩)
                · exact Or.inr (Or.inr ⟨ha, Relation.ReflTransGen.trans hb hstep⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hR'_imp x y h
          · exact Relation.ReflTransGen.trans (hR'_imp _ _ h1)
              (Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨d₀, hd₀, rfl, rfl⟩)
                (hR'_imp _ _ h2))
          · exact Relation.ReflTransGen.trans (hR'_imp _ _ h1)
              (Relation.ReflTransGen.trans
                (Relation.ReflTransGen.single ⟨inv d₀, (hF d₀).mp hd₀, rfl, by rw [hinv]⟩)
                (hR'_imp _ _ h2))
      have hcard_le : Nat.card (Quot R') ≤ Nat.card (Quot R) + 1 := by
        -- Inject `Quot R'` into `Option (Quot R)` sending `[s (inv d₀)]'` to `none` and others to `some [x]`!
        let f : Quot R' → Option (Quot R) :=
          Quot.lift (fun x => if R' x (s (inv d₀)) then none else some (Quot.mk R x)) (by
            intro x y hxy
            have hiff : R' x (s (inv d₀)) ↔ R' y (s (inv d₀)) :=
              ⟨fun h => Relation.ReflTransGen.trans (hR'_sym _ _ hxy) h,
               fun h => Relation.ReflTransGen.trans hxy h⟩
            by_cases hx : R' x (s (inv d₀))
            · have hy : R' y (s (inv d₀)) := hiff.mp hx; simp [hx, hy]
            · have hy : ¬ R' y (s (inv d₀)) := fun h => hx (hiff.mpr h)
              simp only [hx, hy, ↓reduceIte]
              congr 1; exact Quot.sound (hR'_imp _ _ hxy))
        have hinj : Function.Injective f := by
          intro c1 c2
          refine Quot.inductionOn c1 (fun x => Quot.inductionOn c2 (fun y h => ?_))
          dsimp only [f] at h
          by_cases hx : R' x (s (inv d₀)) <;> by_cases hy : R' y (s (inv d₀))
          · exact Quot.sound (Relation.ReflTransGen.trans hx (hR'_sym _ _ hy))
          · simp [hx, hy] at h
          · simp [hx, hy] at h
          · simp only [hx, hy, ↓reduceIte, Option.some.injEq] at h
            have hRxy : R x y := by
              have hEq : Equivalence R :=
                { refl := fun _ => Relation.ReflTransGen.refl
                  symm := fun {a b} hab => by
                    induction hab with
                    | refl => exact Relation.ReflTransGen.refl
                    | tail _ hs ihs =>
                      rcases hs with ⟨d, hd, rfl, rfl⟩
                      exact Relation.ReflTransGen.trans
                        (Relation.ReflTransGen.single ⟨inv d, (hF d).mp hd, rfl, by rw [hinv]⟩) ihs
                  trans := Relation.ReflTransGen.trans }
              let setoidR : Setoid W := ⟨R, hEq⟩
              exact Quotient.exact (s := setoidR) h
            rcases (hR_split x y).mp hRxy with h' | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Quot.sound h'
            · exact (hy (hR'_sym _ _ h2)).elim
            · exact (hx h1).elim
        have hfin : Finite (Quot R) := Finite.of_surjective _ Quot.exists_rep
        have hle := Nat.card_le_card_of_injective f hinj
        rw [nat_card_option] at hle
        exact hle
      change Fintype.card W ≤ Nat.card (Quot R') + F'.card / 2 at hrec
      change Fintype.card W ≤ Nat.card (Quot R) + F.card / 2
      omega

/-- In a connected planar map with `2 ≤ |V|`, deleting any co-tree edge `{d_e, M.α d_e}`
    disconnects its two incident faces in the dual tree `T* \ {e}`. -/
theorem RootedTree.dualTree_cut_disconnects (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) :
    ¬ Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M d_e) (faceOf M (M.α d_e)) := by
  classical
  have hIso0 : M.numIsolated = 0 := by
    rw [DartMap.numIsolated, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    push Not
    obtain ⟨w, hw⟩ : ∃ w : M.V, w ≠ v := by
      by_contra hall
      push Not at hall
      have hle : Fintype.card M.V ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [hall a, hall b]
      omega
    have hsc := hconn v w
    cases hsc using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hw rfl).elim
    | head hs _ _ =>
      rcases hs with ⟨d, hd, _⟩
      exact ⟨d, hd⟩
  have hComp1 : M.numComponents = 1 := by
    have : Unique (Quot M.SameComp) :=
      { default := Quot.mk _ r₀
        uniq := fun c => Quot.inductionOn c (fun v => Quot.sound (hconn v r₀)) }
    exact Nat.card_unique
  have hEuler : Fintype.card M.V + M.numDartFaces = M.numEdges + 2 := by
    simp only [DartMap.IsPlanar, DartMap.numFaces, hIso0, add_zero, hComp1] at hP
    omega
  have hco_card : T.coDarts.card = 2 * (M.numDartFaces - 1) := by
    have h1 := T.coDarts_card
    have h2 := dm_two_mul_numEdges M
    omega
  let E : Finset M.D := (T.coDarts.erase d_e).erase (M.α d_e)
  have hd_mem : d_e ∈ T.coDarts := by
    simp only [RootedTree.coDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : T.inTreeB d_e
    · rfl
    · exact (hnt h).elim
  have hα_mem : M.α d_e ∈ T.coDarts.erase d_e := by
    refine Finset.mem_erase.mpr ⟨M.α_ne_self d_e, ?_⟩
    simp only [RootedTree.coDarts, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : T.inTreeB (M.α d_e)
    · rfl
    · exact (hnt ((T.inTree_α d_e).mp h)).elim
  have hE_card : E.card + 2 = T.coDarts.card := by
    have h1 := Finset.card_erase_of_mem hd_mem
    have h2 := Finset.card_erase_of_mem hα_mem
    have hpos1 : 0 < T.coDarts.card := Finset.card_pos.mpr ⟨d_e, hd_mem⟩
    have hpos2 : 0 < (T.coDarts.erase d_e).card := Finset.card_pos.mpr ⟨M.α d_e, hα_mem⟩
    dsimp only [E]
    omega
  have hE_sym : ∀ d : M.D, d ∈ E ↔ M.α d ∈ E := by
    intro d
    simp only [E, RootedTree.coDarts, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    have hα_inT : T.inTreeB (M.α d) = false ↔ T.inTreeB d = false := by
      have h : T.inTreeB (M.α d) = T.inTreeB d := Bool.eq_iff_iff.mpr (T.inTree_α d)
      rw [h]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun heq => h2 (M.α.injective heq), fun heq => h1 (by rw [← heq, M.α_invol]),
        hα_inT.mpr h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun heq => h2 (by rw [heq, M.α_invol]), fun heq => h1 (by rw [heq]),
        hα_inT.mp h3⟩
  have hF_fin : Finite (Quot M.SameFace) := Finite.of_surjective _ Quot.exists_rep
  cases nonempty_fintype (Quot M.SameFace)
  have hlb := graph_comp_lower_bound (W := Quot M.SameFace) (faceOf M) M.α M.α_invol M.α_ne_self E hE_sym
  have hF_card : Fintype.card (Quot M.SameFace) = M.numDartFaces :=
    (Nat.card_eq_fintype_card).symm
  have hrel_eq : (fun x y => ∃ d ∈ E, faceOf M d = x ∧ faceOf M (M.α d) = y) = T.dualAdjAvoid d_e := by
    ext x y
    simp only [RootedTree.dualAdjAvoid, E, RootedTree.coDarts, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, RootedTree.inTree]
    constructor
    · rintro ⟨d, ⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨d, by simp [h3], h2, h1, h4, h5⟩
    · rintro ⟨d, hnt', h1, h2, h4, h5⟩
      refine ⟨d, ⟨h2, h1, ?_⟩, h4, h5⟩
      cases h : T.inTreeB d
      · rfl
      · exact (hnt' h).elim
  rw [hF_card, hrel_eq] at hlb
  have hF_ge2 : 2 ≤ M.numDartFaces := by
    have : 2 ≤ T.coDarts.card := by omega
    omega
  have hge2 : 2 ≤ Nat.card (Quot (Relation.ReflTransGen (T.dualAdjAvoid d_e))) := by omega
  intro hreach
  -- If `faceOf M d_e` and `faceOf M (M.α d_e)` are still connected in `T* \ {e}`,
  -- then `T* \ {e}` is still connected, so `Nat.card = 1`, contradicting `2 ≤ Nat.card`!
  have hall : ∀ f₁ f₂ : Quot M.SameFace, Relation.ReflTransGen (T.dualAdjAvoid d_e) f₁ f₂ := by
    intro f₁ f₂
    have hfull := T.dualTree_connected hconn f₁ f₂
    induction hfull with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      rcases hs with ⟨d, hnt', rfl, rfl⟩
      by_cases h1 : d = d_e
      · rw [h1] at ih ⊢
        exact Relation.ReflTransGen.trans ih hreach
      · by_cases h2 : d = M.α d_e
        · rw [h2] at ih ⊢
          rw [M.α_invol]
          exact Relation.ReflTransGen.trans ih (T.dualAvoidComp_symm d_e hreach)
        · exact Relation.ReflTransGen.trans ih
            (Relation.ReflTransGen.single ⟨d, hnt', h1, h2, rfl, rfl⟩)
  have : Unique (Quot (Relation.ReflTransGen (T.dualAdjAvoid d_e))) :=
    { default := Quot.mk _ (faceOf M d_e)
      uniq := fun c => Quot.inductionOn c (fun f => Quot.sound (hall f (faceOf M d_e))) }
  have hone : Nat.card (Quot (Relation.ReflTransGen (T.dualAdjAvoid d_e))) = 1 := Nat.card_unique
  omega

/-- The set of faces on the `faceOf M d_e` side of the cut `{d_e, M.α d_e}` in `T*`. -/
noncomputable def RootedTree.dualIn (T : RootedTree M r₀) (d_e : M.D) : Set (Quot M.SameFace) :=
  {f | Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M d_e) f}

lemma RootedTree.dualIn_partition (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) (f : Quot M.SameFace) :
    f ∈ T.dualIn (M.α d_e) ↔ f ∉ T.dualIn d_e := by
  have havoid_symm : T.dualAdjAvoid (M.α d_e) = T.dualAdjAvoid d_e := by
    ext x y
    simp only [RootedTree.dualAdjAvoid, M.α_invol]
    constructor
    · rintro ⟨d, h1, h2, h3, h4, h5⟩; exact ⟨d, h1, h3, h2, h4, h5⟩
    · rintro ⟨d, h1, h2, h3, h4, h5⟩; exact ⟨d, h1, h3, h2, h4, h5⟩
  have hdisc := T.dualTree_cut_disconnects hP hconn hV2 d_e hnt
  constructor
  · intro hα hd
    dsimp only [RootedTree.dualIn, Set.mem_ofPred_eq] at hα hd
    rw [havoid_symm] at hα
    exact hdisc (Relation.ReflTransGen.trans hd (T.dualAvoidComp_symm d_e hα))
  · intro hnot
    dsimp only [RootedTree.dualIn, Set.mem_ofPred_eq] at hnot ⊢
    rw [havoid_symm]
    have hreach_full := T.dualTree_connected hconn (faceOf M d_e) f
    suffices ∀ g : Quot M.SameFace, Relation.ReflTransGen T.dualAdj (faceOf M d_e) g →
        Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M d_e) g ∨
        Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M (M.α d_e)) g by
      exact (this f hreach_full).resolve_left hnot
    intro g hg
    induction hg with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ hs ih =>
      rcases hs with ⟨d, hnt', rfl, rfl⟩
      by_cases h1 : d = d_e
      · rw [h1]; exact Or.inr Relation.ReflTransGen.refl
      · by_cases h2 : d = M.α d_e
        · rw [h2, M.α_invol]; exact Or.inl Relation.ReflTransGen.refl
        · have hadj : T.dualAdjAvoid d_e (faceOf M d) (faceOf M (M.α d)) :=
            ⟨d, hnt', h1, h2, rfl, rfl⟩
          have hstep := Relation.ReflTransGen.single hadj
          rcases ih with ha | hb
          · exact Or.inl (Relation.ReflTransGen.trans ha hstep)
          · exact Or.inr (Relation.ReflTransGen.trans hb hstep)

lemma RootedTree.face_mem_dualIn (T : RootedTree M r₀) (d_e : M.D) :
    faceOf M d_e ∈ T.dualIn d_e :=
  Relation.ReflTransGen.refl

lemma RootedTree.face_α_not_mem_dualIn (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) :
    faceOf M (M.α d_e) ∉ T.dualIn d_e :=
  T.dualTree_cut_disconnects hP hconn hV2 d_e hnt

/-- Exact characterization of the face cut of `T.dualIn d_e`: it is `{d_e, M.α d_e}` together
    with the unique tree path `T.pathDarts (M.src d_e) (M.src (M.α d_e))`! -/
theorem RootedTree.faceCut_dualIn_eq (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) [DecidablePred (fun f => f ∈ T.dualIn d_e)] :
    faceCut M (fun f => f ∈ T.dualIn d_e) =
      insert d_e (insert (M.α d_e) (T.pathDarts (M.src d_e) (M.src (M.α d_e)))) := by
  let A : Quot M.SameFace → Prop := fun f => f ∈ T.dualIn d_e
  let Fcut := faceCut M A
  have hd_in : d_e ∈ Fcut := by
    rw [mem_faceCut_iff]
    exact ⟨fun _ => T.face_α_not_mem_dualIn hP hconn hV2 d_e hnt,
           fun _ => T.face_mem_dualIn d_e⟩
  have hα_in : M.α d_e ∈ Fcut := (faceCut_symm M A d_e).mp hd_in
  have hco_only : ∀ d ∈ Fcut, ¬ T.inTree d → d = d_e ∨ d = M.α d_e := by
    intro d hd hnt'
    by_contra hboth
    push Not at hboth
    rw [mem_faceCut_iff] at hd
    have hadj : T.dualAdjAvoid d_e (faceOf M d) (faceOf M (M.α d)) :=
      ⟨d, hnt', hboth.1, hboth.2, rfl, rfl⟩
    have hiff : A (faceOf M d) ↔ A (faceOf M (M.α d)) :=
      ⟨fun h => Relation.ReflTransGen.trans h (Relation.ReflTransGen.single hadj),
       fun h => Relation.ReflTransGen.trans h (Relation.ReflTransGen.single (T.dualAdjAvoid_symm d_e hadj))⟩
    tauto
  let Rest := (Fcut.erase d_e).erase (M.α d_e)
  have hRest_sub : ∀ d ∈ Rest, T.inTree d := by
    intro d hd
    simp only [Rest, Finset.mem_erase] at hd
    by_contra hnt'
    rcases hco_only d hd.2.2 hnt' with h | h
    · exact hd.2.1 h
    · exact hd.1 h
  have hRest_sym : ∀ d : M.D, d ∈ Rest ↔ M.α d ∈ Rest := by
    intro d
    simp only [Rest, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun heq => h2 (M.α.injective heq), fun heq => h1 (by rw [← heq, M.α_invol]),
        (faceCut_symm M A d).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun heq => h2 (by rw [heq, M.α_invol]), fun heq => h1 (by rw [heq]),
        (faceCut_symm M A d).mpr h3⟩
  -- Compute degree parity of `Rest` at every vertex `v`:
  have hRest_deg : ∀ v : M.V, Odd (Rest.filter (fun d => M.src d = v)).card ↔
      (M.src d_e ≠ M.src (M.α d_e) ∧ (v = M.src d_e ∨ v = M.src (M.α d_e))) := by
    intro v
    have hpair_sub : ({d_e, M.α d_e} : Finset M.D) ⊆ Fcut := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hd_in
      · exact hα_in
    have hdisj : Disjoint Rest ({d_e, M.α d_e} : Finset M.D) := by
      rw [Finset.disjoint_left]
      intro d hd hp
      simp only [Rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hd hp
      rcases hp with rfl | rfl
      · exact hd.2.1 rfl
      · exact hd.1 rfl
    have hunion : Fcut = Rest ∪ ({d_e, M.α d_e} : Finset M.D) := by
      ext d
      simp only [Rest, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hm
        by_cases h1 : d = M.α d_e
        · exact Or.inr (Or.inr h1)
        · by_cases h2 : d = d_e
          · exact Or.inr (Or.inl h2)
          · exact Or.inl ⟨h1, h2, hm⟩
      · rintro (⟨_, _, hm⟩ | rfl | rfl)
        · exact hm
        · exact hd_in
        · exact hα_in
    have hfilt_eq : Fcut.filter (fun d => M.src d = v) =
        Rest.filter (fun d => M.src d = v) ∪
          ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) := by
      rw [hunion, Finset.filter_union]
    have hfilt_disj : Disjoint (Rest.filter (fun d => M.src d = v))
        (({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v)) :=
      Finset.disjoint_filter_filter hdisj
    have hcard_add : (Fcut.filter (fun d => M.src d = v)).card =
        (Rest.filter (fun d => M.src d = v)).card +
        (({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v)).card := by
      rw [hfilt_eq, Finset.card_union_of_disjoint hfilt_disj]
    have hev : Even (Fcut.filter (fun d => M.src d = v)).card := faceCut_even_deg M A v
    have hpar : Odd (Rest.filter (fun d => M.src d = v)).card ↔
        Odd (({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v)).card := by
      rw [hcard_add, Nat.even_add] at hev
      rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
      tauto
    rw [hpar]
    by_cases hloop : M.src d_e = M.src (M.α d_e)
    · by_cases hv : v = M.src d_e
      · have hf : ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) = {d_e, M.α d_e} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hv.symm⟩
            · exact ⟨Or.inr rfl, hloop.symm.trans hv.symm⟩
        rw [hf, Finset.card_pair (M.α_ne_self d_e).symm]
        simp [hloop]
      · have hf : ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) = ∅ := by
          ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hs
          · exact hv hs.symm
          · exact hv (hs.symm.trans hloop.symm)
        rw [hf, Finset.card_empty]
        simp [hloop]
    · by_cases hv1 : v = M.src d_e
      · have hf : ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) = {d_e} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · rfl
            · exact (hloop (hv1.symm.trans hs.symm)).elim
          · rintro rfl; exact ⟨Or.inl rfl, hv1.symm⟩
        rw [hf, Finset.card_singleton]; simp [hloop, hv1]
      · by_cases hv2 : v = M.src (M.α d_e)
        · have hf : ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) = {M.α d_e} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hs⟩
              · exact (hv1 hs.symm).elim
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hv2.symm⟩
          rw [hf, Finset.card_singleton]; simp [hloop, hv2]
        · have hf : ({d_e, M.α d_e} : Finset M.D).filter (fun d => M.src d = v) = ∅ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hs
            · exact hv1 hs.symm
            · exact hv2 hs.symm
          rw [hf, Finset.card_empty]; simp [hv1, hv2]
  have hRest_eq : Rest = T.pathDarts (M.src d_e) (M.src (M.α d_e)) := by
    apply symmDiff_eq_bot.mp
    apply T.tree_empty_of_even_deg
    · intro d hd
      rw [Finset.mem_symmDiff] at hd
      rcases hd with ⟨h, _⟩ | ⟨h, _⟩
      · exact hRest_sub d h
      · exact T.pathDarts_sub_tree _ _ d h
    · intro d
      rw [Finset.mem_symmDiff, Finset.mem_symmDiff, hRest_sym d, T.pathDarts_symm _ _ d]
    · intro v
      have hf : (symmDiff Rest (T.pathDarts (M.src d_e) (M.src (M.α d_e)))).filter (fun d => M.src d = v) =
          symmDiff (Rest.filter (fun d => M.src d = v))
                   ((T.pathDarts (M.src d_e) (M.src (M.α d_e))).filter (fun d => M.src d = v)) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_filter]
        tauto
      rw [hf, ← Nat.not_odd_iff_even, card_symmDiff_odd_iff, hRest_deg v, T.pathDarts_deg_odd_iff]
      tauto
  ext d
  simp only [Finset.mem_insert]
  rw [← hRest_eq]
  simp only [Rest, Finset.mem_erase]
  constructor
  · intro hm
    by_cases h1 : d = d_e
    · exact Or.inl h1
    · by_cases h2 : d = M.α d_e
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, hm⟩)
  · rintro (rfl | rfl | ⟨_, _, hm⟩)
    · exact hd_in
    · exact hα_in
    · exact hm

/-- The vertex set of the fundamental cycle of a co-tree dart `d_e` in `T`. -/
def RootedTree.cycleSep (T : RootedTree M r₀) (d_e : M.D) : Finset M.V :=
  T.pathVerts (M.src d_e) (M.src (M.α d_e))

/-- Vertices strictly on the `faceOf M d_e` side of the fundamental cycle `cycleSep d_e`. -/
noncomputable def RootedTree.vertsIn (T : RootedTree M r₀) (d_e : M.D) : Finset M.V :=
  letI : DecidablePred (fun f => f ∈ T.dualIn d_e) := Classical.decPred _
  Finset.univ.filter (fun v => v ∉ T.cycleSep d_e ∧ ∀ d : M.D, M.src d = v → faceOf M d ∈ T.dualIn d_e)

lemma RootedTree.cycleSep_symm (T : RootedTree M r₀) (d_e : M.D) :
    T.cycleSep (M.α d_e) = T.cycleSep d_e := by
  dsimp only [RootedTree.cycleSep]
  rw [M.α_invol, T.pathVerts_comm]

lemma RootedTree.mem_vertsIn_iff (T : RootedTree M r₀) (d_e : M.D) (v : M.V) :
    v ∈ T.vertsIn d_e ↔ v ∉ T.cycleSep d_e ∧ ∀ d : M.D, M.src d = v → faceOf M d ∈ T.dualIn d_e := by
  simp [RootedTree.vertsIn]

lemma RootedTree.src_mem_cycleSep (T : RootedTree M r₀) (d_e : M.D) :
    M.src d_e ∈ T.cycleSep d_e :=
  T.left_mem_pathVerts _ _

lemma RootedTree.src_α_mem_cycleSep (T : RootedTree M r₀) (d_e : M.D) :
    M.src (M.α d_e) ∈ T.cycleSep d_e :=
  T.right_mem_pathVerts _ _

lemma RootedTree.vertsIn_disjoint_rev (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) :
    Disjoint (T.vertsIn d_e) (T.vertsIn (M.α d_e)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [T.mem_vertsIn_iff] at hv1 hv2
  obtain ⟨w, hw⟩ : ∃ w : M.V, w ≠ v := by
    by_contra hall; push Not at hall
    have : Fintype.card M.V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  have hsc := hconn v w
  cases hsc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw rfl
  | head hs _ _ =>
    rcases hs with ⟨d, hd, _⟩
    have h1 := hv1.2 d hd
    have h2 := hv2.2 d hd
    exact ((T.dualIn_partition hP hconn hV2 d_e hnt (faceOf M d)).mp h2) h1

/-- Combinatorial Jordan Curve partition: every vertex outside `cycleSep d_e` lies in
    either `vertsIn d_e` or `vertsIn (M.α d_e)`. -/
lemma RootedTree.mem_vertsIn_or_rev (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) {v : M.V} (hv : v ∉ T.cycleSep d_e) :
    v ∈ T.vertsIn d_e ∨ v ∈ T.vertsIn (M.α d_e) := by
  classical
  have hcut := T.faceCut_dualIn_eq hP hconn hV2 d_e hnt
  have hno_cut : ∀ d : M.D, M.src d = v → d ∉ faceCut M (fun f => f ∈ T.dualIn d_e) := by
    intro d hd hmem
    rw [hcut, Finset.mem_insert, Finset.mem_insert] at hmem
    apply hv
    rcases hmem with h1 | h2 | hp
    · rw [← hd, h1]; exact T.src_mem_cycleSep d_e
    · rw [← hd, h2]; exact T.src_α_mem_cycleSep d_e
    · rw [← hd]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hp, rfl⟩)
  have hconst : ∀ d₁ d₂ : M.D, M.src d₁ = v → M.src d₂ = v →
      (faceOf M d₁ ∈ T.dualIn d_e ↔ faceOf M d₂ ∈ T.dualIn d_e) := by
    intro d₁ d₂ h1 h2
    rcases M.σ_trans d₁ d₂ (h1.trans h2.symm) with ⟨k, hk⟩
    rw [← hk]
    clear hk h2
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, faceOf_σ_eq_faceOf_α]
      have hsrc_k : M.src ((M.σ ^ k) d₁) = v := (dm_src_σ_pow M k d₁).trans h1
      have hnc := hno_cut ((M.σ ^ k) d₁) hsrc_k
      rw [mem_faceCut_iff] at hnc
      exact ih.trans (by tauto)
  obtain ⟨w, hw⟩ : ∃ w : M.V, w ≠ v := by
    by_contra hall; push Not at hall
    have : Fintype.card M.V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  have hsc := hconn v w
  obtain ⟨d0, hd0⟩ : ∃ d0 : M.D, M.src d0 = v := by
    cases hsc using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hw rfl).elim
    | head hs _ _ => rcases hs with ⟨d, hd, _⟩; exact ⟨d, hd⟩
  by_cases hin : faceOf M d0 ∈ T.dualIn d_e
  · left
    rw [T.mem_vertsIn_iff]
    exact ⟨hv, fun d hd => (hconst d0 d hd0 hd).mp hin⟩
  · right
    rw [T.mem_vertsIn_iff, T.cycleSep_symm]
    refine ⟨hv, fun d hd => (T.dualIn_partition hP hconn hV2 d_e hnt (faceOf M d)).mpr ?_⟩
    exact fun h => hin ((hconst d0 d hd0 hd).mpr h)

/-- Combinatorial Jordan Curve separation: no edge of `M` joins `vertsIn d_e` to `vertsIn (M.α d_e)`. -/
lemma RootedTree.no_adj_between_vertsIn_rev (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e) {u v : M.V}
    (hu : u ∈ T.vertsIn d_e) (hv : v ∈ T.vertsIn (M.α d_e)) : ¬ M.Adj u v := by
  classical
  rintro ⟨d, rfl, rfl⟩
  rw [T.mem_vertsIn_iff] at hu hv
  have h1 : faceOf M d ∈ T.dualIn d_e := hu.2 d rfl
  have h2 : faceOf M (M.α d) ∉ T.dualIn d_e :=
    (T.dualIn_partition hP hconn hV2 d_e hnt (faceOf M (M.α d))).mp (hv.2 (M.α d) rfl)
  have hcut_mem : d ∈ faceCut M (fun f => f ∈ T.dualIn d_e) := by
    rw [mem_faceCut_iff]; tauto
  rw [T.faceCut_dualIn_eq hP hconn hV2 d_e hnt, Finset.mem_insert, Finset.mem_insert] at hcut_mem
  apply hu.1
  rcases hcut_mem with h1 | h2 | hp
  · rw [h1]; exact T.src_mem_cycleSep d_e
  · rw [h2]; exact T.src_α_mem_cycleSep d_e
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hp, rfl⟩)

/-- Every connected component of `M` after deleting `cycleSep d_e` lies entirely inside
    `vertsIn d_e` or entirely inside `vertsIn (M.α d_e)`. -/
theorem RootedTree.jordan_cycle_sep (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e : M.D) (hnt : ¬ T.inTree d_e)
    (C : Finset M.V) (hC : M.IsComponentAfterDelete (T.cycleSep d_e) C) :
    C ⊆ T.vertsIn d_e ∨ C ⊆ T.vertsIn (M.α d_e) := by
  rcases hC with ⟨_, u, huC, hiff⟩
  have hu_notS : u ∉ T.cycleSep d_e := ((hiff u).mp huC).1
  rcases T.mem_vertsIn_or_rev hP hconn hV2 d_e hnt hu_notS with huIn | huOut
  · left
    intro v hvC
    have hreach := ((hiff v).mp hvC).2.2
    clear hvC
    induction hreach with
    | refl => exact huIn
    | @tail x y _ hstep ih =>
      rcases T.mem_vertsIn_or_rev hP hconn hV2 d_e hnt hstep.2.1 with hyIn | hyOut
      · exact hyIn
      · exact (T.no_adj_between_vertsIn_rev hP hconn hV2 d_e hnt ih hyOut hstep.2.2).elim
  · right
    intro v hvC
    have hreach := ((hiff v).mp hvC).2.2
    clear hvC
    induction hreach with
    | refl => exact huOut
    | @tail x y _ hstep ih =>
      rcases T.mem_vertsIn_or_rev hP hconn hV2 d_e hnt hstep.2.1 with hyIn | hyOut
      · exact (T.no_adj_between_vertsIn_rev hP hconn hV2 d_e hnt hyIn ih (dm_adj_symm M hstep.2.2)).elim
      · exact hyOut

end FaceCutsAndDualTree

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
