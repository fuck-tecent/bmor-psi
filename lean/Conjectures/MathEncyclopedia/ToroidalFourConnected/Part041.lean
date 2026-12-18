import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part033
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part036
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part037
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarTYTile
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} {P : PGraph V}

namespace TYSet

variable (X : P.TYSet)

 
noncomputable def pathOf (m : ℕ) : List V :=
  if h : X.IsCut m ∧ X.i < m ∧ (X.grp m).Nonempty ∧ X.GrpOK then
    Classical.choose (h.2.2.2 m h.1 h.2.1 h.2.2.1)
  else [X.c m]

lemma pathOf_spec {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hJ : X.GrpOK) : X.GrpPathSpec (X.nxt m) m (X.pathOf m) := by
  unfold pathOf
  rw [dif_pos ⟨hm, him, hg, hJ⟩]
  exact Classical.choose_spec (hJ m hm him hg)

 
noncomputable def tile (m : ℕ) : List V :=
  if h : X.i < m then
    (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++ tile (X.nxt m)
  else [X.c X.i]
termination_by m
decreasing_by exact X.nxt_lt (by omega)

 
lemma tile_dropLast_append {α : Type*} {l₁ l₂ : List α} {v : α} (h₁ : l₁.getLast? = some v)
    (h₂ : l₂.head? = some v) : l₁.dropLast ++ l₂ = l₁ ++ l₂.tail := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂
  simp

lemma tile_lt {m : ℕ} (h : X.i < m) :
    X.tile m = (if (X.grp m).Nonempty then (X.pathOf m).reverse.dropLast else [X.c m]) ++
      X.tile (X.nxt m) := by
  rw [tile, dif_pos h]

lemma tile_not_lt {m : ℕ} (h : ¬ X.i < m) : X.tile m = [X.c X.i] := by
  rw [tile, dif_neg h]

 
lemma tile_pathOf_mem (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    {z : V} (hz : z ∈ X.pathOf m) :
    (∃ t, X.nxt m ≤ t ∧ t ≤ m ∧ X.c t = z) ∨ z ∈ X.GComp (X.nxt m) m := by
  have hs := X.pathOf_spec hm him hg hJ
  have hW : z ∈ X.Wg (X.nxt m) m := hs.1.mem_verts hz
  rcases X.mem_Wg.1 hW with h | h | h
  · exact Or.inl (X.mem_arc.1 h)
  · exact Or.inr h
  · exact absurd hz (hs.2.1 z h)

 
lemma tile_below_cases (hJ : X.GrpOK) {a : ℕ} {x : V}
    (h : (∃ y, X.IsCut y ∧ y ≤ a ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ a ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) :
    (∃ t, X.i ≤ t ∧ t ≤ a ∧ X.c t = x) ∨ (∃ m', m' ≤ a ∧ x ∈ X.GComp (X.nxt m') m') := by
  rcases h with ⟨y, hy, hya, rfl⟩ | ⟨m', hm', him', hm'a, hg, hx⟩
  · exact Or.inl ⟨y, hy.1, hya, rfl⟩
  · rcases X.tile_pathOf_mem hJ hm' him' hg hx with ⟨t, h1, h2, h3⟩ | h
    · exact Or.inl ⟨t, le_trans (X.nxt_cut hm' him').2 h1, le_trans h2 hm'a, h3⟩
    · exact Or.inr ⟨m', hm'a, h⟩

 
lemma tile_c_not_GComp {t a m : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∉ X.GComp a m := by
  intro h
  have hR : X.c t ∈ X.R := X.mem_R.2 (Or.inl (X.c_mem_S h1 h2))
  exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).2 hR

 
lemma tile_GComp_disj {a m a' m' : ℕ} (h : m' ≤ a) {z : V} (hz : z ∈ X.GComp a m)
    (hz' : z ∈ X.GComp a' m') : False := by
  obtain ⟨-, hsub, hne, hna, -⟩ := X.mem_GComp.1 hz
  obtain ⟨-, hsub', -, -, -⟩ := X.mem_GComp.1 hz'
  have hs : X.SAtt z ⊆ {a} := by
    intro p hp
    have h1 := Finset.mem_Icc.1 (hsub hp)
    have h2 := Finset.mem_Icc.1 (hsub' hp)
    rw [Finset.mem_singleton]; omega
  rcases Finset.subset_singleton_iff.1 hs with h0 | h0
  · exact hne.ne_empty h0
  · exact hna h0

 

theorem tile_spec (hJ : X.GrpOK) {m : ℕ} (hm : X.IsCut m) :
    P.IsPathFT (X.tile m) (X.c m) (X.c X.i) ∧
    (∀ x ∈ X.tile m, (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m')) ∧
    (∀ y, X.i ≤ y → y ≤ m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m)) := by
  revert hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases him : X.i < m
  swap
  · 
    have hmi : m = X.i := le_antisymm (not_lt.1 him) hm.1
    subst hmi
    rw [X.tile_not_lt him]
    refine ⟨isPathFT_singleton (X.c_mem_verts _), ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨X.i, hm, le_rfl, hx⟩
    · intro y h1 h2
      have hy : y = X.i := le_antisymm h2 h1
      subst hy
      exact Or.inl ⟨hm, List.mem_singleton_self _, fun h => absurd h (lt_irrefl _)⟩
  
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) him
  obtain ⟨ha, hia⟩ := X.nxt_cut hm him
  have ham : X.nxt m < m := X.nxt_lt hm0
  have hmj : m ≤ X.j := hm.2.1
  obtain ⟨P1, P2, P3⟩ := ih (X.nxt m) ham ha
  have hsuf : ∀ z ∈ X.tile (X.nxt m), z ∈ X.tile m := fun z hz => by
    rw [X.tile_lt him]; exact List.mem_append_right _ hz
  have lift2 : ∀ x ∈ X.tile (X.nxt m), (∃ y, X.IsCut y ∧ y ≤ m ∧ x = X.c y) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ x ∈ X.pathOf m') := by
    intro x hx
    rcases P2 x hx with ⟨y, h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨y, h1, by omega, h3⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5⟩
  have lift3 : ∀ y, X.i ≤ y → y ≤ X.nxt m →
      (X.IsCut y ∧ X.c y ∈ X.tile m ∧
        (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile m)) ∨
      (∃ m', X.IsCut m' ∧ X.i < m' ∧ m' ≤ m ∧ (X.grp m').Nonempty ∧ X.nxt m' < y ∧ y < m' ∧
        ∀ z ∈ X.pathOf m', z ∈ X.tile m) := by
    intro y hy1 hya
    rcases P3 y hy1 hya with ⟨h1, h2, h3⟩ | ⟨m', h1, h2, h3, h4, h5, h6, h7⟩
    · exact Or.inl ⟨h1, hsuf _ h2, fun h h' z hz => hsuf _ (h3 h h' z hz)⟩
    · exact Or.inr ⟨m', h1, h2, by omega, h4, h5, h6, fun z hz => hsuf _ (h7 z hz)⟩
  by_cases hg : (X.grp m).Nonempty
  · 
    have hs := X.pathOf_spec hm him hg hJ
    have hp : P.IsPathFT (X.pathOf m) (X.c (X.nxt m)) (X.c m) := IsPathFT.of_restrict hs.1
    have htm : X.tile m = (X.pathOf m).reverse.dropLast ++ X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_pos hg]
    have hdisj : ∀ z, z ∈ (X.pathOf m).reverse → z ∈ X.tile (X.nxt m) → z = X.c (X.nxt m) := by
      intro z hz1 hz2
      rw [List.mem_reverse] at hz1
      rcases X.tile_below_cases hJ (P2 z hz2) with ⟨t, ht1, ht2, rfl⟩ | ⟨m', hm'a, hz'⟩
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, hst⟩ | hG
        · have hst' := (X.c_eq_iff (by omega) (by omega)).1 hst
          have htn : t = X.nxt m := by omega
          rw [htn]
        · exact absurd hG (X.tile_c_not_GComp ht1 (by omega))
      · rcases X.tile_pathOf_mem hJ hm him hg hz1 with ⟨s, hs1, hs2, rfl⟩ | hG
        · exact absurd hz' (X.tile_c_not_GComp (by omega) (by omega))
        · exact (X.tile_GComp_disj hm'a hG hz').elim
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm, tile_dropLast_append hp.reverse.getLast? P1.head?]
      exact P.isPathFT_append hp.reverse P1 hdisj
    have hpsub : ∀ z ∈ X.pathOf m, z ∈ X.tile m := by
      intro z hz
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hp.reverse.getLast?
      have hz' : z ∈ ys ++ [X.c (X.nxt m)] := by rw [← hys]; exact List.mem_reverse.2 hz
      rcases List.mem_append.1 hz' with h | h
      · rw [htm, hys, List.dropLast_concat]; exact List.mem_append_left _ h
      · rw [List.mem_singleton] at h; rw [h]; exact hsuf _ P1.first_mem
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm] at hx
      rcases List.mem_append.1 hx with h | h
      · exact Or.inr ⟨m, hm, him, le_rfl, hg,
          List.mem_reverse.1 ((List.dropLast_sublist _).subset h)⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · by_cases hym : y < m
        · exact Or.inr ⟨m, hm, him, le_rfl, hg, by omega, hym, hpsub⟩
        · have hy : y = m := by omega
          rw [hy]
          exact Or.inl ⟨hm, hpath.first_mem, fun _ _ => hpsub⟩
  · 
    have hnm : X.nxt m = m - 1 := X.nxt_eq_pred hg
    have htm : X.tile m = X.c m :: X.tile (X.nxt m) := by
      rw [X.tile_lt him, if_neg hg, List.singleton_append]
    have hnot : X.c m ∉ X.tile (X.nxt m) := by
      intro h
      rcases X.tile_below_cases hJ (P2 _ h) with ⟨t, ht1, ht2, ht⟩ | ⟨m', hm'a, hz'⟩
      · have := (X.c_eq_iff (by omega) hmj).1 ht
        omega
      · exact X.tile_c_not_GComp hm.1 hmj hz'
    have hadj : P.adj (X.c m) (X.c (X.nxt m)) := by
      have h := X.c_adj (X.nxt m)
      rw [show X.nxt m + 1 = m by omega] at h
      exact P.adj_symm h
    have hpath : P.IsPathFT (X.tile m) (X.c m) (X.c X.i) := by
      rw [htm]; exact P1.cons hadj hnot
    refine ⟨hpath, ?_, ?_⟩
    · intro x hx
      rw [htm, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl ⟨m, hm, le_rfl, rfl⟩
      · exact lift2 x h
    · intro y hy1 hy2
      by_cases hya : y ≤ X.nxt m
      · exact lift3 y hy1 hya
      · have hy : y = m := by omega
        rw [hy]
        exact Or.inl ⟨hm, hpath.first_mem, fun _ h => absurd h hg⟩

end TYSet

end PGraph

end GNW
end Source_PlanarTYTile

section Source_TorusFamilyCycles
open Equiv Function


namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace IsFamily

variable {A : Finset D} (hA : M.IsFamily A)
include hA

lemma famNext_exists {d : D} (hd : d ∈ A) : ∃ e ∈ A, M.vert e = M.head d :=
  (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩

lemma famNext_spec {d : D} (hd : d ∈ A) :
    M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
  have h := hA.famNext_exists hd
  unfold famNext
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma famNext_mem {d : D} (hd : d ∈ A) : M.famNext A d ∈ A := (hA.famNext_spec hd).1

lemma vert_famNext {d : D} (hd : d ∈ A) : M.vert (M.famNext A d) = M.head d :=
  (hA.famNext_spec hd).2

lemma famNext_eq_of {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    M.famNext A d = e :=
  hA.out_unique (hA.famNext_mem hd) he ((hA.vert_famNext hd).trans h.symm)

lemma famNext_inj {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A)
    (h : M.famNext A d = M.famNext A d') : d = d' :=
  hA.in_unique hd hd' (by rw [← hA.vert_famNext hd, ← hA.vert_famNext hd', h])

lemma famNext_iterate_mem {d : D} (hd : d ∈ A) (k : ℕ) : (M.famNext A)^[k] d ∈ A := by
  induction k with
  | zero => simpa using hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact hA.famNext_mem ih

 
lemma famNext_exists_period : ∃ N, 0 < N ∧ ∀ d ∈ A, (M.famNext A)^[N] d = d := by
  classical
  let g : D → D := fun d => if d ∈ A then M.famNext A d else d
  have hg : Injective g := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [g, if_pos hx, if_pos hy] at hxy
      exact hA.famNext_inj hx hy hxy
    · simp only [g, if_pos hx, if_neg hy] at hxy
      exact absurd (hxy ▸ hA.famNext_mem hx) hy
    · simp only [g, if_neg hx, if_pos hy] at hxy
      exact absurd (hxy.symm ▸ hA.famNext_mem hy) hx
    · simpa only [g, if_neg hx, if_neg hy] using hxy
  let π : Perm D := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hπ : ∀ d ∈ A, ∀ k : ℕ, (π ^ k) d = (M.famNext A)^[k] d := by
    intro d hd k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
      show g _ = _
      simp only [g, if_pos (hA.famNext_iterate_mem hd k)]
  refine ⟨orderOf π, orderOf_pos π, fun d hd => ?_⟩
  rw [← hπ d hd, pow_orderOf_eq_one, Perm.one_apply]

lemma famNext_iterate_mul_period {N : ℕ} (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {d : D} (hd : d ∈ A)
    (k : ℕ) : (M.famNext A)^[N * k] d = d := by
  have : IsPeriodicPt (M.famNext A) N d := hN d hd
  exact (this.mul_const k).eq

 
lemma famNext_iterate_symm {d e : D} (hd : d ∈ A) {k : ℕ} (h : (M.famNext A)^[k] d = e) :
    ∃ j : ℕ, (M.famNext A)^[j] e = d := by
  obtain ⟨N, hN, hper⟩ := hA.famNext_exists_period
  refine ⟨N * k - k, ?_⟩
  rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN)]
  exact hA.famNext_iterate_mul_period hper hd k

omit hA in
lemma mem_famCycle {d e : D} :
    e ∈ M.famCycle A d ↔ e ∈ A ∧ ∃ k : ℕ, (M.famNext A)^[k] d = e := by
  classical
  simp only [famCycle, Finset.mem_filter]

omit hA in
lemma famCycle_subset (d : D) : M.famCycle A d ⊆ A := by
  intro e he
  exact (mem_famCycle.1 he).1

omit hA in
lemma self_mem_famCycle {d : D} (hd : d ∈ A) : d ∈ M.famCycle A d :=
  mem_famCycle.2 ⟨hd, 0, rfl⟩

lemma famNext_mem_famCycle {d e : D} (he : e ∈ M.famCycle A d) :
    M.famNext A e ∈ M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  refine mem_famCycle.2 ⟨hA.famNext_mem heA, k + 1, ?_⟩
  rw [Function.iterate_succ_apply', hk]

lemma famCycle_eq_of_mem {d e : D} (hd : d ∈ A) (he : e ∈ M.famCycle A d) :
    M.famCycle A e = M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  obtain ⟨j, hj⟩ := hA.famNext_iterate_symm hd hk
  ext x
  simp only [mem_famCycle]
  constructor
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + k, by rw [Function.iterate_add_apply, hk, hi]⟩
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

omit hA in
lemma mem_famCycles_iff {C : Finset D} : C ∈ M.famCycles A ↔ ∃ d ∈ A, M.famCycle A d = C := by
  unfold famCycles
  exact Finset.mem_image

lemma famCycles_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' := by
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨d', hd', rfl⟩ := mem_famCycles_iff.1 hC'
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [← hA.famCycle_eq_of_mem hd hx, hA.famCycle_eq_of_mem hd' hx']

lemma famCycles_vertex_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' := by
  intro d hd d' hd' hv
  obtain ⟨c, -, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨c', -, rfl⟩ := mem_famCycles_iff.1 hC'
  have e : d = d' := hA.out_unique (famCycle_subset c hd) (famCycle_subset c' hd') hv
  subst e
  exact Finset.disjoint_left.1 (hA.famCycles_disjoint_aux hC hC' hne) hd hd'

lemma famCycles_mem_sup {s : Finset (Finset D)} {x : D} :
    x ∈ s.sup id ↔ ∃ C ∈ s, x ∈ C := by
  simp [Finset.mem_sup]

omit hA in
lemma famCycles_sup_subset {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) : s.sup id ⊆ A := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact famCycle_subset d hxC

lemma sup_famCycles_aux : (M.famCycles A).sup id = A := by
  apply Finset.Subset.antisymm (famCycles_sup_subset (Finset.Subset.refl _))
  intro d hd
  simp only [Finset.mem_sup, id]
  exact ⟨M.famCycle A d, mem_famCycles_iff.2 ⟨d, hd, rfl⟩, self_mem_famCycle hd⟩

 
lemma famNext_closed_isFamily {B : Finset D} (hBA : B ⊆ A) (hcl : ∀ x ∈ B, M.famNext A x ∈ B) :
    M.IsFamily B := by
  have hout : ∀ v, (B.filter fun d => M.vert d = v).card ≤ 1 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans (hA.out_le v)
  have hle : ∀ v, (B.filter fun d => M.head d = v).card ≤ (B.filter fun d => M.vert d = v).card := by
    intro v
    apply Finset.card_le_card_of_injOn (M.famNext A)
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hcl x hx'.1, (hA.vert_famNext (hBA hx'.1)).trans hx'.2⟩
    · intro x hx y hy hxy
      exact hA.famNext_inj (hBA (Finset.mem_filter.1 hx).1) (hBA (Finset.mem_filter.1 hy).1) hxy
  have hsum : ∑ v, (B.filter fun d => M.head d = v).card =
      ∑ v, (B.filter fun d => M.vert d = v).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.head x)),
      ← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.vert x))]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).1 hsum
  exact ⟨hout, fun v => heq v (Finset.mem_univ v), fun d hd hαd => hA.α_not_mem d (hBA hd) (hBA hαd)⟩

lemma famNext_sup_closed {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    ∀ x ∈ s.sup id, M.famNext A x ∈ s.sup id := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx ⊢
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact ⟨_, hC, hA.famNext_mem_famCycle hxC⟩

lemma sup_subset_aux (s : Finset (Finset D)) (hs : s ⊆ M.famCycles A) :
    M.IsFamily (s.sup id) :=
  hA.famNext_closed_isFamily (famCycles_sup_subset hs) (hA.famNext_sup_closed hs)

 
lemma famNext_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B) :
    M.famNext B x = M.famNext A x :=
  hA.out_unique (hBA (hB.famNext_mem hx)) (hA.famNext_mem (hBA hx))
    ((hB.vert_famNext hx).trans (hA.vert_famNext (hBA hx)).symm)

lemma famNext_iterate_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B)
    (k : ℕ) : (M.famNext B)^[k] x = (M.famNext A)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hA.famNext_of_subset hB hBA (ih ▸ hB.famNext_iterate_mem hx k)]

 
lemma famCycles_sup {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    M.famCycles (s.sup id) = s := by
  set B := s.sup id with hBdef
  have hB : M.IsFamily B := hA.sup_subset_aux s hs
  have hBA : B ⊆ A := famCycles_sup_subset hs
  
  have hcyc : ∀ x ∈ B, M.famCycle B x = M.famCycle A x := by
    intro x hx
    have hsub : M.famCycle A x ⊆ B := by
      simp only [hBdef, Finset.mem_sup, id] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
      rw [hA.famCycle_eq_of_mem hd hxC]
      intro y hy
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, hy⟩
    ext e
    simp only [mem_famCycle, hA.famNext_iterate_of_subset hB hBA hx]
    constructor
    · rintro ⟨he, k, hk⟩; exact ⟨hBA he, k, hk⟩
    · rintro ⟨he, k, hk⟩; exact ⟨hsub (mem_famCycle.2 ⟨he, k, hk⟩), k, hk⟩
  ext C
  rw [mem_famCycles_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hcyc x hx]
    simp only [hBdef, Finset.mem_sup, id] at hx
    obtain ⟨C', hC', hxC'⟩ := hx
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC')
    rw [hA.famCycle_eq_of_mem hd hxC']
    exact hC'
  · intro hC
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
    have hdB : d ∈ B := by
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, self_mem_famCycle hd⟩
    exact ⟨d, hdB, hcyc d hdB⟩

lemma mem_famCycles_aux {C : Finset D} (hC : C ∈ M.famCycles A) : M.IsCyc C ∧ C ⊆ A := by
  have hs : ({C} : Finset (Finset D)) ⊆ M.famCycles A := Finset.singleton_subset_iff.2 hC
  have h1 := hA.sup_subset_aux _ hs
  have h2 := hA.famCycles_sup hs
  simp only [Finset.sup_singleton, id] at h1 h2
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  exact ⟨⟨h1, ⟨d, self_mem_famCycle hd⟩, h2⟩, famCycle_subset d⟩

 

lemma famImageα_aux : M.IsFamily (A.image M.α) := by
  have hαinj : Injective M.α := M.α.injective
  have hcard : ∀ (p : D → Prop) [DecidablePred p],
      ((A.image M.α).filter p).card = (A.filter fun d => p (M.α d)).card := by
    intro p _
    rw [Finset.filter_image, Finset.card_image_of_injective _ hαinj]
  refine ⟨fun v => ?_, fun v => ?_, fun d hd hαd => ?_⟩
  · rw [hcard]
    have : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [this]
    exact hA.in_le v
  · rw [hcard, hcard]
    have e1 : (A.filter fun d => M.head (M.α d) = v) = A.filter fun d => M.vert d = v := by
      simp [head]
    have e2 : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [e1, e2, hA.in_eq_out v]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hαd
    rw [M.α_α'] at hyx
    
    exact hA.α_not_mem y hy (hyx ▸ hx)

lemma famBalanced_aux : M.Balanced A := fun v => (hA.in_eq_out v).symm

 
lemma famNext_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) :
    M.famNext (A.image M.α) (M.α x) = M.α ((M.famNext A)^[N - 1] x) := by
  apply hA.famImageα_aux.famNext_eq_of (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ (hA.famNext_iterate_mem hx _))
  
  show M.vert (M.α ((M.famNext A)^[N - 1] x)) = M.vert (M.α (M.α x))
  rw [M.α_α']
  show M.head ((M.famNext A)^[N - 1] x) = M.vert x
  rw [← hA.vert_famNext (hA.famNext_iterate_mem hx _), ← Function.iterate_succ_apply' (M.famNext A),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hN0, hN x hx]

lemma famNext_iterate_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) (k : ℕ) :
    (M.famNext (A.image M.α))^[k] (M.α x) = M.α ((M.famNext A)^[(N - 1) * k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hA.famNext_reverse hN0 hN (hA.famNext_iterate_mem hx _),
      ← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]

lemma famCycle_reverse {x : D} (hx : x ∈ A) :
    M.famCycle (A.image M.α) (M.α x) = (M.famCycle A x).image M.α := by
  obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
  have hA' := hA.famImageα_aux
  ext e
  constructor
  · intro he
    obtain ⟨-, k, rfl⟩ := mem_famCycle.1 he
    rw [hA.famNext_iterate_reverse hN0 hN hx]
    exact Finset.mem_image_of_mem _ (mem_famCycle.2 ⟨hA.famNext_iterate_mem hx _, _, rfl⟩)
  · intro he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hyA, k, rfl⟩ := mem_famCycle.1 hy
    have hyA' : M.α ((M.famNext A)^[k] x) ∈ A.image M.α := Finset.mem_image_of_mem _ hyA
    have hxy : M.α x ∈ M.famCycle (A.image M.α) (M.α ((M.famNext A)^[k] x)) := by
      refine mem_famCycle.2 ⟨Finset.mem_image_of_mem _ hx, k, ?_⟩
      rw [hA.famNext_iterate_reverse hN0 hN hyA, ← Function.iterate_add_apply]
      congr 1
      have : (N - 1) * k + k = N * k := by
        rcases N with _ | N
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      rw [this, hA.famNext_iterate_mul_period hN hx k]
    rw [hA'.famCycle_eq_of_mem hyA' hxy]
    exact self_mem_famCycle hyA'

lemma famCycles_reverse :
    M.famCycles (A.image M.α) = (M.famCycles A).image (Finset.image M.α) := by
  unfold famCycles
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact hA.famCycle_reverse hx

end IsFamily

 

namespace TorusCoords

variable {τ : M.TorusCoords}

lemma cls_sup_famCycles {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion]
  · rfl
  · intro C hC C' hC' hne
    exact hA.famCycles_disjoint_aux (hs hC) (hs hC') hne

lemma cls_eq_sum_famCycles_aux {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C := by
  conv_lhs => rw [← hA.sup_famCycles_aux]
  exact cls_sup_famCycles hA (Finset.Subset.refl _)

lemma cls_famImageα_aux (A : Finset D) : τ.cls (A.image M.α) = - τ.cls A := by
  unfold cls
  rw [Finset.sum_image (fun x _ y _ h => M.α.injective h), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => τ.ω_α d

lemma mem_famW_aux {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X := by
  unfold famW
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

end TorusCoords

 

namespace IsCyc

variable {C : Finset D} (hC : M.IsCyc C)
include hC

lemma isFamily : M.IsFamily C := hC.1

lemma nonempty : C.Nonempty := hC.2.1

lemma famCycles_eq : M.famCycles C = {C} := hC.2.2

lemma famCycle_eq {d : D} (hd : d ∈ C) : M.famCycle C d = C := by
  have : M.famCycle C d ∈ M.famCycles C := IsFamily.mem_famCycles_iff.2 ⟨d, hd, rfl⟩
  rw [hC.famCycles_eq] at this
  exact Finset.mem_singleton.1 this

 
lemma exists_iterate {d e : D} (hd : d ∈ C) (he : e ∈ C) : ∃ k : ℕ, (M.famNext C)^[k] d = e := by
  rw [← hC.famCycle_eq hd] at he
  exact (IsFamily.mem_famCycle.1 he).2

lemma isParFamily (τ : M.TorusCoords) : τ.IsParFamily C := by
  refine ⟨hC.isFamily, fun C₁ h₁ C₂ h₂ => ?_⟩
  rw [hC.famCycles_eq, Finset.mem_singleton] at h₁ h₂
  rw [h₁, h₂]

lemma cls_mem_famW (τ : M.TorusCoords) : τ.cls C ∈ τ.famW :=
  TorusCoords.mem_famW_aux.2 ⟨C, hC.isParFamily τ, rfl⟩

end IsCyc

 
lemma IsFamily.cls_mem_closure_famW {A : Finset D} (hA : M.IsFamily A) (τ : M.TorusCoords) :
    τ.cls A ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)) := by
  rw [TorusCoords.cls_eq_sum_famCycles_aux hA]
  refine AddSubgroup.sum_mem _ fun C hC => AddSubgroup.subset_closure ?_
  exact (hA.mem_famCycles_aux hC).1.cls_mem_famW τ

end CMap

end GNW
end Source_TorusFamilyCycles

section Source_TorusMirror
open Equiv Function


namespace GNW

namespace TorusMirrorAux

lemma perm_apply_inv {X : Type*} (f : Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x

lemma perm_inv_apply {X : Type*} (f : Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x

 
lemma sameCycle_const {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y), perm_apply_inv]
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih

 
lemma choose_congr {X : Sort*} {P Q : X → Prop} (hPQ : P = Q) (h1 : ∃ x, P x) (h2 : ∃ x, Q x) :
    Classical.choose h1 = Classical.choose h2 := by
  subst hPQ
  rfl

 

@[simp] lemma lmirror_mirror (x : ℤ × ℤ) : Lattice.mirror (Lattice.mirror x) = x := by
  simp [Lattice.mirror_apply]

lemma det_lmirror (x y : ℤ × ℤ) : det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
  simp only [det, Lattice.mirror_apply]; ring

lemma lmirror_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) : Lattice.mirror x ≠ 0 := by
  intro h
  apply hx
  rw [← lmirror_mirror x, h, map_zero]

lemma α_inv_apply {D : Type*} (M : CMap D) (d : D) : M.α⁻¹ d = M.α d := M.α_symm_apply d

end TorusMirrorAux

open TorusMirrorAux

namespace CMap

variable {D : Type*} (M : CMap D)

 

 
def reverse : CMap D where
  σ := M.σ⁻¹
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne

@[simp] lemma reverse_σ : M.reverse.σ = M.σ⁻¹ := rfl

@[simp] lemma reverse_α : M.reverse.α = M.α := rfl

lemma reverse_reverse : M.reverse.reverse = M := by
  cases M
  simp [reverse]

 
lemma reverse_φ : M.reverse.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
  ext d
  simp only [reverse_σ, reverse_α, Perm.mul_apply, φ, mul_inv_rev, α_inv_apply, α_α']

 

 
def vertEquiv : M.Vertex ≃ M.reverse.Vertex :=
  Quotient.congr (Equiv.refl D) fun a b => by
    show M.σ.SameCycle a b ↔ M.σ⁻¹.SameCycle a b
    exact Perm.sameCycle_inv.symm

@[simp] lemma vertEquiv_vert (d : D) : M.vertEquiv (M.vert d) = M.reverse.vert d := rfl

lemma reverse_vert (d : D) : M.reverse.vert d = M.vertEquiv (M.vert d) := rfl

lemma reverse_head (d : D) : M.reverse.head d = M.vertEquiv (M.head d) := rfl

lemma reverse_vert_eq_iff (d e : D) :
    M.reverse.vert d = M.reverse.vert e ↔ M.vert d = M.vert e := by
  rw [reverse_vert, reverse_vert, Equiv.apply_eq_iff_eq]

lemma reverse_vert_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.vert d = v ↔ M.vert d = M.vertEquiv.symm v := by
  rw [reverse_vert]
  exact M.vertEquiv.eq_symm_apply.symm

lemma reverse_head_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.head d = v ↔ M.head d = M.vertEquiv.symm v :=
  M.reverse_vert_eq_iff' (M.α d) v

 

 
def faceEquiv : M.reverse.Face ≃ M.Face :=
  Quotient.congr M.α fun a b => by
    show M.reverse.φ.SameCycle a b ↔ M.φ.SameCycle (M.α a) (M.α b)
    rw [reverse_φ, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]

@[simp] lemma faceEquiv_face (c : D) : M.faceEquiv (M.reverse.face c) = M.face (M.α c) := rfl

 
lemma faceEquiv_face' (c : D) : M.faceEquiv (M.reverse.face c) = M.cornerFace c :=
  (M.cornerFace_eq c).symm

lemma faceEquiv_cornerFace (c : D) :
    M.faceEquiv (M.reverse.cornerFace c) = M.cornerFace (M.σ⁻¹ c) :=
  M.faceEquiv_face' (M.σ⁻¹ c)

 
lemma faceEquiv_cornerFace_σ (c : D) :
    M.faceEquiv (M.reverse.cornerFace (M.σ c)) = M.cornerFace c := by
  rw [faceEquiv_cornerFace, perm_inv_apply]

 

lemma reverse_numV : M.reverse.numV = M.numV := Nat.card_congr M.vertEquiv.symm

lemma reverse_numE : M.reverse.numE = M.numE := rfl

lemma reverse_numF : M.reverse.numF = M.numF := Nat.card_congr M.faceEquiv

lemma reverse_euler : M.reverse.euler = M.euler := by
  unfold euler
  rw [reverse_numV, reverse_numE, reverse_numF]

variable {M} in
lemma Connected.reverse [Finite D] (h : M.Connected) : M.reverse.Connected := by
  have hstep : ∀ x : D, Relation.ReflTransGen
      (fun x y => y = M.reverse.σ x ∨ y = M.reverse.α x) x (M.σ x) := by
    intro x
    have hs : (M.σ⁻¹).SameCycle x (M.σ x) :=
      Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail (Or.inl ?_)
      rw [pow_succ', Perm.mul_apply]
      rfl
  unfold Connected at h ⊢
  intro d e
  induction h d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (hstep _)
    · exact ih.tail (Or.inr rfl)

lemma reverse_connected_iff [Finite D] : M.reverse.Connected ↔ M.Connected := by
  constructor
  · intro h
    have := h.reverse
    rwa [reverse_reverse] at this
  · exact Connected.reverse

lemma reverse_isTorus_iff [Finite D] : M.reverse.IsTorus ↔ M.IsTorus := by
  unfold IsTorus
  rw [reverse_connected_iff, reverse_euler]

 

section Finite

variable {M} [Fintype D] [DecidableEq D]

lemma reverse_filter_vert (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.vert d = v) = A.filter fun d => M.vert d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_vert_eq_iff' d v

lemma reverse_filter_head (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.head d = v) = A.filter fun d => M.head d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_head_eq_iff' d v

lemma reverse_isFamily_iff (A : Finset D) : M.reverse.IsFamily A ↔ M.IsFamily A := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · have := h.out_le (M.vertEquiv v)
      rwa [reverse_filter_vert, Equiv.symm_apply_apply] at this
    · have := h.in_eq_out (M.vertEquiv v)
      rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · rw [reverse_filter_vert]
      exact h.out_le _
    · rw [reverse_filter_vert, reverse_filter_head]
      exact h.in_eq_out _

lemma reverse_balanced_iff (C : Finset D) : M.reverse.Balanced C ↔ M.Balanced C := by
  constructor
  · intro h v
    have := h (M.vertEquiv v)
    rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h v
    rw [reverse_filter_vert, reverse_filter_head]
    exact h _

@[simp] lemma reverse_flow (C : Finset D) : M.reverse.flow C = M.flow C := rfl

@[simp] lemma reverse_flowN (n : D → ℤ) : M.reverse.flowN n = M.flowN n := rfl

lemma reverse_famNext (A : Finset D) : M.reverse.famNext A = M.famNext A := by
  funext d
  have hiff : (∃ e ∈ A, M.reverse.vert e = M.reverse.head d) ↔ (∃ e ∈ A, M.vert e = M.head d) :=
    exists_congr fun e => and_congr_right' (M.reverse_vert_eq_iff e (M.α d))
  unfold famNext
  by_cases h : ∃ e ∈ A, M.vert e = M.head d
  · rw [dite_eq_left (hiff.2 h), dite_eq_left h]
    refine choose_congr ?_ _ _
    funext e
    exact propext (and_congr_right' (M.reverse_vert_eq_iff e (M.α d)))
  · rw [dite_eq_right (mt hiff.1 h), dite_eq_right h]

lemma reverse_famCycle (A : Finset D) : M.reverse.famCycle A = M.famCycle A := by
  funext d
  unfold famCycle
  rw [reverse_famNext]

lemma reverse_famCycles (A : Finset D) : M.reverse.famCycles A = M.famCycles A := by
  unfold famCycles
  rw [reverse_famCycle]

lemma reverse_isCyc_iff (C : Finset D) : M.reverse.IsCyc C ↔ M.IsCyc C := by
  unfold IsCyc
  rw [reverse_isFamily_iff, reverse_famCycles]

 

namespace VFCurve

variable {n : ℕ}

 
def reverse (S : M.VFCurve n) : M.reverse.VFCurve n where
  inC i := M.σ (S.inC i)
  outC i := M.σ (S.outC i)
  same_vertex i := by
    show (M.σ⁻¹).SameCycle (M.σ (S.inC i)) (M.σ (S.outC i))
    rw [Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i (M.σ.injective h)
  same_face i := by
    show M.reverse.cornerFace (M.σ (S.outC i)) = M.reverse.cornerFace (M.σ (S.inC (i + 1)))
    apply M.faceEquiv.injective
    rw [faceEquiv_cornerFace_σ, faceEquiv_cornerFace_σ]
    exact S.same_face i

@[simp] lemma reverse_inC (S : M.VFCurve n) (i : Fin (n + 1)) : S.reverse.inC i = M.σ (S.inC i) :=
  rfl

@[simp] lemma reverse_outC (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.outC i = M.σ (S.outC i) := rfl

 
def ofReverse (S : M.reverse.VFCurve n) : M.VFCurve n where
  inC i := M.σ⁻¹ (S.inC i)
  outC i := M.σ⁻¹ (S.outC i)
  same_vertex i := by
    show M.σ.SameCycle (M.σ⁻¹ (S.inC i)) (M.σ⁻¹ (S.outC i))
    rw [← Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i ((M.σ⁻¹).injective h)
  same_face i := by
    show M.cornerFace (M.σ⁻¹ (S.outC i)) = M.cornerFace (M.σ⁻¹ (S.inC (i + 1)))
    rw [← faceEquiv_cornerFace, ← faceEquiv_cornerFace, S.same_face i]

lemma reverse_ofReverse (S : M.reverse.VFCurve n) : (ofReverse S).reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_apply_inv]

lemma ofReverse_reverse (S : M.VFCurve n) : ofReverse S.reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_inv_apply]

 
lemma exists_reverse (S : M.reverse.VFCurve n) : ∃ S₀ : M.VFCurve n, S₀.reverse = S :=
  ⟨ofReverse S, reverse_ofReverse S⟩

lemma reverse_injective : Injective (reverse : M.VFCurve n → M.reverse.VFCurve n) := by
  intro S S' h
  rw [← ofReverse_reverse S, h, ofReverse_reverse]

lemma reverse_vertex (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.vertex i = M.vertEquiv (S.vertex i) := by
  show M.reverse.vert (M.σ (S.inC i)) = M.reverse.vert (S.inC i)
  rw [reverse_vert_eq_iff, vert_σ]

lemma faceEquiv_reverse_face (S : M.VFCurve n) (i : Fin (n + 1)) :
    M.faceEquiv (S.reverse.face i) = S.face i :=
  M.faceEquiv_cornerFace_σ (S.outC i)

lemma reverse_isSimple_iff (S : M.VFCurve n) : S.reverse.IsSimple ↔ S.IsSimple := by
  have hv : S.reverse.vertex = M.vertEquiv ∘ S.vertex := funext S.reverse_vertex
  have hf : S.reverse.face = M.faceEquiv.symm ∘ S.face := funext fun i =>
    M.faceEquiv.eq_symm_apply.2 (S.faceEquiv_reverse_face i)
  unfold IsSimple
  rw [hv, hf, Equiv.comp_injective, Equiv.comp_injective]

 
lemma reverse_crossing (S : M.VFCurve n) {C : Finset D} (hC : M.Balanced C) :
    S.reverse.crossing C = -S.crossing C := by
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨Q', hQ'def⟩ : ∃ Q' : D → ℤ, ∀ e, Q' e = -Q e + M.flowN (ind C) e :=
    ⟨_, fun _ => rfl⟩
  have hQ' : ∀ c, Q' (M.reverse.σ c) = Q' c + M.flowN (ind C) (M.reverse.σ c) := by
    intro c
    have := hQ (M.σ⁻¹ c)
    rw [perm_apply_inv] at this
    rw [hQ'def, hQ'def, reverse_σ]
    linarith
  rw [S.reverse.crossing_eq_crossingN C, S.crossing_eq_crossingN C, reverse_flow, M.flow_eq_flowN,
    S.reverse.crossingN_eq_radSum hQ', S.crossingN_eq_radSum hQ]
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reverse_outC, reverse_inC, hQ'def, hQ'def, hQ, hQ]
  ring

end VFCurve

 

namespace TorusCoords

variable (τ : M.TorusCoords)

 
def mirror : M.reverse.TorusCoords where
  ω d := Lattice.mirror (τ.ω d)
  ω_α d := by
    show Lattice.mirror (τ.ω (M.α d)) = -Lattice.mirror (τ.ω d)
    rw [τ.ω_α, map_neg]
  ω_face F := by
    show ∑ d ∈ Finset.univ.filter (fun d => M.reverse.face d = F), Lattice.mirror (τ.ω d) = 0
    have h1 : (Finset.univ.filter fun d => M.reverse.face d = F) =
        Finset.univ.filter fun d => M.face (M.α d) = M.faceEquiv F := by
      apply Finset.filter_congr
      intro d _
      rw [← faceEquiv_face, Equiv.apply_eq_iff_eq]
    have h2 : ∑ d ∈ Finset.univ.filter (fun d => M.face (M.α d) = M.faceEquiv F), τ.ω d =
        -∑ e ∈ Finset.univ.filter (fun e => M.face e = M.faceEquiv F), τ.ω e := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, α_α'] at he ⊢
        exact he
      · intro d _
        exact M.α_α' d
      · intro e _
        exact M.α_α' e
      · intro d _
        simp [τ.ω_α]
    rw [h1, ← map_sum, h2, τ.ω_face, neg_zero, map_zero]

@[simp] lemma mirror_ω (d : D) : τ.mirror.ω d = Lattice.mirror (τ.ω d) := rfl

lemma mirror_cls (C : Finset D) : τ.mirror.cls C = Lattice.mirror (τ.cls C) := by
  unfold cls
  rw [map_sum]
  rfl

lemma mirror_pairN (m : D → ℤ) : τ.mirror.pairN m = Lattice.mirror (τ.pairN m) := by
  unfold pairN
  rw [map_sum]
  simp only [mirror_ω, map_zsmul]

 
lemma mirror_curveCls {n : ℕ} (S : M.VFCurve n) :
    τ.mirror.curveCls S.reverse = Lattice.mirror (τ.curveCls S) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [τ.mirror.curveCls_eq_radSum S.reverse hG', τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [VFCurve.reverse_outC, VFCurve.reverse_inC, reverse_σ, perm_inv_apply, hG'def,
    map_sub, map_neg]

 
lemma cover_cornerFace_mirror (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (M.reverse.φ d, Lattice.mirror (z + τ.mirror.ω d)) =
      τ.cover.cornerFace (d, Lattice.mirror z) := by
  unfold cornerFace
  simp only [cover_σ_apply, φ_apply, reverse_σ, reverse_α, perm_apply_inv, map_add, mirror_ω,
    lmirror_mirror]
  rw [← τ.cover.face_φ (M.α d, Lattice.mirror z + τ.ω d)]
  congr 1
  simp [τ.ω_α]

variable {τ}

 
theorem IsGood.mirror (hτ : τ.IsGood) : τ.mirror.IsGood := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S' C hC
    obtain ⟨S, rfl⟩ := VFCurve.exists_reverse S'
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    rw [S.reverse_crossing hC', hτ.1 n S C hC', mirror_cls, mirror_curveCls, det_lmirror]
  · intro Y hY
    obtain ⟨n, S, hS⟩ := hτ.2.1 (Lattice.mirror Y) (lmirror_ne_zero hY)
    exact ⟨n, S.reverse, by rw [mirror_curveCls, hS, lmirror_mirror]⟩
  · intro C hC
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    obtain ⟨h, h1, h2⟩ := hτ.2.2 C hC'
    obtain ⟨v, hvdef⟩ : ∃ v : D × ℤ × ℤ → ℤ,
        ∀ q, v q = -h (τ.cover.cornerFace (q.1, Lattice.mirror q.2)) := ⟨_, fun _ => rfl⟩
    have hv : ∀ q, v (τ.mirror.cover.φ q) = v q := by
      rintro ⟨d, z⟩
      simp only [hvdef, cover_φ_apply]
      rw [τ.cover_cornerFace_mirror d z]
    let h' : τ.mirror.cover.Face → ℤ :=
      Quotient.lift v (fun q q' hqq => sameCycle_const hv hqq)
    refine ⟨h', ?_, ?_⟩
    · rintro ⟨c, z⟩
      show v (τ.mirror.cover.σ (M.reverse.σ c, z)) =
        v (τ.mirror.cover.σ (c, z)) + M.reverse.flow C (M.reverse.σ c)
      simp only [hvdef, cover_σ_apply, reverse_flow, reverse_σ]
      have := h1 (M.σ⁻¹ (M.σ⁻¹ c), Lattice.mirror z)
      simp only [perm_apply_inv] at this
      linarith
    · intro F w
      induction F using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨d, z⟩
        show v (shift w (d, z)) = v (d, z) + det (τ.mirror.cls C) w
        simp only [hvdef, shift_apply, mirror_cls, map_add]
        have := h2 (τ.cover.cornerFace (d, Lattice.mirror z)) (Lattice.mirror w)
        have e : τ.shiftFace (Lattice.mirror w) (τ.cover.cornerFace (d, Lattice.mirror z)) =
            τ.cover.cornerFace (d, Lattice.mirror z + Lattice.mirror w) := rfl
        rw [e] at this
        rw [this]
        simp only [det, Lattice.mirror_apply]
        ring

variable (τ)

 

lemma mirror_isParFamily_iff (A : Finset D) : τ.mirror.IsParFamily A ↔ τ.IsParFamily A := by
  unfold IsParFamily
  rw [reverse_isFamily_iff, reverse_famCycles]
  simp only [mirror_cls, EmbeddingLike.apply_eq_iff_eq]

lemma famW_mirror : famW τ.mirror = (famW τ).image Lattice.mirror := by
  ext X
  simp only [famW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mirror_isParFamily_iff, mirror_cls]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩

lemma sMax_famW_mirror (Δ : ℤ × ℤ) :
    Lattice.sMax (famW τ.mirror) (Lattice.mirror (-Δ)) = Lattice.sMax (famW τ) Δ := by
  rw [famW_mirror, Lattice.sMax_mirror]

end TorusCoords

end Finite

end CMap

end GNW

 

namespace SimpleGraph.RotationSystem

open GNW GNW.TorusMirrorAux

variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)

 
def reverse : G.RotationSystem where
  σ := ρ.σ⁻¹
  fst_σ d := by
    have := ρ.fst_σ (ρ.σ⁻¹ d)
    rw [perm_apply_inv] at this
    exact this.symm
  sameCycle d e h := Perm.sameCycle_inv.2 (ρ.sameCycle d e h)

lemma reverse_toCMap : ρ.reverse.toCMap = ρ.toCMap.reverse := rfl

lemma reverse_numFaces : ρ.reverse.numFaces = ρ.numFaces := by
  unfold numFaces
  rw [reverse_toCMap, GNW.CMap.reverse_numF]

lemma reverse_euler : ρ.reverse.euler = ρ.euler := by
  unfold euler
  rw [reverse_numFaces]

end SimpleGraph.RotationSystem
end Source_TorusMirror
