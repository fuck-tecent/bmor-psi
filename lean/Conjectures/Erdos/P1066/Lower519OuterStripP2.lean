import Conjectures.Erdos.P1066.Lower519OuterFace
import Conjectures.Erdos.P1066.Lower519Analytic
import Conjectures.Erdos.P1066.Lower519OuterStripP1


section

/-!
# Minimal `5/19`-Counterexample, 2-Connectivity, Defect-Curvature Inequality, and `AnchoredStrip7`

Pillar I Step 3 of the end-to-end Layer-2 Lean4 formalization of `g(n) ≥ ⌈5n/19⌉`.
All theorems in this file are strictly `sorri`-free and `hostDecide`-free with standard
kernel axyms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal `5/19`-Counterexample (`MinimalCounterexample`):**
   Bridges `alphaPlane X` with `(UnitDistancePlaneGraph (X : Set Plane)).indepNum`, proves
   Lemma 2.1 (`hmin_openNb`), Corollary 2.2 (`cor_2_2`), `3 ≤ deg ≤ 6`, 2-connectivity
   (`two_connected`, Lemma A.1), and horizontal reflection invariance (`reflectX`).
2. **Boundary Transforms & Directed Lemma A.2 on `Plane`:**
   - `rotateOuterBoundary` and `reflectOuterBoundary` (preserving `(O0)–(O3)`, interior angles,
     degrees, and triangular boundary edges!).
   - `directed_lemma_A_2_plane` and `directed_lemma_A_2_plane_strict`: arbitrary-frame lifts of
     `Erdos1066.lemma_A_2_directed` and `Erdos1066.lemma_A_2_directed_strict`.
3. **Outer-Boundary Curvature & Defect Inequality (Lemmas A.3 & A.4):**
   - `outer_defect_curvature`: `d_5 + 2 * d_6 + b + R.card + 6 ≤ d_3` for any pairwise
     vertex-disjoint family `R` of concave triangular runs on `OuterBoundary X`.
   - `outer_deg3_ge_six`: `6 ≤ d_3` (the `R = ∅` specialization of `outer_defect_curvature`).
4. **Interval Defect Forcing & Existence of `AnchoredStrip7` (Lemmas A.5 & A.6):**
   - Short-interval exclusion lemmas (`no_short_even_deg3_interval`, `no_short_odd_deg3_interval`,
     `no_short_odd_deg3_merged_next3`) rule out defect-free short intervals between consecutive
     degree-3 boundary vertices via `no_chord_of_at_most_one_deg3` + `cor_2_2`.
   - `exists_anchored_strip_7`: proves every minimal `5/19`-counterexample (up to horizontal
     reflection `reflectX`) admits a left-anchored nonconcave triangular run of length `7`
     (`AnchoredStrip7`), plus the preliminary `BreakLoc` / `StripGeoContext` header for Pillar II.
-/

namespace Erdos1066.Lower5_19.OuterStrip

open SimpleGraph
open Erdos1066
open Erdos1066.Lower5_19
open Erdos1066.Lower5_19.PolygonalJordan
open Erdos1066.Lower5_19.OuterFace

/-- **Lemma A.6 (Existence of a Nonconcave Right-Anchored Triangular Run of Length `7`):**
On any `OuterBoundary M.X` of a minimal `5/19`-counterexample `M`, there exists a right-anchored
nonconcave triangular run of length `7` (which becomes a left-anchored `AnchoredStrip7 M.reflect`
after one horizontal reflection + cyclic rotation!). -/
theorem exists_right_anchored_nonconcave_run_7 (M : MinimalCounterexample)
    (C₀ : OuterBoundary M.X) :
    ∃ (C : OuterBoundary M.X) (h10 : 10 ≤ C.poly.verts.length),
      (unitNbs M.X (C.poly.v ⟨8, by omega⟩)).card = 3 ∧
      (∀ i : Fin 7, (unitNbs M.X (C.poly.v ⟨i.val + 1, by omega⟩)).card = 4) ∧
      (∀ j : Fin 8, isTriEdge M.X C ⟨j.val, by omega⟩) ∧
      ((unitNbs M.X (C.poly.v ⟨9, by omega⟩)).card = 3 ∨
        ((unitNbs M.X (C.poly.v ⟨9, by omega⟩)).card = 4 ∧ isTriEdge M.X C ⟨8, by omega⟩)) ∧
      (∑ i : Fin 7, (C.poly.polyAngle ⟨i.val + 1, by omega⟩ - Real.pi)) < Real.pi / 3 := by
  classical
  have hdeg3₀ : ∀ i : Fin C₀.poly.verts.length, 3 ≤ (unitNbs M.X (C₀.poly.v i)).card :=
    fun i => M.deg_ge_three (C₀.mem_X i)
  have hdeg6₀ : ∀ i : Fin C₀.poly.verts.length, (unitNbs M.X (C₀.poly.v i)).card ≤ 6 :=
    fun i => M.deg_le_six (C₀.mem_X i)
  have hd3_ge6₀ := outer_deg3_ge_six M.hX C₀ hdeg3₀ hdeg6₀
  have hne_d3₀ : (Finset.univ.filter (fun i : Fin C₀.poly.verts.length =>
      (unitNbs M.X (C₀.poly.v i)).card = 3)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne_d3₀
  -- Rotate `C₀` so vertex `0` has degree `3`!
  let C : OuterBoundary M.X := rotateOuterBoundary C₀ i₀.val
  set m := C.poly.verts.length
  have hm3 : 3 ≤ m := C.poly.len_ge
  have hdeg3 : ∀ i : Fin m, 3 ≤ (unitNbs M.X (C.poly.v i)).card := fun i => M.deg_ge_three (C.mem_X i)
  have hdeg6 : ∀ i : Fin m, (unitNbs M.X (C.poly.v i)).card ≤ 6 := fun i => M.deg_le_six (C.mem_X i)
  have hdeg0 : (unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 3 := by
    rw [rotateOuterBoundary_v]
    have hidx : (⟨(0 + i₀.val) % C₀.poly.verts.length, Nat.mod_lt _ (by have := C₀.poly.len_ge; omega)⟩ :
        Fin C₀.poly.verts.length) = i₀ := by ext; simp [Nat.mod_eq_of_lt i₀.isLt]
    rw [hidx]; exact (Finset.mem_filter.mp hi₀).2
  set D3 : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 3)
  set s := D3.card
  have hs6 : 6 ≤ s := outer_deg3_ge_six M.hX C hdeg3 hdeg6
  let emb : Fin s ↪o Fin m := D3.orderEmbOfFin rfl
  let u : ℕ → ℕ := fun j => if h : j < s then (emb ⟨j, h⟩).val else m
  have hu_lt_m : ∀ j < s, u j < m := fun j hj => by dsimp only [u]; rw [dite_eq_left hj]; exact (emb ⟨j, hj⟩).isLt
  have hu_s : u s = m := by dsimp only [u]; rw [dite_eq_right (lt_irrefl s)]
  have hu_0 : u 0 = 0 := by
    have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg0⟩
    have h0_img : (⟨0, by omega⟩ : Fin m) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact h0_mem
    obtain ⟨k, hk⟩ := h0_img
    have hle : emb ⟨0, by omega⟩ ≤ emb k := emb.monotone (show (⟨0, by omega⟩ : Fin s) ≤ k from Nat.zero_le k.val)
    rw [hk] at hle
    have hval0 : (emb ⟨0, by omega⟩).val = 0 := Nat.eq_zero_of_le_zero hle
    dsimp only [u]; rw [dite_eq_left (by omega)]; exact hval0
  have hu_strict : ∀ j < s, u j < u (j + 1) := by
    intro j hj
    dsimp only [u]; rw [dite_eq_left hj]
    by_cases hjs : j + 1 < s
    · rw [dite_eq_left hjs]; exact emb.strictMono (show (⟨j, hj⟩ : Fin s) < ⟨j + 1, hjs⟩ from Nat.lt_succ_self j)
    · rw [dite_eq_right hjs]; exact (emb ⟨j, hj⟩).isLt
  have hu_mono : ∀ a b, a ≤ b → b ≤ s → u a ≤ u b := by
    intro a b hab hbs
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hu_strict b (by omega)))
  have hu_le_m : ∀ j ≤ s, u j ≤ m := fun j hj => by rw [← hu_s]; exact hu_mono j s hj (le_refl s)
  have hu_deg3 : ∀ j (hj : j < s), (unitNbs M.X (C.poly.v ⟨u j, hu_lt_m j hj⟩)).card = 3 := by
    intro j hj
    have hmem : emb ⟨j, hj⟩ ∈ D3 := Finset.orderEmbOfFin_mem D3 rfl ⟨j, hj⟩
    have hidx : (⟨u j, hu_lt_m j hj⟩ : Fin m) = emb ⟨j, hj⟩ := by ext; dsimp only [u]; rw [dite_eq_left hj]
    rw [hidx]; exact (Finset.mem_filter.mp hmem).2
  have hu_mid_ge4 : ∀ j, (hj : j < s) → ∀ t : ℕ, u j < t → (ht2 : t < u (j + 1)) →
      4 ≤ (unitNbs M.X (C.poly.v ⟨t, by have := hu_le_m (j + 1) (by omega); omega⟩)).card := by
    intro j hj t ht1 ht2
    have htm : t < m := by have := hu_le_m (j + 1) (by omega); omega
    have h3 := hdeg3 ⟨t, htm⟩
    by_contra hlt; push Not at hlt
    have heq3 : (unitNbs M.X (C.poly.v ⟨t, htm⟩)).card = 3 := by omega
    have hmem : (⟨t, htm⟩ : Fin m) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq3⟩
    obtain ⟨k, hk⟩ := hmem
    have hlt1 : emb ⟨j, hj⟩ < emb k := by
      change (emb ⟨j, hj⟩).val < (emb k).val; rw [hk]; dsimp only [u] at ht1; rw [dite_eq_left hj] at ht1; exact ht1
    have hjk : j < k.val := emb.lt_iff_lt.mp hlt1
    have hlt2 : u (j + 1) ≤ u k.val := hu_mono (j + 1) k.val (by omega) (le_of_lt k.isLt)
    have huk : u k.val = t := by
      dsimp only [u]; rw [dite_eq_left k.isLt]; exact congrArg Fin.val hk
    omega
  -- Every interval has `u (j + 1) - u j + 4 < m` (since `s ≥ 6` gives ≥ 5 other intervals of length ≥ 1)!
  have hu_gap_bound : ∀ j < s, u (j + 1) - u j + 4 < m := by
    intro j hj
    have hpre : ∀ k ≤ s, k ≤ u k := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ih => intro hks; have := ih (by omega); have := hu_strict k (by omega); omega
    have hpre_j := hpre j (le_of_lt hj)
    have hpost : s - (j + 1) ≤ m - u (j + 1) := by
      have hgen : ∀ d, j + 1 + d ≤ s → d ≤ u (j + 1 + d) - u (j + 1) := by
        intro d; induction d with
        | zero => intro _; omega
        | succ d ih =>
          intro hle
          have h1 := ih (by omega)
          have h2 := hu_strict (j + 1 + d) (by omega)
          have h3 := hu_mono (j + 1) (j + 1 + d) (by omega) (by omega)
          rw [show j + 1 + (d + 1) = j + 1 + d + 1 by omega]
          omega
      have := hgen (s - (j + 1)) (by omega)
      rw [show j + 1 + (s - (j + 1)) = s by omega, hu_s] at this; exact this
    have := hu_le_m (j + 1) (by omega)
    have := hu_strict j hj
    omega
  -- Interval vertex & edge partitions, defect count, start-defect predicate, and right-anchored run-of-7 predicate:
  let Ivert : Fin s → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun i : Fin m => u j.val < i.val ∧ i.val < u (j.val + 1))
  let Iedge : Fin s → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun i : Fin m => u j.val ≤ i.val ∧ i.val < u (j.val + 1))
  let defCount : Fin s → ℕ := fun j =>
    ((Ivert j).filter (fun i => 5 ≤ (unitNbs M.X (C.poly.v i)).card)).card +
    ((Iedge j).filter (fun i => ¬ isTriEdge M.X C i)).card
  let startDef : Fin s → Prop := fun j =>
    ¬ isTriEdge M.X C ⟨u j.val, hu_lt_m j.val j.isLt⟩ ∨
    ∃ h : u j.val + 1 < u (j.val + 1),
      5 ≤ (unitNbs M.X (C.poly.v ⟨u j.val + 1, by have := hu_le_m (j.val + 1) (by omega); omega⟩)).card
  let rightAnch : Fin s → Prop := fun j =>
    let vIdx : Fin m := ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩
    (unitNbs M.X (C.poly.v (C.poly.next vIdx))).card = 3 ∨
      ((unitNbs M.X (C.poly.v (C.poly.next vIdx))).card = 4 ∧ isTriEdge M.X C vIdx)
  let hasRun7 : Fin s → Prop := fun j =>
    8 ≤ u (j.val + 1) - u j.val ∧
    (∀ t : ℕ, u (j.val + 1) - 7 ≤ t → (ht : t < u (j.val + 1)) →
      (unitNbs M.X (C.poly.v ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩)).card = 4) ∧
    (∀ t : ℕ, u (j.val + 1) - 8 ≤ t → (ht : t < u (j.val + 1)) →
      isTriEdge M.X C ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩) ∧
    rightAnch j
  let runSet : Fin s → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun i : Fin m => u (j.val + 1) - 7 ≤ i.val ∧ i.val < u (j.val + 1))
  -- Total defect count across all `s` intervals equals `d 5 + d 6 + b`:
  have hsum_def : ∑ j : Fin s, defCount j =
      (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 5)).card +
      (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 6)).card +
      (Finset.univ.filter (fun i : Fin m => ¬ isTriEdge M.X C i)).card := by
    have hdisj_v : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint Ivert := by
      intro a _ b _ hab
      change Disjoint (Ivert a) (Ivert b)
      rw [Finset.disjoint_left]; intro i ha hb
      rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2⟩
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hab' with hlt | hgt
      · have := hu_mono (a.val + 1) b.val (by omega) (le_of_lt b.isLt); omega
      · have := hu_mono (b.val + 1) a.val (by omega) (le_of_lt a.isLt); omega
    have hdisj_e : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint Iedge := by
      intro a _ b _ hab
      change Disjoint (Iedge a) (Iedge b)
      rw [Finset.disjoint_left]; intro i ha hb
      rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2⟩
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hab' with hlt | hgt
      · have := hu_mono (a.val + 1) b.val (by omega) (le_of_lt b.isLt); omega
      · have := hu_mono (b.val + 1) a.val (by omega) (le_of_lt a.isLt); omega
    have hcover_e : ∀ i : Fin m, ∃ j : Fin s, i ∈ Iedge j := by
      intro i
      have hex : ∃ k : ℕ, k < s ∧ i.val < u (k + 1) := ⟨s - 1, by omega, by rw [show s - 1 + 1 = s by omega, hu_s]; exact i.isLt⟩
      set k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hk.2⟩⟩
      by_cases hk0 : k = 0
      · dsimp only; rw [hk0, hu_0]; exact Nat.zero_le _
      · by_contra hlt; push Not at hlt
        exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by rwa [show k - 1 + 1 = k by omega]⟩
    have hunion_v : Finset.univ.biUnion (fun j => (Ivert j).filter (fun i => 5 ≤ (unitNbs M.X (C.poly.v i)).card)) =
        Finset.univ.filter (fun i : Fin m => 5 ≤ (unitNbs M.X (C.poly.v i)).card) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Ivert]
      constructor
      · rintro ⟨_, _, h5⟩; exact h5
      · intro h5; obtain ⟨j, hj⟩ := hcover_e i
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
        refine ⟨j, ⟨?_, h2⟩, h5⟩
        rcases eq_or_lt_of_le h1 with heq | hlt
        · exfalso
          have h3 := hu_deg3 j.val j.isLt
          rw [show (⟨u j.val, hu_lt_m j.val j.isLt⟩ : Fin m) = i from Fin.ext heq] at h3
          omega
        · exact hlt
    have hunion_b : Finset.univ.biUnion (fun j => (Iedge j).filter (fun i => ¬ isTriEdge M.X C i)) =
        Finset.univ.filter (fun i : Fin m => ¬ isTriEdge M.X C i) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hb⟩; exact hb
      · intro hb; obtain ⟨j, hj⟩ := hcover_e i; exact ⟨j, hj, hb⟩
    have hdisj_v' : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
        (fun j => (Ivert j).filter (fun i => 5 ≤ (unitNbs M.X (C.poly.v i)).card)) :=
      fun a ha b hb hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_v ha hb hab)
    have hdisj_b' : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
        (fun j => (Iedge j).filter (fun i => ¬ isTriEdge M.X C i)) :=
      fun a ha b hb hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_e ha hb hab)
    have h56 : (Finset.univ.filter (fun i : Fin m => 5 ≤ (unitNbs M.X (C.poly.v i)).card)).card =
        (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 5)).card +
        (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 6)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        have := hdeg6 i; omega
      · rw [Finset.disjoint_left]; intro i h5 h6
        have := (Finset.mem_filter.mp h5).2; have := (Finset.mem_filter.mp h6).2; omega
    dsimp only [defCount]
    rw [Finset.sum_add_distrib, ← Finset.card_biUnion hdisj_v', ← Finset.card_biUnion hdisj_b',
        hunion_v, hunion_b, h56]
  -- Helper: if `defCount j = 0 ∨ (defCount j = 1 ∧ startDef j)`, then every internal vertex `t ≥ u j + 2` has `deg = 4`
  -- and every edge `t ≥ u j + 1` in interval `j` is triangular (and if `defCount j = 0`, ALL vertices & edges of interval `j`!).
  have hclean_tail : ∀ j : Fin s,
      (defCount j = 0 ∨ (defCount j = 1 ∧ startDef j)) →
      (∀ t : ℕ, u j.val + 1 < t → (ht2 : t < u (j.val + 1)) →
        (unitNbs M.X (C.poly.v ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩)).card = 4) ∧
      (∀ t : ℕ, u j.val < t → (ht2 : t < u (j.val + 1)) →
        isTriEdge M.X C ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩) := by
    intro j hdj
    have hv_not5 : ∀ i ∈ Ivert j, u j.val + 1 < i.val → (unitNbs M.X (C.poly.v i)).card = 4 := by
      intro i hi hgt
      have hge4 := hu_mid_ge4 j.val j.isLt i.val (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      have hge4' : 4 ≤ (unitNbs M.X (C.poly.v i)).card := by convert hge4
      by_contra hne4
      have hi5 : i ∈ (Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card) :=
        Finset.mem_filter.mpr ⟨hi, by omega⟩
      rcases hdj with h0 | ⟨h1, hsd⟩
      · have hpos := Finset.card_pos.mpr ⟨i, hi5⟩; dsimp only [defCount] at h0; omega
      · rcases hsd with hnt | ⟨h1lt, h5s⟩
        · have hpos1 := Finset.card_pos.mpr ⟨i, hi5⟩
          have hpos2 : 0 < ((Iedge j).filter (fun x => ¬ isTriEdge M.X C x)).card :=
            Finset.card_pos.mpr ⟨⟨u j.val, hu_lt_m j.val j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hu_strict j.val j.isLt⟩, hnt⟩⟩
          dsimp only [defCount] at h1; omega
        · set i1 : Fin m := ⟨u j.val + 1, by have := hu_le_m (j.val + 1) (by omega); omega⟩
          have hi1_mem : i1 ∈ (Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i1]; omega, h1lt⟩, h5s⟩
          have hne_i : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i1] at this; omega
          have h2le : 2 ≤ ((Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card)).card := by
            have hsub : ({i, i1} : Finset (Fin m)) ⊆ (Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | h'
              · exact hi5
              · rw [Finset.mem_singleton.mp h']; exact hi1_mem
            exact (by rw [Finset.card_pair hne_i] : 2 ≤ ({i, i1} : Finset (Fin m)).card).trans (Finset.card_le_card hsub)
          dsimp only [defCount] at h1; omega
    have he_tri : ∀ i ∈ Iedge j, u j.val < i.val → isTriEdge M.X C i := by
      intro i hi hgt
      by_contra hnt
      have hint : i ∈ (Iedge j).filter (fun x => ¬ isTriEdge M.X C x) := Finset.mem_filter.mpr ⟨hi, hnt⟩
      rcases hdj with h0 | ⟨h1, hsd⟩
      · have hpos := Finset.card_pos.mpr ⟨i, hint⟩; dsimp only [defCount] at h0; omega
      · rcases hsd with hnt0 | ⟨h1lt, h5s⟩
        · set i0 : Fin m := ⟨u j.val, hu_lt_m j.val j.isLt⟩
          have hi0_mem : i0 ∈ (Iedge j).filter (fun x => ¬ isTriEdge M.X C x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hu_strict j.val j.isLt⟩, hnt0⟩
          have hne_i : i ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega
          have h2le : 2 ≤ ((Iedge j).filter (fun x => ¬ isTriEdge M.X C x)).card := by
            have hsub : ({i, i0} : Finset (Fin m)) ⊆ (Iedge j).filter (fun x => ¬ isTriEdge M.X C x) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | h'
              · exact hint
              · rw [Finset.mem_singleton.mp h']; exact hi0_mem
            exact (by rw [Finset.card_pair hne_i] : 2 ≤ ({i, i0} : Finset (Fin m)).card).trans (Finset.card_le_card hsub)
          dsimp only [defCount] at h1; omega
        · set i1 : Fin m := ⟨u j.val + 1, by have := hu_le_m (j.val + 1) (by omega); omega⟩
          have hpos1 : 0 < ((Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card)).card :=
            Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i1]; omega, h1lt⟩, h5s⟩⟩
          have hpos2 := Finset.card_pos.mpr ⟨i, hint⟩
          dsimp only [defCount] at h1; omega
    exact ⟨fun t ht1 ht2 => hv_not5 ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩
             (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ht2⟩) ht1,
           fun t ht1 ht2 => he_tri ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩
             (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt ht1, ht2⟩) ht1⟩
  -- Helper: if `defCount j = 0`, EVERY vertex in `Ivert j` has `deg = 4` and EVERY edge in `Iedge j` is triangular!
  have hclean_zero : ∀ j : Fin s, defCount j = 0 →
      (∀ t : ℕ, u j.val < t → (ht2 : t < u (j.val + 1)) →
        (unitNbs M.X (C.poly.v ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩)).card = 4) ∧
      (∀ t : ℕ, u j.val ≤ t → (ht2 : t < u (j.val + 1)) →
        isTriEdge M.X C ⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩) := by
    intro j h0
    constructor
    · intro t ht1 ht2
      have hge4 := hu_mid_ge4 j.val j.isLt t ht1 ht2
      by_contra hne4
      have hpos : 0 < ((Ivert j).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card)).card :=
        Finset.card_pos.mpr ⟨⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2⟩, by omega⟩⟩
      dsimp only [defCount] at h0; omega
    · intro t ht1 ht2
      by_contra hnt
      have hpos : 0 < ((Iedge j).filter (fun x => ¬ isTriEdge M.X C x)).card :=
        Finset.card_pos.mpr ⟨⟨t, by have := hu_le_m (j.val + 1) (by omega); omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, ht2⟩, hnt⟩⟩
      dsimp only [defCount] at h0; omega
  -- Helper: index shift mod `m` for `rotateOuterBoundary C (u j)`:
  have hmod_next_u : ∀ j : Fin s, (u (j.val + 1)) % m = u ((j.val + 1) % s) := by
    intro j
    by_cases hlast : j.val + 1 = s
    · rw [hlast, hu_s, Nat.mod_self, Nat.mod_self, hu_0]
    · have hlt : j.val + 1 < s := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (hu_lt_m _ hlt)]
  -- Helper: `¬ startDef next_j` implies `rightAnch j`, `isTriEdge (u next_j)`, and `deg (next (u next_j)) ≤ 4`!
  have hnot_sd_next : ∀ j : Fin s, ¬ startDef ⟨(j.val + 1) % s, Nat.mod_lt _ (by omega)⟩ →
      let vIdx : Fin m := ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩
      isTriEdge M.X C vIdx ∧ (unitNbs M.X (C.poly.v (C.poly.next vIdx))).card ≤ 4 ∧ rightAnch j := by
    intro j hnsd
    set nj : Fin s := ⟨(j.val + 1) % s, Nat.mod_lt _ (by omega)⟩
    set vIdx : Fin m := ⟨u nj.val, hu_lt_m nj.val nj.isLt⟩
    have htri : isTriEdge M.X C vIdx := by
      by_contra hnt; exact hnsd (Or.inl hnt)
    have hdeg_next : (unitNbs M.X (C.poly.v (C.poly.next vIdx))).card ≤ 4 := by
      by_cases hlen1 : u nj.val + 1 = u (nj.val + 1)
      · have hnxt : C.poly.next vIdx = ⟨u ((nj.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
          ext; simp only [SimplePoly.next, vIdx]; rw [hlen1, hmod_next_u nj]
        rw [hnxt, hu_deg3 _ (Nat.mod_lt _ (by omega))]; omega
      · have hlt1 : u nj.val + 1 < u (nj.val + 1) := by have := hu_strict nj.val nj.isLt; omega
        have hnxt : C.poly.next vIdx = ⟨u nj.val + 1, by have := hu_mono (nj.val + 1) s (by omega) (le_refl _); omega⟩ := by
          ext; simp only [SimplePoly.next, vIdx]
          have : u nj.val + 1 < m := by have := hu_mono (nj.val + 1) s (by omega) (le_refl _); omega
          exact Nat.mod_eq_of_lt this
        rw [hnxt]; by_contra h5; push Not at h5; exact hnsd (Or.inr ⟨hlt1, by omega⟩)
    have hge3 := hdeg3 (C.poly.next vIdx)
    refine ⟨htri, hdeg_next, ?_⟩
    dsimp only [rightAnch]
    rcases (show (unitNbs M.X (C.poly.v (C.poly.next vIdx))).card = 3 ∨
        (unitNbs M.X (C.poly.v (C.poly.next vIdx))).card = 4 by omega) with h3 | h4
    · exact Or.inl h3
    · exact Or.inr ⟨h4, htri⟩
  -- **Lemma A.5 (Interval Defect Forcing):**
  have hA5 : ∀ j : Fin s, ¬ hasRun7 j →
      (defCount j = 0 ∨ (defCount j = 1 ∧ startDef j)) →
      ¬ (u (j.val + 1) - u j.val = 1 ∧ ¬ isTriEdge M.X C ⟨u j.val, hu_lt_m j.val j.isLt⟩) →
      startDef ⟨(j.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
    intro j hno7 hdj hnot_ex
    by_contra hnsd
    have hnext := hnot_sd_next j hnsd
    set D := u (j.val + 1) - u j.val
    have hD_pos : 1 ≤ D := by have := hu_strict j.val j.isLt; omega
    have hD_gap : D + 4 < m := hu_gap_bound j.val j.isLt
    have htail := hclean_tail j hdj
    -- First show `D ≤ 8` (and if `D = 8` and `defCount j = 0`, we already get `hasRun7 j`!).
    have hD_le8 : D ≤ 8 := by
      by_contra hD9; push Not at hD9
      exact hno7 ⟨by omega,
        fun t ht1 ht2 => htail.1 t (by omega) ht2,
        fun t ht1 ht2 => htail.2 t (by omega) ht2,
        hnext.2.2⟩
    -- Rotate `C` to `u j` so interval `j` sits at `0..D`!
    let Cj := rotateOuterBoundary C (u j.val)
    have hCj_len : Cj.poly.verts.length = m := rotateOuterBoundary_len C (u j.val)
    have hCj_v_lt : ∀ r : ℕ, (hr : r < D) →
        Cj.poly.v ⟨r, by omega⟩ = C.poly.v ⟨u j.val + r, by have := hu_mono (j.val + 1) s (by omega) (le_refl _); omega⟩ := by
      intro r hr; rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
      have hlt : r + u j.val < m := by have := hu_mono (j.val + 1) s (by omega) (le_refl _); omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hCj_vD : Cj.poly.v ⟨D, by omega⟩ = C.poly.v ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
      rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
      rw [show D + u j.val = u (j.val + 1) by omega, hmod_next_u j]
    have hCj_vDp1 : Cj.poly.v ⟨D + 1, by omega⟩ =
        C.poly.v (C.poly.next ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩) := by
      rw [rotateOuterBoundary_v]; congr 1; ext; simp only [SimplePoly.next]
      rw [show D + 1 + u j.val = u (j.val + 1) + 1 by omega, Nat.add_mod (u (j.val + 1)) 1 m,
          hmod_next_u j, Nat.add_mod_mod]
    have hCj_deg0 : (unitNbs M.X (Cj.poly.v ⟨0, by omega⟩)).card = 3 := by
      rw [hCj_v_lt 0 (by omega)]; simpa using hu_deg3 j.val j.isLt
    have hCj_degD : (unitNbs M.X (Cj.poly.v ⟨D, by omega⟩)).card = 3 := by
      rw [hCj_vD]; exact hu_deg3 _ (Nat.mod_lt _ (by omega))
    rcases Nat.even_or_odd D with ⟨r, hr_eq⟩ | ⟨r0, hr_eq⟩
    · -- `D = 2 * r`, `1 ≤ r ≤ 4`: kill by `no_short_even_deg3_interval`!
      have hr_eq' : D = 2 * r := by omega
      exact no_short_even_deg3_interval M Cj (r := r) (by omega) (by omega) (by omega)
        hCj_deg0
        (by have heq : (⟨2 * r, by omega⟩ : Fin Cj.poly.verts.length) = ⟨D, by omega⟩ := by ext; dsimp only; omega
            rw [heq]; exact hCj_degD)
        (fun t ht1 ht2 => by
          rw [hCj_v_lt t (by omega)]
          exact hu_mid_ge4 j.val j.isLt (u j.val + t) (by omega) (by omega))
        (fun i hi1 hir => by
          rw [hCj_v_lt (2 * i) (by omega)]
          exact htail.1 (u j.val + 2 * i) (by omega) (by omega))
    · -- `D = 2 * r - 1` with `r = r0 + 1` (`1 ≤ r ≤ 4`): kill by `no_short_odd_deg3_interval`!
      set r := r0 + 1
      have hr_eq' : D = 2 * r - 1 := by omega
      have htri_Dm1 : isTriEdge M.X Cj ⟨2 * r - 2, by omega⟩ := by
        rw [isTriEdge_rotate]
        have hlt : 2 * r - 2 + u j.val < m := by have := hu_le_m (j.val + 1) (by omega); omega
        have hidx : (⟨(2 * r - 2 + u j.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨u j.val + (2 * r - 2), by omega⟩ := by ext; dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega
        rw [hidx]
        by_cases hr1 : r = 1
        · have hD1 : D = 1 := by omega
          have htri0 : isTriEdge M.X C ⟨u j.val, hu_lt_m j.val j.isLt⟩ := by
            by_contra hnt; exact hnot_ex ⟨hD1, hnt⟩
          have heq : (⟨u j.val + (2 * r - 2), by omega⟩ : Fin m) = ⟨u j.val, hu_lt_m j.val j.isLt⟩ := by
            ext; dsimp only; omega
          rw [heq]; exact htri0
        · exact htail.2 (u j.val + (2 * r - 2)) (by omega) (by omega)
      have htri_D : isTriEdge M.X Cj ⟨2 * r - 1, by omega⟩ := by
        rw [isTriEdge_rotate]
        have hidx : (⟨(2 * r - 1 + u j.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
          ext; dsimp only; rw [show 2 * r - 1 + u j.val = u (j.val + 1) by omega, hmod_next_u j]
        rw [hidx]; exact hnext.1
      exact no_short_odd_deg3_interval M Cj (r := r) (by omega) (by omega) (by omega)
        hCj_deg0
        (by have heq : (⟨2 * r - 1, by omega⟩ : Fin Cj.poly.verts.length) = ⟨D, by omega⟩ := by ext; dsimp only; omega
            rw [heq]; exact hCj_degD)
        (by have heq : (⟨2 * r, by omega⟩ : Fin Cj.poly.verts.length) = ⟨D + 1, by omega⟩ := by ext; dsimp only; omega
            rw [heq, hCj_vDp1]; exact hnext.2.1)
        htri_Dm1 htri_D
        (fun t ht1 ht2 => by
          rw [hCj_v_lt t (by omega)]
          exact hu_mid_ge4 j.val j.isLt (u j.val + t) (by omega) (by omega))
        (fun i hi1 hir => by
          rw [hCj_v_lt (2 * i) (by omega)]
          exact htail.1 (u j.val + 2 * i) (by omega) (by omega))
  -- **Lemma A.6 Merged Exception Exclusion:**
  have hmerged : ∀ j : Fin s,
      (u (j.val + 1) - u j.val = 1 ∧ ¬ isTriEdge M.X C ⟨u j.val, hu_lt_m j.val j.isLt⟩) →
      let jp : Fin s := ⟨(j.val + s - 1) % s, Nat.mod_lt _ (by omega)⟩
      ¬ hasRun7 jp → (defCount jp = 0 ∨ (defCount jp = 1 ∧ startDef jp)) → False := by
    intro j hex jp hno7p hdjp
    have hjp_next : (jp.val + 1) % s = j.val := by
      dsimp only [jp]
      by_cases hj0 : j.val = 0
      · rw [hj0, zero_add, Nat.mod_eq_of_lt (show s - 1 < s by omega), show s - 1 + 1 = s by omega, Nat.mod_self]
      · rw [show j.val + s - 1 = (j.val - 1) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show j.val - 1 < s by omega), show j.val - 1 + 1 = j.val by omega,
            Nat.mod_eq_of_lt j.isLt]
    have hdeg_next_uj : (unitNbs M.X (C.poly.v (C.poly.next ⟨u j.val, hu_lt_m j.val j.isLt⟩))).card = 3 := by
      have hnxt : C.poly.next ⟨u j.val, hu_lt_m j.val j.isLt⟩ =
          ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
        ext; simp only [SimplePoly.next]
        rw [show u j.val + 1 = u (j.val + 1) by omega, hmod_next_u j]
      rw [hnxt]; exact hu_deg3 _ (Nat.mod_lt _ (by omega))
    have hright_jp : rightAnch jp := by
      dsimp only [rightAnch]
      have hidx : (⟨u ((jp.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ : Fin m) =
          ⟨u j.val, hu_lt_m j.val j.isLt⟩ := by ext; dsimp only; rw [hjp_next]
      rw [hidx]; exact Or.inl hdeg_next_uj
    set E := u (jp.val + 1) - u jp.val
    have hE_pos : 1 ≤ E := by have := hu_strict jp.val jp.isLt; omega
    have hE_gap : E + 4 < m := hu_gap_bound jp.val jp.isLt
    have htail := hclean_tail jp hdjp
    have hE_le8 : E ≤ 8 := by
      by_contra hE9; push Not at hE9
      exact hno7p ⟨by omega,
        fun t ht1 ht2 => htail.1 t (by omega) ht2,
        fun t ht1 ht2 => htail.2 t (by omega) ht2,
        hright_jp⟩
    let Cjp := rotateOuterBoundary C (u jp.val)
    have hCjp_len : Cjp.poly.verts.length = m := rotateOuterBoundary_len C (u jp.val)
    have hCjp_v_lt : ∀ r : ℕ, (hr : r < E) →
        Cjp.poly.v ⟨r, by omega⟩ = C.poly.v ⟨u jp.val + r, by have := hu_le_m (jp.val + 1) (by omega); omega⟩ := by
      intro r hr; rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
      have hlt : r + u jp.val < m := by have := hu_le_m (jp.val + 1) (by omega); omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hCjp_vE : Cjp.poly.v ⟨E, by omega⟩ = C.poly.v ⟨u j.val, hu_lt_m j.val j.isLt⟩ := by
      rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
      rw [show E + u jp.val = u (jp.val + 1) by omega, hmod_next_u jp, hjp_next]
    have hCjp_vEp1 : Cjp.poly.v ⟨E + 1, by omega⟩ =
        C.poly.v (C.poly.next ⟨u j.val, hu_lt_m j.val j.isLt⟩) := by
      rw [rotateOuterBoundary_v]; congr 1; ext; simp only [SimplePoly.next]
      rw [show E + 1 + u jp.val = u (jp.val + 1) + 1 by omega, Nat.add_mod (u (jp.val + 1)) 1 m,
          hmod_next_u jp, hjp_next, Nat.add_mod_mod]
    have hCjp_deg0 : (unitNbs M.X (Cjp.poly.v ⟨0, by omega⟩)).card = 3 := by
      rw [hCjp_v_lt 0 (by omega)]; simpa using hu_deg3 jp.val jp.isLt
    have hCjp_degE : (unitNbs M.X (Cjp.poly.v ⟨E, by omega⟩)).card = 3 := by
      rw [hCjp_vE]; exact hu_deg3 j.val j.isLt
    rcases Nat.even_or_odd E with ⟨r, hr_eq⟩ | ⟨r0, hr_eq⟩
    · exact no_short_even_deg3_interval M Cjp (r := r) (by omega) (by omega) (by omega)
        hCjp_deg0
        (by have heq : (⟨2 * r, by omega⟩ : Fin Cjp.poly.verts.length) = ⟨E, by omega⟩ := by ext; dsimp only; omega
            rw [heq]; exact hCjp_degE)
        (fun t ht1 ht2 => by rw [hCjp_v_lt t (by omega)]; exact hu_mid_ge4 jp.val jp.isLt (u jp.val + t) (by omega) (by omega))
        (fun i hi1 hir => by rw [hCjp_v_lt (2 * i) (by omega)]; exact htail.1 (u jp.val + 2 * i) (by omega) (by omega))
    · set r := r0 + 1
      exact no_short_odd_deg3_merged_next3 M Cjp (r := r) (by omega) (by omega) (by omega)
        hCjp_deg0
        (by have heq : (⟨2 * r - 1, by omega⟩ : Fin Cjp.poly.verts.length) = ⟨E, by omega⟩ := by ext; dsimp only; omega
            rw [heq]; exact hCjp_degE)
        (by have heq : (⟨2 * r, by omega⟩ : Fin Cjp.poly.verts.length) = ⟨E + 1, by omega⟩ := by ext; dsimp only; omega
            rw [heq, hCjp_vEp1]; exact hdeg_next_uj)
        (fun t ht1 ht2 => by rw [hCjp_v_lt t (by omega)]; exact hu_mid_ge4 jp.val jp.isLt (u jp.val + t) (by omega) (by omega))
        (fun i hi1 hir => by rw [hCjp_v_lt (2 * i) (by omega)]; exact htail.1 (u jp.val + 2 * i) (by omega) (by omega))
  -- **Cyclic Counting Claim (`s ≤ ∑ defCount + A`):**
  let Aset : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => hasRun7 j)
  have hcount_ge_s : s ≤ (∑ j : Fin s, defCount j) + Aset.card := by
    let w : Fin s → ℕ := fun j => defCount j + if hasRun7 j then 1 else 0
    have hsum_w : ∑ j : Fin s, w j = (∑ j : Fin s, defCount j) + Aset.card := by
      dsimp only [w, Aset]; rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [← hsum_w]
    by_cases hall : ∀ j : Fin s, 1 ≤ w j
    · calc s = ∑ _j : Fin s, 1 := by simp
        _ ≤ ∑ j : Fin s, w j := Finset.sum_le_sum (fun j _ => hall j)
    · -- Relabel cyclically starting at `j0` with `w j0 = 0`!
      push Not at hall; obtain ⟨j0, hj0⟩ := hall
      have hw0 : w j0 = 0 := by omega
      have hdef0 : defCount j0 = 0 := by dsimp only [w] at hw0; omega
      have hno7_0 : ¬ hasRun7 j0 := by intro h; dsimp only [w] at hw0; rw [ite_eq_left h] at hw0; omega
      have hnot_sd0 : ¬ startDef j0 := by
        have hcz := hclean_zero j0 hdef0
        rintro (hnt | ⟨hlt, h5⟩)
        · exact hnt (hcz.2 (u j0.val) (le_refl _) (hu_strict j0.val j0.isLt))
        · have := hcz.1 (u j0.val + 1) (by omega) hlt; omega
      let rotIdx : ℕ → Fin s := fun k => ⟨(j0.val + k) % s, Nat.mod_lt _ (by omega)⟩
      have hrot_next : ∀ k, (⟨((rotIdx k).val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = rotIdx (k + 1) := by
        intro k; ext; dsimp only [rotIdx]
        rw [Nat.add_mod ((j0.val + k) % s), Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hrot_prev : ∀ k, 1 ≤ k →
          (⟨((rotIdx k).val + s - 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = rotIdx (k - 1) := by
        intro k hk; ext; dsimp only [rotIdx]
        have hlt := Nat.mod_lt (j0.val + k) (show 0 < s by omega)
        have heq1 : ((j0.val + k) % s + s - 1) % s = ((j0.val + (k - 1)) % s) := by
          have hstep : (j0.val + (k - 1) + 1) = j0.val + k := by omega
          by_cases h0 : (j0.val + k) % s = 0
          · rw [h0, zero_add]
            have hdiv : (j0.val + (k - 1) + 1) % s = 0 := by rwa [hstep]
            have hrem : (j0.val + (k - 1)) % s < s := Nat.mod_lt _ (by omega)
            rw [Nat.add_mod] at hdiv
            have h1s : 1 % s = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1s] at hdiv
            by_cases hm1 : (j0.val + (k - 1)) % s + 1 = s
            · rw [Nat.mod_eq_of_lt (show s - 1 < s by omega)]; omega
            · rw [Nat.mod_eq_of_lt (show (j0.val + (k - 1)) % s + 1 < s by omega)] at hdiv; omega
          · rw [show (j0.val + k) % s + s - 1 = ((j0.val + k) % s - 1) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hrem : (j0.val + (k - 1)) % s < s := Nat.mod_lt _ (by omega)
            have hstep' : (j0.val + k) % s = ((j0.val + (k - 1)) % s + 1) % s := by
              rw [← hstep, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s by omega)]
            by_cases hm1 : (j0.val + (k - 1)) % s + 1 = s
            · rw [hm1, Nat.mod_self] at hstep'; exact (h0 hstep').elim
            · rw [Nat.mod_eq_of_lt (show (j0.val + (k - 1)) % s + 1 < s by omega)] at hstep'; omega
        exact heq1
      -- Prove by induction on `k` (`1 ≤ k ≤ s`):
      -- `k - 1 ≤ M_k` AND (`M_k = k - 1 → startDef (rotIdx k) ∧ ¬ hasRun7 (rotIdx (k - 1)) ∧ (defCount = 0 ∨ defCount = 1 ∧ startDef)`).
      let Msum : ℕ → ℕ := fun k => ∑ r ∈ Finset.range k, w (rotIdx r)
      have hind : ∀ k : ℕ, 1 ≤ k → k ≤ s →
          k - 1 ≤ Msum k ∧
          (Msum k = k - 1 →
            startDef (rotIdx k) ∧
            ¬ hasRun7 (rotIdx (k - 1)) ∧
            (defCount (rotIdx (k - 1)) = 0 ∨ (defCount (rotIdx (k - 1)) = 1 ∧ startDef (rotIdx (k - 1))))) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro _ hks
          by_cases hk0 : k = 0
          · subst hk0
            have hM1 : Msum 1 = 0 := by
              dsimp only [Msum]; rw [Finset.sum_range_one]
              have hr0 : rotIdx 0 = j0 := by ext; dsimp only [rotIdx]; rw [add_zero, Nat.mod_eq_of_lt j0.isLt]
              rw [hr0]; exact hw0
            refine ⟨by omega, fun _ => ?_⟩
            have hr0 : rotIdx 0 = j0 := by ext; dsimp only [rotIdx]; rw [add_zero, Nat.mod_eq_of_lt j0.isLt]
            have hsd1 : startDef (rotIdx 1) := by
              rw [← hrot_next 0, hr0]
              refine hA5 j0 hno7_0 (Or.inl hdef0) ?_
              rintro ⟨_, hnt⟩; exact hnot_sd0 (Or.inl hnt)
            exact ⟨hsd1, by rw [hr0]; exact hno7_0, by rw [hr0]; exact Or.inl hdef0⟩
          · have hprev := ih (by omega) (by omega)
            have hstep_sum : Msum (k + 1) = Msum k + w (rotIdx k) := Finset.sum_range_succ _ k
            by_cases hge : k ≤ Msum k
            · refine ⟨by omega, fun heq => ?_⟩
              have hwk0 : w (rotIdx k) = 0 := by omega
              have hdk0 : defCount (rotIdx k) = 0 := by dsimp only [w] at hwk0; omega
              have hno7k : ¬ hasRun7 (rotIdx k) := by intro h; dsimp only [w] at hwk0; rw [ite_eq_left h] at hwk0; omega
              have hsd_next : startDef (rotIdx (k + 1)) := by
                rw [← hrot_next k]
                refine hA5 (rotIdx k) hno7k (Or.inl hdk0) ?_
                rintro ⟨_, hnt⟩; exact hnt ((hclean_zero (rotIdx k) hdk0).2 _ (le_refl _) (hu_strict _ (rotIdx k).isLt))
              exact ⟨hsd_next, hno7k, Or.inl hdk0⟩
            · have hMeq : Msum k = k - 1 := by omega
              obtain ⟨hsdk, hno7p, hdjp⟩ := hprev.2 hMeq
              have hdk_pos : 1 ≤ defCount (rotIdx k) := by
                rcases hsdk with hnt | ⟨hlt, h5⟩
                · have hpos : 0 < ((Iedge (rotIdx k)).filter (fun x => ¬ isTriEdge M.X C x)).card :=
                    Finset.card_pos.mpr ⟨(⟨u (rotIdx k).val, hu_lt_m _ (rotIdx k).isLt⟩ : Fin m),
                      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hu_strict _ (rotIdx k).isLt⟩, hnt⟩⟩
                  dsimp only [defCount]; omega
                · have hpos : 0 < ((Ivert (rotIdx k)).filter (fun x => 5 ≤ (unitNbs M.X (C.poly.v x)).card)).card :=
                    Finset.card_pos.mpr ⟨⟨u (rotIdx k).val + 1, by have := hu_le_m ((rotIdx k).val + 1) (by omega); omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hlt⟩, h5⟩⟩
                  dsimp only [defCount]; omega
              have hwk_pos : 1 ≤ w (rotIdx k) := by dsimp only [w]; omega
              refine ⟨by omega, fun heq => ?_⟩
              have hwk1 : w (rotIdx k) = 1 := by omega
              have hdk1 : defCount (rotIdx k) = 1 := by dsimp only [w] at hwk1; omega
              have hno7k : ¬ hasRun7 (rotIdx k) := by intro h; dsimp only [w] at hwk1; rw [ite_eq_left h] at hwk1; omega
              have hnot_ex : ¬ (u ((rotIdx k).val + 1) - u (rotIdx k).val = 1 ∧
                  ¬ isTriEdge M.X C ⟨u (rotIdx k).val, hu_lt_m _ (rotIdx k).isLt⟩) := by
                intro hex
                have hmer := hmerged (rotIdx k) hex
                rw [hrot_prev k (by omega)] at hmer
                exact hmer hno7p hdjp
              have hsd_next : startDef (rotIdx (k + 1)) := by
                rw [← hrot_next k]
                exact hA5 (rotIdx k) hno7k (Or.inr ⟨hdk1, hsdk⟩) hnot_ex
              exact ⟨hsd_next, hno7k, Or.inr ⟨hdk1, hsdk⟩⟩
      have hMs := hind s (by omega) (le_refl s)
      have hM_eq_sum : Msum s = ∑ j : Fin s, w j := by
        dsimp only [Msum]
        refine Finset.sum_bij (fun r _ => rotIdx r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro r1 hr1 r2 hr2 heq
          have h1 := Finset.mem_range.mp hr1
          have h2 := Finset.mem_range.mp hr2
          have hv := congrArg Fin.val heq; dsimp only [rotIdx] at hv
          have hlt := j0.isLt
          by_cases c1 : j0.val + r1 < s <;> by_cases c2 : j0.val + r2 < s
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
          · rw [Nat.mod_eq_of_lt c1, show j0.val + r2 = (j0.val + r2 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_of_lt c2, show j0.val + r1 = (j0.val + r1 - s) + s by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [show j0.val + r1 = (j0.val + r1 - s) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                show j0.val + r2 = (j0.val + r2 - s) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · intro j _
          refine ⟨(j.val + s - j0.val) % s, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          ext; dsimp only [rotIdx]
          rw [Nat.add_mod j0.val, Nat.mod_mod, ← Nat.add_mod,
              show j0.val + (j.val + s - j0.val) = j.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hrot_s : rotIdx s = j0 := by
        ext; dsimp only [rotIdx]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
      have hstrict : Msum s ≠ s - 1 := by
        intro heq
        have hsd := (hMs.2 heq).1
        rw [hrot_s] at hsd
        exact hnot_sd0 hsd
      rw [← hM_eq_sum]; omega
  -- Apply Lemma A.4 (`outer_defect_curvature`) to the family `R` of CONCAVE chosen runs!
  let Bset : Finset (Fin s) := Aset.filter (fun j => Real.pi / 3 ≤ ∑ i ∈ runSet j, (C.poly.polyAngle i - Real.pi))
  let R : Finset (Finset (Fin m)) := Bset.image runSet
  have hrun_sub_Ivert : ∀ j : Fin s, hasRun7 j → runSet j ⊆ Ivert j := by
    intro j hj i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hj.1; omega, h2⟩
  have hrun_ne : ∀ j : Fin s, hasRun7 j → (runSet j).Nonempty := by
    intro j hj
    refine ⟨⟨u (j.val + 1) - 1, by have := hu_mono (j.val + 1) s (by omega) (le_refl _); have := hj.1; omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := hj.1; omega, by dsimp only; have := hj.1; omega⟩
  have hrun_disj : ∀ a b : Fin s, hasRun7 a → hasRun7 b → a ≠ b → Disjoint (runSet a) (runSet b) := by
    intro a b ha hb hab
    rw [Finset.disjoint_left]; intro i hia hib
    have h1 := (Finset.mem_filter.mp (hrun_sub_Ivert a ha hia)).2
    have h2 := (Finset.mem_filter.mp (hrun_sub_Ivert b hb hib)).2
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hab' with hlt | hgt
    · have := hu_mono (a.val + 1) b.val (by omega) (le_of_lt b.isLt); omega
    · have := hu_mono (b.val + 1) a.val (by omega) (le_of_lt a.isLt); omega
  have hrun_inj : Set.InjOn runSet (Bset : Set (Fin s)) := by
    intro a ha b hb heq
    by_contra hne
    have hda := hrun_disj a b (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 hne
    rw [heq] at hda
    obtain ⟨x, hx⟩ := hrun_ne b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact Finset.disjoint_left.mp hda hx hx
  have hR_card : R.card = Bset.card := Finset.card_image_of_injOn hrun_inj
  have hR_disj : (R : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro S1 hS1 S2 hS2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hS2
    exact hrun_disj a b (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 (fun h => hne (by rw [h]))
  have hR_deg4 : ∀ S ∈ R, ∀ i ∈ S, (unitNbs M.X (C.poly.v i)).card = 4 ∧
      isTriEdge M.X C i ∧ isTriEdge M.X C (C.poly.prev i) := by
    intro S hSR i hiS
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hSR
    have hj7 : hasRun7 j := (Finset.mem_filter.mp (Finset.mem_filter.mp hjB).1).2
    rcases (Finset.mem_filter.mp hiS).2 with ⟨h1, h2⟩
    have hprev_eq : C.poly.prev i = ⟨i.val - 1, by omega⟩ := by
      ext; simp only [SimplePoly.prev]
      have hi_pos : 1 ≤ i.val := by have := hj7.1; omega
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by convert hj7.2.1 i.val h1 h2,
           by convert hj7.2.2.1 i.val (by omega) h2,
           by rw [hprev_eq]; convert hj7.2.2.1 (i.val - 1) (by omega) (by omega)⟩
  have hR_conc : ∀ S ∈ R, Real.pi / 3 ≤ ∑ i ∈ S, (C.poly.polyAngle i - Real.pi) := by
    intro S hSR; obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hSR
    exact (Finset.mem_filter.mp hjB).2
  have hA4 := outer_defect_curvature M.hX C hdeg3 hdeg6 R hR_disj hR_deg4 hR_conc
  dsimp only at hA4
  rw [hR_card] at hA4
  have hB_lt_A : Bset.card < Aset.card := by
    rw [hsum_def] at hcount_ge_s
    have hA4' : (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 5)).card +
        2 * (Finset.univ.filter (fun i : Fin m => (unitNbs M.X (C.poly.v i)).card = 6)).card +
        (Finset.univ.filter (fun i : Fin m => ¬ isTriEdge M.X C i)).card + Bset.card + 6 ≤ s := by
      convert hA4 using 2
    omega
  -- Pick `j ∈ Aset \ Bset`: a NONCONCAVE right-anchored triangular run of length `7`!
  have hdiff_ne : (Aset \ Bset).Nonempty := by
    rw [← Finset.card_pos]
    have hcard_sd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun j => Real.pi / 3 ≤ ∑ i ∈ runSet j, (C.poly.polyAngle i - Real.pi)) Aset)
    change (Aset \ Bset).card + Bset.card = Aset.card at hcard_sd
    omega
  obtain ⟨j, hj_diff⟩ := hdiff_ne
  have hjA : j ∈ Aset := (Finset.mem_sdiff.mp hj_diff).1
  have hjnotB : j ∉ Bset := (Finset.mem_sdiff.mp hj_diff).2
  have hj7 : hasRun7 j := (Finset.mem_filter.mp hjA).2
  have hnonconc : ∑ i ∈ runSet j, (C.poly.polyAngle i - Real.pi) < Real.pi / 3 := by
    by_contra hge; push Not at hge; exact hjnotB (Finset.mem_filter.mpr ⟨hjA, hge⟩)
  -- Rotate `C` by `u (j.val + 1) - 8` so that `runSet j` sits at indices `1..7` and anchor at `8`, `next` at `9`!
  have hm10 : 10 ≤ m := by
    have := hu_gap_bound j.val j.isLt; have := hj7.1; omega
  set a0 := u (j.val + 1) - 8
  let Cr : OuterBoundary M.X := rotateOuterBoundary C a0
  have hCr_len : Cr.poly.verts.length = m := rotateOuterBoundary_len C a0
  have ha0_add : ∀ k : ℕ, k ≤ 7 → a0 + k < m := by
    intro k hk; have := hu_le_m (j.val + 1) (by omega); have := hj7.1; omega
  have hCr_v_le7 : ∀ k : ℕ, (hk : k ≤ 7) →
      Cr.poly.v ⟨k, by omega⟩ = C.poly.v ⟨a0 + k, ha0_add k hk⟩ := by
    intro k hk; rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
    rw [Nat.mod_eq_of_lt (by have := ha0_add k hk; omega)]; omega
  have hCr_v8 : Cr.poly.v ⟨8, by omega⟩ =
      C.poly.v ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
    rw [rotateOuterBoundary_v]; congr 1; ext; dsimp only
    have := hj7.1; rw [show 8 + a0 = u (j.val + 1) by omega, hmod_next_u j]
  have hCr_v9 : Cr.poly.v ⟨9, by omega⟩ =
      C.poly.v (C.poly.next ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩) := by
    rw [rotateOuterBoundary_v]; congr 1; ext; simp only [SimplePoly.next]
    have := hj7.1
    rw [show 9 + a0 = u (j.val + 1) + 1 by omega, Nat.add_mod (u (j.val + 1)) 1 m,
        hmod_next_u j, Nat.add_mod_mod]
  refine ⟨Cr, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCr_v8]; exact hu_deg3 _ (Nat.mod_lt _ (by omega))
  · intro i; rw [hCr_v_le7 (i.val + 1) (by omega)]
    have := hj7.1; exact hj7.2.1 (a0 + (i.val + 1)) (by omega) (by omega)
  · intro k; rw [isTriEdge_rotate]
    have hlt : k.val + a0 < m := by have := ha0_add k.val (by omega); omega
    have hidx : (⟨(k.val + a0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨a0 + k.val, by omega⟩ := by
      ext; dsimp only; rw [Nat.mod_eq_of_lt hlt]; omega
    rw [hidx]; have := hj7.1; exact hj7.2.2.1 (a0 + k.val) (by omega) (by omega)
  · rw [hCr_v9]
    have htri8 : isTriEdge M.X Cr ⟨8, by omega⟩ ↔
        isTriEdge M.X C ⟨u ((j.val + 1) % s), hu_lt_m _ (Nat.mod_lt _ (by omega))⟩ := by
      rw [isTriEdge_rotate]
      refine iff_of_eq (congrArg (isTriEdge M.X C) (Fin.ext ?_))
      dsimp only; have := hj7.1; rw [show 8 + a0 = u (j.val + 1) by omega, hmod_next_u j]
    rw [htri8]; exact hj7.2.2.2
  · have hsum_eq : ∑ i : Fin 7, (Cr.poly.polyAngle ⟨i.val + 1, by omega⟩ - Real.pi) =
        ∑ x ∈ runSet j, (C.poly.polyAngle x - Real.pi) := by
      refine Finset.sum_bij
        (fun (i : Fin 7) _ => (⟨a0 + (i.val + 1), ha0_add (i.val + 1) (by omega)⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro i _
        have := hj7.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro i1 _ i2 _ heq
        have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        have := hj7.1
        exact ⟨⟨x.val - a0 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro i _
        rw [rotateOuterBoundary_polyAngle]
        congr 2; ext; dsimp only
        rw [Nat.mod_eq_of_lt (by have := ha0_add (i.val + 1) (by omega); omega)]; omega
    rw [hsum_eq]; exact hnonconc

/-- **Main Pillar I Theorem (`exists_anchored_strip_7`):**
Every minimal `5/19`-counterexample `M` (after replacing `M` by its horizontal reflection
`M.reflect`) admits a left-anchored nonconcave triangular run of length `7` (`AnchoredStrip7 M.reflect`)! -/
theorem exists_anchored_strip_7 (M : MinimalCounterexample) :
    Nonempty (AnchoredStrip7 M.reflect) := by
  obtain ⟨C₀⟩ := exists_outer_boundary M.X M.nonempty M.hX
    (fun _ hx => M.deg_ge_three hx) M.two_connected
  obtain ⟨C, h10, hdeg8, hdeg_mid, htri, hanch9, hsum_lt⟩ :=
    exists_right_anchored_nonconcave_run_7 M C₀
  -- Reflect `C` across the y-axis (keeping interior on the left!) and rotate so reflected `9` lands at `0`!
  let Cref : OuterBoundary M.reflect.X := reflectOuterBoundary M.hX C
  have hlen_ref : Cref.poly.verts.length = C.poly.verts.length := reflectOuterBoundary_len M.hX C
  set m := C.poly.verts.length
  set krot := m - 10
  let Cfin : OuterBoundary M.reflect.X := rotateOuterBoundary Cref krot
  have hlen_fin : Cfin.poly.verts.length = m := by rw [rotateOuterBoundary_len, hlen_ref]
  have hCfin_v : ∀ r : ℕ, (hr : r < 10) →
      Cfin.poly.v ⟨r, by omega⟩ = reflectX (C.poly.v ⟨9 - r, by omega⟩) := by
    intro r hr
    rw [rotateOuterBoundary_v, reflectOuterBoundary_v]
    congr 2; ext; dsimp only
    rw [hlen_ref, Nat.mod_eq_of_lt (show r + krot < m by omega)]; omega
  have hCfin_deg : ∀ r : ℕ, (hr : r < 10) →
      (unitNbs M.reflect.X (Cfin.poly.v ⟨r, by omega⟩)).card =
        (unitNbs M.X (C.poly.v ⟨9 - r, by omega⟩)).card := by
    intro r hr
    rw [hCfin_v r hr]; change (unitNbs (M.X.image reflectX) _).card = _
    rw [unitNbs_image_reflectX, Finset.card_image_of_injective _ reflectX_inj]
  have hCfin_tri : ∀ r : ℕ, (hr : r < 9) →
      isTriEdge M.reflect.X Cfin ⟨r, by omega⟩ ↔ isTriEdge M.X C ⟨8 - r, by omega⟩ := by
    intro r hr
    rw [isTriEdge_rotate]
    change isTriEdge (M.X.image reflectX) (reflectOuterBoundary M.hX C) _ ↔ _
    rw [isTriEdge_reflect]
    refine iff_of_eq (congrArg (isTriEdge M.X C) (Fin.ext ?_))
    simp only [SimplePoly.prev, hlen_ref]
    rw [Nat.mod_eq_of_lt (show r + krot < m by omega)]
    rw [show m - 1 - (r + krot) + m - 1 = (8 - r) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hCfin_ang : ∀ r : ℕ, (hr : r < 10) →
      Cfin.poly.polyAngle ⟨r, by omega⟩ = C.poly.polyAngle ⟨9 - r, by omega⟩ := by
    intro r hr
    rw [rotateOuterBoundary_polyAngle, reflectOuterBoundary_polyAngle]
    congr 1; ext; dsimp only
    rw [hlen_ref, Nat.mod_eq_of_lt (show r + krot < m by omega)]; omega
  refine ⟨{
    C := Cfin
    hlen := by omega
    deg_p0 := by rw [hCfin_deg 1 (by omega)]; exact hdeg8
    deg_mid := fun i => by
      rw [hCfin_deg (i.val + 2) (by omega)]
      have heq : (⟨9 - (i.val + 2), by omega⟩ : Fin m) = ⟨(6 - i.val) + 1, by omega⟩ := by ext; dsimp only; omega
      rw [heq]; exact hdeg_mid ⟨6 - i.val, by omega⟩
    tri_edges := fun j => by
      rw [hCfin_tri (j.val + 1) (by omega)]
      have heq : (⟨8 - (j.val + 1), by omega⟩ : Fin m) = ⟨7 - j.val, by omega⟩ := by ext; dsimp only; omega
      rw [heq]; exact htri ⟨7 - j.val, by omega⟩
    anchor_pm1 := by
      rw [hCfin_deg 0 (by omega), hCfin_tri 0 (by omega)]
      exact hanch9
    tau_nonneg := fun i => by
      have hge := outer_vertex_angle_ge_deg M.reflect.hX Cfin ⟨i.val + 2, by omega⟩
      have hd4 : (unitNbs M.reflect.X (Cfin.poly.v ⟨i.val + 2, by omega⟩)).card = 4 := by
        rw [hCfin_deg (i.val + 2) (by omega)]
        have heq : (⟨9 - (i.val + 2), by omega⟩ : Fin m) = ⟨(6 - i.val) + 1, by omega⟩ := by ext; dsimp only; omega
        rw [heq]; exact hdeg_mid ⟨6 - i.val, by omega⟩
      rw [hd4] at hge; norm_num at hge; linarith
    tau_sum_lt := by
      have hrew : ∑ i : Fin 7, (Cfin.poly.polyAngle ⟨i.val + 2, by omega⟩ - Real.pi) =
          ∑ j : Fin 7, (C.poly.polyAngle ⟨j.val + 1, by omega⟩ - Real.pi) := by
        refine Finset.sum_bij (fun (i : Fin 7) _ => (⟨6 - i.val, by omega⟩ : Fin 7))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨6 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩) ?_
        intro i _
        rw [hCfin_ang (i.val + 2) (by omega)]
        congr 2; ext; dsimp only; omega
      rw [hrew]; exact hsum_lt
  }⟩

/-- Forward-compatible break-location classification for Sub-Cycles 8B & 8C (Proposition 2.3(3)). -/
inductive BreakLoc
  | none
  | b1
  | b2
  | b3
  | b4
  deriving DecidableEq, Repr

/-- Forward-compatible geometric strip context header shared across Sub-Cycles 8A → 8B → 8C:
packages an `AnchoredStrip7 M` together with the second-layer outward neighbors `r_i, s_i`
(`1 ≤ i ≤ 5`), the unique break location `h : BreakLoc`, and flatness indicator `z : Fin 7 → Bool`. -/
structure StripGeoContext (M : MinimalCounterexample) where
  strip : AnchoredStrip7 M
  rNb : Fin 5 → Plane
  sNb : Fin 5 → Plane
  h : BreakLoc
  z : Fin 7 → Bool
  z_spec : ∀ i : Fin 7, z i = true ↔ strip.tau i = 0

end Erdos1066.Lower5_19.OuterStrip

