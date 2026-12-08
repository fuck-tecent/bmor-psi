import Conjectures.Erdos.P1066.Lower519OuterFace
import Conjectures.Erdos.P1066.Lower519Analytic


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

/-! ## Section 6.1: `alphaPlane`, `MinimalCounterexample`, Lemma 2.1, Cor. 2.2, Lemma A.1 -/

/-- A finite point set `I ⊆ ℝ²` is independent in the unit-distance graph iff no two distinct
points lie at Euclidean distance `1`. -/
def IsIndepPlane (I : Finset Plane) : Prop :=
  (I : Set Plane).Pairwise (fun x y => dist x y ≠ 1)

/-- Maximum cardinality of a unit-distance independent subset of `X : Finset Plane`. -/
noncomputable def alphaPlane (X : Finset Plane) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset Plane, I ⊆ X ∧ IsIndepPlane I ∧ I.card = k}

lemma alphaPlane_set_nonempty (X : Finset Plane) :
    {k : ℕ | ∃ I : Finset Plane, I ⊆ X ∧ IsIndepPlane I ∧ I.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset X, by simp [IsIndepPlane], rfl⟩

lemma alphaPlane_set_bddAbove (X : Finset Plane) :
    BddAbove {k : ℕ | ∃ I : Finset Plane, I ⊆ X ∧ IsIndepPlane I ∧ I.card = k} :=
  ⟨X.card, fun _ ⟨_I, hsub, _, hcard⟩ => hcard ▸ Finset.card_le_card hsub⟩

lemma exists_max_indepPlane (X : Finset Plane) :
    ∃ I : Finset Plane, I ⊆ X ∧ IsIndepPlane I ∧ I.card = alphaPlane X :=
  Nat.sSup_mem (alphaPlane_set_nonempty X) (alphaPlane_set_bddAbove X)

lemma card_le_alphaPlane {X I : Finset Plane} (hsub : I ⊆ X) (hind : IsIndepPlane I) :
    I.card ≤ alphaPlane X :=
  le_csSup (alphaPlane_set_bddAbove X) ⟨I, hsub, hind, rfl⟩

lemma alphaPlane_mono {X Y : Finset Plane} (hsub : X ⊆ Y) : alphaPlane X ≤ alphaPlane Y := by
  obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_max_indepPlane X
  rw [← hIcard]; exact card_le_alphaPlane (hIsub.trans hsub) hIind

/-- Exact equality between `alphaPlane X` and `(UnitDistancePlaneGraph (X : Set Plane)).indepNum`. -/
theorem alphaPlane_eq_indepNum (X : Finset Plane) :
    alphaPlane X = (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_max_indepPlane X
    rw [← hIcard]
    let t : Finset (X : Set Plane) := I.attach.map
      ⟨fun x => ⟨x.1, hIsub x.2⟩, fun a b h => by cases a; cases b; simp_all⟩
    have ht_card : t.card = I.card := by simp [t]
    have ht_indep : (UnitDistancePlaneGraph (X : Set Plane)).IsIndepSet (t : Set (X : Set Plane)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, t, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at ha hb
      obtain ⟨x, hxI, rfl⟩ := ha; obtain ⟨y, hyI, rfl⟩ := hb
      exact hIind hxI hyI (fun h => hab (Subtype.ext h))
    rw [← ht_card]; exact ht_indep.card_le_indepNum
  · refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
    rintro k ⟨s, hs⟩
    let I : Finset Plane := s.image Subtype.val
    have hIsub : I ⊆ X := by
      intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hIcard : I.card = k := by
      rw [Finset.card_image_of_injective s Subtype.val_injective, hs.2]
    have hIind : IsIndepPlane I := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h))
    rw [← hIcard]; exact card_le_alphaPlane hIsub hIind

/-- Reduction from `∀ X, 5 * X.card ≤ 19 * alphaPlane X` to `∀ n, (5 * n + 18) / 19 ≤ g n`. -/
theorem lower_5_19_of_forall_alphaPlane
    (hall : ∀ X : Finset Plane, (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
      5 * X.card ≤ 19 * alphaPlane X) (n : ℕ) :
    (5 * n + 18) / 19 ≤ g n := by
  have hmem : (5 * n + 18) / 19 ∈ {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    intro X hcard hP
    have h5 := hall X hP
    rw [alphaPlane_eq_indepNum, hcard] at h5
    omega
  have hbdd : BddAbove {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    refine ⟨n, fun m hm => ?_⟩
    let f : ℕ ↪ Plane := ⟨fun k => !₂[(k : ℝ), 0], fun a b h => by
      have h0 : (a : ℝ) = (b : ℝ) := by simpa using congrArg (fun p : Plane => p 0) h
      exact Nat.cast_injective h0⟩
    let X₀ : Finset Plane := (Finset.range n).map f
    have hX₀_card : X₀.card = n := by simp [X₀]
    have hX₀_pw : (X₀ : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, X₀, Finset.mem_map, Finset.mem_range] at hx hy
      obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hsq : 1 ≤ dist (f a) (f b) ^ 2 := by
        rw [plane_dist_sq]
        have hsq' : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
            nlinarith
        change 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 + (0 - 0) ^ 2; linarith
      nlinarith [dist_nonneg (x := f a) (y := f b)]
    have hmle := hm X₀ hX₀_card hX₀_pw
    rw [← alphaPlane_eq_indepNum] at hmle
    obtain ⟨I, hIsub, _, hIcard⟩ := exists_max_indepPlane X₀
    have hle : alphaPlane X₀ ≤ n := by rw [← hIcard, ← hX₀_card]; exact Finset.card_le_card hIsub
    exact le_trans hmle hle
  exact le_csSup hbdd hmem

/-- A minimal counterexample to `5 * |X| ≤ 19 * α(G(X))`. -/
structure MinimalCounterexample where
  X : Finset Plane
  hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)
  hcounter : 19 * alphaPlane X < 5 * X.card
  hmin : ∀ Y : Finset Plane, Y.card < X.card →
    (Y : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
    5 * Y.card ≤ 19 * alphaPlane Y

/-- If some penny set violates `5 * |X| ≤ 19 * alphaPlane X`, then a `MinimalCounterexample` exists. -/
theorem exists_minimal_counterexample
    (hfail : ∃ X : Finset Plane, (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) ∧
      19 * alphaPlane X < 5 * X.card) :
    Nonempty MinimalCounterexample := by
  classical
  have hex : ∃ n : ℕ, ∃ X : Finset Plane, X.card = n ∧
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) ∧ 19 * alphaPlane X < 5 * X.card := by
    obtain ⟨X, hX, hc⟩ := hfail; exact ⟨X.card, X, rfl, hX, hc⟩
  obtain ⟨X, hcard, hX, hc⟩ := Nat.find_spec hex
  refine ⟨⟨X, hX, hc, fun Y hYlt hY => ?_⟩⟩
  by_contra hlt; push Not at hlt
  exact Nat.find_min hex (hcard ▸ hYlt) ⟨Y, rfl, hY, hlt⟩

namespace MinimalCounterexample

lemma nonempty (M : MinimalCounterexample) : M.X.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have := M.hcounter; rw [hemp] at this; simp at this

/-- **Lemma 2.1 (Deletion Contradiction):** Every nonempty independent set `T ⊆ M.X` satisfies
`14 * T.card < 5 * (openNbPlane M.X T).card`. -/
theorem hmin_openNb (M : MinimalCounterexample) :
    ∀ T : Finset Plane, T ⊆ M.X → T.Nonempty → IsIndepPlane T →
      14 * T.card < 5 * (openNbPlane M.X T).card := by
  classical
  intro T hTsub hTne hTind
  set N := openNbPlane M.X T
  set D := T ∪ N
  set Y := M.X \ D
  have hNsub : N ⊆ M.X := Finset.filter_subset _ M.X
  have hDsub : D ⊆ M.X := Finset.union_subset hTsub hNsub
  have hTN_disj : Disjoint T N := by
    rw [Finset.disjoint_left]; intro x hx hxN
    exact (Finset.mem_filter.mp hxN).2.1 hx
  have hDcard : D.card = T.card + N.card := Finset.card_union_of_disjoint hTN_disj
  have hYD : Y.card + D.card = M.X.card := Finset.card_sdiff_add_card_eq_card hDsub
  have hYlt : Y.card < M.X.card := by
    have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
    omega
  have hY_pw : (Y : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
    M.hX.mono (fun x hx => (Finset.mem_sdiff.mp hx).1)
  have hY_bound : 5 * Y.card ≤ 19 * alphaPlane Y := M.hmin Y hYlt hY_pw
  obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := exists_max_indepPlane Y
  have hTI'_disj : Disjoint T I' := by
    rw [Finset.disjoint_left]; intro x hxT hxI'
    exact (Finset.mem_sdiff.mp (hI'sub hxI')).2 (Finset.mem_union_left N hxT)
  have hTI'_ind : IsIndepPlane (T ∪ I') := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxT | hxI' <;> rcases Finset.mem_union.mp hy with hyT | hyI'
    · exact hTind hxT hyT hxy
    · intro hd
      have hyY := Finset.mem_sdiff.mp (hI'sub hyI')
      have hy_notT : y ∉ T := fun h => hyY.2 (Finset.mem_union_left N h)
      have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyY.1, hy_notT, x, hxT, hd⟩
      exact hyY.2 (Finset.mem_union_right T hyN)
    · intro hd
      have hxY := Finset.mem_sdiff.mp (hI'sub hxI')
      have hx_notT : x ∉ T := fun h => hxY.2 (Finset.mem_union_left N h)
      have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hxY.1, hx_notT, y, hyT, by rwa [dist_comm]⟩
      exact hxY.2 (Finset.mem_union_right T hxN)
    · exact hI'ind hxI' hyI' hxy
  have halpha_ge : T.card + alphaPlane Y ≤ alphaPlane M.X := by
    have hsub : T ∪ I' ⊆ M.X := Finset.union_subset hTsub (hI'sub.trans Finset.sdiff_subset)
    have hle := card_le_alphaPlane hsub hTI'_ind
    rw [Finset.card_union_of_disjoint hTI'_disj, hI'card] at hle
    exact hle
  by_contra hle; push Not at hle
  have hcontra := lemma_2_1_contradiction (n := M.X.card) (k := T.card) (N := N.card) (α' := alphaPlane Y)
    (by omega) (by rw [show M.X.card - T.card - N.card = Y.card by omega]; exact hY_bound) hle
  have := M.hcounter
  omega

/-- **Corollary 2.2 (Expansion for `1 ≤ |T| ≤ 5`):** `3 * T.card ≤ (openNbPlane M.X T).card`. -/
theorem cor_2_2 (M : MinimalCounterexample) {T : Finset Plane}
    (hTsub : T ⊆ M.X) (h1 : 1 ≤ T.card) (h5 : T.card ≤ 5) (hTind : IsIndepPlane T) :
    3 * T.card ≤ (openNbPlane M.X T).card :=
  corollary_2_2_expansion h1 h5 (M.hmin_openNb T hTsub (Finset.card_pos.mp (by omega)) hTind)

/-- Minimum degree `≥ 3` in every minimal `5/19`-counterexample. -/
theorem deg_ge_three (M : MinimalCounterexample) {x : Plane} (hx : x ∈ M.X) :
    3 ≤ (unitNbs M.X x).card := by
  have h := M.cor_2_2 (T := {x}) (Finset.singleton_subset_iff.mpr hx) (by simp) (by simp)
    (by simp [IsIndepPlane])
  have heq : openNbPlane M.X {x} = unitNbs M.X x := by
    ext y; simp only [openNbPlane, unitNbs, Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hy, _, hd⟩; exact ⟨hy, hd⟩
    · rintro ⟨hy, hd⟩; exact ⟨hy, (dist_ne_zero.mp (by rw [hd]; norm_num)).symm, hd⟩
  rw [heq] at h; simpa using h

/-- Maximum degree `≤ 6` in every penny graph (via `unit_circle_card_le_six`). -/
theorem deg_le_six (M : MinimalCounterexample) {x : Plane} (_hx : x ∈ M.X) :
    (unitNbs M.X x).card ≤ 6 := by
  classical
  let f : Plane → Plane := fun y => y - x
  let S : Finset Plane := (unitNbs M.X x).image f
  have hinj : Set.InjOn f (unitNbs M.X x : Set Plane) := by
    intro a _ b _ heq; exact sub_left_inj.mp heq
  have hScard : S.card = (unitNbs M.X x).card := Finset.card_image_of_injOn hinj
  have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hd : dist x y = 1 := (Finset.mem_filter.mp hy).2
    have hsq := plane_dist_sq y x
    rw [dist_comm, hd] at hsq
    change (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = 1; linarith
  have hSpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) := by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    change 1 ≤ dist (a - x) (b - x)
    have hdeq : dist (a - x) (b - x) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdeq]; exact M.hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [← hScard]; exact unit_circle_card_le_six S hSunit hSpw

/-- **Lemma A.1 (2-Connectivity of a Minimal Counterexample):**
Removing any single vertex `v ∈ M.X` leaves `M.X \ {v}` connected by unit-distance walks. -/
theorem two_connected (M : MinimalCounterexample) :
    ∀ v ∈ M.X, ∀ a ∈ M.X, ∀ b ∈ M.X, a ≠ v → b ≠ v → UnitWalkAvoid M.X v a b := by
  classical
  intro v hv a ha b hb hav hbv
  by_contra hno
  let V' : Finset Plane := M.X.erase v
  let A : Finset Plane := V'.filter (fun z => UnitWalkAvoid M.X v a z)
  let B : Finset Plane := V' \ A
  have haA : a ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, ?_⟩
    exact ⟨[a], rfl, rfl, fun u hu => by
      simp only [List.mem_singleton] at hu; subst hu; exact ⟨ha, hav⟩, List.isChain_singleton a⟩
  have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbv, hb⟩,
    fun h => hno (Finset.mem_filter.mp h).2⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = V' := Finset.union_sdiff_of_subset (Finset.filter_subset _ V')
  have hv_notA : v ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  -- No unit-distance edge crosses between A and B!
  have hno_cross : ∀ x ∈ A, ∀ y ∈ B, dist x y ≠ 1 := by
    intro x hxA y hyB hxy
    have hyV' : y ∈ V' := (Finset.mem_sdiff.mp hyB).1
    have hy_notA : y ∉ A := (Finset.mem_sdiff.mp hyB).2
    apply hy_notA
    refine Finset.mem_filter.mpr ⟨hyV', ?_⟩
    obtain ⟨p, hp_hd, hp_last, hp_val, hp_ch⟩ := (Finset.mem_filter.mp hxA).2
    have hp_ne : p ≠ [] := fun h => by rw [h] at hp_hd; cases hp_hd
    refine ⟨p ++ [y], ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil p hp_ne, hp_hd]
    · simp
    · intro u hu; rcases List.mem_append.mp hu with h1 | h2
      · exact hp_val u h1
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨(Finset.mem_erase.mp hyV').2, (Finset.mem_erase.mp hyV').1⟩
    · have hch_app : (p ++ [y]).IsChain (fun u w => dist u w = 1) := by
        rw [List.isChain_append]
        refine ⟨hp_ch, List.isChain_singleton y, fun u hu w hw => ?_⟩
        rw [hp_last] at hu; simp only [Option.mem_def, Option.some.injEq] at hu
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hw
        rw [← hu, ← hw]; exact hxy
      exact hch_app
  let HA : Finset Plane := insert v A
  let HB : Finset Plane := insert v B
  have hAsub : A ⊆ M.X := fun z hz => (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).2
  have hBsub : B ⊆ M.X := fun z hz => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).2
  have hHAsub : HA ⊆ M.X := Finset.insert_subset hv hAsub
  have hHBsub : HB ⊆ M.X := Finset.insert_subset hv hBsub
  have hcard_V' : A.card + B.card + 1 = M.X.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_erase_of_mem hv]
    have hpos := Finset.card_pos.mpr ⟨v, hv⟩; omega
  have hHAcard : HA.card = A.card + 1 := Finset.card_insert_of_notMem hv_notA
  have hHBcard : HB.card = B.card + 1 := Finset.card_insert_of_notMem hv_notB
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b, hbB⟩
  have hpw : ∀ S ⊆ M.X, (S : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
    fun S hS => M.hX.mono hS
  by_cases hcase : alphaPlane HA ≤ alphaPlane A
  · -- Case 1: α(HA) = α(A); combine max indep of A with max indep of B!
    obtain ⟨IA, hIAsub, hIAind, hIAcard⟩ := exists_max_indepPlane A
    obtain ⟨IB, hIBsub, hIBind, hIBcard⟩ := exists_max_indepPlane B
    have hdisj_I : Disjoint IA IB := Disjoint.mono hIAsub hIBsub hAB_disj
    have hind_U : IsIndepPlane (IA ∪ IB) := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
      · exact hIAind hxA hyA hxy
      · exact hno_cross x (hIAsub hxA) y (hIBsub hyB)
      · intro hd; exact hno_cross y (hIAsub hyA) x (hIBsub hxB) (by rwa [dist_comm])
      · exact hIBind hxB hyB hxy
    have halpha_ge : alphaPlane A + alphaPlane B ≤ alphaPlane M.X := by
      have hle := card_le_alphaPlane (Finset.union_subset (hIAsub.trans hAsub) (hIBsub.trans hBsub)) hind_U
      rwa [Finset.card_union_of_disjoint hdisj_I, hIAcard, hIBcard] at hle
    have h1 := M.hmin HA (by omega) (hpw HA hHAsub)
    have h2 := M.hmin B (by omega) (hpw B hBsub)
    have := M.hcounter
    omega
  · -- Case 2: α(HA) > α(A); every max indep of HA contains v, so IA' \ {v} avoids N(v)!
    push Not at hcase
    obtain ⟨IA', hIA'sub, hIA'ind, hIA'card⟩ := exists_max_indepPlane HA
    have hv_in : v ∈ IA' := by
      by_contra hnot
      have hsubA : IA' ⊆ A := fun z hz => by
        rcases Finset.mem_insert.mp (hIA'sub hz) with rfl | hzA
        · exact (hnot hz).elim
        · exact hzA
      have hle := card_le_alphaPlane hsubA hIA'ind
      omega
    let IA : Finset Plane := IA'.erase v
    have hIAsub : IA ⊆ A := fun z hz => by
      have hne := (Finset.mem_erase.mp hz).1
      rcases Finset.mem_insert.mp (hIA'sub (Finset.mem_erase.mp hz).2) with rfl | hzA
      · exact (hne rfl).elim
      · exact hzA
    have hIAcard : alphaPlane A ≤ IA.card := by
      rw [Finset.card_erase_of_mem hv_in, hIA'card]; omega
    have hIA_no_v : ∀ x ∈ IA, dist x v ≠ 1 := fun x hx =>
      hIA'ind (Finset.mem_erase.mp hx).2 hv_in (Finset.mem_erase.mp hx).1
    have hIAind : IsIndepPlane IA := hIA'ind.mono (Finset.erase_subset v IA')
    obtain ⟨IB', hIB'sub, hIB'ind, hIB'card⟩ := exists_max_indepPlane HB
    have hdisj_I : Disjoint IA IB' := by
      rw [Finset.disjoint_left]; intro x hxA hxB'
      rcases Finset.mem_insert.mp (hIB'sub hxB') with rfl | hxB
      · exact hv_notA (hIAsub hxA)
      · exact Finset.disjoint_left.mp hAB_disj (hIAsub hxA) hxB
    have hind_U : IsIndepPlane (IA ∪ IB') := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
      · exact hIAind hxA hyA hxy
      · rcases Finset.mem_insert.mp (hIB'sub hyB) with rfl | hyB0
        · exact hIA_no_v x hxA
        · exact hno_cross x (hIAsub hxA) y hyB0
      · rcases Finset.mem_insert.mp (hIB'sub hxB) with rfl | hxB0
        · intro hd; exact hIA_no_v y hyA (by rwa [dist_comm])
        · intro hd; exact hno_cross y (hIAsub hyA) x hxB0 (by rwa [dist_comm])
      · exact hIB'ind hxB hyB hxy
    have halpha_ge : alphaPlane A + alphaPlane HB ≤ alphaPlane M.X := by
      have hle := card_le_alphaPlane (Finset.union_subset (hIAsub.trans hAsub) (hIB'sub.trans hHBsub)) hind_U
      rw [Finset.card_union_of_disjoint hdisj_I, hIB'card] at hle
      omega
    have h1 := M.hmin A (by omega) (hpw A hAsub)
    have h2 := M.hmin HB (by omega) (hpw HB hHBsub)
    have := M.hcounter
    omega

end MinimalCounterexample

/-! ## Section 6.2: Reflection, Rotation of `OuterBoundary`, and Lifted Directed Lemma A.2 -/

/-- Horizontal reflection across the y-axis: `(x, y) ↦ (-x, y)`. -/
def reflectX (p : Plane) : Plane := !₂[-(p 0), p 1]

lemma reflectX_invol (p : Plane) : reflectX (reflectX p) = p := by
  ext c; fin_cases c <;> simp [reflectX]

lemma reflectX_inj : Function.Injective reflectX :=
  Function.LeftInverse.injective reflectX_invol

lemma reflectX_dist (p q : Plane) : dist (reflectX p) (reflectX q) = dist p q := by
  have hsq : dist (reflectX p) (reflectX q) ^ 2 = dist p q ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (-(p 0) - -(q 0)) ^ 2 + (p 1 - q 1) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    ring
  nlinarith [dist_nonneg (x := reflectX p) (y := reflectX q), dist_nonneg (x := p) (y := q)]

lemma reflectX_dirVec {p q : Plane} : dirVec (reflectX p) (reflectX q) = reflectX (dirVec p q) := by
  unfold dirVec
  rw [reflectX_dist]
  ext c; fin_cases c
  · simp [reflectX]; ring
  · simp [reflectX]

lemma reflectX_unit {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    (reflectX u) 0 ^ 2 + (reflectX u) 1 ^ 2 = 1 := by
  change (-(u 0)) ^ 2 + u 1 ^ 2 = 1; linarith

lemma reflectX_dot2 (u v : Plane) : dot2 (reflectX u) (reflectX v) = dot2 u v := by
  unfold dot2 reflectX; simp

lemma reflectX_cross2 (u v : Plane) : cross2 (reflectX u) (reflectX v) = -(cross2 u v) := by
  unfold cross2 reflectX; simp; ring

/-- Horizontal reflection swaps the order of arguments in `ccwAngle`! -/
lemma ccwAngle_reflectX {u v : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ccwAngle (reflectX u) (reflectX v) = ccwAngle v u := by
  have hru := reflectX_unit hu
  have hrv := reflectX_unit hv
  have hcos : Real.cos (ccwAngle (reflectX u) (reflectX v)) = Real.cos (ccwAngle v u) := by
    rw [cos_ccwAngle hru hrv, cos_ccwAngle hv hu, reflectX_dot2, dot2_comm]
  have hsin : Real.sin (ccwAngle (reflectX u) (reflectX v)) = Real.sin (ccwAngle v u) := by
    rw [sin_ccwAngle hru hrv, sin_ccwAngle hv hu, reflectX_cross2]
    unfold cross2; ring
  have hb1 := ccwAngle_mem_Ico hru hrv
  have hb2 := ccwAngle_mem_Ico hv hu
  set θ₁ := ccwAngle (reflectX u) (reflectX v)
  set θ₂ := ccwAngle v u
  rcases le_or_gt θ₁ Real.pi with h1 | h1 <;> rcases le_or_gt θ₂ Real.pi with h2 | h2
  · exact Real.injOn_cos ⟨hb1.1, h1⟩ ⟨hb2.1, h2⟩ hcos
  · have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_mem_Icc ⟨hb1.1, h1⟩
    have hs2 : Real.sin θ₂ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₂ - Real.pi) (by linarith) (by linarith [hb2.2])
      rw [Real.sin_sub_pi] at this; linarith
    linarith
  · have hs1 : Real.sin θ₁ < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - Real.pi) (by linarith) (by linarith [hb1.2])
      rw [Real.sin_sub_pi] at this; linarith
    have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_mem_Icc ⟨hb2.1, h2⟩
    linarith
  · have hc_eq : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hcos
    have hinj := Real.injOn_cos ⟨by linarith [hb1.2], by linarith⟩ ⟨by linarith [hb2.2], by linarith⟩ hc_eq
    linarith

lemma reflectX_qInt (u v : Plane) : qInt (reflectX v) (reflectX u) = reflectX (qInt u v) := by
  ext c; fin_cases c
  · change -(v 0) + ((1 / 2) * (-(u 0) - -(v 0)) - Real.sqrt 3 / 2 * (u 1 - v 1)) =
      -(u 0 + ((1 / 2) * (v 0 - u 0) - Real.sqrt 3 / 2 * (v 1 - u 1)))
    ring
  · change v 1 + (Real.sqrt 3 / 2 * (-(u 0) - -(v 0)) + (1 / 2) * (u 1 - v 1)) =
      u 1 + (Real.sqrt 3 / 2 * (v 0 - u 0) + (1 / 2) * (v 1 - u 1))
    ring

lemma reflectX_qExt (u v : Plane) : qExt (reflectX v) (reflectX u) = reflectX (qExt u v) := by
  ext c; fin_cases c
  · change -(v 0) + ((1 / 2) * (-(u 0) - -(v 0)) + Real.sqrt 3 / 2 * (u 1 - v 1)) =
      -(u 0 + ((1 / 2) * (v 0 - u 0) + Real.sqrt 3 / 2 * (v 1 - u 1)))
    ring
  · change v 1 + (-(Real.sqrt 3 / 2) * (-(u 0) - -(v 0)) + (1 / 2) * (u 1 - v 1)) =
      u 1 + (-(Real.sqrt 3 / 2) * (v 0 - u 0) + (1 / 2) * (v 1 - u 1))
    ring

lemma alphaPlane_image_reflectX (X : Finset Plane) :
    alphaPlane (X.image reflectX) = alphaPlane X := by
  classical
  apply le_antisymm
  · obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_max_indepPlane (X.image reflectX)
    let J := I.image reflectX
    have hJsub : J ⊆ X := by
      intro x hx; obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzX, rfl⟩ := Finset.mem_image.mp (hIsub hyI)
      rwa [reflectX_invol]
    have hJind : IsIndepPlane J := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [reflectX_dist]; exact hIind ha hb (fun h => hxy (by rw [h]))
    have hJcard : J.card = I.card := Finset.card_image_of_injective I reflectX_inj
    rw [← hIcard, ← hJcard]; exact card_le_alphaPlane hJsub hJind
  · obtain ⟨I, hIsub, hIind, hIcard⟩ := exists_max_indepPlane X
    let J := I.image reflectX
    have hJsub : J ⊆ X.image reflectX := Finset.image_subset_image hIsub
    have hJind : IsIndepPlane J := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [reflectX_dist]; exact hIind ha hb (fun h => hxy (by rw [h]))
    have hJcard : J.card = I.card := Finset.card_image_of_injective I reflectX_inj
    rw [← hIcard, ← hJcard]; exact card_le_alphaPlane hJsub hJind

/-- Horizontal reflection preserves `MinimalCounterexample`! -/
noncomputable def MinimalCounterexample.reflect (M : MinimalCounterexample) : MinimalCounterexample where
  X := M.X.image reflectX
  hX := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [reflectX_dist]; exact M.hX ha hb (fun h => hxy (by rw [h]))
  hcounter := by
    rw [alphaPlane_image_reflectX, Finset.card_image_of_injective _ reflectX_inj]
    exact M.hcounter
  hmin := by
    intro Y hYlt hY
    rw [Finset.card_image_of_injective _ reflectX_inj] at hYlt
    exact M.hmin Y hYlt hY

lemma unitNbs_image_reflectX (X : Finset Plane) (x : Plane) :
    unitNbs (X.image reflectX) (reflectX x) = (unitNbs X x).image reflectX := by
  classical
  ext y; simp only [unitNbs, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hzX, rfl⟩, hd⟩
    rw [reflectX_dist] at hd; exact ⟨z, ⟨hzX, hd⟩, rfl⟩
  · rintro ⟨z, ⟨hzX, hd⟩, rfl⟩
    exact ⟨⟨z, hzX, rfl⟩, by rw [reflectX_dist]; exact hd⟩

/-- Rotating an `OuterBoundary X` by `k` steps preserves all properties `(O0)–(O3)`. -/
def rotateOuterBoundary {X : Finset Plane} (C : OuterBoundary X) (k : ℕ) : OuterBoundary X where
  poly := rotatePoly C.poly k
  mem_X := fun i => by rw [rotatePoly_v]; exact C.mem_X _
  edge_dist_one := fun i => by
    rw [rotatePoly_v, rotatePoly_v]
    have hlen : (rotatePoly C.poly k).verts.length = C.poly.verts.length := List.length_rotate _ _
    have hm : 3 ≤ C.poly.verts.length := C.poly.len_ge
    have hidx : (⟨(((rotatePoly C.poly k).next i).val + k) % C.poly.verts.length,
        Nat.mod_lt _ (by omega)⟩ : Fin C.poly.verts.length) =
        C.poly.next ⟨(i.val + k) % C.poly.verts.length, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [SimplePoly.next, hlen]
      rw [Nat.add_mod ((i.val + 1) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + k) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hidx]; exact C.edge_dist_one _
  left_true := by rw [rotatePoly_leftSideVal, C.left_true]
  angle_sum := by rw [rotatePoly_angleSum, C.angle_sum]; simp [rotatePoly]
  nb_in_sector := fun i z hz => by
    have hlen : (rotatePoly C.poly k).verts.length = C.poly.verts.length := List.length_rotate _ _
    have hm : 3 ≤ C.poly.verts.length := C.poly.len_ge
    set j : Fin C.poly.verts.length := ⟨(i.val + k) % C.poly.verts.length, Nat.mod_lt _ (by omega)⟩
    have hv : (rotatePoly C.poly k).v i = C.poly.v j := rotatePoly_v C.poly k i
    have hvn : (rotatePoly C.poly k).v ((rotatePoly C.poly k).next i) = C.poly.v (C.poly.next j) := by
      rw [rotatePoly_v]; congr 1; ext; simp only [SimplePoly.next, hlen, j]
      rw [Nat.add_mod ((i.val + 1) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + k) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hang : (rotatePoly C.poly k).polyAngle i = C.poly.polyAngle j := rotatePoly_polyAngle C.poly k i
    rw [hv] at hz; rw [hv, hvn, hang]
    exact C.nb_in_sector j z hz
  qExt_not_mem := fun i => by
    have hlen : (rotatePoly C.poly k).verts.length = C.poly.verts.length := List.length_rotate _ _
    have hm : 3 ≤ C.poly.verts.length := C.poly.len_ge
    set j : Fin C.poly.verts.length := ⟨(i.val + k) % C.poly.verts.length, Nat.mod_lt _ (by omega)⟩
    have hv : (rotatePoly C.poly k).v i = C.poly.v j := rotatePoly_v C.poly k i
    have hvn : (rotatePoly C.poly k).v ((rotatePoly C.poly k).next i) = C.poly.v (C.poly.next j) := by
      rw [rotatePoly_v]; congr 1; ext; simp only [SimplePoly.next, hlen, j]
      rw [Nat.add_mod ((i.val + 1) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i.val + k) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hv, hvn]; exact C.qExt_not_mem j

/-- Horizontal reflection + cyclic reversal of an `OuterBoundary X` produces an `OuterBoundary (X.image reflectX)`
keeping the interior on the left (`leftSideVal = true`) and preserving EVERY interior angle,
vertex degree, and triangular-edge predicate! -/
noncomputable def reflectOuterBoundary {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) : OuterBoundary (X.image reflectX) := by
  classical
  set m := C.poly.verts.length
  have hm3 : 3 ≤ m := C.poly.len_ge
  let l : List Plane := C.poly.verts.reverse.map reflectX
  have hl_len : l.length = m := by simp [l, m]
  have hl_nd : l.Nodup := (List.nodup_reverse.mpr C.poly.nodup).map reflectX_inj
  have hl_mem : ∀ p ∈ l, p ∈ X.image reflectX := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := List.mem_reverse.mp hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq'
    exact Finset.mem_image_of_mem reflectX (C.mem_X j)
  have hl_get : ∀ i : Fin l.length,
      l.get i = reflectX (C.poly.v ⟨m - 1 - i.val, by omega⟩) := by
    intro i
    have hi : i.val < m := by omega
    have h1 : l.get i = l[i.val] := rfl
    rw [h1]; simp only [l, List.getElem_map, List.getElem_reverse]
    rfl
  have hX' : ((X.image reflectX : Finset Plane) : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [reflectX_dist]; exact hX ha hb (fun h => hxy (by rw [h]))
  have hl_edges : ∀ i : Fin l.length,
      dist (l.get i) (l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro i
    have hi : i.val < m := by omega
    rw [hl_get i, hl_get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (by omega)⟩, reflectX_dist, dist_comm]
    set j : Fin m := ⟨m - 1 - (i.val + 1) % m, by omega⟩
    have hj_eq : (⟨m - 1 - (i.val + 1) % l.length, by omega⟩ : Fin m) = j := by
      ext; dsimp only [j]; congr 2
    rw [hj_eq]
    have hj_next : C.poly.next j = ⟨m - 1 - i.val, by omega⟩ := by
      ext; simp only [SimplePoly.next, j]
      by_cases hl : i.val + 1 = m
      · rw [hl, Nat.mod_self, Nat.sub_zero]
        change (m - 1 + 1) % m = m - 1 - i.val
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
        change (m - 1 - (i.val + 1) + 1) % m = m - 1 - i.val
        rw [show m - 1 - (i.val + 1) + 1 = m - 1 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
    rw [← hj_next]; exact C.edge_dist_one j
  let P' : SimplePoly := pennyCycleToPoly hX' l (by omega) hl_nd hl_mem hl_edges
  have hP'_len : P'.verts.length = m := hl_len
  have hP'_v : ∀ i : Fin P'.verts.length,
      P'.v i = reflectX (C.poly.v ⟨m - 1 - i.val, by omega⟩) := hl_get
  have hP'_next : ∀ i : Fin P'.verts.length,
      P'.v (P'.next i) = reflectX (C.poly.v (C.poly.prev ⟨m - 1 - i.val, by omega⟩)) := by
    intro i
    have hi : i.val < m := by omega
    rw [hP'_v (P'.next i)]; congr 2; ext
    simp only [SimplePoly.next, SimplePoly.prev, hP'_len]
    by_cases hl : i.val + 1 = m
    · rw [hl, Nat.mod_self, Nat.sub_zero]
      change m - 1 = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
      change m - 1 - (i.val + 1) = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = (m - 1 - (i.val + 1)) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hP'_prev : ∀ i : Fin P'.verts.length,
      P'.v (P'.prev i) = reflectX (C.poly.v (C.poly.next ⟨m - 1 - i.val, by omega⟩)) := by
    intro i
    have hi : i.val < m := by omega
    rw [hP'_v (P'.prev i)]; congr 2; ext
    simp only [SimplePoly.next, SimplePoly.prev, hP'_len]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_zero]
      change m - 1 - (m - 1) = (m - 1 + 1) % m
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i.val - 1 < m by omega)]
      change m - 1 - (i.val - 1) = (m - 1 - i.val + 1) % m
      rw [show m - 1 - i.val + 1 = m - 1 - (i.val - 1) by omega, Nat.mod_eq_of_lt (by omega)]
  have hP'_ang : ∀ i : Fin P'.verts.length,
      P'.polyAngle i = C.poly.polyAngle ⟨m - 1 - i.val, by omega⟩ := by
    intro i
    have hi : i.val < m := by omega
    set j : Fin m := ⟨m - 1 - i.val, by omega⟩
    simp only [SimplePoly.polyAngle, hP'_v i, hP'_next i, hP'_prev i, reflectX_dirVec]
    exact ccwAngle_reflectX (dirVec_unit (C.poly.v_ne_prev j)) (dirVec_unit (C.poly.v_ne_next j))
  have hP'_sum : angleSum P' = ((P'.verts.length : ℝ) - 2) * Real.pi := by
    rw [hP'_len, ← C.angle_sum]
    unfold angleSum
    refine Finset.sum_bij (fun (i : Fin P'.verts.length) _ => (⟨m - 1 - i.val, by omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun i _ => hP'_ang i)
    · intro i₁ _ i₂ _ heq
      have h1 : i₁.val < m := by omega
      have h2 : i₂.val < m := by omega
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
    · intro j _
      exact ⟨⟨m - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hP'_left : leftSideVal P' = true := by
    rcases polygon_angle_sum_dichotomy P' with ⟨hL, _⟩ | ⟨_, hF⟩
    · exact hL
    · rw [hP'_sum] at hF; linarith [Real.pi_pos]
  refine
    { poly := P'
      mem_X := fun i => hl_mem _ (List.get_mem l i)
      edge_dist_one := hl_edges
      left_true := hP'_left
      angle_sum := hP'_sum
      nb_in_sector := ?_
      qExt_not_mem := ?_ }
  · intro i z' hz'
    have hi : i.val < m := by omega
    set j : Fin m := ⟨m - 1 - i.val, by omega⟩
    rw [hP'_v i, unitNbs_image_reflectX] at hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    rw [hP'_v i, hP'_next i, hP'_ang i, reflectX_dirVec, reflectX_dirVec]
    have hdz : dist (C.poly.v j) z = 1 := (Finset.mem_filter.mp hz).2
    have huz : (dirVec (C.poly.v j) z) 0 ^ 2 + (dirVec (C.poly.v j) z) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num))
    have hup := dirVec_unit (C.poly.v_ne_prev j)
    have hun := dirVec_unit (C.poly.v_ne_next j)
    rw [ccwAngle_reflectX hup huz]
    have hle := C.nb_in_sector j z hz
    have hadd := ccwAngle_add hun huz hup hle
    change ccwAngle (dirVec (C.poly.v j) (C.poly.v (C.poly.next j))) (dirVec (C.poly.v j) z) +
      ccwAngle (dirVec (C.poly.v j) z) (dirVec (C.poly.v j) (C.poly.v (C.poly.prev j))) = C.poly.polyAngle j at hadd
    have hnn := (ccwAngle_mem_Ico hun huz).1
    linarith
  · intro i hq_in
    have hi : i.val < m := by omega
    set j : Fin m := C.poly.prev ⟨m - 1 - i.val, by omega⟩
    have hj_next : C.poly.next j = ⟨m - 1 - i.val, by omega⟩ := C.poly.next_prev _
    rw [hP'_v i, hP'_next i, ← hj_next, reflectX_qExt] at hq_in
    obtain ⟨w, hwX, hweq⟩ := Finset.mem_image.mp hq_in
    rw [C.poly.prev_next] at hweq
    have hq_eq : w = qExt (C.poly.v j) (C.poly.v (C.poly.next j)) := reflectX_inj hweq
    exact C.qExt_not_mem j (hq_eq ▸ hwX)

lemma reflectOuterBoundary_len {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) (C : OuterBoundary X) :
    (reflectOuterBoundary hX C).poly.verts.length = C.poly.verts.length := by
  simp [reflectOuterBoundary, pennyCycleToPoly]

lemma reflectOuterBoundary_v {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) (C : OuterBoundary X)
    (i : Fin (reflectOuterBoundary hX C).poly.verts.length) :
    (reflectOuterBoundary hX C).poly.v i =
      reflectX (C.poly.v ⟨C.poly.verts.length - 1 - i.val, by
        have := reflectOuterBoundary_len hX C; omega⟩) := by
  change (C.poly.verts.reverse.map reflectX)[i.val] = _
  simp only [List.getElem_map, List.getElem_reverse]; rfl

lemma reflectOuterBoundary_polyAngle {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) (C : OuterBoundary X)
    (i : Fin (reflectOuterBoundary hX C).poly.verts.length) :
    (reflectOuterBoundary hX C).poly.polyAngle i =
      C.poly.polyAngle ⟨C.poly.verts.length - 1 - i.val, by
        have := reflectOuterBoundary_len hX C; omega⟩ := by
  have hlen := reflectOuterBoundary_len hX C
  set m := C.poly.verts.length
  have hm3 : 3 ≤ m := C.poly.len_ge
  set j : Fin m := ⟨m - 1 - i.val, by omega⟩
  have hv := reflectOuterBoundary_v hX C i
  have hvn : (reflectOuterBoundary hX C).poly.v ((reflectOuterBoundary hX C).poly.next i) =
      reflectX (C.poly.v (C.poly.prev j)) := by
    rw [reflectOuterBoundary_v]; congr 2; ext
    simp only [SimplePoly.next, SimplePoly.prev, hlen, j]
    by_cases hl : i.val + 1 = m
    · rw [hl, Nat.mod_self, Nat.sub_zero]
      change m - 1 = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
      change m - 1 - (i.val + 1) = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = (m - 1 - (i.val + 1)) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hvp : (reflectOuterBoundary hX C).poly.v ((reflectOuterBoundary hX C).poly.prev i) =
      reflectX (C.poly.v (C.poly.next j)) := by
    rw [reflectOuterBoundary_v]; congr 2; ext
    simp only [SimplePoly.next, SimplePoly.prev, hlen, j]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_zero]
      change m - 1 - (m - 1) = (m - 1 + 1) % m
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]; omega
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i.val - 1 < m by omega)]
      change m - 1 - (i.val - 1) = (m - 1 - i.val + 1) % m
      rw [show m - 1 - i.val + 1 = m - 1 - (i.val - 1) by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [SimplePoly.polyAngle, hv, hvn, hvp, reflectX_dirVec]
  exact ccwAngle_reflectX (dirVec_unit (C.poly.v_ne_prev j)) (dirVec_unit (C.poly.v_ne_next j))

/-- **Arbitrary-Frame Directed Lemma A.2 (Distance-Squared Identity):**
For any directed unit edge `(u, v)` and unit neighbors `x` of `u`, `y` of `v`, letting
`α = ccwAngle (dirVec u v) (dirVec u x)` and `β = ccwAngle (dirVec v y) (dirVec v u)`
(both measured into the left half-plane of `u → v`), we have
`dist x y ^ 2 = (1 - cos β - cos α) ^ 2 + (sin β - sin α) ^ 2`. -/
lemma directed_A_2_dist_sq {u v x y : Plane}
    (huv : dist u v = 1) (hux : dist u x = 1) (hvy : dist v y = 1) :
    let α := ccwAngle (dirVec u v) (dirVec u x)
    let β := ccwAngle (dirVec v y) (dirVec v u)
    dist x y ^ 2 = (1 - Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2 := by
  intro α β
  set e := dirVec u v
  set ux := dirVec u x
  set vy := dirVec v y
  have he : e 0 ^ 2 + e 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [huv]; norm_num))
  have hux_u : ux 0 ^ 2 + ux 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hux]; norm_num))
  have hvy_u : vy 0 ^ 2 + vy 1 ^ 2 = 1 := dirVec_unit (dist_ne_zero.mp (by rw [hvy]; norm_num))
  have hvu_eq : dirVec v u = -e := by rw [dirVec_symm]
  have hvu_u : (dirVec v u) 0 ^ 2 + (dirVec v u) 1 ^ 2 = 1 := by
    rw [hvu_eq]; change (-(e 0)) ^ 2 + (-(e 1)) ^ 2 = 1; linarith
  have hca : Real.cos α = dot2 e ux := cos_ccwAngle he hux_u
  have hsa : Real.sin α = cross2 e ux := sin_ccwAngle he hux_u
  have hcb : Real.cos β = -(dot2 e vy) := by
    rw [cos_ccwAngle hvy_u hvu_u, hvu_eq]
    unfold dot2; simp; ring
  have hsb : Real.sin β = cross2 e vy := by
    rw [sin_ccwAngle hvy_u hvu_u, hvu_eq]
    unfold cross2; simp; ring
  have hvu_sub : v - u = e := (dirVec_of_dist_one huv).symm
  have hxu_sub : x - u = ux := (dirVec_of_dist_one hux).symm
  have hyv_sub : y - v = vy := (dirVec_of_dist_one hvy).symm
  have hxy_sub : y - x = e + vy - ux := by
    have : y - x = (v - u) + (y - v) - (x - u) := by abel
    rw [this, hvu_sub, hxu_sub, hyv_sub]
  have hrot_d : dist (rotBack e (y - x)) 0 = dist x y := by
    have h1 : rotBack e (0 : Plane) = 0 := by ext c; fin_cases c <;> simp [rotBack]
    rw [← h1, rotBack_dist he, dist_zero_right, ← dist_eq_norm, dist_comm]
  have hsq : dist x y ^ 2 = (rotBack e (y - x) 0) ^ 2 + (rotBack e (y - x) 1) ^ 2 := by
    rw [← hrot_d, plane_dist_sq]
    change (rotBack e (y - x) 0 - 0) ^ 2 + (rotBack e (y - x) 1 - 0) ^ 2 = _
    ring
  rw [hsq, hxy_sub]
  have hr0 : rotBack e (e + vy - ux) 0 = 1 - Real.cos β - Real.cos α := by
    rw [hca, hcb]; unfold rotBack dot2; simp; linear_combination he
  have hr1 : rotBack e (e + vy - ux) 1 = Real.sin β - Real.sin α := by
    rw [hsa, hsb]; unfold rotBack cross2; simp; ring
  rw [hr0, hr1]

/-- **Directed Lemma A.2 on `Plane` (Non-Strict):**
For any directed unit edge `(u, v)` and unit neighbors `x` of `u`, `y` of `v` with
`1 ≤ dist x v`, `1 ≤ dist y u`, `1 ≤ dist x y`:
`π ≤ ccwAngle (dirVec u v) (dirVec u x) + ccwAngle (dirVec v y) (dirVec v u)`. -/
theorem directed_lemma_A_2_plane {u v x y : Plane}
    (huv : dist u v = 1) (hux : dist u x = 1) (hvy : dist v y = 1)
    (hxv : 1 ≤ dist x v) (hyu : 1 ≤ dist y u) (hxy : 1 ≤ dist x y) :
    Real.pi ≤ ccwAngle (dirVec u v) (dirVec u x) + ccwAngle (dirVec v y) (dirVec v u) := by
  have hα := (ccwAngle_unit_nb_bounds huv hux (by rwa [dist_comm])).1
  have hβ := (ccwAngle_unit_nb_bounds hvy (by rwa [dist_comm]) hyu).1
  apply lemma_A_2_directed hα hβ
  intro _ _
  rw [← directed_A_2_dist_sq huv hux hvy]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- **Directed Lemma A.2 on `Plane` (Strict):**
If `1 < dist x y` strictly, then
`π < ccwAngle (dirVec u v) (dirVec u x) + ccwAngle (dirVec v y) (dirVec v u)`. -/
theorem directed_lemma_A_2_plane_strict {u v x y : Plane}
    (huv : dist u v = 1) (hux : dist u x = 1) (hvy : dist v y = 1)
    (hxv : 1 ≤ dist x v) (hyu : 1 ≤ dist y u) (hxy : 1 < dist x y) :
    Real.pi < ccwAngle (dirVec u v) (dirVec u x) + ccwAngle (dirVec v y) (dirVec v u) := by
  have hα := (ccwAngle_unit_nb_bounds huv hux (by rwa [dist_comm])).1
  have hβ := (ccwAngle_unit_nb_bounds hvy (by rwa [dist_comm]) hyu).1
  apply lemma_A_2_directed_strict hα hβ
  intro _ _
  rw [← directed_A_2_dist_sq huv hux hvy]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-! ## Section 6.3: Outer-Boundary Curvature & Defect-Curvature Inequality (Lemmas A.3 & A.4) -/

/-- A boundary edge `(C.poly.v i, C.poly.v (C.poly.next i))` is *triangular* iff its unique
interior equilateral apex `qInt` belongs to `X`. -/
def isTriEdge (X : Finset Plane) (C : OuterBoundary X) (i : Fin C.poly.verts.length) : Prop :=
  qInt (C.poly.v i) (C.poly.v (C.poly.next i)) ∈ X

/-- A boundary edge is triangular iff its endpoints share a common unit neighbor in `X`. -/
lemma isTriEdge_iff_exists_common_nb {X : Finset Plane} (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) :
    isTriEdge X C i ↔ ∃ w ∈ X, dist (C.poly.v i) w = 1 ∧ dist (C.poly.v (C.poly.next i)) w = 1 := by
  constructor
  · intro htri
    exact ⟨qInt (C.poly.v i) (C.poly.v (C.poly.next i)), htri, qInt_dists (C.edge_dist_one i)⟩
  · rintro ⟨w, hwX, hdu, hdv⟩
    rcases common_unit_nb_eq_qInt_or_qExt (C.edge_dist_one i) hdu hdv with rfl | rfl
    · exact hwX
    · exact (C.qExt_not_mem i hwX).elim

lemma isTriEdge_reflect {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin (reflectOuterBoundary hX C).poly.verts.length) :
    isTriEdge (X.image reflectX) (reflectOuterBoundary hX C) i ↔
      isTriEdge X C (C.poly.prev ⟨C.poly.verts.length - 1 - i.val, by
        have := reflectOuterBoundary_len hX C; omega⟩) := by
  have hlen := reflectOuterBoundary_len hX C
  set m := C.poly.verts.length
  have hm3 : 3 ≤ m := C.poly.len_ge
  set k : Fin m := ⟨m - 1 - i.val, by omega⟩
  set j : Fin m := C.poly.prev k
  have hj_next : C.poly.next j = k := C.poly.next_prev k
  have hv : (reflectOuterBoundary hX C).poly.v i = reflectX (C.poly.v (C.poly.next j)) := by
    rw [reflectOuterBoundary_v, hj_next]
  have hvn : (reflectOuterBoundary hX C).poly.v ((reflectOuterBoundary hX C).poly.next i) =
      reflectX (C.poly.v j) := by
    rw [reflectOuterBoundary_v]; congr 2; ext
    simp only [SimplePoly.next, SimplePoly.prev, hlen, j, k]
    by_cases hl : i.val + 1 = m
    · rw [hl, Nat.mod_self, Nat.sub_zero]
      change m - 1 = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
      change m - 1 - (i.val + 1) = (m - 1 - i.val + m - 1) % m
      rw [show m - 1 - i.val + m - 1 = (m - 1 - (i.val + 1)) + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold isTriEdge
  rw [hv, hvn, reflectX_qInt]
  constructor
  · intro h; obtain ⟨w, hwX, hweq⟩ := Finset.mem_image.mp h
    rwa [← reflectX_inj hweq]
  · intro h; exact Finset.mem_image_of_mem reflectX h

/-- Helper: first CCW interior neighbor of `C.poly.v i` after `C.poly.v (C.poly.next i)`. -/
noncomputable def firstOutNb (X : Finset Plane) (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) : Plane :=
  let S := ((unitNbs X (C.poly.v i)).erase (C.poly.v (C.poly.next i))).erase (C.poly.v (C.poly.prev i))
  if h : S.Nonempty then
    Classical.choose (Finset.exists_min_image S
      (fun z => ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) z)) h)
  else C.poly.v (C.poly.prev i)

/-- Helper: last CCW interior neighbor of `C.poly.v i` before `C.poly.v (C.poly.prev i)`
(equivalently, minimizing CW angle from `C.poly.v (C.poly.prev i)`). -/
noncomputable def firstInNb (X : Finset Plane) (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) : Plane :=
  let S := ((unitNbs X (C.poly.v i)).erase (C.poly.v (C.poly.next i))).erase (C.poly.v (C.poly.prev i))
  if h : S.Nonempty then
    Classical.choose (Finset.exists_min_image S
      (fun z => ccwAngle (dirVec (C.poly.v i) z) (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i)))) h)
  else C.poly.v (C.poly.next i)

/-- First CCW interior gap next to the outgoing boundary edge `(i, next i)`. -/
noncomputable def alphaOut (X : Finset Plane) (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) : ℝ :=
  ccwAngle (dirVec (C.poly.v i) (C.poly.v (C.poly.next i))) (dirVec (C.poly.v i) (firstOutNb X C i))

/-- Last CCW interior gap next to the incoming boundary edge `(prev i, i)`. -/
noncomputable def betaIn (X : Finset Plane) (C : OuterBoundary X)
    (i : Fin C.poly.verts.length) : ℝ :=
  ccwAngle (dirVec (C.poly.v i) (firstInNb X C i)) (dirVec (C.poly.v i) (C.poly.v (C.poly.prev i)))

/-- Uniform gap-excess vertex lower bound valid for EVERY outer-boundary vertex `i` with `deg ≥ 3`:
`(deg_i - 1) * (π/3) + (alphaOut i - π/3) + (betaIn i - π/3) ≤ C.poly.polyAngle i`,
with `alphaOut i ≥ π/3` and `betaIn i ≥ π/3`. -/
lemma outer_vertex_angle_with_flank_excess {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X) (i : Fin C.poly.verts.length)
    (hdeg3 : 3 ≤ (unitNbs X (C.poly.v i)).card) :
    let v := C.poly.v i
    firstOutNb X C i ∈ unitNbs X v ∧ firstOutNb X C i ≠ C.poly.v (C.poly.next i) ∧
    firstInNb X C i ∈ unitNbs X v ∧ firstInNb X C i ≠ C.poly.v (C.poly.prev i) ∧
    Real.pi / 3 ≤ alphaOut X C i ∧ Real.pi / 3 ≤ betaIn X C i ∧
    (((unitNbs X v).card - 1 : ℕ) : ℝ) * (Real.pi / 3) +
      (alphaOut X C i - Real.pi / 3) + (betaIn X C i - Real.pi / 3) ≤ C.poly.polyAngle i := by
  classical
  set v := C.poly.v i
  set vn := C.poly.v (C.poly.next i)
  set vp := C.poly.v (C.poly.prev i)
  have hvn_nb : vn ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, C.edge_dist_one i⟩
  have hvp_nb : vp ∈ unitNbs X v := Finset.mem_filter.mpr ⟨C.mem_X _, by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev, dist_comm] at this⟩
  have hvn_ne_vp : vn ≠ vp := fun h => (C.poly.prev_ne_next i) (C.poly.v_inj h).symm
  set M : Finset Plane := ((unitNbs X v).erase vn).erase vp
  have hM_card : M.card = (unitNbs X v).card - 2 := by
    have hvp_in : vp ∈ (unitNbs X v).erase vn := Finset.mem_erase.mpr ⟨hvn_ne_vp.symm, hvp_nb⟩
    rw [Finset.card_erase_of_mem hvp_in, Finset.card_erase_of_mem hvn_nb]; omega
  have hM_ne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hout_spec : firstOutNb X C i ∈ M ∧ ∀ z ∈ M,
      alphaOut X C i ≤ ccwAngle (dirVec v vn) (dirVec v z) := by
    have h1 : firstOutNb X C i = Classical.choose (Finset.exists_min_image M
        (fun z => ccwAngle (dirVec v vn) (dirVec v z)) hM_ne) := by
      unfold firstOutNb; exact dite_eq_left hM_ne
    have hsp := Classical.choose_spec (Finset.exists_min_image M
      (fun z => ccwAngle (dirVec v vn) (dirVec v z)) hM_ne)
    exact ⟨h1 ▸ hsp.1, fun z hz => by unfold alphaOut; rw [h1]; exact hsp.2 z hz⟩
  have hin_spec : firstInNb X C i ∈ M ∧ ∀ z ∈ M,
      betaIn X C i ≤ ccwAngle (dirVec v z) (dirVec v vp) := by
    have h1 : firstInNb X C i = Classical.choose (Finset.exists_min_image M
        (fun z => ccwAngle (dirVec v z) (dirVec v vp)) hM_ne) := by
      unfold firstInNb; exact dite_eq_left hM_ne
    have hsp := Classical.choose_spec (Finset.exists_min_image M
      (fun z => ccwAngle (dirVec v z) (dirVec v vp)) hM_ne)
    exact ⟨h1 ▸ hsp.1, fun z hz => by unfold betaIn; rw [h1]; exact hsp.2 z hz⟩
  have hout_mem := Finset.mem_erase.mp (Finset.mem_erase.mp hout_spec.1).2
  have hin_mem := Finset.mem_erase.mp hin_spec.1
  have hin_nb : firstInNb X C i ∈ unitNbs X v := (Finset.mem_erase.mp hin_mem.2).2
  have hdn : dist v vn = 1 := C.edge_dist_one i
  have hdp : dist v vp = 1 := by
    have := C.edge_dist_one (C.poly.prev i); rwa [C.poly.next_prev, dist_comm] at this
  have hα_ge : Real.pi / 3 ≤ alphaOut X C i := by
    have hdo := (Finset.mem_filter.mp hout_mem.2).2
    exact (ccwAngle_unit_nb_bounds hdn hdo (hX (C.mem_X _) (Finset.mem_filter.mp hout_mem.2).1 hout_mem.1.symm)).1
  have hβ_ge : Real.pi / 3 ≤ betaIn X C i := by
    have hdi := (Finset.mem_filter.mp hin_nb).2
    exact (ccwAngle_unit_nb_bounds hdi hdp (hX (Finset.mem_filter.mp hin_nb).1 (C.mem_X _) hin_mem.1)).1
  -- Apply `unit_circle_arc_packing` to `M` inside `[alphaOut, polyAngle - betaIn]`!
  set e₀ := dirVec v vn
  have he₀ : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := dirVec_unit (C.poly.v_ne_next i)
  let f : Plane → Plane := fun z => rotBack e₀ (dirVec v z)
  let S : Finset Plane := M.image f
  have hM_sub : M ⊆ unitNbs X v := fun z hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hinj : Set.InjOn f (M : Set Plane) := by
    intro a ha b hb heq
    have hda : dist v a = 1 := (Finset.mem_filter.mp (hM_sub ha)).2
    have hdb : dist v b = 1 := (Finset.mem_filter.mp (hM_sub hb)).2
    have hd0 : dist (dirVec v a) (dirVec v b) = 0 := by
      rw [← rotBack_dist he₀]; change dist (f a) (f b) = 0; rw [heq, dist_self]
    have hdir := dist_eq_zero.mp hd0
    rw [dirVec_of_dist_one hda, dirVec_of_dist_one hdb] at hdir
    ext c; have := congrArg (fun p : Plane => p c) hdir; simp at this; linarith
  have hScard : S.card = M.card := Finset.card_image_of_injOn hinj
  have hSunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1 := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz := (Finset.mem_filter.mp (hM_sub hz)).2
    exact rotBack_unit he₀ (dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num)))
  have hSpw : (S : Set Plane).Pairwise (fun u w => 1 ≤ dist u w) := by
    intro u hu w hw huw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    have hab : a ≠ b := fun h => huw (by rw [h])
    have hda := (Finset.mem_filter.mp (hM_sub ha)).2
    have hdb := (Finset.mem_filter.mp (hM_sub hb)).2
    change 1 ≤ dist (rotBack e₀ (dirVec v a)) (rotBack e₀ (dirVec v b))
    rw [rotBack_dist he₀, dirVec_of_dist_one hda, dirVec_of_dist_one hdb]
    have : dist (a - v) (b - v) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [this]; exact hX (Finset.mem_filter.mp (hM_sub ha)).1 (Finset.mem_filter.mp (hM_sub hb)).1 hab
  have hSarc : ∀ u ∈ S, alphaOut X C i ≤ unitAngle u ∧ unitAngle u ≤ C.poly.polyAngle i - betaIn X C i := by
    intro u hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hdz := (Finset.mem_filter.mp (hM_sub hz)).2
    have huz : (dirVec v z) 0 ^ 2 + (dirVec v z) 1 ^ 2 = 1 :=
      dirVec_unit (dist_ne_zero.mp (by rw [hdz]; norm_num))
    change alphaOut X C i ≤ unitAngle (rotBack e₀ (dirVec v z)) ∧
      unitAngle (rotBack e₀ (dirVec v z)) ≤ C.poly.polyAngle i - betaIn X C i
    rw [unitAngle_rotBack he₀ huz]
    refine ⟨hout_spec.2 z hz, ?_⟩
    have hle := C.nb_in_sector i z (hM_sub hz)
    have hadd := ccwAngle_add he₀ huz (dirVec_unit (C.poly.v_ne_prev i)) hle
    have hble := hin_spec.2 z hz
    change ccwAngle e₀ (dirVec v z) + ccwAngle (dirVec v z) (dirVec v vp) = C.poly.polyAngle i at hadd
    linarith
  have hpack := unit_circle_arc_packing S (hM_ne.image f) hSunit hSpw hSarc
  rw [hScard, hM_card] at hpack
  have hcast : (((unitNbs X v).card - 2 - 1 : ℕ) : ℝ) + 2 = (((unitNbs X v).card - 1 : ℕ) : ℝ) := by
    have h1 : ((unitNbs X v).card - 2 - 1) + 2 = (unitNbs X v).card - 1 := by omega
    exact_mod_cast h1
  have hmul : (((unitNbs X v).card - 1 : ℕ) : ℝ) * (Real.pi / 3) =
      (((unitNbs X v).card - 2 - 1 : ℕ) : ℝ) * (Real.pi / 3) + 2 * (Real.pi / 3) := by
    rw [← hcast]; ring
  refine ⟨hout_mem.2, hout_mem.1, hin_nb, hin_mem.1, hα_ge, hβ_ge, ?_⟩
  linarith

open Classical in
/-- **Lemma A.4 (Outer-Boundary Defect-Curvature Inequality):**
Let `C : OuterBoundary X` on a penny set `X` with `3 ≤ deg ≤ 6` for every boundary vertex.
Let `d_j` be the number of boundary vertices of degree `j`, `b` the number of nontriangular
boundary edges, and `R` any finite family of pairwise vertex-disjoint concave triangular runs
(each `S ∈ R` consists of degree-4 vertices with both incident boundary edges triangular and
`∑ i ∈ S, (C.poly.polyAngle i - π) ≥ π / 3`). Then
`d_5 + 2 * d_6 + b + R.card + 6 ≤ d_3`. -/
theorem outer_defect_curvature {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X)
    (hdeg3 : ∀ i : Fin C.poly.verts.length, 3 ≤ (unitNbs X (C.poly.v i)).card)
    (hdeg6 : ∀ i : Fin C.poly.verts.length, (unitNbs X (C.poly.v i)).card ≤ 6)
    (R : Finset (Finset (Fin C.poly.verts.length)))
    (hR_disj : (R : Set (Finset (Fin C.poly.verts.length))).PairwiseDisjoint id)
    (hR_deg4 : ∀ S ∈ R, ∀ i ∈ S, (unitNbs X (C.poly.v i)).card = 4 ∧
      isTriEdge X C i ∧ isTriEdge X C (C.poly.prev i))
    (hR_conc : ∀ S ∈ R, Real.pi / 3 ≤ ∑ i ∈ S, (C.poly.polyAngle i - Real.pi)) :
    let d := fun k => (Finset.univ.filter (fun i : Fin C.poly.verts.length =>
      (unitNbs X (C.poly.v i)).card = k)).card
    let b := (Finset.univ.filter (fun i : Fin C.poly.verts.length => ¬ isTriEdge X C i)).card
    d 5 + 2 * d 6 + b + R.card + 6 ≤ d 3 := by
  let U : Finset (Fin C.poly.verts.length) := R.biUnion id
  -- Per-vertex excess credit: inside U use `polyAngle i - π`; outside U use `(α_out - π/3) + (β_in - π/3)`.
  let cred : Fin C.poly.verts.length → ℝ := fun i =>
    if i ∈ U then C.poly.polyAngle i - Real.pi
    else (alphaOut X C i - Real.pi / 3) + (betaIn X C i - Real.pi / 3)
  have hvert : ∀ i : Fin C.poly.verts.length,
      (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ) * (Real.pi / 3) + cred i ≤ C.poly.polyAngle i := by
    intro i
    dsimp only [cred]
    split_ifs with hiU
    · obtain ⟨S, hSR, hiS⟩ := Finset.mem_biUnion.mp hiU
      have hd4 := (hR_deg4 S hSR i hiS).1
      rw [hd4]; norm_num; linarith
    · linarith [(outer_vertex_angle_with_flank_excess hX C i (hdeg3 i)).2.2.2.2.2.2]
  -- Sum of `cred` over `U` is `≥ R.card * (π / 3)`:
  have hsum_U : (R.card : ℝ) * (Real.pi / 3) ≤ ∑ i ∈ U, cred i := by
    have hrew : ∑ i ∈ U, cred i = ∑ S ∈ R, ∑ i ∈ S, (C.poly.polyAngle i - Real.pi) := by
      rw [Finset.sum_biUnion hR_disj]
      refine Finset.sum_congr rfl fun S hSR => Finset.sum_congr rfl fun i hiS => ?_
      dsimp only [cred]; rw [ite_eq_left (Finset.mem_biUnion.mpr ⟨S, hSR, hiS⟩)]
    rw [hrew]
    calc (R.card : ℝ) * (Real.pi / 3)
        = ∑ _S ∈ R, (Real.pi / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ R, ∑ i ∈ S, (C.poly.polyAngle i - Real.pi) := Finset.sum_le_sum hR_conc
  -- Sum of `cred` over `Uᶜ` is `≥ b * (π / 3)`:
  let Bset : Finset (Fin C.poly.verts.length) :=
    Finset.univ.filter (fun i : Fin C.poly.verts.length => ¬ isTriEdge X C i)
  have hsum_Uc : (Bset.card : ℝ) * (Real.pi / 3) ≤ ∑ i ∈ Uᶜ, cred i := by
    have hsplit : ∑ i ∈ Uᶜ, cred i =
        (∑ i ∈ Uᶜ, (alphaOut X C i - Real.pi / 3)) + (∑ i ∈ Uᶜ, (betaIn X C i - Real.pi / 3)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : i ∉ U := Finset.mem_compl.mp hi
      dsimp only [cred]; rw [ite_eq_right hnot]
    rw [hsplit]
    have hB_sub_Uc : Bset ⊆ Uᶜ := by
      intro i hiB; rw [Finset.mem_compl]; intro hiU
      obtain ⟨S, hSR, hiS⟩ := Finset.mem_biUnion.mp hiU
      exact (Finset.mem_filter.mp hiB).2 (hR_deg4 S hSR i hiS).2.1
    have hBnext_sub_Uc : Bset.image C.poly.next ⊆ Uᶜ := by
      intro j hj; obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_compl]; intro hiU
      obtain ⟨S, hSR, hiS⟩ := Finset.mem_biUnion.mp hiU
      have htri := (hR_deg4 S hSR (C.poly.next i) hiS).2.2
      rw [C.poly.prev_next] at htri
      exact (Finset.mem_filter.mp hiB).2 htri
    have hα_nn : ∀ i : Fin C.poly.verts.length, 0 ≤ alphaOut X C i - Real.pi / 3 := fun i => by
      linarith [(outer_vertex_angle_with_flank_excess hX C i (hdeg3 i)).2.2.2.2.1]
    have hβ_nn : ∀ i : Fin C.poly.verts.length, 0 ≤ betaIn X C i - Real.pi / 3 := fun i => by
      linarith [(outer_vertex_angle_with_flank_excess hX C i (hdeg3 i)).2.2.2.2.2.1]
    have h1 : ∑ i ∈ Bset, (alphaOut X C i - Real.pi / 3) ≤ ∑ i ∈ Uᶜ, (alphaOut X C i - Real.pi / 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub_Uc (fun i _ _ => hα_nn i)
    have h2 : ∑ i ∈ Bset, (betaIn X C (C.poly.next i) - Real.pi / 3) ≤
        ∑ i ∈ Uᶜ, (betaIn X C i - Real.pi / 3) := by
      have hinj_n : ∀ a ∈ Bset, ∀ b ∈ Bset, C.poly.next a = C.poly.next b → a = b := fun a _ b _ h => by
        have := congrArg C.poly.prev h; rwa [C.poly.prev_next, C.poly.prev_next] at this
      have himg : ∑ j ∈ Bset.image C.poly.next, (betaIn X C j - Real.pi / 3) =
          ∑ i ∈ Bset, (betaIn X C (C.poly.next i) - Real.pi / 3) :=
        Finset.sum_image hinj_n
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hBnext_sub_Uc (fun i _ _ => hβ_nn i)
    have hpair : (Bset.card : ℝ) * (Real.pi / 3) ≤
        ∑ i ∈ Bset, ((alphaOut X C i - Real.pi / 3) + (betaIn X C (C.poly.next i) - Real.pi / 3)) := by
      calc (Bset.card : ℝ) * (Real.pi / 3)
          = ∑ _i ∈ Bset, (Real.pi / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Bset, ((alphaOut X C i - Real.pi / 3) + (betaIn X C (C.poly.next i) - Real.pi / 3)) := by
          refine Finset.sum_le_sum fun i hiB => ?_
          have hnot_tri : ¬ isTriEdge X C i := (Finset.mem_filter.mp hiB).2
          have hsp_u := outer_vertex_angle_with_flank_excess hX C i (hdeg3 i)
          have hsp_v := outer_vertex_angle_with_flank_excess hX C (C.poly.next i) (hdeg3 (C.poly.next i))
          set u := C.poly.v i
          set v := C.poly.v (C.poly.next i)
          set x := firstOutNb X C i
          set y := firstInNb X C (C.poly.next i)
          have huv : dist u v = 1 := C.edge_dist_one i
          have hux : dist u x = 1 := (Finset.mem_filter.mp hsp_u.1).2
          have hvy : dist v y = 1 := (Finset.mem_filter.mp hsp_v.2.2.1).2
          have hxX : x ∈ X := (Finset.mem_filter.mp hsp_u.1).1
          have hyX : y ∈ X := (Finset.mem_filter.mp hsp_v.2.2.1).1
          have hxv_ne : x ≠ v := hsp_u.2.1
          have hyu_ne : y ≠ u := by
            have := hsp_v.2.2.2.1; rwa [C.poly.prev_next] at this
          have hxy_ne : x ≠ y := by
            intro hxy; rw [← hxy] at hvy
            exact hnot_tri ((isTriEdge_iff_exists_common_nb C i).mpr ⟨x, hxX, hux, hvy⟩)
          have hA2 := directed_lemma_A_2_plane huv hux hvy
            (hX hxX (C.mem_X _) hxv_ne) (hX hyX (C.mem_X _) hyu_ne) (hX hxX hyX hxy_ne)
          have hβ_eq : betaIn X C (C.poly.next i) = ccwAngle (dirVec v y) (dirVec v u) := by
            unfold betaIn; rw [C.poly.prev_next]
          change Real.pi / 3 ≤ (ccwAngle (dirVec u v) (dirVec u x) - Real.pi / 3) +
            (betaIn X C (C.poly.next i) - Real.pi / 3)
          rw [hβ_eq]; linarith
    rw [Finset.sum_add_distrib] at hpair
    linarith
  -- Combine over `U ∪ Uᶜ = univ` and cancel `π / 3 > 0`:
  have hsum_all : (∑ i : Fin C.poly.verts.length, (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ)) * (Real.pi / 3) +
      ((Bset.card : ℝ) + (R.card : ℝ)) * (Real.pi / 3) ≤ ((C.poly.verts.length : ℝ) - 2) * Real.pi := by
    rw [← C.angle_sum, Finset.sum_mul]
    have hsplit_cred : ∑ i : Fin C.poly.verts.length, cred i = (∑ i ∈ U, cred i) + ∑ i ∈ Uᶜ, cred i :=
      (Finset.sum_add_sum_compl U cred).symm
    have hsum_v : (∑ i : Fin C.poly.verts.length, (((unitNbs X (C.poly.v i)).card - 1 : ℕ) : ℝ) * (Real.pi / 3)) +
        ∑ i : Fin C.poly.verts.length, cred i ≤ angleSum C.poly := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => hvert i
    linarith
  have hpi3 : (0 : ℝ) < Real.pi / 3 := by positivity
  have hsum_nat_real : ((∑ i : Fin C.poly.verts.length, ((unitNbs X (C.poly.v i)).card - 1)) +
      Bset.card + R.card + 6 : ℝ) ≤ (3 * C.poly.verts.length : ℕ) := by
    have hmul : (((∑ i : Fin C.poly.verts.length, ((unitNbs X (C.poly.v i)).card - 1)) +
        Bset.card + R.card + 6 : ℕ) : ℝ) * (Real.pi / 3) ≤
        ((3 * C.poly.verts.length : ℕ) : ℝ) * (Real.pi / 3) := by
      push_cast; linarith
    have := le_of_mul_le_mul_right hmul hpi3
    push_cast at this ⊢; linarith
  have hsum_nat : (∑ i : Fin C.poly.verts.length, ((unitNbs X (C.poly.v i)).card - 1)) +
      Bset.card + R.card + 6 ≤ 3 * C.poly.verts.length := by
    exact_mod_cast hsum_nat_real
  -- Express `m` and `∑ (deg i - 1)` in terms of `d 3, d 4, d 5, d 6`:
  dsimp only
  let d := fun k => (Finset.univ.filter (fun i : Fin C.poly.verts.length =>
    (unitNbs X (C.poly.v i)).card = k)).card
  have hpart_m : d 3 + d 4 + d 5 + d 6 = C.poly.verts.length := by
    have h1 : ∀ i : Fin C.poly.verts.length, (if (unitNbs X (C.poly.v i)).card = 3 then 1 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 4 then 1 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 5 then 1 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 6 then 1 else 0) = 1 := by
      intro i; have h3 := hdeg3 i; have h6 := hdeg6 i
      rcases (show (unitNbs X (C.poly.v i)).card = 3 ∨ (unitNbs X (C.poly.v i)).card = 4 ∨
        (unitNbs X (C.poly.v i)).card = 5 ∨ (unitNbs X (C.poly.v i)).card = 6 by omega) with h | h | h | h <;>
        simp [h]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => h1 i)
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hpart_deg : ∑ i : Fin C.poly.verts.length, ((unitNbs X (C.poly.v i)).card - 1) =
      2 * d 3 + 3 * d 4 + 4 * d 5 + 5 * d 6 := by
    have h1 : ∀ i : Fin C.poly.verts.length, (unitNbs X (C.poly.v i)).card - 1 =
        (if (unitNbs X (C.poly.v i)).card = 3 then 2 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 4 then 3 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 5 then 4 else 0) +
        (if (unitNbs X (C.poly.v i)).card = 6 then 5 else 0) := by
      intro i; have h3 := hdeg3 i; have h6 := hdeg6 i
      rcases (show (unitNbs X (C.poly.v i)).card = 3 ∨ (unitNbs X (C.poly.v i)).card = 4 ∨
        (unitNbs X (C.poly.v i)).card = 5 ∨ (unitNbs X (C.poly.v i)).card = 6 by omega) with h | h | h | h <;>
        simp [h]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => h1 i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul] at hsum
    rw [hsum]; dsimp only [d]; ring
  rw [hpart_deg] at hsum_nat
  change d 5 + 2 * d 6 + Bset.card + R.card + 6 ≤ d 3
  omega

open Classical in
/-- **Lemma A.3 on `OuterBoundary X`:** Taking `R = ∅` in Lemma A.4 yields `6 ≤ d_3`! -/
theorem outer_deg3_ge_six {X : Finset Plane}
    (hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y))
    (C : OuterBoundary X)
    (hdeg3 : ∀ i : Fin C.poly.verts.length, 3 ≤ (unitNbs X (C.poly.v i)).card)
    (hdeg6 : ∀ i : Fin C.poly.verts.length, (unitNbs X (C.poly.v i)).card ≤ 6) :
    6 ≤ (Finset.univ.filter (fun i : Fin C.poly.verts.length =>
      (unitNbs X (C.poly.v i)).card = 3)).card := by
  have h := outer_defect_curvature hX C hdeg3 hdeg6 ∅ (by simp) (by simp) (by simp)
  dsimp only at h; omega

/-! ## Section 6.4: Interval Defect Forcing (Lemma A.5) & Short-Interval Exclusion -/

lemma rotateOuterBoundary_len {X : Finset Plane} (C : OuterBoundary X) (k : ℕ) :
    (rotateOuterBoundary C k).poly.verts.length = C.poly.verts.length :=
  List.length_rotate C.poly.verts k

lemma rotateOuterBoundary_v {X : Finset Plane} (C : OuterBoundary X) (k : ℕ)
    (i : Fin (rotateOuterBoundary C k).poly.verts.length) :
    (rotateOuterBoundary C k).poly.v i =
      C.poly.v ⟨(i.val + k) % C.poly.verts.length,
        Nat.mod_lt _ (by have := C.poly.len_ge; omega)⟩ :=
  rotatePoly_v C.poly k i

lemma rotateOuterBoundary_polyAngle {X : Finset Plane} (C : OuterBoundary X) (k : ℕ)
    (i : Fin (rotateOuterBoundary C k).poly.verts.length) :
    (rotateOuterBoundary C k).poly.polyAngle i =
      C.poly.polyAngle ⟨(i.val + k) % C.poly.verts.length,
        Nat.mod_lt _ (by have := C.poly.len_ge; omega)⟩ :=
  rotatePoly_polyAngle C.poly k i

lemma isTriEdge_rotate {X : Finset Plane} (C : OuterBoundary X) (k : ℕ)
    (i : Fin (rotateOuterBoundary C k).poly.verts.length) :
    isTriEdge X (rotateOuterBoundary C k) i ↔
      isTriEdge X C ⟨(i.val + k) % C.poly.verts.length,
        Nat.mod_lt _ (by have := C.poly.len_ge; omega)⟩ := by
  have hlen := rotateOuterBoundary_len C k
  have hm := C.poly.len_ge
  set j : Fin C.poly.verts.length := ⟨(i.val + k) % C.poly.verts.length, Nat.mod_lt _ (by omega)⟩
  have hv : (rotateOuterBoundary C k).poly.v i = C.poly.v j := rotateOuterBoundary_v C k i
  have hvn : (rotateOuterBoundary C k).poly.v ((rotateOuterBoundary C k).poly.next i) =
      C.poly.v (C.poly.next j) := by
    rw [rotateOuterBoundary_v]; congr 1; ext; simp only [SimplePoly.next, hlen, j]
    rw [Nat.add_mod ((i.val + 1) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i.val + k) % C.poly.verts.length), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  unfold isTriEdge; rw [hv, hvn]

/-- Finite-union cardinality bound with consecutive pairwise overlaps (no disjointness needed!). -/
lemma card_biUnion_add_overlaps {α : Type*} [DecidableEq α]
    (f : ℕ → Finset α) (shared : ℕ → Finset α) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i < k - 1, shared i ⊆ f i ∩ f (i + 1)) →
      ((Finset.range k).biUnion f).card + ∑ i ∈ Finset.range (k - 1), (shared i).card ≤
        ∑ i ∈ Finset.range k, (f i).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hsub
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1 (fun i hi => hsub i (by omega))
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hsub_last : shared (k - 1) ⊆ f k ∩ ((Finset.range k).biUnion f) := by
        intro x hx
        have hmem := hsub (k - 1) (by omega) hx
        rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩
        rw [show k - 1 + 1 = k by omega] at h2
        exact Finset.mem_inter.mpr ⟨h2, Finset.mem_biUnion.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), h1⟩⟩
      have hcard_sh : (shared (k - 1)).card ≤ (f k ∩ ((Finset.range k).biUnion f)).card :=
        Finset.card_le_card hsub_last
      have hunion := Finset.card_union_add_card_inter (f k) ((Finset.range k).biUnion f)
      have hsum_sh : ∑ i ∈ Finset.range k, (shared i).card =
          (∑ i ∈ Finset.range (k - 1), (shared i).card) + (shared (k - 1)).card := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
      have hEq : (k + 1 - 1) = k := by omega
      rw [hEq, hsum_sh]
      omega

/-- At a degree-3 boundary vertex `a + 1` flanked by two triangular boundary edges `a` and `a + 1`,
the two equilateral apices coincide, giving `2` distinct common neighbors of `v a` and `v (a + 2)`! -/
lemma deg3_common_tri_apex (M : MinimalCounterexample) (C : OuterBoundary M.X)
    {a : ℕ} (ha : a + 2 < C.poly.verts.length) (hm4 : 4 ≤ C.poly.verts.length)
    (hdeg3 : (unitNbs M.X (C.poly.v ⟨a + 1, by omega⟩)).card = 3)
    (htri1 : isTriEdge M.X C ⟨a, by omega⟩) (htri2 : isTriEdge M.X C ⟨a + 1, by omega⟩) :
    let u := C.poly.v ⟨a, by omega⟩
    let v := C.poly.v ⟨a + 1, by omega⟩
    let w := C.poly.v ⟨a + 2, ha⟩
    let q := qInt u v
    q ∈ unitNbs M.X u ∧ q ∈ unitNbs M.X w ∧ q ≠ v ∧
    v ∈ unitNbs M.X u ∧ v ∈ unitNbs M.X w := by
  classical
  set m := C.poly.verts.length
  set u := C.poly.v ⟨a, by omega⟩
  set v := C.poly.v ⟨a + 1, by omega⟩
  set w := C.poly.v ⟨a + 2, ha⟩
  have hn1 : C.poly.next ⟨a, by omega⟩ = ⟨a + 1, by omega⟩ := by
    ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
  have hn2 : C.poly.next ⟨a + 1, by omega⟩ = ⟨a + 2, ha⟩ := by
    ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
  have huv : dist u v = 1 := by simpa only [hn1] using C.edge_dist_one ⟨a, by omega⟩
  have hvw : dist v w = 1 := by simpa only [hn2] using C.edge_dist_one ⟨a + 1, by omega⟩
  set q1 := qInt u v
  set q2 := qInt v w
  have hq1X : q1 ∈ M.X := by simpa only [isTriEdge, hn1] using htri1
  have hq2X : q2 ∈ M.X := by simpa only [isTriEdge, hn2] using htri2
  have hq1d := qInt_dists huv
  have hq2d := qInt_dists hvw
  have hno_uw : dist u w ≠ 1 := no_chord_span2_of_deg_ge3 M.hX C ha hm4 (by change 3 ≤ (unitNbs M.X v).card; omega)
  have hu_ne_w : u ≠ w := fun h => by
    have := congrArg Fin.val (C.poly.v_inj h); dsimp only at this; omega
  have hq1_ne_u : q1 ≠ u := (dist_ne_zero.mp (by rw [hq1d.1]; norm_num)).symm
  have hq1_ne_w : q1 ≠ w := fun h => hno_uw (by rw [← h]; exact hq1d.1)
  have hq2_ne_w : q2 ≠ w := (dist_ne_zero.mp (by rw [hq2d.2]; norm_num)).symm
  have hq2_ne_u : q2 ≠ u := fun h => hno_uw (by rw [← h, dist_comm]; exact hq2d.2)
  have hq1_eq_q2 : q1 = q2 := by
    by_contra hne
    have hsub : ({u, w, q1, q2} : Finset Plane) ⊆ unitNbs M.X v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩
      · exact Finset.mem_filter.mpr ⟨C.mem_X _, hvw⟩
      · exact Finset.mem_filter.mpr ⟨hq1X, hq1d.2⟩
      · exact Finset.mem_filter.mpr ⟨hq2X, hq2d.1⟩
    have hcard4 : ({u, w, q1, q2} : Finset Plane).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hq1_ne_w.symm, hq2_ne_w.symm]
      · simp [hu_ne_w, hq1_ne_u.symm, hq2_ne_u.symm]
    have hle := Finset.card_le_card hsub
    omega
  have hq1_ne_v : q1 ≠ v := (dist_ne_zero.mp (by rw [hq1d.2]; norm_num)).symm
  refine ⟨Finset.mem_filter.mpr ⟨hq1X, hq1d.1⟩,
    Finset.mem_filter.mpr ⟨hq1X, by change dist w q1 = 1; rw [hq1_eq_q2]; exact hq2d.2⟩,
    hq1_ne_v,
    Finset.mem_filter.mpr ⟨C.mem_X _, huv⟩,
    Finset.mem_filter.mpr ⟨C.mem_X _, by rwa [dist_comm]⟩⟩

/-- **Short Even-Span Interval Exclusion:**
On `C : OuterBoundary M.X`, if `D = 2 * r` (`1 ≤ r ≤ 4`, `D + 3 < m`), `deg(0) = deg(D) = 3`,
all vertices in `(0, D)` have `deg ≥ 4`, and all even vertices `2*i` (`1 ≤ i < r`) have `deg = 4`,
then `S = {v(0), v(2), ..., v(2r)}` violates Corollary 2.2! -/
lemma no_short_even_deg3_interval (M : MinimalCounterexample) (C : OuterBoundary M.X)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hm : 2 * r + 3 < C.poly.verts.length)
    (hdeg0 : (unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 3)
    (hdegD : (unitNbs M.X (C.poly.v ⟨2 * r, by omega⟩)).card = 3)
    (hmid_ge4 : ∀ j : ℕ, 0 < j → (hj : j < 2 * r) → 4 ≤ (unitNbs M.X (C.poly.v ⟨j, by omega⟩)).card)
    (heven_eq4 : ∀ i : ℕ, 1 ≤ i → (hi : i < r) → (unitNbs M.X (C.poly.v ⟨2 * i, by omega⟩)).card = 4) :
    False := by
  classical
  set m := C.poly.verts.length
  set k := r + 1
  let vidx : ℕ → Plane := fun i => if h : 2 * i < m then C.poly.v ⟨2 * i, h⟩ else C.poly.v ⟨0, by omega⟩
  set S : Finset Plane := (Finset.range k).image vidx
  have hvidx_eq : ∀ i, (hi : i < k) → vidx i = C.poly.v ⟨2 * i, by omega⟩ := fun i hi => dite_eq_left (by omega)
  have hinj : Set.InjOn vidx (Finset.range k : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    rw [hvidx_eq a ha', hvidx_eq b hb'] at heq
    have := congrArg Fin.val (C.poly.v_inj heq); dsimp only at this; omega
  have hScard : S.card = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ M.X := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hvidx_eq i (Finset.mem_range.mp hi)]; exact C.mem_X _
  have hSind : IsIndepPlane S := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have hno_pair : ∀ p q : ℕ, (hpq : p < q) → (hqk : q < k) →
        dist (C.poly.v ⟨2 * p, by omega⟩) (C.poly.v ⟨2 * q, by omega⟩) ≠ 1 := by
      intro p q hpq hqk
      refine no_chord_of_at_most_one_deg3 M.hX C (a := 2 * p) (b := 2 * q)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · intro j hj hjm; exact M.deg_ge_three (C.mem_X _)
      · have hemp : ((Finset.Ioo (2 * p) (2 * q)).filter (fun j =>
            if h : j < m then (unitNbs M.X (C.poly.v ⟨j, h⟩)).card = 3 else False)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨h1, h2⟩
          have hjm : j < m := by omega
          rw [dite_eq_left hjm]; have := hmid_ge4 j (by omega) (by omega); omega
        rw [hemp]; simp
    rw [hvidx_eq a ha', hvidx_eq b hb']
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hno_pair a b hlt hb'
    · rw [dist_comm]; exact hno_pair b a hgt ha'
  have hcor := M.cor_2_2 hSsub (by omega) (by omega) hSind
  have hopen_sub : openNbPlane M.X S ⊆ (Finset.range k).biUnion (fun i => unitNbs M.X (vidx i)) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyX, _, x, hxS, hxy⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hyX, hxy⟩⟩
  let sh : ℕ → Finset Plane := fun i =>
    if h : 2 * i + 1 < m then {C.poly.v ⟨2 * i + 1, h⟩} else ∅
  have hsh_sub : ∀ i < k - 1, sh i ⊆ unitNbs M.X (vidx i) ∩ unitNbs M.X (vidx (i + 1)) := by
    intro i hi
    have h1 : 2 * i + 1 < m := by omega
    have h2 : 2 * i < m := by omega
    have h3 : 2 * (i + 1) < m := by omega
    dsimp only [sh]; rw [dite_eq_left h1, Finset.singleton_subset_iff, Finset.mem_inter,
      hvidx_eq i (by omega), hvidx_eq (i + 1) (by omega)]
    have hn1 : C.poly.next ⟨2 * i, h2⟩ = ⟨2 * i + 1, h1⟩ := by
      ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
    have hn2 : C.poly.next ⟨2 * i + 1, h1⟩ = ⟨2 * (i + 1), h3⟩ := by
      ext; simp only [SimplePoly.next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨Finset.mem_filter.mpr ⟨C.mem_X _, by simpa only [hn1] using C.edge_dist_one ⟨2 * i, h2⟩⟩,
           Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; simpa only [hn2] using C.edge_dist_one ⟨2 * i + 1, h1⟩⟩⟩
  have hbi := card_biUnion_add_overlaps (fun i => unitNbs M.X (vidx i)) sh k (by omega) hsh_sub
  have hsh_sum : ∑ i ∈ Finset.range (k - 1), (sh i).card = r := by
    have hcongr : ∑ i ∈ Finset.range (k - 1), (sh i).card = ∑ _i ∈ Finset.range (k - 1), 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k - 1 := Finset.mem_range.mp hi
      dsimp only [sh]; rw [dite_eq_left (show 2 * i + 1 < m by omega), Finset.card_singleton]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]; omega
  have hdeg_sum : ∑ i ∈ Finset.range k, (unitNbs M.X (vidx i)).card = 4 * k - 2 := by
    rw [show k = r + 1 from rfl, Finset.sum_range_succ]
    have h0 : (unitNbs M.X (vidx 0)).card = 3 := by rw [hvidx_eq 0 (by omega)]; exact hdeg0
    have hr_v : (unitNbs M.X (vidx r)).card = 3 := by rw [hvidx_eq r (by omega)]; exact hdegD
    have hmid : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card = 4 * (r - 1) := by
      have hcongr : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card =
          ∑ _i ∈ Finset.range (r - 1), 4 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < r - 1 := Finset.mem_range.mp hi
        rw [hvidx_eq (i + 1) (by omega)]; exact heven_eq4 (i + 1) (by omega) (by omega)
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hsplit : ∑ i ∈ Finset.range r, (unitNbs M.X (vidx i)).card =
        (∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card) + (unitNbs M.X (vidx 0)).card := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
    rw [hsplit, hmid, h0, hr_v]; omega
  have hopen_le := Finset.card_le_card hopen_sub
  omega

/-- **Short Odd-Span Interval Exclusion (with triangular edges flanking `D` and `deg(D+1) ≤ 4`):**
On `C : OuterBoundary M.X`, if `D = 2 * r - 1` (`1 ≤ r ≤ 4`, `D + 3 < m`), `deg(0) = deg(D) = 3`,
`deg(D + 1) ≤ 4`, `isTriEdge (D - 1)`, `isTriEdge D`, all vertices in `(0, D)` have `deg ≥ 4`,
and all even vertices `2*i` (`1 ≤ i < r`) have `deg = 4`, then `S = {v(0), v(2), ..., v(D+1)}`
violates Corollary 2.2! -/
lemma no_short_odd_deg3_interval (M : MinimalCounterexample) (C : OuterBoundary M.X)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hm : 2 * r + 2 < C.poly.verts.length)
    (hdeg0 : (unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 3)
    (hdegD : (unitNbs M.X (C.poly.v ⟨2 * r - 1, by omega⟩)).card = 3)
    (hdegDp1 : (unitNbs M.X (C.poly.v ⟨2 * r, by omega⟩)).card ≤ 4)
    (htri1 : isTriEdge M.X C ⟨2 * r - 2, by omega⟩)
    (htri2 : isTriEdge M.X C ⟨2 * r - 1, by omega⟩)
    (hmid_ge4 : ∀ j : ℕ, 0 < j → (hj : j < 2 * r - 1) → 4 ≤ (unitNbs M.X (C.poly.v ⟨j, by omega⟩)).card)
    (heven_eq4 : ∀ i : ℕ, 1 ≤ i → (hi : i < r) → (unitNbs M.X (C.poly.v ⟨2 * i, by omega⟩)).card = 4) :
    False := by
  classical
  set m := C.poly.verts.length
  set k := r + 1
  let vidx : ℕ → Plane := fun i => if h : 2 * i < m then C.poly.v ⟨2 * i, h⟩ else C.poly.v ⟨0, by omega⟩
  set S : Finset Plane := (Finset.range k).image vidx
  have hvidx_eq : ∀ i, (hi : i < k) → vidx i = C.poly.v ⟨2 * i, by omega⟩ := fun i hi => dite_eq_left (by omega)
  have hinj : Set.InjOn vidx (Finset.range k : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    rw [hvidx_eq a ha', hvidx_eq b hb'] at heq
    have := congrArg Fin.val (C.poly.v_inj heq); dsimp only at this; omega
  have hScard : S.card = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ M.X := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hvidx_eq i (Finset.mem_range.mp hi)]; exact C.mem_X _
  have hSind : IsIndepPlane S := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have hno_pair : ∀ p q : ℕ, (hpq : p < q) → (hqk : q < k) →
        dist (C.poly.v ⟨2 * p, by omega⟩) (C.poly.v ⟨2 * q, by omega⟩) ≠ 1 := by
      intro p q hpq hqk
      refine no_chord_of_at_most_one_deg3 M.hX C (a := 2 * p) (b := 2 * q)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · intro j hj hjm; exact M.deg_ge_three (C.mem_X _)
      · have hsub1 : ((Finset.Ioo (2 * p) (2 * q)).filter (fun j =>
            if h : j < m then (unitNbs M.X (C.poly.v ⟨j, h⟩)).card = 3 else False)) ⊆ {2 * r - 1} := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hIoo, h3⟩
          rcases Finset.mem_Ioo.mp hIoo with ⟨h1, h2⟩
          have hjm : j < m := by omega
          rw [dite_eq_left hjm] at h3
          rw [Finset.mem_singleton]
          by_contra hne
          have := hmid_ge4 j (by omega) (by omega); omega
        exact (Finset.card_le_card hsub1).trans (by simp)
    rw [hvidx_eq a ha', hvidx_eq b hb']
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hno_pair a b hlt hb'
    · rw [dist_comm]; exact hno_pair b a hgt ha'
  have hcor := M.cor_2_2 hSsub (by omega) (by omega) hSind
  have hopen_sub : openNbPlane M.X S ⊆ (Finset.range k).biUnion (fun i => unitNbs M.X (vidx i)) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyX, _, x, hxS, hxy⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hyX, hxy⟩⟩
  have hidx_D : (⟨2 * r - 2 + 1, by omega⟩ : Fin m) = ⟨2 * r - 1, by omega⟩ := by ext; dsimp only; omega
  have hapex := deg3_common_tri_apex M C (a := 2 * r - 2) (by omega) (by omega)
    (by rw [hidx_D]; exact hdegD) htri1 (by rw [hidx_D]; exact htri2)
  let qApex := qInt (C.poly.v ⟨2 * r - 2, by omega⟩) (C.poly.v ⟨2 * r - 2 + 1, by omega⟩)
  let sh : ℕ → Finset Plane := fun i =>
    if i = r - 1 then {C.poly.v ⟨2 * r - 2 + 1, by omega⟩, qApex}
    else if h : 2 * i + 1 < m then {C.poly.v ⟨2 * i + 1, h⟩} else ∅
  have hsh_sub : ∀ i < k - 1, sh i ⊆ unitNbs M.X (vidx i) ∩ unitNbs M.X (vidx (i + 1)) := by
    intro i hi
    by_cases hlast : i = r - 1
    · dsimp only [sh]; rw [ite_eq_left hlast]
      rw [hvidx_eq i (by omega), hvidx_eq (i + 1) (by omega)]
      have heq1 : (⟨2 * i, by omega⟩ : Fin m) = ⟨2 * r - 2, by omega⟩ := by ext; dsimp only; omega
      have heq2 : (⟨2 * (i + 1), by omega⟩ : Fin m) = ⟨2 * r - 2 + 2, by omega⟩ := by ext; dsimp only; omega
      rw [heq1, heq2]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hapex.2.2.2.1, hapex.2.2.2.2⟩
      · exact Finset.mem_inter.mpr ⟨hapex.1, hapex.2.1⟩
    · have h1 : 2 * i + 1 < m := by omega
      have h2 : 2 * i < m := by omega
      have h3 : 2 * (i + 1) < m := by omega
      dsimp only [sh]; rw [ite_eq_right hlast, dite_eq_left h1, Finset.singleton_subset_iff, Finset.mem_inter,
        hvidx_eq i (by omega), hvidx_eq (i + 1) (by omega)]
      have hn1 : C.poly.next ⟨2 * i, h2⟩ = ⟨2 * i + 1, h1⟩ := by
        ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
      have hn2 : C.poly.next ⟨2 * i + 1, h1⟩ = ⟨2 * (i + 1), h3⟩ := by
        ext; simp only [SimplePoly.next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨Finset.mem_filter.mpr ⟨C.mem_X _, by simpa only [hn1] using C.edge_dist_one ⟨2 * i, h2⟩⟩,
             Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; simpa only [hn2] using C.edge_dist_one ⟨2 * i + 1, h1⟩⟩⟩
  have hbi := card_biUnion_add_overlaps (fun i => unitNbs M.X (vidx i)) sh k (by omega) hsh_sub
  have hsh_sum : ∑ i ∈ Finset.range (k - 1), (sh i).card = k := by
    have hsplit : ∑ i ∈ Finset.range (k - 1), (sh i).card =
        (∑ i ∈ Finset.range (r - 1), (sh i).card) + (sh (r - 1)).card := by
      have hk_eq : k - 1 = (r - 1) + 1 := by omega
      rw [hk_eq, Finset.sum_range_succ]
    have hlast_card : (sh (r - 1)).card = 2 := by
      dsimp only [sh]; rw [ite_eq_left rfl, Finset.card_pair hapex.2.2.1.symm]
    have hprev_sum : ∑ i ∈ Finset.range (r - 1), (sh i).card = r - 1 := by
      have hcongr : ∑ i ∈ Finset.range (r - 1), (sh i).card = ∑ _i ∈ Finset.range (r - 1), 1 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < r - 1 := Finset.mem_range.mp hi
        dsimp only [sh]; rw [ite_eq_right (by omega), dite_eq_left (show 2 * i + 1 < m by omega), Finset.card_singleton]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hsplit, hprev_sum, hlast_card]; omega
  have hdeg_sum : ∑ i ∈ Finset.range k, (unitNbs M.X (vidx i)).card ≤ 4 * k - 1 := by
    rw [show k = r + 1 from rfl, Finset.sum_range_succ]
    have h0 : (unitNbs M.X (vidx 0)).card = 3 := by rw [hvidx_eq 0 (by omega)]; exact hdeg0
    have hr_v : (unitNbs M.X (vidx r)).card ≤ 4 := by rw [hvidx_eq r (by omega)]; exact hdegDp1
    have hmid : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card = 4 * (r - 1) := by
      have hcongr : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card =
          ∑ _i ∈ Finset.range (r - 1), 4 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < r - 1 := Finset.mem_range.mp hi
        rw [hvidx_eq (i + 1) (by omega)]; exact heven_eq4 (i + 1) (by omega) (by omega)
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hsplit : ∑ i ∈ Finset.range r, (unitNbs M.X (vidx i)).card =
        (∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card) + (unitNbs M.X (vidx 0)).card := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
    rw [hsplit, hmid, h0]; omega
  have hopen_le := Finset.card_le_card hopen_sub
  omega

/-- **Short Odd-Span Merged-Exception Exclusion (Lemma A.6):**
On `C : OuterBoundary M.X`, if `E = 2 * r - 1` (`1 ≤ r ≤ 4`, `E + 3 < m`), `deg(0) = deg(E) = deg(E + 1) = 3`,
all vertices in `(0, E)` have `deg ≥ 4`, and all even vertices `2*i` (`1 ≤ i < r`) have `deg = 4`,
then `S = {v(0), v(2), ..., v(E - 1), v(E + 1)}` violates Corollary 2.2! -/
lemma no_short_odd_deg3_merged_next3 (M : MinimalCounterexample) (C : OuterBoundary M.X)
    {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hm : 2 * r + 2 < C.poly.verts.length)
    (hdeg0 : (unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 3)
    (_hdegE : (unitNbs M.X (C.poly.v ⟨2 * r - 1, by omega⟩)).card = 3)
    (hdegEp1 : (unitNbs M.X (C.poly.v ⟨2 * r, by omega⟩)).card = 3)
    (hmid_ge4 : ∀ j : ℕ, 0 < j → (hj : j < 2 * r - 1) → 4 ≤ (unitNbs M.X (C.poly.v ⟨j, by omega⟩)).card)
    (heven_eq4 : ∀ i : ℕ, 1 ≤ i → (hi : i < r) → (unitNbs M.X (C.poly.v ⟨2 * i, by omega⟩)).card = 4) :
    False := by
  classical
  set m := C.poly.verts.length
  set k := r + 1
  let vidx : ℕ → Plane := fun i => if h : 2 * i < m then C.poly.v ⟨2 * i, h⟩ else C.poly.v ⟨0, by omega⟩
  set S : Finset Plane := (Finset.range k).image vidx
  have hvidx_eq : ∀ i, (hi : i < k) → vidx i = C.poly.v ⟨2 * i, by omega⟩ := fun i hi => dite_eq_left (by omega)
  have hinj : Set.InjOn vidx (Finset.range k : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    rw [hvidx_eq a ha', hvidx_eq b hb'] at heq
    have := congrArg Fin.val (C.poly.v_inj heq); dsimp only at this; omega
  have hScard : S.card = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ M.X := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [hvidx_eq i (Finset.mem_range.mp hi)]; exact C.mem_X _
  have hSind : IsIndepPlane S := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have ha' : a < k := Finset.mem_range.mp ha
    have hb' : b < k := Finset.mem_range.mp hb
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have hno_pair : ∀ p q : ℕ, (hpq : p < q) → (hqk : q < k) →
        dist (C.poly.v ⟨2 * p, by omega⟩) (C.poly.v ⟨2 * q, by omega⟩) ≠ 1 := by
      intro p q hpq hqk
      refine no_chord_of_at_most_one_deg3 M.hX C (a := 2 * p) (b := 2 * q)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · intro j hj hjm; exact M.deg_ge_three (C.mem_X _)
      · have hsub1 : ((Finset.Ioo (2 * p) (2 * q)).filter (fun j =>
            if h : j < m then (unitNbs M.X (C.poly.v ⟨j, h⟩)).card = 3 else False)) ⊆ {2 * r - 1} := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hIoo, h3⟩
          rcases Finset.mem_Ioo.mp hIoo with ⟨h1, h2⟩
          have hjm : j < m := by omega
          rw [dite_eq_left hjm] at h3
          rw [Finset.mem_singleton]
          by_contra hne
          have := hmid_ge4 j (by omega) (by omega); omega
        exact (Finset.card_le_card hsub1).trans (by simp)
    rw [hvidx_eq a ha', hvidx_eq b hb']
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hno_pair a b hlt hb'
    · rw [dist_comm]; exact hno_pair b a hgt ha'
  have hcor := M.cor_2_2 hSsub (by omega) (by omega) hSind
  have hopen_sub : openNbPlane M.X S ⊆ (Finset.range k).biUnion (fun i => unitNbs M.X (vidx i)) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyX, _, x, hxS, hxy⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hyX, hxy⟩⟩
  let sh : ℕ → Finset Plane := fun i =>
    if h : 2 * i + 1 < m then {C.poly.v ⟨2 * i + 1, h⟩} else ∅
  have hsh_sub : ∀ i < k - 1, sh i ⊆ unitNbs M.X (vidx i) ∩ unitNbs M.X (vidx (i + 1)) := by
    intro i hi
    have h1 : 2 * i + 1 < m := by omega
    have h2 : 2 * i < m := by omega
    have h3 : 2 * (i + 1) < m := by omega
    dsimp only [sh]; rw [dite_eq_left h1, Finset.singleton_subset_iff, Finset.mem_inter,
      hvidx_eq i (by omega), hvidx_eq (i + 1) (by omega)]
    have hn1 : C.poly.next ⟨2 * i, h2⟩ = ⟨2 * i + 1, h1⟩ := by
      ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
    have hn2 : C.poly.next ⟨2 * i + 1, h1⟩ = ⟨2 * (i + 1), h3⟩ := by
      ext; simp only [SimplePoly.next]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨Finset.mem_filter.mpr ⟨C.mem_X _, by simpa only [hn1] using C.edge_dist_one ⟨2 * i, h2⟩⟩,
           Finset.mem_filter.mpr ⟨C.mem_X _, by rw [dist_comm]; simpa only [hn2] using C.edge_dist_one ⟨2 * i + 1, h1⟩⟩⟩
  have hbi := card_biUnion_add_overlaps (fun i => unitNbs M.X (vidx i)) sh k (by omega) hsh_sub
  have hsh_sum : ∑ i ∈ Finset.range (k - 1), (sh i).card = r := by
    have hcongr : ∑ i ∈ Finset.range (k - 1), (sh i).card = ∑ _i ∈ Finset.range (k - 1), 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k - 1 := Finset.mem_range.mp hi
      dsimp only [sh]; rw [dite_eq_left (show 2 * i + 1 < m by omega), Finset.card_singleton]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]; omega
  have hdeg_sum : ∑ i ∈ Finset.range k, (unitNbs M.X (vidx i)).card = 4 * k - 2 := by
    rw [show k = r + 1 from rfl, Finset.sum_range_succ]
    have h0 : (unitNbs M.X (vidx 0)).card = 3 := by rw [hvidx_eq 0 (by omega)]; exact hdeg0
    have hr_v : (unitNbs M.X (vidx r)).card = 3 := by rw [hvidx_eq r (by omega)]; exact hdegEp1
    have hmid : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card = 4 * (r - 1) := by
      have hcongr : ∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card =
          ∑ _i ∈ Finset.range (r - 1), 4 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < r - 1 := Finset.mem_range.mp hi
        rw [hvidx_eq (i + 1) (by omega)]; exact heven_eq4 (i + 1) (by omega) (by omega)
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hsplit : ∑ i ∈ Finset.range r, (unitNbs M.X (vidx i)).card =
        (∑ i ∈ Finset.range (r - 1), (unitNbs M.X (vidx (i + 1))).card) + (unitNbs M.X (vidx 0)).card := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
    rw [hsplit, hmid, h0, hr_v]; omega
  have hopen_le := Finset.card_le_card hopen_sub
  omega

/-! ## Section 6.5: Lemma A.6 (`AnchoredStrip7`) & Forward-Compatible `StripGeoContext` Header -/

/-- **Anchored Nonconcave Triangular Run of Length `7` (Proposition 2.3(1) / Lemma A.6):**
A rotated CCW outer boundary `C` of a minimal `5/19`-counterexample `M` whose first `10`
consecutive vertices `p 0, p 1, ..., p 9` correspond to paper vertices `p_{-1}, p_0, p_1, ..., p_7, p_8`:
- `deg(p_0) = 3`, `deg(p_i) = 4` for `1 ≤ i ≤ 7`;
- every edge `p_j p_{j+1}` (`0 ≤ j ≤ 7`) is triangular (`q_j = qInt p_j p_{j+1} ∈ M.X`);
- anchor condition: `deg(p_{-1}) = 3 ∨ (deg(p_{-1}) = 4 ∧ isTriEdge p_{-1} p_0)`;
- clockwise turns `τ_i = C.poly.polyAngle (p_i) - π ≥ 0` (`1 ≤ i ≤ 7`) satisfy `∑_{i=1}^7 τ_i < π/3`. -/
structure AnchoredStrip7 (M : MinimalCounterexample) where
  C : OuterBoundary M.X
  hlen : 10 ≤ C.poly.verts.length
  deg_p0 : (unitNbs M.X (C.poly.v ⟨1, by omega⟩)).card = 3
  deg_mid : ∀ i : Fin 7, (unitNbs M.X (C.poly.v ⟨i.val + 2, by omega⟩)).card = 4
  tri_edges : ∀ j : Fin 8, isTriEdge M.X C ⟨j.val + 1, by omega⟩
  anchor_pm1 : (unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 3 ∨
    ((unitNbs M.X (C.poly.v ⟨0, by omega⟩)).card = 4 ∧ isTriEdge M.X C ⟨0, by omega⟩)
  tau_nonneg : ∀ i : Fin 7, 0 ≤ C.poly.polyAngle ⟨i.val + 2, by omega⟩ - Real.pi
  tau_sum_lt : (∑ i : Fin 7, (C.poly.polyAngle ⟨i.val + 2, by omega⟩ - Real.pi)) < Real.pi / 3

namespace AnchoredStrip7

/-- Boundary vertex `p_{k - 1}` (`k = 0..9` corresponds to paper `p_{-1}, p_0, ..., p_8`). -/
def p {M : MinimalCounterexample} (A : AnchoredStrip7 M) (k : Fin 10) : Plane :=
  A.C.poly.v ⟨k.val, by have := A.hlen; omega⟩

/-- Interior equilateral apex `q_j = qInt p_j p_{j+1}` (`j = 0..7`). -/
noncomputable def q {M : MinimalCounterexample} (A : AnchoredStrip7 M) (j : Fin 8) : Plane :=
  qInt (A.p ⟨j.val + 1, by omega⟩) (A.p ⟨j.val + 2, by omega⟩)

/-- Unit boundary edge vector `e_j = dirVec p_j p_{j+1}` (`j = 0..7`). -/
noncomputable def e {M : MinimalCounterexample} (A : AnchoredStrip7 M) (j : Fin 8) : Plane :=
  dirVec (A.p ⟨j.val + 1, by omega⟩) (A.p ⟨j.val + 2, by omega⟩)

/-- Clockwise boundary turn `τ_{i+1} = θ(p_{i+1}) - π ∈ [0, π/3)` (`i = 0..6` for `τ_1..τ_7`). -/
noncomputable def tau {M : MinimalCounterexample} (A : AnchoredStrip7 M) (i : Fin 7) : ℝ :=
  A.C.poly.polyAngle ⟨i.val + 2, by have := A.hlen; omega⟩ - Real.pi

lemma p_mem {M : MinimalCounterexample} (A : AnchoredStrip7 M) (k : Fin 10) : A.p k ∈ M.X :=
  A.C.mem_X _

lemma q_mem {M : MinimalCounterexample} (A : AnchoredStrip7 M) (j : Fin 8) : A.q j ∈ M.X := by
  have ht := A.tri_edges j
  have hn : A.C.poly.next ⟨j.val + 1, by have := A.hlen; omega⟩ =
      ⟨j.val + 2, by have := A.hlen; omega⟩ := by
    ext; simp [SimplePoly.next, Nat.mod_eq_of_lt (show j.val + 1 + 1 < A.C.poly.verts.length by have := A.hlen; omega)]
  unfold isTriEdge at ht; rw [hn] at ht; exact ht

/-- Unconditional `p_{-1}` neighborhood decomposition (Proposition 2.3(1)):
`unitNbs M.X p_{-1} ⊆ {p_0, q_0} ∪ U` with `|U| ≤ 2`. -/
theorem pm1_nb_decomp {M : MinimalCounterexample} (A : AnchoredStrip7 M) :
    ∃ U : Finset Plane, U.card ≤ 2 ∧ unitNbs M.X (A.p 0) ⊆ {A.p 1, A.q 0} ∪ U := by
  classical
  have hm10 : 10 ≤ A.C.poly.verts.length := A.hlen
  have hn0 : A.C.poly.next ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
  have hn1 : A.C.poly.next ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    ext; simp only [SimplePoly.next]; exact Nat.mod_eq_of_lt (by omega)
  have he01 : dist (A.p 0) (A.p 1) = 1 := by
    change dist (A.C.poly.v ⟨0, by omega⟩) (A.C.poly.v ⟨1, by omega⟩) = 1
    rw [← hn0]; exact A.C.edge_dist_one ⟨0, by omega⟩
  have he12 : dist (A.p 1) (A.p 2) = 1 := by
    change dist (A.C.poly.v ⟨1, by omega⟩) (A.C.poly.v ⟨2, by omega⟩) = 1
    rw [← hn1]; exact A.C.edge_dist_one ⟨1, by omega⟩
  have hp1_nb : A.p 1 ∈ unitNbs M.X (A.p 0) := Finset.mem_filter.mpr ⟨A.p_mem 1, he01⟩
  rcases A.anchor_pm1 with h3 | ⟨h4, htri0⟩
  · refine ⟨(unitNbs M.X (A.p 0)).erase (A.p 1), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hp1_nb]; change (unitNbs M.X (A.C.poly.v ⟨0, _⟩)).card - 1 ≤ 2; omega
    · intro z hz
      by_cases hz1 : z = A.p 1
      · rw [hz1]; simp
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hz1, hz⟩)
  · have hapex := deg3_common_tri_apex M A.C (a := 0) (by omega) (by omega)
      A.deg_p0 htri0 (A.tri_edges 0)
    have hq1_mem0 : qInt (A.p 0) (A.p 1) ∈ unitNbs M.X (A.p 0) := hapex.1
    have hq1_ne_p1 : qInt (A.p 0) (A.p 1) ≠ A.p 1 := hapex.2.2.1
    have hq0_eq : A.q 0 = qInt (A.p 0) (A.p 1) := by
      have hq0_nb : A.q 0 ∈ unitNbs M.X (A.p 1) :=
        Finset.mem_filter.mpr ⟨A.q_mem 0, (qInt_dists he12).1⟩
      have hq0_nb2 : A.q 0 ∈ unitNbs M.X (A.p 2) :=
        Finset.mem_filter.mpr ⟨A.q_mem 0, (qInt_dists he12).2⟩
      have hno02 : dist (A.p 0) (A.p 2) ≠ 1 :=
        no_chord_span2_of_deg_ge3 M.hX A.C (a := 0) (by omega) (by omega) (by
          have h := A.deg_p0
          change (unitNbs M.X (A.C.poly.v ⟨0 + 1, by omega⟩)).card = 3 at h
          omega)
      have hq1_in : qInt (A.p 0) (A.p 1) ∈ unitNbs M.X (A.p 1) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq1_mem0).1, (qInt_dists he01).2⟩
      have hp0_in : A.p 0 ∈ unitNbs M.X (A.p 1) :=
        Finset.mem_filter.mpr ⟨A.p_mem 0, by rwa [dist_comm]⟩
      have hp2_in : A.p 2 ∈ unitNbs M.X (A.p 1) :=
        Finset.mem_filter.mpr ⟨A.p_mem 2, he12⟩
      by_contra hne
      have hp0_ne2 : A.p 0 ≠ A.p 2 := fun h => by
        have := congrArg Fin.val (A.C.poly.v_inj h); dsimp only at this; omega
      have hq0_ne0 : A.q 0 ≠ A.p 0 := fun h => hno02 (by rw [← h, dist_comm]; exact (Finset.mem_filter.mp hq0_nb2).2)
      have hq0_ne2 : A.q 0 ≠ A.p 2 := (dist_ne_zero.mp (by rw [(Finset.mem_filter.mp hq0_nb2).2]; norm_num)).symm
      have hq1_ne0 : qInt (A.p 0) (A.p 1) ≠ A.p 0 := (dist_ne_zero.mp (by rw [(Finset.mem_filter.mp hq1_mem0).2]; norm_num)).symm
      have hq1_ne2 : qInt (A.p 0) (A.p 1) ≠ A.p 2 := fun h => hno02 (by rw [← h]; exact (Finset.mem_filter.mp hq1_mem0).2)
      have hsub4 : ({A.p 0, A.p 2, A.q 0, qInt (A.p 0) (A.p 1)} : Finset Plane) ⊆ unitNbs M.X (A.p 1) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({A.p 0, A.p 2, A.q 0, qInt (A.p 0) (A.p 1)} : Finset Plane).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne]
        · simp [hq0_ne2.symm, hq1_ne2.symm]
        · simp [hp0_ne2, hq0_ne0.symm, hq1_ne0.symm]
      have hle := Finset.card_le_card hsub4
      have h3 : (unitNbs M.X (A.p 1)).card = 3 := A.deg_p0
      omega
    have hq0_nb0 : A.q 0 ∈ unitNbs M.X (A.p 0) := by rw [hq0_eq]; exact hq1_mem0
    have hq0_ne_p1 : A.q 0 ≠ A.p 1 := by rw [hq0_eq]; exact hq1_ne_p1
    refine ⟨((unitNbs M.X (A.p 0)).erase (A.p 1)).erase (A.q 0), ?_, ?_⟩
    · have hmem' : A.q 0 ∈ (unitNbs M.X (A.p 0)).erase (A.p 1) := Finset.mem_erase.mpr ⟨hq0_ne_p1, hq0_nb0⟩
      rw [Finset.card_erase_of_mem hmem', Finset.card_erase_of_mem hp1_nb]
      change (unitNbs M.X (A.C.poly.v ⟨0, _⟩)).card - 1 - 1 ≤ 2; omega
    · intro z hz
      by_cases hz1 : z = A.p 1
      · rw [hz1]; simp
      · by_cases hz2 : z = A.q 0
        · rw [hz2]; simp
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩)

end AnchoredStrip7

end Erdos1066.Lower5_19.OuterStrip

