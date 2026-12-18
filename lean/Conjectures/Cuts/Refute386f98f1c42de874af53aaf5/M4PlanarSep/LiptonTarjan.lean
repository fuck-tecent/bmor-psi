import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.PermOrbits
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.Euler
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.MapOps
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.DualTree

/-!
# Lipton-Tarjan Planar Separator Theorem for Combinatorial Dart Maps

Proves:
- `triangulated_cycle_separator`: Lipton-Tarjan Lemma 2 on triangulated planar maps via the dual tree
- `planar_cycle_separator`: Fundamental cycle separator on any connected planar dart map
- `bfs_layer_choice`: exact `2 * sqrt 2 * sqrt n` layer optimization inequality
- `contract_low_layers`: contracting low BFS layers into a single root preserving planarity
- `lipton_tarjan_separator_internal`: full Lipton-Tarjan `2 * sqrt 2 * sqrt n` planar separator
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section FundamentalCycleLemma

variable {M : DartMap} {r₀ : M.V}

/-- Every vertex in a connected dart map with at least `2` vertices has at least one incident dart. -/
lemma exists_dart_at_of_connected (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v)
    (hV2 : 2 ≤ Fintype.card M.V) (v : M.V) : ∃ d : M.D, M.src d = v := by
  obtain ⟨w, hw⟩ : ∃ w : M.V, w ≠ v := by
    by_contra hall
    push Not at hall
    have : Fintype.card M.V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  have hsc := hconn v w
  cases hsc using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hw rfl).elim
  | head hs _ _ =>
    rcases hs with ⟨d, hd, _⟩
    exact ⟨d, hd⟩

/-- If every face has length at most `3`, then `card M.D ≤ 3 * M.numDartFaces`. -/
lemma card_D_le_three_mul_numDartFaces (M : DartMap) (htri : ∀ d : M.D, orbitLen M.φ d ≤ 3) :
    Fintype.card M.D ≤ 3 * M.numDartFaces := by
  classical
  have : Finite (Quot M.SameFace) := Finite.of_surjective _ Quot.exists_rep
  cases nonempty_fintype (Quot M.SameFace)
  have hF : Fintype.card (Quot M.SameFace) = M.numDartFaces := Nat.card_eq_fintype_card.symm
  let fib (f : Quot M.SameFace) : Finset M.D := Finset.univ.filter (fun d => faceOf M d = f)
  have hfib_le : ∀ f : Quot M.SameFace, (fib f).card ≤ 3 := by
    intro f
    obtain ⟨d0, rfl⟩ := Quot.exists_rep f
    have hsub : fib (faceOf M d0) ⊆ (Finset.range (orbitLen M.φ d0)).image (fun i => (M.φ ^ i) d0) := by
      intro d hd
      have hsf : M.SameFace d0 d := (faceOf_eq_iff M d0 d).mp (Finset.mem_filter.mp hd).2.symm
      rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d0 d).mp hsf with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    calc
      (fib (faceOf M d0)).card
          ≤ ((Finset.range (orbitLen M.φ d0)).image (fun i => (M.φ ^ i) d0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (orbitLen M.φ d0)).card := Finset.card_image_le
      _ = orbitLen M.φ d0 := Finset.card_range _
      _ ≤ 3 := htri d0
  have huniv : (Finset.univ : Finset M.D) = Finset.univ.biUnion fib := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_biUnion, fib, Finset.mem_filter, true_and, true_iff]
    exact ⟨faceOf M d, rfl⟩
  calc
    Fintype.card M.D = (Finset.univ : Finset M.D).card := rfl
    _ = (Finset.univ.biUnion fib).card := by rw [huniv]
    _ ≤ ∑ f : Quot M.SameFace, (fib f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f : Quot M.SameFace, 3 := Finset.sum_le_sum (fun f _ => hfib_le f)
    _ = Fintype.card (Quot M.SameFace) * 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 3 * M.numDartFaces := by rw [hF, mul_comm]

/-- A triangulated connected planar map with `|V| ≥ 3` has at least one co-tree dart. -/
lemma exists_coTree_dart_of_triangulated (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV3 : 3 ≤ Fintype.card M.V)
    (htri : ∀ d : M.D, orbitLen M.φ d ≤ 3) :
    ∃ d : M.D, ¬ T.inTree d := by
  have hV2 : 2 ≤ Fintype.card M.V := by omega
  have hIso0 : M.numIsolated = 0 := by
    rw [DartMap.numIsolated, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    push Not
    exact exists_dart_at_of_connected M hconn hV2 v
  have hComp1 : M.numComponents = 1 := by
    have : Unique (Quot M.SameComp) :=
      { default := Quot.mk _ r₀
        uniq := fun c => Quot.inductionOn c (fun v => Quot.sound (hconn v r₀)) }
    exact Nat.card_unique
  have hEuler : Fintype.card M.V + M.numDartFaces = M.numEdges + 2 := by
    simp only [DartMap.IsPlanar, DartMap.numFaces, hIso0, add_zero, hComp1] at hP
    omega
  have h3F := card_D_le_three_mul_numDartFaces M htri
  have h2E := dm_two_mul_numEdges M
  have hT := T.coDarts_card
  have hpos : 0 < T.coDarts.card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  refine ⟨d, ?_⟩
  simp only [RootedTree.coDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  simp [RootedTree.inTree, hd]

/-- Child subtree inclusion in the dual tree: if `d_c ≠ d_e` is a co-tree dart on `faceOf M d_e`,
    then `dualIn (M.α d_c) ⊆ dualIn d_e \ {faceOf M d_e}`. -/
lemma dualIn_child_subset (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e d_c : M.D) (hnt_e : ¬ T.inTree d_e) (hnt_c : ¬ T.inTree d_c)
    (hsf : faceOf M d_c = faceOf M d_e) (hne : d_c ≠ d_e) :
    T.dualIn (M.α d_c) ⊆ T.dualIn d_e ∧ faceOf M d_e ∉ T.dualIn (M.α d_c) := by
  have hnt_αc : ¬ T.inTree (M.α d_c) := fun h => hnt_c ((T.inTree_α d_c).mp h)
  have hne_α : d_c ≠ M.α d_e := by
    intro heq
    have hsame : M.SameFace d_e (M.α d_e) :=
      (faceOf_eq_iff M d_e (M.α d_e)).mp (hsf.symm.trans (congrArg (faceOf M) heq))
    exact T.coTree_not_sameFace hP d_e hnt_e hsame
  have hnot_f2 : faceOf M d_e ∉ T.dualIn (M.α d_c) := by
    rw [← hsf]
    have h := T.face_α_not_mem_dualIn hP hconn hV2 (M.α d_c) hnt_αc
    rw [M.α_invol] at h
    exact h
  refine ⟨?_, hnot_f2⟩
  intro g hg
  -- Any path in `T* \ {d_c}` from `faceOf M (M.α d_c)` to `g` cannot visit `faceOf M d_e`,
  -- hence cannot use `{d_e, M.α d_e}`!
  have havoid_e : Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M (M.α d_c)) g := by
    dsimp only [RootedTree.dualIn, Set.mem_ofPred_eq] at hg
    induction hg with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hx hstep ih =>
      rcases hstep with ⟨d, hnt_d, hd1, hd2, rfl, rfl⟩
      have hne_de : d ≠ d_e := by
        intro heq
        rw [heq] at hx
        exact hnot_f2 hx
      have hne_αde : d ≠ M.α d_e := by
        intro heq
        have hy : Relation.ReflTransGen (T.dualAdjAvoid (M.α d_c)) (faceOf M (M.α d_c))
            (faceOf M (M.α d)) :=
          Relation.ReflTransGen.trans hx
            (Relation.ReflTransGen.single ⟨d, hnt_d, hd1, hd2, rfl, rfl⟩)
        rw [heq, M.α_invol] at hy
        exact hnot_f2 hy
      exact Relation.ReflTransGen.trans ih
        (Relation.ReflTransGen.single ⟨d, hnt_d, hne_de, hne_αde, rfl, rfl⟩)
  have hstep0 : T.dualAdjAvoid d_e (faceOf M d_e) (faceOf M (M.α d_c)) :=
    ⟨d_c, hnt_c, hne, hne_α, hsf, rfl⟩
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep0) havoid_e

/-- Two distinct child co-tree darts `d₁ ≠ d₂` on `faceOf M d_e` have disjoint dual subtrees. -/
lemma dualIn_children_disjoint (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e d₁ d₂ : M.D) (hnt_e : ¬ T.inTree d_e) (hnt₁ : ¬ T.inTree d₁) (hnt₂ : ¬ T.inTree d₂)
    (hsf₁ : faceOf M d₁ = faceOf M d_e) (hsf₂ : faceOf M d₂ = faceOf M d_e)
    (hne₁ : d₁ ≠ d_e) (hne₂ : d₂ ≠ d_e) (h12 : d₁ ≠ d₂) :
    ∀ f : Quot M.SameFace, ¬ (f ∈ T.dualIn (M.α d₁) ∧ f ∈ T.dualIn (M.α d₂)) := by
  intro f ⟨hf1, hf2⟩
  have hnt_α1 : ¬ T.inTree (M.α d₁) := fun h => hnt₁ ((T.inTree_α d₁).mp h)
  have hnot_f2_1 : faceOf M d_e ∉ T.dualIn (M.α d₁) :=
    (dualIn_child_subset T hP hconn hV2 d_e d₁ hnt_e hnt₁ hsf₁ hne₁).2
  have hnot_f2_2 : faceOf M d_e ∉ T.dualIn (M.α d₂) :=
    (dualIn_child_subset T hP hconn hV2 d_e d₂ hnt_e hnt₂ hsf₂ hne₂).2
  -- Walk from `f` to `faceOf M (M.α d₂)` avoiding `d₂`; it never visits `faceOf M d_e`, hence avoids `d₁` too!
  have hpath2 : Relation.ReflTransGen (T.dualAdjAvoid (M.α d₁)) f (faceOf M (M.α d₂)) := by
    have hsym := T.dualAvoidComp_symm (M.α d₂) hf2
    suffices ∀ g : Quot M.SameFace,
        Relation.ReflTransGen (T.dualAdjAvoid (M.α d₂)) (faceOf M (M.α d₂)) g →
        Relation.ReflTransGen (T.dualAdjAvoid (M.α d₁)) g (faceOf M (M.α d₂)) from
      this f hf2
    intro g hg
    induction hg with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hx hstep ih =>
      rcases hstep with ⟨d, hnt_d, hd1, hd2, rfl, rfl⟩
      have hne_d1 : d ≠ d₁ := by
        intro heq; rw [heq, hsf₁] at hx; exact hnot_f2_2 hx
      have hne_αd1 : d ≠ M.α d₁ := by
        intro heq
        have hy : Relation.ReflTransGen (T.dualAdjAvoid (M.α d₂)) (faceOf M (M.α d₂))
            (faceOf M (M.α d)) :=
          Relation.ReflTransGen.trans hx
            (Relation.ReflTransGen.single ⟨d, hnt_d, hd1, hd2, rfl, rfl⟩)
        rw [heq, M.α_invol, hsf₁] at hy
        exact hnot_f2_2 hy
      have hstep' : T.dualAdjAvoid (M.α d₁) (faceOf M (M.α d)) (faceOf M d) :=
        ⟨M.α d, fun h => hnt_d ((T.inTree_α d).mp h),
         fun h => hne_d1 (M.α.injective h),
         by rw [M.α_invol]; intro h; exact hne_αd1 (by rw [← h, M.α_invol]), rfl, by rw [M.α_invol]⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep') ih
  have hd2_ne_αd1 : d₂ ≠ M.α d₁ := by
    intro heq
    have hsame : M.SameFace d₁ (M.α d₁) :=
      (faceOf_eq_iff M d₁ (M.α d₁)).mp (hsf₁.trans (hsf₂.symm.trans (congrArg (faceOf M) heq)))
    exact T.coTree_not_sameFace hP d₁ hnt₁ hsame
  have hstep_back : T.dualAdjAvoid (M.α d₁) (faceOf M (M.α d₂)) (faceOf M d_e) :=
    ⟨M.α d₂, fun h => hnt₂ ((T.inTree_α d₂).mp h),
     fun h => h12.symm (M.α.injective h),
     by rw [M.α_invol]; intro h; exact hd2_ne_αd1 (by rw [← h, M.α_invol]), rfl, by rw [M.α_invol, hsf₂]⟩
  exact hnot_f2_1 (Relation.ReflTransGen.trans hf1
    (Relation.ReflTransGen.trans hpath2 (Relation.ReflTransGen.single hstep_back)))

/-- Every face `f ∈ T.dualIn d_e` with `f ≠ faceOf M d_e` belongs to `T.dualIn (M.α d_c)`
    for some co-tree dart `d_c ≠ d_e` with `faceOf M d_c = faceOf M d_e`. -/
lemma dualIn_mem_child_of_ne (T : RootedTree M r₀)
    (d_e : M.D) {f : Quot M.SameFace} (hf : f ∈ T.dualIn d_e) (hne : f ≠ faceOf M d_e) :
    ∃ d_c : M.D, ¬ T.inTree d_c ∧ d_c ≠ d_e ∧ faceOf M d_c = faceOf M d_e ∧
      f ∈ T.dualIn (M.α d_c) := by
  dsimp only [RootedTree.dualIn, Set.mem_ofPred_eq] at hf
  -- Induct on the path from `faceOf M d_e` to `f`: track the last step leaving `faceOf M d_e`!
  suffices ∀ g : Quot M.SameFace,
      Relation.ReflTransGen (T.dualAdjAvoid d_e) (faceOf M d_e) g →
      g ≠ faceOf M d_e →
      ∃ d_c : M.D, ¬ T.inTree d_c ∧ d_c ≠ d_e ∧ faceOf M d_c = faceOf M d_e ∧
        g ∈ T.dualIn (M.α d_c) from this f hf hne
  intro g hg
  induction hg with
  | refl => intro h; exact (h rfl).elim
  | @tail x y hx hstep ih =>
    intro hy_ne
    rcases hstep with ⟨d, hnt_d, hd1, hd2, rfl, rfl⟩
    by_cases hx_eq : faceOf M d = faceOf M d_e
    · exact ⟨d, hnt_d, hd1, hx_eq, Relation.ReflTransGen.refl⟩
    · obtain ⟨d_c, hnt_c, hne_c, hsf_c, hx_in⟩ := ih hx_eq
      refine ⟨d_c, hnt_c, hne_c, hsf_c, ?_⟩
      have hd_ne_dc : d ≠ d_c := fun heq => hx_eq (heq ▸ hsf_c)
      have hd_ne_αdc : d ≠ M.α d_c := fun heq => hy_ne (by rw [heq, M.α_invol, hsf_c])
      have hstep' : T.dualAdjAvoid (M.α d_c) (faceOf M d) (faceOf M (M.α d)) :=
        ⟨d, hnt_d, hd_ne_αdc, by rw [M.α_invol]; exact hd_ne_dc, rfl, rfl⟩
      exact Relation.ReflTransGen.trans hx_in (Relation.ReflTransGen.single hstep')

/-- Every vertex on `T.cycleSep d_e` has an incident dart whose face is either `faceOf M d_e`
    or outside `T.dualIn d_e`. Hence `T.vertsIn (M.α d_c) ⊆ T.vertsIn d_e` for any child `d_c`. -/
lemma vertsIn_child_subset (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV2 : 2 ≤ Fintype.card M.V)
    (d_e d_c : M.D) (hnt_e : ¬ T.inTree d_e) (hnt_c : ¬ T.inTree d_c)
    (hsf : faceOf M d_c = faceOf M d_e) (hne : d_c ≠ d_e) :
    T.vertsIn (M.α d_c) ⊆ T.vertsIn d_e := by
  classical
  have ⟨hsub_f, hnot_f2⟩ := dualIn_child_subset T hP hconn hV2 d_e d_c hnt_e hnt_c hsf hne
  have hcut := T.faceCut_dualIn_eq hP hconn hV2 d_e hnt_e
  intro v hv
  rw [T.mem_vertsIn_iff] at hv ⊢
  refine ⟨?_, fun d hd => hsub_f (hv.2 d hd)⟩
  intro hv_sep
  rw [RootedTree.cycleSep, RootedTree.pathVerts, Finset.mem_insert, Finset.mem_image] at hv_sep
  rcases hv_sep with rfl | ⟨d, hd_path, rfl⟩
  · exact hnot_f2 (hv.2 d_e rfl)
  · have hd_cut : d ∈ faceCut M (fun f => f ∈ T.dualIn d_e) := by
      rw [hcut]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd_path)
    rw [mem_faceCut_iff] at hd_cut
    have h1 : faceOf M d ∈ T.dualIn d_e := hsub_f (hv.2 d rfl)
    have h2 : faceOf M (M.σ d) ∈ T.dualIn d_e := hsub_f (hv.2 (M.σ d) (M.src_σ d))
    rw [faceOf_σ_eq_faceOf_α] at h2
    exact (hd_cut.mp h1) h2

/-- Lipton-Tarjan Fundamental Cycle Lemma on a triangulated connected planar dart map. -/
theorem triangulated_cycle_separator (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV3 : 3 ≤ Fintype.card M.V)
    (htri : ∀ d : M.D, orbitLen M.φ d ≤ 3)
    (w : M.V → ℝ) (hw0 : ∀ v : M.V, 0 ≤ w v) (hw_max : ∀ v : M.V, w v ≤ 2 / 3)
    (hw1 : ∑ v : M.V, w v ≤ 1) :
    ∃ d_e : M.D, ¬ T.inTree d_e ∧
      (∑ v ∈ T.vertsIn d_e, w v) ≤ 2 / 3 ∧
      (∑ v ∈ T.vertsIn (M.α d_e), w v) ≤ 2 / 3 := by
  classical
  have hV2 : 2 ≤ Fintype.card M.V := by omega
  have : Finite (Quot M.SameFace) := Finite.of_surjective _ Quot.exists_rep
  cases nonempty_fintype (Quot M.SameFace)
  let inFin (d : M.D) : Finset (Quot M.SameFace) := Finset.univ.filter (fun f => f ∈ T.dualIn d)
  -- Helper: strong induction on `(inFin d_e).card` when `2 / 3 < ∑ v ∈ T.vertsIn d_e, w v`.
  have hwalk : ∀ m : ℕ, ∀ d_e : M.D, ¬ T.inTree d_e → (inFin d_e).card = m →
      (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn d_e, w v →
      ∃ d_s : M.D, ¬ T.inTree d_s ∧
        (∑ v ∈ T.vertsIn d_s, w v) ≤ 2 / 3 ∧
        (∑ v ∈ T.vertsIn (M.α d_s), w v) ≤ 2 / 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro d_e hnt_e hm hheavy
      -- Helper: any dart `d` with `faceOf M d = faceOf M d_e` is one of `d_e`, `M.φ d_e`, `(M.φ^2) d_e`.
      have hface_mem : ∀ d : M.D, faceOf M d = faceOf M d_e →
          d = d_e ∨ d = M.φ d_e ∨ d = (M.φ ^ 2) d_e := by
        intro d hd
        have hsf : M.SameFace d_e d := (faceOf_eq_iff M d_e d).mp hd.symm
        rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d_e d).mp hsf with ⟨k, hk, rfl⟩
        have hle3 : orbitLen M.φ d_e ≤ 3 := htri d_e
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr rfl)
      have hchild_lt : ∀ d_c : M.D, ¬ T.inTree d_c → faceOf M d_c = faceOf M d_e → d_c ≠ d_e →
          (inFin (M.α d_c)).card < m := by
        intro d_c hnt_c hsf_c hne_c
        have ⟨hsub, hnot⟩ := dualIn_child_subset T hP hconn hV2 d_e d_c hnt_e hnt_c hsf_c hne_c
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro f hf
          simp only [inFin, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hsub hf
        · intro heq
          have hmem : faceOf M d_e ∈ inFin d_e := by
            simp only [inFin, Finset.mem_filter, Finset.mem_univ, true_and]
            exact T.face_mem_dualIn d_e
          rw [← heq] at hmem
          simp only [inFin, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hnot hmem
      -- Helper: for any subset `S : Finset M.V` disjoint from `T.vertsIn d_e`, `∑ v ∈ S, w v ≤ 1 - W(vertsIn d_e)`.
      have hdisj_sum_le : ∀ S : Finset M.V, Disjoint S (T.vertsIn d_e) →
          ∑ v ∈ S, w v ≤ 1 - ∑ v ∈ T.vertsIn d_e, w v := by
        intro S hdisj
        have hadd : (∑ v ∈ S, w v) + (∑ v ∈ T.vertsIn d_e, w v) =
            ∑ v ∈ S ∪ T.vertsIn d_e, w v := (Finset.sum_union hdisj).symm
        have hle : ∑ v ∈ S ∪ T.vertsIn d_e, w v ≤ ∑ v : M.V, w v :=
          Finset.sum_le_univ_sum_of_nonneg hw0
        linarith
      -- Check the face length `orbitLen M.φ d_e ∈ {1, 2, 3}`!
      have hL_pos : 0 < orbitLen M.φ d_e := orbitLen_pos M.φ d_e
      have hL_le : orbitLen M.φ d_e ≤ 3 := htri d_e
      have hL_cases : orbitLen M.φ d_e = 1 ∨ orbitLen M.φ d_e = 2 ∨ orbitLen M.φ d_e = 3 := by omega
      rcases hL_cases with hL1 | hL2 | hL3
      · -- Case `L = 1`: `d_e` is the unique dart in `faceOf M d_e`, so `vertsIn d_e = ∅`!
        have hemp : T.vertsIn d_e = ∅ := by
          ext v
          simp only [Finset.notMem_empty, iff_false]
          intro hv
          obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
          have hd_in : faceOf M d ∈ T.dualIn d_e := ((T.mem_vertsIn_iff d_e v).mp hv).2 d hd_src
          by_cases hdf : faceOf M d = faceOf M d_e
          · have hsf : M.SameFace d_e d := (faceOf_eq_iff M d_e d).mp hdf.symm
            rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d_e d).mp hsf with ⟨k, hk, rfl⟩
            have hk0 : k = 0 := by omega
            subst hk0
            exact ((T.mem_vertsIn_iff d_e v).mp hv).1 (hd_src ▸ T.src_mem_cycleSep d_e)
          · obtain ⟨d_c, _, hne_c, hsf_c, _⟩ := dualIn_mem_child_of_ne T d_e hd_in hdf
            have hsf' : M.SameFace d_e d_c := (faceOf_eq_iff M d_e d_c).mp hsf_c.symm
            rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d_e d_c).mp hsf' with ⟨k, hk, rfl⟩
            have hk0 : k = 0 := by omega
            subst hk0
            exact hne_c rfl
        rw [hemp, Finset.sum_empty] at hheavy
        linarith
      · -- Case `L = 2`: `faceOf M d_e = {d_e, d_b}` where `d_b = M.φ d_e` has `src d_b = src (M.α d_e)`!
        let d_b := M.φ d_e
        have hdb_face : faceOf M d_b = faceOf M d_e := (faceOf_eq_iff M d_b d_e).mpr
          (sameOrbit_symm M.φ ⟨1, by simp [d_b]⟩)
        have hdb_ne : d_b ≠ d_e := by
          simpa [d_b] using pow_ne_self_of_lt_orbitLen M.φ d_e (k := 1) (by omega) (by omega)
        have hdb_src : M.src d_b = M.src (M.α d_e) := by
          have hinv : M.φ⁻¹ d_e = d_b := by
            apply M.φ.injective
            rw [perm_apply_inv]
            change d_e = (M.φ ^ 2) d_e
            rw [← hL2]
            exact (pow_orbitLen_eq_self M.φ d_e).symm
          rw [← hinv, dm_φ_inv_apply, M.src_σ]
        have hface2 : ∀ d : M.D, faceOf M d = faceOf M d_e → d = d_e ∨ d = d_b := by
          intro d hd
          have hsf : M.SameFace d_e d := (faceOf_eq_iff M d_e d).mp hd.symm
          rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d_e d).mp hsf with ⟨k, hk, rfl⟩
          have hk2 : k = 0 ∨ k = 1 := by omega
          rcases hk2 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by simp [d_b])
        by_cases htb : T.inTree d_b
        · -- No child co-tree dart! So `vertsIn d_e = ∅`.
          have hemp : T.vertsIn d_e = ∅ := by
            ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
            obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
            have hd_in : faceOf M d ∈ T.dualIn d_e := ((T.mem_vertsIn_iff d_e v).mp hv).2 d hd_src
            by_cases hdf : faceOf M d = faceOf M d_e
            · rcases hface2 d hdf with hd_eq | hd_eq
              · rw [hd_eq] at hd_src
                exact ((T.mem_vertsIn_iff d_e v).mp hv).1 (hd_src ▸ T.src_mem_cycleSep d_e)
              · rw [hd_eq] at hd_src
                exact ((T.mem_vertsIn_iff d_e v).mp hv).1 (hd_src ▸ hdb_src ▸ T.src_α_mem_cycleSep d_e)
            · obtain ⟨d_c, hnt_c, hne_c, hsf_c, _⟩ := dualIn_mem_child_of_ne T d_e hd_in hdf
              rcases hface2 d_c hsf_c with h | h
              · exact hne_c h
              · exact hnt_c (h ▸ htb)
          rw [hemp, Finset.sum_empty] at hheavy; linarith
        · -- Single child co-tree dart `e₁ := M.α d_b`!
          let e₁ := M.α d_b
          have hnt_e1 : ¬ T.inTree e₁ := fun h => htb ((T.inTree_α d_b).mp h)
          by_cases hheavy1 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn e₁, w v
          · exact ih (inFin e₁).card (hchild_lt d_b htb hdb_face hdb_ne) e₁ hnt_e1 rfl hheavy1
          · refine ⟨e₁, hnt_e1, not_lt.mp hheavy1, ?_⟩
            have hdisj : Disjoint (T.vertsIn (M.α e₁)) (T.vertsIn d_e) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
              have h1 := ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).2 d hd_src
              have h2 := ((T.mem_vertsIn_iff d_e v).mp hv2).2 d hd_src
              have hnot1 : faceOf M d ∉ T.dualIn e₁ :=
                (T.dualIn_partition hP hconn hV2 e₁ hnt_e1 (faceOf M d)).mp h1
              by_cases hdf : faceOf M d = faceOf M d_e
              · rcases hface2 d hdf with hd_eq | hd_eq
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ T.src_mem_cycleSep d_e)
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ hdb_src ▸ T.src_α_mem_cycleSep d_e)
              · obtain ⟨d_c, hnt_c, hne_c, hsf_c, hin_c⟩ := dualIn_mem_child_of_ne T d_e h2 hdf
                rcases hface2 d_c hsf_c with h | h
                · exact hne_c h
                · rw [h] at hin_c; exact hnot1 hin_c
            have hle := hdisj_sum_le (T.vertsIn (M.α e₁)) hdisj
            linarith
      · -- Case `L = 3`: `faceOf M d_e = {d_e, d_b, d_c}` with `d_b = M.φ d_e`, `d_c = (M.φ ^ 2) d_e`.
        let d_b := M.φ d_e
        let d_c := (M.φ ^ 2) d_e
        have hdb_face : faceOf M d_b = faceOf M d_e :=
          (faceOf_eq_iff M d_b d_e).mpr (sameOrbit_symm M.φ ⟨1, by simp [d_b]⟩)
        have hdc_face : faceOf M d_c = faceOf M d_e :=
          (faceOf_eq_iff M d_c d_e).mpr (sameOrbit_symm M.φ ⟨2, rfl⟩)
        have hdb_ne : d_b ≠ d_e := by
          simpa [d_b] using pow_ne_self_of_lt_orbitLen M.φ d_e (k := 1) (by omega) (by omega)
        have hdc_ne : d_c ≠ d_e := pow_ne_self_of_lt_orbitLen M.φ d_e (by omega) (by omega)
        have hbc_ne : d_b ≠ d_c := by
          intro h
          have : (1 : ℕ) = 2 := pow_inj_of_lt_orbitLen M.φ d_e (by omega) (by omega)
            (by simpa [d_b, d_c] using h)
          omega
        -- Endpoint identities around the triangle `d_e → d_b → d_c`:
        have hφ_dc : M.φ d_c = d_e := by
          change (M.φ ^ 3) d_e = d_e
          rw [← hL3]; exact pow_orbitLen_eq_self M.φ d_e
        have hsrc_dc : M.src d_c = M.src (M.α d_e) := by
          have hinv : M.φ⁻¹ d_e = d_c := by apply M.φ.injective; rw [perm_apply_inv, hφ_dc]
          rw [← hinv, dm_φ_inv_apply, M.src_σ]
        have hsrc_αdb : M.src (M.α d_b) = M.src d_e := by
          have hinv : M.φ⁻¹ d_b = d_e := by apply M.φ.injective; rw [perm_apply_inv]
          rw [← M.src_σ (M.α d_b), ← dm_φ_inv_apply, hinv]
        have hsrc_αdc : M.src (M.α d_c) = M.src d_b := by
          have hinv : M.φ⁻¹ d_c = d_b := by
            apply M.φ.injective; rw [perm_apply_inv]; dsimp only [d_b, d_c]; rw [pow_two]; rfl
          have : M.src (M.σ (M.α d_c)) = M.src d_b := by rw [← dm_φ_inv_apply, hinv]
          rw [M.src_σ] at this
          exact this
        let z := M.src d_b
        by_cases htb : T.inTree d_b <;> by_cases htc : T.inTree d_c
        · -- Subcase 3a: BOTH `d_b, d_c ∈ T` → `vertsIn d_e ⊆ {z}`, so `W(vertsIn d_e) ≤ w z ≤ 2/3`!
          have hsub_z : T.vertsIn d_e ⊆ {z} := by
            intro v hv
            rw [Finset.mem_singleton]
            obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
            have hd_in : faceOf M d ∈ T.dualIn d_e := ((T.mem_vertsIn_iff d_e v).mp hv).2 d hd_src
            by_cases hdf : faceOf M d = faceOf M d_e
            · rcases hface_mem d hdf with hd_eq | hd_eq | hd_eq
              · rw [hd_eq] at hd_src
                exact (((T.mem_vertsIn_iff d_e v).mp hv).1 (hd_src ▸ T.src_mem_cycleSep d_e)).elim
              · rw [hd_eq] at hd_src
                exact hd_src.symm
              · rw [hd_eq] at hd_src
                exact (((T.mem_vertsIn_iff d_e v).mp hv).1 (hd_src ▸ hsrc_dc ▸ T.src_α_mem_cycleSep d_e)).elim
            · obtain ⟨d', hnt', hne', hsf', _⟩ := dualIn_mem_child_of_ne T d_e hd_in hdf
              rcases hface_mem d' hsf' with h | h | h
              · exact (hne' h).elim
              · exact (hnt' (h ▸ htb)).elim
              · exact (hnt' (h ▸ htc)).elim
          have hle : ∑ v ∈ T.vertsIn d_e, w v ≤ w z := by
            calc ∑ v ∈ T.vertsIn d_e, w v ≤ ∑ v ∈ ({z} : Finset M.V), w v :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_z (fun _ _ _ => hw0 _)
              _ = w z := Finset.sum_singleton _ _
          have := hw_max z
          linarith
        · -- Subcase 3b: `d_b ∈ T`, `d_c ∉ T` → single child `e₁ := M.α d_c`!
          let e₁ := M.α d_c
          have hnt_e1 : ¬ T.inTree e₁ := fun h => htc ((T.inTree_α d_c).mp h)
          by_cases hheavy1 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn e₁, w v
          · exact ih (inFin e₁).card (hchild_lt d_c htc hdc_face hdc_ne) e₁ hnt_e1 rfl hheavy1
          · refine ⟨e₁, hnt_e1, not_lt.mp hheavy1, ?_⟩
            have hdisj : Disjoint (T.vertsIn (M.α e₁)) (T.vertsIn d_e) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
              have h1 := ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).2 d hd_src
              have h2 := ((T.mem_vertsIn_iff d_e v).mp hv2).2 d hd_src
              have hnot1 : faceOf M d ∉ T.dualIn e₁ :=
                (T.dualIn_partition hP hconn hV2 e₁ hnt_e1 (faceOf M d)).mp h1
              by_cases hdf : faceOf M d = faceOf M d_e
              · rcases hface_mem d hdf with hd_eq | hd_eq | hd_eq
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ T.src_mem_cycleSep d_e)
                · rw [hd_eq] at hd_src
                  have hz_sep : z ∈ T.cycleSep (M.α e₁) := by
                    dsimp only [e₁, z]; rw [M.α_invol, ← hsrc_αdc]; exact T.src_α_mem_cycleSep d_c
                  exact ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).1 (hd_src ▸ hz_sep)
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ hsrc_dc ▸ T.src_α_mem_cycleSep d_e)
              · obtain ⟨d', hnt', hne', hsf', hin'⟩ := dualIn_mem_child_of_ne T d_e h2 hdf
                rcases hface_mem d' hsf' with h | h | h
                · exact hne' h
                · exact hnt' (h ▸ htb)
                · rw [h] at hin'; exact hnot1 hin'
            have hle := hdisj_sum_le (T.vertsIn (M.α e₁)) hdisj
            linarith
        · -- Subcase 3c: `d_b ∉ T`, `d_c ∈ T` → single child `e₁ := M.α d_b`!
          let e₁ := M.α d_b
          have hnt_e1 : ¬ T.inTree e₁ := fun h => htb ((T.inTree_α d_b).mp h)
          by_cases hheavy1 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn e₁, w v
          · exact ih (inFin e₁).card (hchild_lt d_b htb hdb_face hdb_ne) e₁ hnt_e1 rfl hheavy1
          · refine ⟨e₁, hnt_e1, not_lt.mp hheavy1, ?_⟩
            have hdisj : Disjoint (T.vertsIn (M.α e₁)) (T.vertsIn d_e) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
              have h1 := ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).2 d hd_src
              have h2 := ((T.mem_vertsIn_iff d_e v).mp hv2).2 d hd_src
              have hnot1 : faceOf M d ∉ T.dualIn e₁ :=
                (T.dualIn_partition hP hconn hV2 e₁ hnt_e1 (faceOf M d)).mp h1
              by_cases hdf : faceOf M d = faceOf M d_e
              · rcases hface_mem d hdf with hd_eq | hd_eq | hd_eq
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ T.src_mem_cycleSep d_e)
                · rw [hd_eq] at hd_src
                  have hz_sep : z ∈ T.cycleSep (M.α e₁) := by
                    dsimp only [e₁, z]; rw [M.α_invol]; exact T.src_mem_cycleSep d_b
                  exact ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).1 (hd_src ▸ hz_sep)
                · rw [hd_eq] at hd_src
                  exact ((T.mem_vertsIn_iff d_e v).mp hv2).1 (hd_src ▸ hsrc_dc ▸ T.src_α_mem_cycleSep d_e)
              · obtain ⟨d', hnt', hne', hsf', hin'⟩ := dualIn_mem_child_of_ne T d_e h2 hdf
                rcases hface_mem d' hsf' with h | h | h
                · exact hne' h
                · rw [h] at hin'; exact hnot1 hin'
                · exact hnt' (h ▸ htc)
            have hle := hdisj_sum_le (T.vertsIn (M.α e₁)) hdisj
            linarith
        · -- Subcase 3d: BOTH `d_b ∉ T` and `d_c ∉ T` → two children `e₁ := M.α d_b`, `e₂ := M.α d_c`!
          let e₁ := M.α d_b
          let e₂ := M.α d_c
          have hnt_e1 : ¬ T.inTree e₁ := fun h => htb ((T.inTree_α d_b).mp h)
          have hnt_e2 : ¬ T.inTree e₂ := fun h => htc ((T.inTree_α d_c).mp h)
          have hsub1 : T.vertsIn e₁ ⊆ T.vertsIn d_e :=
            vertsIn_child_subset T hP hconn hV2 d_e d_b hnt_e htb hdb_face hdb_ne
          have hsub2 : T.vertsIn e₂ ⊆ T.vertsIn d_e :=
            vertsIn_child_subset T hP hconn hV2 d_e d_c hnt_e htc hdc_face hdc_ne
          have hdisj12 : Disjoint (T.vertsIn e₁) (T.vertsIn e₂) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            obtain ⟨d, hd_src⟩ := exists_dart_at_of_connected M hconn hV2 v
            exact dualIn_children_disjoint T hP hconn hV2 d_e d_b d_c hnt_e htb htc
              hdb_face hdc_face hdb_ne hdc_ne hbc_ne (faceOf M d)
              ⟨((T.mem_vertsIn_iff e₁ v).mp hv1).2 d hd_src,
               ((T.mem_vertsIn_iff e₂ v).mp hv2).2 d hd_src⟩
          have hsum12 : (∑ v ∈ T.vertsIn e₁, w v) + (∑ v ∈ T.vertsIn e₂, w v) ≤
              ∑ v ∈ T.vertsIn d_e, w v := by
            rw [← Finset.sum_union hdisj12]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2)
              (fun _ _ _ => hw0 _)
          -- Check `T.vertsIn (M.α e₁) ⊆ (Finset.univ \ T.vertsIn d_e) ∪ T.vertsIn e₂` and symmetric!
          have hout1_sub : T.vertsIn (M.α e₁) ⊆ (Finset.univ \ T.vertsIn d_e) ∪ T.vertsIn e₂ := by
            intro v hv1
            rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hve : v ∈ T.vertsIn d_e
            · right
              rw [T.mem_vertsIn_iff]
              have hv1_not : v ∉ T.cycleSep d_b := by
                have := ((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).1
                dsimp only [e₁] at this; rw [M.α_invol] at this; exact this
              have hve_not : v ∉ T.cycleSep d_e := ((T.mem_vertsIn_iff d_e v).mp hve).1
              refine ⟨?_, ?_⟩
              · intro hv_sep2
                have htri_sep : T.cycleSep e₂ ⊆ T.cycleSep d_e ∪ T.cycleSep d_b := by
                  rw [T.cycleSep_symm]
                  dsimp only [RootedTree.cycleSep]
                  rw [hsrc_dc, hsrc_αdc, hsrc_αdb]
                  have htr := T.pathVerts_triangle (M.src d_e) (M.src (M.α d_e)) (M.src d_b)
                  intro u hu
                  have hu' := htr hu
                  rw [Finset.mem_union, T.pathVerts_comm (M.src d_e) (M.src d_b)] at hu'
                  exact Finset.mem_union.mpr hu'
                have hmem := htri_sep hv_sep2
                rw [Finset.mem_union] at hmem
                rcases hmem with h | h
                · exact hve_not h
                · exact hv1_not h
              · intro d hd_src
                have hd_in := ((T.mem_vertsIn_iff d_e v).mp hve).2 d hd_src
                have hd_out1 : faceOf M d ∉ T.dualIn e₁ :=
                  (T.dualIn_partition hP hconn hV2 e₁ hnt_e1 (faceOf M d)).mp
                    (((T.mem_vertsIn_iff (M.α e₁) v).mp hv1).2 d hd_src)
                by_cases hdf : faceOf M d = faceOf M d_e
                · exfalso
                  rcases hface_mem d hdf with hd_eq | hd_eq | hd_eq
                  · rw [hd_eq] at hd_src
                    exact hve_not (hd_src ▸ T.src_mem_cycleSep d_e)
                  · rw [hd_eq] at hd_src
                    exact hv1_not (hd_src ▸ T.src_mem_cycleSep d_b)
                  · rw [hd_eq] at hd_src
                    exact hve_not (hd_src ▸ hsrc_dc ▸ T.src_α_mem_cycleSep d_e)
                · obtain ⟨d', hnt', hne', hsf', hin'⟩ := dualIn_mem_child_of_ne T d_e hd_in hdf
                  rcases hface_mem d' hsf' with h | h | h
                  · exact (hne' h).elim
                  · rw [h] at hin'; exact (hd_out1 hin').elim
                  · rw [h] at hin'; exact hin'
            · exact Or.inl ⟨Finset.mem_univ v, hve⟩
          have hout2_sub : T.vertsIn (M.α e₂) ⊆ (Finset.univ \ T.vertsIn d_e) ∪ T.vertsIn e₁ := by
            intro v hv2
            rw [Finset.mem_union, Finset.mem_sdiff]
            by_cases hve : v ∈ T.vertsIn d_e
            · right
              rw [T.mem_vertsIn_iff]
              have hv2_not : v ∉ T.cycleSep d_c := by
                have := ((T.mem_vertsIn_iff (M.α e₂) v).mp hv2).1
                dsimp only [e₂] at this; rw [M.α_invol] at this; exact this
              have hve_not : v ∉ T.cycleSep d_e := ((T.mem_vertsIn_iff d_e v).mp hve).1
              refine ⟨?_, ?_⟩
              · intro hv_sep1
                have htri_sep : T.cycleSep e₁ ⊆ T.cycleSep d_e ∪ T.cycleSep d_c := by
                  rw [T.cycleSep_symm]
                  dsimp only [RootedTree.cycleSep]
                  rw [hsrc_αdb, hsrc_dc, hsrc_αdc]
                  have htr := T.pathVerts_triangle (M.src (M.α d_e)) (M.src d_e) (M.src d_b)
                  intro u hu
                  rw [T.pathVerts_comm] at hu
                  have hu' := htr hu
                  rw [Finset.mem_union, T.pathVerts_comm (M.src (M.α d_e)) (M.src d_e)] at hu'
                  exact Finset.mem_union.mpr hu'
                have hmem := htri_sep hv_sep1
                rw [Finset.mem_union] at hmem
                rcases hmem with h | h
                · exact hve_not h
                · exact hv2_not h
              · intro d hd_src
                have hd_in := ((T.mem_vertsIn_iff d_e v).mp hve).2 d hd_src
                have hd_out2 : faceOf M d ∉ T.dualIn e₂ :=
                  (T.dualIn_partition hP hconn hV2 e₂ hnt_e2 (faceOf M d)).mp
                    (((T.mem_vertsIn_iff (M.α e₂) v).mp hv2).2 d hd_src)
                by_cases hdf : faceOf M d = faceOf M d_e
                · exfalso
                  rcases hface_mem d hdf with hd_eq | hd_eq | hd_eq
                  · rw [hd_eq] at hd_src
                    exact hve_not (hd_src ▸ T.src_mem_cycleSep d_e)
                  · rw [hd_eq] at hd_src
                    exact hv2_not (hd_src ▸ hsrc_αdc ▸ T.src_α_mem_cycleSep d_c)
                  · rw [hd_eq] at hd_src
                    exact hve_not (hd_src ▸ hsrc_dc ▸ T.src_α_mem_cycleSep d_e)
                · obtain ⟨d', hnt', hne', hsf', hin'⟩ := dualIn_mem_child_of_ne T d_e hd_in hdf
                  rcases hface_mem d' hsf' with h | h | h
                  · exact (hne' h).elim
                  · rw [h] at hin'; exact hin'
                  · rw [h] at hin'; exact (hd_out2 hin').elim
            · exact Or.inl ⟨Finset.mem_univ v, hve⟩
          have hcomp_sum : ∑ v ∈ Finset.univ \ T.vertsIn d_e, w v ≤ 1 - ∑ v ∈ T.vertsIn d_e, w v :=
            hdisj_sum_le (Finset.univ \ T.vertsIn d_e) Finset.sdiff_disjoint
          by_cases hcmp : ∑ v ∈ T.vertsIn e₂, w v ≤ ∑ v ∈ T.vertsIn e₁, w v
          · by_cases hheavy1 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn e₁, w v
            · exact ih (inFin e₁).card (hchild_lt d_b htb hdb_face hdb_ne) e₁ hnt_e1 rfl hheavy1
            · refine ⟨e₁, hnt_e1, not_lt.mp hheavy1, ?_⟩
              have hle_out1 : ∑ v ∈ T.vertsIn (M.α e₁), w v ≤
                  (∑ v ∈ Finset.univ \ T.vertsIn d_e, w v) + (∑ v ∈ T.vertsIn e₂, w v) := by
                calc ∑ v ∈ T.vertsIn (M.α e₁), w v
                    ≤ ∑ v ∈ (Finset.univ \ T.vertsIn d_e) ∪ T.vertsIn e₂, w v :=
                      Finset.sum_le_sum_of_subset_of_nonneg hout1_sub (fun _ _ _ => hw0 _)
                  _ ≤ (∑ v ∈ Finset.univ \ T.vertsIn d_e, w v) + (∑ v ∈ T.vertsIn e₂, w v) := by
                      have h := Finset.sum_union_inter (s₁ := Finset.univ \ T.vertsIn d_e)
                        (s₂ := T.vertsIn e₂) (f := w)
                      have hnn : 0 ≤ ∑ v ∈ (Finset.univ \ T.vertsIn d_e) ∩ T.vertsIn e₂, w v :=
                        Finset.sum_nonneg (fun _ _ => hw0 _)
                      linarith
              linarith
          · by_cases hheavy2 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn e₂, w v
            · exact ih (inFin e₂).card (hchild_lt d_c htc hdc_face hdc_ne) e₂ hnt_e2 rfl hheavy2
            · refine ⟨e₂, hnt_e2, not_lt.mp hheavy2, ?_⟩
              have hle_out2 : ∑ v ∈ T.vertsIn (M.α e₂), w v ≤
                  (∑ v ∈ Finset.univ \ T.vertsIn d_e, w v) + (∑ v ∈ T.vertsIn e₁, w v) := by
                calc ∑ v ∈ T.vertsIn (M.α e₂), w v
                    ≤ ∑ v ∈ (Finset.univ \ T.vertsIn d_e) ∪ T.vertsIn e₁, w v :=
                      Finset.sum_le_sum_of_subset_of_nonneg hout2_sub (fun _ _ _ => hw0 _)
                  _ ≤ (∑ v ∈ Finset.univ \ T.vertsIn d_e, w v) + (∑ v ∈ T.vertsIn e₁, w v) := by
                      have h := Finset.sum_union_inter (s₁ := Finset.univ \ T.vertsIn d_e)
                        (s₂ := T.vertsIn e₁) (f := w)
                      have hnn : 0 ≤ ∑ v ∈ (Finset.univ \ T.vertsIn d_e) ∩ T.vertsIn e₁, w v :=
                        Finset.sum_nonneg (fun _ _ => hw0 _)
                      linarith
              linarith
  -- Start the walk from any co-tree dart `d₀`!
  obtain ⟨d₀, hnt₀⟩ := exists_coTree_dart_of_triangulated T hP hconn hV3 htri
  by_cases h1 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn d₀, w v
  · exact hwalk (inFin d₀).card d₀ hnt₀ rfl h1
  · by_cases h2 : (2 : ℝ) / 3 < ∑ v ∈ T.vertsIn (M.α d₀), w v
    · exact hwalk (inFin (M.α d₀)).card (M.α d₀) (fun h => hnt₀ ((T.inTree_α d₀).mp h)) rfl h2
    · exact ⟨d₀, hnt₀, not_lt.mp h1, not_lt.mp h2⟩

/-- General Fundamental Cycle Separator on ANY connected planar dart map with `|V| ≥ 3`
    and a rooted spanning tree `T` of depth at most `r`. -/
theorem planar_cycle_separator (T : RootedTree M r₀)
    (hP : M.IsPlanar) (hconn : ∀ u v : M.V, M.SameComp u v) (hV3 : 3 ≤ Fintype.card M.V)
    (r : ℕ) (hdepth : ∀ v : M.V, T.depth v ≤ r)
    (w : M.V → ℝ) (hw0 : ∀ v : M.V, 0 ≤ w v) (hw_max : ∀ v : M.V, w v ≤ 2 / 3)
    (hw1 : ∑ v : M.V, w v ≤ 1) :
    ∃ S : Finset M.V,
      (S.erase r₀).card ≤ 2 * r ∧
      ∀ C : Finset M.V, M.IsComponentAfterDelete S C → (∑ v ∈ C, w v) ≤ 2 / 3 := by
  classical
  obtain ⟨M_tri, eV, ι, hP_tri, _, hι_α, hι_src, htri⟩ := exists_triangulated_supermap M hP
  have hadj_lift : ∀ u v : M.V, M.Adj u v → M_tri.Adj (eV.symm u) (eV.symm v) := by
    rintro u v ⟨d, rfl, rfl⟩
    refine ⟨ι d, ?_, ?_⟩
    · apply eV.injective; rw [hι_src, eV.apply_symm_apply]
    · apply eV.injective; rw [hι_α, hι_src, eV.apply_symm_apply]
  have hconn_tri : ∀ u v : M_tri.V, M_tri.SameComp u v := by
    intro u v
    have hsc := hconn (eV u) (eV v)
    have hlift : ∀ a b : M.V, M.SameComp a b → M_tri.SameComp (eV.symm a) (eV.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact dm_sameComp_refl M_tri _
      | tail _ hstep ih =>
        exact dm_sameComp_trans M_tri ih (Relation.ReflTransGen.single (hadj_lift _ _ hstep))
    simpa using hlift (eV u) (eV v) hsc
  have hV3_tri : 3 ≤ Fintype.card M_tri.V := by
    rw [Fintype.card_congr eV]; exact hV3
  let r₀' : M_tri.V := eV.symm r₀
  let T' : RootedTree M_tri r₀' :=
    { depth := fun v => T.depth (eV v)
      depth_root := by simp [r₀', T.depth_root]
      parentDart := fun v hv =>
        ι (T.parentDart (eV v) (fun h => hv (eV.injective (h.trans (eV.apply_symm_apply r₀).symm))))
      parentDart_src := fun v hv => by
        apply eV.injective
        rw [hι_src, T.parentDart_src]
      depth_parent_lt := fun v hv => by
        rw [hι_α, hι_src]
        exact T.depth_parent_lt (eV v) _ }
  let w' : M_tri.V → ℝ := fun v => w (eV v)
  have hw1' : ∑ v : M_tri.V, w' v ≤ 1 := by
    have hsum : ∑ v : M_tri.V, w (eV v) = ∑ v : M.V, w v :=
      Fintype.sum_equiv eV _ _ (fun _ => rfl)
    exact hsum.symm ▸ hw1
  obtain ⟨d_e, hnt_e, hW1, hW2⟩ :=
    triangulated_cycle_separator T' hP_tri hconn_tri hV3_tri htri w'
      (fun v => hw0 (eV v)) (fun v => hw_max (eV v)) hw1'
  let S_tri := T'.cycleSep d_e
  let S := S_tri.image eV
  refine ⟨S, ?_, ?_⟩
  · have hcard : (S.erase r₀).card = (S_tri.erase r₀').card := by
      refine Finset.card_bij (fun v _ => eV.symm v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_erase] at hv ⊢
        rcases Finset.mem_image.mp hv.2 with ⟨x, hx, rfl⟩
        rw [eV.symm_apply_apply]
        exact ⟨fun h => hv.1 (by rw [h, eV.apply_symm_apply]), hx⟩
      · intro a _ b _ h; exact eV.symm.injective h
      · intro x hx
        rw [Finset.mem_erase] at hx
        refine ⟨eV x, Finset.mem_erase.mpr ⟨fun h => hx.1 (eV.injective (h.trans (eV.apply_symm_apply r₀).symm)),
          Finset.mem_image.mpr ⟨x, hx.2, rfl⟩⟩, eV.symm_apply_apply x⟩
    rw [hcard]
    have hle := T'.pathVerts_erase_root_card_le (M_tri.src d_e) (M_tri.src (M_tri.α d_e))
    have hd1 : T'.depth (M_tri.src d_e) ≤ r := hdepth _
    have hd2 : T'.depth (M_tri.src (M_tri.α d_e)) ≤ r := hdepth _
    change ((T'.pathVerts (M_tri.src d_e) (M_tri.src (M_tri.α d_e))).erase r₀').card ≤ 2 * r
    omega
  · intro C hC
    rcases hC with ⟨_, u, huC, hiff⟩
    have hV2_tri : 2 ≤ Fintype.card M_tri.V := by omega
    have hu_notS : u ∉ S := ((hiff u).mp huC).1
    have hu'_notS : eV.symm u ∉ S_tri := fun h =>
      hu_notS (Finset.mem_image.mpr ⟨eV.symm u, h, eV.apply_symm_apply u⟩)
    -- Every `v ∈ C` maps into the same side of `S_tri` in `M_tri` as `eV.symm u`!
    have hside : (∀ v ∈ C, eV.symm v ∈ T'.vertsIn d_e) ∨
        (∀ v ∈ C, eV.symm v ∈ T'.vertsIn (M_tri.α d_e)) := by
      rcases T'.mem_vertsIn_or_rev hP_tri hconn_tri hV2_tri d_e hnt_e hu'_notS with huIn | huOut
      · left
        intro v hvC
        have hreach := ((hiff v).mp hvC).2.2
        clear hvC
        induction hreach with
        | refl => exact huIn
        | @tail x y _ hstep ih =>
          have hy'_notS : eV.symm y ∉ S_tri := fun h =>
            hstep.2.1 (Finset.mem_image.mpr ⟨eV.symm y, h, eV.apply_symm_apply y⟩)
          rcases T'.mem_vertsIn_or_rev hP_tri hconn_tri hV2_tri d_e hnt_e hy'_notS with hyIn | hyOut
          · exact hyIn
          · exact (T'.no_adj_between_vertsIn_rev hP_tri hconn_tri hV2_tri d_e hnt_e ih hyOut
              (hadj_lift x y hstep.2.2)).elim
      · right
        intro v hvC
        have hreach := ((hiff v).mp hvC).2.2
        clear hvC
        induction hreach with
        | refl => exact huOut
        | @tail x y _ hstep ih =>
          have hy'_notS : eV.symm y ∉ S_tri := fun h =>
            hstep.2.1 (Finset.mem_image.mpr ⟨eV.symm y, h, eV.apply_symm_apply y⟩)
          rcases T'.mem_vertsIn_or_rev hP_tri hconn_tri hV2_tri d_e hnt_e hy'_notS with hyIn | hyOut
          · exact (T'.no_adj_between_vertsIn_rev hP_tri hconn_tri hV2_tri d_e hnt_e hyIn ih
              (hadj_lift y x (dm_adj_symm M hstep.2.2))).elim
          · exact hyOut
    have hsum_img : ∑ v ∈ C, w v = ∑ x ∈ C.image eV.symm, w' x := by
      rw [Finset.sum_image (fun a _ b _ h => eV.symm.injective h)]
      apply Finset.sum_congr rfl
      intro v _
      simp [w']
    rw [hsum_img]
    rcases hside with hIn | hOut
    · have hsub : C.image eV.symm ⊆ T'.vertsIn d_e := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact hIn v hv
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw0 _)) hW1
    · have hsub : C.image eV.symm ⊆ T'.vertsIn (M_tri.α d_e) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact hOut v hv
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw0 _)) hW2

end FundamentalCycleLemma

section BFSLayeringAndContraction

/-- Reachability in at most `k` steps in a dart map `M`. -/
def ReachIn (M : DartMap) : ℕ → M.V → M.V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachIn M k u v ∨ ∃ w : M.V, ReachIn M k u w ∧ M.Adj w v

lemma reachIn_mono (M : DartMap) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {u v : M.V}
    (hr : ReachIn M k₁ u v) : ReachIn M k₂ u v := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

lemma reachIn_imp_sameComp (M : DartMap) (k : ℕ) {u v : M.V} (h : ReachIn M k u v) :
    M.SameComp u v := by
  induction k generalizing v with
  | zero => rw [h]; exact dm_sameComp_refl M _
  | succ k ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact ih h
    · exact dm_sameComp_trans M (ih hw) (Relation.ReflTransGen.single hadj)

lemma sameComp_iff_exists_reachIn (M : DartMap) (u v : M.V) :
    M.SameComp u v ↔ ∃ k : ℕ, ReachIn M k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, Or.inr ⟨_, hk, hstep⟩⟩
  · rintro ⟨k, hk⟩
    exact reachIn_imp_sameComp M k hk

/-- BFS shortest-path distance from `v₀` in a connected dart map `M`. -/
noncomputable def bfsDist (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v)
    (v₀ v : M.V) : ℕ :=
  letI : DecidablePred (fun k => ReachIn M k v₀ v) := Classical.decPred _
  Nat.find ((sameComp_iff_exists_reachIn M v₀ v).mp (hconn v₀ v))

lemma bfsDist_spec (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v) (v₀ v : M.V) :
    ReachIn M (bfsDist M hconn v₀ v) v₀ v := by
  classical
  exact Nat.find_spec ((sameComp_iff_exists_reachIn M v₀ v).mp (hconn v₀ v))

lemma bfsDist_le_of_reachIn (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v)
    (v₀ v : M.V) {k : ℕ} (h : ReachIn M k v₀ v) : bfsDist M hconn v₀ v ≤ k := by
  classical
  exact Nat.find_min' ((sameComp_iff_exists_reachIn M v₀ v).mp (hconn v₀ v)) h

lemma bfsDist_zero_iff (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v) (v₀ v : M.V) :
    bfsDist M hconn v₀ v = 0 ↔ v = v₀ := by
  constructor
  · intro h0
    have hr := bfsDist_spec M hconn v₀ v
    rw [h0] at hr
    exact hr.symm
  · rintro rfl
    have hle := bfsDist_le_of_reachIn M hconn v v (k := 0) rfl
    omega

lemma bfsDist_adj_le (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v) (v₀ : M.V)
    {u v : M.V} (hadj : M.Adj u v) : bfsDist M hconn v₀ v ≤ bfsDist M hconn v₀ u + 1 :=
  bfsDist_le_of_reachIn M hconn v₀ v (Or.inr ⟨u, bfsDist_spec M hconn v₀ u, hadj⟩)

lemma bfsDist_exists_parent (M : DartMap) (hconn : ∀ u v : M.V, M.SameComp u v) (v₀ v : M.V)
    (hne : v ≠ v₀) :
    ∃ d : M.D, M.src d = v ∧ bfsDist M hconn v₀ (M.src (M.α d)) + 1 = bfsDist M hconn v₀ v := by
  classical
  have hpos : 0 < bfsDist M hconn v₀ v := by
    by_contra h0
    have hz : bfsDist M hconn v₀ v = 0 := by omega
    exact hne ((bfsDist_zero_iff M hconn v₀ v).mp hz)
  have hspec := bfsDist_spec M hconn v₀ v
  have hk : bfsDist M hconn v₀ v = (bfsDist M hconn v₀ v - 1) + 1 := by omega
  rw [hk] at hspec
  rcases hspec with hprev | ⟨w, hw, hadj⟩
  · have hle := bfsDist_le_of_reachIn M hconn v₀ v hprev
    omega
  · have hle_w : bfsDist M hconn v₀ w ≤ bfsDist M hconn v₀ v - 1 :=
      bfsDist_le_of_reachIn M hconn v₀ w hw
    have hge_w := bfsDist_adj_le M hconn v₀ hadj
    rcases dm_adj_symm M hadj with ⟨d, hd1, hd2⟩
    refine ⟨d, hd1, ?_⟩
    rw [hd2]
    omega

/-- Elementary arithmetic bound: `a^2 ≤ 4 * ∑_{d=0}^{⌊(a-1)/2⌋} (a - 2d)`. -/
lemma sq_le_four_mul_sum_step_two (a : ℕ) :
    a * a ≤ 4 * ∑ d ∈ Finset.range ((a + 1) / 2), (a - 2 * d) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    match a with
    | 0 => simp
    | 1 => simp
    | a + 2 =>
      have hdiv : (a + 2 + 1) / 2 = (a + 1) / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ']
      have hsimp : ∑ k ∈ Finset.range ((a + 1) / 2), (a + 2 - 2 * (k + 1)) =
          ∑ k ∈ Finset.range ((a + 1) / 2), (a - 2 * k) := by
        apply Finset.sum_congr rfl
        intro k _; omega
      rw [hsimp]
      have hzero : a + 2 - 2 * 0 = a + 2 := by omega
      rw [hzero]
      have hrec := ih a (by omega)
      nlinarith

/-- Lipton-Tarjan layer selection lemma: given layer sizes `f 0 = 1`, `f i = 0` for `i > h`,
    summing to `n > 0`, find `l₀ ≤ l₁ < l₂ ≤ h + 1` splitting at the median layer `l₁` with
    `f l₀ + f l₂ + 2 * (l₂ - l₀ - 1) ≤ 2 * sqrt 2 * sqrt n`. -/
lemma bfs_layer_choice (f : ℕ → ℕ) (h n : ℕ)
    (hf0 : f 0 = 1) (hf_hi : ∀ i, h < i → f i = 0)
    (hsum : ∑ i ∈ Finset.range (h + 1), f i = n) (hn : 0 < n) :
    ∃ l₀ l₁ l₂ : ℕ,
      l₀ ≤ l₁ ∧ l₁ < l₂ ∧ l₂ ≤ h + 1 ∧
      2 * (∑ i ∈ Finset.range l₁, f i) < n ∧
      n ≤ 2 * (∑ i ∈ Finset.range (l₁ + 1), f i) ∧
      ((f l₀ + f l₂ + 2 * (l₂ - l₀ - 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
  have hex1 : ∃ i : ℕ, n ≤ 2 * ∑ j ∈ Finset.range (i + 1), f j :=
    ⟨h, by rw [hsum]; omega⟩
  let l₁ := Nat.find hex1
  have hl1_ge : n ≤ 2 * ∑ j ∈ Finset.range (l₁ + 1), f j := Nat.find_spec hex1
  have hl1_le_h : l₁ ≤ h := Nat.find_min' hex1 (by rw [hsum]; omega)
  have hl1_lt : 2 * ∑ j ∈ Finset.range l₁, f j < n := by
    cases hl : l₁ with
    | zero => simp [hn]
    | succ l' =>
      have hmin := Nat.find_min hex1 (m := l') (by omega)
      omega
  -- Choose `l₀ ∈ Finset.range (l₁ + 1)` minimizing `f i + 2 * (l₁ - i)`.
  obtain ⟨l₀, hl₀_mem, hl₀_min⟩ := Finset.exists_min_image (Finset.range (l₁ + 1))
    (fun i => f i + 2 * (l₁ - i)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ l₁)⟩
  have hl₀_le : l₀ ≤ l₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₀_mem)
  let a := f l₀ + 2 * (l₁ - l₀)
  have ha_le : a ≤ 1 + 2 * l₁ := by
    have h0 := hl₀_min 0 (Finset.mem_range.mpr (Nat.zero_lt_succ l₁))
    dsimp only [a]
    omega
  -- Choose `l₂ ∈ Finset.Icc (l₁ + 1) (h + 1)` minimizing `f j + 2 * (j - l₁ - 1)`.
  have hIcc_ne : (Finset.Icc (l₁ + 1) (h + 1)).Nonempty :=
    ⟨h + 1, Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩⟩
  obtain ⟨l₂, hl₂_mem, hl₂_min⟩ := Finset.exists_min_image (Finset.Icc (l₁ + 1) (h + 1))
    (fun j => f j + 2 * (j - l₁ - 1)) hIcc_ne
  have hl₁_lt_l₂ : l₁ < l₂ := by have := (Finset.mem_Icc.mp hl₂_mem).1; omega
  have hl₂_le : l₂ ≤ h + 1 := (Finset.mem_Icc.mp hl₂_mem).2
  let b := f l₂ + 2 * (l₂ - l₁ - 1)
  have hb_le : b ≤ 2 * (h - l₁) := by
    have hh := hl₂_min (h + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    have hf_h1 : f (h + 1) = 0 := hf_hi (h + 1) (by omega)
    dsimp only [b]
    omega
  let k := ∑ i ∈ Finset.range (l₁ + 1), f i
  have hk_le_n : k ≤ n := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  -- Prove `a * a ≤ 4 * k`!
  have ha_sq : a * a ≤ 4 * k := by
    have h1 := sq_le_four_mul_sum_step_two a
    have h2 : ∑ d ∈ Finset.range ((a + 1) / 2), (a - 2 * d) ≤ k := by
      have hterm : ∀ d ∈ Finset.range ((a + 1) / 2), a - 2 * d ≤ f (l₁ - d) := by
        intro d hd
        have hd_lt : d < (a + 1) / 2 := Finset.mem_range.mp hd
        have hd_le : d ≤ l₁ := by omega
        have hmin := hl₀_min (l₁ - d) (Finset.mem_range.mpr (by omega))
        dsimp only [a] at hmin ⊢
        omega
      calc ∑ d ∈ Finset.range ((a + 1) / 2), (a - 2 * d)
          ≤ ∑ d ∈ Finset.range ((a + 1) / 2), f (l₁ - d) := Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.range (l₁ + 1), f i := by
            have himg : (Finset.range ((a + 1) / 2)).image (fun d => l₁ - d) ⊆ Finset.range (l₁ + 1) := by
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨d, hd, rfl⟩
              exact Finset.mem_range.mpr (by omega)
            have hinj : Set.InjOn (fun d => l₁ - d) (Finset.range ((a + 1) / 2) : Set ℕ) := by
              intro d1 hd1 d2 hd2 heq
              dsimp only at heq
              have h1' : d1 < (a + 1) / 2 := Finset.mem_range.mp hd1
              have h2' : d2 < (a + 1) / 2 := Finset.mem_range.mp hd2
              omega
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset himg
    omega
  -- Prove `b * b ≤ 4 * (n - k)`!
  have hb_sq : b * b ≤ 4 * (n - k) := by
    have h1 := sq_le_four_mul_sum_step_two b
    have htail : ∑ j ∈ Finset.Icc (l₁ + 1) h, f j = n - k := by
      have hdisj : Disjoint (Finset.range (l₁ + 1)) (Finset.Icc (l₁ + 1) h) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have := Finset.mem_range.mp hi1
        have := (Finset.mem_Icc.mp hi2).1
        omega
      have hunion : Finset.range (l₁ + 1) ∪ Finset.Icc (l₁ + 1) h = Finset.range (h + 1) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      have hadd := Finset.sum_union hdisj (f := f)
      rw [hunion, hsum] at hadd
      dsimp only [k]
      omega
    have h2 : ∑ d ∈ Finset.range ((b + 1) / 2), (b - 2 * d) ≤ n - k := by
      rw [← htail]
      have hterm : ∀ d ∈ Finset.range ((b + 1) / 2), b - 2 * d ≤ f (l₁ + 1 + d) := by
        intro d hd
        have hd_lt : d < (b + 1) / 2 := Finset.mem_range.mp hd
        have hmin := hl₂_min (l₁ + 1 + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        dsimp only [b] at hmin ⊢
        omega
      calc ∑ d ∈ Finset.range ((b + 1) / 2), (b - 2 * d)
          ≤ ∑ d ∈ Finset.range ((b + 1) / 2), f (l₁ + 1 + d) := Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.Icc (l₁ + 1) h, f j := by
            have himg : (Finset.range ((b + 1) / 2)).image (fun d => l₁ + 1 + d) ⊆
                Finset.Icc (l₁ + 1) h := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨d, hd, rfl⟩
              have hd_lt : d < (b + 1) / 2 := Finset.mem_range.mp hd
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hinj : Set.InjOn (fun d => l₁ + 1 + d) (Finset.range ((b + 1) / 2) : Set ℕ) := by
              intro d1 _ d2 _ heq; dsimp only at heq; omega
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset himg
    omega
  refine ⟨l₀, l₁, l₂, hl₀_le, hl₁_lt_l₂, hl₂_le, hl1_lt, hl1_ge, ?_⟩
  have hsum_ab : f l₀ + f l₂ + 2 * (l₂ - l₀ - 1) = a + b := by
    dsimp only [a, b]; omega
  rw [hsum_ab, Nat.cast_add]
  have ha_real : (a : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    have hsq : (a : ℝ) ^ 2 ≤ (2 * Real.sqrt (k : ℝ)) ^ 2 := by
      have hcast : ((a * a : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast ha_sq
      have hmul : (2 * Real.sqrt (k : ℝ)) ^ 2 = 4 * (k : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
      rw [hmul]
      push_cast at hcast
      linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt (k : ℝ) := by positivity
    nlinarith [sq_nonneg ((a : ℝ) - 2 * Real.sqrt (k : ℝ)), Nat.cast_nonneg (α := ℝ) a]
  have hb_real : (b : ℝ) ≤ 2 * Real.sqrt ((n - k : ℕ) : ℝ) := by
    have hsq : (b : ℝ) ^ 2 ≤ (2 * Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 := by
      have hcast : ((b * b : ℕ) : ℝ) ≤ ((4 * (n - k) : ℕ) : ℝ) := by exact_mod_cast hb_sq
      have hmul : (2 * Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 = 4 * ((n - k : ℕ) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hmul]
      push_cast at hcast
      linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt ((n - k : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg ((b : ℝ) - 2 * Real.sqrt ((n - k : ℕ) : ℝ)), Nat.cast_nonneg (α := ℝ) b]
  have hcs : Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    have hkn : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
      have : k + (n - k) = n := Nat.add_sub_of_le hk_le_n
      exact_mod_cast this
    have hsq_lhs : (Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ)) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
      have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n - k))
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have hdiff := sq_nonneg (Real.sqrt (k : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ))
      rw [mul_pow, h3, h4]
      nlinarith
    have hnonneg_r : 0 ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
    have hnonneg_l : 0 ≤ Real.sqrt (k : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) := by positivity
    nlinarith
  linarith

/-- Contract all vertices of depth `≤ l₀` into a single root `r_mid`, keeping all vertices of
    depth `> l₀` intact with a rooted spanning tree of depth at most `r`. -/
lemma contract_low_layers (N : DartMap) (hNP : N.IsPlanar) (v₀ : N.V)
    (dist : N.V → ℕ) (l₀ r : ℕ)
    (hdist0 : dist v₀ = 0) (hdist_pos : ∀ v : N.V, v ≠ v₀ → 0 < dist v)
    (hdist_le : ∀ v : N.V, dist v ≤ l₀ + r)
    (hpar : ∀ v : N.V, v ≠ v₀ → ∃ d : N.D, N.src d = v ∧
      (dist v ≤ l₀ + 1 → dist (N.src (N.α d)) < dist v) ∧
      (l₀ + 1 < dist v → dist (N.src (N.α d)) + 1 = dist v)) :
    ∃ (M_mid : DartMap) (r_mid : M_mid.V) (T_mid : RootedTree M_mid r_mid)
      (emb : {v : N.V // l₀ < dist v} → M_mid.V),
      M_mid.IsPlanar ∧
      (∀ u v : M_mid.V, M_mid.SameComp u v) ∧
      Function.Injective emb ∧
      (∀ u, emb u ≠ r_mid) ∧
      (∀ u v, N.Adj u.1 v.1 → M_mid.Adj (emb u) (emb v)) ∧
      (∀ x : M_mid.V, T_mid.depth x ≤ r) ∧
      Fintype.card M_mid.V = 1 + Fintype.card {v : N.V // l₀ < dist v} := by
  classical
  suffices h : ∀ m : ℕ, ∀ (N : DartMap) (hNP : N.IsPlanar) (v₀ : N.V) (dist : N.V → ℕ),
      dist v₀ = 0 → (∀ v : N.V, v ≠ v₀ → 0 < dist v) →
      (∀ v : N.V, dist v ≤ l₀ + r) →
      (∀ v : N.V, v ≠ v₀ → ∃ d : N.D, N.src d = v ∧
        (dist v ≤ l₀ + 1 → dist (N.src (N.α d)) < dist v) ∧
        (l₀ + 1 < dist v → dist (N.src (N.α d)) + 1 = dist v)) →
      (Finset.univ.filter (fun v : N.V => dist v ≤ l₀ ∧ v ≠ v₀)).card = m →
      ∃ (M_mid : DartMap) (r_mid : M_mid.V) (T_mid : RootedTree M_mid r_mid)
        (emb : {v : N.V // l₀ < dist v} → M_mid.V),
        M_mid.IsPlanar ∧
        (∀ u v : M_mid.V, M_mid.SameComp u v) ∧
        Function.Injective emb ∧
        (∀ u, emb u ≠ r_mid) ∧
        (∀ u v, N.Adj u.1 v.1 → M_mid.Adj (emb u) (emb v)) ∧
        (∀ x : M_mid.V, T_mid.depth x ≤ r) ∧
        Fintype.card M_mid.V = 1 + Fintype.card {v : N.V // l₀ < dist v} from
    h _ N hNP v₀ dist hdist0 hdist_pos hdist_le hpar rfl
  intro m
  induction m with
  | zero =>
    intro N hNP v₀ dist hdist0 hdist_pos hdist_le hpar hm
    have hall_hi : ∀ v : N.V, v ≠ v₀ → l₀ < dist v := by
      intro v hv
      by_contra hle
      have hmem : v ∈ Finset.univ.filter (fun v : N.V => dist v ≤ l₀ ∧ v ≠ v₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega, hv⟩
      have hpos : 0 < (Finset.univ.filter (fun v : N.V => dist v ≤ l₀ ∧ v ≠ v₀)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    let T_mid : RootedTree N v₀ :=
      { depth := fun v => if v = v₀ then 0 else dist v - l₀
        depth_root := by simp
        parentDart := fun v hv => Classical.choose (hpar v hv)
        parentDart_src := fun v hv => (Classical.choose_spec (hpar v hv)).1
        depth_parent_lt := fun v hv => by
          have hspec := Classical.choose_spec (hpar v hv)
          have hhi : l₀ < dist v := hall_hi v hv
          simp only [hv, ↓reduceIte]
          by_cases h1 : dist v ≤ l₀ + 1
          · have hlt := hspec.2.1 h1
            have hpar_eq : N.src (N.α (Classical.choose (hpar v hv))) = v₀ := by
              by_contra hne
              have := hall_hi _ hne
              omega
            simp only [hpar_eq, ↓reduceIte]
            omega
          · have heq := hspec.2.2 (by omega)
            have hpar_ne : N.src (N.α (Classical.choose (hpar v hv))) ≠ v₀ := by
              intro h0; rw [h0, hdist0] at heq; omega
            simp only [hpar_ne, ↓reduceIte]
            omega }
    have hconn_N : ∀ u v : N.V, N.SameComp u v := by
      have hto_root : ∀ u : N.V, N.SameComp u v₀ := by
        suffices ∀ k : ℕ, ∀ x : N.V, T_mid.depth x ≤ k → N.SameComp x v₀ from
          fun u => this (T_mid.depth u) u (le_refl _)
        intro k
        induction k with
        | zero =>
          intro x hx
          by_cases h : x = v₀
          · rw [h]; exact dm_sameComp_refl N _
          · have := T_mid.depth_parent_lt' x h; omega
        | succ k ih =>
          intro x hx
          by_cases h : x = v₀
          · rw [h]; exact dm_sameComp_refl N _
          · have hadj : N.Adj x (T_mid.parent x h) :=
              ⟨T_mid.parentDart x h, T_mid.parentDart_src x h, rfl⟩
            exact dm_sameComp_trans N (Relation.ReflTransGen.single hadj)
              (ih (T_mid.parent x h) (by have := T_mid.depth_parent_lt' x h; omega))
      intro u v
      exact dm_sameComp_trans N (hto_root u) (dm_sameComp_symm N (hto_root v))
    have hcard : Fintype.card N.V = 1 + Fintype.card {v : N.V // l₀ < dist v} := by
      have hsub : (Finset.univ.filter (fun v : N.V => l₀ < dist v)) = Finset.univ.erase v₀ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro h heq; rw [heq, hdist0] at h; omega
        · exact hall_hi v
      rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      have hpos : 0 < Fintype.card N.V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    refine ⟨N, v₀, T_mid, Subtype.val, hNP, hconn_N, Subtype.val_injective, ?_,
      fun _ _ h => h, ?_, hcard⟩
    · intro u hu; have := u.2; rw [hu, hdist0] at this; omega
    · intro x
      dsimp only [T_mid]
      split_ifs
      · omega
      · have := hdist_le x; omega
  | succ m ih =>
    intro N hNP v₀ dist hdist0 hdist_pos hdist_le hpar hm
    let Low := Finset.univ.filter (fun v : N.V => dist v ≤ l₀ ∧ v ≠ v₀)
    have hLow_ne : Low.Nonempty := Finset.card_pos.mp (by dsimp only [Low]; omega)
    obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := Finset.exists_min_image Low dist hLow_ne
    have hvStar_spec := (Finset.mem_filter.mp hvStar_mem).2
    have hvStar_le : dist vStar ≤ l₀ := hvStar_spec.1
    have hvStar_ne : vStar ≠ v₀ := hvStar_spec.2
    obtain ⟨dStar, hdStar_src, hdStar_lt, _⟩ := hpar vStar hvStar_ne
    have hpar_eq_v0 : N.src (N.α dStar) = v₀ := by
      by_contra hne
      have hlt := hdStar_lt (by omega)
      have hmem : N.src (N.α dStar) ∈ Low :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hne⟩
      have hle := hvStar_min _ hmem
      omega
    have hne_src : N.src (N.α dStar) ≠ N.src (N.α (N.α dStar)) := by
      rw [N.α_invol, hdStar_src, hpar_eq_v0]
      exact hvStar_ne.symm
    let N' := contractEdge N (N.α dStar) hne_src
    have hN'P : N'.IsPlanar := contractEdge_isPlanar N hNP (N.α dStar) hne_src
    have hsrc_αα : N.src (N.α (N.α dStar)) = vStar := by rw [N.α_invol, hdStar_src]
    let v₀' : N'.V := ⟨v₀, fun h => hvStar_ne (h.trans hsrc_αα).symm⟩
    let dist' : N'.V → ℕ := fun x => dist x.1
    have hdist0' : dist' v₀' = 0 := hdist0
    have hdist_pos' : ∀ x : N'.V, x ≠ v₀' → 0 < dist' x := fun x hx =>
      hdist_pos x.1 (fun h => hx (Subtype.ext h))
    have hdist_le' : ∀ x : N'.V, dist' x ≤ l₀ + r := fun x => hdist_le x.1
    have hpar' : ∀ x : N'.V, x ≠ v₀' → ∃ d : N'.D, N'.src d = x ∧
        (dist' x ≤ l₀ + 1 → dist' (N'.src (N'.α d)) < dist' x) ∧
        (l₀ + 1 < dist' x → dist' (N'.src (N'.α d)) + 1 = dist' x) := by
      intro x hx
      have hx_ne0 : x.1 ≠ v₀ := fun h => hx (Subtype.ext h)
      have hx_neStar : x.1 ≠ vStar := fun h => x.2 (h.trans hsrc_αα.symm)
      obtain ⟨d, hd_src, hd_le, hd_gt⟩ := hpar x.1 hx_ne0
      have hd_ne1 : d ≠ N.α dStar := fun h => hx_ne0 (hd_src.symm.trans (h ▸ hpar_eq_v0))
      have hd_ne2 : d ≠ N.α (N.α dStar) := fun h => hx_neStar (hd_src.symm.trans (h ▸ hsrc_αα))
      refine ⟨⟨d, hd_ne1, hd_ne2⟩, ?_, ?_, ?_⟩
      · change contractMergeV N (N.α dStar) hne_src (N.src d) = x
        rw [hd_src, contractMergeV_of_ne N (N.α dStar) hne_src x.2]
        rfl
      · intro hle
        change dist (contractMergeV N (N.α dStar) hne_src (N.src (N.α d))).1 < dist x.1
        by_cases hhit : N.src (N.α d) = N.src (N.α (N.α dStar))
        · rw [hhit, contractMergeV_src_α]
          dsimp only
          rw [hpar_eq_v0, hdist0]
          exact hdist_pos x.1 hx_ne0
        · rw [contractMergeV_of_ne N (N.α dStar) hne_src hhit]
          exact hd_le hle
      · intro hgt
        change dist (contractMergeV N (N.α dStar) hne_src (N.src (N.α d))).1 + 1 = dist x.1
        have heq := hd_gt hgt
        have hnhit : N.src (N.α d) ≠ N.src (N.α (N.α dStar)) := by
          intro hhit
          have hdv : dist (N.src (N.α d)) = dist vStar := congrArg dist (hhit.trans hsrc_αα)
          dsimp only [dist'] at hgt
          omega
        rw [contractMergeV_of_ne N (N.α dStar) hne_src hnhit]
        exact heq
    have hm' : (Finset.univ.filter (fun x : N'.V => dist' x ≤ l₀ ∧ x ≠ v₀')).card = m := by
      have hbij : (Finset.univ.filter (fun x : N'.V => dist' x ≤ l₀ ∧ x ≠ v₀')).card =
          (Low.erase vStar).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.mem_erase.mpr ⟨fun h => x.2 (h.trans hsrc_αα.symm),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, fun h => hx.2 (Subtype.ext h)⟩⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_erase] at hw
          have hspec := (Finset.mem_filter.mp hw.2).2
          let w' : N'.V := ⟨w, fun h => hw.1 (h.trans hsrc_αα)⟩
          refine ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1,
            fun h => hspec.2 (congrArg Subtype.val h)⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hvStar_mem]
      change Low.card - 1 = m
      change Low.card = m + 1 at hm
      omega
    obtain ⟨M_mid, r_mid, T_mid, emb', hMP, hconn', hinj', hne_r', hadj', hdep', hcard'⟩ :=
      ih N' hN'P v₀' dist' hdist0' hdist_pos' hdist_le' hpar' hm'
    let liftHi : {v : N.V // l₀ < dist v} ≃ {x : N'.V // l₀ < dist' x} :=
      { toFun := fun v => ⟨⟨v.1, fun h => by have := v.2; rw [h, hsrc_αα] at this; omega⟩, v.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨M_mid, r_mid, T_mid, fun v => emb' (liftHi v), hMP, hconn',
      hinj'.comp liftHi.injective, fun u => hne_r' (liftHi u), ?_, hdep', ?_⟩
    · intro u v huv
      apply hadj' (liftHi u) (liftHi v)
      rcases huv with ⟨d, hd1, hd2⟩
      have hd_ne1 : d ≠ N.α dStar := by
        intro h; have := u.2; rw [← hd1, h, hpar_eq_v0, hdist0] at this; omega
      have hd_ne2 : d ≠ N.α (N.α dStar) := by
        intro h; have := u.2; rw [← hd1, h, hsrc_αα] at this; omega
      refine (contractEdge_adj_iff N (N.α dStar) hne_src _ _).mpr ⟨d, hd_ne1, hd_ne2, ?_, ?_⟩
      · have hu_ne : u.1 ≠ N.src (N.α (N.α dStar)) := (liftHi u).1.2
        rw [hd1, contractMergeV_of_ne N (N.α dStar) hne_src hu_ne]
        rfl
      · have hv_ne : v.1 ≠ N.src (N.α (N.α dStar)) := (liftHi v).1.2
        rw [hd2, contractMergeV_of_ne N (N.α dStar) hne_src hv_ne]
        rfl
    · rw [hcard', Fintype.card_congr liftHi]

end BFSLayeringAndContraction

section LiptonTarjanMain

/-- Lipton-Tarjan separator for a CONNECTED planar dart map with `0 < |V|`. -/
theorem lipton_tarjan_connected (M : DartMap) (hP : M.IsPlanar)
    (hconn : ∀ u v : M.V, M.SameComp u v) (hpos : 0 < Fintype.card M.V) :
    ∃ S : Finset M.V,
      (S.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (Fintype.card M.V : ℝ) ∧
      ∀ C : Finset M.V, M.IsComponentAfterDelete S C →
        (C.card : ℝ) ≤ (2 : ℝ) / 3 * (Fintype.card M.V : ℝ) := by
  classical
  let n := Fintype.card M.V
  by_cases hsmall : n ≤ 8
  · refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ]
      have hsq : (n : ℝ) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 := by
        have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
        have hle8 : (n : ℝ) ≤ 8 := by exact_mod_cast hsmall
        have hge0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hmul : (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2 = 8 * (n : ℝ) := by
          calc (2 * Real.sqrt 2 * Real.sqrt (n : ℝ)) ^ 2
              = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
            _ = 4 * 2 * (n : ℝ) := by rw [h2, hn]
            _ = 8 * (n : ℝ) := by ring
        rw [hmul]
        nlinarith
      have hnonneg : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
      nlinarith [sq_nonneg ((n : ℝ) - 2 * Real.sqrt 2 * Real.sqrt (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]
    · intro C hC
      rcases hC with ⟨_, u, huC, hiff⟩
      exact (((hiff u).mp huC).1 (Finset.mem_univ u)).elim
  · have hn9 : 9 ≤ n := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    let dist : M.V → ℕ := bfsDist M hconn v₀
    let h := Finset.univ.sup dist
    let L (i : ℕ) : Finset M.V := Finset.univ.filter (fun v => dist v = i)
    have hf0 : (L 0).card = 1 := by
      have heq : L 0 = {v₀} := by
        ext v; simp [L, dist, bfsDist_zero_iff]
      rw [heq, Finset.card_singleton]
    have hf_hi : ∀ i, h < i → (L i).card = 0 := by
      intro i hi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ heq
      have hle : dist v ≤ h := Finset.le_sup (Finset.mem_univ v)
      omega
    have hsum : ∑ i ∈ Finset.range (h + 1), (L i).card = n := by
      have hpart : (Finset.univ : Finset M.V) = (Finset.range (h + 1)).biUnion L := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, L, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨dist v, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v)), rfl⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (h + 1) : Set ℕ) L := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      calc ∑ i ∈ Finset.range (h + 1), (L i).card
          = ((Finset.range (h + 1)).biUnion L).card := (Finset.card_biUnion hdisj).symm
        _ = (Finset.univ : Finset M.V).card := by rw [← hpart]
        _ = n := rfl
    obtain ⟨l₀, l₁, l₂, hl₀_le, hl₁_lt_l₂, hl₂_le, hbot_lt, htop_ge, hbound⟩ :=
      bfs_layer_choice (fun i => (L i).card) h n hf0 hf_hi hsum hpos
    let B_bot : Finset M.V := Finset.univ.filter (fun v => dist v < l₀)
    let B_mid : Finset M.V := Finset.univ.filter (fun v => l₀ < dist v ∧ dist v < l₂)
    let B_top : Finset M.V := Finset.univ.filter (fun v => l₂ < dist v)
    have hbot_card : 2 * B_bot.card < n := by
      have hsub : B_bot ⊆ (Finset.range l₁).biUnion L := by
        intro v hv
        have hlt := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨dist v, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
      have hle : B_bot.card ≤ ∑ i ∈ Finset.range l₁, (L i).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      omega
    have htop_card : 2 * B_top.card ≤ n := by
      have hdisj : Disjoint B_top ((Finset.range (l₁ + 1)).biUnion L) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.mp hv1).2
        rcases Finset.mem_biUnion.mp hv2 with ⟨i, hi, hvi⟩
        have h2 := Finset.mem_range.mp hi
        have h3 := (Finset.mem_filter.mp hvi).2
        omega
      have hcard_le1 : ((Finset.range (l₁ + 1)).biUnion L).card = ∑ i ∈ Finset.range (l₁ + 1), (L i).card := by
        apply Finset.card_biUnion
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hij ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      have htot : B_top.card + ((Finset.range (l₁ + 1)).biUnion L).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      rw [hcard_le1] at htot
      omega
    -- Helper: any component avoiding `L l₀ ∪ L l₂` lies inside `B_bot`, `B_mid`, or `B_top`!
    have hband : ∀ (S : Finset M.V), L l₀ ∪ L l₂ ⊆ S →
        ∀ (C : Finset M.V), M.IsComponentAfterDelete S C →
          C ⊆ B_bot ∨ C ⊆ B_mid ∨ C ⊆ B_top := by
      intro S hS C hC
      rcases hC with ⟨_, u, huC, hiff⟩
      have hu_notS : u ∉ S := ((hiff u).mp huC).1
      have hu_ne0 : dist u ≠ l₀ := fun heq =>
        hu_notS (hS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq⟩)))
      have hu_ne2 : dist u ≠ l₂ := fun heq =>
        hu_notS (hS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq⟩)))
      have hstep_stay : ∀ (x y : M.V), M.AdjAvoid S x y →
          ((dist x < l₀ → dist y < l₀) ∧
           (l₀ < dist x ∧ dist x < l₂ → l₀ < dist y ∧ dist y < l₂) ∧
           (l₂ < dist x → l₂ < dist y)) := by
        intro x y hxy
        have h1 := bfsDist_adj_le M hconn v₀ hxy.2.2
        have h2 := bfsDist_adj_le M hconn v₀ (dm_adj_symm M hxy.2.2)
        have hy_ne0 : dist y ≠ l₀ := fun heq =>
          hxy.2.1 (hS (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩)))
        have hy_ne2 : dist y ≠ l₂ := fun heq =>
          hxy.2.1 (hS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq⟩)))
        dsimp only [dist] at hy_ne0 hy_ne2 ⊢
        omega
      by_cases h1 : dist u < l₀
      · left
        intro v hvC
        have hreach := ((hiff v).mp hvC).2.2
        clear hvC
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        induction hreach with
        | refl => exact h1
        | tail _ hs ih => exact (hstep_stay _ _ hs).1 ih
      · by_cases h2 : dist u < l₂
        · right; left
          intro v hvC
          have hreach := ((hiff v).mp hvC).2.2
          clear hvC
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          induction hreach with
          | refl => exact ⟨by omega, h2⟩
          | tail _ hs ih => exact (hstep_stay _ _ hs).2.1 ih
        · right; right
          intro v hvC
          have hreach := ((hiff v).mp hvC).2.2
          clear hvC
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          induction hreach with
          | refl => omega
          | tail _ hs ih => exact (hstep_stay _ _ hs).2.2 ih
    by_cases hmid_small : 3 * B_mid.card ≤ 2 * n
    · -- Middle band is ALREADY small enough: take `S := L l₀ ∪ L l₂`!
      refine ⟨L l₀ ∪ L l₂, ?_, ?_⟩
      · have hle : (L l₀ ∪ L l₂).card ≤ (L l₀).card + (L l₂).card + 2 * (l₂ - l₀ - 1) := by
          have := Finset.card_union_le (L l₀) (L l₂); omega
        exact le_trans (by exact_mod_cast hle) hbound
      · intro C hC
        rcases hband (L l₀ ∪ L l₂) (Finset.Subset.refl _) C hC with hsub | hsub | hsub
        · have := Finset.card_le_card hsub
          have hcast : (C.card : ℝ) ≤ (B_bot.card : ℝ) := by exact_mod_cast this
          have hbot_r : 2 * (B_bot.card : ℝ) < (n : ℝ) := by exact_mod_cast hbot_card
          linarith
        · have := Finset.card_le_card hsub
          have hcast : (C.card : ℝ) ≤ (B_mid.card : ℝ) := by exact_mod_cast this
          have hmid_r : 3 * (B_mid.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmid_small
          linarith
        · have := Finset.card_le_card hsub
          have hcast : (C.card : ℝ) ≤ (B_top.card : ℝ) := by exact_mod_cast this
          have htop_r : 2 * (B_top.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast htop_card
          linarith
    · -- Middle band has `> 2n/3` vertices: restrict to `dist < l₂`, contract `dist ≤ l₀`,
      -- and apply `planar_cycle_separator`!
      have hmid_big : 2 * n < 3 * B_mid.card := by omega
      have hBmid_ge7 : 7 ≤ B_mid.card := by omega
      let U : Finset M.V := Finset.univ.filter (fun v => dist v < l₂)
      obtain ⟨N, eU, hNP, hadjU⟩ := exists_induced_planar_submap M hP U
      have hv0_U : v₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, by
        have h0 : dist v₀ = 0 := (bfsDist_zero_iff M hconn v₀ v₀).mpr rfl; omega⟩
      let v₀_N : N.V := eU.symm ⟨v₀, hv0_U⟩
      let distN : N.V → ℕ := fun x => dist (eU x).1
      let r := l₂ - l₀ - 1
      have hdistN0 : distN v₀_N = 0 := by
        dsimp only [distN, v₀_N]; rw [eU.apply_symm_apply]
        exact (bfsDist_zero_iff M hconn v₀ v₀).mpr rfl
      have hdistN_pos : ∀ x : N.V, x ≠ v₀_N → 0 < distN x := by
        intro x hx
        by_contra h0
        dsimp only [distN] at h0
        have hz : dist (eU x).1 = 0 := by omega
        have heq : (eU x).1 = v₀ := (bfsDist_zero_iff M hconn v₀ _).mp hz
        exact hx (eU.injective (Subtype.ext (heq.trans (by simp [v₀_N]))))
      have hdistN_le : ∀ x : N.V, distN x ≤ l₀ + r := by
        intro x
        have hxU : dist (eU x).1 < l₂ := (Finset.mem_filter.mp (eU x).2).2
        dsimp only [distN, r]
        omega
      have hparN : ∀ x : N.V, x ≠ v₀_N → ∃ d : N.D, N.src d = x ∧
          (distN x ≤ l₀ + 1 → distN (N.src (N.α d)) < distN x) ∧
          (l₀ + 1 < distN x → distN (N.src (N.α d)) + 1 = distN x) := by
        intro x hx
        have hx_ne0 : (eU x).1 ≠ v₀ := fun h =>
          hx (eU.injective (Subtype.ext (h.trans (by simp [v₀_N]))))
        obtain ⟨d, hd_src, hd_dist⟩ := bfsDist_exists_parent M hconn v₀ (eU x).1 hx_ne0
        have hw_U : M.src (M.α d) ∈ U := by
          have hxU : dist (eU x).1 < l₂ := (Finset.mem_filter.mp (eU x).2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [dist] at hxU ⊢; omega⟩
        let y : N.V := eU.symm ⟨M.src (M.α d), hw_U⟩
        have hadjN : N.Adj x y := (hadjU x y).mpr ⟨d, hd_src, by simp [y]⟩
        rcases hadjN with ⟨dN, hdN1, hdN2⟩
        refine ⟨dN, hdN1, ?_, ?_⟩
        · intro _
          rw [hdN2]; dsimp only [distN, y]; rw [eU.apply_symm_apply]
          dsimp only [dist]; omega
        · intro _
          rw [hdN2]; dsimp only [distN, y]; rw [eU.apply_symm_apply]
          dsimp only [dist]; omega
      obtain ⟨M_mid, r_mid, T_mid, emb, hMP, hconn_mid, hinj_emb, hne_rmid, hadj_mid, hdep_mid, hcard_mid⟩ :=
        contract_low_layers N hNP v₀_N distN l₀ r hdistN0 hdistN_pos hdistN_le hparN
      -- Equivalence between `B_mid` and `{x : N.V // l₀ < distN x}`!
      let eMid : {v : M.V // v ∈ B_mid} ≃ {x : N.V // l₀ < distN x} :=
        { toFun := fun v =>
            have hv := (Finset.mem_filter.mp v.2).2
            ⟨eU.symm ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩⟩, by
              dsimp only [distN]; rw [eU.apply_symm_apply]; exact hv.1⟩
          invFun := fun x =>
            ⟨(eU x.1).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2,
              (Finset.mem_filter.mp (eU x.1).2).2⟩⟩
          left_inv := fun v => Subtype.ext (by simp)
          right_inv := fun x => Subtype.ext (by simp) }
      have hcard_Bmid : Fintype.card {x : N.V // l₀ < distN x} = B_mid.card := by
        rw [← Fintype.card_congr eMid, Fintype.card_coe]
      have hV3_mid : 3 ≤ Fintype.card M_mid.V := by omega
      -- Assign weights `1 / n` to vertices in the image of `emb`, and `0` elsewhere (including `r_mid`).
      let w : M_mid.V → ℝ := fun x =>
        if ∃ u : {x : N.V // l₀ < distN x}, emb u = x then (1 : ℝ) / (n : ℝ) else 0
      have hw_emb : ∀ u, w (emb u) = (1 : ℝ) / (n : ℝ) := fun u => by
        simp only [w, exists_apply_eq_apply, ↓reduceIte]
      have hw0 : ∀ x, 0 ≤ w x := fun x => by
        dsimp only [w]; split_ifs <;> positivity
      have hw_max : ∀ x, w x ≤ 2 / 3 := fun x => by
        dsimp only [w]
        split_ifs
        · have hn_r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        · norm_num
      have hw1 : ∑ x : M_mid.V, w x ≤ 1 := by
        have hfilt : ∑ x : M_mid.V, w x =
            ((Finset.univ.filter (fun x : M_mid.V => ∃ u, emb u = x)).card : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
          dsimp only [w]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_img : (Finset.univ.filter (fun x : M_mid.V => ∃ u, emb u = x)).card = B_mid.card := by
          rw [← hcard_Bmid]
          have heq : Finset.univ.filter (fun x : M_mid.V => ∃ u, emb u = x) = Finset.univ.image emb := by
            ext x; simp
          rw [heq, Finset.card_image_of_injective _ hinj_emb, Finset.card_univ]
        rw [hfilt, hcard_img]
        have hle_n : (B_mid.card : ℝ) ≤ (n : ℝ) := by
          have : B_mid.card ≤ n := Finset.card_le_univ _
          exact_mod_cast this
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
        rw [mul_one_div, div_le_one hn_pos]
        exact hle_n
      obtain ⟨S_mid, hS_mid_card, hS_mid_comp⟩ :=
        planar_cycle_separator T_mid hMP hconn_mid hV3_mid r hdep_mid w hw0 hw_max hw1
      let S_cycle : Finset M.V :=
        B_mid.attach.filter (fun v => emb (eMid v) ∈ S_mid) |>.image Subtype.val
      have hScycle_card : S_cycle.card ≤ 2 * r := by
        have hinj_sc : S_cycle.card ≤ (S_mid.erase r_mid).card := by
          have h1 : S_cycle.card ≤ (B_mid.attach.filter (fun v => emb (eMid v) ∈ S_mid)).card :=
            Finset.card_image_le
          have h2 : (B_mid.attach.filter (fun v => emb (eMid v) ∈ S_mid)).card ≤
              (S_mid.erase r_mid).card := by
            refine Finset.card_le_card_of_injOn (fun v => emb (eMid v)) ?_ ?_
            · intro v hv
              have hmem := (Finset.mem_filter.mp hv).2
              exact Finset.mem_erase.mpr ⟨hne_rmid (eMid v), hmem⟩
            · intro a _ b _ h
              exact eMid.injective (hinj_emb h)
          omega
        omega
      let S := L l₀ ∪ L l₂ ∪ S_cycle
      refine ⟨S, ?_, ?_⟩
      · have hcardS : S.card ≤ (L l₀).card + (L l₂).card + 2 * (l₂ - l₀ - 1) := by
          have h1 := Finset.card_union_le (L l₀ ∪ L l₂) S_cycle
          have h2 := Finset.card_union_le (L l₀) (L l₂)
          dsimp only [S]
          dsimp only [r] at hScycle_card
          omega
        exact le_trans (by exact_mod_cast hcardS) hbound
      · intro C hC
        have hS_sub : L l₀ ∪ L l₂ ⊆ S := Finset.subset_union_left
        rcases hband S hS_sub C hC with hsub | hsub | hsub
        · have hcast : (C.card : ℝ) ≤ (B_bot.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          have hbot_r : 2 * (B_bot.card : ℝ) < (n : ℝ) := by exact_mod_cast hbot_card
          linarith
        · -- `C ⊆ B_mid`: lift `C` into a component of `M_mid \ S_mid`!
          rcases hC with ⟨⟨u0, hu0C⟩, u, huC, hiff⟩
          let embV (v : M.V) (hv : v ∈ B_mid) : M_mid.V := emb (eMid ⟨v, hv⟩)
          have hu_mid : u ∈ B_mid := hsub huC
          have hnot_Smid : ∀ v ∈ C, ∀ hv : v ∈ B_mid, embV v hv ∉ S_mid := by
            intro v hvC hvB hmem
            have hv_notS : v ∉ S := ((hiff v).mp hvC).2.1
            apply hv_notS
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨⟨v, hvB⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩, rfl⟩
          -- Define the connected component `C_mid` of `embV u hu_mid` in `M_mid \ S_mid`!
          let C_mid : Finset M_mid.V :=
            Finset.univ.filter (fun x => M_mid.SameCompAfterDelete S_mid (embV u hu_mid) x)
          have hCmid_comp : M_mid.IsComponentAfterDelete S_mid C_mid := by
            have hu_self : M_mid.SameCompAfterDelete S_mid (embV u hu_mid) (embV u hu_mid) :=
              ⟨hnot_Smid u huC hu_mid, hnot_Smid u huC hu_mid, Relation.ReflTransGen.refl⟩
            refine ⟨⟨embV u hu_mid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_self⟩⟩,
              embV u hu_mid, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_self⟩, fun x => ?_⟩
            simp [C_mid]
          have hC_into_Cmid : ∀ v ∈ C, ∀ hv : v ∈ B_mid, embV v hv ∈ C_mid := by
            intro v hvC hvB
            simp only [C_mid, Finset.mem_filter, Finset.mem_univ, true_and]
            have hreach := ((hiff v).mp hvC).2.2
            have hsc_mid : ∀ y : M.V, Relation.ReflTransGen (M.AdjAvoid S) u y →
                ∀ hy : y ∈ B_mid,
                  M_mid.SameCompAfterDelete S_mid (embV u hu_mid) (embV y hy) := by
              intro y hy_reach
              induction hy_reach with
              | refl =>
                intro hy
                exact ⟨hnot_Smid u huC hu_mid, hnot_Smid u huC hy, Relation.ReflTransGen.refl⟩
              | @tail a b hreach_a hstep ih =>
                intro hb
                have haC : a ∈ C := (hiff a).mpr ⟨((hiff u).mp huC).1, hstep.1, hreach_a⟩
                have haB : a ∈ B_mid := hsub haC
                have hbC : b ∈ C := (hiff b).mpr ⟨((hiff u).mp huC).1, hstep.2.1,
                  Relation.ReflTransGen.tail hreach_a hstep⟩
                have ih_a := ih haB
                have hadj_ab : M_mid.Adj (embV a haB) (embV b hb) := by
                  apply hadj_mid
                  exact (hadjU _ _).mpr (by simpa [eMid] using hstep.2.2)
                have hstep_mid : M_mid.AdjAvoid S_mid (embV a haB) (embV b hb) :=
                  ⟨hnot_Smid a haC haB, hnot_Smid b hbC hb, hadj_ab⟩
                exact ⟨ih_a.1, hnot_Smid b hbC hb, Relation.ReflTransGen.tail ih_a.2.2 hstep_mid⟩
            exact hsc_mid v hreach hvB
          have hW_Cmid : ∑ x ∈ C_mid, w x ≤ 2 / 3 := hS_mid_comp C_mid hCmid_comp
          have hC_le_W : (C.card : ℝ) / (n : ℝ) ≤ ∑ x ∈ C_mid, w x := by
            let imgC : Finset M_mid.V := C.attach.image (fun v => embV v.1 (hsub v.2))
            have himg_sub : imgC ⊆ C_mid := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
              exact hC_into_Cmid v.1 v.2 (hsub v.2)
            have hinj_img : Set.InjOn (fun v : {v // v ∈ C} => embV v.1 (hsub v.2))
                (C.attach : Set {v // v ∈ C}) := by
              intro a _ b _ h
              have := eMid.injective (hinj_emb h)
              exact Subtype.ext (congrArg (fun x : {v // v ∈ B_mid} => x.1) this)
            have hsum_img : ∑ x ∈ imgC, w x = (C.card : ℝ) / (n : ℝ) := by
              dsimp only [imgC]
              rw [Finset.sum_image hinj_img]
              have hconst : ∀ v ∈ C.attach, w (embV v.1 (hsub v.2)) = (1 : ℝ) / (n : ℝ) :=
                fun v _ => hw_emb (eMid ⟨v.1, hsub v.2⟩)
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
                  mul_one_div]
            rw [← hsum_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => hw0 _)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
          have hle_23 : (C.card : ℝ) / (n : ℝ) ≤ 2 / 3 := le_trans hC_le_W hW_Cmid
          have hmul := (div_le_iff₀ hn_pos).mp hle_23
          linarith
        · have hcast : (C.card : ℝ) ≤ (B_top.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          have htop_r : 2 * (B_top.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast htop_card
          linarith

/-- Full Lipton-Tarjan `2 * sqrt 2 * sqrt n` planar separator theorem (handling disconnected maps). -/
theorem lipton_tarjan_separator_internal (M : DartMap) (hP : M.IsPlanar)
    (hpos : 0 < Fintype.card M.V) :
    ∃ S : Finset M.V,
      (S.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (Fintype.card M.V : ℝ) ∧
      ∀ C : Finset M.V, M.IsComponentAfterDelete S C →
        (C.card : ℝ) ≤ (2 : ℝ) / 3 * (Fintype.card M.V : ℝ) := by
  classical
  let n := Fintype.card M.V
  let comp (v : M.V) : Finset M.V := Finset.univ.filter (fun u => M.SameComp v u)
  by_cases hall : ∀ v : M.V, ((comp v).card : ℝ) ≤ (2 : ℝ) / 3 * (n : ℝ)
  · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
    intro C hC
    rcases hC with ⟨_, u, huC, hiff⟩
    have hsub : C ⊆ comp u := by
      intro v hvC
      have hreach := ((hiff v).mp hvC).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      clear hvC
      induction hreach with
      | refl => exact dm_sameComp_refl M u
      | tail _ hs ih => exact dm_sameComp_trans M ih (Relation.ReflTransGen.single hs.2.2)
    have hle : (C.card : ℝ) ≤ ((comp u).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact le_trans hle (hall u)
  · push Not at hall
    obtain ⟨v₀, hv₀_big⟩ := hall
    let K := comp v₀
    obtain ⟨M_K, eK, hPK, hadjK⟩ := exists_induced_planar_submap M hP K
    have hK_card : Fintype.card M_K.V = K.card := by
      rw [Fintype.card_congr eK, Fintype.card_coe]
    have hK_pos : 0 < Fintype.card M_K.V := by
      rw [hK_card]
      exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, dm_sameComp_refl M v₀⟩⟩
    have hconn_K : ∀ u v : M_K.V, M_K.SameComp u v := by
      -- Every vertex in `K` connects to `v₀` by a path staying inside `K`!
      have hv0_mem : v₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, dm_sameComp_refl M v₀⟩
      let rK : M_K.V := eK.symm ⟨v₀, hv0_mem⟩
      have hfrom_rK : ∀ u : M_K.V, M_K.SameComp rK u := by
        intro u
        have hsc : M.SameComp v₀ (eK u).1 := (Finset.mem_filter.mp (eK u).2).2
        suffices ∀ w : M.V, M.SameComp v₀ w → ∀ hw : w ∈ K, M_K.SameComp rK (eK.symm ⟨w, hw⟩) by
          simpa using this (eK u).1 hsc (eK u).2
        intro w hw_sc
        induction hw_sc with
        | refl => intro _; exact dm_sameComp_refl M_K _
        | @tail a b hsc_a hstep ih =>
          intro hb
          have ha : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsc_a⟩
          have hadj_ab : M_K.Adj (eK.symm ⟨a, ha⟩) (eK.symm ⟨b, hb⟩) :=
            (hadjK _ _).mpr (by simpa using hstep)
          exact dm_sameComp_trans M_K (ih ha) (Relation.ReflTransGen.single hadj_ab)
      intro u v
      exact dm_sameComp_trans M_K (dm_sameComp_symm M_K (hfrom_rK u)) (hfrom_rK v)
    obtain ⟨S_K, hSK_card, hSK_comp⟩ := lipton_tarjan_connected M_K hPK hconn_K hK_pos
    let S : Finset M.V := S_K.image (fun x => (eK x).1)
    have hS_card : S.card = S_K.card := by
      apply Finset.card_image_of_injective
      intro a b h
      exact eK.injective (Subtype.ext h)
    refine ⟨S, ?_, ?_⟩
    · rw [hS_card]
      have hK_le_n : (Fintype.card M_K.V : ℝ) ≤ (n : ℝ) := by
        rw [hK_card]; exact_mod_cast Finset.card_le_univ K
      have hsqrt_le : Real.sqrt (Fintype.card M_K.V : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt hK_le_n
      have h2pos : 0 ≤ 2 * Real.sqrt 2 := by positivity
      exact le_trans hSK_card (mul_le_mul_of_nonneg_left hsqrt_le h2pos)
    · intro C hC
      rcases hC with ⟨_, u, huC, hiff⟩
      by_cases huK : u ∈ K
      · -- `C ⊆ K`: lift `C` into a component of `M_K \ S_K`!
        have hC_sub_K : C ⊆ K := by
          intro v hvC
          have hreach := ((hiff v).mp hvC).2.2
          have hu_sc : M.SameComp v₀ u := (Finset.mem_filter.mp huK).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          clear hvC
          induction hreach with
          | refl => exact hu_sc
          | tail _ hs ih => exact dm_sameComp_trans M ih (Relation.ReflTransGen.single hs.2.2)
        let C_K : Finset M_K.V := C.attach.image (fun v => eK.symm ⟨v.1, hC_sub_K v.2⟩)
        have hCK_card : C_K.card = C.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro a b h
            have := congrArg (fun x => (eK x).1) h
            simp only [eK.apply_symm_apply] at this
            exact Subtype.ext this
        have hCK_comp : M_K.IsComponentAfterDelete S_K C_K := by
          let uK : M_K.V := eK.symm ⟨u, huK⟩
          have huK_mem : uK ∈ C_K :=
            Finset.mem_image.mpr ⟨⟨u, huC⟩, Finset.mem_attach _ _, rfl⟩
          refine ⟨⟨uK, huK_mem⟩, uK, huK_mem, fun x => ?_⟩
          constructor
          · intro hx
            rcases Finset.mem_image.mp hx with ⟨⟨v, hvC⟩, _, rfl⟩
            have hsc_del := (hiff v).mp hvC
            have hnot_SK : ∀ w : M.V, w ∉ S → ∀ hw : w ∈ K, eK.symm ⟨w, hw⟩ ∉ S_K := by
              intro w hwS hwK hmem
              exact hwS (Finset.mem_image.mpr ⟨eK.symm ⟨w, hwK⟩, hmem, by simp⟩)
            refine ⟨hnot_SK u hsc_del.1 huK, hnot_SK v hsc_del.2.1 (hC_sub_K hvC), ?_⟩
            have hreach := hsc_del.2.2
            suffices ∀ y : M.V, Relation.ReflTransGen (M.AdjAvoid S) u y →
                ∀ hy : y ∈ K, Relation.ReflTransGen (M_K.AdjAvoid S_K) uK (eK.symm ⟨y, hy⟩) from
              this v hreach (hC_sub_K hvC)
            intro y hy_reach
            induction hy_reach with
            | refl => intro _; exact Relation.ReflTransGen.refl
            | @tail a b hreach_a hstep ih =>
              intro hb
              have haC : a ∈ C := (hiff a).mpr ⟨hsc_del.1, hstep.1, hreach_a⟩
              have haK : a ∈ K := hC_sub_K haC
              have hadj_ab : M_K.Adj (eK.symm ⟨a, haK⟩) (eK.symm ⟨b, hb⟩) :=
                (hadjK _ _).mpr (by simpa using hstep.2.2)
              exact Relation.ReflTransGen.tail (ih haK)
                ⟨hnot_SK a hstep.1 haK, hnot_SK b hstep.2.1 hb, hadj_ab⟩
          · intro hx_sc
            have hnot_S : ∀ y : M_K.V, y ∉ S_K → (eK y).1 ∉ S := by
              intro y hy hmem
              rcases Finset.mem_image.mp hmem with ⟨z, hz, heq⟩
              exact hy (eK.injective (Subtype.ext heq) ▸ hz)
            have hvC : (eK x).1 ∈ C := by
              apply (hiff (eK x).1).mpr
              refine ⟨hnot_S uK hx_sc.1 |> fun h => by simpa [uK] using h, hnot_S x hx_sc.2.1, ?_⟩
              have hreach := hx_sc.2.2
              suffices ∀ y : M_K.V, Relation.ReflTransGen (M_K.AdjAvoid S_K) uK y →
                  Relation.ReflTransGen (M.AdjAvoid S) u (eK y).1 from this x hreach
              intro y hy_reach
              induction hy_reach with
              | refl => simpa [uK] using Relation.ReflTransGen.refl
              | @tail a b _ hstep ih =>
                exact Relation.ReflTransGen.tail ih
                  ⟨hnot_S a hstep.1, hnot_S b hstep.2.1, (hadjK a b).mp hstep.2.2⟩
            refine Finset.mem_image.mpr ⟨⟨(eK x).1, hvC⟩, Finset.mem_attach _ _, ?_⟩
            apply eK.injective
            simp
        have hle := hSK_comp C_K hCK_comp
        rw [hCK_card, hK_card] at hle
        have hK_le_n : (K.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ K
        linarith
      · -- `u ∉ K`, so `C` is completely disjoint from `K`, hence `|C| ≤ n - |K| < n / 3 ≤ 2n / 3`!
        have hdisj : Disjoint C K := by
          rw [Finset.disjoint_left]
          intro v hvC hvK
          have hreach := ((hiff v).mp hvC).2.2
          have huv : M.SameComp u v := by
            clear hvC hvK
            induction hreach with
            | refl => exact dm_sameComp_refl M u
            | tail _ hs ih => exact dm_sameComp_trans M ih (Relation.ReflTransGen.single hs.2.2)
          have hv0_v : M.SameComp v₀ v := (Finset.mem_filter.mp hvK).2
          exact huK (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            dm_sameComp_trans M hv0_v (dm_sameComp_symm M huv)⟩)
        have hsum_le : C.card + K.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        have hsum_r : (C.card : ℝ) + (K.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum_le
        linarith

end LiptonTarjanMain

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
