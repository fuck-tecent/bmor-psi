import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.ShortClosure
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.PieceMap
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.IntervalLemma
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.SplitPieces

/-!
# Module M4b: Short Closures, Interval Lemma & Key Estimate

Owner: Builder D.
Imports: `Core`, `M4PlanarSep`, and private submodules under `M4KeyEst/`.
Provides:
- `no_reduced_pictures_of_patternFree`: any `(ε, d, lam)`-pattern-free graph at scale `L ≥ 3`
  has neither a reduced spherical cone picture nor a reduced rooted cone picture at `r`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ClusterPartition

private lemma adjAvoid_symm (M : DartMap) (S : Finset M.V) {u v : M.V}
    (h : M.AdjAvoid S u v) : M.AdjAvoid S v u :=
  ⟨h.2.1, h.1, dartMap_adj_symm M h.2.2⟩

private lemma sameCompAfterDelete_refl (M : DartMap) (S : Finset M.V) {u : M.V} (hu : u ∉ S) :
    M.SameCompAfterDelete S u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

private lemma sameCompAfterDelete_symm (M : DartMap) (S : Finset M.V) {u v : M.V}
    (h : M.SameCompAfterDelete S u v) : M.SameCompAfterDelete S v u := by
  rcases h with ⟨hu, hv, hpath⟩
  refine ⟨hv, hu, ?_⟩
  clear hu hv
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjAvoid_symm M S hstep) ih

private lemma sameCompAfterDelete_trans (M : DartMap) (S : Finset M.V) {u v w : M.V}
    (h1 : M.SameCompAfterDelete S u v) (h2 : M.SameCompAfterDelete S v w) :
    M.SameCompAfterDelete S u w :=
  ⟨h1.1, h2.2.1, Relation.ReflTransGen.trans h1.2.2 h2.2.2⟩

private noncomputable def compOf (M : DartMap) (S : Finset M.V) (u : M.V) : Finset M.V := by
  classical
  exact Finset.univ.filter (fun v => M.SameCompAfterDelete S u v)

private noncomputable def clustersOf (M : DartMap) (S : Finset M.V) : Finset (Finset M.V) := by
  classical
  exact (Finset.univ \ S).image (compOf M S)

private lemma mem_compOf_iff (M : DartMap) (S : Finset M.V) (u v : M.V) :
    v ∈ compOf M S u ↔ M.SameCompAfterDelete S u v := by
  classical
  simp [compOf]

private lemma compOf_eq_of_same (M : DartMap) (S : Finset M.V) {u v : M.V}
    (h : M.SameCompAfterDelete S u v) : compOf M S u = compOf M S v := by
  ext w
  rw [mem_compOf_iff, mem_compOf_iff]
  exact ⟨fun huw => sameCompAfterDelete_trans M S (sameCompAfterDelete_symm M S h) huw,
    fun hvw => sameCompAfterDelete_trans M S h hvw⟩

private lemma clustersOf_isComponent (M : DartMap) (S : Finset M.V) {Z : Finset M.V}
    (hZ : Z ∈ clustersOf M S) : M.IsComponentAfterDelete S Z := by
  classical
  rcases Finset.mem_image.mp hZ with ⟨u, hu, rfl⟩
  have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
  have huZ : u ∈ compOf M S u := (mem_compOf_iff M S u u).mpr (sameCompAfterDelete_refl M S huS)
  exact ⟨⟨u, huZ⟩, u, huZ, fun v => mem_compOf_iff M S u v⟩

private lemma clustersOf_not_mem_S (M : DartMap) (S : Finset M.V) {Z : Finset M.V}
    (hZ : Z ∈ clustersOf M S) {v : M.V} (hv : v ∈ Z) : v ∉ S := by
  rcases clustersOf_isComponent M S hZ with ⟨_, u, _, hiff⟩
  exact ((hiff v).mp hv).2.1

private lemma clustersOf_pairwiseDisjoint (M : DartMap) (S : Finset M.V) :
    Set.PairwiseDisjoint (clustersOf M S : Set (Finset M.V)) id := by
  intro Z1 hZ1 Z2 hZ2 hne
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  apply hne
  classical
  rcases Finset.mem_image.mp hZ1 with ⟨u1, _, rfl⟩
  rcases Finset.mem_image.mp hZ2 with ⟨u2, _, rfl⟩
  have h1 : M.SameCompAfterDelete S u1 w := (mem_compOf_iff M S u1 w).mp hw1
  have h2 : M.SameCompAfterDelete S u2 w := (mem_compOf_iff M S u2 w).mp hw2
  exact compOf_eq_of_same M S (sameCompAfterDelete_trans M S h1 (sameCompAfterDelete_symm M S h2))

private lemma clustersOf_biUnion (M : DartMap) (S : Finset M.V) :
    (clustersOf M S).biUnion id = Finset.univ \ S := by
  classical
  ext v
  simp only [Finset.mem_biUnion, id, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Z, hZ, hvZ⟩
    exact clustersOf_not_mem_S M S hZ hvZ
  · intro hvS
    refine ⟨compOf M S v, Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩, rfl⟩, ?_⟩
    exact (mem_compOf_iff M S v v).mpr (sameCompAfterDelete_refl M S hvS)

private lemma clustersOf_adj_mem (M : DartMap) (S : Finset M.V) {Z : Finset M.V}
    (hZ : Z ∈ clustersOf M S) {u v : M.V} (hu : u ∈ Z) (hvS : v ∉ S) (hadj : M.Adj u v) :
    v ∈ Z := by
  rcases clustersOf_isComponent M S hZ with ⟨_, w, _, hiff⟩
  have hwu : M.SameCompAfterDelete S w u := (hiff u).mp hu
  have huv : M.SameCompAfterDelete S u v :=
    ⟨hwu.2.1, hvS, Relation.ReflTransGen.single ⟨hwu.2.1, hvS, hadj⟩⟩
  exact (hiff v).mpr (sameCompAfterDelete_trans M S hwu huv)

/-- Enumerate a finite set `Z` putting a designated element `c0 ∈ Z` at index `0`. -/
private noncomputable def enumWithFirst {α : Type} [DecidableEq α] (Z : Finset α)
    (c0 : α) (hc0 : c0 ∈ Z) : Fin Z.card ≃ { c : α // c ∈ Z } := by
  classical
  let er := Z.erase c0
  have her_card : er.card + 1 = Z.card := by
    rw [Finset.card_erase_of_mem hc0]
    have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨c0, hc0⟩
    omega
  let eRest : Fin er.card ≃ { c : α // c ∈ er } :=
    (Fin.castOrderIso (Fintype.card_coe er).symm).toEquiv.trans
      (Fintype.equivFin { c : α // c ∈ er }).symm
  refine {
    toFun := fun i =>
      if h0 : i.1 = 0 then ⟨c0, hc0⟩
      else
        let x := eRest ⟨i.1 - 1, by omega⟩
        ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    invFun := fun x =>
      if hx : x.1 = c0 then ⟨0, by omega⟩
      else
        let j := eRest.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        ⟨j.1 + 1, by omega⟩
    left_inv := fun i => by
      by_cases h0 : i.1 = 0
      · simp [h0]
        exact Fin.ext h0.symm
      · simp only [h0, ↓reduceDIte]
        have hne : (eRest ⟨i.1 - 1, by omega⟩).1 ≠ c0 :=
          (Finset.mem_erase.mp (eRest ⟨i.1 - 1, by omega⟩).2).1
        simp only [hne, ↓reduceDIte]
        have heq : (⟨(eRest ⟨i.1 - 1, by omega⟩).1,
            Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (eRest ⟨i.1 - 1, by omega⟩).2⟩⟩ :
            { c : α // c ∈ er }) = eRest ⟨i.1 - 1, by omega⟩ := Subtype.ext rfl
        apply Fin.ext
        dsimp only
        rw [heq, Equiv.symm_apply_apply]
        dsimp only
        omega
    right_inv := fun x => by
      by_cases hx : x.1 = c0
      · simp only [hx, ↓reduceDIte]
        exact Subtype.ext hx.symm
      · simp only [hx, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have h1 : (eRest (eRest.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)).1 = x.1 :=
          congrArg Subtype.val (Equiv.apply_symm_apply eRest _)
        exact Subtype.ext h1
  }

private lemma enumWithFirst_zero {α : Type} [DecidableEq α] (Z : Finset α)
    (c0 : α) (hc0 : c0 ∈ Z) (hpos : 0 < Z.card) :
    (enumWithFirst Z c0 hc0 ⟨0, hpos⟩).1 = c0 := by
  simp [enumWithFirst]

end ClusterPartition

section KeyEstimateProof

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Unified Key Estimate: no `UnifiedPicture Γ r` can exist over a `PatternFree` graph. -/
private theorem no_unified_picture_of_patternFree
    {ε lam : ℝ} {d L : ℕ} {Γ : LabeledGraph S V} {r : V}
    (hε : 0 < ε) (_hε1 : ε ≤ 1) (hd : 1 ≤ d) (hlam : 1 ≤ lam) (hL : 3 ≤ L)
    (hPF : PatternFree ε d lam L Γ r) (P : UnifiedPicture Γ r) : False := by
  classical
  -- Step 1: Split and close disks into pieces
  rcases exists_splitPictureData hd hlam hL hPF P with ⟨SP⟩
  set U := patU ε d lam
  set D0 := patD0 d lam
  set η := patEta ε d lam
  set K0 := patK0 ε d lam
  set C := patC ε d lam
  set I := patI ε d lam
  set H := Fintype.card P.map.D
  have hH_ge_L : L ≤ H := by
    rcases P.has_cone_disk with ⟨v0, hv0⟩
    have hLv0 := coneDisk_len_ge_L hPF.girth_ge P v0 hv0
    dsimp only [H]
    rw [← sum_diskLen P.map]
    exact le_trans hLv0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have : 3 ≤ H := le_trans hL hH_ge_L
    have : (3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  -- Step 2: Apply Interval Lemma
  have hVne : Nonempty P.map.V := let ⟨v0, _⟩ := P.has_cone_disk; ⟨v0⟩
  rcases exists_runPairing P.map P.planar hVne P.disk_nonempty
      (fun d => (P.edge d).letter) (P.outerOpt.map Prod.snd) P.match_α
      (fun d hd' => P.immersed_σ d (fun p hp => hd' p.2 (by simp [hp])))
      SP.P_cuts SP.hP_cuts with ⟨RP⟩
  -- Step 3: Build planar piece map and separate into clusters of size ≤ K0
  let M_P : DartMap := pieceMap P.map SP.P_cuts SP.hP_cuts
  have hMP_planar : M_P.IsPlanar :=
    pieceMap_isPlanar P.map P.planar P.disk_nonempty SP.P_cuts SP.hP_cuts
  rcases M4PlanarSep.recursive_planar_separation M_P hMP_planar K0 (one_le_patK0 ε d lam) with
    ⟨S_del, hS_del_card, hS_del_comp⟩
  let Piece := { c : P.map.D // c ∈ SP.P_cuts }
  let S_del' : Finset Piece := S_del
  let Clusters : Finset (Finset Piece) := clustersOf M_P S_del
  let origLen : Piece → ℕ := fun c => cutLen P.map SP.P_cuts SP.hP_cuts c.1
  let totLen : Piece → ℕ := fun c => (SP.piecePath c).length
  let runLen : P.map.D → ℕ := fun b => cutLen P.map RP.B RP.hB_meet b
  let pStart : P.map.D → Piece := cutStart P.map SP.P_cuts SP.hP_cuts
  let pOff : P.map.D → ℕ := cutOffset P.map SP.P_cuts SP.hP_cuts
  -- Key relation between run membership and piece coordinates
  have hpStart_run_dart : ∀ b ∈ RP.B, ∀ t < runLen b,
      pStart ((P.map.σ ^ t) b) = pStart b ∧ pOff ((P.map.σ ^ t) b) = pOff b + t := by
    intro b hb t ht
    have hbound := RP.piece_in_bounds b hb
    have hlt : pOff b + t < origLen (pStart b) := by
      dsimp only [pOff, origLen, pStart, runLen] at ht ⊢
      omega
    have hu := cutStart_offset_unique P.map SP.P_cuts SP.hP_cuts (pStart b).2 hlt
    rw [RP.piece_dart_eq b hb t ht] at hu
    exact ⟨Subtype.ext hu.1, hu.2⟩
  have hpStart_of_dart : ∀ d : P.map.D,
      pStart d = pStart (cutStart P.map RP.B RP.hB_meet d).1 ∧
      pStart (P.map.α d) = pStart (RP.τ (cutStart P.map RP.B RP.hB_meet d).1) := by
    intro d
    set b := (cutStart P.map RP.B RP.hB_meet d).1
    have hb : b ∈ RP.B := (cutStart P.map RP.B RP.hB_meet d).2
    set t := cutOffset P.map RP.B RP.hB_meet d
    have ht : t < runLen b := cutOffset_lt_cutLen P.map RP.B RP.hB_meet d
    have htd : (P.map.σ ^ t) b = d := cutStart_pow_offset P.map RP.B RP.hB_meet d
    have h1 := (hpStart_run_dart b hb t ht).1
    rw [htd] at h1
    have hαd : (P.map.σ ^ (runLen b - 1 - t)) (RP.τ b) = P.map.α d := by
      rw [← htd]
      exact RP.α_rev b hb t ht
    have ht' : runLen b - 1 - t < runLen (RP.τ b) := by
      change runLen b - 1 - t < cutLen P.map RP.B RP.hB_meet (RP.τ b)
      rw [RP.runLen_τ b hb]
      dsimp only [runLen] at ht ⊢
      omega
    have h2 := (hpStart_run_dart (RP.τ b) (RP.τ_mem b hb) (runLen b - 1 - t) ht').1
    rw [hαd] at h2
    exact ⟨h1, h2⟩
  -- Define retained pairs, cluster lengths, paired/unpaired dart counts
  let retained : Finset Piece → Finset P.map.D :=
    fun Z => RP.reps.filter (fun b => pStart b ∈ Z ∧ pStart (RP.τ b) ∈ Z)
  let H_Z : Finset Piece → ℕ := fun Z => ∑ c ∈ Z, totLen c
  let I_Z : Finset Piece → ℕ := fun Z => (retained Z).card
  let P_Z : Finset Piece → ℕ := fun Z => 2 * ∑ b ∈ retained Z, runLen b
  let dartsOf : Finset Piece → Finset P.map.D := fun Z => Finset.univ.filter (fun d => pStart d ∈ Z)
  let pairedDarts : Finset Piece → Finset P.map.D :=
    fun Z => (dartsOf Z).filter (fun d => pStart (P.map.α d) ∉ S_del')
  let lostDarts : Finset Piece → Finset P.map.D :=
    fun Z => (dartsOf Z).filter (fun d => pStart (P.map.α d) ∈ S_del')
  let runDarts : P.map.D → Finset P.map.D :=
    fun b => (Finset.univ : Finset (Fin (runLen b))).image (fun t => (P.map.σ ^ t.1) b)
  -- Card of dartsOf Z equals ∑ c ∈ Z, origLen c
  have hdartsOf_card : ∀ Z : Finset Piece, (dartsOf Z).card = ∑ c ∈ Z, origLen c := by
    intro Z
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset P.map.D) Z pStart
    rw [← hfib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    symm
    have h1 : (Finset.univ : Finset (Fin (origLen c))).card = origLen c := by simp
    rw [← h1]
    refine Finset.card_bij (fun t _ => (P.map.σ ^ t.1) c.1) ?_ ?_ ?_
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (cutStart_offset_unique P.map SP.P_cuts SP.hP_cuts c.2 t.2).1⟩
    · intro t1 _ t2 _ heq
      have hu1 := (cutStart_offset_unique P.map SP.P_cuts SP.hP_cuts c.2 t1.2).2
      have hu2 := (cutStart_offset_unique P.map SP.P_cuts SP.hP_cuts c.2 t2.2).2
      rw [heq] at hu1
      exact Fin.ext (hu1.symm.trans hu2)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨⟨pOff d, by
        have hlt := cutOffset_lt_cutLen P.map SP.P_cuts SP.hP_cuts d
        change cutOffset P.map SP.P_cuts SP.hP_cuts d < cutLen P.map SP.P_cuts SP.hP_cuts c.1
        rw [← hd]; exact hlt⟩, Finset.mem_univ _, ?_⟩
      change (P.map.σ ^ cutOffset P.map SP.P_cuts SP.hP_cuts d) c.1 = d
      rw [← hd]
      exact cutStart_pow_offset P.map SP.P_cuts SP.hP_cuts d
  -- Properties of runDarts
  have hrunDarts_card : ∀ b ∈ RP.B, (runDarts b).card = runLen b := by
    intro b hb
    have hinj : Function.Injective (fun t : Fin (runLen b) => (P.map.σ ^ t.1) b) := by
      intro t1 t2 heq
      dsimp only at heq
      have hu1 := (cutStart_offset_unique P.map RP.B RP.hB_meet hb t1.2).2
      have hu2 := (cutStart_offset_unique P.map RP.B RP.hB_meet hb t2.2).2
      rw [heq] at hu1
      exact Fin.ext (hu1.symm.trans hu2)
    simp [runDarts, Finset.card_image_of_injective _ hinj]
  have hrunDarts_mem_iff : ∀ b ∈ RP.B, ∀ d : P.map.D,
      d ∈ runDarts b ↔ (cutStart P.map RP.B RP.hB_meet d).1 = b := by
    intro b hb d
    simp only [runDarts, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact (cutStart_offset_unique P.map RP.B RP.hB_meet hb t.2).1
    · intro hstart
      refine ⟨⟨cutOffset P.map RP.B RP.hB_meet d, ?_⟩, ?_⟩
      · have hlt := cutOffset_lt_cutLen P.map RP.B RP.hB_meet d
        change cutOffset P.map RP.B RP.hB_meet d < cutLen P.map RP.B RP.hB_meet b
        rw [← hstart]; exact hlt
      · change (P.map.σ ^ cutOffset P.map RP.B RP.hB_meet d) b = d
        rw [← hstart]
        exact cutStart_pow_offset P.map RP.B RP.hB_meet d
  have hrunDarts_disj : ∀ b1 ∈ RP.B, ∀ b2 ∈ RP.B, b1 ≠ b2 →
      Disjoint (runDarts b1) (runDarts b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (hrunDarts_mem_iff b1 hb1 d).mp hd1
    have h2 := (hrunDarts_mem_iff b2 hb2 d).mp hd2
    exact hne (h1.symm.trans h2)
  -- Exact equality (pairedDarts Z).card = P_Z Z for every Z ∈ Clusters
  have hpaired_eq_PZ : ∀ Z ∈ Clusters, (pairedDarts Z).card = P_Z Z := by
    intro Z hZ
    have hbiU : pairedDarts Z = (retained Z).biUnion (fun b => runDarts b ∪ runDarts (RP.τ b)) := by
      ext d
      set b0 := (cutStart P.map RP.B RP.hB_meet d).1
      have hb0 : b0 ∈ RP.B := (cutStart P.map RP.B RP.hB_meet d).2
      have hpd := hpStart_of_dart d
      have hp1 : pStart d = pStart b0 := hpd.1
      have hp2 : pStart (P.map.α d) = pStart (RP.τ b0) := hpd.2
      simp only [pairedDarts, dartsOf, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨hdZ, hαnotS⟩
        have hb0Z : pStart b0 ∈ Z := hp1 ▸ hdZ
        have hτb0notS : pStart (RP.τ b0) ∉ S_del' := hp2 ▸ hαnotS
        have hadj : M_P.Adj (pStart b0) (pStart (RP.τ b0)) := ⟨d, hp1, hp2⟩
        have hτb0Z : pStart (RP.τ b0) ∈ Z := clustersOf_adj_mem M_P S_del hZ hb0Z hτb0notS hadj
        rcases RP.reps_part b0 hb0 with ⟨hb0R, _⟩ | ⟨_, hτb0R⟩
        · refine ⟨b0, Finset.mem_filter.mpr ⟨hb0R, hb0Z, hτb0Z⟩, Or.inl ?_⟩
          exact (hrunDarts_mem_iff b0 hb0 d).mpr rfl
        · refine ⟨RP.τ b0, Finset.mem_filter.mpr ⟨hτb0R, hτb0Z, by rw [RP.τ_invol b0 hb0]; exact hb0Z⟩,
            Or.inr ?_⟩
          rw [RP.τ_invol b0 hb0]
          exact (hrunDarts_mem_iff b0 hb0 d).mpr rfl
      · rintro ⟨b, hbRet, hd_in⟩
        have hbR : b ∈ RP.reps := (Finset.mem_filter.mp hbRet).1
        have hbB : b ∈ RP.B := RP.reps_sub hbR
        have hbZ : pStart b ∈ Z := (Finset.mem_filter.mp hbRet).2.1
        have hτbZ : pStart (RP.τ b) ∈ Z := (Finset.mem_filter.mp hbRet).2.2
        rcases hd_in with hdb | hdτb
        · have heq : b0 = b := (hrunDarts_mem_iff b hbB d).mp hdb
          rw [hp1, hp2, heq]
          exact ⟨hbZ, clustersOf_not_mem_S M_P S_del hZ hτbZ⟩
        · have heq : b0 = RP.τ b := (hrunDarts_mem_iff (RP.τ b) (RP.τ_mem b hbB) d).mp hdτb
          rw [hp1, hp2, heq, RP.τ_invol b hbB]
          exact ⟨hτbZ, clustersOf_not_mem_S M_P S_del hZ hbZ⟩
    rw [hbiU, Finset.card_biUnion]
    · have hterm : ∀ b ∈ retained Z, (runDarts b ∪ runDarts (RP.τ b)).card = 2 * runLen b := by
        intro b hb
        have hbB : b ∈ RP.B := RP.reps_sub (Finset.mem_filter.mp hb).1
        rw [Finset.card_union_of_disjoint (hrunDarts_disj b hbB (RP.τ b) (RP.τ_mem b hbB)
          (RP.τ_ne_self b hbB).symm)]
        rw [hrunDarts_card b hbB, hrunDarts_card (RP.τ b) (RP.τ_mem b hbB)]
        have hr : runLen (RP.τ b) = runLen b := RP.runLen_τ b hbB
        rw [hr]
        omega
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    · intro b1 hb1 b2 hb2 hne
      dsimp only [Function.onFun]
      have hb1R : b1 ∈ RP.reps := (Finset.mem_filter.mp hb1).1
      have hb2R : b2 ∈ RP.reps := (Finset.mem_filter.mp hb2).1
      have hb1B : b1 ∈ RP.B := RP.reps_sub hb1R
      have hb2B : b2 ∈ RP.B := RP.reps_sub hb2R
      have h12 : b1 ≠ RP.τ b2 := by
        intro h
        rcases RP.reps_part b2 hb2B with ⟨_, hτnot⟩ | ⟨hnot, _⟩
        · exact hτnot (h ▸ hb1R)
        · exact hnot hb2R
      have h21 : RP.τ b1 ≠ b2 := by
        intro h
        rcases RP.reps_part b1 hb1B with ⟨_, hτnot⟩ | ⟨hnot, _⟩
        · exact hτnot (h.symm ▸ hb2R)
        · exact hnot hb1R
      have hττ : RP.τ b1 ≠ RP.τ b2 := by
        intro h
        apply hne
        calc b1 = RP.τ (RP.τ b1) := (RP.τ_invol b1 hb1B).symm
          _ = RP.τ (RP.τ b2) := congrArg RP.τ h
          _ = b2 := RP.τ_invol b2 hb2B
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hrunDarts_disj b1 hb1B b2 hb2B hne,
              hrunDarts_disj b1 hb1B (RP.τ b2) (RP.τ_mem b2 hb2B) h12⟩,
             ⟨hrunDarts_disj (RP.τ b1) (RP.τ_mem b1 hb1B) b2 hb2B h21,
              hrunDarts_disj (RP.τ b1) (RP.τ_mem b1 hb1B) (RP.τ b2) (RP.τ_mem b2 hb2B) hττ⟩⟩
  -- Define b_Z and relate to addLen + lostDarts
  let b_Z : Finset Piece → ℕ := fun Z => H_Z Z - P_Z Z
  have hPZ_le_HZ : ∀ Z ∈ Clusters, P_Z Z ≤ H_Z Z ∧
      b_Z Z = (∑ c ∈ Z, SP.addLen c) + (lostDarts Z).card := by
    intro Z hZ
    have hsplit : (pairedDarts Z).card + (lostDarts Z).card = (dartsOf Z).card := by
      have h := Finset.card_filter_add_card_filter_not (s := dartsOf Z)
        (p := fun d => pStart (P.map.α d) ∉ S_del')
      simpa [pairedDarts, lostDarts] using h
    have hHZ_eq : H_Z Z = (∑ c ∈ Z, origLen c) + (∑ c ∈ Z, SP.addLen c) := by
      simp only [H_Z, totLen, SP.path_len, Finset.sum_add_distrib, origLen]
    rw [hpaired_eq_PZ Z hZ, hdartsOf_card Z] at hsplit
    refine ⟨by omega, by simp only [b_Z]; omega⟩
  -- Global bounds on deleted darts, H_Z, b_Z, I_Z
  let M_del : ℕ := ∑ c ∈ S_del', origLen c
  have hS_del_eta : (S_del'.card : ℝ) ≤ η * (SP.P_cuts.card : ℝ) := by
    have hcardV : Fintype.card M_P.V = SP.P_cuts.card := by
      change Fintype.card Piece = SP.P_cuts.card
      simp [Piece]
    rw [hcardV] at hS_del_card
    have hcsep := csep_div_sqrt_patK0_le_patEta (ε := ε) (d := d) (lam := lam) hε
    have hP0 : (0 : ℝ) ≤ (SP.P_cuts.card : ℝ) := Nat.cast_nonneg _
    have hEq : Csep * (SP.P_cuts.card : ℝ) / Real.sqrt (K0 : ℝ) =
        (Csep / Real.sqrt (K0 : ℝ)) * (SP.P_cuts.card : ℝ) := by ring
    exact le_trans hS_del_card (by rw [hEq]; exact mul_le_mul_of_nonneg_right hcsep hP0)
  have hM_del_le : (M_del : ℝ) ≤ 2 * η * (U : ℝ) * (H : ℝ) := by
    have hnat : M_del ≤ S_del'.card * (U * L) := by
      calc M_del = ∑ c ∈ S_del', origLen c := rfl
        _ ≤ ∑ _c ∈ S_del', (U * L) := Finset.sum_le_sum (fun c _ => SP.orig_le_UL c)
        _ = S_del'.card * (U * L) := by simp
    have hreal : (M_del : ℝ) ≤ (S_del'.card : ℝ) * ((U : ℝ) * (L : ℝ)) := by exact_mod_cast hnat
    have hcutsR : (SP.P_cuts.card : ℝ) * (L : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast SP.cuts_mul_L_le_two_H
    have hULnn : (0 : ℝ) ≤ (U : ℝ) * (L : ℝ) := by positivity
    have hηU : 0 ≤ η * (U : ℝ) := by have := patEta_pos (d := d) (lam := lam) hε; positivity
    calc (M_del : ℝ) ≤ (S_del'.card : ℝ) * ((U : ℝ) * (L : ℝ)) := hreal
      _ ≤ (η * (SP.P_cuts.card : ℝ)) * ((U : ℝ) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_del_eta hULnn
      _ = (η * (U : ℝ)) * ((SP.P_cuts.card : ℝ) * (L : ℝ)) := by ring
      _ ≤ (η * (U : ℝ)) * (2 * (H : ℝ)) := mul_le_mul_of_nonneg_left hcutsR hηU
      _ = 2 * η * (U : ℝ) * (H : ℝ) := by ring
  have hsum_orig_surv : ∑ Z ∈ Clusters, ∑ c ∈ Z, origLen c = H - M_del := by
    have hbiU := Finset.sum_biUnion (s := Clusters) (t := id) (f := origLen)
      (clustersOf_pairwiseDisjoint M_P S_del)
    have hbiU_eq : Clusters.biUnion id = Finset.univ \ S_del' := clustersOf_biUnion M_P S_del
    rw [hbiU_eq] at hbiU
    have htot : ∑ c : Piece, origLen c = H := sum_cutLen_eq_card_D P.map SP.P_cuts SP.hP_cuts
    have hadd : (∑ c ∈ Finset.univ \ S_del', origLen c) + (∑ c ∈ S_del', origLen c) =
        ∑ c : Piece, origLen c :=
      Finset.sum_sdiff (Finset.subset_univ S_del')
    dsimp only [id] at hbiU
    omega
  have hM_del_le_H : M_del ≤ H := by
    dsimp only [H]
    rw [← sum_cutLen_eq_card_D P.map SP.P_cuts SP.hP_cuts]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_HZ : (15 / 16 : ℝ) * (H : ℝ) ≤ ∑ Z ∈ Clusters, (H_Z Z : ℝ) := by
    have hge_nat : H - M_del ≤ ∑ Z ∈ Clusters, H_Z Z := by
      rw [← hsum_orig_surv]
      refine Finset.sum_le_sum (fun Z _ => ?_)
      simp only [H_Z, totLen, SP.path_len, origLen]
      exact Finset.sum_le_sum (fun c _ => Nat.le_add_right _ _)
    have hge_real : (H : ℝ) - (M_del : ℝ) ≤ ∑ Z ∈ Clusters, (H_Z Z : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sub hM_del_le_H]
      exact_mod_cast hge_nat
    have h16 := two_patEta_mul_patU_le_one_sixteenth ε d lam
    nlinarith
  have hsum_lost : ∑ Z ∈ Clusters, (lostDarts Z).card ≤ M_del := by
    have hdisj : Set.PairwiseDisjoint (Clusters : Set (Finset Piece)) lostDarts := by
      intro Z1 hZ1 Z2 hZ2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 : pStart d ∈ Z1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).2
      have h2 : pStart d ∈ Z2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).2
      exact Finset.disjoint_left.mp (clustersOf_pairwiseDisjoint M_P S_del hZ1 hZ2 hne) h1 h2
    rw [← Finset.card_biUnion hdisj]
    have hsub : (Clusters.biUnion lostDarts).image P.map.α ⊆ dartsOf S_del' := by
      intro d' hd'
      rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
      rcases Finset.mem_biUnion.mp hd with ⟨Z, _, hdZ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hdZ).2⟩
    calc (Clusters.biUnion lostDarts).card
        = ((Clusters.biUnion lostDarts).image P.map.α).card :=
          (Finset.card_image_of_injective _ P.map.α.injective).symm
      _ ≤ (dartsOf S_del').card := Finset.card_le_card hsub
      _ = M_del := hdartsOf_card S_del'
  have hsum_add_surv : ∑ Z ∈ Clusters, ∑ c ∈ Z, SP.addLen c ≤ ∑ c : Piece, SP.addLen c := by
    have hbiU := Finset.sum_biUnion (s := Clusters) (t := id) (f := SP.addLen)
      (clustersOf_pairwiseDisjoint M_P S_del)
    have hbiU_eq : Clusters.biUnion id = Finset.univ \ S_del' := clustersOf_biUnion M_P S_del
    rw [hbiU_eq] at hbiU
    dsimp only [id] at hbiU
    rw [← hbiU]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_bZ : ∑ Z ∈ Clusters, (b_Z Z : ℝ) ≤ (ε / 16) * (H : ℝ) := by
    have hnat : ∑ Z ∈ Clusters, b_Z Z ≤ (∑ c : Piece, SP.addLen c) + M_del := by
      have h1 : ∑ Z ∈ Clusters, b_Z Z =
          (∑ Z ∈ Clusters, ∑ c ∈ Z, SP.addLen c) + ∑ Z ∈ Clusters, (lostDarts Z).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun Z hZ => (hPZ_le_HZ Z hZ).2)
      omega
    have hreal : ∑ Z ∈ Clusters, (b_Z Z : ℝ) ≤
        ((∑ c : Piece, SP.addLen c : ℕ) : ℝ) + (M_del : ℝ) := by
      have h1 : ((∑ Z ∈ Clusters, b_Z Z : ℕ) : ℝ) ≤
          (((∑ c : Piece, SP.addLen c) + M_del : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_sum] using h1
    have hadd := SP.sum_addLen_le
    have h1 := two_patD0_div_patU_le (ε := ε) (d := d) (lam := lam) hε
    have h2 := two_patEta_mul_patU_le_eps ε d lam
    nlinarith
  have hsum_IZ : ∑ Z ∈ Clusters, (I_Z Z : ℝ) ≤ 12 * (H : ℝ) / (L : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Clusters : Set (Finset Piece)) retained := by
      intro Z1 hZ1 Z2 hZ2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have h1 : pStart b ∈ Z1 := (Finset.mem_filter.mp hb1).2.1
      have h2 : pStart b ∈ Z2 := (Finset.mem_filter.mp hb2).2.1
      exact Finset.disjoint_left.mp (clustersOf_pairwiseDisjoint M_P S_del hZ1 hZ2 hne) h1 h2
    have hnat : ∑ Z ∈ Clusters, I_Z Z ≤ 6 * SP.P_cuts.card := by
      calc ∑ Z ∈ Clusters, (retained Z).card
          = (Clusters.biUnion retained).card := (Finset.card_biUnion hdisj).symm
        _ ≤ RP.reps.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
        _ ≤ 6 * SP.P_cuts.card := RP.reps_card_le
    have hreal : ∑ Z ∈ Clusters, (I_Z Z : ℝ) ≤ 6 * (SP.P_cuts.card : ℝ) := by
      have h1 : ((∑ Z ∈ Clusters, I_Z Z : ℕ) : ℝ) ≤ ((6 * SP.P_cuts.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_sum] using h1
    have hcutsR : (SP.P_cuts.card : ℝ) * (L : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast SP.cuts_mul_L_le_two_H
    rw [le_div_iff₀ hL_pos]
    nlinarith
  -- Step 4: Good clusters and discarding any short intact-root cluster
  let isGood : Finset Piece → Prop :=
    fun Z => (b_Z Z : ℝ) ≤ ε * (H_Z Z : ℝ) ∧ (I_Z Z : ℝ) ≤ 192 * (H_Z Z : ℝ) / (L : ℝ)
  let goodClusters := Clusters.filter isGood
  have hsum_good : (13 / 16 : ℝ) * (H : ℝ) ≤ ∑ Z ∈ goodClusters, (H_Z Z : ℝ) := by
    have hterm_bound : ∀ Z ∈ Clusters,
        (H_Z Z : ℝ) ≤ (1 / ε) * (b_Z Z : ℝ) + ((L : ℝ) / 192) * (I_Z Z : ℝ) +
          (if isGood Z then (H_Z Z : ℝ) else 0) := by
      intro Z _
      have hbnn : (0 : ℝ) ≤ (1 / ε) * (b_Z Z : ℝ) :=
        mul_nonneg (div_nonneg zero_le_one hε.le) (Nat.cast_nonneg _)
      have hInn : (0 : ℝ) ≤ ((L : ℝ) / 192) * (I_Z Z : ℝ) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      by_cases hg : isGood Z
      · simp only [hg, ↓reduceIte]; linarith
      · simp only [hg, ↓reduceIte, add_zero]
        dsimp only [isGood] at hg
        push Not at hg
        by_cases hb1 : ε * (H_Z Z : ℝ) < (b_Z Z : ℝ)
        · have h1 : (H_Z Z : ℝ) ≤ (1 / ε) * (b_Z Z : ℝ) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]; linarith
          linarith
        · push Not at hb1
          have hI1 : 192 * (H_Z Z : ℝ) / (L : ℝ) < (I_Z Z : ℝ) := hg hb1
          have hI2 : 192 * (H_Z Z : ℝ) < (I_Z Z : ℝ) * (L : ℝ) := (div_lt_iff₀ hL_pos).mp hI1
          have h2 : (H_Z Z : ℝ) ≤ ((L : ℝ) / 192) * (I_Z Z : ℝ) := by linarith
          linarith
    have htot := Finset.sum_le_sum hterm_bound
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero] at htot
    have h1 : (1 / ε) * ∑ Z ∈ Clusters, (b_Z Z : ℝ) ≤ (1 / 16 : ℝ) * (H : ℝ) := by
      calc (1 / ε) * ∑ Z ∈ Clusters, (b_Z Z : ℝ)
          ≤ (1 / ε) * ((ε / 16) * (H : ℝ)) := mul_le_mul_of_nonneg_left hsum_bZ (by positivity)
        _ = (1 / 16 : ℝ) * (H : ℝ) := by field_simp
    have h2 : ((L : ℝ) / 192) * ∑ Z ∈ Clusters, (I_Z Z : ℝ) ≤ (1 / 16 : ℝ) * (H : ℝ) := by
      calc ((L : ℝ) / 192) * ∑ Z ∈ Clusters, (I_Z Z : ℝ)
          ≤ ((L : ℝ) / 192) * (12 * (H : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_IZ (by positivity)
        _ = (1 / 16 : ℝ) * (H : ℝ) := by field_simp; ring
    change (13 / 16 : ℝ) * (H : ℝ) ≤ ∑ Z ∈ Clusters.filter isGood, (H_Z Z : ℝ)
    linarith
  -- Short clusters: any Z ∈ Clusters with H_Z Z < L must be {c_root} with 2 * H_Z Z < H
  let shortGood := goodClusters.filter (fun Z => H_Z Z < L)
  let largeGood := goodClusters.filter (fun Z => ¬ (H_Z Z < L))
  have hshort_prop : ∀ Z ∈ shortGood,
      ∃ c0 : Piece, SP.isIntactOuter c0 ∧ Z = {c0} ∧ 2 * H_Z Z < H := by
    intro Z hZs
    have hZg : Z ∈ goodClusters := (Finset.mem_filter.mp hZs).1
    have hZC : Z ∈ Clusters := (Finset.mem_filter.mp hZg).1
    have hltL : H_Z Z < L := (Finset.mem_filter.mp hZs).2
    have hne : Z.Nonempty := (clustersOf_isComponent M_P S_del hZC).1
    rcases hne with ⟨c0, hc0⟩
    have hint : ∀ c ∈ Z, SP.isIntactOuter c := by
      intro c hc
      by_contra hnot
      have hLle := (SP.closed_of_not_intactOuter c hnot).2
      have hle_tot : L ≤ totLen c := by
        have := SP.path_len c
        change L ≤ (SP.piecePath c).length
        omega
      have hle_sum : totLen c ≤ H_Z Z :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
      omega
    have hZ_eq : Z = {c0} := by
      ext c
      simp only [Finset.mem_singleton]
      exact ⟨fun hc => SP.intactOuter_unique c c0 (hint c hc) (hint c0 hc0),
        fun h => h ▸ hc0⟩
    have hspec := SP.intactOuter_spec c0 (hint c0 hc0)
    have hHZ_c0 : H_Z Z = (SP.piecePath c0).length := by simp [H_Z, totLen, hZ_eq]
    refine ⟨c0, hint c0 hc0, hZ_eq, ?_⟩
    have h1 : (SP.piecePath c0).length + L ≤ H := hspec.2.2
    omega
  have hshort_le1 : shortGood.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro Z1 h1 Z2 h2
    rcases hshort_prop Z1 h1 with ⟨c1, hi1, rfl, _⟩
    rcases hshort_prop Z2 h2 with ⟨c2, hi2, rfl, _⟩
    rw [SP.intactOuter_unique c1 c2 hi1 hi2]
  have hsum_short_le : ∑ Z ∈ shortGood, (H_Z Z : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) := by
    by_cases hemp : shortGood = ∅
    · rw [hemp, Finset.sum_empty]; positivity
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨Z0, hZ0⟩
      have hEq : shortGood = {Z0} := by
        ext Z
        simp only [Finset.mem_singleton]
        exact ⟨fun hZ => Finset.card_le_one.mp hshort_le1 Z hZ Z0 hZ0, fun h => h ▸ hZ0⟩
      rw [hEq, Finset.sum_singleton]
      rcases hshort_prop Z0 hZ0 with ⟨_, _, _, h2lt⟩
      have h2R : 2 * (H_Z Z0 : ℝ) < (H : ℝ) := by exact_mod_cast h2lt
      linarith
  have hsum_large_pos : 0 < ∑ Z ∈ largeGood, (H_Z Z : ℝ) := by
    have hpart : ∑ Z ∈ shortGood, (H_Z Z : ℝ) + ∑ Z ∈ largeGood, (H_Z Z : ℝ) =
        ∑ Z ∈ goodClusters, (H_Z Z : ℝ) :=
      Finset.sum_filter_add_sum_filter_not goodClusters (fun Z => H_Z Z < L) (fun Z => (H_Z Z : ℝ))
    linarith
  have hlarge_ne : largeGood.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_large_pos
    exact lt_irrefl 0 hsum_large_pos
  rcases hlarge_ne with ⟨Z, hZl⟩
  have hZg : Z ∈ goodClusters := (Finset.mem_filter.mp hZl).1
  have hHZ_ge_L : L ≤ H_Z Z := by
    have := (Finset.mem_filter.mp hZl).2
    omega
  have hZC : Z ∈ Clusters := (Finset.mem_filter.mp hZg).1
  have hZgood : isGood Z := (Finset.mem_filter.mp hZg).2
  have hZcard_le : Z.card ≤ K0 := hS_del_comp Z (clustersOf_isComponent M_P S_del hZC)
  -- Step 5: Construct PairedPathSystem Γ r K0 C I ε L from Z and contradict hPF.no_pattern!
  let hasRootB : Bool := decide (∃ c ∈ Z, SP.isIntactOuter c)
  have hEnum_exists : ∃ e : Fin Z.card ≃ { c : Piece // c ∈ Z },
      hasRootB = true → ∃ hk0 : 0 < Z.card, SP.isIntactOuter (e ⟨0, hk0⟩).1 := by
    by_cases hr : ∃ c ∈ Z, SP.isIntactOuter c
    · rcases hr with ⟨c0, hc0, hint0⟩
      refine ⟨enumWithFirst Z c0 hc0, fun _ => ?_⟩
      have hpos : 0 < Z.card := Finset.card_pos.mpr ⟨c0, hc0⟩
      refine ⟨hpos, ?_⟩
      rwa [enumWithFirst_zero Z c0 hc0 hpos]
    · refine ⟨(Fin.castOrderIso (Fintype.card_coe Z).symm).toEquiv.trans
          (Fintype.equivFin { c : Piece // c ∈ Z }).symm, ?_⟩
      intro htrue
      exact absurd ((decide_eq_true_iff.mp htrue)) hr
  rcases hEnum_exists with ⟨enumZ, henumZ_root⟩
  let enumRet : Fin (retained Z).card ≃ { b : P.map.D // b ∈ retained Z } :=
    (Fin.castOrderIso (Fintype.card_coe (retained Z)).symm).toEquiv.trans
      (Fintype.equivFin { b : P.map.D // b ∈ retained Z }).symm
  let paths : Fin Z.card → List (OrientedEdge Γ) := fun i => SP.piecePath (enumZ i).1
  have hsum_paths : ∑ i : Fin Z.card, (paths i).length = H_Z Z := by
    calc ∑ i : Fin Z.card, (SP.piecePath (enumZ i).1).length
        = ∑ x : { c : Piece // c ∈ Z }, totLen x.1 :=
          Equiv.sum_comp enumZ (fun x : { c : Piece // c ∈ Z } => totLen x.1)
      _ = ∑ c ∈ Z, totLen c := Finset.sum_coe_sort Z totLen
  have htot_le_CL : ((∑ i : Fin Z.card, (paths i).length : ℕ) : ℝ) ≤ C * (L : ℝ) := by
    rw [hsum_paths]
    have hnat : H_Z Z ≤ K0 * ((U + D0) * L) := by
      calc H_Z Z = ∑ c ∈ Z, (SP.piecePath c).length := rfl
        _ ≤ ∑ _c ∈ Z, ((U + D0) * L) := Finset.sum_le_sum (fun c _ => SP.tot_le_UDL c)
        _ = Z.card * ((U + D0) * L) := by simp
        _ ≤ K0 * ((U + D0) * L) := Nat.mul_le_mul_right _ hZcard_le
    have hreal : (H_Z Z : ℝ) ≤ (K0 : ℝ) * (((U : ℝ) + (D0 : ℝ)) * (L : ℝ)) := by
      exact_mod_cast hnat
    simpa only [C, patC, mul_assoc] using hreal
  have hm_le_I : (retained Z).card ≤ I := by
    have h1 : ((retained Z).card : ℝ) ≤ 192 * (H_Z Z : ℝ) / (L : ℝ) := hZgood.2
    have hHZ_le : (H_Z Z : ℝ) ≤ C * (L : ℝ) := by rwa [hsum_paths] at htot_le_CL
    have h2 : 192 * (H_Z Z : ℝ) / (L : ℝ) ≤ 192 * C := by
      rw [div_le_iff₀ hL_pos]
      nlinarith
    have h3 : 192 * C ≤ (I : ℝ) := Nat.le_ceil _
    have h4 : ((retained Z).card : ℝ) ≤ (I : ℝ) := le_trans (le_trans h1 h2) h3
    exact_mod_cast h4
  let mkPair : Fin (retained Z).card → IntervalPair Z.card := fun j =>
    let b := (enumRet j).1
    have hbRet : b ∈ retained Z := (enumRet j).2
    have hc1 : pStart b ∈ Z := (Finset.mem_filter.mp hbRet).2.1
    have hc2 : pStart (RP.τ b) ∈ Z := (Finset.mem_filter.mp hbRet).2.2
    { p1 := enumZ.symm ⟨pStart b, hc1⟩
      a1 := pOff b
      p2 := enumZ.symm ⟨pStart (RP.τ b), hc2⟩
      a2 := pOff (RP.τ b)
      len := runLen b
      len_pos := cutLen_pos P.map RP.B RP.hB_meet b }
  have hsum_pairs : ∑ j : Fin (retained Z).card, (mkPair j).len = ∑ b ∈ retained Z, runLen b := by
    calc ∑ j : Fin (retained Z).card, runLen (enumRet j).1
        = ∑ x : { b : P.map.D // b ∈ retained Z }, runLen x.1 :=
          Equiv.sum_comp enumRet (fun x : { b : P.map.D // b ∈ retained Z } => runLen x.1)
      _ = ∑ b ∈ retained Z, runLen b := Finset.sum_coe_sort (retained Z) runLen
  -- Helper: dart corresponding to (f, pos) when pos < origLen (enumZ f)
  have hpair_dart : ∀ (j : Fin (retained Z).card) (side : Bool) (f : Fin Z.card) (pos : ℕ),
      (mkPair j).contains side f pos →
      let b0 := if side then RP.τ (enumRet j).1 else (enumRet j).1
      pos < origLen (enumZ f).1 ∧
      (cutStart P.map RP.B RP.hB_meet ((P.map.σ ^ pos) (enumZ f).1)).1 = b0 := by
    intro j side f pos hcont
    set b := (enumRet j).1
    have hbRet : b ∈ retained Z := (enumRet j).2
    have hbB : b ∈ RP.B := RP.reps_sub (Finset.mem_filter.mp hbRet).1
    cases side
    · simp only [IntervalPair.contains, Bool.false_eq_true, ↓reduceIte, mkPair] at hcont ⊢
      rcases hcont with ⟨rfl, ha1, hlt⟩
      have hce : (enumZ (enumZ.symm ⟨pStart b, (Finset.mem_filter.mp hbRet).2.1⟩)).1 = pStart b :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      rw [hce]
      have hbd : pOff b + runLen b ≤ origLen (pStart b) := RP.piece_in_bounds b hbB
      have ha1' : pOff b ≤ pos := ha1
      have hlt' : pos < pOff b + runLen b := hlt
      refine ⟨by omega, ?_⟩
      have ht : pos - pOff b < runLen b := by omega
      have hadd : pOff b + (pos - pOff b) = pos := by omega
      have hdart := RP.piece_dart_eq b hbB (pos - pOff b) ht
      change (P.map.σ ^ (pOff b + (pos - pOff b))) (pStart b).1 = (P.map.σ ^ (pos - pOff b)) b at hdart
      rw [hadd] at hdart
      change (cutStart P.map RP.B RP.hB_meet ((P.map.σ ^ pos) (pStart b).1)).1 = b
      rw [hdart]
      exact (cutStart_offset_unique P.map RP.B RP.hB_meet hbB ht).1
    · simp only [IntervalPair.contains, ↓reduceIte, mkPair] at hcont ⊢
      rcases hcont with ⟨rfl, ha2, hlt⟩
      have hce : (enumZ (enumZ.symm ⟨pStart (RP.τ b), (Finset.mem_filter.mp hbRet).2.2⟩)).1 =
          pStart (RP.τ b) :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      rw [hce]
      have hτB : RP.τ b ∈ RP.B := RP.τ_mem b hbB
      have hlenτ : runLen (RP.τ b) = runLen b := RP.runLen_τ b hbB
      have hbd : pOff (RP.τ b) + runLen (RP.τ b) ≤ origLen (pStart (RP.τ b)) :=
        RP.piece_in_bounds (RP.τ b) hτB
      have ha2' : pOff (RP.τ b) ≤ pos := ha2
      have hlt' : pos < pOff (RP.τ b) + runLen b := hlt
      refine ⟨by omega, ?_⟩
      have ht : pos - pOff (RP.τ b) < runLen (RP.τ b) := by omega
      have hadd : pOff (RP.τ b) + (pos - pOff (RP.τ b)) = pos := by omega
      have hdart := RP.piece_dart_eq (RP.τ b) hτB (pos - pOff (RP.τ b)) ht
      change (P.map.σ ^ (pOff (RP.τ b) + (pos - pOff (RP.τ b)))) (pStart (RP.τ b)).1 =
        (P.map.σ ^ (pos - pOff (RP.τ b))) (RP.τ b) at hdart
      rw [hadd] at hdart
      change (cutStart P.map RP.B RP.hB_meet ((P.map.σ ^ pos) (pStart (RP.τ b)).1)).1 = RP.τ b
      rw [hdart]
      exact (cutStart_offset_unique P.map RP.B RP.hB_meet hτB ht).1
  -- Assemble PairedPathSystem
  have hSys : PairedPathSystem Γ r K0 C I ε L := {
    k := Z.card
    hk_le := hZcard_le
    hasRoot := hasRootB
    paths := paths
    root_spec := fun hrt => by
      rcases henumZ_root hrt with ⟨hk0, hint⟩
      have hspec := SP.intactOuter_spec (enumZ ⟨0, hk0⟩).1 hint
      exact ⟨hk0, hspec.1, hspec.2.1⟩
    closed_spec := fun i hi => by
      refine (SP.closed_of_not_intactOuter (enumZ i).1 ?_).1
      intro hint
      have hrt : hasRootB = true := decide_eq_true ⟨(enumZ i).1, (enumZ i).2, hint⟩
      rcases henumZ_root hrt with ⟨hk0, hint0⟩
      have hsub : enumZ i = enumZ ⟨0, hk0⟩ :=
        Subtype.ext (SP.intactOuter_unique (enumZ i).1 (enumZ ⟨0, hk0⟩).1 hint hint0)
      have hi0 : i = ⟨0, hk0⟩ := enumZ.injective hsub
      exact hi hrt (congrArg Fin.val hi0)
    total_len_ge := by rw [hsum_paths]; exact hHZ_ge_L
    total_len_le := htot_le_CL
    m := (retained Z).card
    hm_le := hm_le_I
    pairs := mkPair
    in_bounds_1 := fun j => by
      dsimp only [mkPair, paths]
      set b := (enumRet j).1
      have hbRet : b ∈ retained Z := (enumRet j).2
      have hbB : b ∈ RP.B := RP.reps_sub (Finset.mem_filter.mp hbRet).1
      have hce : (enumZ (enumZ.symm ⟨pStart b, (Finset.mem_filter.mp hbRet).2.1⟩)).1 = pStart b :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      rw [hce, SP.path_len]
      have hbd : pOff b + runLen b ≤ origLen (pStart b) := RP.piece_in_bounds b hbB
      change pOff b + runLen b ≤ origLen (pStart b) + SP.addLen (pStart b)
      omega
    in_bounds_2 := fun j => by
      dsimp only [mkPair, paths]
      set b := (enumRet j).1
      have hbRet : b ∈ retained Z := (enumRet j).2
      have hbB : b ∈ RP.B := RP.reps_sub (Finset.mem_filter.mp hbRet).1
      have hce : (enumZ (enumZ.symm ⟨pStart (RP.τ b), (Finset.mem_filter.mp hbRet).2.2⟩)).1 =
          pStart (RP.τ b) :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      rw [hce, SP.path_len]
      have hbd : pOff (RP.τ b) + runLen (RP.τ b) ≤ origLen (pStart (RP.τ b)) :=
        RP.piece_in_bounds (RP.τ b) (RP.τ_mem b hbB)
      have hlenτ : runLen (RP.τ b) = runLen b := RP.runLen_τ b hbB
      change pOff (RP.τ b) + runLen b ≤ origLen (pStart (RP.τ b)) + SP.addLen (pStart (RP.τ b))
      omega
    disjoint_sides := fun j1 j2 s1 s2 hne f pos ⟨hc1, hc2⟩ => by
      have h1 := (hpair_dart j1 s1 f pos hc1).2
      have h2 := (hpair_dart j2 s2 f pos hc2).2
      have hbEq : (if s1 then RP.τ (enumRet j1).1 else (enumRet j1).1) =
          (if s2 then RP.τ (enumRet j2).1 else (enumRet j2).1) := h1.symm.trans h2
      have hj1R : (enumRet j1).1 ∈ RP.reps := (Finset.mem_filter.mp (enumRet j1).2).1
      have hj2R : (enumRet j2).1 ∈ RP.reps := (Finset.mem_filter.mp (enumRet j2).2).1
      have hj1B : (enumRet j1).1 ∈ RP.B := RP.reps_sub hj1R
      have hj2B : (enumRet j2).1 ∈ RP.B := RP.reps_sub hj2R
      cases s1 <;> cases s2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbEq
        exact hne (by congr 1; exact enumRet.injective (Subtype.ext hbEq))
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbEq
        rcases RP.reps_part (enumRet j2).1 hj2B with ⟨_, hτnot⟩ | ⟨hnot, _⟩
        · exact hτnot (hbEq ▸ hj1R)
        · exact hnot hj2R
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbEq
        rcases RP.reps_part (enumRet j1).1 hj1B with ⟨_, hτnot⟩ | ⟨hnot, _⟩
        · exact hτnot (hbEq.symm ▸ hj2R)
        · exact hnot hj1R
      · simp only [↓reduceIte] at hbEq
        have heq : (enumRet j1).1 = (enumRet j2).1 := by
          calc (enumRet j1).1 = RP.τ (RP.τ (enumRet j1).1) := (RP.τ_invol _ hj1B).symm
            _ = RP.τ (RP.τ (enumRet j2).1) := congrArg RP.τ hbEq
            _ = (enumRet j2).1 := RP.τ_invol _ hj2B
        exact hne (by congr 1; exact enumRet.injective (Subtype.ext heq))
    match_rev := fun j t ht => by
      dsimp only [mkPair, paths]
      set b := (enumRet j).1
      have hbRet : b ∈ retained Z := (enumRet j).2
      have hbB : b ∈ RP.B := RP.reps_sub (Finset.mem_filter.mp hbRet).1
      have hτB : RP.τ b ∈ RP.B := RP.τ_mem b hbB
      have hlenτ : runLen (RP.τ b) = runLen b := RP.runLen_τ b hbB
      have hc1 : (enumZ (enumZ.symm ⟨pStart b, (Finset.mem_filter.mp hbRet).2.1⟩)).1 = pStart b :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      have hc2 : (enumZ (enumZ.symm ⟨pStart (RP.τ b), (Finset.mem_filter.mp hbRet).2.2⟩)).1 =
          pStart (RP.τ b) :=
        congrArg Subtype.val (Equiv.apply_symm_apply enumZ _)
      have hbd1 : pOff b + runLen b ≤ origLen (pStart b) := RP.piece_in_bounds b hbB
      have hbd2 : pOff (RP.τ b) + runLen (RP.τ b) ≤ origLen (pStart (RP.τ b)) :=
        RP.piece_in_bounds (RP.τ b) hτB
      have ht' : t < runLen b := ht
      have h1lt : pOff b + t < origLen (pStart b) := by omega
      have h2lt : pOff (RP.τ b) + (runLen b - 1 - t) < origLen (pStart (RP.τ b)) := by omega
      have he1 : (SP.piecePath (enumZ (enumZ.symm ⟨pStart b, (Finset.mem_filter.mp hbRet).2.1⟩)).1)[pOff b + t]'(by
          rw [hc1, SP.path_len]; change pOff b + t < origLen (pStart b) + SP.addLen (pStart b); omega) =
          P.edge ((P.map.σ ^ t) b) := by
        have hpath := SP.path_orig_getElem (enumZ (enumZ.symm ⟨pStart b, (Finset.mem_filter.mp hbRet).2.1⟩)).1
          (pOff b + t) (by rw [hc1]; exact h1lt)
        rw [hpath, hc1]
        exact congrArg P.edge (RP.piece_dart_eq b hbB t ht')
      have he2 : (SP.piecePath (enumZ (enumZ.symm ⟨pStart (RP.τ b), (Finset.mem_filter.mp hbRet).2.2⟩)).1)[pOff (RP.τ b) + (runLen b - 1 - t)]'(by
          rw [hc2, SP.path_len]
          change pOff (RP.τ b) + (runLen b - 1 - t) < origLen (pStart (RP.τ b)) + SP.addLen (pStart (RP.τ b))
          omega) = P.edge (P.map.α ((P.map.σ ^ t) b)) := by
        have hpath := SP.path_orig_getElem (enumZ (enumZ.symm ⟨pStart (RP.τ b), (Finset.mem_filter.mp hbRet).2.2⟩)).1
          (pOff (RP.τ b) + (runLen b - 1 - t)) (by rw [hc2]; exact h2lt)
        rw [hpath, hc2]
        have ht2 : runLen b - 1 - t < runLen (RP.τ b) := by omega
        have hdart := RP.piece_dart_eq (RP.τ b) hτB (runLen b - 1 - t) ht2
        rw [hdart]
        exact congrArg P.edge (RP.α_rev b hbB t ht')
      rw [he1, he2]
      exact ⟨P.match_α _, P.reduced_α _⟩
    unpaired_le := by
      dsimp only
      rw [hsum_paths, hsum_pairs]
      have hle := (hPZ_le_HZ Z hZC).1
      have hsub : (H_Z Z : ℝ) - (P_Z Z : ℝ) = (b_Z Z : ℝ) := by
        dsimp only [b_Z]
        rw [Nat.cast_sub hle]
      have hPZ_cast : ((2 * ∑ b ∈ retained Z, runLen b : ℕ) : ℝ) = (P_Z Z : ℝ) := rfl
      rw [hPZ_cast, hsub]
      exact hZgood.1
  }
  exact hPF.no_pattern ⟨hSys⟩

end KeyEstimateProof

/-- Key Estimate: pattern-free graphs have no reduced spherical or rooted cone pictures. -/
theorem no_reduced_pictures_of_patternFree {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    {ε lam : ℝ} {d L : ℕ} {Γ : LabeledGraph S V} {r : V}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 1 ≤ d) (hlam : 1 ≤ lam) (hL : 3 ≤ L)
    (hPF : PatternFree ε d lam L Γ r) :
    (¬ Nonempty (ReducedSphericalPicture Γ)) ∧ (¬ Nonempty (ReducedRootedPicture Γ r)) := by
  constructor
  · rintro ⟨P⟩
    exact no_unified_picture_of_patternFree hε hε1 hd hlam hL hPF (UnifiedPicture.ofSpherical r P)
  · rintro ⟨P⟩
    exact no_unified_picture_of_patternFree hε hε1 hd hlam hL hPF (UnifiedPicture.ofRooted P)

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
