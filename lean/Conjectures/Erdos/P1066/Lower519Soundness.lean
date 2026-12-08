
import Conjectures.Erdos.P1066.Lower519CirclePack
import Conjectures.Erdos.P1066.Lower519Cert

section

/-!
# First-Principles Tight-6 Forcing Semantics & Multi-Round Trace Soundness

This module closes the 'forcing semantics (`tight-6 ⇒ lattice sites occupied`)' and
'forcing-chain evolution (`replayTrace`)' items from Gate 6's `M-1` scope list by working
directly on a Euclidean penny point set `X : Finset Plane` with pairwise distances `≥ 1`:

1. **`DetailedSoundModel X st`**: Refines `Lower5_19.SoundModel` from a global `nb_upper`
   axym to a clean **per-vertex neighborhood decomposition** (`N_X(emb u) ⊆ emb(nb u) ∪ extSet u`,
   `|extSet u| ≤ ext u`, Lemma C overlap when `pairSaving = 1`, injective `emb` on all `st.verts`,
   and Eisenstein lattice coordinates on `st.v2c`).
2. **`detailed_nb_upper`**: PROVES the global `nb_upper` bound
   `|(openNbPlane X T)| ≤ st.witnessN S forTarget` directly from the per-vertex decomposition
   via finite-set union arithmetic (eliminating `nb_upper` as an exterior axym!).
3. **`tight_six_forces_deg_six`**: Using exact zero-slack pigeonhole equality on
   `checkWitness st wS wN false (some atV) = true` together with `flankFree` and
   `occ + symFlanks + ext = 6`, PROVES that `emb atV` has **exactly `6` unit-distance neighbors**
   in `X`!
4. **`tight_six_forces_eisenstein_sites`**: Combines `tight_six_forces_deg_six` with
   `deg_six_forces_hexagon` (`Lower5_19_CirclePack.lean`) to PROVE from first principles on
   `Plane` that ALL `6` Eisenstein unit-lattice neighbors around `atV` MUST lie in `X`!
5. **`replayTrace_contradiction` & `all_912_leaves_contradiction`**: Conditional trace-induction
   bridge connecting `verifyLeaf b leaf = true` (proved for all 912 leaves by pure kernel `decide`
   in `Lower5_19_Cert.lean`) across the actual non-empty rounds of `leaf.trace` under any
   caller-supplied geometric invariant `Inv : StripState → Prop` projecting to `DetailedSoundModel X`!
-/

namespace Erdos1066.Lower5_19

open SimpleGraph

/-- Exact open neighborhood of `T ⊆ X` in the Euclidean unit-distance graph on `X : Finset Plane`. -/
noncomputable def openNbPlane (X T : Finset Plane) : Finset Plane :=
  X.filter (fun y => y ∉ T ∧ ∃ x ∈ T, dist x y = 1)

/-- Unit-distance neighbors of a single point `x` inside `X : Finset Plane`. -/
noncomputable def unitNbs (X : Finset Plane) (x : Plane) : Finset Plane :=
  X.filter (fun y => dist x y = 1)

/-- Exact Eisenstein lattice map `latPt origin e₁ (r, s) = origin + r • e₁ + s • rot60(e₁)`
where `e₁` is a unit vector on `Plane`. -/
noncomputable def latPt (origin e₁ : Plane) (c : Int × Int) : Plane :=
  let e₂ : Plane := rotFromX e₁ !₂[1 / 2, Real.sqrt 3 / 2]
  origin + (c.1 : ℝ) • e₁ + (c.2 : ℝ) • e₂

private lemma latPt_dir_eq_hexSite (origin e₁ : Plane) (_he₁ : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1)
    (c : Int × Int) (k : Fin 6) :
    let d := match k.1 with
      | 0 => ((1 : Int), (0 : Int))
      | 1 => (0, 1)
      | 2 => (-1, 1)
      | 3 => (-1, 0)
      | 4 => (0, -1)
      | _ => (1, -1)
    latPt origin e₁ (c.1 + d.1, c.2 + d.2) = hexSite (latPt origin e₁ c) e₁ k := by
  have hcos : ∀ j : Fin 6, Real.cos ((j.1 : ℝ) * (Real.pi / 3)) =
      match j.1 with
      | 0 => 1 | 1 => 1 / 2 | 2 => -(1 / 2) | 3 => -1 | 4 => -(1 / 2) | _ => 1 / 2 := by
    intro j
    fin_cases j
    · simp
    · simp [Real.cos_pi_div_three]
    · change Real.cos ((2 : ℝ) * (Real.pi / 3)) = -(1 / 2)
      rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    · change Real.cos ((3 : ℝ) * (Real.pi / 3)) = -1
      rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
    · change Real.cos ((4 : ℝ) * (Real.pi / 3)) = -(1 / 2)
      rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    · change Real.cos ((5 : ℝ) * (Real.pi / 3)) = 1 / 2
      rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin : ∀ j : Fin 6, Real.sin ((j.1 : ℝ) * (Real.pi / 3)) =
      match j.1 with
      | 0 => 0 | 1 => Real.sqrt 3 / 2 | 2 => Real.sqrt 3 / 2
      | 3 => 0 | 4 => -(Real.sqrt 3 / 2) | _ => -(Real.sqrt 3 / 2) := by
    intro j
    fin_cases j
    · simp
    · simp [Real.sin_pi_div_three]
    · change Real.sin ((2 : ℝ) * (Real.pi / 3)) = Real.sqrt 3 / 2
      rw [show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    · change Real.sin ((3 : ℝ) * (Real.pi / 3)) = 0
      rw [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.sin_pi]
    · change Real.sin ((4 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
      rw [show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    · change Real.sin ((5 : ℝ) * (Real.pi / 3)) = -(Real.sqrt 3 / 2)
      rw [show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.sin_two_pi_sub, Real.sin_pi_div_three]
  dsimp only
  have hc := hcos k
  have hs := hsin k
  fin_cases k <;> (
    ext i; fin_cases i <;> (
      simp only [latPt, hexSite, rotFromX, hc, hs,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_one, Int.cast_zero, Int.cast_neg]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring))

/-- Exact unit distance between adjacent Eisenstein lattice sites `c` and `c + (dr, ds)`. -/
lemma latPt_dir_dist_eq_one (origin e₁ : Plane) (he₁ : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1)
    (c : Int × Int) (k : Fin 6) :
    dist (hexSite (latPt origin e₁ c) e₁ k) (latPt origin e₁ c) = 1 := by
  have hsq : dist (hexSite (latPt origin e₁ c) e₁ k) (latPt origin e₁ c) ^ 2 = 1 := by
    rw [plane_dist_sq]
    dsimp only [hexSite, rotFromX]
    set θ : ℝ := (k.1 : ℝ) * (Real.pi / 3)
    have hsc := Real.sin_sq_add_cos_sq θ
    change (latPt origin e₁ c 0 + (e₁ 0 * Real.cos θ - e₁ 1 * Real.sin θ) - latPt origin e₁ c 0) ^ 2 +
      (latPt origin e₁ c 1 + (e₁ 1 * Real.cos θ + e₁ 0 * Real.sin θ) - latPt origin e₁ c 1) ^ 2 = 1
    linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * he₁ + hsc
  nlinarith [dist_nonneg (x := hexSite (latPt origin e₁ c) e₁ k) (y := latPt origin e₁ c)]

/-- **Refined Per-Vertex Sound Model on a Euclidean Penny Point Set `X : Finset Plane`:**
Replaces the global `nb_upper` axym of `Lower5_19.SoundModel` with an explicit per-vertex
neighborhood cover (`nb_cover`, `ext_card`, `lemC_overlap`), full injectivity on `st.verts`,
and an explicit Eisenstein frame on `st.v2c`. -/
structure DetailedSoundModel (X : Finset Plane) (st : StripState) where
  hX : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)
  emb : VId → Option Plane
  verts_some : ∀ u, st.hasVert u = true → ∃ x ∈ X, emb u = some x
  verts_inj : ∀ u v x, st.hasVert u = true → st.hasVert v = true →
    emb u = some x → emb v = some x → u = v
  sel_sub : ∀ u, st.isSel u = true → st.hasVert u = true
  nb_sub : ∀ u w, st.hasVert u = true → w ∈ st.neighbors u → st.hasVert w = true
  sep_nonadj : ∀ u v x y, st.isSel u = true → st.isSel v = true →
    st.isSep u v = true → emb u = some x → emb v = some y → dist x y ≠ 1
  extSet : VId → Finset Plane
  ext_sub : ∀ u, st.isSel u = true → extSet u ⊆ X
  ext_card : ∀ u, st.isSel u = true → (extSet u).card ≤ st.getExt u
  nb_cover : ∀ u x y, st.isSel u = true → emb u = some x → y ∈ X → dist x y = 1 →
    (∃ w ∈ st.neighbors u, emb w = some y) ∨ y ∈ extSet u
  lemC_overlap : ∀ (S : List VId) (forTarget : Option VId),
    st.pairSaving S forTarget = 1 →
    (extSet (VId.t 3) ∩ extSet (VId.t 4)).Nonempty
  origin : Plane
  e₁ : Plane
  he₁ : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1
  coord_eq : ∀ u c, st.getCoord u = some c → st.hasVert u = true ∧ emb u = some (latPt origin e₁ c)
  atCoord_eq : ∀ c w, st.getAtCoord c = some w →
    st.getCoord w = some c ∧ st.hasVert w = true ∧ emb w = some (latPt origin e₁ c)
  lattice_nb : ∀ u c₁ w c₂, st.getCoord u = some c₁ → st.getCoord w = some c₂ →
    eisNorm2 c₁ c₂ = 1 → w ∈ st.neighbors u

namespace DetailedSoundModel

/-- Embedded `Finset Plane` of a list of vertices `L`. -/
noncomputable def embedV {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) (L : List VId) : Finset Plane :=
  (L.filterMap M.emb).toFinset

lemma mem_embedV {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) (L : List VId) (p : Plane) :
    p ∈ M.embedV L ↔ ∃ u ∈ L, M.emb u = some p := by
  simp [embedV]

lemma card_embedV_le {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) (L : List VId) :
    (M.embedV L).card ≤ L.length := by
  calc (M.embedV L).card
      ≤ (L.filterMap M.emb).length := List.toFinset_card_le _
    _ ≤ L.length := List.length_filterMap_le _ _

private lemma vid_beq_iff (a b : VId) : (a == b) = true ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [BEq.beq, instBEqVId.beq] at h ⊢ <;> exact h
  · rintro rfl
    cases a <;> simp [BEq.beq, instBEqVId.beq]

private lemma list_elem_iff (x : VId) (xs : List VId) : xs.elem x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.elem_cons, List.mem_cons]
    cases hxy : (x == y)
    · simp [ih]
      rintro rfl
      have : (x == x) = true := (vid_beq_iff x x).mpr rfl
      rw [hxy] at this; cases this
    · have heq := (vid_beq_iff x y).mp hxy
      simp [heq]

private lemma allDistinct_nodup' : ∀ {S : List VId},
    StripState.allDistinct S = true → S.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [StripState.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, allDistinct_nodup' h.2⟩
    intro hmem
    have : xs.elem x = true := (list_elem_iff x xs).mpr hmem
    rw [h.1] at this; cases this

lemma card_embedV_eq {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {L : List VId}
    (hnd : L.Nodup) (hv : ∀ u ∈ L, st.hasVert u = true) :
    (M.embedV L).card = L.length := by
  induction L with
  | nil => simp [embedV]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu := hv u (List.mem_cons_self ..)
    obtain ⟨x, _, hx⟩ := M.verts_some u hu
    have hrest : ∀ v ∈ rest, st.hasVert v = true := fun v h => hv v (List.mem_cons_of_mem u h)
    have hnot : x ∉ M.embedV rest := by
      rw [mem_embedV]
      rintro ⟨v, hvr, hvx⟩
      exact hnd.1 ((M.verts_inj u v x hu (hrest v hvr) hx hvx) ▸ hvr)
    have hcons : M.embedV (u :: rest) = insert x (M.embedV rest) := by
      ext y; simp only [mem_embedV, Finset.mem_insert, List.mem_cons]
      constructor
      · rintro ⟨w, rfl | hw, hy⟩
        · left; rw [hx] at hy; exact (Option.some.inj hy).symm
        · right; exact ⟨w, hw, hy⟩
      · rintro (rfl | ⟨w, hw, hy⟩)
        · exact ⟨u, Or.inl rfl, hx⟩
        · exact ⟨w, Or.inr hw, hy⟩
    rw [hcons, Finset.card_insert_of_notMem hnot, ih hnd.2 hrest, List.length_cons]

private lemma mem_unionNeighbors_of_mem {st : StripState} {S : List VId} {u w : VId}
    (hu : u ∈ S) (hw : w ∈ st.neighbors u) : w ∈ st.unionNeighbors S := by
  have hfold_pres : ∀ (L : List VId) (acc : List VId) (z : VId),
      z ∈ acc → z ∈ L.foldl (fun a x => if a.elem x then a else x :: a) acc := by
    intro L; induction L with
    | nil => intro acc z hz; exact hz
    | cons y ys ih =>
      intro acc z hz
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact hz
      · exact List.mem_cons_of_mem y hz
  have hfold_in : ∀ (L : List VId) (acc : List VId) (z : VId),
      z ∈ L → z ∈ L.foldl (fun a x => if a.elem x then a else x :: a) acc := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
      intro acc z hz
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hz with rfl | hz'
      · apply hfold_pres
        cases he : acc.elem z
        · simp
        · simp [(list_elem_iff z acc).mp he]
      · exact ih _ z hz'
  have houter_pres : ∀ (L : List VId) (acc : List VId) (z : VId),
      z ∈ acc → z ∈ L.foldl (fun a v =>
        (st.neighbors v).foldl (fun b x => if b.elem x then b else x :: b) a) acc := by
    intro L; induction L with
    | nil => intro acc z hz; exact hz
    | cons y ys ih =>
      intro acc z hz
      simp only [List.foldl_cons]
      exact ih _ z (hfold_pres _ _ _ hz)
  have houter_in : ∀ (L : List VId) (acc : List VId),
      u ∈ L → w ∈ L.foldl (fun a v =>
        (st.neighbors v).foldl (fun b x => if b.elem x then b else x :: b) a) acc := by
    intro L; induction L with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      intro acc hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact houter_pres ys _ w (hfold_in (st.neighbors u) acc w hw)
      · exact ih _ hmem'
  exact houter_in S [] hu

private lemma sumExt_eq_sum {st : StripState} : ∀ (S : List VId),
    st.sumExt S = (S.map st.getExt).sum := by
  have hgen : ∀ (S : List VId) (init : Nat),
      S.foldl (fun acc u => acc + st.getExt u) init = init + (S.map st.getExt).sum := by
    intro S; induction S with
    | nil => intro init; simp
    | cons u rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      omega
  intro S
  simpa [StripState.sumExt] using hgen S 0

/-- Union of exterior neighbor sets over a vertex list `S`. -/
noncomputable def unionExt {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) (S : List VId) : Finset Plane :=
  S.toFinset.biUnion M.extSet

lemma card_unionExt_le_sumExt {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {S : List VId}
    (hnd : S.Nodup) (hsel : ∀ u ∈ S, st.isSel u = true) :
    (M.unionExt S).card ≤ st.sumExt S := by
  classical
  rw [sumExt_eq_sum]
  induction S with
  | nil => simp [unionExt]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu_sel := hsel u (List.mem_cons_self ..)
    have hrest_sel : ∀ v ∈ rest, st.isSel v = true := fun v h => hsel v (List.mem_cons_of_mem u h)
    have hun : M.unionExt (u :: rest) = M.extSet u ∪ M.unionExt rest := by
      simp [unionExt, Finset.biUnion_insert]
    rw [hun, List.map_cons, List.sum_cons]
    have h1 := Finset.card_union_le (M.extSet u) (M.unionExt rest)
    have h2 := M.ext_card u hu_sel
    have h3 := ih hnd.2 hrest_sel
    omega

/-- Sharpened exterior-union cardinality bound accounting for Lemma C pair overlap (`sav = 1`). -/
lemma card_unionExt_le_sub_sav {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {S : List VId} {forTarget : Option VId}
    (hnd : S.Nodup) (hsel : ∀ u ∈ S, st.isSel u = true) :
    (M.unionExt S).card ≤ st.sumExt S - st.pairSaving S forTarget := by
  classical
  by_cases hsav : st.pairSaving S forTarget = 1
  · rw [hsav]
    have hpair : VId.t 3 ∈ S ∧ VId.t 4 ∈ S := by
      dsimp only [StripState.pairSaving] at hsav
      split_ifs at hsav with hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨(list_elem_iff _ _).mp hc.1.2, (list_elem_iff _ _).mp hc.2⟩
    have h34_ne : VId.t 3 ≠ VId.t 4 := by decide
    have hov := M.lemC_overlap S forTarget hsav
    obtain ⟨z, hz⟩ := hov
    have hz3 : z ∈ M.extSet (VId.t 3) := (Finset.mem_inter.mp hz).1
    have hz4 : z ∈ M.extSet (VId.t 4) := (Finset.mem_inter.mp hz).2
    -- Split `S.toFinset = {t3, t4} ∪ rest`
    let restF : Finset VId := (S.toFinset.erase (VId.t 3)).erase (VId.t 4)
    have h3_in : VId.t 3 ∈ S.toFinset := List.mem_toFinset.mpr hpair.1
    have h4_in : VId.t 4 ∈ S.toFinset.erase (VId.t 3) :=
      Finset.mem_erase.mpr ⟨h34_ne.symm, List.mem_toFinset.mpr hpair.2⟩
    have hsplit : S.toFinset = insert (VId.t 3) (insert (VId.t 4) restF) := by
      dsimp only [restF]
      rw [Finset.insert_erase h4_in, Finset.insert_erase h3_in]
    have hbi : M.unionExt S = (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)) ∪ restF.biUnion M.extSet := by
      dsimp only [unionExt]
      rw [hsplit, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
    have hpair_card : (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)).card + 1 ≤
        (M.extSet (VId.t 3)).card + (M.extSet (VId.t 4)).card := by
      have hu := Finset.card_union_add_card_inter (M.extSet (VId.t 3)) (M.extSet (VId.t 4))
      have hi : 1 ≤ (M.extSet (VId.t 3) ∩ M.extSet (VId.t 4)).card :=
        Finset.card_pos.mpr ⟨z, hz⟩
      omega
    have hsum_eq : st.sumExt S = ∑ u ∈ S.toFinset, st.getExt u := by
      rw [sumExt_eq_sum]
      exact (List.sum_toFinset st.getExt hnd).symm
    have h3_not_in_rest : VId.t 3 ∉ insert (VId.t 4) restF := by
      simp [restF, h34_ne]
    have h4_not_in_rest : VId.t 4 ∉ restF := by simp [restF]
    have hsum_split : ∑ u ∈ S.toFinset, st.getExt u =
        st.getExt (VId.t 3) + st.getExt (VId.t 4) + ∑ u ∈ restF, st.getExt u := by
      rw [hsplit, Finset.sum_insert h3_not_in_rest, Finset.sum_insert h4_not_in_rest]; omega
    have hrest_le : (restF.biUnion M.extSet).card ≤ ∑ u ∈ restF, st.getExt u := by
      calc (restF.biUnion M.extSet).card
          ≤ ∑ u ∈ restF, (M.extSet u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ restF, st.getExt u := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huS : u ∈ S := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
            exact M.ext_card u (hsel u huS)
    have hc3 := M.ext_card (VId.t 3) (hsel _ hpair.1)
    have hc4 := M.ext_card (VId.t 4) (hsel _ hpair.2)
    have hu_all := Finset.card_union_le (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)) (restF.biUnion M.extSet)
    rw [hbi, hsum_eq, hsum_split]
    omega
  · have hsav0 : st.pairSaving S forTarget = 0 := by
      dsimp only [StripState.pairSaving] at hsav ⊢
      split_ifs at hsav ⊢ <;> omega
    rw [hsav0, Nat.sub_zero]
    exact M.card_unionExt_le_sumExt hnd hsel

/-- **Derived Cover Lemma:** `openNbPlane X (embedV S)` is contained in
`embedV (unionNeighbors st S) ∪ unionExt S`. -/
lemma openNbPlane_subset_cover {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {S : List VId}
    (hsel : ∀ u ∈ S, st.isSel u = true) :
    openNbPlane X (M.embedV S) ⊆ M.embedV (st.unionNeighbors S) ∪ M.unionExt S := by
  intro y hy
  simp only [openNbPlane, Finset.mem_filter] at hy
  rcases hy with ⟨hyX, _, x, hxT, hdist⟩
  rw [mem_embedV] at hxT
  obtain ⟨u, huS, hux⟩ := hxT
  rcases M.nb_cover u x y (hsel u huS) hux hyX hdist with ⟨w, hw_nb, hwy⟩ | hy_ext
  · apply Finset.mem_union_left
    rw [mem_embedV]
    exact ⟨w, mem_unionNeighbors_of_mem huS hw_nb, hwy⟩
  · apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huS, hy_ext⟩

/-- **Proved Global Neighborhood Bound (`nb_upper` derived, NOT assumed!):**
`|(openNbPlane X (embedV S))| ≤ st.witnessN S forTarget`. -/
theorem detailed_nb_upper {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {S : List VId} {forTarget : Option VId}
    (hdist : StripState.allDistinct S = true)
    (hsel : ∀ u ∈ S, st.isSel u = true) :
    (openNbPlane X (M.embedV S)).card ≤ st.witnessN S forTarget := by
  have hnd := allDistinct_nodup' hdist
  have hsub := M.openNbPlane_subset_cover hsel
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (M.embedV (st.unionNeighbors S)) (M.unionExt S)
  have h3 := M.card_embedV_le (st.unionNeighbors S)
  have h4 := M.card_unionExt_le_sub_sav (forTarget := forTarget) hnd hsel
  have hle_sav : st.pairSaving S forTarget ≤ st.sumExt S := by
    by_cases hs : st.pairSaving S forTarget = 1
    · rw [hs]
      dsimp only [StripState.pairSaving] at hs
      split_ifs at hs with hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have h3in : VId.t 3 ∈ S := (list_elem_iff _ _).mp hc.1.2
      have h3ext : st.getExt (VId.t 3) = 2 := hc.1.1.1.1.1.2
      rw [sumExt_eq_sum]
      have hmem_map : 2 ∈ S.map st.getExt := by
        rw [← h3ext]; exact List.mem_map_of_mem h3in
      have hle := List.le_sum_of_mem hmem_map
      omega
    · have hs0 : st.pairSaving S forTarget = 0 := by
        dsimp only [StripState.pairSaving] at hs ⊢
        split_ifs at hs ⊢ <;> omega
      omega
  dsimp only [StripState.witnessN]
  omega

/-- Embedding independence directly on `X : Finset Plane`. -/
lemma embedV_indep {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st) {S : List VId}
    (hsel : ∀ u ∈ S, st.isSel u = true)
    (hp : st.allPairsIndep S = true) :
    (M.embedV S : Set Plane).Pairwise (fun x y => dist x y ≠ 1) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_embedV] at hx hy
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  have huv : u ≠ v := by intro h; subst h; rw [hux] at hvy; exact hxy (Option.some.inj hvy)
  have hsep_or : st.isSep u v = true ∨ st.isSep v u = true := by
    clear hxy hux hvy hsel
    induction S with
    | nil => cases hu
    | cons a rest ih =>
      simp only [StripState.allPairsIndep, Bool.and_eq_true, List.all_eq_true] at hp
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact (huv rfl).elim
        · exact Or.inl (hp.1 v hv').1
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inr (hp.1 u hu').1
        · exact ih hp.2 hu' hv'
  rcases hsep_or with h1 | h2
  · exact M.sep_nonadj u v x y (hsel u hu) (hsel v hv) h1 hux hvy
  · rw [dist_comm]
    exact M.sep_nonadj v u y x (hsel v hv) (hsel u hu) h2 hvy hux

/-- **Final Witness Contradiction Directly on `X : Finset Plane` (derived from `DetailedSoundModel`):** -/
theorem detailed_final_contradiction {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    {S : List VId} {N : Nat}
    (hchk : st.checkWitness S N true none = true) : False := by
  simp only [StripState.checkWitness, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, ↓reduceIte] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hne, hdist⟩, _⟩, hsel⟩, hind⟩, _, hNeq, h5N⟩
  have hne' : S ≠ [] := List.isEmpty_eq_false_iff.mp hne
  have hnd := allDistinct_nodup' hdist
  set T := M.embedV S
  have hTsub : T ⊆ X := by
    intro x hx; rw [mem_embedV] at hx
    obtain ⟨u, huS, hux⟩ := hx
    obtain ⟨x', hx'X, hux'⟩ := M.verts_some u (M.sel_sub u (hsel u huS))
    rw [hux] at hux'; exact (Option.some.inj hux') ▸ hx'X
  have hTcard : T.card = S.length := M.card_embedV_eq hnd (fun u h => M.sel_sub u (hsel u h))
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have : S.length = 0 := by rw [← hTcard, hemp, Finset.card_empty]
    exact hne' (List.eq_nil_of_length_eq_zero this)
  have hTind := M.embedV_indep hsel hind
  have hnb : (openNbPlane X T).card ≤ st.witnessN S none :=
    M.detailed_nb_upper (forTarget := none) hdist hsel
  have hstrict := hmin T hTsub hTne hTind
  omega

/-- **Zero-Slack Equality Forcing Directly on `X : Finset Plane`:**
If `st.checkWitness S N false (some v) = true` on a `5/19`-minimal counterexample `X`,
then `(openNbPlane X (M.embedV S)).card = N` AND `openNbPlane X (M.embedV S)` EQUALS the
entire pessimistic cover `M.embedV (st.unionNeighbors S) ∪ M.unionExt S`! -/
theorem detailed_force_exact_cover {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    {S : List VId} {N : Nat} {v : VId}
    (hchk : st.checkWitness S N false (some v) = true) :
    (openNbPlane X (M.embedV S)).card = N ∧
    openNbPlane X (M.embedV S) = M.embedV (st.unionNeighbors S) ∪ M.unionExt S ∧
    Disjoint (M.embedV (st.unionNeighbors S)) (M.unionExt S) ∧
    (M.extSet v).card = st.getExt v ∧
    ∀ u ∈ S, u ≠ v → Disjoint (M.extSet v) (M.extSet u) := by
  classical
  simp only [StripState.checkWitness, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hne, hdist⟩, hvS_b⟩, hsel⟩, hind⟩, _, hNeq, h5N⟩
  have hne' : S ≠ [] := List.isEmpty_eq_false_iff.mp hne
  have hvS : v ∈ S := (list_elem_iff v S).mp hvS_b
  have hnd := allDistinct_nodup' hdist
  set T := M.embedV S
  have hTsub : T ⊆ X := by
    intro x hx; rw [mem_embedV] at hx
    obtain ⟨u, huS, hux⟩ := hx
    obtain ⟨x', hx'X, hux'⟩ := M.verts_some u (M.sel_sub u (hsel u huS))
    rw [hux] at hux'; exact (Option.some.inj hux') ▸ hx'X
  have hTcard : T.card = S.length := M.card_embedV_eq hnd (fun u h => M.sel_sub u (hsel u h))
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have : S.length = 0 := by rw [← hTcard, hemp, Finset.card_empty]
    exact hne' (List.eq_nil_of_length_eq_zero this)
  have hTind := M.embedV_indep hsel hind
  have hstrict := hmin T hTsub hTne hTind
  have hsub : openNbPlane X T ⊆ M.embedV (st.unionNeighbors S) ∪ M.unionExt S :=
    M.openNbPlane_subset_cover hsel
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_add_card_inter (M.embedV (st.unionNeighbors S)) (M.unionExt S)
  have h3 := M.card_embedV_le (st.unionNeighbors S)
  have h4 := M.card_unionExt_le_sub_sav (forTarget := some v) hnd hsel
  have hnb_up : (openNbPlane X T).card ≤ st.witnessN S (some v) :=
    M.detailed_nb_upper (forTarget := some v) hdist hsel
  -- Exact zero slack: `openNbPlane.card = N = witnessN`!
  have hle_sav : st.pairSaving S (some v) ≤ st.sumExt S := by
    by_cases hs : st.pairSaving S (some v) = 1
    · rw [hs]
      dsimp only [StripState.pairSaving] at hs
      split_ifs at hs with hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have h3in : VId.t 3 ∈ S := (list_elem_iff _ _).mp hc.1.2
      have h3ext : st.getExt (VId.t 3) = 2 := hc.1.1.1.1.1.2
      rw [sumExt_eq_sum]
      have hmem_map : 2 ∈ S.map st.getExt := by rw [← h3ext]; exact List.mem_map_of_mem h3in
      have hle := List.le_sum_of_mem hmem_map
      omega
    · have hs0 : st.pairSaving S (some v) = 0 := by
        dsimp only [StripState.pairSaving] at hs ⊢; split_ifs at hs ⊢ <;> omega
      omega
  have hcard_eq : (openNbPlane X T).card = N := by omega
  have hcov_card_eq : (M.embedV (st.unionNeighbors S) ∪ M.unionExt S).card = N := by
    dsimp only [StripState.witnessN] at hNeq hnb_up; omega
  have hcov_eq : openNbPlane X T = M.embedV (st.unionNeighbors S) ∪ M.unionExt S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hinter_zero : (M.embedV (st.unionNeighbors S) ∩ M.unionExt S).card = 0 := by
    dsimp only [StripState.witnessN] at hNeq; omega
  have hdisj_nb_ext : Disjoint (M.embedV (st.unionNeighbors S)) (M.unionExt S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)
  have hext_eq : (M.unionExt S).card = st.sumExt S - st.pairSaving S (some v) := by
    dsimp only [StripState.witnessN] at hNeq; omega
  -- Split `v` out of `S.toFinset`! Note `pairSaving S (some v)` NEVER uses `v`!
  let restF : Finset VId := S.toFinset.erase v
  have hv_in : v ∈ S.toFinset := List.mem_toFinset.mpr hvS
  have hv_notin_rest : v ∉ restF := Finset.notMem_erase v S.toFinset
  have hsplit : S.toFinset = insert v restF := (Finset.insert_erase hv_in).symm
  have hbi : M.unionExt S = M.extSet v ∪ restF.biUnion M.extSet := by
    dsimp only [unionExt]; rw [hsplit, Finset.biUnion_insert]
  have hsum_eq : st.sumExt S = st.getExt v + ∑ u ∈ restF, st.getExt u := by
    rw [sumExt_eq_sum, ← List.sum_toFinset st.getExt hnd, hsplit, Finset.sum_insert hv_notin_rest]
  -- Bound `(restF.biUnion M.extSet).card ≤ (∑ u ∈ restF, st.getExt u) - st.pairSaving S (some v)`
  have hrest_bound : (restF.biUnion M.extSet).card ≤
      (∑ u ∈ restF, st.getExt u) - st.pairSaving S (some v) ∧
      st.pairSaving S (some v) ≤ ∑ u ∈ restF, st.getExt u := by
    by_cases hsav : st.pairSaving S (some v) = 1
    · rw [hsav]
      have hcond := hsav
      dsimp only [StripState.pairSaving] at hcond
      split_ifs at hcond with hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hv_ne3 : v ≠ VId.t 3 := by
        intro h; have hne := hc.1.1.1.2; rw [h] at hne; exact absurd hne (by decide)
      have hv_ne4 : v ≠ VId.t 4 := by
        intro h; have hne := hc.1.1.2; rw [h] at hne; exact absurd hne (by decide)
      have h3_in_rest : VId.t 3 ∈ restF :=
        Finset.mem_erase.mpr ⟨hv_ne3.symm, List.mem_toFinset.mpr ((list_elem_iff _ _).mp hc.1.2)⟩
      have h4_in_rest : VId.t 4 ∈ restF.erase (VId.t 3) :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
          ⟨hv_ne4.symm, List.mem_toFinset.mpr ((list_elem_iff _ _).mp hc.2)⟩⟩
      let rest2 := (restF.erase (VId.t 3)).erase (VId.t 4)
      have hr_split : restF = insert (VId.t 3) (insert (VId.t 4) rest2) := by
        dsimp only [rest2]; rw [Finset.insert_erase h4_in_rest, Finset.insert_erase h3_in_rest]
      have hov := M.lemC_overlap S (some v) hsav
      obtain ⟨z, hz⟩ := hov
      have hpair_card : (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)).card + 1 ≤
          (M.extSet (VId.t 3)).card + (M.extSet (VId.t 4)).card := by
        have hu := Finset.card_union_add_card_inter (M.extSet (VId.t 3)) (M.extSet (VId.t 4))
        have hi : 1 ≤ (M.extSet (VId.t 3) ∩ M.extSet (VId.t 4)).card := Finset.card_pos.mpr ⟨z, hz⟩
        omega
      have h3_not : VId.t 3 ∉ insert (VId.t 4) rest2 := by simp [rest2]
      have h4_not : VId.t 4 ∉ rest2 := by simp [rest2]
      have hr_sum : ∑ u ∈ restF, st.getExt u =
          st.getExt (VId.t 3) + st.getExt (VId.t 4) + ∑ u ∈ rest2, st.getExt u := by
        rw [hr_split, Finset.sum_insert h3_not, Finset.sum_insert h4_not]; omega
      have hr2_le : (rest2.biUnion M.extSet).card ≤ ∑ u ∈ rest2, st.getExt u := by
        calc (rest2.biUnion M.extSet).card
            ≤ ∑ u ∈ rest2, (M.extSet u).card := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ rest2, st.getExt u := Finset.sum_le_sum fun u hu => M.ext_card u (hsel u
              (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))))
      have h3c := M.ext_card (VId.t 3) (hsel _ ((list_elem_iff _ _).mp hc.1.2))
      have h4c := M.ext_card (VId.t 4) (hsel _ ((list_elem_iff _ _).mp hc.2))
      have h3ext : st.getExt (VId.t 3) = 2 := hc.1.1.1.1.1.2
      have hbi_r : restF.biUnion M.extSet =
          (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)) ∪ rest2.biUnion M.extSet := by
        rw [hr_split, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
      have hu_r := Finset.card_union_le (M.extSet (VId.t 3) ∪ M.extSet (VId.t 4)) (rest2.biUnion M.extSet)
      rw [hbi_r, hr_sum]
      constructor <;> omega
    · have hs0 : st.pairSaving S (some v) = 0 := by
        dsimp only [StripState.pairSaving] at hsav ⊢
        split_ifs at hsav ⊢ <;> omega
      rw [hs0, Nat.sub_zero]
      refine ⟨?_, Nat.zero_le _⟩
      calc (restF.biUnion M.extSet).card
          ≤ ∑ u ∈ restF, (M.extSet u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ restF, st.getExt u := Finset.sum_le_sum fun u hu =>
            M.ext_card u (hsel u (List.mem_toFinset.mp (Finset.mem_of_mem_erase hu)))
  have hvi := Finset.card_union_add_card_inter (M.extSet v) (restF.biUnion M.extSet)
  have hvc := M.ext_card v (hsel v hvS)
  rw [hbi] at hext_eq
  have hv_card_eq : (M.extSet v).card = st.getExt v := by omega
  have hv_inter_zero : (M.extSet v ∩ restF.biUnion M.extSet).card = 0 := by omega
  have hv_disj : Disjoint (M.extSet v) (restF.biUnion M.extSet) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hv_inter_zero)
  refine ⟨hcard_eq, hcov_eq, hdisj_nb_ext, hv_card_eq, ?_⟩
  intro u huS huv
  have hu_rest : u ∈ restF := Finset.mem_erase.mpr ⟨huv, List.mem_toFinset.mpr huS⟩
  exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem M.extSet hu_rest) hv_disj

/-- **First-Principles Tight-6 Degree Theorem (`deg_X(emb atV) = 6`):**
When `st.checkLatticeStep atV wS wN = some miss` succeeds on a `5/19`-minimal counterexample `X`
realizing `DetailedSoundModel X st`, zero-slack equality + `flankFree` + Eisenstein unit
distances PROVE that `emb atV` has **exactly `6` unit-distance neighbors** in `X`! -/
theorem tight_six_forces_deg_six {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    {atV : VId} {wS : List VId} {wN : Nat} {miss : List (Int × Int)}
    (hstep : st.checkLatticeStep atV wS wN = some miss)
    (hcv : ∃ c, st.getCoord atV = some c)
    -- Every symbolic flank of `atV` listed in `st.neighbors atV` is distinct from all lattice neighbors of `atV`
    -- (automatic since `isRS u && getCoord u = none`!)
    : ∃ x ∈ X, M.emb atV = some x ∧ (unitNbs X x).card = 6 := by
  classical
  -- Unpack `checkLatticeStep`
  obtain ⟨cv, hcv_eq⟩ := hcv
  have hstep' := hstep
  dsimp only [StripState.checkLatticeStep] at hstep'
  rw [hcv_eq] at hstep'
  dsimp only at hstep'
  split_ifs at hstep' with hchk _ _ hflank htight _
  have hchk_t : st.checkWitness wS wN false (some atV) = true := by
    cases h : st.checkWitness wS wN false (some atV)
    · rw [h] at hchk; simp at hchk
    · rfl
  have hflank_t : ((st.neighbors atV).filter (fun u => isRS u && (st.getCoord u).isNone)).all
      (fun sf => wS.all (fun other => other == atV || !st.hasEdge other sf)) = true := by
    cases h : ((st.neighbors atV).filter (fun u => isRS u && (st.getCoord u).isNone)).all
      (fun sf => wS.all (fun other => other == atV || !st.hasEdge other sf))
    · rw [h] at hflank; simp at hflank
    · rfl
  set occDirs := eisDirs.filter (fun (d : Int × Int) => (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome)
  set symFlanks := (st.neighbors atV).filter (fun u => isRS u && (st.getCoord u).isNone)
  have htight_eq : occDirs.length + symFlanks.length + st.getExt atV = 6 := by
    have hnot : (occDirs.length + symFlanks.length + st.getExt atV != 6) = false := by
      cases h : (occDirs.length + symFlanks.length + st.getExt atV != 6)
      · rfl
      · exact (htight h).elim
    simpa [bne_iff_ne] using hnot
  -- Get `x = latPt origin e₁ cv ∈ X`
  obtain ⟨hatV_v, hatV_emb⟩ := M.coord_eq atV cv hcv_eq
  obtain ⟨x, hxX, hax⟩ := M.verts_some atV hatV_v
  have hx_lat : x = latPt M.origin M.e₁ cv := by rw [hatV_emb] at hax; exact Option.some.inj hax.symm
  -- Apply zero-slack equality forcing!
  obtain ⟨_, hcov_eq, hdisj_nb_ext, hext_card, hext_disj⟩ :=
    M.detailed_force_exact_cover hmin hchk_t
  -- Extract `atV ∈ wS`, `hsel`, and `allDistinct` from `hchk_t`
  have hchk_unpack := hchk_t
  simp only [StripState.checkWitness, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at hchk_unpack
  rcases hchk_unpack with ⟨⟨⟨⟨⟨_, _⟩, hatV_in_b⟩, hsel⟩, _⟩, _, _, _⟩
  have hatV_in : atV ∈ wS := (list_elem_iff atV wS).mp hatV_in_b
  -- 1. Every `y ∈ M.extSet atV` MUST be in `unitNbs X x`!
  -- Proof: `y ∈ M.unionExt wS ⊆ openNbPlane X T`, so `y ∈ X` and `∃ u ∈ wS` with `dist (emb u) y = 1`.
  -- Since `y ∉ M.embedV (unionNeighbors wS)` and `y ∉ M.extSet u` for `u ≠ atV`, by `nb_cover` we MUST have `u = atV`!
  have hext_in_nbs : M.extSet atV ⊆ unitNbs X x := by
    intro y hy
    have hy_uext : y ∈ M.unionExt wS := Finset.mem_biUnion.mpr ⟨atV, List.mem_toFinset.mpr hatV_in, hy⟩
    have hy_open : y ∈ openNbPlane X (M.embedV wS) := by
      rw [hcov_eq]; exact Finset.mem_union_right _ hy_uext
    simp only [openNbPlane, Finset.mem_filter] at hy_open
    rcases hy_open with ⟨hyX, _, z, hzT, hzy⟩
    rw [mem_embedV] at hzT
    obtain ⟨u, huS, huz⟩ := hzT
    by_cases huv : u = atV
    · subst huv
      rw [hax] at huz; cases Option.some.inj huz
      exact Finset.mem_filter.mpr ⟨hyX, hzy⟩
    · exfalso
      rcases M.nb_cover u z y (hsel u huS) huz hyX hzy with ⟨w, hw_nb, hwy⟩ | hy_u
      · have hy_nb : y ∈ M.embedV (st.unionNeighbors wS) := by
          rw [mem_embedV]; exact ⟨w, mem_unionNeighbors_of_mem huS hw_nb, hwy⟩
        exact Finset.disjoint_left.mp hdisj_nb_ext hy_nb hy_uext
      · exact Finset.disjoint_left.mp (hext_disj u huS huv) hy hy_u
  -- 2. Every symbolic flank `sf ∈ symFlanks` embeds to a vertex `y ∈ unitNbs X x`!
  -- Proof: `sf ∈ st.neighbors atV ⊆ unionNeighbors wS`, so `y ∈ openNbPlane X T`, so `∃ u ∈ wS` adjacent to `y`.
  -- `y ∉ unionExt wS` (by `hdisj_nb_ext`), so by `nb_cover`, `∃ w ∈ st.neighbors u` with `emb w = y`.
  -- By `verts_inj`, `w = sf`, so `sf ∈ st.neighbors u`, which by `flankFree` forces `u = atV`!
  have hsf_in_nbs : M.embedV symFlanks ⊆ unitNbs X x := by
    intro y hy
    rw [mem_embedV] at hy
    obtain ⟨sf, hsf_mem, hsf_emb⟩ := hy
    have hsf_nb : sf ∈ st.neighbors atV := (List.mem_filter.mp hsf_mem).1
    have hsf_v : st.hasVert sf = true := M.nb_sub atV sf hatV_v hsf_nb
    have hy_nb : y ∈ M.embedV (st.unionNeighbors wS) := by
      rw [mem_embedV]; exact ⟨sf, mem_unionNeighbors_of_mem hatV_in hsf_nb, hsf_emb⟩
    have hy_open : y ∈ openNbPlane X (M.embedV wS) := by
      rw [hcov_eq]; exact Finset.mem_union_left _ hy_nb
    simp only [openNbPlane, Finset.mem_filter] at hy_open
    rcases hy_open with ⟨hyX, _, z, hzT, hzy⟩
    rw [mem_embedV] at hzT
    obtain ⟨u, huS, huz⟩ := hzT
    by_cases huv : u = atV
    · subst huv
      rw [hax] at huz; cases Option.some.inj huz
      exact Finset.mem_filter.mpr ⟨hyX, hzy⟩
    · exfalso
      rcases M.nb_cover u z y (hsel u huS) huz hyX hzy with ⟨w, hw_nb, hwy⟩ | hy_u
      · have hw_v : st.hasVert w = true := M.nb_sub u w (M.sel_sub u (hsel u huS)) hw_nb
        have hwsf : w = sf := M.verts_inj w sf y hw_v hsf_v hwy hsf_emb
        subst w
        -- `sf ∈ st.neighbors u` implies `st.hasEdge u sf = true`, contradicting `hflank_t`!
        have hedge : st.hasEdge u sf = true := by
          -- `neighbors` only returns vertices appearing in an edge with `u`
          have hmem_e : ∀ (es : List (VId × VId)) (acc : List VId),
              sf ∈ es.foldl (fun a e =>
                if e.1 == u then if a.elem e.2 then a else e.2 :: a
                else if e.2 == u then if a.elem e.1 then a else e.1 :: a
                else a) acc →
              sf ∈ acc ∨ es.any (fun e => (e.1 == u && e.2 == sf) || (e.1 == sf && e.2 == u)) = true := by
            intro es; induction es with
            | nil => intro acc h; exact Or.inl h
            | cons e rest ih =>
              intro acc h
              simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true] at h ⊢
              rcases ih _ h with hacc | hrest
              · by_cases he1 : (e.1 == u) = true
                · simp only [he1, ↓reduceIte] at hacc
                  split_ifs at hacc
                  · exact Or.inl hacc
                  · rcases List.mem_cons.mp hacc with rfl | hacc'
                    · exact Or.inr (Or.inl (Or.inl (by simp [he1, (vid_beq_iff _ _).mpr rfl])))
                    · exact Or.inl hacc'
                · simp only [he1, Bool.false_eq_true, ↓reduceIte] at hacc
                  by_cases he2 : (e.2 == u) = true
                  · simp only [he2, ↓reduceIte] at hacc
                    split_ifs at hacc
                    · exact Or.inl hacc
                    · rcases List.mem_cons.mp hacc with rfl | hacc'
                      · exact Or.inr (Or.inl (Or.inr (by simp [he2, (vid_beq_iff _ _).mpr rfl])))
                      · exact Or.inl hacc'
                  · simp only [he2, Bool.false_eq_true, ↓reduceIte] at hacc
                    exact Or.inl hacc
              · exact Or.inr (Or.inr hrest)
          rcases hmem_e st.edges [] hw_nb with hnil | hany
          · cases hnil
          · exact hany
        have hall1 := List.all_eq_true.mp hflank_t sf hsf_mem
        have hall2 := List.all_eq_true.mp hall1 u huS
        simp only [Bool.or_eq_true, Bool.not_eq_true', hedge, Bool.true_eq_false, or_false] at hall2
        exact huv ((vid_beq_iff u atV).mp hall2)
      · have hy_uext : y ∈ M.unionExt wS := Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huS, hy_u⟩
        exact Finset.disjoint_left.mp hdisj_nb_ext hy_nb hy_uext
  -- Helper: `st.neighbors atV` is `Nodup`
  have hnb_nodup : (st.neighbors atV).Nodup := by
    have hfold : ∀ (es : List (VId × VId)) (acc : List VId), acc.Nodup →
        (es.foldl (fun a e =>
          if e.1 == atV then if a.elem e.2 then a else e.2 :: a
          else if e.2 == atV then if a.elem e.1 then a else e.1 :: a
          else a) acc).Nodup := by
      intro es; induction es with
      | nil => intro acc h; exact h
      | cons e rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        split_ifs with h1 h2 h3 h4
        · exact hacc
        · refine List.nodup_cons.mpr ⟨?_, hacc⟩
          intro hm; have := (list_elem_iff e.2 acc).mpr hm; rw [this] at h2; simp at h2
        · exact hacc
        · refine List.nodup_cons.mpr ⟨?_, hacc⟩
          intro hm; have := (list_elem_iff e.1 acc).mpr hm; rw [this] at h4; simp at h4
        · exact hacc
    exact hfold st.edges [] List.nodup_nil
  -- Helper: map any direction `d ∈ eisDirs` to its `Fin 6` index
  have hdir_idx : ∀ d ∈ eisDirs, ∃ k : Fin 6,
      d = (match k.1 with | 0 => ((1 : Int), (0 : Int)) | 1 => (0, 1) | 2 => (-1, 1)
                          | 3 => (-1, 0) | 4 => (0, -1) | _ => (1, -1)) ∧
      eisNorm2 cv (cv.1 + d.1, cv.2 + d.2) = 1 := by
    intro d hd
    simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl, by simp [eisNorm2]⟩
    · exact ⟨1, rfl, by simp [eisNorm2]⟩
    · exact ⟨2, rfl, by simp [eisNorm2]⟩
    · exact ⟨3, rfl, by simp [eisNorm2]⟩
    · exact ⟨4, rfl, by simp [eisNorm2]⟩
    · exact ⟨5, rfl, by simp [eisNorm2]⟩
  -- Helper: distinct directions in `eisDirs` give distinct `latPt` points
  have hlat_dir_inj : ∀ d₁ ∈ eisDirs, ∀ d₂ ∈ eisDirs,
      latPt M.origin M.e₁ (cv.1 + d₁.1, cv.2 + d₁.2) =
      latPt M.origin M.e₁ (cv.1 + d₂.1, cv.2 + d₂.2) → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hsub : ((d₁.1 - d₂.1 : Int) : ℝ) • M.e₁ +
        ((d₁.2 - d₂.2 : Int) : ℝ) • rotFromX M.e₁ !₂[1 / 2, Real.sqrt 3 / 2] = 0 := by
      have h0 : latPt M.origin M.e₁ (cv.1 + d₁.1, cv.2 + d₁.2) -
          latPt M.origin M.e₁ (cv.1 + d₂.1, cv.2 + d₂.2) = 0 := sub_eq_zero.mpr heq
      ext i; fin_cases i
      · have hi := congrArg (fun p : Plane => p 0) h0
        simp only [latPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul, Int.cast_add, Int.cast_sub] at hi ⊢
        change ((d₁.1 : ℝ) - (d₂.1 : ℝ)) * M.e₁ 0 +
          ((d₁.2 : ℝ) - (d₂.2 : ℝ)) * (rotFromX M.e₁ !₂[1 / 2, Real.sqrt 3 / 2]) 0 = 0
        linarith
      · have hi := congrArg (fun p : Plane => p 1) h0
        simp only [latPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul, Int.cast_add, Int.cast_sub] at hi ⊢
        change ((d₁.1 : ℝ) - (d₂.1 : ℝ)) * M.e₁ 1 +
          ((d₁.2 : ℝ) - (d₂.2 : ℝ)) * (rotFromX M.e₁ !₂[1 / 2, Real.sqrt 3 / 2]) 1 = 0
        linarith
    have hnorm0 : (((d₁.1 - d₂.1 : Int) : ℝ) ^ 2 +
        ((d₁.1 - d₂.1 : Int) : ℝ) * ((d₁.2 - d₂.2 : Int) : ℝ) +
        ((d₁.2 - d₂.2 : Int) : ℝ) ^ 2) = 0 := by
      have h0 := congrArg (fun p : Plane => p 0) hsub
      have h1 := congrArg (fun p : Plane => p 1) hsub
      simp only [rotFromX, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
      change ((d₁.1 - d₂.1 : Int) : ℝ) * M.e₁ 0 +
          ((d₁.2 - d₂.2 : Int) : ℝ) * (M.e₁ 0 * (1 / 2) - M.e₁ 1 * (Real.sqrt 3 / 2)) = 0 at h0
      change ((d₁.1 - d₂.1 : Int) : ℝ) * M.e₁ 1 +
          ((d₁.2 - d₂.2 : Int) : ℝ) * (M.e₁ 1 * (1 / 2) + M.e₁ 0 * (Real.sqrt 3 / 2)) = 0 at h1
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : (((d₁.1 - d₂.1 : Int) : ℝ) * M.e₁ 0 +
          ((d₁.2 - d₂.2 : Int) : ℝ) * (M.e₁ 0 * (1 / 2) - M.e₁ 1 * (Real.sqrt 3 / 2))) ^ 2 +
        (((d₁.1 - d₂.1 : Int) : ℝ) * M.e₁ 1 +
          ((d₁.2 - d₂.2 : Int) : ℝ) * (M.e₁ 1 * (1 / 2) + M.e₁ 0 * (Real.sqrt 3 / 2))) ^ 2 = 0 := by
        rw [h0, h1]; ring
      linear_combination hsq -
        ((((d₁.1 - d₂.1 : Int) : ℝ) ^ 2 + ((d₁.1 - d₂.1 : Int) : ℝ) * ((d₁.2 - d₂.2 : Int) : ℝ) +
          ((d₁.2 - d₂.2 : Int) : ℝ) ^ 2) * M.he₁ +
         (((d₁.2 - d₂.2 : Int) : ℝ) ^ 2 / 4 * (M.e₁ 0 ^ 2 + M.e₁ 1 ^ 2)) * h3)
    have ha : ((d₁.1 - d₂.1 : Int) : ℝ) = 0 ∧ ((d₁.2 - d₂.2 : Int) : ℝ) = 0 := by
      set a : ℝ := ((d₁.1 - d₂.1 : Int) : ℝ)
      set b : ℝ := ((d₁.2 - d₂.2 : Int) : ℝ)
      have hpos : (a + b / 2) ^ 2 + 3 * (b / 2) ^ 2 = 0 := by linarith
      have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b / 2)]
      have ha0 : a = 0 := by nlinarith [sq_nonneg (b / 2)]
      exact ⟨ha0, hb0⟩
    have h1 : d₁.1 = d₂.1 := by
      have : (d₁.1 - d₂.1 : Int) = 0 := by exact_mod_cast ha.1
      omega
    have h2 : d₁.2 = d₂.2 := by
      have : (d₁.2 - d₂.2 : Int) = 0 := by exact_mod_cast ha.2
      omega
    exact Prod.ext h1 h2
  -- 3. Every occupied Eisenstein lattice neighbor in `occDirs` embeds to a distinct vertex in `unitNbs X x`!
  let occPts : Finset Plane :=
    (occDirs.map (fun d => latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2))).toFinset
  have hocc_sub_nb : occPts ⊆ M.embedV (st.unionNeighbors wS) := by
    intro y hy
    simp only [occPts, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨d, hd_mem, rfl⟩ := hy
    have hd_dir : d ∈ eisDirs := (List.mem_filter.mp hd_mem).1
    have hd_some : (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome = true := (List.mem_filter.mp hd_mem).2
    cases hget : st.getAtCoord (cv.1 + d.1, cv.2 + d.2) with
    | none => rw [hget] at hd_some; cases hd_some
    | some w =>
      obtain ⟨hw_c, _, hw_emb⟩ := M.atCoord_eq _ w hget
      obtain ⟨_, _, hnorm⟩ := hdir_idx d hd_dir
      have hw_nb : w ∈ st.neighbors atV := M.lattice_nb atV cv w _ hcv_eq hw_c hnorm
      rw [mem_embedV]
      exact ⟨w, mem_unionNeighbors_of_mem hatV_in hw_nb, hw_emb⟩
  have hocc_in_nbs : occPts ⊆ unitNbs X x := by
    intro y hy
    simp only [occPts, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨d, hd_mem, rfl⟩ := hy
    have hd_dir : d ∈ eisDirs := (List.mem_filter.mp hd_mem).1
    have hd_some : (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome = true := (List.mem_filter.mp hd_mem).2
    cases hget : st.getAtCoord (cv.1 + d.1, cv.2 + d.2) with
    | none => rw [hget] at hd_some; cases hd_some
    | some w =>
      obtain ⟨_, hw_v, hw_emb⟩ := M.atCoord_eq _ w hget
      obtain ⟨y', hy'X, hwy'⟩ := M.verts_some w hw_v
      rw [hw_emb] at hwy'; have hyX : latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2) ∈ X :=
        (Option.some.inj hwy') ▸ hy'X
      obtain ⟨k, hdk, _⟩ := hdir_idx d hd_dir
      have hsite := latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv k
      rw [← hdk] at hsite
      have hdist1 : dist x (latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2)) = 1 := by
        rw [hx_lat, dist_comm, hsite]
        exact latPt_dir_dist_eq_one M.origin M.e₁ M.he₁ cv k
      exact Finset.mem_filter.mpr ⟨hyX, hdist1⟩
  -- 4. Cardinalities and pairwise disjointness of `occPts`, `M.embedV symFlanks`, `M.extSet atV`!
  have hocc_card : occPts.card = occDirs.length := by
    have hnd_dirs : occDirs.Nodup := List.Nodup.filter _ (by decide : eisDirs.Nodup)
    have hnd_map : (occDirs.map (fun d => latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2))).Nodup := by
      refine List.Nodup.map_on ?_ hnd_dirs
      intro d₁ hd₁ d₂ hd₂ heq
      exact hlat_dir_inj d₁ (List.mem_filter.mp hd₁).1 d₂ (List.mem_filter.mp hd₂).1 heq
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
  have hsf_card : (M.embedV symFlanks).card = symFlanks.length :=
    M.card_embedV_eq (List.Nodup.filter _ hnb_nodup)
      (fun u hu => M.nb_sub atV u hatV_v (List.mem_filter.mp hu).1)
  have hdisj_occ_sf : Disjoint occPts (M.embedV symFlanks) := by
    refine Finset.disjoint_left.mpr fun y hy_occ hy_sf => ?_
    simp only [occPts, List.mem_toFinset, List.mem_map] at hy_occ
    obtain ⟨d, hd_mem, rfl⟩ := hy_occ
    have hd_some : (st.getAtCoord (cv.1 + d.1, cv.2 + d.2)).isSome = true := (List.mem_filter.mp hd_mem).2
    cases hget : st.getAtCoord (cv.1 + d.1, cv.2 + d.2) with
    | none => rw [hget] at hd_some; cases hd_some
    | some w =>
      obtain ⟨hw_c, hw_v, hw_emb⟩ := M.atCoord_eq _ w hget
      rw [mem_embedV] at hy_sf
      obtain ⟨sf, hsf_mem, hsf_emb⟩ := hy_sf
      have hsf_v : st.hasVert sf = true := M.nb_sub atV sf hatV_v (List.mem_filter.mp hsf_mem).1
      have hweq : w = sf := M.verts_inj w sf _ hw_v hsf_v hw_emb hsf_emb
      subst hweq
      have hnone : (st.getCoord w).isNone = true := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hsf_mem).2).2
      rw [hw_c] at hnone; cases hnone
  have hsf_sub_nb : M.embedV symFlanks ⊆ M.embedV (st.unionNeighbors wS) := by
    intro y hy; rw [mem_embedV] at hy ⊢
    obtain ⟨sf, hsf_mem, hsf_emb⟩ := hy
    exact ⟨sf, mem_unionNeighbors_of_mem hatV_in (List.mem_filter.mp hsf_mem).1, hsf_emb⟩
  have hdisj_occ_ext : Disjoint occPts (M.extSet atV) :=
    hdisj_nb_ext.mono hocc_sub_nb
      (Finset.subset_biUnion_of_mem M.extSet (List.mem_toFinset.mpr hatV_in))
  have hdisj_sf_ext : Disjoint (M.embedV symFlanks) (M.extSet atV) :=
    hdisj_nb_ext.mono hsf_sub_nb
      (Finset.subset_biUnion_of_mem M.extSet (List.mem_toFinset.mpr hatV_in))
  -- Combine: `6 = |occPts| + |embedV symFlanks| + |extSet atV| ≤ |unitNbs X x| ≤ 6`!
  have hge6 : 6 ≤ (unitNbs X x).card := by
    have hun_sub : (occPts ∪ M.embedV symFlanks) ∪ M.extSet atV ⊆ unitNbs X x :=
      Finset.union_subset (Finset.union_subset hocc_in_nbs hsf_in_nbs) hext_in_nbs
    have hdisj_all : Disjoint (occPts ∪ M.embedV symFlanks) (M.extSet atV) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_occ_ext, hdisj_sf_ext⟩
    have hc := Finset.card_le_card hun_sub
    rw [Finset.card_union_of_disjoint hdisj_all, Finset.card_union_of_disjoint hdisj_occ_sf,
      hocc_card, hsf_card, hext_card] at hc
    omega
  have hle6 : (unitNbs X x).card ≤ 6 := by
    let shift : Plane → Plane := fun y => y - x
    have hinj : Function.Injective shift := fun a b h => sub_left_inj.mp h
    rw [← Finset.card_image_of_injective (unitNbs X x) hinj]
    refine unit_circle_card_le_six ((unitNbs X x).image shift) ?_ ?_
    · intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
      have hsq : dist x y ^ 2 = 1 := by rw [(Finset.mem_filter.mp hy).2]; norm_num
      rw [dist_comm, plane_dist_sq] at hsq
      simpa [shift] using hsq
    · intro a ha b hb hab
      obtain ⟨ya, hya, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨yb, hyb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hsq : dist (ya - x) (yb - x) ^ 2 = dist ya yb ^ 2 := by
        rw [plane_dist_sq, plane_dist_sq]
        change (ya 0 - x 0 - (yb 0 - x 0)) ^ 2 + (ya 1 - x 1 - (yb 1 - x 1)) ^ 2 = _
        ring
      have heq : dist (ya - x) (yb - x) = dist ya yb := by
        nlinarith [dist_nonneg (x := ya - x) (y := yb - x), dist_nonneg (x := ya) (y := yb)]
      rw [heq]
      exact M.hX (Finset.mem_filter.mp hya).1 (Finset.mem_filter.mp hyb).1 (fun h => hab (congrArg shift h))
  exact ⟨x, hxX, hax, by omega⟩

private lemma hexSite_rotate_step (v e₁ : Plane) (_he₁ : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (k₀ j : Fin 6) :
    hexSite v (hexSite v e₁ k₀ - v) j = hexSite v e₁ ⟨(k₀.1 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  set α : ℝ := (k₀.1 : ℝ) * (Real.pi / 3)
  set β : ℝ := (j.1 : ℝ) * (Real.pi / 3)
  set γ : ℝ := (((k₀.1 + j.1) % 6 : ℕ) : ℝ) * (Real.pi / 3)
  have hangle : Real.cos (α + β) = Real.cos γ ∧ Real.sin (α + β) = Real.sin γ := by
    by_cases hlt : k₀.1 + j.1 < 6
    · have hmod : (k₀.1 + j.1) % 6 = k₀.1 + j.1 := Nat.mod_eq_of_lt hlt
      have hγ : γ = α + β := by dsimp only [γ, α, β]; rw [hmod]; push_cast; ring
      rw [hγ]; exact ⟨rfl, rfl⟩
    · have hmod : (k₀.1 + j.1) % 6 + 6 = k₀.1 + j.1 := by omega
      have hγ : α + β = γ + 2 * Real.pi := by
        dsimp only [γ, α, β]
        have hm : (((k₀.1 + j.1) % 6 : ℕ) : ℝ) + 6 = (k₀.1 : ℝ) + (j.1 : ℝ) := by exact_mod_cast hmod
        rw [← add_mul, ← hm]; ring
      rw [hγ, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
  have hcos_add := Real.cos_add α β
  have hsin_add := Real.sin_add α β
  ext i; fin_cases i
  · simp only [hexSite, rotFromX, PiLp.add_apply, PiLp.sub_apply]
    change v 0 + ((v 0 + (e₁ 0 * Real.cos α - e₁ 1 * Real.sin α) - v 0) * Real.cos β -
      (v 1 + (e₁ 1 * Real.cos α + e₁ 0 * Real.sin α) - v 1) * Real.sin β) =
      v 0 + (e₁ 0 * Real.cos γ - e₁ 1 * Real.sin γ)
    rw [← hangle.1, ← hangle.2, hcos_add, hsin_add]; ring
  · simp only [hexSite, rotFromX, PiLp.add_apply, PiLp.sub_apply]
    change v 1 + ((v 1 + (e₁ 1 * Real.cos α + e₁ 0 * Real.sin α) - v 1) * Real.cos β +
      (v 0 + (e₁ 0 * Real.cos α - e₁ 1 * Real.sin α) - v 0) * Real.sin β) =
      v 1 + (e₁ 1 * Real.cos γ + e₁ 0 * Real.sin γ)
    rw [← hangle.1, ← hangle.2, hcos_add, hsin_add]; ring

/-- **First-Principles Tight-6 Eisenstein Pinning Theorem (`tight-6 ⇒ ALL 6 lattice sites occupied`):**
If `st.checkLatticeStep atV wS wN = some miss` succeeds on a `5/19`-minimal counterexample `X`
realizing `DetailedSoundModel X st`, and `atV` has at least one occupied Eisenstein neighbor `d₀`,
then EVERY ONE of the 6 unit Eisenstein lattice sites around `atV` (`latPt origin e₁ (cv + d)`,
`d ∈ eisDirs`) MUST belong to `X` (and be adjacent to `emb atV`)! -/
theorem tight_six_forces_eisenstein_sites {X : Finset Plane} {st : StripState}
    (M : DetailedSoundModel X st)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    {atV : VId} {wS : List VId} {wN : Nat} {miss : List (Int × Int)} {cv : Int × Int}
    (hstep : st.checkLatticeStep atV wS wN = some miss)
    (hcv : st.getCoord atV = some cv)
    (hocc_ne : ∃ d₀ ∈ eisDirs, (st.getAtCoord (cv.1 + d₀.1, cv.2 + d₀.2)).isSome = true) :
    ∀ d ∈ eisDirs, latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2) ∈ X := by
  obtain ⟨x, hxX, hax, hdeg6⟩ := M.tight_six_forces_deg_six hmin hstep ⟨cv, hcv⟩
  obtain ⟨_, hatV_emb⟩ := M.coord_eq atV cv hcv
  have hx_lat : x = latPt M.origin M.e₁ cv := by rw [hatV_emb] at hax; exact Option.some.inj hax.symm
  -- Find an occupied neighbor `w₀ = hexSite x e₁ k₀ ∈ unitNbs X x`
  obtain ⟨d₀, hd₀_dir, hd₀_some⟩ := hocc_ne
  cases hget0 : st.getAtCoord (cv.1 + d₀.1, cv.2 + d₀.2) with
  | none => rw [hget0] at hd₀_some; cases hd₀_some
  | some w₀v =>
    obtain ⟨_, hw₀_v, hw₀_emb⟩ := M.atCoord_eq _ w₀v hget0
    obtain ⟨w₀, hw₀X, hw₀_eq⟩ := M.verts_some w₀v hw₀_v
    have hw₀_lat : w₀ = latPt M.origin M.e₁ (cv.1 + d₀.1, cv.2 + d₀.2) := by
      rw [hw₀_emb] at hw₀_eq; exact Option.some.inj hw₀_eq.symm
    have hdir_k : ∀ d ∈ eisDirs, ∃ k : Fin 6,
        latPt M.origin M.e₁ (cv.1 + d.1, cv.2 + d.2) = hexSite x M.e₁ k := by
      intro d hd
      simp only [eisDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 0⟩
      · exact ⟨1, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 1⟩
      · exact ⟨2, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 2⟩
      · exact ⟨3, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 3⟩
      · exact ⟨4, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 4⟩
      · exact ⟨5, by rw [hx_lat]; exact latPt_dir_eq_hexSite M.origin M.e₁ M.he₁ cv 5⟩
    obtain ⟨k₀, hk₀⟩ := hdir_k d₀ hd₀_dir
    have hw₀_site : w₀ = hexSite x M.e₁ k₀ := hw₀_lat.trans hk₀
    have hw₀_nb : w₀ ∈ unitNbs X x := by
      refine Finset.mem_filter.mpr ⟨hw₀X, ?_⟩
      rw [hw₀_site, hx_lat, dist_comm]
      exact latPt_dir_dist_eq_one M.origin M.e₁ M.he₁ cv k₀
    have hhex := deg_six_forces_hexagon hdeg6 hw₀_nb
      (fun w hw => by rw [dist_comm]; exact (Finset.mem_filter.mp hw).2)
      (fun a ha b hb hab => M.hX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
    intro d hd
    obtain ⟨k, hk⟩ := hdir_k d hd
    -- Choose `j : Fin 6` with `(k₀ + j) % 6 = k`
    set j : Fin 6 := ⟨(k.1 + 6 - k₀.1) % 6, Nat.mod_lt _ (by omega)⟩
    have hmod_eq : ⟨(k₀.1 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ = k := by
      apply Fin.ext; dsimp only [j]; omega
    have hmem := hhex j
    rw [hw₀_site, hexSite_rotate_step x M.e₁ M.he₁ k₀ j, hmod_eq, ← hk] at hmem
    exact (Finset.mem_filter.mp hmem).1

/-- **Multi-Round `replayTrace` Soundness Induction (Trace-Scoped Geometric Invariant):**
Let `Inv : StripState → Prop` be any geometric invariant (e.g., carrying the strip embedding,
turn parameters `τ`, and `DetailedSoundModel X st`) projecting to `DetailedSoundModel X` via
`hproj`. If a `5/19`-minimal counterexample `X` satisfies `Inv st0` at the initial state `st0` of
any verified leaf (`verifyLeaf b leaf = true`) and `Inv` is preserved across each non-empty round
of `leaf.trace`, then `False`! -/
theorem replayTrace_contradiction {X : Finset Plane} {b : BucketId} {leaf : LeafCert}
    (Inv : StripState → Prop)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    (hleaf : verifyLeaf b leaf = true)
    {st0 : StripState} (hinit : StripState.initState b leaf.z leaf.fr = some st0)
    (hinv0 : Inv st0)
    (hproj : ∀ st, Inv st → Nonempty (DetailedSoundModel X st))
    (hround_pres : ∀ (rd : Nat) (st st' : StripState),
      let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
      !rdSteps.isEmpty → Inv st → replayRound st rdSteps = some st' → Inv st') :
    False := by
  have hleaf' := hleaf
  dsimp only [verifyLeaf] at hleaf'
  rw [hinit] at hleaf'
  dsimp only at hleaf'
  cases htr : replayTrace st0 leaf.trace with
  | none => rw [htr] at hleaf'; simp at hleaf'
  | some stEnd =>
    rw [htr] at hleaf'
    -- Induct across the rounds of `leaf.trace` to obtain `Inv stEnd`
    have hfold : ∀ (rds : List Nat) (st st' : StripState),
        Inv st →
        rds.foldl (fun acc rd =>
          match acc with
          | none => none
          | some s =>
            let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
            if rdSteps.isEmpty then some s else replayRound s rdSteps) (some st) = some st' →
        Inv st' := by
      intro rds; induction rds with
      | nil =>
        intro st st' hI heq
        cases Option.some.inj heq
        exact hI
      | cons rd rest ih =>
        intro st st' hI heq
        simp only [List.foldl_cons] at heq
        split_ifs at heq with hemp
        · exact ih st st' hI heq
        · cases hstep : replayRound st (leaf.trace.filter (fun stp => stepRound stp == rd)) with
          | none =>
            rw [hstep] at heq
            have hnone : ∀ (l : List Nat), l.foldl (fun (acc : Option StripState) rd =>
                match acc with
                | none => none
                | some s =>
                  let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
                  if rdSteps.isEmpty then some s else replayRound s rdSteps) none = none := by
              intro l; induction l with
              | nil => rfl
              | cons _ t iht => exact iht
            rw [hnone rest] at heq; cases heq
          | some s1 =>
            rw [hstep] at heq
            have hne : (!(leaf.trace.filter (fun stp => stepRound stp == rd)).isEmpty) = true := by
              cases hb : (leaf.trace.filter (fun stp => stepRound stp == rd)).isEmpty
              · rfl
              · exact (hemp hb).elim
            exact ih s1 st' (hround_pres rd st s1 hne hI hstep) heq
    have hInvEnd : Inv stEnd := by
      dsimp only [replayTrace] at htr
      split_ifs at htr with hemp
      · cases Option.some.inj htr; exact hinv0
      · exact hfold _ st0 stEnd hinv0 htr
    obtain ⟨MEnd⟩ := hproj stEnd hInvEnd
    exact MEnd.detailed_final_contradiction hmin hleaf'

/-- **Corollary connecting directly to `cert_all_912_leaves_verified`:**
For EVERY bucket `b` and EVERY leaf `leaf ∈ bucketCerts b`, if a `5/19`-minimal counterexample
satisfies a geometric invariant `Inv` projecting to `DetailedSoundModel X` at `leaf`'s initial
state and preserved across each non-empty round of `leaf.trace`, `False` follows! -/
theorem all_912_leaves_contradiction {X : Finset Plane} {b : BucketId} {leaf : LeafCert}
    (Inv : StripState → Prop)
    (hmem : leaf ∈ bucketCerts b)
    (hmin : ∀ T : Finset Plane, T ⊆ X → T.Nonempty →
      (T : Set Plane).Pairwise (fun x y => dist x y ≠ 1) →
      14 * T.card < 5 * (openNbPlane X T).card)
    {st0 : StripState} (hinit : StripState.initState b leaf.z leaf.fr = some st0)
    (hinv0 : Inv st0)
    (hproj : ∀ st, Inv st → Nonempty (DetailedSoundModel X st))
    (hround_pres : ∀ (rd : Nat) (st st' : StripState),
      let rdSteps := leaf.trace.filter (fun stp => stepRound stp == rd)
      !rdSteps.isEmpty → Inv st → replayRound st rdSteps = some st' → Inv st') :
    False := by
  have hvb := cert_all_912_leaves_verified b
  have hleaf : verifyLeaf b leaf = true := List.all_eq_true.mp hvb leaf hmem
  exact replayTrace_contradiction Inv hmin hleaf hinit hinv0 hproj hround_pres

end DetailedSoundModel

end Erdos1066.Lower5_19

