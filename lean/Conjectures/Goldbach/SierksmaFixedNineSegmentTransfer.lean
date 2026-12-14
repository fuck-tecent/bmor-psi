import Mathlib

namespace Conjectures.Goldbach.SierksmaFixedNineSegmentTransfer_aux

abbrev Plane := ℝ × ℝ
abbrev Block := Finset (Fin 10)
abbrev Family := Finset Block

def good (P : Fin 10 → Plane) (F : Family) : Prop :=
  F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
  (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
  ∃ y : Plane, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))

noncomputable def unitVec (i j : Fin 10) : ℝ := if j = i then 1 else 0

noncomputable def weights (B : Block) :=
  convexHull ℝ (unitVec '' (B : Set (Fin 10)))

instance (B : Block) : CompactSpace ↥(weights B) :=
  isCompact_iff_compactSpace.mp (((Finset.finite_toSet B).image unitVec).isCompact_convexHull ℝ)

noncomputable def bary (P : Fin 10 → Plane) (w : Fin 10 → ℝ) : Plane :=
  ∑ i, w i • P i

theorem hull (P : Fin 10 → Plane) (B : Block) (y : Plane) :
    y ∈ convexHull ℝ (P '' (B : Set (Fin 10))) ↔
      ∃ w : ↥(weights B), bary P w = y := by
  let L : (Fin 10 → ℝ) →ₗ[ℝ] Plane :=
    { toFun := bary P
      map_add' := by intros; simp [bary, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [bary, mul_smul, Finset.smul_sum] }
  have e : L ∘ unitVec = P := by
    funext i
    change (∑ j, unitVec i j • P j) = P i
    simp [unitVec, ite_smul]
  have h : L '' weights B = convexHull ℝ (P '' (B : Set (Fin 10))) := by
    rw [weights, L.image_convexHull, Set.image_image]
    change convexHull ℝ ((L ∘ unitVec) '' (B : Set (Fin 10))) = _
    rw [e]
  rw [← h]
  exact ⟨fun ⟨w, hw, he⟩ => ⟨⟨w, hw⟩, he⟩, fun ⟨w, he⟩ => ⟨w, w.property, he⟩⟩

theorem closedEx {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [CompactSpace W]
    (p : X → W → Prop) (h : IsClosed {q : X × W | p q.1 q.2}) :
    IsClosed {x | ∃ w, p x w} := by
  have e : {x | ∃ w, p x w} = Prod.fst '' {q : X × W | p q.1 q.2} := by
    ext x
    simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

theorem contBary {X : Type} [TopologicalSpace X] {P : X → Fin 10 → Plane}
    {w : X → Fin 10 → ℝ} (hp : ∀ i, Continuous fun x => P x i) (hw : Continuous w) :
    Continuous fun x => bary (P x) (w x) := by
  unfold bary
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw).smul (hp i)

theorem closedHull {X : Type} [TopologicalSpace X] {P : X → Fin 10 → Plane}
    {y : X → Plane} (hp : ∀ i, Continuous fun x => P x i) (hy : Continuous y) (B : Block) :
    IsClosed {x | y x ∈ convexHull ℝ (P x '' (B : Set (Fin 10)))} := by
  simp only [hull]
  apply closedEx
  exact isClosed_eq (contBary (fun i => (hp i).comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)) (hy.comp continuous_fst)

theorem closedGood {P : Plane → Fin 10 → Plane}
    (hp : ∀ i, Continuous fun z => P z i) (F : Family) :
    IsClosed {z | good (P z) F} := by
  by_cases hc : F.card = 4
  · obtain ⟨D, hD⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    simp only [good, Set.ofPred_and]
    refine isClosed_const.inter (isClosed_const.inter (isClosed_const.inter ?_))
    have e : {z | ∃ y : Plane, ∀ B ∈ F, y ∈ convexHull ℝ (P z '' (B : Set (Fin 10)))} =
        {z | ∃ w : ↥(weights D), ∀ B ∈ F,
          bary (P z) w ∈ convexHull ℝ (P z '' (B : Set (Fin 10)))} := by
      ext z
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨w, rfl⟩ := (hull _ _ _).mp (hy D hD)
        exact ⟨w, hy⟩
      · rintro ⟨w, hw⟩
        exact ⟨_, hw⟩
    rw [e]
    apply closedEx
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun B => isClosed_iInter fun _ => ?_
    exact closedHull (P := fun q : Plane × ↥(weights D) => P q.1)
      (fun i => (hp i).comp continuous_fst)
      (contBary (P := fun q : Plane × ↥(weights D) => P q.1)
        (fun i => (hp i).comp continuous_fst) (continuous_subtype_val.comp continuous_snd)) B
  · simp [good, hc]

theorem closedCount {A : Type} [Fintype A] (p : Plane → A → Prop)
    [∀ z, DecidablePred (p z)] (hp : ∀ a, IsClosed {z | p z a}) (n : ℕ) :
    IsClosed {z | n ≤ (Finset.univ.filter (p z)).card} := by
  classical
  have e : {z | n ≤ (Finset.univ.filter (p z)).card} =
      {z | ∃ G : Finset A, n ≤ G.card ∧ ∀ a ∈ G, p z a} := by
    ext z
    constructor
    · exact fun h => ⟨_, h, fun _ ha => (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨G, hG, h⟩
      exact hG.trans (Finset.card_le_card fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a ha⟩)
  rw [e, Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun G => ?_
  rw [Set.ofPred_and]
  apply isClosed_const.inter
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => hp a

theorem along {Q : Plane → Fin 10 → Plane} {a b u : Plane} {F : Family}
    (hu : u ∈ segment ℝ a b) (hm : ∀ t, Q t 8 = t)
    (hf : ∀ t i, i ≠ 8 → Q t i = Q u i)
    (ha : good (Q a) F) (hb : good (Q b) F) : good (Q u) F := by
  obtain ⟨D, ⟨hD, hi⟩, huniq⟩ := ha.2.2.1 8
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_⟩
  let H := fun t (B : Block) => convexHull ℝ (Q t '' (B : Set (Fin 10)))
  let K : Set Plane := {y | ∀ B ∈ F, B ≠ D → y ∈ H u B}
  have hK : Convex ℝ K := by
    intro x hx y hy r s hr hs hrs B hB hne
    exact (convex_convexHull ℝ _) (hx B hB hne) (hy B hB hne) hr hs hrs
  by_cases hd : Disjoint (H u D) K
  · obtain ⟨C, hc, hcc, hsub, hkc⟩ :=
      exists_convex_convex_compl_subset (convex_convexHull ℝ _) hK hd
    have outside : ∀ t, good (Q t) F → t ∈ Cᶜ := by
      intro t ht htC
      obtain ⟨y, hy⟩ := ht.2.2.2
      have hyK : y ∈ K := by
        intro B hB hne
        have e : Q t '' (B : Set (Fin 10)) = Q u '' (B : Set (Fin 10)) := by
          apply Set.image_congr
          intro i h
          apply hf
          rintro rfl
          exact hne (huniq B ⟨hB, h⟩)
        unfold H
        rw [← e]
        exact hy B hB
      apply hkc hyK
      refine convexHull_min ?_ hc (hy D hD)
      rintro _ ⟨i, h, rfl⟩
      by_cases he : i = 8
      · rw [he, hm]
        exact htC
      · rw [hf t i he]
        exact hsub (subset_convexHull ℝ _ ⟨i, h, rfl⟩)
    have hout := hcc.segment_subset (outside a ha) (outside b hb) hu
    apply False.elim
    exact hout (hsub (subset_convexHull ℝ _ ⟨8, hi, hm u⟩))
  · obtain ⟨y, hy, hyK⟩ := Set.not_disjoint_iff.mp hd
    refine ⟨y, fun B hB => ?_⟩
    by_cases he : B = D
    · subst B
      exact hy
    · exact hyK B hB he

end Conjectures.Goldbach.SierksmaFixedNineSegmentTransfer_aux

open Conjectures.Goldbach.SierksmaFixedNineSegmentTransfer_aux

theorem Conjectures.Goldbach.SierksmaFixedNineSegmentTransfer : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ (P : Fin 10 → ℝ × ℝ) (a b : ℝ × ℝ) (T : Set (ℝ × ℝ)),
    let pts := fun (u z : ℝ × ℝ) => Function.update (Function.update P 8 u) 9 z
    Dense T →
    (∀ z ∈ T, 36 ≤ (Finset.univ.filter (fun F =>
      valid (pts a z) F ∧ valid (pts b z) F)).card) →
    ∀ u ∈ segment ℝ a b, ∀ z : ℝ × ℝ,
      36 ≤ (Finset.univ.filter (valid (pts u z))).card) := by
  classical
  intro valid P a b T pts hT h u hu z
  have hc : IsClosed {w | 36 ≤ (Finset.univ.filter (valid (pts u w))).card} := by
    apply closedCount (fun w => valid (pts u w))
    intro F
    apply closedGood (P := pts u)
    intro i
    by_cases hi : i = 9
    · subst i
      simp only [pts, Function.update_self]
      exact continuous_id
    · simp only [pts, Function.update_of_ne hi]
      exact continuous_const
  refine closure_minimal (s := T) ?_ hc (hT z)
  intro w hw
  refine (h w hw).trans (Finset.card_le_card (Finset.monotone_filter_right _ ?_))
  intro F _ hF
  apply along (Q := fun t => pts t w) hu _ _ hF.1 hF.2
  · intro t
    simp [pts]
  · intro t i hi
    by_cases hi' : i = 9
    · subst i
      simp [pts]
    · simp only [pts, Function.update_of_ne hi', Function.update_of_ne hi]
