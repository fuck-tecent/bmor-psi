import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.DualCut

/-!
# Gluing Planar Van Kampen Disks and Genus Reduction

Proves `glueHole` (capping a boundary hole of a `HoledConeMap` with a planar `CappedPicture`,
preserving genus defect and adding the shifted inner 2-chain) and `genus_reduce` (reducing
any connected `ConeDartMap` to a planar connected `ConeDartMap` with the same 2-chain).
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section GlueHole

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Membership in `S.attach.image f` without `DecidableEq` transparency mismatches. -/
lemma mem_attach_image_iff {α β : Type*} [DecidableEq β]
    {S : Finset α} {f : { v : α // v ∈ S } → β} {z : β} :
    z ∈ S.attach.image f ↔ ∃ (v : α) (hv : v ∈ S), f ⟨v, hv⟩ = z := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨⟨v, hv⟩, _, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, Finset.mem_attach _ _, h⟩⟩

/-- Helper to locate the outer dart index of a dart on `C.outer`. -/
noncomputable def CappedPicture.findOuter {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) (d : C.map.D) (hd : C.map.src d = C.outer) : Fin w.length :=
  Classical.choose (C.outerDarts_surj d hd)

lemma CappedPicture.outerDarts_findOuter {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) (d : C.map.D) (hd : C.map.src d = C.outer) :
    C.outerDarts (C.findOuter d hd) = d :=
  Classical.choose_spec (C.outerDarts_surj d hd)

lemma CappedPicture.findOuter_outerDarts {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) (i : Fin w.length) :
    C.findOuter (C.outerDarts i) (C.outerDarts_src i) = i :=
  C.outerDarts_inj (C.outerDarts_findOuter _ _)

/-- Glued edge involution `α_g` on `(M.D \ B) ⊕ (C.map.D \ C.outer)`. -/
noncomputable def glueHoleα {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w) :
    Equiv.Perm ({ x : H.map.D // H.map.src x ≠ B } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }) := by
  let cRev : Fin r → C.map.D := fun i => C.outerDarts ⟨r - 1 - i.1, by omega⟩
  let revIdx : Fin w.length → Fin r := fun k => ⟨r - 1 - k.1, by omega⟩
  have hrev_src : ∀ i, C.map.src (cRev i) = C.outer := fun _ => C.outerDarts_src _
  have hcRev_inj : Function.Injective cRev := fun i j h => by
    have h1 := congrArg Fin.val (C.outerDarts_inj h)
    dsimp only at h1; apply Fin.ext; omega
  have ha_src : ∀ i, H.map.src (H.map.α (bd.b i)) ≠ B := bd.b_no_internal
  let toFun : ({ x : H.map.D // H.map.src x ≠ B } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }) →
      ({ x : H.map.D // H.map.src x ≠ B } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }) := fun z =>
    match z with
    | Sum.inl ⟨x, hx⟩ =>
      if hα : H.map.src (H.map.α x) = B then
        let i := bd.find (H.map.α x) hα
        if hy : C.map.src (C.map.α (cRev i)) = C.outer then
          let j := revIdx (C.findOuter (C.map.α (cRev i)) hy)
          Sum.inl ⟨H.map.α (bd.b j), ha_src j⟩
        else
          Sum.inr ⟨C.map.α (cRev i), hy⟩
      else
        Sum.inl ⟨H.map.α x, hα⟩
    | Sum.inr ⟨y, hy⟩ =>
      if hα : C.map.src (C.map.α y) = C.outer then
        let i := revIdx (C.findOuter (C.map.α y) hα)
        Sum.inl ⟨H.map.α (bd.b i), ha_src i⟩
      else
        Sum.inr ⟨C.map.α y, hα⟩
  have hinvol : ∀ z, toFun (toFun z) = z := by
    intro z
    cases z with
    | inl x =>
      rcases x with ⟨x, hx⟩
      dsimp only [toFun]
      by_cases hα : H.map.src (H.map.α x) = B
      · simp only [hα, ↓reduceDIte]
        set i := bd.find (H.map.α x) hα
        have hbi : bd.b i = H.map.α x := bd.b_find (H.map.α x) hα
        have hx_eq : x = H.map.α (bd.b i) := by rw [hbi, H.map.α_invol]
        by_cases hy : C.map.src (C.map.α (cRev i)) = C.outer
        · simp only [hy, ↓reduceDIte]
          set j := revIdx (C.findOuter (C.map.α (cRev i)) hy)
          have hcj : cRev j = C.map.α (cRev i) := by
            have h1 := C.outerDarts_findOuter (C.map.α (cRev i)) hy
            dsimp only [cRev, j, revIdx]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter (C.map.α (cRev i)) hy).1), by omega⟩ :
                Fin w.length) = C.findOuter (C.map.α (cRev i)) hy := by
              apply Fin.ext; dsimp only; omega
            rw [hidx, h1]
          have hαj : H.map.src (H.map.α (H.map.α (bd.b j))) = B := by
            rw [H.map.α_invol]; exact bd.b_src j
          simp only [hαj, ↓reduceDIte]
          have hfindj : bd.find (H.map.α (H.map.α (bd.b j))) hαj = j := by
            apply bd.b_inj; rw [bd.b_find, H.map.α_invol]
          have hαcj : C.map.α (cRev j) = cRev i := by rw [hcj, C.map.α_invol]
          have hyj : C.map.src (C.map.α (cRev (bd.find (H.map.α (H.map.α (bd.b j))) hαj))) = C.outer := by
            rw [hfindj, hαcj]; exact hrev_src i
          simp only [hyj, ↓reduceDIte]
          congr 1; apply Subtype.ext; dsimp only
          have hfindi : revIdx (C.findOuter (C.map.α (cRev (bd.find (H.map.α (H.map.α (bd.b j))) hαj))) hyj) = i := by
            apply hcRev_inj
            have h1 := C.outerDarts_findOuter (C.map.α (cRev (bd.find (H.map.α (H.map.α (bd.b j))) hαj))) hyj
            dsimp only [cRev, revIdx]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hyj).1), by omega⟩ : Fin w.length) =
                C.findOuter _ hyj := by apply Fin.ext; dsimp only; omega
            rw [hidx, h1, hfindj, hαcj]
          rw [hfindi, ← hx_eq]
        · simp only [hy, ↓reduceDIte]
          have hαc : C.map.src (C.map.α (C.map.α (cRev i))) = C.outer := by
            rw [C.map.α_invol]; exact hrev_src i
          simp only [hαc, ↓reduceDIte]
          congr 1; apply Subtype.ext; dsimp only
          have hfindi : revIdx (C.findOuter (C.map.α (C.map.α (cRev i))) hαc) = i := by
            apply hcRev_inj
            have h1 := C.outerDarts_findOuter (C.map.α (C.map.α (cRev i))) hαc
            dsimp only [cRev, revIdx]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hαc).1), by omega⟩ : Fin w.length) =
                C.findOuter _ hαc := by apply Fin.ext; dsimp only; omega
            rw [hidx, h1, C.map.α_invol]
          rw [hfindi, ← hx_eq]
      · simp only [hα, ↓reduceDIte]
        have hα2 : H.map.src (H.map.α (H.map.α x)) ≠ B := by rw [H.map.α_invol]; exact hx
        simp only [hα2, ↓reduceDIte]
        congr 1; apply Subtype.ext; exact H.map.α_invol x
    | inr y =>
      rcases y with ⟨y, hy⟩
      dsimp only [toFun]
      by_cases hα : C.map.src (C.map.α y) = C.outer
      · simp only [hα, ↓reduceDIte]
        set i := revIdx (C.findOuter (C.map.α y) hα)
        have hci : cRev i = C.map.α y := by
          have h1 := C.outerDarts_findOuter (C.map.α y) hα
          dsimp only [cRev, i, revIdx]
          have hidx : (⟨r - 1 - (r - 1 - (C.findOuter (C.map.α y) hα).1), by omega⟩ : Fin w.length) =
              C.findOuter (C.map.α y) hα := by apply Fin.ext; dsimp only; omega
          rw [hidx, h1]
        have hαi : H.map.src (H.map.α (H.map.α (bd.b i))) = B := by
          rw [H.map.α_invol]; exact bd.b_src i
        simp only [hαi, ↓reduceDIte]
        have hfindi : bd.find (H.map.α (H.map.α (bd.b i))) hαi = i := by
          apply bd.b_inj; rw [bd.b_find, H.map.α_invol]
        have hαci : C.map.α (cRev i) = y := by rw [hci, C.map.α_invol]
        have hnot : C.map.src (C.map.α (cRev (bd.find (H.map.α (H.map.α (bd.b i))) hαi))) ≠ C.outer := by
          rw [hfindi, hαci]; exact hy
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Subtype.ext; dsimp only
        rw [hfindi, hαci]
      · simp only [hα, ↓reduceDIte]
        have hα2 : C.map.src (C.map.α (C.map.α y)) ≠ C.outer := by rw [C.map.α_invol]; exact hy
        simp only [hα2, ↓reduceDIte]
        congr 1; apply Subtype.ext; exact C.map.α_invol y
  exact ⟨toFun, toFun, hinvol, hinvol⟩

/-- The glued `DartMap` obtained by capping hole `B` of `H` with planar disk `C`. -/
noncomputable def glueHoleMap {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w) : DartMap where
  V := { v : H.map.V // v ≠ B } ⊕ { v : C.map.V // v ≠ C.outer }
  finV := inferInstance
  decV := inferInstance
  D := { x : H.map.D // H.map.src x ≠ B } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }
  finD := inferInstance
  decD := inferInstance
  src z := match z with
    | Sum.inl x => Sum.inl ⟨H.map.src x.1, x.2⟩
    | Sum.inr y => Sum.inr ⟨C.map.src y.1, y.2⟩
  α := glueHoleα bd hw C
  σ := Equiv.Perm.sumCongr
    { toFun := fun x => ⟨H.map.σ x.1, by rw [H.map.src_σ]; exact x.2⟩
      invFun := fun x => ⟨H.map.σ⁻¹ x.1, by rw [dmSrcσInv]; exact x.2⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) }
    { toFun := fun y => ⟨C.map.σ y.1, by rw [C.map.src_σ]; exact y.2⟩
      invFun := fun y => ⟨C.map.σ⁻¹ y.1, by rw [dmSrcσInv]; exact y.2⟩
      left_inv := fun y => Subtype.ext (Equiv.symm_apply_apply _ _)
      right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply _ _) }
  α_invol z := (glueHoleα bd hw C).left_inv z
  α_ne_self z h := by
    cases z with
    | inl x =>
      rcases x with ⟨x, hx⟩
      simp only [glueHoleα, Equiv.coe_fn_mk] at h
      by_cases hα : H.map.src (H.map.α x) = B
      · simp only [hα, ↓reduceDIte] at h
        let i := bd.find (H.map.α x) hα
        have hbi : bd.b i = H.map.α x := bd.b_find (H.map.α x) hα
        have hx_eq : x = H.map.α (bd.b i) := by rw [hbi, H.map.α_invol]
        by_cases hy : C.map.src (C.map.α (C.outerDarts ⟨r - 1 - i.1, by omega⟩)) = C.outer
        · have hy' : C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
          simp only [hy', ↓reduceDIte] at h
          have hEq : H.map.α (bd.b ⟨r - 1 - (C.findOuter _ hy).1, by omega⟩) = x :=
            congrArg Subtype.val (Sum.inl.inj h)
          have hjeq : (⟨r - 1 - (C.findOuter _ hy).1, by omega⟩ : Fin r) = i := by
            apply bd.b_inj; apply H.map.α.injective; exact hEq.trans hx_eq
          have hval := congrArg Fin.val hjeq
          dsimp only at hval
          have hfind : C.findOuter (C.map.α (C.outerDarts ⟨r - 1 - i.1, by omega⟩)) hy =
              ⟨r - 1 - i.1, by omega⟩ := by
            apply Fin.ext; dsimp only; omega
          have hfix := C.outerDarts_findOuter (C.map.α (C.outerDarts ⟨r - 1 - i.1, by omega⟩)) hy
          rw [hfind] at hfix
          exact C.map.α_ne_self _ hfix.symm
        · have hy' : ¬ C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
          simp only [hy', ↓reduceDIte] at h; cases h
      · simp only [hα, ↓reduceDIte] at h
        exact H.map.α_ne_self x (congrArg Subtype.val (Sum.inl.inj h))
    | inr y =>
      rcases y with ⟨y, hy⟩
      simp only [glueHoleα, Equiv.coe_fn_mk] at h
      by_cases hα : C.map.src (C.map.α y) = C.outer
      · simp only [hα, ↓reduceDIte] at h; cases h
      · simp only [hα, ↓reduceDIte] at h
        exact C.map.α_ne_self y (congrArg Subtype.val (Sum.inr.inj h))
  src_σ z := by
    cases z with
    | inl x => exact congrArg Sum.inl (Subtype.ext (H.map.src_σ x.1))
    | inr y => exact congrArg Sum.inr (Subtype.ext (C.map.src_σ y.1))
  σ_trans z₁ z₂ hz := by
    cases z₁ with
    | inl x₁ =>
      cases z₂ with
      | inr _ => cases hz
      | inl x₂ =>
        rcases H.map.σ_trans x₁.1 x₂.1 (congrArg Subtype.val (Sum.inl.inj hz)) with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpow : ∀ n : ℕ, (((Equiv.Perm.sumCongr
            { toFun := fun x : { x : H.map.D // H.map.src x ≠ B } => ⟨H.map.σ x.1, by rw [H.map.src_σ]; exact x.2⟩
              invFun := fun x => ⟨H.map.σ⁻¹ x.1, by rw [dmSrcσInv]; exact x.2⟩
              left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
              right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) }
            { toFun := fun y : { y : C.map.D // C.map.src y ≠ C.outer } => ⟨C.map.σ y.1, by rw [C.map.src_σ]; exact y.2⟩
              invFun := fun y => ⟨C.map.σ⁻¹ y.1, by rw [dmSrcσInv]; exact y.2⟩
              left_inv := fun y => Subtype.ext (Equiv.symm_apply_apply _ _)
              right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply _ _) }) ^ n)
            (Sum.inl x₁)) = Sum.inl ⟨(H.map.σ ^ n) x₁.1, by rw [dmSrcσPow]; exact x₁.2⟩ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl]
            congr 1; apply Subtype.ext; dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [hpow]; congr 1; exact Subtype.ext hk
    | inr y₁ =>
      cases z₂ with
      | inl _ => cases hz
      | inr y₂ =>
        rcases C.map.σ_trans y₁.1 y₂.1 (congrArg Subtype.val (Sum.inr.inj hz)) with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpow : ∀ n : ℕ, (((Equiv.Perm.sumCongr
            { toFun := fun x : { x : H.map.D // H.map.src x ≠ B } => ⟨H.map.σ x.1, by rw [H.map.src_σ]; exact x.2⟩
              invFun := fun x => ⟨H.map.σ⁻¹ x.1, by rw [dmSrcσInv]; exact x.2⟩
              left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
              right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) }
            { toFun := fun y : { y : C.map.D // C.map.src y ≠ C.outer } => ⟨C.map.σ y.1, by rw [C.map.src_σ]; exact y.2⟩
              invFun := fun y => ⟨C.map.σ⁻¹ y.1, by rw [dmSrcσInv]; exact y.2⟩
              left_inv := fun y => Subtype.ext (Equiv.symm_apply_apply _ _)
              right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply _ _) }) ^ n)
            (Sum.inr y₁)) = Sum.inr ⟨(C.map.σ ^ n) y₁.1, by rw [dmSrcσPow]; exact y₁.2⟩ := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr]
            congr 1; apply Subtype.ext; dsimp only; rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [hpow]; congr 1; exact Subtype.ext hk

/-- Connectivity after gluing: every vertex of `C \ outer` connects to some `M.src (M.α (bd.b i))`. -/
lemma glueHoleMap_connect_inr {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w)
    (v : { v : C.map.V // v ≠ C.outer }) :
    let Mg := glueHoleMap bd hw C
    ∃ (i : Fin r),
      Relation.ReflTransGen
        (fun a b : Mg.V => Mg.Adj a b ∧ (∀ u : H.map.V, ∀ hu : u ≠ B,
          a = Sum.inl ⟨u, hu⟩ → u = H.map.src (H.map.α (bd.b i))) ∧
          (∀ u : H.map.V, ∀ hu : u ≠ B,
          b = Sum.inl ⟨u, hu⟩ → u = H.map.src (H.map.α (bd.b i))))
        (Sum.inr v) (Sum.inl ⟨H.map.src (H.map.α (bd.b i)), bd.b_no_internal i⟩) := by
  intro Mg
  -- Walk in `C` from `v.1` to `C.outer`, stopping at the first step into `C.outer`
  have hwalk : ∀ (u : C.map.V) (hu : u ≠ C.outer), C.map.SameComp u C.outer →
      ∃ (i : Fin r),
        Relation.ReflTransGen
          (fun a b : Mg.V => Mg.Adj a b ∧
            (∀ w1 hw1, a = Sum.inl ⟨w1, hw1⟩ → w1 = H.map.src (H.map.α (bd.b i))) ∧
            (∀ w1 hw1, b = Sum.inl ⟨w1, hw1⟩ → w1 = H.map.src (H.map.α (bd.b i))))
          (Sum.inr ⟨u, hu⟩) (Sum.inl ⟨H.map.src (H.map.α (bd.b i)), bd.b_no_internal i⟩) := by
    intro u hu hsc
    induction hsc using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hu rfl).elim
    | @head a b hadj _ ih =>
      rcases hadj with ⟨y, rfl, rfl⟩
      by_cases hb : C.map.src (C.map.α y) = C.outer
      · let i : Fin r := ⟨r - 1 - (C.findOuter (C.map.α y) hb).1, by omega⟩
        refine ⟨i, Relation.ReflTransGen.single ⟨?_, (fun _ _ h => (Sum.inr_ne_inl h).elim), ?_⟩⟩
        · refine ⟨Sum.inr ⟨y, hu⟩, rfl, ?_⟩
          change Mg.src (glueHoleα bd hw C (Sum.inr ⟨y, hu⟩)) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hb, ↓reduceDIte]
          rfl
        · intro w1 hw1 hEq
          exact (congrArg Subtype.val (Sum.inl.inj hEq)).symm
      · rcases ih hb with ⟨i, hpath⟩
        refine ⟨i, Relation.ReflTransGen.head
          ⟨?_, (fun _ _ h => (Sum.inr_ne_inl h).elim), (fun _ _ h => (Sum.inr_ne_inl h).elim)⟩ hpath⟩
        refine ⟨Sum.inr ⟨y, hu⟩, rfl, ?_⟩
        change Mg.src (glueHoleα bd hw C (Sum.inr ⟨y, hu⟩)) = _
        simp only [glueHoleα, Equiv.coe_fn_mk, hb, ↓reduceDIte]
        rfl
  exact hwalk v.1 v.2 (dmSameComp_of_conn C.map C.conn v.1 C.outer)

lemma glueHoleMap_sameCompAfterDelete {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w)
    (S_del : Finset H.map.V)
    (hB_mem : B ∈ S_del)
    (hno_hit : ∀ i, H.map.src (H.map.α (bd.b i)) ∉ S_del)
    (hH_conn : ∀ u v : H.map.V, u ∉ S_del → v ∉ S_del → H.map.SameCompAfterDelete S_del u v) :
    let Mg := glueHoleMap bd hw C
    let S_g : Finset Mg.V :=
      (S_del.erase B).attach.image (fun v => Sum.inl ⟨v.1, (Finset.mem_erase.mp v.2).1⟩)
    ∀ u v : Mg.V, u ∉ S_g → v ∉ S_g → Mg.SameCompAfterDelete S_g u v := by
  intro Mg S_g
  have hr := bd.hr
  have hmem_Sg : ∀ (u : H.map.V) (hu : u ≠ B),
      (Sum.inl ⟨u, hu⟩ : Mg.V) ∈ S_g ↔ u ∈ S_del := by
    intro u hu
    constructor
    · intro h
      rcases mem_attach_image_iff.mp h with ⟨v, hv, hEq⟩
      have hvu : v = u := congrArg Subtype.val (Sum.inl.inj hEq)
      rw [← hvu]; exact (Finset.mem_erase.mp hv).2
    · intro huS
      exact mem_attach_image_iff.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, huS⟩, rfl⟩
  have hinr_not_Sg : ∀ y : { v : C.map.V // v ≠ C.outer }, (Sum.inr y : Mg.V) ∉ S_g := by
    intro y hy
    rcases mem_attach_image_iff.mp hy with ⟨_, _, hEq⟩
    exact Sum.inl_ne_inr hEq
  have hinl_conn : ∀ (u v : { x : H.map.V // x ≠ B }), u.1 ∉ S_del → v.1 ∉ S_del →
      Mg.SameCompAfterDelete S_g (Sum.inl u) (Sum.inl v) := by
    intro u v hu hv
    have hsc := (hH_conn u.1 v.1 hu hv).2.2
    refine ⟨fun h => hu ((hmem_Sg u.1 u.2).mp h), fun h => hv ((hmem_Sg v.1 v.2).mp h), ?_⟩
    have hgen : ∀ (a b : H.map.V) (ha : a ≠ B) (hb : b ≠ B),
        Relation.ReflTransGen (H.map.AdjAvoid S_del) a b →
        Relation.ReflTransGen (Mg.AdjAvoid S_g) (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := by
      intro a b ha hb hpath
      induction hpath with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hadj ih =>
        have hxB : x ≠ B := fun h => hadj.1 (h ▸ hB_mem)
        have hstep : Mg.AdjAvoid S_g (Sum.inl ⟨x, hxB⟩) (Sum.inl ⟨y, hb⟩) := by
          refine ⟨fun h => hadj.1 ((hmem_Sg x hxB).mp h), fun h => hadj.2.1 ((hmem_Sg y hb).mp h), ?_⟩
          rcases hadj.2.2 with ⟨d, rfl, rfl⟩
          refine ⟨Sum.inl ⟨d, hxB⟩, rfl, ?_⟩
          change Mg.src (glueHoleα bd hw C (Sum.inl ⟨d, hxB⟩)) = Sum.inl ⟨H.map.src (H.map.α d), hb⟩
          simp only [glueHoleα, Equiv.coe_fn_mk, hb, ↓reduceDIte]
          rfl
        exact Relation.ReflTransGen.tail (ih hxB) hstep
    exact hgen u.1 v.1 u.2 v.2 hsc
  have hto_base : ∀ z : Mg.V, z ∉ S_g →
      Mg.SameCompAfterDelete S_g z
        (Sum.inl ⟨H.map.src (H.map.α (bd.b ⟨0, by omega⟩)), bd.b_no_internal _⟩) := by
    intro z hz
    have hbase_not : H.map.src (H.map.α (bd.b ⟨0, by omega⟩)) ∉ S_del := hno_hit ⟨0, by omega⟩
    cases z with
    | inl u =>
      exact hinl_conn u ⟨_, bd.b_no_internal _⟩ (fun h => hz ((hmem_Sg u.1 u.2).mpr h)) hbase_not
    | inr y =>
      rcases glueHoleMap_connect_inr bd hw C y with ⟨i, hpath⟩
      have h1 : Relation.ReflTransGen (Mg.AdjAvoid S_g) (Sum.inr y)
          (Sum.inl ⟨H.map.src (H.map.α (bd.b i)), bd.b_no_internal i⟩) := by
        refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hpath
        refine ⟨?_, ?_, hab.1⟩
        · cases a with
          | inr _ => exact hinr_not_Sg _
          | inl w1 =>
            intro hmem
            have h1 := (hmem_Sg w1.1 w1.2).mp hmem
            rw [hab.2.1 w1.1 w1.2 rfl] at h1
            exact hno_hit i h1
        · cases b with
          | inr _ => exact hinr_not_Sg _
          | inl w1 =>
            intro hmem
            have h1 := (hmem_Sg w1.1 w1.2).mp hmem
            rw [hab.2.2 w1.1 w1.2 rfl] at h1
            exact hno_hit i h1
      have h2 := hinl_conn ⟨_, bd.b_no_internal i⟩ ⟨_, bd.b_no_internal _⟩ (hno_hit i) hbase_not
      exact ⟨hz, h2.2.1, Relation.ReflTransGen.trans h1 h2.2.2⟩
  intro u v hu hv
  have hu' := hto_base u hu
  have hv' := hto_base v hv
  have hsymm : ∀ a b, Relation.ReflTransGen (Mg.AdjAvoid S_g) a b →
      Relation.ReflTransGen (Mg.AdjAvoid S_g) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, dmAdjSymm Mg hstep.2.2⟩) ih
  exact ⟨hu, hv, Relation.ReflTransGen.trans hu'.2.2 (hsymm _ _ hv'.2.2)⟩

lemma glueHoleMap_conn {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w)
    (hH_conn : ∀ u v : H.map.V, u ≠ B → v ≠ B → H.map.SameCompAfterDelete {B} u v) :
    (glueHoleMap bd hw C).numComponents = 1 := by
  let Mg := glueHoleMap bd hw C
  have hr := bd.hr
  have hdel := glueHoleMap_sameCompAfterDelete bd hw C {B} (Finset.mem_singleton_self B)
    (fun i h => bd.b_no_internal i (Finset.mem_singleton.mp h))
    (fun u v hu hv => hH_conn u v (fun h => hu (Finset.mem_singleton.mpr h))
      (fun h => hv (Finset.mem_singleton.mpr h)))
  have hSg_not : ∀ z : Mg.V,
      z ∉ ((({B} : Finset H.map.V).erase B).attach.image
        (fun v => (Sum.inl ⟨v.1, (Finset.mem_erase.mp v.2).1⟩ : Mg.V))) := by
    intro z hz
    rcases mem_attach_image_iff.mp hz with ⟨v, hv, _⟩
    exact (Finset.mem_erase.mp hv).1 (Finset.mem_singleton.mp (Finset.mem_erase.mp hv).2)
  let v0 : Mg.V := Sum.inl ⟨H.map.src (H.map.α (bd.b ⟨0, by omega⟩)), bd.b_no_internal _⟩
  unfold DartMap.numComponents
  have : Unique (Quot Mg.SameComp) :=
    ⟨⟨Quot.mk Mg.SameComp v0⟩, fun q => by
      induction q using Quot.ind with
      | _ u =>
        have h := hdel u v0 (hSg_not u) (hSg_not v0)
        exact Quot.sound (Relation.ReflTransGen.mono (fun _ _ h' => h'.2.2) _ _ h.2.2)⟩
  exact Nat.card_unique

/-- Face-orbit formula for `glueHoleMap`:
    `numDartFaces (glueHoleMap) = H.map.numDartFaces + C.map.numDartFaces - r`,
    and any darts of `H` whose `H.map.φ`-orbits are disjoint from `{bd.b i}` preserve
    their exact `SameOrbit` relation in `glueHoleMap`. -/
lemma glueHoleMap_faces_and_outside {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w) :
    let Mg := glueHoleMap bd hw C
    Mg.numDartFaces + r = H.map.numDartFaces + C.map.numDartFaces ∧
    ∀ (x₁ x₂ : { x : H.map.D // H.map.src x ≠ B }),
      (∀ i : Fin r, ¬ SameOrbit H.map.φ x₁.1 (bd.b i)) →
      (SameOrbit Mg.φ (Sum.inl x₁) (Sum.inl x₂) ↔ SameOrbit H.map.φ x₁.1 x₂.1) := by
  intro Mg
  have hr := bd.hr
  let cRev : Fin r → C.map.D := fun i => C.outerDarts ⟨r - 1 - i.1, by omega⟩
  have hcRev_src : ∀ i, C.map.src (cRev i) = C.outer := fun _ => C.outerDarts_src _
  have hcRev_inj : Function.Injective cRev := fun i j h => by
    have h1 := congrArg Fin.val (C.outerDarts_inj h)
    dsimp only at h1; apply Fin.ext; omega
  have hcRev_σ_inv : ∀ i : Fin r,
      C.map.σ⁻¹ (cRev i) = cRev ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    apply C.map.σ.injective
    have hinv : C.map.σ (C.map.σ⁻¹ (cRev i)) = cRev i := Equiv.apply_symm_apply _ _
    rw [hinv]
    change C.outerDarts ⟨r - 1 - i.1, by omega⟩ =
      C.map.σ (C.outerDarts ⟨r - 1 - (i.1 + 1) % r, by omega⟩)
    rw [C.outerDarts_σ]
    congr 1; apply Fin.ext; dsimp only
    have hmod_w : (r - 1 - (i.1 + 1) % r + 1) % w.length =
        (r - 1 - (i.1 + 1) % r + 1) % r := congrArg ((r - 1 - (i.1 + 1) % r + 1) % ·) hw
    rw [hmod_w]
    by_cases hlt : i.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt, show r - 1 - (i.1 + 1) + 1 = r - 1 - i.1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    · have heq : i.1 + 1 = r := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, show r - 1 + 1 = r by omega, Nat.mod_self]
      omega
  let predFin (i : Fin r) : Fin r := ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩
  let succFin (i : Fin r) : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩
  have hsucc_pred : ∀ i : Fin r, succFin (predFin i) = i := by
    intro i; apply Fin.ext; dsimp only [succFin, predFin]
    rw [Nat.mod_add_mod, show i.1 + r - 1 + 1 = i.1 + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have hpred_succ : ∀ i : Fin r, predFin (succFin i) = i := by
    intro i; apply Fin.ext; dsimp only [succFin, predFin]
    by_cases hlt : i.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + r - 1 = i.1 + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    · have heq : i.1 + 1 = r := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  let Sstep (k : ℕ) : Equiv.Perm (H.map.D ⊕ C.map.D) :=
    if hk : k < r then
      Equiv.swap (Sum.inl (bd.b ⟨k, hk⟩)) (Sum.inr (cRev (predFin ⟨k, hk⟩)))
    else 1
  let S : Equiv.Perm (H.map.D ⊕ C.map.D) := prefixPerm Sstep r
  let φ0 : Equiv.Perm (H.map.D ⊕ C.map.D) := Equiv.Perm.sumCongr H.map.φ C.map.φ
  let Ψ : Equiv.Perm (H.map.D ⊕ C.map.D) := S * φ0
  -- Evaluate `S` explicitly on every element
  have hS_b : ∀ i : Fin r, S (Sum.inl (bd.b i)) = Sum.inr (cRev (predFin i)) := by
    intro i
    have hstep_i : Sstep i.1 (Sum.inl (bd.b i)) = Sum.inr (cRev (predFin i)) := by
      dsimp only [Sstep]; simp only [i.2, ↓reduceDIte]; exact Equiv.swap_apply_left _ _
    rw [show S = prefixPerm Sstep r from rfl,
      prefixPerm_apply_of_disjoint Sstep r i.1 i.2 (Sum.inl (bd.b i)), hstep_i]
    · intro k hk
      have hkr : k < r := lt_trans hk i.2
      dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val (bd.b_inj (Sum.inl.inj h)); dsimp only at this; omega
      · simp
    · intro k hki hkr
      rw [hstep_i]; dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
      apply Equiv.swap_apply_of_ne_of_ne
      · simp
      · intro h
        have h1 := hcRev_inj (Sum.inr.inj h)
        have h2 := congrArg Fin.val (congrArg succFin h1)
        rw [hsucc_pred, hsucc_pred] at h2; dsimp only at h2; omega
  have hS_c : ∀ j : Fin r, S (Sum.inr (cRev j)) = Sum.inl (bd.b (succFin j)) := by
    intro j
    let i := succFin j
    have hstep_i : Sstep i.1 (Sum.inr (cRev j)) = Sum.inl (bd.b i) := by
      dsimp only [Sstep]; simp only [i.2, ↓reduceDIte]
      have hp : predFin i = j := hpred_succ j
      rw [hp]; exact Equiv.swap_apply_right _ _
    rw [show S = prefixPerm Sstep r from rfl,
      prefixPerm_apply_of_disjoint Sstep r i.1 i.2 (Sum.inr (cRev j)), hstep_i]
    · intro k hk
      have hkr : k < r := lt_trans hk i.2
      dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
      apply Equiv.swap_apply_of_ne_of_ne
      · simp
      · intro h
        have h1 := hcRev_inj (Sum.inr.inj h)
        have h2 := congrArg Fin.val (congrArg succFin h1)
        rw [hsucc_pred] at h2; change i.1 = k at h2; omega
    · intro k hki hkr
      rw [hstep_i]; dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val (bd.b_inj (Sum.inl.inj h)); dsimp only at this; omega
      · simp
  have hS_inl_keep : ∀ x : H.map.D, H.map.src x ≠ B → S (Sum.inl x) = Sum.inl x := by
    intro x hx
    apply prefixPerm_apply_of_fixed
    intro k hkr
    dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (by rw [Sum.inl.inj h, bd.b_src])) (by simp)
  have hS_inr_keep : ∀ y : C.map.D, C.map.src y ≠ C.outer → S (Sum.inr y) = Sum.inr y := by
    intro y hy
    apply prefixPerm_apply_of_fixed
    intro k hkr
    dsimp only [Sstep]; simp only [hkr, ↓reduceDIte]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hy (by rw [Sum.inr.inj h, hcRev_src]))
  -- Define predicate `Keep` and canonical equiv `Mg.D ≃ {z // Keep z}`
  let Keep : H.map.D ⊕ C.map.D → Prop := fun z => match z with
    | Sum.inl x => H.map.src x ≠ B
    | Sum.inr y => C.map.src y ≠ C.outer
  have : DecidablePred Keep := fun z => match z with
    | Sum.inl _ => inferInstanceAs (Decidable (_ ≠ B))
    | Sum.inr _ => inferInstanceAs (Decidable (_ ≠ C.outer))
  let eD : Mg.D ≃ { z : H.map.D ⊕ C.map.D // Keep z } :=
    { toFun := fun z => match z with
        | Sum.inl x => ⟨Sum.inl x.1, x.2⟩
        | Sum.inr y => ⟨Sum.inr y.1, y.2⟩
      invFun := fun z => match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      left_inv := fun z => by cases z <;> rfl
      right_inv := fun z => by rcases z with ⟨z, hz⟩; cases z <;> rfl }
  -- Verify `eD (Mg.φ z) = firstReturn Ψ Keep (eD z)` for all `z : Mg.D`
  have hΨ_b : ∀ i : Fin r, Ψ (Sum.inl (bd.b i)) = Sum.inl (H.map.α (bd.b (predFin i))) := by
    intro i
    change S (Sum.inl (H.map.α (H.map.σ⁻¹ (bd.b i)))) = _
    rw [bd.b_σ_inv i, hS_inl_keep _ (bd.b_no_internal _)]
  have hΨ_c : ∀ k : Fin r, Ψ (Sum.inr (cRev k)) = S (Sum.inr (C.map.α (cRev (succFin k)))) := by
    intro k
    change S (Sum.inr (C.map.α (C.map.σ⁻¹ (cRev k)))) = _
    rw [hcRev_σ_inv k]
  have hconj : ∀ z : Mg.D, eD (Mg.φ z) = firstReturn Ψ Keep (eD z) := by
    intro z
    apply Subtype.ext
    symm
    cases z with
    | inl x =>
      rcases x with ⟨x, hx⟩
      have hx' : H.map.src (H.map.σ⁻¹ x) ≠ B := by rw [dmSrcσInv]; exact hx
      by_cases hα : H.map.src (H.map.φ x) = B
      · let i := bd.find (H.map.φ x) hα
        have hbi : bd.b i = H.map.φ x := bd.b_find (H.map.φ x) hα
        have hstep1 : Ψ (Sum.inl x) = Sum.inr (cRev (predFin i)) := by
          change S (Sum.inl (H.map.φ x)) = _
          rw [← hbi, hS_b]
        have hstep2 : (Ψ ^ 2) (Sum.inl x) = S (Sum.inr (C.map.α (cRev i))) := by
          rw [pow_two, Equiv.Perm.mul_apply, hstep1, hΨ_c, hsucc_pred]
        by_cases hy : C.map.src (C.map.α (cRev i)) = C.outer
        · let j : Fin r := ⟨r - 1 - (C.findOuter (C.map.α (cRev i)) hy).1, by omega⟩
          have hcj : cRev j = C.map.α (cRev i) := by
            have h1 := C.outerDarts_findOuter (C.map.α (cRev i)) hy
            dsimp only [cRev, j]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter (C.map.α (cRev i)) hy).1), by omega⟩ :
                Fin w.length) = C.findOuter (C.map.α (cRev i)) hy := by
              apply Fin.ext; dsimp only; omega
            rw [hidx, h1]
          have hstep2' : (Ψ ^ 2) (Sum.inl x) = Sum.inl (bd.b (succFin j)) := by
            rw [hstep2, ← hcj, hS_c]
          have hstep3 : (Ψ ^ 3) (Sum.inl x) = Sum.inl (H.map.α (bd.b j)) := by
            rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, hstep2',
              hΨ_b, hpred_succ]
          have hfr := firstReturn_eq_of_step (π := Ψ) (P := Keep) (x := ⟨Sum.inl x, hx⟩) (k := 3)
            (by omega) (by rw [hstep3]; exact bd.b_no_internal j)
            (fun t ht0 htlt => by
              have ht12 : t = 1 ∨ t = 2 := by omega
              rcases ht12 with rfl | rfl
              · rw [pow_one, hstep1]; change ¬ C.map.src (cRev (predFin i)) ≠ C.outer
                simp [hcRev_src]
              · rw [hstep2']; change ¬ H.map.src (bd.b (succFin j)) ≠ B
                simp [bd.b_src])
          change (firstReturn Ψ Keep ⟨Sum.inl x, hx⟩).1 = _
          rw [hfr, hstep3]
          change Sum.inl (H.map.α (bd.b j)) =
            (eD (glueHoleα bd hw C (Sum.inl ⟨H.map.σ⁻¹ x, hx'⟩))).1
          simp only [glueHoleα, Equiv.coe_fn_mk]
          have hα' : H.map.src (H.map.α (H.map.σ⁻¹ x)) = B := hα
          simp only [hα', ↓reduceDIte]
          change Sum.inl (H.map.α (bd.b j)) =
            (eD (if hy' : C.map.src (C.map.α (cRev i)) = C.outer then _ else _)).1
          simp only [hy, ↓reduceDIte]
          rfl
        · have hstep2' : (Ψ ^ 2) (Sum.inl x) = Sum.inr (C.map.α (cRev i)) := by
            rw [hstep2, hS_inr_keep _ hy]
          have hfr := firstReturn_eq_of_step (π := Ψ) (P := Keep) (x := ⟨Sum.inl x, hx⟩) (k := 2)
            (by omega) (by rw [hstep2']; exact hy)
            (fun t ht0 htlt => by
              have ht1 : t = 1 := by omega
              subst ht1
              rw [pow_one, hstep1]; change ¬ C.map.src (cRev (predFin i)) ≠ C.outer
              simp [hcRev_src])
          change (firstReturn Ψ Keep ⟨Sum.inl x, hx⟩).1 = _
          rw [hfr, hstep2']
          change Sum.inr (C.map.α (cRev i)) =
            (eD (glueHoleα bd hw C (Sum.inl ⟨H.map.σ⁻¹ x, hx'⟩))).1
          simp only [glueHoleα, Equiv.coe_fn_mk]
          have hα' : H.map.src (H.map.α (H.map.σ⁻¹ x)) = B := hα
          simp only [hα', ↓reduceDIte]
          change Sum.inr (C.map.α (cRev i)) =
            (eD (if hy' : C.map.src (C.map.α (cRev i)) = C.outer then _ else _)).1
          simp only [hy, ↓reduceDIte]
          rfl
      · have hstep1 : Ψ (Sum.inl x) = Sum.inl (H.map.φ x) := by
          change S (Sum.inl (H.map.φ x)) = _; exact hS_inl_keep _ hα
        have hfr := firstReturn_eq_of_step (π := Ψ) (P := Keep) (x := ⟨Sum.inl x, hx⟩) (k := 1)
          Nat.zero_lt_one (by rw [pow_one, hstep1]; exact hα) (fun t ht0 htlt => by omega)
        change (firstReturn Ψ Keep ⟨Sum.inl x, hx⟩).1 = _
        rw [hfr, pow_one, hstep1]
        change Sum.inl (H.map.φ x) = (eD (glueHoleα bd hw C (Sum.inl ⟨H.map.σ⁻¹ x, hx'⟩))).1
        simp only [glueHoleα, Equiv.coe_fn_mk]
        have hα' : H.map.src (H.map.α (H.map.σ⁻¹ x)) ≠ B := hα
        simp only [hα', ↓reduceDIte]; rfl
    | inr y =>
      rcases y with ⟨y, hy⟩
      have hy' : C.map.src (C.map.σ⁻¹ y) ≠ C.outer := by rw [dmSrcσInv]; exact hy
      by_cases hα : C.map.src (C.map.φ y) = C.outer
      · let j : Fin r := ⟨r - 1 - (C.findOuter (C.map.φ y) hα).1, by omega⟩
        have hcj : cRev j = C.map.φ y := by
          have h1 := C.outerDarts_findOuter (C.map.φ y) hα
          dsimp only [cRev, j]
          have hidx : (⟨r - 1 - (r - 1 - (C.findOuter (C.map.φ y) hα).1), by omega⟩ :
              Fin w.length) = C.findOuter (C.map.φ y) hα := by
            apply Fin.ext; dsimp only; omega
          rw [hidx, h1]
        have hstep1 : Ψ (Sum.inr y) = Sum.inl (bd.b (succFin j)) := by
          change S (Sum.inr (C.map.φ y)) = _
          rw [← hcj, hS_c]
        have hstep2 : (Ψ ^ 2) (Sum.inr y) = Sum.inl (H.map.α (bd.b j)) := by
          rw [pow_two, Equiv.Perm.mul_apply, hstep1, hΨ_b, hpred_succ]
        have hfr := firstReturn_eq_of_step (π := Ψ) (P := Keep) (x := ⟨Sum.inr y, hy⟩) (k := 2)
          (by omega) (by rw [hstep2]; exact bd.b_no_internal j)
          (fun t ht0 htlt => by
            have ht1 : t = 1 := by omega
            subst ht1
            rw [pow_one, hstep1]; change ¬ H.map.src (bd.b (succFin j)) ≠ B
            simp [bd.b_src])
        change (firstReturn Ψ Keep ⟨Sum.inr y, hy⟩).1 = _
        rw [hfr, hstep2]
        change Sum.inl (H.map.α (bd.b j)) =
          (eD (glueHoleα bd hw C (Sum.inr ⟨C.map.σ⁻¹ y, hy'⟩))).1
        simp only [glueHoleα, Equiv.coe_fn_mk]
        have hα' : C.map.src (C.map.α (C.map.σ⁻¹ y)) = C.outer := hα
        simp only [hα', ↓reduceDIte]; rfl
      · have hstep1 : Ψ (Sum.inr y) = Sum.inr (C.map.φ y) := by
          change S (Sum.inr (C.map.φ y)) = _; exact hS_inr_keep _ hα
        have hfr := firstReturn_eq_of_step (π := Ψ) (P := Keep) (x := ⟨Sum.inr y, hy⟩) (k := 1)
          Nat.zero_lt_one (by rw [pow_one, hstep1]; exact hα) (fun t ht0 htlt => by omega)
        change (firstReturn Ψ Keep ⟨Sum.inr y, hy⟩).1 = _
        rw [hfr, pow_one, hstep1]
        change Sum.inr (C.map.φ y) = (eD (glueHoleα bd hw C (Sum.inr ⟨C.map.σ⁻¹ y, hy'⟩))).1
        simp only [glueHoleα, Equiv.coe_fn_mk]
        have hα' : C.map.src (C.map.α (C.map.σ⁻¹ y)) ≠ C.outer := hα
        simp only [hα', ↓reduceDIte]; rfl
  -- Every `z : H.map.D ⊕ C.map.D` hits `Keep` under `Ψ` in ≤ 2 steps
  have hhits : ∀ z : H.map.D ⊕ C.map.D, ∃ n : ℕ, Keep ((Ψ ^ n) z) := by
    intro z
    cases z with
    | inl x =>
      by_cases hx : H.map.src x = B
      · let i := bd.find x hx
        have hbi : bd.b i = x := bd.b_find x hx
        refine ⟨1, ?_⟩
        rw [pow_one, ← hbi, hΨ_b]
        exact bd.b_no_internal _
      · exact ⟨0, hx⟩
    | inr y =>
      by_cases hy : C.map.src y = C.outer
      · let k : Fin r := ⟨r - 1 - (C.findOuter y hy).1, by omega⟩
        have hck : cRev k = y := by
          have h1 := C.outerDarts_findOuter y hy
          dsimp only [cRev, k]
          have hidx : (⟨r - 1 - (r - 1 - (C.findOuter y hy).1), by omega⟩ : Fin w.length) =
              C.findOuter y hy := by apply Fin.ext; dsimp only; omega
          rw [hidx, h1]
        by_cases hα : C.map.src (C.map.α (cRev (succFin k))) = C.outer
        · let j : Fin r := ⟨r - 1 - (C.findOuter (C.map.α (cRev (succFin k))) hα).1, by omega⟩
          have hcj : cRev j = C.map.α (cRev (succFin k)) := by
            have h1 := C.outerDarts_findOuter _ hα
            dsimp only [cRev, j]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hα).1), by omega⟩ : Fin w.length) =
                C.findOuter _ hα := by apply Fin.ext; dsimp only; omega
            rw [hidx, h1]
          refine ⟨2, ?_⟩
          rw [pow_two, Equiv.Perm.mul_apply, ← hck, hΨ_c, ← hcj, hS_c, hΨ_b]
          exact bd.b_no_internal _
        · refine ⟨1, ?_⟩
          rw [pow_one, ← hck, hΨ_c, hS_inr_keep _ hα]
          exact hα
      · exact ⟨0, hy⟩
  have hnum_fr : numOrbits Mg.φ = numOrbits Ψ := by
    rw [numOrbits_congr Mg.φ (firstReturn Ψ Keep) eD hconj, numOrbits_firstReturn_of_hits_all Ψ Keep hhits]
  -- Inductively compute `numOrbits (prefixPerm Sstep k * φ0)` and outside orbits
  let Ψk (k : ℕ) : Equiv.Perm (H.map.D ⊕ C.map.D) := prefixPerm Sstep k * φ0
  have hind : ∀ k ≤ r,
      numOrbits (Ψk k) + k = numOrbits H.map.φ + numOrbits C.map.φ ∧
      ∀ (x : H.map.D), (∀ i : Fin r, i.1 < k → ¬ SameOrbit H.map.φ x (bd.b i)) →
        ∀ z, SameOrbit (Ψk k) (Sum.inl x) z ↔ SameOrbit φ0 (Sum.inl x) z := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by
        change numOrbits (1 * φ0) + 0 = numOrbits H.map.φ + numOrbits C.map.φ
        rw [one_mul, add_zero]; exact numOrbits_sumCongr H.map.φ C.map.φ,
        fun _ _ _ => Iff.rfl⟩
    | succ k ih =>
      intro hkr
      have hk : k < r := by omega
      rcases ih (by omega) with ⟨hnum, hout⟩
      let a := (Sum.inl (bd.b ⟨k, hk⟩) : H.map.D ⊕ C.map.D)
      let c := (Sum.inr (cRev (predFin ⟨k, hk⟩)) : H.map.D ⊕ C.map.D)
      have hΨsucc : Ψk (k + 1) = Equiv.swap a c * Ψk k := by
        dsimp only [Ψk, prefixPerm, Sstep]
        simp only [hk, ↓reduceDIte, mul_assoc, a, c]
      have ha_out : ∀ z, SameOrbit (Ψk k) a z ↔ SameOrbit φ0 a z :=
        hout (bd.b ⟨k, hk⟩) (fun i hik h => by
          have := congrArg Fin.val (bd.b_distinct_faces ⟨k, hk⟩ i h)
          dsimp only at this; omega)
      have hdiff : ¬ SameOrbit (Ψk k) a c := fun h =>
        not_sameOrbit_sumCongr_inl_inr H.map.φ C.map.φ _ _ ((ha_out c).mp h)
      have hnum' : numOrbits (Ψk (k + 1)) + 1 = numOrbits (Ψk k) := by
        rw [hΨsucc]; exact numOrbits_swap_mul_diff (Ψk k) hdiff
      refine ⟨by omega, fun x hx z => ?_⟩
      have hx_prev : ∀ z', SameOrbit (Ψk k) (Sum.inl x) z' ↔ SameOrbit φ0 (Sum.inl x) z' :=
        hout x (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      have hxa : ¬ SameOrbit (Ψk k) (Sum.inl x) a := fun h =>
        hx ⟨k, hk⟩ (Nat.lt_succ_self k) ((sameOrbit_sumCongr_inl H.map.φ C.map.φ _ _).mp ((hx_prev a).mp h))
      have hxc : ¬ SameOrbit (Ψk k) (Sum.inl x) c := fun h =>
        not_sameOrbit_sumCongr_inl_inr H.map.φ C.map.φ _ _ ((hx_prev c).mp h)
      rw [hΨsucc]
      exact (sameOrbit_swap_mul_outside (Ψk k) hxa hxc).trans (hx_prev z)
  rcases hind r (le_refl r) with ⟨hnumΨ, houtΨ⟩
  refine ⟨by change numOrbits Mg.φ + r = numOrbits H.map.φ + numOrbits C.map.φ; rw [hnum_fr]; exact hnumΨ, ?_⟩
  intro x₁ x₂ hx₁
  have hpow_conj : ∀ (n : ℕ) (z : Mg.D), eD ((Mg.φ ^ n) z) = ((firstReturn Ψ Keep) ^ n) (eD z) := by
    intro n z
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, pow_succ', Equiv.Perm.mul_apply]
  have hfr_iff : SameOrbit Mg.φ (Sum.inl x₁) (Sum.inl x₂) ↔
      SameOrbit (firstReturn Ψ Keep) (eD (Sum.inl x₁)) (eD (Sum.inl x₂)) := by
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hpow_conj n (Sum.inl x₁), hn]⟩
    · rintro ⟨n, hn⟩; exact ⟨n, eD.injective (by rw [hpow_conj n (Sum.inl x₁), hn])⟩
  rw [hfr_iff, firstReturn_sameOrbit_iff Ψ Keep]
  change SameOrbit Ψ (Sum.inl x₁.1) (Sum.inl x₂.1) ↔ SameOrbit H.map.φ x₁.1 x₂.1
  rw [houtΨ x₁.1 (fun i _ => hx₁ i) (Sum.inl x₂.1)]
  exact sameOrbit_sumCongr_inl H.map.φ C.map.φ x₁.1 x₂.1

lemma glueHoleMap_defect {Γ : LabeledGraph S V} {H : HoledConeMap Γ}
    (hH_conn : H.map.numComponents = 1)
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    (hH_del : ∀ u v : H.map.V, u ≠ B → v ≠ B → H.map.SameCompAfterDelete {B} u v)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w) :
    dmDefect (glueHoleMap bd hw C) = dmDefect H.map := by
  let Mg := glueHoleMap bd hw C
  have hr : 1 ≤ r := bd.hr
  have hMg_conn : Mg.numComponents = 1 := glueHoleMap_conn bd hw C hH_del
  have hH_iso : H.map.numIsolated = 0 :=
    dmNumIsolated_eq_zero_of_conn H.map hH_conn ⟨bd.b ⟨0, by omega⟩⟩
  have hC_iso : C.map.numIsolated = 0 :=
    dmNumIsolated_eq_zero_of_conn C.map C.conn ⟨C.outerDarts ⟨0, by omega⟩⟩
  have hMg_iso : Mg.numIsolated = 0 :=
    dmNumIsolated_eq_zero_of_conn Mg hMg_conn
      ⟨Sum.inl ⟨H.map.α (bd.b ⟨0, by omega⟩), bd.b_no_internal _⟩⟩
  have hF : Mg.numDartFaces + r = H.map.numDartFaces + C.map.numDartFaces :=
    (glueHoleMap_faces_and_outside bd hw C).1
  have hV : Fintype.card Mg.V + 2 = Fintype.card H.map.V + Fintype.card C.map.V := by
    have hV1 : Fintype.card { v : H.map.V // v ≠ B } + 1 = Fintype.card H.map.V := by
      have h := Fintype.card_congr (Equiv.sumCompl (fun v : H.map.V => v = B))
      rw [Fintype.card_sum, Fintype.card_unique] at h
      change 1 + Fintype.card { v : H.map.V // v ≠ B } = Fintype.card H.map.V at h
      omega
    have hV2 : Fintype.card { v : C.map.V // v ≠ C.outer } + 1 = Fintype.card C.map.V := by
      have h := Fintype.card_congr (Equiv.sumCompl (fun v : C.map.V => v = C.outer))
      rw [Fintype.card_sum, Fintype.card_unique] at h
      change 1 + Fintype.card { v : C.map.V // v ≠ C.outer } = Fintype.card C.map.V at h
      omega
    change Fintype.card ({ v : H.map.V // v ≠ B } ⊕ { v : C.map.V // v ≠ C.outer }) + 2 = _
    rw [Fintype.card_sum]; omega
  have hE : Mg.numEdges + r = H.map.numEdges + C.map.numEdges := by
    have hD1 : Fintype.card { x : H.map.D // H.map.src x ≠ B } + r = Fintype.card H.map.D := by
      have h := Fintype.card_congr (Equiv.sumCompl (fun x : H.map.D => H.map.src x = B))
      rw [Fintype.card_sum] at h
      change Fintype.card { x : H.map.D // H.map.src x = B } +
        Fintype.card { x : H.map.D // H.map.src x ≠ B } = Fintype.card H.map.D at h
      have hB_card : Fintype.card { x : H.map.D // H.map.src x = B } = r := by
        let eB : Fin r ≃ { x : H.map.D // H.map.src x = B } :=
          { toFun := fun i => ⟨bd.b i, bd.b_src i⟩
            invFun := fun x => bd.find x.1 x.2
            left_inv := fun i => bd.find_b i
            right_inv := fun x => Subtype.ext (bd.b_find x.1 x.2) }
        rw [← Fintype.card_congr eB, Fintype.card_fin]
      omega
    have hD2 : Fintype.card { y : C.map.D // C.map.src y ≠ C.outer } + r = Fintype.card C.map.D := by
      have h := Fintype.card_congr (Equiv.sumCompl (fun y : C.map.D => C.map.src y = C.outer))
      rw [Fintype.card_sum] at h
      change Fintype.card { y : C.map.D // C.map.src y = C.outer } +
        Fintype.card { y : C.map.D // C.map.src y ≠ C.outer } = Fintype.card C.map.D at h
      have hO_card : Fintype.card { y : C.map.D // C.map.src y = C.outer } = r := by
        let eO : Fin w.length ≃ { y : C.map.D // C.map.src y = C.outer } :=
          { toFun := fun i => ⟨C.outerDarts i, C.outerDarts_src i⟩
            invFun := fun y => C.findOuter y.1 y.2
            left_inv := fun i => C.findOuter_outerDarts i
            right_inv := fun y => Subtype.ext (C.outerDarts_findOuter y.1 y.2) }
        rw [← Fintype.card_congr eO, Fintype.card_fin, hw]
      omega
    have hD : Fintype.card Mg.D + 2 * r = Fintype.card H.map.D + Fintype.card C.map.D := by
      change Fintype.card ({ x : H.map.D // H.map.src x ≠ B } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }) +
        2 * r = _
      rw [Fintype.card_sum]; omega
    have h1 := dmTwoMulNumEdges Mg
    have h2 := dmTwoMulNumEdges H.map
    have h3 := dmTwoMulNumEdges C.map
    omega
  have hC_planar := C.planar
  have hC_conn := C.conn
  unfold DartMap.IsPlanar DartMap.numFaces at hC_planar
  unfold dmDefect DartMap.numFaces
  change 2 * (Mg.numComponents : ℤ) -
      ((Fintype.card Mg.V : ℤ) - (Mg.numEdges : ℤ) + ((Mg.numDartFaces + Mg.numIsolated : ℕ) : ℤ)) =
    2 * (H.map.numComponents : ℤ) -
      ((Fintype.card H.map.V : ℤ) - (H.map.numEdges : ℤ) + ((H.map.numDartFaces + H.map.numIsolated : ℕ) : ℤ))
  omega

/-- Glue a planar `CappedPicture Γ w` (shifted on the left by `h₀`) into boundary disk `B`
    of `H : HoledConeMap Γ`. -/
noncomputable def glueHole {Γ : LabeledGraph S V} (H : HoledConeMap Γ)
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w)
    (h₀ : ConeGroup Γ)
    (hlet : ∀ i : Fin r, C.letter (C.outerDarts ⟨r - 1 - i.1, by omega⟩) = H.letter (H.map.α (bd.b i)))
    (hg : ∀ i : Fin r, h₀ * C.g (C.outerDarts ⟨r - 1 - i.1, by omega⟩) = H.g (H.map.α (bd.b i))) :
    HoledConeMap Γ where
  map := glueHoleMap bd hw C
  holes := (H.holes.erase B).attach.image
    (fun v => Sum.inl ⟨v.1, (Finset.mem_erase.mp v.2).1⟩)
  letter z := match z with
    | Sum.inl x => H.letter x.1
    | Sum.inr y => C.letter y.1
  edge z hz := match z, hz with
    | Sum.inl x, hz =>
      H.edge x.1 (fun hmem => hz (Finset.mem_image.mpr
        ⟨⟨H.map.src x.1, Finset.mem_erase.mpr ⟨x.2, hmem⟩⟩, Finset.mem_attach _ _, rfl⟩))
    | Sum.inr y, _ => C.edge y.1 y.2
  edge_letter z hz := by
    cases z with
    | inl x => exact H.edge_letter x.1 _
    | inr y => exact C.edge_letter y.1 y.2
  follow_σ z hz := by
    cases z with
    | inl x => exact H.follow_σ x.1 _
    | inr y => exact C.follow_σ_inner y.1 y.2
  g z := match z with
    | Sum.inl x => H.g x.1
    | Sum.inr y => h₀ * C.g y.1
  g_σ z := by
    cases z with
    | inl x => exact H.g_σ x.1
    | inr y => change h₀ * C.g (C.map.σ y.1) = h₀ * C.g y.1 * evalLetter Γ (C.letter y.1)
               rw [C.g_σ, mul_assoc]
  match_α_letter z := by
    let cRev : Fin r → C.map.D := fun i => C.outerDarts ⟨r - 1 - i.1, by omega⟩
    cases z with
    | inl x =>
      rcases x with ⟨x, hx⟩
      dsimp only
      by_cases hα : H.map.src (H.map.α x) = B
      · let i := bd.find (H.map.α x) hα
        have hbi : bd.b i = H.map.α x := bd.b_find (H.map.α x) hα
        have hx_eq : x = H.map.α (bd.b i) := by rw [hbi, H.map.α_invol]
        by_cases hy : C.map.src (C.map.α (cRev i)) = C.outer
        · let j : Fin r := ⟨r - 1 - (C.findOuter (C.map.α (cRev i)) hy).1, by omega⟩
          have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) =
              Sum.inl ⟨H.map.α (bd.b j), bd.b_no_internal j⟩ := by
            change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
            simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
            have hy' : C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
            simp only [hy', ↓reduceDIte]; rfl
          rw [hstep]
          have hcj : cRev j = C.map.α (cRev i) := by
            have h1 := C.outerDarts_findOuter _ hy
            dsimp only [cRev, j]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hy).1), by omega⟩ : Fin w.length) =
                C.findOuter _ hy := by apply Fin.ext; dsimp only; omega
            rw [hidx, h1]
          dsimp only [cRev] at hcj
          change H.letter (H.map.α (bd.b j)) = invLetter (H.letter x)
          rw [← hlet j, hcj, C.match_α_letter, hlet i, ← hx_eq]
        · have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) =
              Sum.inr ⟨C.map.α (cRev i), hy⟩ := by
            change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
            simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
            have hy' : ¬ C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
            simp only [hy', ↓reduceDIte]; rfl
          rw [hstep]
          change C.letter (C.map.α (cRev i)) = invLetter (H.letter x)
          rw [C.match_α_letter, hlet i, ← hx_eq]
      · have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) = Sum.inl ⟨H.map.α x, hα⟩ := by
          change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
        rw [hstep]
        exact H.match_α_letter x
    | inr y =>
      rcases y with ⟨y, hy⟩
      dsimp only
      by_cases hα : C.map.src (C.map.α y) = C.outer
      · let i : Fin r := ⟨r - 1 - (C.findOuter (C.map.α y) hα).1, by omega⟩
        have hstep : (glueHoleMap bd hw C).α (Sum.inr ⟨y, hy⟩) =
            Sum.inl ⟨H.map.α (bd.b i), bd.b_no_internal i⟩ := by
          change glueHoleα bd hw C (Sum.inr ⟨y, hy⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]; rfl
        rw [hstep]
        have hci : cRev i = C.map.α y := by
          have h1 := C.outerDarts_findOuter _ hα
          dsimp only [cRev, i]
          have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hα).1), by omega⟩ : Fin w.length) =
              C.findOuter _ hα := by apply Fin.ext; dsimp only; omega
          rw [hidx, h1]
        dsimp only [cRev] at hci
        change H.letter (H.map.α (bd.b i)) = invLetter (C.letter y)
        rw [← hlet i, hci, C.match_α_letter]
      · have hstep : (glueHoleMap bd hw C).α (Sum.inr ⟨y, hy⟩) = Sum.inr ⟨C.map.α y, hα⟩ := by
          change glueHoleα bd hw C (Sum.inr ⟨y, hy⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
        rw [hstep]
        exact C.match_α_letter y
  match_α_g z := by
    let cRev : Fin r → C.map.D := fun i => C.outerDarts ⟨r - 1 - i.1, by omega⟩
    cases z with
    | inl x =>
      rcases x with ⟨x, hx⟩
      dsimp only
      by_cases hα : H.map.src (H.map.α x) = B
      · let i := bd.find (H.map.α x) hα
        have hbi : bd.b i = H.map.α x := bd.b_find (H.map.α x) hα
        have hx_eq : x = H.map.α (bd.b i) := by rw [hbi, H.map.α_invol]
        by_cases hy : C.map.src (C.map.α (cRev i)) = C.outer
        · let j : Fin r := ⟨r - 1 - (C.findOuter (C.map.α (cRev i)) hy).1, by omega⟩
          have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) =
              Sum.inl ⟨H.map.α (bd.b j), bd.b_no_internal j⟩ := by
            change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
            simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
            have hy' : C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
            simp only [hy', ↓reduceDIte]; rfl
          rw [hstep]
          have hcj : cRev j = C.map.α (cRev i) := by
            have h1 := C.outerDarts_findOuter _ hy
            dsimp only [cRev, j]
            have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hy).1), by omega⟩ : Fin w.length) =
                C.findOuter _ hy := by apply Fin.ext; dsimp only; omega
            rw [hidx, h1]
          dsimp only [cRev] at hcj
          change H.g (H.map.α (bd.b j)) = H.g x * evalLetter Γ (H.letter x)
          rw [← hg j, hcj, C.match_α_g, ← mul_assoc, hg i, hlet i, ← hx_eq]
        · have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) =
              Sum.inr ⟨C.map.α (cRev i), hy⟩ := by
            change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
            simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
            have hy' : ¬ C.map.src (C.map.α (C.outerDarts ⟨r - 1 - (bd.find (H.map.α x) hα).1, by omega⟩)) = C.outer := hy
            simp only [hy', ↓reduceDIte]; rfl
          rw [hstep]
          change h₀ * C.g (C.map.α (cRev i)) = H.g x * evalLetter Γ (H.letter x)
          rw [C.match_α_g, ← mul_assoc, hg i, hlet i, ← hx_eq]
      · have hstep : (glueHoleMap bd hw C).α (Sum.inl ⟨x, hx⟩) = Sum.inl ⟨H.map.α x, hα⟩ := by
          change glueHoleα bd hw C (Sum.inl ⟨x, hx⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
        rw [hstep]
        exact H.match_α_g x
    | inr y =>
      rcases y with ⟨y, hy⟩
      dsimp only
      by_cases hα : C.map.src (C.map.α y) = C.outer
      · let i : Fin r := ⟨r - 1 - (C.findOuter (C.map.α y) hα).1, by omega⟩
        have hstep : (glueHoleMap bd hw C).α (Sum.inr ⟨y, hy⟩) =
            Sum.inl ⟨H.map.α (bd.b i), bd.b_no_internal i⟩ := by
          change glueHoleα bd hw C (Sum.inr ⟨y, hy⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]; rfl
        rw [hstep]
        have hci : cRev i = C.map.α y := by
          have h1 := C.outerDarts_findOuter _ hα
          dsimp only [cRev, i]
          have hidx : (⟨r - 1 - (r - 1 - (C.findOuter _ hα).1), by omega⟩ : Fin w.length) =
              C.findOuter _ hα := by apply Fin.ext; dsimp only; omega
          rw [hidx, h1]
        dsimp only [cRev] at hci
        change H.g (H.map.α (bd.b i)) = h₀ * C.g y * evalLetter Γ (C.letter y)
        rw [← hg i, hci, C.match_α_g, mul_assoc]
      · have hstep : (glueHoleMap bd hw C).α (Sum.inr ⟨y, hy⟩) = Sum.inr ⟨C.map.α y, hα⟩ := by
          change glueHoleα bd hw C (Sum.inr ⟨y, hy⟩) = _
          simp only [glueHoleα, Equiv.coe_fn_mk, hα, ↓reduceDIte]
        rw [hstep]
        change h₀ * C.g (C.map.α y) = h₀ * C.g y * evalLetter Γ (C.letter y)
        rw [C.match_α_g, mul_assoc]

lemma glueHole_innerChain {Γ : LabeledGraph S V} (H : HoledConeMap Γ)
    {B : H.map.V} {r : ℕ} (bd : BoundaryDisk H B r)
    {w : List (SignedLetter S)} (hw : w.length = r) (C : CappedPicture Γ w)
    (h₀ : ConeGroup Γ)
    (hlet : ∀ i : Fin r, C.letter (C.outerDarts ⟨r - 1 - i.1, by omega⟩) = H.letter (H.map.α (bd.b i)))
    (hg : ∀ i : Fin r, h₀ * C.g (C.outerDarts ⟨r - 1 - i.1, by omega⟩) = H.g (H.map.α (bd.b i))) :
    (glueHole H bd hw C h₀ hlet hg).innerChain =
      H.innerChain + shiftChain2 Γ h₀ C.innerChain := by
  let H' := glueHole H bd hw C h₀ hlet hg
  have hmem_holes : ∀ (x : { x : H.map.D // H.map.src x ≠ B }),
      (H'.map.src (Sum.inl x) ∉ H'.holes) ↔ H.map.src x.1 ∉ H.holes := by
    intro x
    constructor
    · intro h hmem
      exact h (mem_attach_image_iff.mpr ⟨H.map.src x.1, Finset.mem_erase.mpr ⟨x.2, hmem⟩, rfl⟩)
    · intro h hmem
      rcases mem_attach_image_iff.mp hmem with ⟨v, hv, hEq⟩
      have hvu : v = H.map.src x.1 := congrArg Subtype.val (Sum.inl.inj hEq)
      rw [← hvu] at h
      exact h (Finset.mem_erase.mp hv).2
  have hinr_not_holes : ∀ (y : { y : C.map.D // C.map.src y ≠ C.outer }),
      H'.map.src (Sum.inr y) ∉ H'.holes := by
    intro y hy
    rcases mem_attach_image_iff.mp hy with ⟨_, _, hEq⟩
    exact Sum.inl_ne_inr hEq
  let e : { z : H'.map.D // H'.map.src z ∉ H'.holes } ≃
      { x : H.map.D // H.map.src x ∉ H.holes } ⊕ { y : C.map.D // C.map.src y ≠ C.outer } :=
    { toFun := fun z =>
        match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x.1, (hmem_holes x).mp hx⟩
        | ⟨Sum.inr y, _⟩ => Sum.inr y
      invFun := fun s =>
        match s with
        | Sum.inl ⟨x, hx⟩ =>
          ⟨Sum.inl ⟨x, fun h => hx (h ▸ bd.hB)⟩, (hmem_holes ⟨x, fun h => hx (h ▸ bd.hB)⟩).mpr hx⟩
        | Sum.inr y => ⟨Sum.inr y, hinr_not_holes y⟩
      left_inv := fun z => by
        rcases z with ⟨z, hz⟩
        cases z <;> rfl
      right_inv := fun s => by
        cases s with
        | inl x => rfl
        | inr y => rfl }
  unfold HoledConeMap.innerChain CappedPicture.innerChain
  let fsum : ({ x : H.map.D // H.map.src x ∉ H.holes } ⊕ { y : C.map.D // C.map.src y ≠ C.outer }) → Chain2 Γ :=
    fun s => match s with
      | Sum.inl x => triChain Γ (H.g x.1) (H.edge x.1 x.2)
      | Sum.inr y => shiftChain2 Γ h₀ (triChain Γ (C.g y.1) (C.edge y.1 y.2))
  have h1 : (∑ z : { z : H'.map.D // H'.map.src z ∉ H'.holes }, triChain Γ (H'.g z.1) (H'.edge z.1 z.2)) =
      ∑ s, fsum s := by
    refine Fintype.sum_equiv e _ fsum (fun z => ?_)
    rcases z with ⟨z, hz⟩
    cases z with
    | inl x => rfl
    | inr y =>
      change triChain Γ (h₀ * C.g y.1) (C.edge y.1 y.2) =
        shiftChain2 Γ h₀ (triChain Γ (C.g y.1) (C.edge y.1 y.2))
      rw [shiftChain2_triChain]
  rw [h1, Fintype.sum_sum_type, map_sum]

end GlueHole

section GenusReductionTheorem

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Single genus-reduction step: cuts a dual simple cycle in a connected `ConeDartMap` of
    positive defect and glues in a matching `CappedPicture` and its mirror. -/
lemma genus_reduce_step {Γ : LabeledGraph S V} (P : ConeDartMap Γ)
    (hconn : P.map.numComponents = 1) (hdef : 0 < dmDefect P.map) :
    ∃ P' : ConeDartMap Γ,
      P'.map.numComponents = 1 ∧
      dmDefect P'.map = dmDefect P.map - 2 ∧
      P'.chain = P.chain := by
  rcases exists_dual_simple_cycle P.map hconn hdef with
    ⟨T, r, hr, d, _, hT_conn, hd_notT, hc_notT, hd_inj, hd_neα, hface_step, hface_inj⟩
  -- Build word `w` along the dual cycle and show `evalWord Γ w = 1`
  let w : List (SignedLetter S) := List.ofFn (fun i : Fin r => (P.edge (d i)).letter)
  have hw_len : w.length = r := List.length_ofFn
  have hg_prefix : ∀ k (hk : k ≤ r),
      P.g (d ⟨0, by omega⟩) * evalWord Γ (w.take k) =
        if hlt : k < r then P.g (d ⟨k, hlt⟩) else P.g (d ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : 0 < r := by omega
      simp [h0]
    | succ k ih =>
      intro hk
      have hk_lt : k < r := by omega
      have htake : w.take (k + 1) = w.take k ++ [(P.edge (d ⟨k, hk_lt⟩)).letter] := by
        rw [List.take_succ_eq_append_getElem (by rw [hw_len]; exact hk_lt)]
        simp [w]
      rw [htake, evalWord_append, evalWord_singleton, ← mul_assoc, ih (by omega)]
      simp only [hk_lt, ↓reduceDIte]
      rw [← P.g_α (d ⟨k, hk_lt⟩), P.g_sameFace (hface_step ⟨k, hk_lt⟩)]
      by_cases hlt1 : k + 1 < r
      · simp only [hlt1, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt hlt1
      · simp only [hlt1, ↓reduceDIte]
        have heq : k + 1 = r := by omega
        congr 2; apply Fin.ext; dsimp only; rw [heq, Nat.mod_self]
  have hw_eval : evalWord Γ w = 1 := by
    have h := hg_prefix r (le_refl r)
    rw [List.take_of_length_le (le_of_eq hw_len)] at h
    simp only [lt_self_iff_false, ↓reduceDIte] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  rcases van_kampen_capped Γ w hw_eval with ⟨D⟩
  let Dmir := cappedMirror D
  have hmir_len : (invWord w).length = r := by simp [invWord, hw_len]
  -- Cut along the dual cycle
  let H0 := cutDualHoled P r hr d hd_inj hd_neα hface_step
  have hH0_conn : H0.map.numComponents = 1 :=
    cutDualMap_conn P.map T hT_conn r hr d hd_notT hc_notT hd_inj hd_neα
  have hH0_def : dmDefect H0.map = dmDefect P.map - 2 :=
    cutDualMap_defect P.map hconn hdef T hT_conn r hr d hd_notT hc_notT hd_inj hd_neα hface_step hface_inj
  have hH0_orbits :=
    (cutDualMap_faces_and_orbits P.map r hr d hd_inj hd_neα hface_step hface_inj).2
  have hH0_chain : H0.innerChain = P.chain :=
    cutDualHoled_innerChain P r hr d hd_inj hd_neα hface_step
  have hH0_del_both :=
    cutDualMap_sameCompAfterDelete P.map T hT_conn r hr d hd_notT hc_notT hd_inj hd_neα
  -- Boundary disk `B_+ = Sum.inr false` (reversed indexing puts `σ` in increasing order)
  let bdPos : BoundaryDisk H0 (Sum.inr false) r :=
    { hr := hr
      hB := Finset.mem_insert.mpr (Or.inl rfl)
      b := fun i => Sum.inr (false, ⟨r - 1 - i.1, by omega⟩)
      b_src := fun _ => rfl
      b_inj := fun i j h => by
        have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2
        dsimp only at h1; apply Fin.ext; omega
      b_surj := fun z hz => by
        cases z with
        | inl _ => cases hz
        | inr p =>
          rcases p with ⟨b, j⟩
          have hb : b = false := Sum.inr.inj hz
          subst hb
          refine ⟨⟨r - 1 - j.1, by omega⟩, ?_⟩
          congr 2; apply Fin.ext; dsimp only; omega
      b_σ := fun i => by
        change Sum.inr (false, (finSuccPerm r (by omega))⁻¹ ⟨r - 1 - i.1, by omega⟩) =
          Sum.inr (false, ⟨r - 1 - (i.1 + 1) % r, by omega⟩)
        congr 2; apply Fin.ext
        change (r - 1 - i.1 + r - 1) % r = r - 1 - (i.1 + 1) % r
        by_cases hlt : i.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt]
          have h1 : r - 1 - i.1 + r - 1 = (r - 1 - (i.1 + 1)) + r := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have heq : i.1 + 1 = r := by omega
          rw [heq, Nat.mod_self, Nat.sub_zero]
          have h1 : r - 1 - i.1 = 0 := by omega
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
      b_no_internal := fun _ h => by cases h
      b_distinct_faces := fun i j h => by
        have h1 := congrArg Fin.val (Prod.mk.inj (hH0_orbits _ _ h)).2
        dsimp only at h1; apply Fin.ext; omega }
  have hH0_del_pos : ∀ u v : H0.map.V, u ≠ Sum.inr false → v ≠ Sum.inr false →
      H0.map.SameCompAfterDelete {Sum.inr false} u v := by
    have hnot_sing : ∀ w : H0.map.V, w ≠ Sum.inr false → w ∉ ({Sum.inr false} : Finset H0.map.V) :=
      fun w hw hmem => hw (Finset.mem_singleton.mp hmem)
    have hto_inl : ∀ u : H0.map.V, u ≠ Sum.inr false →
        ∃ x : P.map.V, H0.map.SameCompAfterDelete {Sum.inr false} u (Sum.inl x) := by
      intro u hu
      cases u with
      | inl x =>
        exact ⟨x, hnot_sing _ (fun h => by cases h), hnot_sing _ (fun h => by cases h),
          Relation.ReflTransGen.refl⟩
      | inr b =>
        cases b
        · exact (hu rfl).elim
        · refine ⟨P.map.src (P.map.α (d ⟨0, by omega⟩)),
            hnot_sing _ (fun h => by cases h), hnot_sing _ (fun h => by cases h),
            Relation.ReflTransGen.single
              ⟨hnot_sing _ (fun h => by cases h), hnot_sing _ (fun h => by cases h),
                ⟨Sum.inr (true, ⟨0, by omega⟩), rfl, rfl⟩⟩⟩
    intro u v hu hv
    rcases hto_inl u hu with ⟨x, hux⟩
    rcases hto_inl v hv with ⟨y, hvy⟩
    have hxy : Relation.ReflTransGen (H0.map.AdjAvoid {Sum.inr false}) (Sum.inl x) (Sum.inl y) :=
      Relation.ReflTransGen.mono
        (fun a b h => ⟨fun h1 => h.1 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))),
          fun h2 => h.2.1 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h2))), h.2.2⟩)
        _ _ (hH0_del_both x y).2.2
    have hsymm : ∀ a b, Relation.ReflTransGen (H0.map.AdjAvoid {Sum.inr false}) a b →
        Relation.ReflTransGen (H0.map.AdjAvoid {Sum.inr false}) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, dmAdjSymm H0.map hstep.2.2⟩) ih
    exact ⟨hnot_sing u hu, hnot_sing v hv,
      Relation.ReflTransGen.trans hux.2.2 (Relation.ReflTransGen.trans hxy (hsymm _ _ hvy.2.2))⟩
  let h₀ : ConeGroup Γ := P.g (d ⟨0, by omega⟩)
  have hletPos : ∀ i : Fin r,
      D.letter (D.outerDarts ⟨r - 1 - i.1, by omega⟩) = H0.letter (H0.map.α (bdPos.b i)) := by
    intro i
    rw [D.outer_letter]
    change w[r - 1 - i.1]'(by omega) = (P.edge (d ⟨r - 1 - i.1, by omega⟩)).letter
    simp [w]
  have hgPos : ∀ i : Fin r,
      h₀ * D.g (D.outerDarts ⟨r - 1 - i.1, by omega⟩) = H0.g (H0.map.α (bdPos.b i)) := by
    intro i
    rw [D.g_outer_eq]
    have h := hg_prefix (r - 1 - i.1) (by omega)
    have hlt : r - 1 - i.1 < r := by omega
    simp only [hlt, ↓reduceDIte] at h
    exact h
  -- First gluing: cap `B_+` with `(D, h₀)`
  let H1 := glueHole H0 bdPos hw_len D h₀ hletPos hgPos
  have hH1_conn : H1.map.numComponents = 1 := glueHoleMap_conn bdPos hw_len D hH0_del_pos
  have hH1_def : dmDefect H1.map = dmDefect P.map - 2 := by
    change dmDefect (glueHoleMap bdPos hw_len D) = dmDefect P.map - 2
    rw [glueHoleMap_defect hH0_conn bdPos hH0_del_pos hw_len D, hH0_def]
  have hH1_chain : H1.innerChain = P.chain + shiftChain2 Γ h₀ D.innerChain := by
    rw [glueHole_innerChain H0 bdPos hw_len D h₀ hletPos hgPos, hH0_chain]
  have hH1_out := (glueHoleMap_faces_and_outside bdPos hw_len D).2
  -- Second boundary disk `B_- = Sum.inl ⟨Sum.inr true, _⟩` survives intact in `H1`
  have htrue_ne_false : (Sum.inr true : H0.map.V) ≠ Sum.inr false := fun h => by cases h
  let Bneg : H1.map.V := Sum.inl ⟨Sum.inr true, htrue_ne_false⟩
  let bdNeg : BoundaryDisk H1 Bneg r :=
    { hr := hr
      hB := mem_attach_image_iff.mpr ⟨Sum.inr true, Finset.mem_erase.mpr
        ⟨htrue_ne_false, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩, rfl⟩
      b := fun i => Sum.inl ⟨Sum.inr (true, i), htrue_ne_false⟩
      b_src := fun _ => rfl
      b_inj := fun i j h => (Prod.mk.inj (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj h)))).2
      b_surj := fun z hz => by
        cases z with
        | inr _ => exact (Sum.inr_ne_inl hz).elim
        | inl x =>
          rcases x with ⟨x, hx⟩
          cases x with
          | inl _ => cases (congrArg Subtype.val (Sum.inl.inj hz))
          | inr p =>
            rcases p with ⟨b, i⟩
            have hb : b = true := Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj hz))
            subst hb
            exact ⟨i, rfl⟩
      b_σ := fun i => rfl
      b_no_internal := fun i h => by
        have hα_not : H0.map.src (H0.map.α (Sum.inr (true, i))) ≠ Sum.inr false :=
          fun h' => by cases h'
        change H1.map.src (glueHoleα bdPos hw_len D (Sum.inl ⟨Sum.inr (true, i), htrue_ne_false⟩)) = Bneg at h
        simp only [glueHoleα, Equiv.coe_fn_mk, hα_not, ↓reduceDIte] at h
        cases (congrArg Subtype.val (Sum.inl.inj h))
      b_distinct_faces := fun i j h => by
        have hnot_pos : ∀ k : Fin r, ¬ SameOrbit H0.map.φ (Sum.inr (true, i)) (bdPos.b k) :=
          fun k hk => by have := hH0_orbits _ _ hk; cases this
        have h0 := (hH1_out ⟨Sum.inr (true, i), htrue_ne_false⟩
          ⟨Sum.inr (true, j), htrue_ne_false⟩ hnot_pos).mp h
        exact (Prod.mk.inj (hH0_orbits _ _ h0)).2 }
  have hH1_del_neg : ∀ u v : H1.map.V, u ≠ Bneg → v ≠ Bneg →
      H1.map.SameCompAfterDelete {Bneg} u v := by
    have hdel := glueHoleMap_sameCompAfterDelete bdPos hw_len D
      ({Sum.inr false, Sum.inr true} : Finset H0.map.V)
      (Finset.mem_insert.mpr (Or.inl rfl))
      (fun i hmem => by
        change (Sum.inl (P.map.src (d ⟨r - 1 - i.1, by omega⟩)) : P.map.V ⊕ Bool) ∈
          ({Sum.inr false, Sum.inr true} : Finset (P.map.V ⊕ Bool)) at hmem
        simp at hmem)
      (fun u v hu hv => by
        cases u with
        | inr b =>
          cases b
          · exact (hu (Finset.mem_insert.mpr (Or.inl rfl))).elim
          · exact (hu (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))).elim
        | inl x =>
          cases v with
          | inr b =>
            cases b
            · exact (hv (Finset.mem_insert.mpr (Or.inl rfl))).elim
            · exact (hv (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))).elim
          | inl y => exact hH0_del_both x y)
    have hSg_eq : (({Sum.inr false, Sum.inr true} : Finset H0.map.V).erase (Sum.inr false)).attach.image
        (fun v => (Sum.inl ⟨v.1, (Finset.mem_erase.mp v.2).1⟩ : H1.map.V)) = {Bneg} := by
      ext z
      constructor
      · intro hz
        rcases mem_attach_image_iff.mp hz with ⟨v, hv, rfl⟩
        have hv1 := (Finset.mem_erase.mp hv).1
        have hv2 := (Finset.mem_erase.mp hv).2
        rcases Finset.mem_insert.mp hv2 with h | h
        · exact (hv1 h).elim
        · have ht : v = Sum.inr true := Finset.mem_singleton.mp h
          subst ht; exact Finset.mem_singleton_self _
      · intro hz
        have hzb : z = Bneg := Finset.mem_singleton.mp hz
        subst hzb
        exact mem_attach_image_iff.mpr ⟨Sum.inr true, Finset.mem_erase.mpr
          ⟨htrue_ne_false, Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩, rfl⟩
    intro u v hu hv
    have hu' : u ∉ (({Sum.inr false, Sum.inr true} : Finset H0.map.V).erase (Sum.inr false)).attach.image
        (fun w => (Sum.inl ⟨w.1, (Finset.mem_erase.mp w.2).1⟩ : H1.map.V)) := fun h =>
      hu (Finset.mem_singleton.mp (Eq.mp (congrArg (u ∈ ·) hSg_eq) h))
    have hv' : v ∉ (({Sum.inr false, Sum.inr true} : Finset H0.map.V).erase (Sum.inr false)).attach.image
        (fun w => (Sum.inl ⟨w.1, (Finset.mem_erase.mp w.2).1⟩ : H1.map.V)) := fun h =>
      hv (Finset.mem_singleton.mp (Eq.mp (congrArg (v ∈ ·) hSg_eq) h))
    have h := hdel u v hu' hv'
    exact Eq.mp (congrArg (fun S => H1.map.SameCompAfterDelete S u v) hSg_eq) h
  have hα_neg : ∀ i : Fin r, H1.map.α (bdNeg.b i) =
      Sum.inl ⟨Sum.inl (P.map.α (d i)), fun h => by cases h⟩ := by
    intro i
    change glueHoleα bdPos hw_len D (Sum.inl ⟨Sum.inr (true, i), htrue_ne_false⟩) = _
    have hα_not : H0.map.src (H0.map.α (Sum.inr (true, i))) ≠ Sum.inr false :=
      fun h => by cases h
    simp only [glueHoleα, Equiv.coe_fn_mk, hα_not, ↓reduceDIte]
    rfl
  have hletNeg : ∀ i : Fin r,
      Dmir.letter (Dmir.outerDarts ⟨r - 1 - i.1, by rw [hmir_len]; omega⟩) = H1.letter (H1.map.α (bdNeg.b i)) := by
    intro i
    rw [hα_neg i]
    change invLetter (D.letter (D.outerDarts ⟨w.length - 1 - (r - 1 - i.1), by omega⟩)) =
      (P.edge (P.map.α (d i))).letter
    rw [D.outer_letter, P.match_α]
    have hidx : (⟨w.length - 1 - (r - 1 - i.1), by omega⟩ : Fin w.length) = ⟨i.1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    have hval : w[w.length - 1 - (r - 1 - i.1)]'(by omega) = w[i.1]'(by omega) := by
      congr 1; omega
    rw [hval]; simp [w]
  have hgNeg : ∀ i : Fin r,
      h₀ * Dmir.g (Dmir.outerDarts ⟨r - 1 - i.1, by rw [hmir_len]; omega⟩) = H1.g (H1.map.α (bdNeg.b i)) := by
    intro i
    rw [hα_neg i]
    change h₀ * (D.g (D.outerDarts ⟨w.length - 1 - (r - 1 - i.1), by omega⟩) *
        evalLetter Γ (D.letter (D.outerDarts ⟨w.length - 1 - (r - 1 - i.1), by omega⟩))) =
      P.g (P.map.α (d i))
    have hidx : (⟨w.length - 1 - (r - 1 - i.1), by omega⟩ : Fin w.length) = ⟨i.1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hidx, D.g_outer_eq, D.outer_letter, ← mul_assoc]
    have h := hg_prefix i.1 (by omega)
    simp only [i.2, ↓reduceDIte] at h
    rw [h, P.g_α]
    simp [w]
  -- Second gluing: cap `B_-` with `(cappedMirror D, h₀)`
  let H2 := glueHole H1 bdNeg hmir_len Dmir h₀ hletNeg hgNeg
  have hH2_conn : H2.map.numComponents = 1 := glueHoleMap_conn bdNeg hmir_len Dmir hH1_del_neg
  have hH2_def : dmDefect H2.map = dmDefect P.map - 2 := by
    change dmDefect (glueHoleMap bdNeg hmir_len Dmir) = dmDefect P.map - 2
    rw [glueHoleMap_defect hH1_conn bdNeg hH1_del_neg hmir_len Dmir, hH1_def]
  have hH2_holes : H2.holes = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases mem_attach_image_iff.mp hz with ⟨v, hv, _⟩
    have hv_ne : v ≠ Bneg := (Finset.mem_erase.mp hv).1
    have hv_in : v ∈ H1.holes := (Finset.mem_erase.mp hv).2
    rcases mem_attach_image_iff.mp hv_in with ⟨u, hu, rfl⟩
    have hu_ne : u ≠ Sum.inr false := (Finset.mem_erase.mp hu).1
    have hu_in : u ∈ ({Sum.inr false, Sum.inr true} : Finset H0.map.V) := (Finset.mem_erase.mp hu).2
    rcases Finset.mem_insert.mp hu_in with h | h
    · exact hu_ne h
    · have ht : u = Sum.inr true := Finset.mem_singleton.mp h
      subst ht; exact hv_ne rfl
  have hH2_chain : H2.innerChain = P.chain := by
    rw [glueHole_innerChain H1 bdNeg hmir_len Dmir h₀ hletNeg hgNeg, hH1_chain,
      cappedMirror_innerChain D, map_neg, add_assoc, add_neg_cancel, add_zero]
  refine ⟨H2.toConeDartMap hH2_holes, hH2_conn, hH2_def, ?_⟩
  rw [H2.toConeDartMap_chain hH2_holes, hH2_chain]

/-- Genus reduction theorem: any connected `ConeDartMap Γ` can be reduced to a
    planar connected `ConeDartMap Γ` with the same 2-chain. -/
theorem genus_reduce {Γ : LabeledGraph S V} (P : ConeDartMap Γ)
    (hconn : P.map.numComponents = 1) :
    ∃ P' : ConeDartMap Γ, P'.map.IsPlanar ∧ P'.map.numComponents = 1 ∧ P'.chain = P.chain := by
  suffices h : ∀ n : ℕ, ∀ Q : ConeDartMap Γ,
      Q.map.numComponents = 1 → dmDefect Q.map = (n : ℤ) →
      ∃ Q' : ConeDartMap Γ, Q'.map.IsPlanar ∧ Q'.map.numComponents = 1 ∧ Q'.chain = Q.chain by
    have hnonneg : 0 ≤ dmDefect P.map := (dartMap_defect_nonneg_and_even P.map).1
    exact h (dmDefect P.map).toNat P hconn (Int.toNat_of_nonneg hnonneg).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQconn hQdef
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨Q, (dmIsPlanarIffDefectZero Q.map).mpr hQdef, hQconn, rfl⟩
    · have hdef_pos : 0 < dmDefect Q.map := by omega
      rcases (dartMap_defect_nonneg_and_even Q.map).2 with ⟨k, hk⟩
      have hn2 : 2 ≤ n := by omega
      rcases genus_reduce_step Q hQconn hdef_pos with ⟨Q₁, hQ₁conn, hQ₁def, hQ₁chain⟩
      rcases ih (n - 2) (by omega) Q₁ hQ₁conn (by omega) with ⟨Q', hP', hC', hCh'⟩
      exact ⟨Q', hP', hC', hCh'.trans hQ₁chain⟩

end GenusReductionTheorem

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
