import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Mathlib.Tactic.Abel

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylGlueFamSetup
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma fam_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv

lemma fam_vl (d : D) : (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.vert d) :=
  CA.disc.addApex_vert_inl CD.fam_hc d

lemma fam_hl (d : D) : (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.head d) :=
  CA.disc.addApex_head_inl CD.fam_hc d

section

variable (hMs : M.IsSimple) (hZ : S.cut.IsSphere)

lemma fam_t (j : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t j = CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) :=
  CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j

lemma fam_ω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl

lemma fam_t_inj {i j : Fin (CD.m' + 1)} (h : (CD.K hMs hZ).t i = (CD.K hMs hZ).t j) : i = j := by
  rw [CD.fam_t hMs hZ, CD.fam_t hMs hZ] at h
  exact neg_injective (CD.hcv (CA.disc.apexIncl_injective CD.fam_hc h))

 
lemma fam_apexIncl_eq_t_iff (x : CA.disc.Vertex) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j ↔ x = CA.disc.vert (CD.c (-j)) := by
  rw [CD.fam_t hMs hZ]
  exact (CA.disc.apexIncl_injective CD.fam_hc).eq_iff

 
lemma fam_inl {F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))}
    (hF : (CD.K hMs hZ).IsLinkage CD.pairing F) {x : D ⊕ (Fin (CD.m' + 1) × Bool)} (hx : x ∈ F) :
    ∃ d, x = Sum.inl d := by
  rcases x with d | ⟨i, _ | _⟩
  · exact ⟨d, rfl⟩
  · exact absurd (CA.disc.addApex_head_inr_false i) (hF.avoid _ (hF.α_mem _ hx))
  · exact absurd (CA.disc.addApex_vert_inr_true i) (hF.avoid _ hx)

 
lemma fam_not_t {d : D} (hd : ¬ CA.Split d) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c (CA.disc.vert d) ≠ (CD.K hMs hZ).t j := by
  intro h
  rw [CD.fam_apexIncl_eq_t_iff hMs hZ] at h
  exact hd ((CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split (-j)))

lemma fam_ne_ω (x : CA.disc.Vertex) : CA.disc.apexIncl CD.c x ≠ (CD.K hMs hZ).ω := by
  rw [CD.fam_ω hMs hZ]
  exact CA.disc.apexIncl_ne_apexVertex CD.fam_hc x

 

structure FamOrient (F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) : Prop where
  sub : O ⊆ F
  α_iff : ∀ d ∈ F, d ∈ O ↔ (CA.disc.addApex CD.m' CD.c).α d ∉ O
  inner : ∀ v, v ≠ (CD.K hMs hZ).ω → (∀ j, v ≠ (CD.K hMs hZ).t j) →
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = v).card = 1 ∧
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = v).card = 1
  term_out : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j).card =
      if j.val < CD.Kk then 1 else 0
  term_in : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j).card =
      if CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 then 1 else 0

end

end CylDisc

end GNW.CMap
end Source_TorusCylGlueFamSetup

section Source_TorusCylGluePot
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 
private lemma sum_comp_eq_card_smul {V : Type*} [Fintype V] [DecidableEq V] (X : Finset D)
    (g : D → V) (P : V → ℤ × ℤ) :
    ∑ d ∈ X, P (g d) = ∑ x, ((X.filter fun d => g d = x).card : ℤ) • P x := by
  rw [← Finset.sum_fiberwise' X g P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, natCast_zsmul]

 
private lemma card_filter_eq_ite {β : Type*} [DecidableEq β] {X : Finset D} (g : D → β) (x : β)
    {e : D} (he : e ∈ X) (hu : ∀ d ∈ X, g d = x → d = e) :
    (X.filter fun d => g d = x).card = if g e = x then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hgd⟩
      exact hu d hd hgd
    · rintro rfl
      exact ⟨he, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hgd
    rw [hu d hd hgd] at hgd
    exact h hgd

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

include CD in
 
theorem exists_potential (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    ∃ P : CA.disc.Vertex → ℤ × ℤ, ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d) := by
  have hsph := CA.disc_isSphere hZ
  
  have htot : ∑ d, τ.ω d = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.face τ.ω]
    exact Finset.sum_eq_zero fun F _ => τ.ω_face F
  
  have hne : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := CA.disc.face_surjective F
    have hfil : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hFB w
    rw [hfil]
    exact τ.ω_face (M.face z)
  have hF : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      calc ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CD.B), τ.ω d
          = ∑ F, ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d :=
            (Finset.sum_eq_single CD.B (fun F _ hF => hne F hF)
              (fun h => absurd (Finset.mem_univ _) h)).symm
        _ = ∑ d, τ.ω d := Finset.sum_fiberwise _ _ _
        _ = 0 := htot
    · exact hne F hFB
  exact hsph.exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hF

include CD in
 
theorem cls_eq_of_locPos {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) {X Y : Finset D}
    (hX : M.IsFamily X) (hY : M.IsFamily Y) (hXp : CA.LocPos X) (hYp : CA.LocPos Y)
    (hXs : ∀ d, CA.Split d → ∃ e ∈ X, M.vert e = M.vert d)
    (hYs : ∀ d, CA.Split d → ∃ e ∈ Y, M.vert e = M.vert d) : τ.cls X = τ.cls Y := by
  
  have hcls : ∀ Z : Finset D, τ.cls Z = ∑ x, (((Z.filter fun d => CA.disc.head d = x).card : ℤ) -
      (Z.filter fun d => CA.disc.vert d = x).card) • P x := by
    intro Z
    unfold TorusCoords.cls
    rw [Finset.sum_congr rfl fun d _ => hP d, Finset.sum_sub_distrib,
      sum_comp_eq_card_smul Z CA.disc.head P, sum_comp_eq_card_smul Z CA.disc.vert P,
      ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [hcls X, hcls Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨d0, rfl⟩ := CA.disc.vert_surjective x
  by_cases hs : CA.Split d0
  · 
    obtain ⟨e, he, hev⟩ := hXs d0 hs
    obtain ⟨e', he', he'v⟩ := hYs d0 hs
    have hes : CA.Split e := (CA.split_iff_of_vert_eq hev).2 hs
    have he's : CA.Split e' := (CA.split_iff_of_vert_eq he'v).2 hs
    have hee' : CA.disc.vert e = CA.disc.vert e' :=
      CD.high_eq hes (hXp.1 e he hes) (hYp.1 e' he' he's) (hev.trans he'v.symm)
    obtain ⟨f, hf, hfv⟩ := (hX.exists_head_iff (M.vert d0)).2 ⟨e, he, hev⟩
    obtain ⟨f', hf', hf'v⟩ := (hY.exists_head_iff (M.vert d0)).2 ⟨e', he', he'v⟩
    have hfv' : M.vert (M.α f) = M.vert d0 := hfv
    have hf'v' : M.vert (M.α f') = M.vert d0 := hf'v
    have hfs : CA.Split (M.α f) := (CA.split_iff_of_vert_eq hfv').2 hs
    have hf's : CA.Split (M.α f') := (CA.split_iff_of_vert_eq hf'v').2 hs
    have hff' : CA.disc.head f = CA.disc.head f' :=
      CD.low_eq hfs (hXp.2 f hf hfs) (hYp.2 f' hf' hf's) (hfv'.trans hf'v'.symm)
    have cX1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he
      (fun d hd hgd => hX.out_unique hd he ((CA.vert_eq_of_disc_vert_eq hgd).trans hev.symm))
    have cY1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he'
      (fun d hd hgd => hY.out_unique hd he' ((CA.vert_eq_of_disc_vert_eq hgd).trans he'v.symm))
    have cX2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf
      (fun d hd hgd => hX.in_unique hd hf
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hfv.symm))
    have cY2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf'
      (fun d hd hgd => hY.in_unique hd hf'
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hf'v.symm))
    rw [cX1, cY1, cX2, cY2, hee', hff']
  · 
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 := fun d =>
      ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hs h.symm).symm⟩
    have hbal : ∀ Z : Finset D, M.IsFamily Z →
        ((Z.filter fun d => CA.disc.head d = CA.disc.vert d0).card : ℤ) -
          (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0).card = 0 := by
      intro Z hZ
      have h1 : (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0) =
          Z.filter fun d => M.vert d = M.vert d0 := Finset.filter_congr fun d _ => hiff d
      have h2 : (Z.filter fun d => CA.disc.head d = CA.disc.vert d0) =
          Z.filter fun d => M.head d = M.vert d0 := Finset.filter_congr fun d _ => hiff (M.α d)
      rw [h1, h2, hZ.in_eq_out, sub_self]
    rw [hbal X hX, hbal Y hY]

end CylDisc

end GNW.CMap
end Source_TorusCylGluePot

section Source_TorusCylGlueDeltaArc
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylArc

variable (CA : CylArc S)

 
lemma innerFace_not_mem (hS : S.IsSimple) (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) : ∀ j, M.face x ≠ S.face j := by
  intro j hj
  have hne := CA.simple.2.2.1 i
  have hholes := CA.holes
  simp only [VFCurve.hIn, VFCurve.hOut] at hholes
  rcases VFCurve.cut_face_of_mem hS hj with h | h <;> rw [hx] at h <;>
    rcases hholes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.2 (h.trans h2.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.2 (h.trans h2.symm)

 

lemma head_sub_vert_φ {P : CA.disc.Vertex → ℤ × ℤ} (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) :
    P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x)) =
      (if x = M.α (CA.arc.inC i.succ) then CA.delta P i.succ else 0) -
        (if x = M.α (CA.arc.outC i.castSucc) then CA.delta P i.castSucc else 0) := by
  have hne := CA.simple.2.2.1 i
  have hφ : S.cut.φ x = S.cut.σ (M.α x) := rfl
  have hhead : CA.disc.head x = CA.disc.vert (M.α x) := rfl
  by_cases h1 : ∃ k, M.α x = CA.arc.inC k
  · obtain ⟨k, hk⟩ := h1
    have hxk : x = M.α (CA.arc.inC k) := by rw [← hk, M.α_α']
    have hk' : k = i.succ := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exfalso
        rw [hxk] at hx
        exact hne.1 (hx.symm.trans (VFArc.face_α_inC_zero CA.arc))
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_inC_succ CA.arc j).symm.trans hx)]
    subst hk'
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [ite_eq_left hxk, ite_eq_right hx2, sub_zero]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.outC i.succ) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_outC CA.simple i.succ).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    rfl
  by_cases h2 : ∃ k, M.α x = CA.arc.outC k
  · obtain ⟨k, hk⟩ := h2
    have hxk : x = M.α (CA.arc.outC k) := by rw [← hk, M.α_α']
    have hk' : k = i.castSucc := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_outC_castSucc CA.arc j).symm.trans hx)]
      · exfalso
        rw [hxk] at hx
        exact hne.2 (hx.symm.trans (VFArc.face_α_outC_last CA.arc))
    subst hk'
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [ite_eq_right hx1, ite_eq_left hxk]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.inC i.castSucc) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_inC CA.simple i.castSucc).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    unfold delta
    abel
  · push Not at h1 h2
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h; exact h1 i.succ (by rw [h, M.α_α'])
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h; exact h2 i.castSucc (by rw [h, M.α_α'])
    rw [ite_eq_right hx1, ite_eq_right hx2, sub_zero, hhead, hφ,
      ← VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨h1 k, h2 k⟩)]
    change P (CA.disc.vert (M.α x)) - P (CA.disc.vert (CA.disc.σ (M.α x))) = 0
    rw [CMap.vert_σ, sub_self]

 
theorem delta_castSucc_eq_succ (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (i : Fin CA.m) :
    CA.delta P i.castSucc = CA.delta P i.succ := by
  have hd2face : S.cut.face (M.α (CA.arc.outC i.castSucc)) = CA.arc.innerFace i :=
    VFArc.face_α_outC_castSucc CA.arc i
  have hd1face : S.cut.face (M.α (CA.arc.inC i.succ)) = CA.arc.innerFace i :=
    VFArc.face_α_inC_succ CA.arc i
  have hz2 := CA.innerFace_not_mem hS i hd2face
  have hO : ∀ x, x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc)))
      ↔ S.cut.face x = CA.arc.innerFace i := by
    intro x
    rw [Finset.mem_filter, ← hd2face]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).2 h.symm).symm
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).1 h.symm).symm
  have hω := τ.ω_face (M.face (M.α (CA.arc.outC i.castSucc)))
  
  have hb : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert (S.cut.φ x)) =
      ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert x) := by
    refine Finset.sum_nbij' (fun x => S.cut.φ x) (fun x => S.cut.φ.symm x) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [hO] at ha ⊢
      rw [CMap.face_φ]; exact ha
    · intro a ha
      rw [hO] at ha ⊢
      rw [← CMap.face_φ, Equiv.apply_symm_apply]; exact ha
    · intro a _; exact Equiv.symm_apply_apply _ _
    · intro a _; exact Equiv.apply_symm_apply _ _
    · intro a _; rfl
  have hsum : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      (P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x))) = 0 := by
    rw [Finset.sum_sub_distrib, hb, ← Finset.sum_sub_distrib, ← hω]
    exact Finset.sum_congr rfl fun x _ => (hP x).symm
  rw [Finset.sum_congr rfl fun x hx => CA.head_sub_vert_φ (P := P) i ((hO x).1 hx),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left ((hO _).2 hd1face), ite_eq_left ((hO _).2 hd2face)] at hsum
  exact (sub_eq_zero.1 hsum).symm

 
theorem delta_eq (hS : S.IsSimple) {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (k : Fin (CA.m + 1)) :
    CA.delta P k = CA.delta P 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← CA.delta_castSucc_eq_succ hS hP i, ih]

end CylArc

end GNW.CMap
end Source_TorusCylGlueDeltaArc
