import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part053
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part072
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part073
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylGlueFamCyc
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem fam_cycles (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O)
    (hA' : M.IsFamily A') : ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  intro C hC
  by_contra hns
  push Not at hns
  obtain ⟨hCyc, hCA'⟩ := hA'.mem_famCycles hC
  have hCF : M.IsFamily C := hCyc.1
  obtain ⟨e0, he0⟩ := hCyc.2.1
  have he0O : Sum.inl e0 ∈ O := (hA'O e0).1 (hCA' he0)
  obtain ⟨i, hi⟩ := hF.noCycle _ (hO.sub he0O)
  
  have step : ∀ (e : D) (f : D ⊕ (Fin (CD.m' + 1) × Bool)), e ∈ C → f ∈ F →
      (CA.disc.addApex CD.m' CD.c).vert f = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) →
      ∃ e' ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') =
        (CA.disc.addApex CD.m' CD.c).head f := by
    intro e f heC hfF hfv
    obtain ⟨f', rfl⟩ := CD.fam_inl hMs hZ hF hfF
    rw [CD.fam_vl, CD.fam_vl] at hfv
    have hdv : CA.disc.vert f' = CA.disc.vert e := CA.disc.apexIncl_injective CD.fam_hc hfv
    have hv : M.vert f' = M.vert e := CA.vert_eq_of_disc_vert_eq hdv
    by_cases hfO : Sum.inl f' ∈ O
    · have hf'A : f' ∈ A' := (hA'O f').2 hfO
      have hfe : f' = e := hA'.out_unique hf'A (hCA' heC) hv
      subst hfe
      refine ⟨M.famNext C f', hCF.famNext_mem heC, ?_⟩
      rw [CD.fam_vl, CD.fam_hl]
      congr 1
      exact CA.disc_vert_eq_of_not_split (hns _ (hCF.famNext_mem heC)) (hCF.vert_famNext heC)
    · have hαO : Sum.inl (M.α f') ∈ O := not_not.1 (mt (hO.α_iff _ hfF).2 hfO)
      have hαA : M.α f' ∈ A' := (hA'O _).2 hαO
      obtain ⟨h, hhC, hh⟩ := (hCF.exists_head_iff (M.vert e)).2 ⟨e, heC, rfl⟩
      have hhα : h = M.α f' := hA'.in_unique (hCA' hhC) hαA (by
        rw [hh, ← hv]
        show M.vert f' = M.vert (M.α (M.α f'))
        rw [M.α_α'])
      exact ⟨M.α f', hhα ▸ hhC, rfl⟩
  have key : ∀ w, (CA.disc.addApex CD.m' CD.c).FReach F
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl e0)) w →
      ∃ e ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) = w := by
    intro w hw
    unfold CMap.FReach at hw
    induction hw with
    | refl => exact ⟨e0, he0, rfl⟩
    | tail _ hst ih =>
      obtain ⟨e, heC, he⟩ := ih
      obtain ⟨f, hfF, hfv, hfh⟩ := hst
      obtain ⟨e', he'C, he'⟩ := step e f heC hfF (hfv.trans he.symm)
      exact ⟨e', he'C, he'.trans hfh⟩
  obtain ⟨e, heC, he⟩ := key _ hi
  rw [CD.fam_vl] at he
  exact CD.fam_not_t hMs hZ (hns e heC) i he

end CylDisc

end GNW.CMap
end Source_TorusCylGlueFamCyc

section Source_TorusCylGlueDelta
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

include CD in
 
theorem cls_ne_zero_of_avoid (hS : S.IsSimple) {τ : M.TorusCoords} (hY : τ.curveCls S ≠ 0)
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C)
    (havoid : ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) (hsplit : ∃ d ∈ C, CA.Split d) :
    τ.cls C ≠ 0 := by
  classical
  set δ0 := CA.delta P 0
  have hδ : ∀ k, CA.delta P k = δ0 := fun k => CA.delta_eq hS hP k
  have hδ0 : δ0 ≠ 0 := by
    intro h0
    exact hY (CA.curveCls_eq_zero_of_delta hS hP (fun k => (hδ k).trans h0))
  have hsum1 : τ.cls C = ∑ d ∈ C, (P (CA.disc.head d) - P (CA.disc.vert d)) := by
    unfold TorusCoords.cls
    exact Finset.sum_congr rfl fun d _ => hP d
  
  have hnext : ∑ d ∈ C, P (CA.disc.vert d) = ∑ d ∈ C, P (CA.disc.vert (M.famNext C d)) := by
    symm
    refine Finset.sum_bij (fun d _ => M.famNext C d) (fun d hd => hC.famNext_mem hd)
      (fun d₁ h₁ d₂ h₂ h => hC.famNext_inj h₁ h₂ h) (fun b hb => ?_) (fun d _ => rfl)
    obtain ⟨a, ha, hab⟩ := (hC.exists_head_iff (M.vert b)).2 ⟨b, hb, rfl⟩
    exact ⟨a, ha, hC.famNext_eq_of ha hb hab.symm⟩
  
  have hterm : ∀ d ∈ C, P (CA.disc.head d) - P (CA.disc.vert (M.famNext C d)) =
      if CA.Split (M.α d) then δ0 else 0 := by
    intro d hd
    have he := hC.famNext_mem hd
    have hev : M.vert (M.famNext C d) = M.vert (M.α d) := hC.vert_famNext hd
    by_cases hs : CA.Split (M.α d)
    · simp only [hs, ↓reduceIte]
      have hnS : ∀ i, M.vert (M.α d) ≠ S.vertex i := fun i hi => havoid _ he i (hev.trans hi)
      obtain ⟨k, hk⟩ : ∃ k, S.cut.vert (M.α d) = CA.arc.vertex k := by
        rcases hs with ⟨i, hi⟩ | h
        · exact absurd hi (hnS i)
        · exact h
      have hdk : M.vert (M.α d) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
      have hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i := fun i hi => hnS i (hdk.trans hi)
      have h1 : CA.disc.vert (M.α d) = CA.disc.vert (CA.arc.inC k) :=
        CD.low_eq hs (hCp.2 d hd hs) (CA.low_inC k hkS) hdk
      have hse : CA.Split (M.famNext C d) := (CA.split_iff_of_vert_eq hev).2 hs
      have h2 : CA.disc.vert (M.famNext C d) = CA.disc.vert (CA.arc.outC k) :=
        CD.high_eq hse (hCp.1 _ he hse) (CA.high_outC k hkS)
          (hev.trans (hdk.trans (CA.vert_inC_eq_vert_outC k)))
      have h1' : CA.disc.head d = CA.disc.vert (CA.arc.inC k) := h1
      rw [h1', h2]
      exact hδ k
    · simp only [hs, ↓reduceIte]
      have : CA.disc.head d = CA.disc.vert (M.famNext C d) :=
        CA.disc_vert_eq_of_not_split hs hev.symm
      rw [this, sub_self]
  have hcls : τ.cls C = ∑ d ∈ C, (if CA.Split (M.α d) then δ0 else 0) := by
    rw [hsum1, Finset.sum_sub_distrib, hnext, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  obtain ⟨d, hd, hdv⟩ := (hC.exists_head_iff (M.vert d0)).2 ⟨d0, hd0, rfl⟩
  have hsd : CA.Split (M.α d) :=
    (CA.split_iff_of_vert_eq (show M.vert d0 = M.vert (M.α d) from hdv.symm)).1 hs0
  rw [hcls, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  intro h
  rcases smul_eq_zero.1 h with h | h
  · have h' := Finset.card_eq_zero.1 h
    rw [Finset.filter_eq_empty_iff] at h'
    exact h' hd hsd
  · exact hδ0 h

end CylDisc

end GNW.CMap
end Source_TorusCylGlueDelta

section Source_TorusFiveBlueArcBase
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
structure BlueCtx (τ : M.TorusCoords) where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  A : Finset D
  hA : M.IsFamily A
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  B : Finset D
  hB : M.Balanced B
  hAB : det (τ.cls A) (τ.cls B) ≠ 0
  T : ℤ × ℤ
  hT : det T (τ.curveCls S) = 1
  hR : ∀ k, τ.InStrip S (τ.rGap S T k)
  ψ : τ.cover.Face → ℤ
  hψ : τ.IsHeight A ψ
  hψL : ∀ k, ψ (τ.lGap S k).1 = k

namespace BlueCtx

variable {τ : M.TorusCoords} (C : BlueCtx τ)

 

lemma ψ_adj {X Y : τ.SFace C.S} (h : (τ.stripGraph C.S).Adj X Y) : |C.ψ X.1 - C.ψ Y.1| ≤ 1 :=
  C.hψ.sLip C.hA X Y h

 
lemma ψ_atV {X Y : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) :
    |C.ψ X.1 - C.ψ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.ψ_adj (hX.adj hY h)

lemma ψ_rGap (k : ℤ) : C.ψ (τ.rGap C.S C.T k).1 = k + det (τ.cls C.A) C.T := by
  rw [C.hψ.rGap (S := C.S) C.T k, C.hψL]

lemma ψ_sshift (X : τ.SFace C.S) (t : ℤ) :
    C.ψ (τ.sshift C.S (t • τ.curveCls C.S) X).1 = C.ψ X.1 + t * (C.n + 1) := by
  show C.ψ (τ.shiftFace (t • τ.curveCls C.S) X.1) = _
  rw [C.hψ.shift]
  have h := C.hSA
  push_cast at h
  rw [h]
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma lGap_inj {k k' : ℤ} (h : τ.lGap C.S k = τ.lGap C.S k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simpa only [C.hψL] using this

lemma rGap_inj {k k' : ℤ} (h : τ.rGap C.S C.T k = τ.rGap C.S C.T k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simp only [C.ψ_rGap] at this
  linarith

 
lemma corner (i : Fin (C.n + 1)) (z : ℤ × ℤ) :
    C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (τ.cover.cornerFace (C.S.inC i, z)) + 1 := by
  have h : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (C.S.inC i, z)) = 1 :=
    potential_tight C.hτ C.hA (Q := fun c => C.ψ (τ.cover.cornerFace (c, z)))
      (fun c => C.hψ.rot (c, z)) C.S C.hSA i
  linarith

 

lemma sameSV_outC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i) :
    SameSV C.S u (C.S.outC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff C.hS i u.1).2 hu)

lemma sameSV_inC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) : SameSV C.S u (C.S.inC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff C.hS i u.1).2 ⟨hv, hu⟩)

 
lemma inC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.inC j) : M.vert u.1 = C.S.vertex j ∧ u.1 ∉ C.S.sector j :=
  (VFCurve.cut_vert_eq_inC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)

 
lemma outC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.outC j) : u.1 ∈ C.S.sector j :=
  (VFCurve.cut_vert_eq_outC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)

lemma scf_outC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.outC i, z)).1 = τ.cover.cornerFace (C.S.inC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.outC i), z) = τ.cover.face (M.σ (C.S.inC i), z)
  rw [VFCurve.cut_σ_outC C.hS]

lemma scf_inC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.inC i, z)).1 = τ.cover.cornerFace (C.S.outC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.inC i), z) = τ.cover.face (M.σ (C.S.outC i), z)
  rw [VFCurve.cut_σ_inC C.hS]

lemma ccf_outC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.outC i, z)).2 = C.S.hOut :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_outC C.hS i 0)

lemma ccf_inC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.inC i, z)).2 = C.S.hIn :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_inC C.hS i 0)

 
lemma lcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i)
    {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.outC i, u.2)).1 = C.ψ X.1 ∧
      C.ψ (τ.ccf C.S (C.S.outC i, u.2)).1 = C.ψ Y.1 := by
  have hsv := C.sameSV_outC hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.outC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.outC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_outC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega

 
lemma rcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u)
    (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.inC i, u.2)).1 = C.ψ Y.1 ∧
      C.ψ (τ.ccf C.S (C.S.inC i, u.2)).1 = C.ψ X.1 := by
  have hsv := C.sameSV_inC hv hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.inC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.inC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_inC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega

 
lemma exists_noncut {X : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u)
    (hnc : ∀ q : D × ℤ × ℤ, SameSV C.S u q → C.S.cut.cornerFace q.1 = X.2 →
      ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) :
    ∃ q, SameSV C.S u q ∧ (∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) ∧
      τ.scf C.S q = X ∧ τ.ccf C.S q = X := by
  obtain ⟨q, hq, hXq⟩ := hX.cases
  have hc : C.S.cut.cornerFace q.1 = X.2 := by
    rcases hXq with h | h
    · rw [h]; exact (scf_snd q).symm
    · rw [h]; exact (ccf_snd q).symm
  have hn := hnc q hq hc
  have he : τ.scf C.S q = τ.ccf C.S q := scf_eq_ccf hn
  rcases hXq with h | h
  · exact ⟨q, hq, hn, h.symm, he.symm.trans h.symm⟩
  · exact ⟨q, hq, hn, he.trans h.symm, h.symm⟩

 

 
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD C.S p) (hq : τ.InStripD C.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface C.S q = τ.sshift C.S (t • τ.curveCls C.S) (τ.sface C.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls C.S) p := Prod.ext h.symm ht
  rw [e]
  rfl

 
theorem lGap_of_hOut {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hOut) :
    ∃ k, X = τ.lGap C.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff C.hS hi).1 hc)
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC C.hS i 0, C.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD C.S
      (τ.cover.α (C.S.outC (sIdx C.n ((i : ℕ) : ℤ)), τ.sPos C.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap C.hS (τ.sPos_succ C.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]

 
theorem rGap_of_hIn {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hIn) :
    ∃ k, X = τ.rGap C.S C.T k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff C.hS hi).1 hc)
  have hcx : C.S.cut.face (M.α (C.S.inC (i + 1))) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC C.hS (i + 1) 0, C.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, hcx]
  
  have hqR : τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) =
      τ.rGap C.S C.T ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hq : τ.InStripD C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    obtain ⟨r, hr, hr'⟩ := (inStrip_iff C.hS _).1 (C.hR ((i : ℕ) : ℤ))
    rw [← hqR] at hr'
    exact hr.cylReach (sr_cylReach_of_sface_eq C.hS hr')
  have hqi : M.face (M.σ (C.S.outC i)) = C.S.face i := rfl
  have hqc : C.S.cut.face (M.σ (C.S.outC i)) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face C.hS i, VFCurve.cut_cornerFace_inC C.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := SixData.sah_anchor C.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff C.hS hqi).1 hqc)
  have hqsf : τ.sface C.S q' =
      τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    refine Prod.ext hq'f ?_
    show C.S.cut.face q'.1 = C.S.cut.face (M.σ (C.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]

 

 
lemma face_shift {X Y : τ.SFace C.S} (hX : τ.InStrip C.S X) (hY : τ.InStrip C.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ C.S.hIn) (hout : X.2 ≠ C.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift C.S (t • τ.curveCls C.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hX hY h hin hout

 
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD C.S u) (hv : τ.InStripD C.S v)
    (h : C.S.cut.vert u.1 = C.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV C.S (u.1, u.2 + t • τ.curveCls C.S) v := by
  have hw : SameSV C.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD C.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls C.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm

end BlueCtx

end GNW.CMap.TorusCoords
end Source_TorusFiveBlueArcBase
