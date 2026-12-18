import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part022
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part066
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part088

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFoldDisc
open Equiv Function

namespace GNW

 

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)

 
theorem exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) :=
  K.fd_exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c hgap hFf hdist

 
theorem exists_fold_tutte {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  obtain ⟨F', hF', hsame⟩ := K.exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c
    hgap hFf hdist
  exact K.cor3 he1 he2 hs hse heK hn P P' hP hP' F F' hF hF' hsame

end Disc

end GNW
end Source_TorusFoldDisc

section Source_TorusSixNC
namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {K : Disc M}

 
theorem IsLinkage.nonCrossing {P : Pairing K.n} {F : Finset D} (hF : K.IsLinkage P F) :
    P.NonCrossing := by
  intro i j hij hjπ hπ
  set L := linkageOf K.compat_toPDisc hF
  have hd := L.disj i j (ne_of_gt hij) (ne_of_lt hjπ)
  exact K.toPDisc.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j) hd

end Disc

end GNW
end Source_TorusSixNC

section Source_TorusCylSpans
open SimpleGraph Function

namespace GNW.CMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
 
theorem toCMap_isSimple (ρ : G.RotationSystem) :
    ρ.toCMap.IsSimple := by
  refine ⟨fun d h => ?_, fun d e hv hh => ?_⟩
  · exact d.adj.ne ((ρ.head_eq_vert_iff d d).1 h).symm
  · have h1 : d.fst = e.fst := (ρ.vert_eq_vert_iff d e).1 hv
    have h2 : d.snd = e.snd := by
      have := congrArg ρ.vertexToV hh
      simpa using this
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)

namespace CylDisc

variable {ρ : G.RotationSystem} {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)

lemma spn_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv

 
lemma spn_fst_σ (CA : CylArc S) (d : G.Dart) : (CA.disc.σ d).fst = d.fst :=
  (ρ.vert_eq_vert_iff _ _).1 (CA.vert_eq_of_disc_vert_eq (CA.disc.vert_σ d))

 
def spnLab : G.Dart ⊕ (Fin (CD.m' + 1) × Bool) → V
  | Sum.inl d => d.fst
  | Sum.inr (i, false) => (CD.c i).fst
  | Sum.inr (_, true) => (CD.c 0).fst

lemma spnLab_σ (x : G.Dart ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.spnLab ((CA.disc.addApex CD.m' CD.c).σ x) = CD.spnLab x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases h : ∃ i, d = CD.c i
    · obtain ⟨i, rfl⟩ := h
      rw [CA.disc.addApex_σ_inl_c CD.spn_hc i]
      rfl
    · rw [not_exists] at h
      rw [CA.disc.addApex_σ_inl_of h]
      exact (GNW.CMap.CylDisc.spn_fst_σ CA) d
  · rw [CA.disc.addApex_σ_inr_false CD.spn_hc i]
    exact (GNW.CMap.CylDisc.spn_fst_σ CA) (CD.c i)
  · rw [CA.disc.addApex_σ_inr_true i]
    rfl

 
def spnProj : (CA.disc.addApex CD.m' CD.c).Vertex → V :=
  Quotient.lift (s := (CA.disc.addApex CD.m' CD.c).vertexSetoid) CD.spnLab
    (fun _ _ h => label_eq_of_sameCycle CD.spnLab_σ h)

lemma spnProj_vert_inl (d : G.Dart) :
    CD.spnProj ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d)) = d.fst := rfl

lemma spnProj_head_inl (d : G.Dart) :
    CD.spnProj ((CA.disc.addApex CD.m' CD.c).head (Sum.inl d)) = d.snd := rfl

end CylDisc

 


theorem CylDisc.spans_of (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1))
    (hP : ∀ j : Fin (CD.m' + 1), (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) →
      P.π j ≠ j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsLinkage P F)
    (hT : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsTutte F) : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Spans F := by
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple (GNW.CMap.toCMap_isSimple ρ)) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hhl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.head d) := fun d => CA.disc.addApex_head_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  
  have hinl : ∀ w, w ≠ (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdisc : ∀ e : G.Dart, (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsDiscDart (Sum.inl e) := fun e => by
    show _ ∧ _
    exact ⟨by rw [hvl]; exact hneω _, by rw [hhl]; exact hneω _⟩
  refine Disc.spans_of_fourConn_nonplanar (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ) G h4 hnp P F hF hT
    CD.spnProj ?_ ?_ ?_
  · 
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact d.adj
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  · 
    intro v hv hsel
    obtain ⟨d, rfl⟩ := hinl v hv
    have hns : ¬ CA.Split d := by
      intro hd
      obtain ⟨j, hj⟩ := CD.split d hd
      exact hsel (Or.inr ⟨j, by rw [ht j, hvl, hj]⟩)
    refine ⟨fun w hw hp => ?_, fun u hu => ?_⟩
    · obtain ⟨e, rfl⟩ := hinl w hw
      rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp.symm
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
    · rw [CD.spnProj_vert_inl] at hu
      let e : G.Dart := ⟨(d.fst, u), hu⟩
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 rfl
      refine ⟨Sum.inl e, ?_, hdisc e, CD.spnProj_head_inl e⟩
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
  · 
    obtain ⟨d0, hd0⟩ := ρ.toCMap.vert_surjective (S.vertex 0)
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0⟩
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex d0 hs0
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex d0 hs0
    have hdh0 : ρ.toCMap.vert dh = S.vertex 0 := hdh.trans hd0
    have hdl0 : ρ.toCMap.vert dl = S.vertex 0 := hdl.trans hd0
    obtain ⟨j, hj⟩ := CD.split dh ((CA.split_iff_of_vert_eq hdh).2 hs0)
    obtain ⟨j', hj'⟩ := CD.split dl ((CA.split_iff_of_vert_eq hdl).2 hs0)
    have hjK : j.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
      · exact (CD.low j hlow.1 hlow.2 dh hj).1 0 hdh0 (hH.1 0 hdh0)
      · exact (CD.mixed j (by omega) dh hj).1 hH
    have hj'K : CD.Kk + CD.e1 ≤ j'.val ∧ j'.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : j'.val < CD.Kk
      · exact hL.1 0 hdl0 ((CD.high j' hhigh dl hj').1 0 hdl0)
      · exact (CD.mixed j' (by omega) dl hj').2 hL
    
    have hdeg : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F ∧
        CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
      intro i hi
      have h1 : (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) = 1 := by
        have h0 := hF.deg_t i
        split_ifs at h0 with h
        · exact absurd h hi
        · exact h0
      have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) := by
        rw [h1]; exact one_pos
      unfold CMap.degIn at h2
      obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hx
      obtain ⟨hxF, hxv⟩ := hx
      rcases x with e | ⟨k, _ | _⟩
      · refine ⟨e, hxF, ?_⟩
        rw [ht i, hvl] at hxv
        exact CA.disc.apexIncl_injective hc hxv
      · exact absurd (CA.disc.addApex_head_inr_false k) (hF.avoid _ (hF.α_mem _ hxF))
      · exact absurd (CA.disc.addApex_vert_inr_true k) (hF.avoid _ hxF)
    have hπj : P.π j ≠ j := hP j (Or.inl hjK)
    have hπj' : P.π j' ≠ j' := hP j' (Or.inr hj'K)
    obtain ⟨e1, he1F, he1⟩ := hdeg j hπj
    obtain ⟨e2, he2F, he2⟩ := hdeg j' hπj'
    have hv1 : ρ.toCMap.vert e1 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he1.trans hj.symm)).trans hdh0
    have hv2 : ρ.toCMap.vert e2 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he2.trans hj'.symm)).trans hdl0
    have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1 (hv1.trans hv2.symm)
    have hne : e1 ≠ e2 := by
      rintro rfl
      have h1 : -j = -j' := CD.hcv (he1.symm.trans he2)
      have h2 : j = j' := neg_injective h1
      subst h2
      omega
    have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
    have hselh : ∀ e : G.Dart, Sum.inl e ∈ F →
        (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Sel F ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
      intro e he
      refine Or.inl ?_
      unfold CMap.degIn
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem _ he, rfl⟩⟩
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
      Or.inr ⟨j, by rw [ht j, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact e1.adj.ne
    · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
      exact hsnd
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
      exact e2.adj.ne

 

theorem CylDisc.spans (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsLinkage CD.pairing F)
    (hT : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsTutte F) : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Spans F :=
  CD.spans_of h4 hnp ρ hZ CD.pairing (fun j hj h => by
    have := (CD.pairing_fix_iff j).1 h
    omega) F hF hT

end GNW.CMap
end Source_TorusCylSpans
