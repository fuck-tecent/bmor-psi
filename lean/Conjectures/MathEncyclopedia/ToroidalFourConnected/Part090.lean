import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part022
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part056
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part062
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part066
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part082
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part088
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part089
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixDiscDefs
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
structure Layout where
  j₀ : Fin (CD.m' + 1)
  dir : Fin (CD.m' + 1)
  dir_pm : dir = 1 ∨ dir = -1
  nR : ℕ
  arc_hi : ∀ t : ℕ, t ≤ CA.m → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = CA.arc.outC t
  arc_lo : ∀ t : ℕ, t ≤ CA.m →
    CD.c (-(j₀ + ((CA.m + 1 + nR + t : ℕ) : Fin (CD.m' + 1)) * dir)) = CA.arc.inC ((CA.m - t : ℕ) : Fin (CA.m + 1))
  side_R : ∀ t : ℕ, CA.m < t → t ≤ CA.m + nR →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.inC i
  side_L : ∀ t : ℕ, 2 * CA.m + 1 + nR < t → t < CD.m' + 1 →
    ∃ i, CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * dir)) = S.outC i
  size : 2 * CA.m + 2 + nR ≤ CD.m' + 1

 
noncomputable def qSign (Q : Finset D) (j : Fin (CD.m' + 1)) : ℤ := by
  classical
  exact (if ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) then 1 else 0) -
    (if ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) then 1 else 0)

end CylDisc

end GNW.CMap
end Source_TorusSixDiscDefs

section Source_TorusSpan
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
theorem exists_spanning_family (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) {a : ℤ × ℤ} (ha : a ≠ 0)
    (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ A' : Finset G.Dart, ρ.toCMap.IsFamily A' ∧ (∀ v : ρ.toCMap.Vertex, ∃ d ∈ A', ρ.toCMap.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (ρ.toCMap.famCycles A').card = (ρ.toCMap.famCycles A).card ∧
      ∀ C ∈ ρ.toCMap.famCycles A', τ.cls C = a := by
  obtain ⟨CA, hpos⟩ := exists_cylArc hT hτ hA S hS hSN S' hS' hS'N hcross
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSN
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hMs := (GNW.CMap.toCMap_isSimple ρ)
  obtain ⟨F0, hF0⟩ := CD.exists_linkage hMs hZ hτ hA hSN hpos
  obtain ⟨F, hF, hTu⟩ := (CD.K hMs hZ).lemma1 CD.pairing CD.pairing_noncrossing CD.pairing_leaves F0 hF0
  have hspan := CD.spans h4 hnp ρ hZ F hF hTu
  exact CD.glue hT hMs hS hZ hτ hA ha hcyc hSN hpos F hF hspan

end GNW.CMap.TorusCoords
end Source_TorusSpan

section Source_TorusFoldHam
open SimpleGraph Function

namespace GNW.CMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 

theorem CylDisc.isHamiltonian_of_spanning_fold (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsLinkage P F)
    (hspan : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j, (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple (GNW.CMap.toCMap_isSimple ρ)) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  
  have hinl : ∀ w, w ≠ (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  
  have hdd : ∀ x, (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  
  have hpt : ∀ j, CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    rintro d (⟨i, hi⟩ | ⟨k, hk⟩) hH hL
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ) G CD.spnProj P F hF hspan
    ?_ ?_ ?_ ?_ ?_ ?_
  · 
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  · 
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  · 
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  · 
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  · 
    intro i
    have hsu : CA.Split (CD.c (-i)) := CD.term_split (-i)
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex (CD.c (-i)) hsu
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex (CD.c (-i)) hsu
    have hsdh : CA.Split dh := (CA.split_iff_of_vert_eq hdh).2 hsu
    have hsdl : CA.Split dl := (CA.split_iff_of_vert_eq hdl).2 hsu
    obtain ⟨jh, hjh⟩ := CD.split dh hsdh
    obtain ⟨jl, hjl⟩ := CD.split dl hsdl
    have hjhK : jh.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ jh.val ∧ jh.val < 2 * CD.Kk + CD.e1
      · exact hHL dh hsdh hH (CD.low jh hlow.1 hlow.2 dh hjh)
      · exact (CD.mixed jh (by omega) dh hjh).1 hH
    have hjlK : CD.Kk + CD.e1 ≤ jl.val ∧ jl.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : jl.val < CD.Kk
      · exact hHL dl hsdl (CD.high jl hhigh dl hjl) hL
      · exact (CD.mixed jl (by omega) dl hjl).2 hL
    have hvh : ρ.toCMap.vert (CD.c (-jh)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjh.symm).trans hdh
    have hvlo : ρ.toCMap.vert (CD.c (-jl)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjl.symm).trans hdl
    have hnfix : ∀ j : Fin (CD.m' + 1), P.π j ≠ j ↔
        (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) := by
      intro j
      have hj := j.isLt
      have hn := CD.hn
      rw [Ne, hfix j, CD.pairing_fix_iff j]
      constructor <;> intro h <;> omega
    have hne : jh ≠ jl := by
      rintro rfl
      omega
    rw [Finset.card_eq_two]
    refine ⟨jh, jl, hne, Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hP⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert (CD.c (-i)) :=
        (ρ.vert_eq_vert_iff _ _).2 ((hpt j).symm.trans (hp.trans (hpt i)))
      rcases (hnfix j).1 hP with hj' | hj'
      · have h1 := CD.high_all j hj' dh (hdh.trans hv.symm) hH
        have hjj : j = jh := neg_injective (CD.hcv (h1.symm.trans hjh))
        rw [hjj]
        exact Finset.mem_insert_self _ _
      · have h1 := CD.low_all j hj'.1 hj'.2 dl (hdl.trans hv.symm) hL
        have hjj : j = jl := neg_injective (CD.hcv (h1.symm.trans hjl))
        rw [hjj]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        exact ⟨(hpt jh).trans (((ρ.vert_eq_vert_iff _ _).1 hvh).trans (hpt i).symm),
          (hnfix _).2 (Or.inl hjhK)⟩
      · rw [Finset.mem_singleton.1 hj]
        exact ⟨(hpt jl).trans (((ρ.vert_eq_vert_iff _ _).1 hvlo).trans (hpt i).symm),
          (hnfix _).2 (Or.inr hjlK)⟩
  · 
    intro a b
    have hab := hconn a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpt y).trans (((ρ.vert_eq_vert_iff _ _).1 h).trans (hpt z).symm))

end GNW.CMap
end Source_TorusFoldHam
