import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part020
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part022
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part058
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part064
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part067
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part089
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part090
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixGlue
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
lemma six_qSign_ne_zero {Q : Finset D} {j : Fin (CD.m' + 1)} (h : CD.qSign Q j ≠ 0) :
    (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∨
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  classical
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))
  · exact Or.inl h1
  by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · exact Or.inr h2
  exfalso
  apply h
  unfold qSign
  rw [if_neg h1, if_neg h2]
  norm_num

 
lemma six_qSign_out {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d = CA.disc.vert (CD.c (-j))) : CD.qSign Q j = 1 := by
  classical
  have h2 : ¬ ∃ e' ∈ Q, CA.disc.vert (M.α e') = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨e', he', h⟩
    have hv : M.vert (M.α e') = M.vert d := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hee : e' = e := hQ.in_unique he' he (hv.trans hde.symm)
    rw [hee] at h
    exact hne (hj.trans h.symm)
  unfold qSign
  rw [if_pos ⟨d, hd, hj⟩, if_neg h2]
  norm_num

 
lemma six_qSign_in {Q : Finset D} (hQ : M.IsFamily Q) {d e : D} (hd : d ∈ Q) (he : e ∈ Q)
    (hde : M.head e = M.vert d) (hne : CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) :
    CD.qSign Q j = -1 := by
  classical
  have h1 : ¬ ∃ d' ∈ Q, CA.disc.vert d' = CA.disc.vert (CD.c (-j)) := by
    rintro ⟨d', hd', h⟩
    have hv : M.vert d' = M.vert (M.α e) := CA.vert_eq_of_disc_vert_eq (h.trans hj.symm)
    have hdd : d' = d := hQ.out_unique hd' hd (hv.trans hde)
    rw [hdd] at h
    exact hne (h.trans hj.symm)
  unfold qSign
  rw [if_neg h1, if_pos ⟨e, he, hj⟩]
  norm_num

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 


theorem six_hamiltonian_of_disc (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) {n : ℕ} {S : ρ.toCMap.VFCurve n} (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) {CA : CylArc S} (CD : CylDisc CA) {Q : Finset G.Dart}
    (hQ : ρ.toCMap.IsFamily Q) (hQ1 : ρ.toCMap.famCycles Q = {Q})
    (hQS : ∀ i, ∃ d ∈ Q, ρ.toCMap.vert d = S.vertex i)
    (hQsplit : ∀ d, CA.Split d → ∃ q ∈ Q, ρ.toCMap.vert q = ρ.toCMap.vert d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (ρ.toCMap.α e))
    {P : Pairing (CD.m' + 1)}
    (hlink : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsLinkage P ((Q ∪ Q.image ρ.toCMap.α).image Sum.inl))
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] d))) ∧
          CA.Split (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) : G.IsHamiltonian := by
  classical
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
  
  have hdd : ∀ x, (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  
  have hpt : ∀ j : Fin (CD.m' + 1),
      CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  have hpv : ∀ i j : Fin (CD.m' + 1), CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) =
      CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) ↔
      ρ.toCMap.vert (CD.c (-i)) = ρ.toCMap.vert (CD.c (-j)) := by
    intro i j
    rw [hpt, hpt, ρ.vert_eq_vert_iff]
  
  have hedge : ∀ d, (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsDiscDart d →
      G.Adj (CD.spnProj ((CA.disc.addApex CD.m' CD.c).vert d))
        (CD.spnProj ((CA.disc.addApex CD.m' CD.c).head d)) := by
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  
  have hin : ∀ x ∈ Q, CA.Split x → ∃ e ∈ Q, ρ.toCMap.head e = ρ.toCMap.vert x ∧
      CA.disc.vert x ≠ CA.disc.vert (ρ.toCMap.α e) := by
    intro x hx hsx
    obtain ⟨e, he, hde⟩ := (hQ.exists_head_iff (ρ.toCMap.vert x)).2 ⟨x, hx, rfl⟩
    exact ⟨e, he, hde, hcross x hx e he hde hsx⟩
  
  have hdeg : ∀ i : Fin (CD.m' + 1), (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
      CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) =
        CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) ∧ P.π j ≠ j).card = 2 := by
    intro i
    obtain ⟨d, hd, hdx⟩ := hQsplit _ (CD.term_split (-i))
    have hsd : CA.Split d := (CA.split_iff_of_vert_eq hdx).2 (CD.term_split (-i))
    obtain ⟨e, he, hde, hne⟩ := hin d hd hsd
    have hse : CA.Split (ρ.toCMap.α e) :=
      (CA.split_iff_of_vert_eq (d := ρ.toCMap.α e) (d' := d) hde).2 hsd
    obtain ⟨jd, hjd⟩ := CD.split d hsd
    obtain ⟨je, hje⟩ := CD.split _ hse
    have hqd : CD.qSign Q jd = 1 := CD.six_qSign_out hQ hd he hde hne hjd
    have hqe : CD.qSign Q je = -1 := CD.six_qSign_in hQ hd he hde hne hje
    have hvd : ρ.toCMap.vert (CD.c (-jd)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjd.symm).trans hdx
    have hve0 : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (ρ.toCMap.α e) :=
      CA.vert_eq_of_disc_vert_eq hje.symm
    have hve : ρ.toCMap.vert (CD.c (-je)) = ρ.toCMap.vert (CD.c (-i)) :=
      (hve0.trans hde).trans hdx
    have hne' : jd ≠ je := by
      rintro rfl
      exact hne (hjd.trans hje.symm)
    rw [Finset.card_eq_two]
    refine ⟨jd, je, hne', Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hπ⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert d := ((hpv j i).1 hp).trans hdx.symm
      have hq : CD.qSign Q j ≠ 0 := fun h0 => hπ ((hfix j).2 h0)
      rcases CD.six_qSign_ne_zero hq with ⟨d', hd', h⟩ | ⟨e', he', h⟩
      · have hdd' : d' = d := hQ.out_unique hd' hd ((CA.vert_eq_of_disc_vert_eq h).trans hv)
        rw [hdd'] at h
        have : j = jd := neg_injective (CD.hcv (h.symm.trans hjd))
        rw [this]
        exact Finset.mem_insert_self _ _
      · have hv0 : ρ.toCMap.vert (ρ.toCMap.α e') = ρ.toCMap.vert d :=
          (CA.vert_eq_of_disc_vert_eq h).trans hv
        have hee : e' = e := hQ.in_unique he' he (hv0.trans hde.symm)
        rw [hee] at h
        have : j = je := neg_injective (CD.hcv (h.symm.trans hje))
        rw [this]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        refine ⟨(hpv _ _).2 hvd, fun h => ?_⟩
        rw [(hfix _).1 h] at hqd
        norm_num at hqd
      · rw [Finset.mem_singleton.1 hj]
        refine ⟨(hpv _ _).2 hve, fun h => ?_⟩
        rw [(hfix _).1 h] at hqe
        norm_num at hqe
  
  obtain ⟨F', hF', hT'⟩ := (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).lemma1 P hnc hl _ hlink
  
  have hspan : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Spans F' := by
    refine Disc.spans_of_fourConn_nonplanar (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ) G h4 hnp P F' hF' hT'
      CD.spnProj hedge ?_ ?_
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
      obtain ⟨j1, j2, hj12, hj⟩ := Finset.card_eq_two.1 (hdeg (0 : Fin (CD.m' + 1)))
      have hm1 : j1 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) =
            CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_self _ _
      have hm2 : j2 ∈ (Finset.univ.filter fun j : Fin (CD.m' + 1) =>
          CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t j) =
            CD.spnProj ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t (0 : Fin (CD.m' + 1))) ∧ P.π j ≠ j) := by
        rw [hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      obtain ⟨-, hp1, hπ1⟩ := Finset.mem_filter.1 hm1
      obtain ⟨-, hp2, hπ2⟩ := Finset.mem_filter.1 hm2
      
      have hdegF : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F' ∧
          CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
        intro i hi
        have h1 : (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) = 1 := by
          have h0 := hF'.deg_t i
          split_ifs at h0 with h
          · exact absurd h hi
          · exact h0
        have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F' ((CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).t i) := by
          rw [h1]; exact one_pos
        unfold CMap.degIn at h2
        obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
        rw [Finset.mem_filter] at hx
        obtain ⟨hxF, hxv⟩ := hx
        rcases x with e | ⟨k, _ | _⟩
        · refine ⟨e, hxF, ?_⟩
          rw [ht i, hvl] at hxv
          exact CA.disc.apexIncl_injective hc hxv
        · exact absurd (CA.disc.addApex_head_inr_false k) (hF'.avoid _ (hF'.α_mem _ hxF))
        · exact absurd (CA.disc.addApex_vert_inr_true k) (hF'.avoid _ hxF)
      obtain ⟨e1, he1F, he1⟩ := hdegF j1 hπ1
      obtain ⟨e2, he2F, he2⟩ := hdegF j2 hπ2
      have hv12 : ρ.toCMap.vert (CD.c (-j1)) = ρ.toCMap.vert (CD.c (-j2)) :=
        ((hpv j1 _).1 hp1).trans ((hpv j2 _).1 hp2).symm
      have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1
        ((CA.vert_eq_of_disc_vert_eq he1).trans (hv12.trans (CA.vert_eq_of_disc_vert_eq he2).symm))
      have hne : e1 ≠ e2 := by
        rintro rfl
        exact hj12 (neg_injective (CD.hcv (he1.symm.trans he2)))
      have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
      have hselh : ∀ e : G.Dart, Sum.inl e ∈ F' →
          (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Sel F' ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
        intro e he
        refine Or.inl ?_
        unfold CMap.degIn
        rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
        exact ⟨_, Finset.mem_filter.2 ⟨hF'.α_mem _ he, rfl⟩⟩
      refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
        (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
        Or.inr ⟨j1, by rw [ht j1, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
        exact e1.adj.ne
      · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
        exact hsnd
      · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
        exact e2.adj.ne
  
  have hconn' : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b := by
    set R : Fin (CD.m' + 1) → Fin (CD.m' + 1) → Prop :=
      fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b)) with hR
    have hRs : ∀ a b, R a b → R b a := by
      rintro a b (h | h)
      · left; rw [← h, P.invol]
      · right; exact h.symm
    have hsym : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hRs _ _ hst) ih
    obtain ⟨d0, hd0Q, hd0v⟩ := hQS 0
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0v⟩
    obtain ⟨a0, ha0⟩ := CD.split d0 hs0
    
    have hgood : ∀ (x : G.Dart) (j : Fin (CD.m' + 1)),
        ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert x → Relation.ReflTransGen R j a0 →
        ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0 := by
      intro x j hj hr j' hj'
      exact Relation.ReflTransGen.head (Or.inr (hj'.trans hj.symm)) hr
    have hg0 : ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert d0 →
        Relation.ReflTransGen R j' a0 :=
      hgood d0 a0 (CA.vert_eq_of_disc_vert_eq ha0.symm) Relation.ReflTransGen.refl
    
    have hstep : ∀ x ∈ Q, CA.Split x → ∃ ℓ : ℕ,
        (∀ i < ℓ, ¬ CA.Split ((ρ.toCMap.famNext Q)^[i + 1] x)) ∧
        CA.Split ((ρ.toCMap.famNext Q)^[ℓ + 1] x) ∧
        ((∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert x → Relation.ReflTransGen R j' a0) →
          ∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[ℓ + 1] x) →
            Relation.ReflTransGen R j' a0) := by
      intro x hx hsx
      obtain ⟨e, he, hde, hne⟩ := hin x hx hsx
      obtain ⟨j, hj⟩ := CD.split x hsx
      have hq : CD.qSign Q j = 1 := CD.six_qSign_out hQ hx he hde hne hj
      obtain ⟨d', hd', hd'j, ℓ, h1, h2, h3⟩ := hP j hq
      have hd'x : d' = x :=
        hQ.out_unique hd' hx (CA.vert_eq_of_disc_vert_eq (hd'j.trans hj.symm))
      rw [hd'x] at h1 h2 h3
      have hit : ∀ i, ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[i + 1] x) =
          ρ.toCMap.vert (ρ.toCMap.α ((ρ.toCMap.famNext Q)^[i] x)) := by
        intro i
        rw [Function.iterate_succ_apply']
        exact hQ.vert_famNext (hQ.famNext_iterate_mem hx i)
      refine ⟨ℓ, fun i hi => ?_, ?_, fun hg => ?_⟩
      · rw [CA.split_iff_of_vert_eq (hit i)]; exact h1 i hi
      · rw [CA.split_iff_of_vert_eq (hit ℓ)]; exact h2
      · refine hgood _ (P.π j) ?_ ?_
        · exact (CA.vert_eq_of_disc_vert_eq h3.symm).trans (hit ℓ).symm
        · exact Relation.ReflTransGen.head (Or.inl (P.invol j))
            (hg j (CA.vert_eq_of_disc_vert_eq hj.symm))
    
    have hT : ∀ k : ℕ, ∃ k' ≤ k, CA.Split ((ρ.toCMap.famNext Q)^[k'] d0) ∧
        (∀ j', ρ.toCMap.vert (CD.c (-j')) = ρ.toCMap.vert ((ρ.toCMap.famNext Q)^[k'] d0) →
          Relation.ReflTransGen R j' a0) ∧
        ∀ i, k' < i → i ≤ k → ¬ CA.Split ((ρ.toCMap.famNext Q)^[i] d0) := by
      intro k
      induction k with
      | zero => exact ⟨0, le_rfl, hs0, hg0, fun i h1 h2 => absurd h2 (by omega)⟩
      | succ k ih =>
        obtain ⟨k', hk', hs', hg', hns⟩ := ih
        by_cases hsk : CA.Split ((ρ.toCMap.famNext Q)^[k + 1] d0)
        · obtain ⟨ℓ, h1, h2, h3⟩ := hstep _ (hQ.famNext_iterate_mem hd0Q k') hs'
          have hadd : ∀ i, (ρ.toCMap.famNext Q)^[i] ((ρ.toCMap.famNext Q)^[k'] d0) =
              (ρ.toCMap.famNext Q)^[i + k'] d0 := fun i =>
            (Function.iterate_add_apply (ρ.toCMap.famNext Q) i k' d0).symm
          have hℓ : ℓ + 1 + k' = k + 1 := by
            rcases lt_trichotomy (ℓ + 1 + k') (k + 1) with h | h | h
            · exfalso
              have := hns (ℓ + 1 + k') (by omega) (by omega)
              rw [← hadd] at this
              exact this h2
            · exact h
            · exfalso
              have := h1 (k - k') (by omega)
              rw [hadd, show k - k' + 1 + k' = k + 1 by omega] at this
              exact this hsk
          refine ⟨k + 1, le_rfl, hsk, ?_, fun i h1 h2 => absurd h2 (by omega)⟩
          have := h3 hg'
          rwa [hadd, hℓ] at this
        · refine ⟨k', by omega, hs', hg', fun i hi1 hi2 => ?_⟩
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact hns i hi1 (by omega)
          · rw [show i = k + 1 by omega]; exact hsk
    have hcyc : ρ.toCMap.IsCyc Q := ⟨hQ, ⟨d0, hd0Q⟩, hQ1⟩
    have hall : ∀ a, Relation.ReflTransGen R a a0 := by
      intro a
      obtain ⟨q, hq, hqv⟩ := hQsplit _ (CD.term_split (-a))
      obtain ⟨k, hk⟩ := hcyc.exists_iterate hd0Q hq
      obtain ⟨k', hk', -, hg', hns⟩ := hT k
      have hsq : CA.Split q := (CA.split_iff_of_vert_eq hqv).2 (CD.term_split (-a))
      have hkk : k' = k := by
        by_contra hne
        exact hns k (by omega) le_rfl (by rw [hk]; exact hsq)
      rw [hkk, hk] at hg'
      exact hg' a hqv.symm
    intro a b
    exact (hall a).trans (hsym _ _ (hall b))
  
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ) G CD.spnProj P F' hF' hspan
    hedge ?_ ?_ ?_ hdeg ?_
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
    intro a b
    have hab := hconn' a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpv y z).2 h)

end CylDisc

end GNW.CMap
end Source_TorusSixGlue

section Source_TorusSixLayout
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem layout_of_ee (hbL : CA.bL = S.hOut) (hNw : CD.m' + 1 = CA.N)
    (hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val) : Nonempty CD.Layout := by
  classical
  have hN2 := CA.two_le_N
  have hr0 := CA.r0_le_N
  have hoL : CA.oL = true := by unfold CylArc.oL; simp [hbL]
  set N := CA.N with hNdef
  have hNpos : 0 < N := by omega
  let j₀ : Fin (CD.m' + 1) := ⟨(N - CA.r0) % N, by rw [hNw]; exact Nat.mod_lt _ hNpos⟩
  have key : ∀ t : ℕ, t < N → CD.c (-(j₀ + (t : Fin (CD.m' + 1)) * 1)) = CA.w t := by
    intro t ht
    rw [mul_one, hc]
    unfold CylArc.ee
    congr 1
    have hmod : ∀ A, A < 2 * N → A % N = if A < N then A else A - N := by
      intro A hA
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv : (j₀ + (t : Fin (CD.m' + 1))).val = ((N - CA.r0) % N + t) % N := by
      rw [Fin.val_add, Fin.val_natCast]
      simp only [j₀, hNw]
      rw [Nat.mod_eq_of_lt ht]
    have h1 := hmod (N - CA.r0) (by omega)
    have h2 := hmod ((N - CA.r0) % N + t) (by split_ifs at h1 <;> omega)
    have h3 := hmod (CA.r0 + ((N - CA.r0) % N + t) % N) (by split_ifs at h1 h2 <;> omega)
    rw [hv, h3]
    split_ifs at h1 h2 ⊢ <;> omega
  have hNe : N = 2 * (CA.m + 1) + CA.lenL + CA.lenR := rfl
  refine ⟨⟨j₀, 1, Or.inl rfl, CA.lenR, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_pos ht]
  · intro t ht
    rw [key _ (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2
    rw [show 2 * CA.m + 1 + CA.lenR - (CA.m + 1 + CA.lenR + t) = CA.m - t by omega]
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_pos ht2, hoL]
    exact ⟨_, rfl⟩
  · intro t ht1 ht2
    rw [key t (by omega)]
    unfold CylArc.w
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hoL]
    exact ⟨_, rfl⟩
  · omega

end CylDisc

end GNW.CMap
end Source_TorusSixLayout

section Source_TorusFoldSetup
open Equiv Function SimpleGraph


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}



namespace CylDisc

variable {n : ℕ} {S : M.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)

 
theorem Kk_eq (hS : S.IsSimple) : CD.Kk = n + 1 + CA.a0 := by
  classical
  have hn := CD.hn
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    intro d hd hH hL
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  
  have hTcard : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).card = CD.Kk := by
    have h1 : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).map Fin.valEmbedding =
        Finset.range CD.Kk := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, h1, Finset.card_range]
  have hgX : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).image
      (fun j => M.vert (CD.c (-j))) = (Finset.univ.filter (fun d => CA.Split d)).image M.vert := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨CD.c (-j), CD.term_split _, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d', hd'v, hH⟩ := CD.high_ex d hd
      have hd's : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
      obtain ⟨j, hj⟩ := CD.split d' hd's
      refine ⟨j, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
        · exact hHL d' hd's hH (CD.low j hlow.1 hlow.2 d' hj)
        · exact (CD.mixed j (by omega) d' hj).1 hH
      · rw [← hd'v]; exact (CA.vert_eq_of_disc_vert_eq hj).symm
  have hginj : Set.InjOn (fun j => M.vert (CD.c (-j)))
      ↑(Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)) := by
    intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
    have hH : CA.High (CD.c (-j)) := CD.high j hj _ rfl
    have h2 := CD.high_all j' hj' (CD.c (-j)) h hH
    exact neg_injective (CD.hcv h2)
  have hKX : CD.Kk = ((Finset.univ.filter (fun d => CA.Split d)).image M.vert).card := by
    rw [← hTcard, ← hgX, Finset.card_image_of_injOn hginj]
  
  have hX : (Finset.univ.filter (fun d => CA.Split d)).image M.vert =
      Finset.univ.image S.vertex ∪
        (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
          (fun k => M.vert (CA.arc.inC k)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hon : ∃ i, M.vert d = S.vertex i
      · obtain ⟨i, hi⟩ := hon; exact Or.inl ⟨i, hi.symm⟩
      · push_neg at hon
        rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
        · exact absurd hi (hon i)
        · have hv : M.vert (CA.arc.inC k) = M.vert d :=
            VFCurve.vert_eq_of_cut_vert_eq (S := S) hk.symm
          exact Or.inr ⟨k, fun i h => hon i (hv.symm.trans h), hv⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨d, hd⟩ := M.vert_surjective (S.vertex i)
        exact ⟨d, Or.inl ⟨i, hd⟩, hd⟩
      · exact ⟨CA.arc.inC k, Or.inr ⟨k, rfl⟩, rfl⟩
  have hdisj : Disjoint (Finset.univ.image S.vertex)
      ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
        (fun k => M.vert (CA.arc.inC k))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨i, rfl⟩ := hv1
    obtain ⟨k, hk, hkv⟩ := hv2
    exact hk i hkv
  have hY1 : (Finset.univ.image S.vertex).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hS.1, Finset.card_univ, Fintype.card_fin]
  have hY2 : ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
      (fun k => M.vert (CA.arc.inC k))).card = CA.a0 := by
    rw [Finset.card_image_of_injOn]
    · unfold CylArc.a0
      congr 1
    · intro k hk k' hk' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      have h1 : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
        (VFCurve.cut_vert_eq_iff_of_not hk _).2 h
      exact CA.simple.1 h1
  rw [hKX, hX, Finset.card_union_of_disjoint hdisj, hY1, hY2]

 

theorem exists_heightA {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.AK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A) :=
  CD.ha_main hMs hZ hτ hA hSN hpos (CylDisc.ha_meet_of_cyc hτ hA hcyc hSN CA)

end CylDisc

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
theorem CylDisc.spans' (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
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
    have hπj : P.π j ≠ j := fun h => by
      have := (CD.pairing_fix_iff j).1 ((hfix j).1 h)
      omega
    have hπj' : P.π j' ≠ j' := fun h => by
      have := (CD.pairing_fix_iff j').1 ((hfix j').1 h)
      omega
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

 

theorem CylDisc.isHamiltonian_of_spanning (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).IsLinkage P F)
    (hspan : (CD.K (GNW.CMap.toCMap_isSimple ρ) hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian :=
  CylDisc.isHamiltonian_of_spanning_fold h4 ρ CD hZ P hfix F hF hspan hconn

end GNW.CMap
end Source_TorusFoldSetup
