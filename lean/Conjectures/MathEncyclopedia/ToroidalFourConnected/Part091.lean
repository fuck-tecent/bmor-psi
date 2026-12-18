import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part090
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixDiscLinkBase
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace TorusCoords

 
theorem posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    (∃ d ∈ Q, d ∈ S.sector i) ∧ (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  have hbi : b = 0 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega

 
theorem posCross_in {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q) (i : Fin (n + 1)) :
    ∃ e ∈ Q, M.head e = S.vertex i := by
  obtain ⟨d, hd, hds⟩ := (posCross_local hQ hpos i).1
  exact (hQ.exists_head_iff (S.vertex i)).2 ⟨d, hd, VFCurve.mem_sector_vert hds⟩

end TorusCoords

private lemma sdl_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i

private lemma sdl_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)

private lemma sdl_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (sdl_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (sdl_cut_vert_inC_ne_outC hS i)
  · rfl

namespace CylArc

variable (CA : CylArc S)

 
theorem sdl_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

 
theorem sdl_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)

 
theorem sdl_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (sdl_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (CA.sdl_M_vert_outC _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (sdl_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (sdl_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩

end CylArc

end GNW.CMap
end Source_TorusSixDiscLinkBase

section Source_TorusSixDiscLinkPeak
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

 

open GNW.CMap.TorusCoords in
 
private lemma pk_posCross_local {Q : Finset D} (hQ : M.IsFamily Q) (hpos : PosCross S Q)
    (i : Fin (n + 1)) :
    (∀ d ∈ Q, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ Q, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  set a : ℕ := ((S.sector i).filter (· ∈ Q)).card with ha
  set b : ℕ := ((S.sector i).filter (fun d => M.α d ∈ Q)).card with hb
  have hflow : ∑ d ∈ S.sector i, M.flow Q d = (a : ℤ) - b := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : a ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hQ.out_le (S.vertex i))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, VFCurve.mem_sector_vert hd.1⟩
  have h1 := hpos i
  rw [hflow] at h1
  have hai : a = 1 := by omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ Q)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hQ.out_unique hd hd0.2 (hdv.trans (VFCurve.mem_sector_vert hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ Q) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b := Finset.card_pos.2 ⟨_, this⟩
    omega

 
private lemma pk_cut_vert_of_disc {CA : CylArc S} {y y' : D}
    (h : CA.disc.vert y = CA.disc.vert y') : S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

 
private lemma pk_cut_same {CA : CylArc S} {k : Fin (CA.m + 1)} {x y : D}
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : S.cut.vert x = S.cut.vert y :=
  (pk_cut_vert_of_disc hx).trans ((CA.arc.vert_outC k).trans (pk_cut_vert_of_disc hy).symm)

 
private lemma pk_excl (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    {k : Fin (CA.m + 1)} {x y : D} (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hx : CA.disc.vert x = CA.disc.vert (CA.arc.outC k))
    (hy : CA.disc.vert y = CA.disc.vert (CA.arc.inC k)) : False := by
  have hxy : x = y :=
    hQ.out_unique hxQ hyQ (VFCurve.vert_eq_of_cut_vert_eq (pk_cut_same hx hy))
  subst hxy
  have h1 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (hy.symm.trans hx)
  exact ((CA.disc_vert_eq_inC_iff hS k _).1 rfl).2 h1

open GNW.CMap.TorusCoords in
 
private lemma pk_S_contra (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hpos : PosCross S Q) {i : Fin (n + 1)} {x e : D} (hxQ : x ∈ Q) (heQ : e ∈ Q)
    (hfe : M.famNext Q e = x) (hxi : M.vert x = S.vertex i)
    (hz : S.cut.vert x = S.cut.vert (M.α e)) : False := by
  have hloc := pk_posCross_local hQ hpos i
  have hxs : x ∈ S.sector i := hloc.1 x hxQ hxi
  have hhe : M.head e = S.vertex i := by rw [← hQ.vert_famNext heQ, hfe, hxi]
  have hes : M.α e ∉ S.sector i := hloc.2 e heQ hhe
  exact hes ((VFCurve.cut_vert_eq_outC_iff hS i _).1
    (hz.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hxs)))

open GNW.CMap.TorusCoords in
 

private lemma pk_core (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2)
    (hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1)
    (hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)))
    (hz2 : S.cut.vert d2 = S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1))) : False := by
  
  have hns : ∀ {x : D}, x ∈ Q → ∀ {ℓ : ℕ}, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] x))) →
      ∀ i < ℓ, ¬ CA.Split ((M.famNext Q)^[i + 1] x) := by
    intro x hx ℓ hℓ i hi hs
    apply hℓ i hi
    rw [Function.iterate_succ_apply'] at hs
    exact (CA.split_iff_of_vert_eq (show M.vert (M.famNext Q ((M.famNext Q)^[i] x)) =
      M.vert (M.α ((M.famNext Q)^[i] x)) from hQ.vert_famNext (hQ.famNext_iterate_mem hx i))).1 hs
  have hd2' : (M.famNext Q)^[ℓ1 + 1] d1 = d2 := by rw [Function.iterate_succ_apply', hn1]
  have hd1' : (M.famNext Q)^[ℓ2 + 1] d2 = d1 := by rw [Function.iterate_succ_apply', hn2]
  obtain ⟨N, hN⟩ : ∃ N, N = ℓ2 + 1 + (ℓ1 + 1) := ⟨_, rfl⟩
  have hper : IsPeriodicPt (M.famNext Q) N d1 := by
    show (M.famNext Q)^[N] d1 = d1
    rw [hN, Function.iterate_add_apply, hd2', hd1']
  have hmod : ∀ r, (M.famNext Q)^[r] d1 = (M.famNext Q)^[r % N] d1 := by
    intro r
    conv_lhs => rw [← Nat.mod_add_div r N]
    rw [Function.iterate_add_apply, (hper.mul_const (r / N)).eq]
  obtain ⟨d, hdQ, i, hdi⟩ := hQS
  have hcyc : M.famCycle Q d1 = Q := by
    have : M.famCycle Q d1 ∈ M.famCycles Q := IsFamily.mem_famCycles_iff.2 ⟨d1, hd1, rfl⟩
    rw [hQ1] at this
    exact Finset.mem_singleton.1 this
  have hdc : d ∈ M.famCycle Q d1 := by rw [hcyc]; exact hdQ
  obtain ⟨-, r, hr⟩ := IsFamily.mem_famCycle.1 hdc
  rw [hmod r] at hr
  have hlt : r % N < N := Nat.mod_lt _ (by omega)
  have hsplit : CA.Split ((M.famNext Q)^[r % N] d1) := by rw [hr]; exact Or.inl ⟨i, hdi⟩
  rcases Nat.lt_or_ge (r % N) (ℓ1 + 2) with hs | hs
  · rcases Nat.eq_zero_or_pos (r % N) with h0 | h0
    · rw [h0, Function.iterate_zero_apply] at hr
      subst hr
      exact pk_S_contra hS hQ hpos hd1 (hQ.famNext_iterate_mem hd2 ℓ2) hn2 hdi hz1
    · rcases Nat.lt_or_ge (r % N) (ℓ1 + 1) with h3 | h3
      · obtain ⟨t, ht⟩ : ∃ t, r % N = t + 1 := ⟨r % N - 1, by omega⟩
        rw [ht] at hsplit
        exact hns hd1 h1 t (by omega) hsplit
      · have h4 : r % N = ℓ1 + 1 := by omega
        rw [h4, hd2'] at hr
        subst hr
        exact pk_S_contra hS hQ hpos hd2 (hQ.famNext_iterate_mem hd1 ℓ1) hn1 hdi hz2
  · obtain ⟨t, ht⟩ : ∃ t, r % N = (t + 1) + (ℓ1 + 1) := ⟨r % N - (ℓ1 + 2), by omega⟩
    rw [ht, Function.iterate_add_apply, hd2'] at hsplit
    exact hns hd2 h2 t (by omega) hsplit

open GNW.CMap.TorusCoords in
 
private lemma pk_finish (hS : S.IsSimple) {CA : CylArc S} {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q) {k1 k1' k2 k2' : Fin (CA.m + 1)} (hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1))
    {d1 d2 : D} (hd1 : d1 ∈ Q) (hd2 : d2 ∈ Q) {ℓ1 ℓ2 : ℕ}
    (h1 : ∀ i < ℓ1, ¬ CA.Split (M.α ((M.famNext Q)^[i] d1)))
    (h2 : ∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2)))
    (hv1 : CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1))
    (hw1 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1'))
    (hv2 : CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2))
    (hw2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2')) :
    False := by
  rcases hk with rfl | ⟨rfl, rfl⟩
  · exact pk_excl hS hQ hd1 hd2 hv1 hv2
  · have hz2 : S.cut.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = S.cut.vert d2 := pk_cut_same hw1 hv2
    have hz1 : S.cut.vert d1 = S.cut.vert (M.α ((M.famNext Q)^[ℓ2] d2)) := pk_cut_same hv1 hw2
    have he1 := hQ.famNext_iterate_mem hd1 ℓ1
    have he2 := hQ.famNext_iterate_mem hd2 ℓ2
    have hn1 : M.famNext Q ((M.famNext Q)^[ℓ1] d1) = d2 :=
      hQ.famNext_eq_of he1 hd2 (VFCurve.vert_eq_of_cut_vert_eq hz2).symm
    have hn2 : M.famNext Q ((M.famNext Q)^[ℓ2] d2) = d1 :=
      hQ.famNext_eq_of he2 hd1 (VFCurve.vert_eq_of_cut_vert_eq hz1)
    exact pk_core hS hQ hQ1 hQS hpos hd1 hd2 h1 h2 hn1 hn2 hz1 hz2.symm

variable {CA : CylArc S} (CD : CylDisc CA)

 
private lemma pk_qSign_cases (Q : Finset D) (j : Fin (CD.m' + 1)) :
    CD.qSign Q j = 1 ∨ CD.qSign Q j = 0 ∨ CD.qSign Q j = -1 := by
  unfold qSign
  split_ifs <;> norm_num

 
private lemma pk_pair {Q : Finset D} {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {j j' : Fin (CD.m' + 1)} (hjj : P.π j = j') (hne : j ≠ j') :
    ∃ x y : Fin (CD.m' + 1), ((x = j ∧ y = j') ∨ (x = j' ∧ y = j)) ∧
      ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-x)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-y)) := by
  have h0 : CD.qSign Q j ≠ 0 := fun h => hne (((hfix j).2 h).symm.trans hjj)
  have hs := hsym j (by rw [hjj]; exact hne.symm)
  rw [hjj] at hs
  rcases pk_qSign_cases CD Q j with h1 | h1 | h1
  · obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j h1
    exact ⟨j, j', Or.inl ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hjj]⟩
  · exact absurd h1 h0
  · have h2 : CD.qSign Q j' = 1 := by linarith
    have hj' : P.π j' = j := by rw [← hjj, P.invol]
    obtain ⟨d, hd, hdv, ℓ, hℓ, -, hℓv⟩ := hP j' h2
    exact ⟨j', j, Or.inr ⟨rfl, rfl⟩, d, hd, hdv, ℓ, hℓ, by rw [hℓv, hj']⟩

 

open GNW.CMap.TorusCoords in
 

theorem peak_not_both' (hS : S.IsSimple) {Q : Finset D} (hQ : M.IsFamily Q)
    (hQ1 : M.famCycles Q = {Q}) (hQS : ∃ d ∈ Q, ∃ i, M.vert d = S.vertex i)
    (hpos : PosCross S Q)
    {P : Pairing (CD.m' + 1)}
    (hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0)
    (hP : ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))))
    (hsym : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0)
    {p : ℕ} (hpm : p < CA.m) (L : CD.Layout) :
    ¬ (P.π (L.j₀ + (p : Fin (CD.m' + 1)) * L.dir) = L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir ∧
      P.π (L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir) =
        L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir) := by
  rintro ⟨hA, hB⟩
  have cA1 := L.arc_hi p hpm.le
  have cA2 := L.arc_hi (p + 1) hpm
  have cB1 := L.arc_lo (CA.m - p - 1) (by omega)
  have cB2 := L.arc_lo (CA.m - p) (by omega)
  rw [show CA.m - (CA.m - p - 1) = p + 1 by omega] at cB1
  rw [show CA.m - (CA.m - p) = p by omega] at cB2
  have hab : ((p : ℕ) : Fin (CA.m + 1)) ≠ ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hA12 : L.j₀ + (p : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((p + 1 : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.outC ((p : ℕ) : Fin (CA.m + 1)) = CA.arc.outC ((p + 1 : ℕ) : Fin (CA.m + 1)) := by
      rw [← cA1, ← cA2, h]
    rw [← CA.arc.vert_outC, ← CA.arc.vert_outC, h2]
  have hB12 : L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p - 1) : ℕ) : Fin (CD.m' + 1)) * L.dir ≠
      L.j₀ + ((CA.m + 1 + L.nR + (CA.m - p) : ℕ) : Fin (CD.m' + 1)) * L.dir := by
    intro h
    apply hab
    apply CA.simple.1
    have h2 : CA.arc.inC ((p + 1 : ℕ) : Fin (CA.m + 1)) = CA.arc.inC ((p : ℕ) : Fin (CA.m + 1)) := by
      rw [← cB1, ← cB2, h]
    show S.cut.vert (CA.arc.inC _) = S.cut.vert (CA.arc.inC _)
    rw [h2]
  obtain ⟨x1, y1, hxy1, d1, hd1, hv1, ℓ1, h1, hw1⟩ := pk_pair CD hfix hP hsym hA hA12
  obtain ⟨x2, y2, hxy2, d2, hd2, hv2, ℓ2, h2, hw2⟩ := pk_pair CD hfix hP hsym hB hB12
  obtain ⟨k1, k1', hk1, hv1', hw1'⟩ : ∃ k1 k1' : Fin (CA.m + 1),
      ((k1 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p + 1 : ℕ) : Fin (CA.m + 1))) ∨
        (k1 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k1' = ((p : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d1 = CA.disc.vert (CA.arc.outC k1) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ1] d1)) = CA.disc.vert (CA.arc.outC k1') := by
    rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv1, cA1], by rw [hw1, cA2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv1, cA2], by rw [hw1, cA1]⟩
  obtain ⟨k2, k2', hk2, hv2', hw2'⟩ : ∃ k2 k2' : Fin (CA.m + 1),
      ((k2 = ((p + 1 : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p : ℕ) : Fin (CA.m + 1))) ∨
        (k2 = ((p : ℕ) : Fin (CA.m + 1)) ∧ k2' = ((p + 1 : ℕ) : Fin (CA.m + 1)))) ∧
      CA.disc.vert d2 = CA.disc.vert (CA.arc.inC k2) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ2] d2)) = CA.disc.vert (CA.arc.inC k2') := by
    rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, by rw [hv2, cB1], by rw [hw2, cB2]⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, by rw [hv2, cB2], by rw [hw2, cB1]⟩
  have hk : k1 = k2 ∨ (k1' = k2 ∧ k2' = k1) := by
    rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  exact pk_finish hS hQ hQ1 hQS hpos hk hd1 hd2 h1 h2 hv1' hw1' hv2' hw2'

end CylDisc

end GNW.CMap
end Source_TorusSixDiscLinkPeak

section Source_TorusSixDiscLinkQ
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 
lemma qlk_freach_symm {E : Type*} [Fintype E] [DecidableEq E] {N : CMap E} {F : Finset E}
    (hF : ∀ x ∈ F, N.α x ∈ F) {u v : N.Vertex} (h : N.FReach F u v) : N.FReach F v u := by
  unfold CMap.FReach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨x, hx, h1, h2⟩ := hab
    refine Relation.ReflTransGen.head ⟨N.α x, hF x hx, h2, ?_⟩ ih
    show N.vert (N.α (N.α x)) = _
    rw [N.α_α]
    exact h1

 
lemma qlk_pairing_of_rel {m : ℕ} (W : Fin m → Fin m → Prop)
    (h2 : ∀ j a b, W j a → W j b → a = b) (h3 : ∀ a b j, W a j → W b j → a = b)
    (hno : ∀ a b c, W a b → W c a → False) :
    ∃ P : Pairing m, (∀ j j', W j j' → P.π j = j') ∧ (∀ j j0, W j0 j → P.π j = j0) ∧
      ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → P.π j = j := by
  classical
  let π : Fin m → Fin m := fun j =>
    if h : ∃ j', W j j' then h.choose else if h' : ∃ j0, W j0 j then h'.choose else j
  have hA : ∀ j j', W j j' → π j = j' := by
    intro j j' hw
    have h : ∃ j', W j j' := ⟨j', hw⟩
    have e : π j = h.choose := dif_pos h
    rw [e]
    exact h2 j _ _ h.choose_spec hw
  have hB : ∀ j j0, W j0 j → π j = j0 := by
    intro j j0 hw
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => hno j x j0 hx hw
    have h : ∃ j0, W j0 j := ⟨j0, hw⟩
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = h.choose := dif_pos h
    rw [e1, e2]
    exact h3 _ _ j h.choose_spec hw
  have hC : ∀ j, (∀ j', ¬ W j j') → (∀ j0, ¬ W j0 j) → π j = j := by
    intro j h1 h1'
    have hn : ¬ ∃ j', W j j' := fun ⟨x, hx⟩ => h1 x hx
    have hn' : ¬ ∃ j0, W j0 j := fun ⟨x, hx⟩ => h1' x hx
    have e1 : π j = (if h' : ∃ j0, W j0 j then h'.choose else j) := dif_neg hn
    have e2 : (if h' : ∃ j0, W j0 j then h'.choose else j) = j := dif_neg hn'
    rw [e1, e2]
  have hinv : ∀ j, π (π j) = j := by
    intro j
    by_cases h : ∃ j', W j j'
    · obtain ⟨j', hj'⟩ := h
      rw [hA j j' hj', hB j' j hj']
    · by_cases h' : ∃ j0, W j0 j
      · obtain ⟨j0, hj0⟩ := h'
        rw [hB j j0 hj0, hA j0 j hj0]
      · push_neg at h h'
        rw [hC j h h', hC j h h']
  exact ⟨⟨π, hinv⟩, hA, hB, hC⟩

 
lemma qlk_card_iff {Q : Finset D} {p : D → Prop} [DecidablePred p] (hle : (Q.filter p).card ≤ 1) :
    ((Q.filter p).card = 1 ↔ ∃ x ∈ Q, p x) ∧ ((Q.filter p).card = 0 ↔ ¬ ∃ x ∈ Q, p x) := by
  have h : 0 < (Q.filter p).card ↔ ∃ x ∈ Q, p x :=
    Finset.card_pos.trans Finset.filter_nonempty_iff
  refine ⟨⟨fun h1 => h.1 (by omega), fun h1 => ?_⟩, ⟨fun h0 h1 => ?_, fun h1 => ?_⟩⟩
  · have := h.2 h1; omega
  · have := h.2 h1; omega
  · by_contra h0; exact h1 (h.1 (by omega))

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
def qlk_rel (Q : Finset D) (j j' : Fin (CD.m' + 1)) : Prop :=
  ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
    ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
      CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
      CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-j'))

lemma qlk_split_of_term {x : D} {j : Fin (CD.m' + 1)}
    (h : CA.disc.vert x = CA.disc.vert (CD.c (-j))) : CA.Split x :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split _)

lemma qlk_term_inj {j j' : Fin (CD.m' + 1)}
    (h : CA.disc.vert (CD.c (-j)) = CA.disc.vert (CD.c (-j'))) : j = j' :=
  neg_injective (CD.hcv h)

 
lemma qlk_excl {Q : Finset D}
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {d e : D} (hd : d ∈ Q) (he : e ∈ Q) (hs : CA.Split d)
    (h : CA.disc.vert d = CA.disc.vert (M.α e)) : False :=
  hcross d hd e he (CA.vert_eq_of_disc_vert_eq h).symm hs h

lemma qlk_vert_α_eq {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q) :
    M.vert (M.α x) = M.vert (M.famNext Q x) :=
  (hQ.vert_famNext hx).symm

lemma qlk_disc_step {Q : Finset D} (hQ : M.IsFamily Q) {x : D} (hx : x ∈ Q)
    (hns : ¬ CA.Split (M.α x)) : CA.disc.vert (M.α x) = CA.disc.vert (M.famNext Q x) :=
  CA.disc_vert_eq_of_not_split hns (qlk_vert_α_eq hQ hx)

lemma qlk_iter_inj {Q : Finset D} (hQ : M.IsFamily Q) (k : ℕ) {x y : D} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : (M.famNext Q)^[k] x = (M.famNext Q)^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    have h' : (M.famNext Q)^[k] (M.famNext Q x) = (M.famNext Q)^[k] (M.famNext Q y) := h
    exact hQ.famNext_inj hx hy (ih (hQ.famNext_mem hx) (hQ.famNext_mem hy) h')

 
lemma qlk_exists_hit {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {d : D} (hd : d ∈ Q) :
    ∃ ℓ : ℕ, CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  have hcyc : M.IsCyc Q := ⟨hQ, ⟨d, hd⟩, hQ1⟩
  obtain ⟨k, hk⟩ := hcyc.exists_iterate hd hd0
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  refine ⟨N + k - 1, ?_⟩
  have h1 : M.famNext Q ((M.famNext Q)^[N + k - 1] d) = d0 := by
    rw [← Function.iterate_succ_apply' (M.famNext Q), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ N + k), Function.iterate_add_apply, hk, hper d0 hd0]
  have hv : M.vert (M.α ((M.famNext Q)^[N + k - 1] d)) = M.vert d0 :=
    (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd _)).trans (congrArg M.vert h1)
  exact (CA.split_iff_of_vert_eq hv).2 hs0

lemma qlk_card_out_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun d => CA.disc.vert d = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.out_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))

lemma qlk_card_in_le {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (Q.filter fun e => CA.disc.vert (M.α e) = w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hQ.in_unique ha.1 hb.1 (CA.vert_eq_of_disc_vert_eq (ha.2.trans hb.2.symm))

 
lemma qlk_deg {Q : Finset D} (hQ : M.IsFamily Q) (w : CA.disc.Vertex) :
    (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
        (CA.disc.apexIncl CD.c w) =
      (Q.filter fun d => CA.disc.vert d = w).card +
        (Q.filter fun e => CA.disc.vert (M.α e) = w).card := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (((Q ∪ Q.image M.α).image Sum.inl).filter fun x =>
      (CA.disc.addApex CD.m' CD.c).vert x = CA.disc.apexIncl CD.c w) =
      ((Q.filter fun d => CA.disc.vert d = w) ∪
        (Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α).image Sum.inl := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hv⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff] at hv
      rcases hy with hy | ⟨e, he, rfl⟩
      · exact ⟨y, Or.inl ⟨hy, hv⟩, rfl⟩
      · exact ⟨M.α e, Or.inr ⟨e, ⟨he, hv⟩, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [CA.disc.addApex_vert_inl hc, (CA.disc.apexIncl_injective hc).eq_iff]
      rcases hy with ⟨hy, hv⟩ | ⟨e, ⟨he, hv⟩, rfl⟩
      · exact ⟨⟨y, Or.inl hy, rfl⟩, hv⟩
      · exact ⟨⟨M.α e, Or.inr ⟨e, he, rfl⟩, rfl⟩, hv⟩
  have hdisj : Disjoint (Q.filter fun d => CA.disc.vert d = w)
      ((Q.filter fun e => CA.disc.vert (M.α e) = w).image M.α) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx'
    exact hQ.α_not_mem e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 hx).1
  unfold CMap.degIn
  rw [e1, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ M.α.injective]

 
lemma qlk_reach {Q : Finset D} (hQ : M.IsFamily Q) {d : D} (hd : d ∈ Q) (ℓ : ℕ)
    (hℓ : ∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) :
    (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert d))
      (CA.disc.apexIncl CD.c (CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hstep : ∀ x ∈ Q, (CA.disc.addApex CD.m' CD.c).FReach ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexIncl CD.c (CA.disc.vert x)) (CA.disc.apexIncl CD.c (CA.disc.vert (M.α x))) :=
    fun x hx => Relation.ReflTransGen.single ⟨Sum.inl x,
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx),
      CA.disc.addApex_vert_inl hc x, CA.disc.addApex_head_inl hc x⟩
  induction ℓ with
  | zero => exact hstep d hd
  | succ ℓ ih =>
    have h1 := ih (fun i hi => hℓ i (by omega))
    have hmem := hQ.famNext_iterate_mem hd ℓ
    have h2 : CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) =
        CA.disc.vert ((M.famNext Q)^[ℓ + 1] d) := by
      rw [Function.iterate_succ_apply']
      exact qlk_disc_step hQ hmem (hℓ ℓ (by omega))
    rw [h2] at h1
    exact Relation.ReflTransGen.trans h1 (hstep _ (hQ.famNext_iterate_mem hd (ℓ + 1)))

lemma qlk_qSign {Q : Finset D} (j : Fin (CD.m' + 1)) :
    (CD.qSign Q j = 1 ↔ (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ¬ ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = -1 ↔ (¬ ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) ∧
      (CD.qSign Q j = 0 ↔ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ↔
        ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)))) := by
  unfold qSign
  by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
    by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
  · rw [if_pos h1, if_pos h2]; simp [h1, h2]
  · rw [if_pos h1, if_neg h2]; simp [h1, h2]
  · rw [if_neg h1, if_pos h2]; simp [h1, h2]
  · rw [if_neg h1, if_neg h2]; simp [h1, h2]

lemma qlk_rel_exists {Q : Finset D} (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q})
    (hsplit : ∃ d ∈ Q, CA.Split d) {j : Fin (CD.m' + 1)}
    (hout : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) : ∃ j', CD.qlk_rel Q j j' := by
  classical
  obtain ⟨d, hd, hdv⟩ := hout
  have hex := qlk_exists_hit hQ hQ1 hsplit hd
  obtain ⟨j', hj'⟩ := CD.split _ (Nat.find_spec hex)
  exact ⟨j', d, hd, hdv, Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex, hj'⟩

lemma qlk_rel_func {Q : Finset D} (hQ : M.IsFamily Q) {j a b : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q j a) (hb : CD.qlk_rel Q j b) : a = b := by
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hd : d1 = d2 := hQ.out_unique hd1 hd2 (CA.vert_eq_of_disc_vert_eq (hv1.trans hv2.symm))
  subst hd
  have hℓ : ℓ1 = ℓ2 := by
    rcases lt_trichotomy ℓ1 ℓ2 with h | h | h
    · exact absurd hs1 (hmin2 ℓ1 h)
    · exact h
    · exact absurd hs2 (hmin1 ℓ2 h)
  subst hℓ
  exact CD.qlk_term_inj (he1.symm.trans he2)

lemma qlk_rel_inj {Q : Finset D} (hQ : M.IsFamily Q) {a b j : Fin (CD.m' + 1)}
    (ha : CD.qlk_rel Q a j) (hb : CD.qlk_rel Q b j) : a = b := by
  
  have key : ∀ {d1 d2 : D} {ℓ1 ℓ2 : ℕ}, d1 ∈ Q → d2 ∈ Q → CA.Split d1 →
      (∀ i < ℓ2, ¬ CA.Split (M.α ((M.famNext Q)^[i] d2))) → ℓ1 ≤ ℓ2 →
      (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 → d1 = d2 := by
    intro d1 d2 ℓ1 ℓ2 hd1 hd2 hs1 hmin2 hle heq
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at heq
    have h1 : d1 = (M.famNext Q)^[t] d2 :=
      qlk_iter_inj hQ ℓ1 hd1 (hQ.famNext_iterate_mem hd2 t) heq
    rcases t with _ | t
    · exact h1
    · exfalso
      rw [Function.iterate_succ_apply'] at h1
      rw [h1] at hs1
      have hs : CA.Split (M.α ((M.famNext Q)^[t] d2)) :=
        (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ (hQ.famNext_iterate_mem hd2 t))).2 hs1
      exact hmin2 t (by omega) hs
  obtain ⟨d1, hd1, hv1, ℓ1, hmin1, hs1, he1⟩ := ha
  obtain ⟨d2, hd2, hv2, ℓ2, hmin2, hs2, he2⟩ := hb
  have hsp1 : CA.Split d1 := CD.qlk_split_of_term hv1
  have hsp2 : CA.Split d2 := CD.qlk_split_of_term hv2
  have hend : (M.famNext Q)^[ℓ1] d1 = (M.famNext Q)^[ℓ2] d2 :=
    hQ.in_unique (hQ.famNext_iterate_mem hd1 ℓ1) (hQ.famNext_iterate_mem hd2 ℓ2)
      (CA.vert_eq_of_disc_vert_eq (he1.trans he2.symm))
  have hd : d1 = d2 := by
    rcases le_total ℓ1 ℓ2 with h | h
    · exact key hd1 hd2 hsp1 hmin2 h hend
    · exact (key hd2 hd1 hsp2 hmin1 h hend.symm).symm
  subst hd
  exact CD.qlk_term_inj (hv1.symm.trans hv2)

lemma qlk_rel_sign {Q : Finset D} (hQ : M.IsFamily Q)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e))
    {j j' : Fin (CD.m' + 1)} (h : CD.qlk_rel Q j j') :
    CD.qSign Q j = 1 ∧ CD.qSign Q j' = -1 := by
  obtain ⟨d, hd, hdv, ℓ, -, -, he⟩ := h
  refine ⟨(CD.qlk_qSign (Q := Q) j).1.2 ⟨⟨d, hd, hdv⟩, ?_⟩,
    (CD.qlk_qSign (Q := Q) j').2.1.2 ⟨?_, _, hQ.famNext_iterate_mem hd ℓ, he⟩⟩
  · rintro ⟨e, he', hev⟩
    exact qlk_excl hcross hd he' (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  · rintro ⟨d', hd', hd'v⟩
    exact qlk_excl hcross hd' (hQ.famNext_iterate_mem hd ℓ) (CD.qlk_split_of_term hd'v)
      (hd'v.trans he.symm)

lemma qlk_rel_back {Q : Finset D} (hQ : M.IsFamily Q) {j' : Fin (CD.m' + 1)}
    (hin : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j'))) :
    ∃ j, CD.qlk_rel Q j j' := by
  classical
  obtain ⟨e, he, hev⟩ := hin
  obtain ⟨N, hN, hper⟩ := hQ.famNext_exists_period
  have hsα : CA.Split (M.α e) := CD.qlk_split_of_term hev
  have hP1 : CA.Split ((M.famNext Q)^[1] e) :=
    (CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ he)).1 hsα
  have hr1 : 1 ≤ Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N :=
    Nat.le_findGreatest (by omega) hP1
  have hrN : Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N ≤ N :=
    Nat.findGreatest_le N
  have hsr : CA.Split ((M.famNext Q)^[Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N] e) :=
    Nat.findGreatest_spec (P := fun r => CA.Split ((M.famNext Q)^[r] e)) (by omega : 1 ≤ N) hP1
  have hgt : ∀ k, Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N < k → k ≤ N →
      ¬ CA.Split ((M.famNext Q)^[k] e) := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun r => CA.Split ((M.famNext Q)^[r] e)) N = r at hr1 hrN hsr hgt
  have hrmem : (M.famNext Q)^[r] e ∈ Q := hQ.famNext_iterate_mem he r
  obtain ⟨j, hj⟩ := CD.split _ hsr
  have hback : (M.famNext Q)^[N - r] ((M.famNext Q)^[r] e) = e := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrN, hper e he]
  refine ⟨j, (M.famNext Q)^[r] e, hrmem, hj, N - r, fun i hi => ?_, ?_, ?_⟩
  · have hmem : (M.famNext Q)^[i] ((M.famNext Q)^[r] e) ∈ Q := hQ.famNext_iterate_mem hrmem i
    rw [CA.split_iff_of_vert_eq (qlk_vert_α_eq hQ hmem),
      ← Function.iterate_succ_apply' (M.famNext Q), ← Function.iterate_add_apply]
    exact hgt _ (by omega) (by omega)
  · rw [hback]; exact hsα
  · rw [hback]; exact hev

 
theorem exists_qLinkage' (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {Q : Finset D}
    (hQ : M.IsFamily Q) (hQ1 : M.famCycles Q = {Q}) (hsplit : ∃ d ∈ Q, CA.Split d)
    (hcross : ∀ d ∈ Q, ∀ e ∈ Q, M.head e = M.vert d → CA.Split d →
      CA.disc.vert d ≠ CA.disc.vert (M.α e)) :
    ∃ P : Pairing (CD.m' + 1),
      (CD.K hMs hZ).IsLinkage P ((Q ∪ Q.image M.α).image Sum.inl) ∧
      (∀ j, P.π j = j ↔ CD.qSign Q j = 0) ∧
      (∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0) ∧
      ∀ j, CD.qSign Q j = 1 → ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) ∧
        ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) ∧
          CA.disc.vert (M.α ((M.famNext Q)^[ℓ] d)) = CA.disc.vert (CD.c (-(P.π j))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  
  obtain ⟨P, hPA, hPB, hPC⟩ := qlk_pairing_of_rel (CD.qlk_rel Q)
    (fun j a b ha hb => CD.qlk_rel_func hQ ha hb) (fun a b j ha hb => CD.qlk_rel_inj hQ ha hb)
    (fun a b c hab hca => by
      have h1 := (CD.qlk_rel_sign hQ hcross hab).1
      have h2 := (CD.qlk_rel_sign hQ hcross hca).2
      omega)
  have hpos : ∀ j, CD.qSign Q j = 1 → ∃ j', CD.qlk_rel Q j j' := fun j hj =>
    CD.qlk_rel_exists hQ hQ1 hsplit ((CD.qlk_qSign (Q := Q) j).1.1 hj).1
  have hneg : ∀ j, CD.qSign Q j = -1 → ∃ j0, CD.qlk_rel Q j0 j := fun j hj =>
    CD.qlk_rel_back hQ ((CD.qlk_qSign (Q := Q) j).2.1.1 hj).2
  have hcases : ∀ j, CD.qSign Q j = 1 ∨ CD.qSign Q j = -1 ∨ CD.qSign Q j = 0 := by
    intro j
    have h := CD.qlk_qSign (Q := Q) j
    by_cases h1 : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j)) <;>
      by_cases h2 : ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun _ => h2, fun _ => h1⟩))
    · exact Or.inl (h.1.2 ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (h.2.1.2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (h.2.2.2 ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩))
  have hfix : ∀ j, P.π j = j ↔ CD.qSign Q j = 0 := by
    intro j
    constructor
    · intro hj
      rcases hcases j with h | h | h
      · obtain ⟨j', hj'⟩ := hpos j h
        have e := hPA j j' hj'
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj').2
        omega
      · obtain ⟨j0, hj0⟩ := hneg j h
        have e := hPB j j0 hj0
        rw [hj] at e
        subst e
        have := (CD.qlk_rel_sign hQ hcross hj0).1
        omega
      · exact h
    · intro h
      refine hPC j (fun j' hj' => ?_) (fun j0 hj0 => ?_)
      · have := (CD.qlk_rel_sign hQ hcross hj').1; omega
      · have := (CD.qlk_rel_sign hQ hcross hj0).2; omega
  have hsum : ∀ j, P.π j ≠ j → CD.qSign Q j + CD.qSign Q (P.π j) = 0 := by
    intro j hj
    rcases hcases j with h | h | h
    · obtain ⟨j', hj'⟩ := hpos j h
      have := (CD.qlk_rel_sign hQ hcross hj').2
      rw [hPA j j' hj']
      omega
    · obtain ⟨j0, hj0⟩ := hneg j h
      have := (CD.qlk_rel_sign hQ hcross hj0).1
      rw [hPB j j0 hj0]
      omega
    · exact absurd ((hfix j).2 h) hj
  have hwalk : ∀ j, CD.qSign Q j = 1 → CD.qlk_rel Q j (P.π j) := fun j hj => by
    obtain ⟨j', hj'⟩ := hpos j hj
    rw [hPA j j' hj']
    exact hj'
  
  have hterm : ∀ j : Fin (CD.m' + 1), ¬ ((∃ d ∈ Q, CA.disc.vert d = CA.disc.vert (CD.c (-j))) ∧
      ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j))) := by
    rintro j ⟨⟨d, hd, hdv⟩, ⟨e, he, hev⟩⟩
    exact qlk_excl hcross hd he (CD.qlk_split_of_term hdv) (hdv.trans hev.symm)
  
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K hMs hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j
  have hω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have hvl : ∀ d : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hFα : ∀ x ∈ (Q ∪ Q.image M.α).image Sum.inl,
      (CA.disc.addApex CD.m' CD.c).α x ∈ (Q ∪ Q.image M.α).image Sum.inl := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨M.α y, ?_, rfl⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      rw [M.α_α]
      exact Finset.mem_union_left _ he
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn ((Q ∪ Q.image M.α).image Sum.inl)
      (CA.disc.apexVertex CD.m' CD.c) = 0 := by
    unfold CMap.degIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  refine ⟨P, ⟨hFα, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfix, hsum, fun j hj => hwalk j hj⟩
  · 
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl, hω]
    exact CA.disc.apexIncl_ne_apexVertex hc _
  · 
    intro v
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      have h1 := qlk_card_out_le (CA := CA) hQ w
      have h2 := qlk_card_in_le (CA := CA) hQ w
      omega
  · 
    show ∀ i : Fin (CD.m' + 1), _
    intro i
    rw [ht i, CD.qlk_deg hQ]
    have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert (CD.c (-i)))
    split_ifs with hπ
    · have h := (hfix i).1 hπ
      have hx := (CD.qlk_qSign (Q := Q) i).2.2.1 h
      have := (qlk_card_iff hle1).2.2 (fun ho => hterm i ⟨ho, hx.1 ho⟩)
      have := (qlk_card_iff hle2).2.2 (fun hi => hterm i ⟨hx.2 hi, hi⟩)
      omega
    · rcases hcases i with h | h | h
      · have hx := (CD.qlk_qSign (Q := Q) i).1.1 h
        have := (qlk_card_iff hle1).1.2 hx.1
        have := (qlk_card_iff hle2).2.2 hx.2
        omega
      · have hx := (CD.qlk_qSign (Q := Q) i).2.1.1 h
        have := (qlk_card_iff hle1).2.2 hx.1
        have := (qlk_card_iff hle2).1.2 hx.2
        omega
      · exact absurd ((hfix i).2 h) hπ
  · 
    intro v hv
    rcases CA.disc.eq_apexVertex_or_apexIncl hc v with rfl | ⟨w, rfl⟩
    · rw [hdegω]; omega
    · rw [CD.qlk_deg hQ w]
      obtain ⟨x, rfl⟩ := CA.disc.vert_surjective w
      have hns : ¬ CA.Split x := by
        intro hs
        obtain ⟨j, hj⟩ := CD.split x hs
        exact hv j (by rw [ht j, hj])
      have hiff : (∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x) ↔
          ∃ e ∈ Q, CA.disc.vert (M.α e) = CA.disc.vert x := by
        have hconv : ∀ y, CA.disc.vert y = CA.disc.vert x ↔ M.vert y = M.vert x := fun y =>
          ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hns h.symm).symm⟩
        simp only [hconv]
        exact (hQ.exists_head_iff (M.vert x)).symm
      have hle1 := qlk_card_out_le (CA := CA) hQ (CA.disc.vert x)
      have hle2 := qlk_card_in_le (CA := CA) hQ (CA.disc.vert x)
      by_cases ho : ∃ d ∈ Q, CA.disc.vert d = CA.disc.vert x
      · have := (qlk_card_iff hle1).1.2 ho
        have := (qlk_card_iff hle2).1.2 (hiff.1 ho)
        omega
      · have := (qlk_card_iff hle1).2.2 ho
        have := (qlk_card_iff hle2).2.2 (fun hi => ho (hiff.2 hi))
        omega
  · 
    intro i
    rcases hcases i with h | h | h
    · obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hwalk i h
      rw [ht i, ht (P.π i), ← hdv, ← hend]
      exact CD.qlk_reach hQ hd ℓ hmin
    · obtain ⟨j0, hj0⟩ := hneg i h
      rw [hPB i j0 hj0]
      obtain ⟨d, hd, hdv, ℓ, hmin, -, hend⟩ := hj0
      have := CD.qlk_reach hQ hd ℓ hmin
      rw [hdv, hend] at this
      rw [ht i, ht j0]
      exact qlk_freach_symm hFα this
    · rw [(hfix i).2 h]
      exact Relation.ReflTransGen.refl
  · 
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hvl]
    have hQcase : ∀ d ∈ Q, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach
        ((Q ∪ Q.image M.α).image Sum.inl) (CA.disc.apexIncl CD.c (CA.disc.vert d))
        ((CD.K hMs hZ).t i) := by
      intro d hd
      obtain ⟨ℓ, hmin, hs⟩ : ∃ ℓ : ℕ, (∀ i < ℓ, ¬ CA.Split (M.α ((M.famNext Q)^[i] d))) ∧
          CA.Split (M.α ((M.famNext Q)^[ℓ] d)) := by
        classical
        have hex := qlk_exists_hit hQ hQ1 hsplit hd
        exact ⟨Nat.find hex, fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩
      obtain ⟨j, hj⟩ := CD.split _ hs
      refine ⟨j, ?_⟩
      rw [ht j, ← hj]
      exact CD.qlk_reach hQ hd ℓ hmin
    rcases Finset.mem_union.1 hy with hy | hy
    · exact hQcase y hy
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
      by_cases hs : CA.Split (M.α e)
      · obtain ⟨j, hj⟩ := CD.split _ hs
        refine ⟨j, ?_⟩
        rw [ht j, ← hj]
        exact Relation.ReflTransGen.refl
      · rw [qlk_disc_step hQ he hs]
        exact hQcase _ (hQ.famNext_mem he)

end CylDisc

end GNW.CMap
end Source_TorusSixDiscLinkQ
