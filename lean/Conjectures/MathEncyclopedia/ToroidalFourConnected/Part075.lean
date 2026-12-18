import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part035
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part071
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part072

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_DiscL2Core
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

 
structure OuterSpec {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) : Prop where
  hΓ : E.D.Γ = D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)
  hω : E.D.ω = D.ω
  ht : E.D.t = D.t
  hPd : ∀ x ∈ Pd, x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ∉ E.Q
  hPdt : ∀ i, D.t i ∉ Pd
  hroot : ∀ x ∈ Pd, ∃ r ∈ E.Q, ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = r
  hQ : ∀ x ∈ E.Q, x ∈ D.seg ⟨m, by omega⟩
  hseg : ∀ x ∈ D.seg ⟨m, by omega⟩, x ∈ E.Q ∨ x ∈ Pd

 
def OuterSide {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (Wp : List V) :
    Prop :=
  ∀ x, (x ∈ E.Q ∨ x ∈ Pd) → x ∈ Wp ∨
    ∀ i : Fin (m + 2), (i : ℕ) < m → ¬ D.ReachOff {z | z ∈ Wp} (D.t i) x

 
def PosOf {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (x : V) (k : ℕ) :
    Prop :=
  k < E.Q.length ∧ (E.qi k = x ∨ (x ∈ Pd ∧ ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = E.qi k))

 
def Marker {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (z x : V) : Prop :=
  ∃ k0 iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ PosOf D Pd E x k0

 
def aSrc (j l : ℕ) : ℕ := j + l - 1

 
def aTgt (j l : ℕ) : ℕ := if l ≤ j then j - l else 2 * j + 3

lemma aSrc_lt {j l : ℕ} (h2 : l ≤ j + 1) : aSrc j l < 2 * j + 2 + 2 := by unfold aSrc; omega

lemma aTgt_lt (j l : ℕ) : aTgt j l < 2 * j + 2 + 2 := by unfold aTgt; split_ifs <;> omega

 
structure AFam (j : ℕ) (K : PDisc V (2 * j + 2 + 2)) (A : ℕ → List V) (z : V) : Prop where
  full : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1),
    K.Γ.IsPathFT (A l) (K.t ⟨aSrc j l, aSrc_lt h2⟩) (K.t ⟨aTgt j l, aTgt_lt j l⟩)
  tight : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 1, by omega⟩) z
  zseg : z ∈ K.seg ⟨2 * j + 2, by omega⟩
  tight' : ∀ x ∈ A (j + 2), x ∈ K.seg ⟨2 * j + 2, by omega⟩ → x = z
  avoid : ∀ l, 1 ≤ l → l ≤ j + 2 → K.ω ∉ A l
  disj : ∀ l l', 1 ≤ l → l ≤ j + 2 → 1 ≤ l' → l' ≤ j + 2 → l ≠ l' → List.Disjoint (A l) (A l')

 
def tIdx (j : ℕ) : Fin (2 * j + 2 + 2) := if j = 0 then ⟨3, by omega⟩ else ⟨j - 1, by omega⟩

end PDisc

 
def parP (j : ℕ) : Pairing (2 * j + 2 + 2) := (Pairing.direct (j + 1)).extendLast

namespace PDisc

variable {V : Type*}

 

 
def Linkage.relabel {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i)) : D₂.Linkage P₂ where
  path i := L.path (e i)
  isPath i := by
    rw [hΓ, ht, ht, hP]
    exact L.isPath (e i)
  symm i := by
    show L.path (e (P₂.π i)) = (L.path (e i)).reverse
    rw [hP]; exact L.symm (e i)
  avoid i := by rw [hω]; exact L.avoid (e i)
  disj i j h1 h2 := L.disj (e i) (e j) (fun h => h1 (e.injective h))
    (fun h => h2 (e.injective (h.trans (hP i).symm)))

section relabel

variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))

lemma Linkage.relabel_path (i : Fin n) : (L.relabel hΓ hω e ht hP).path i = L.path (e i) := rfl

lemma Linkage.relabel_sel : (L.relabel hΓ hω e ht hP).sel = L.sel := by
  ext x
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Linkage.relabel_path]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩

lemma Linkage.relabel_S : (L.relabel hΓ hω e ht hP).S = L.S := by
  unfold Linkage.S
  rw [L.relabel_sel hΓ hω e ht hP, hω]

include hΓ hω ht in
lemma seg_relabel (i : Fin n) : D₂.seg i = D₁.seg (e i) := by
  unfold seg; rw [hΓ, hω, ht]

lemma Linkage.relabel_isTutte : (L.relabel hΓ hω e ht hP).IsTutte ↔ L.IsTutte := by
  unfold Linkage.IsTutte
  rw [L.relabel_S hΓ hω e ht hP, hΓ]

lemma Linkage.relabel_ctrl (i : Fin n) : (L.relabel hΓ hω e ht hP).Ctrl i ↔ L.Ctrl (e i) := by
  unfold Linkage.Ctrl
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, hΓ]

end relabel

end PDisc

end GNW
end Source_DiscL2Core

section Source_TorusCylGlueFamOrient
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem fam_orient (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) : ∃ O, CD.FamOrient hMs hZ F O := by
  classical
  
  let st : (CA.disc.addApex CD.m' CD.c).Vertex → Prop :=
    fun v => ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ v = (CD.K hMs hZ).t j
  have hst_t : ∀ j : Fin (CD.m' + 1), st ((CD.K hMs hZ).t j) ↔ j.val < CD.Kk := by
    intro j
    constructor
    · rintro ⟨j', hj', h⟩
      obtain rfl := CD.fam_t_inj hMs hZ h
      exact hj'
    · intro h
      exact ⟨j, h, rfl⟩
  
  have hdeg1 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j ≠ j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 1 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact absurd h' hj
    · exact h
  have hdeg0 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j = j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 0 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact h
    · exact absurd hj h'
  have hdeg01 : ∀ j : Fin (CD.m' + 1),
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) ≤ 1 := by
    intro j
    have h := hF.deg_t j
    split_ifs at h <;> omega
  
  have hst : ∀ v, (CA.disc.addApex CD.m' CD.c).degIn F v = 1 →
      ∃ w, w ≠ v ∧ (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
        (CA.disc.addApex CD.m' CD.c).FReach F v w ∧ (st v ↔ ¬ st w) := by
    intro v hv
    have hex : ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := by
      by_contra hcon
      exact hF.deg_ne_one v (fun i hi => hcon ⟨i, hi⟩) hv
    obtain ⟨i, rfl⟩ := hex
    have hπi : CD.pairing.π i ≠ i := by
      intro h
      rw [hdeg0 i h] at hv
      omega
    refine ⟨(CD.K hMs hZ).t (CD.pairing.π i), fun h => hπi (CD.fam_t_inj hMs hZ h), ?_,
      hF.conn i, ?_⟩
    · apply hdeg1
      rw [CD.pairing.invol]
      exact Ne.symm hπi
    · rw [hst_t, hst_t]
      rcases Nat.lt_or_ge i.val CD.Kk with hi | hi
      · have := CD.pairing_high_low i hi
        constructor
        · intro _ h
          omega
        · intro _
          exact hi
      · have hi2 : CD.Kk + CD.e1 ≤ i.val ∧ i.val < 2 * CD.Kk + CD.e1 := by
          by_contra hc
          exact hπi ((CD.pairing_fix_iff i).2 (by omega))
        have := CD.pairing_low_high i hi2.1 hi2.2
        constructor
        · intro h
          omega
        · intro h
          exact absurd this h
  
  have hacyc : ∀ d ∈ F, ∃ w, (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
      (CA.disc.addApex CD.m' CD.c).FReach F ((CA.disc.addApex CD.m' CD.c).vert d) w := by
    intro d hd
    obtain ⟨i, hi⟩ := hF.noCycle d hd
    refine ⟨_, ?_, hi⟩
    have hpos : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t i) := by
      unfold CMap.degIn
      rw [Finset.card_pos]
      rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, _, e, he, _, hec⟩
      · exact ⟨d, Finset.mem_filter.2 ⟨hd, h.symm⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem e he, hec⟩⟩
    have h := hF.deg_t i
    split_ifs at h <;> omega
  obtain ⟨O, hOF, hOα, hOcnt⟩ :=
    (CA.disc.addApex CD.m' CD.c).exists_orientation F hF.α_mem hF.deg_le st hst hacyc
  refine ⟨O, ⟨hOF, hOα, ?_, ?_, ?_⟩⟩
  · 
    intro v hv hvt
    have h0 : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 := by
      have hs : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 ∨
          ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := hspan v hv
      rcases hs with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h2 : (CA.disc.addApex CD.m' CD.c).degIn F v = 2 := by
      have h1 := hF.deg_ne_one v hvt
      have := hF.deg_le v
      omega
    rw [(hOcnt v).1, (hOcnt v).2, ite_eq_left (Or.inl h2), ite_eq_left (Or.inl h2)]
    exact ⟨rfl, rfl⟩
  · 
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).1]
    by_cases hj : j.val < CD.Kk
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [ite_eq_left hj, ite_eq_left (Or.inr ⟨hdeg1 j hπ, (hst_t j).2 hj⟩)]
    · rw [ite_eq_right hj, ite_eq_right]
      rintro (h | ⟨_, h⟩)
      · have := hdeg01 j
        omega
      · exact hj ((hst_t j).1 h)
  · 
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).2]
    by_cases hj : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [ite_eq_left hj, ite_eq_left (Or.inr ⟨hdeg1 j hπ, fun h => by
        have := (hst_t j).1 h
        omega⟩)]
    · rw [ite_eq_right hj, ite_eq_right]
      rintro (h | ⟨h1, h⟩)
      · have := hdeg01 j
        omega
      · refine h ((hst_t j).2 ?_)
        by_contra hk
        have hπ : CD.pairing.π j = j := (CD.pairing_fix_iff j).2 (by omega)
        rw [hdeg0 j hπ] at h1
        omega

end CylDisc

end GNW.CMap
end Source_TorusCylGlueFamOrient

section Source_TorusCylGlueFamCount
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
theorem fam_count (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O) :
    M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' := by
  
  have hout : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_vl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_vl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hin : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.head d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_hl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_hl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  
  have hle : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card ≤ 1 ∧
      (A'.filter fun d => CA.disc.head d = x).card ≤ 1 := by
    intro x
    rw [hout, hin]
    by_cases ht : ∃ j, CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j
    · obtain ⟨j, hj⟩ := ht
      rw [hj, hO.term_out j, hO.term_in j]
      constructor <;> split_ifs <;> omega
    · push Not at ht
      have := hO.inner _ (CD.fam_ne_ω hMs hZ x) ht
      omega
  
  have hhigh : ∀ d ∈ A', CA.Split d → CA.High d := by
    intro d hd hs
    obtain ⟨j, hj⟩ := CD.split d hs
    have hmem : Sum.inl d ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O d).1 hd, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_out j] at hpos
    split_ifs at hpos with hjK
    · exact CD.high j hjK d hj
    · omega
  
  have hlow : ∀ e ∈ A', CA.Split (M.α e) → CA.Low (M.α e) := by
    intro e he hs
    obtain ⟨j, hj⟩ := CD.split (M.α e) hs
    have hmem : Sum.inl e ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O e).1 he, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_in j] at hpos
    split_ifs at hpos with hjK
    · exact CD.low j hjK.1 hjK.2 (M.α e) hj
    · omega
  
  have hcnt : ∀ v : M.Vertex, (A'.filter fun d => M.vert d = v).card = 1 ∧
      (A'.filter fun d => M.head d = v).card = 1 := by
    intro v
    obtain ⟨d0, rfl⟩ := M.vert_surjective v
    by_cases hs0 : CA.Split d0
    · constructor
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have hse : CA.Split e := (CA.split_iff_of_vert_eq he.2).2 hs0
          have hse' : CA.Split e' := (CA.split_iff_of_vert_eq he'.2).2 hs0
          have hv : CA.disc.vert e = CA.disc.vert e' :=
            CD.high_eq hse (hhigh e he.1 hse) (hhigh e' he'.1 hse') (he.2.trans he'.2.symm)
          exact Finset.card_le_one.1 (hle (CA.disc.vert e)).1 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv.symm⟩)
        · obtain ⟨d', hd'v, hH⟩ := CD.high_ex d0 hs0
          obtain ⟨j, hjK, hj⟩ := CD.high_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hH
          have h1 := hO.term_out j
          rw [ite_eq_left hjK] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          exact (CA.vert_eq_of_disc_vert_eq (hz.2.trans hj.symm)).trans hd'v
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have he2 : M.vert (M.α e) = M.vert d0 := he.2
          have he2' : M.vert (M.α e') = M.vert d0 := he'.2
          have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq he2).2 hs0
          have hse' : CA.Split (M.α e') := (CA.split_iff_of_vert_eq he2').2 hs0
          have hv : CA.disc.vert (M.α e) = CA.disc.vert (M.α e') :=
            CD.low_eq hse (hlow e he.1 hse) (hlow e' he'.1 hse') (he2.trans he2'.symm)
          have hv' : CA.disc.head e' = CA.disc.head e := hv.symm
          exact Finset.card_le_one.1 (hle (CA.disc.head e)).2 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv'⟩)
        · obtain ⟨d', hd'v, hL⟩ := CD.low_ex d0 hs0
          obtain ⟨j, hj1, hj2, hj⟩ := CD.low_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hL
          have h1 := hO.term_in j
          rw [ite_eq_left ⟨hj1, hj2⟩] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          have h2 : CA.disc.vert (M.α e) = CA.disc.vert d' := hz.2.trans hj.symm
          exact (CA.vert_eq_of_disc_vert_eq h2).trans hd'v
    · have hiff : ∀ e, M.vert e = M.vert d0 ↔ CA.disc.vert e = CA.disc.vert d0 := fun e =>
        ⟨fun h => (CA.disc_vert_eq_of_not_split hs0 h.symm).symm, CA.vert_eq_of_disc_vert_eq⟩
      have hiff' : ∀ e, M.head e = M.vert d0 ↔ CA.disc.head e = CA.disc.vert d0 := fun e =>
        hiff (M.α e)
      have hinner := hO.inner _ (CD.fam_ne_ω hMs hZ (CA.disc.vert d0)) (CD.fam_not_t hMs hZ hs0)
      constructor
      · rw [Finset.filter_congr (fun e _ => hiff e), hout]
        exact hinner.1
      · rw [Finset.filter_congr (fun e _ => hiff' e), hin]
        exact hinner.2
  refine ⟨⟨fun v => (hcnt v).1.le, fun v => (hcnt v).2.trans (hcnt v).1.symm,
    fun d hd hαd => ?_⟩, fun v => ?_, ⟨hhigh, hlow⟩⟩
  · have h1 := (hO.α_iff _ (hO.sub ((hA'O d).1 hd))).1 ((hA'O d).1 hd)
    rw [CMap.addApex_α_inl] at h1
    exact h1 ((hA'O (M.α d)).1 hαd)
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq (hcnt v).1.symm)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.1, hd.2⟩

end CylDisc

end GNW.CMap
end Source_TorusCylGlueFamCount
