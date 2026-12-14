import Conjectures.Erdos.P838.GeoSupport

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

theorem Chain.opposite_between {cap : Bool} {S : Finset Pt} (hS : Chain (!cap) S)
    {l b r : Pt} (hl : l ∈ S) (hb : b ∈ S) (hr : r ∈ S)
    (hlb : x l < x b) (hbr : x b < x r) :
    time cap l r < time cap l b ∧ time cap b r < time cap l r := by
  have h := time_between hlb hbr (hS l hl b hb r hr hlb hbr)
  simp only [time_not, neg_lt_neg_iff] at h
  exact ⟨h.1, h.2⟩

theorem StrictSupport.union_opposite {cap : Bool} {U V : Finset Pt} {l r a : Pt}
    (hU : Endpoints U l r) (hV : Endpoints V l r) (hchain : Chain (!cap) V)
    (hinj : Set.InjOn x ((U ∪ V : Finset Pt) : Set Pt))
    (h : StrictSupport cap U a) : StrictSupport cap (U ∪ V) a := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun b hb hba => ?_⟩
  rcases mem_union.mp hb with hbU | hbV
  · exact hm b hbU hba
  · have hlU : l ∈ U ∪ V := mem_union_left _ hU.1
    have hrU : r ∈ U ∪ V := mem_union_left _ hU.2.1
    by_cases hbl : b = l
    · exact hm b (hbl ▸ hU.1) hba
    by_cases hbr : b = r
    · exact hm b (hbr ▸ hU.2.1) hba
    have hlb : x l < x b := lt_of_le_of_ne (hV.2.2 b hbV).1 (hinj.ne hlU hb (fun he => hbl he.symm))
    have hbr' : x b < x r := lt_of_le_of_ne (hV.2.2 b hbV).2 (hinj.ne hb hrU hbr)
    obtain ⟨htl, htr⟩ := hchain.opposite_between hV.1 hbV hV.2.1 hlb hbr'
    have hmle (v : Pt) (hv : v ∈ U) : altitude cap m a ≤ altitude cap m v := by
      by_cases h : v = a
      · subst v
        exact le_rfl
      · exact (hm v hv h).le
    by_cases hlm : m ≤ time cap l r
    · exact (hmle l hU.1).trans_lt ((altitude_lt_iff hlb).mpr (hlm.trans_lt htl))
    · exact (hmle r hU.2.1).trans_lt ((altitude_lt_iff_rev hbr').mpr (htr.trans (lt_of_not_ge hlm)))

theorem boundary_union_eq {cap : Bool} {U V : Finset Pt} {l r : Pt}
    (hU : Endpoints U l r) (hV : Endpoints V l r) (hcU : Chain cap U) (hcV : Chain (!cap) V)
    (hinj : Set.InjOn x ((U ∪ V : Finset Pt) : Set Pt)) :
    boundary cap (U ∪ V) = U := by
  ext b
  constructor
  · intro hb
    obtain ⟨hb, m, hm⟩ := mem_boundary.mp hb
    by_contra hbU
    have hbV := (mem_union.mp hb).resolve_left hbU
    have hl : l ∈ U ∪ V := mem_union_left _ hU.1
    have hr : r ∈ U ∪ V := mem_union_left _ hU.2.1
    have hlb : l ≠ b := fun he => hbU (he ▸ hU.1)
    have hrb : r ≠ b := fun he => hbU (he ▸ hU.2.1)
    have h₁ : x l < x b := lt_of_le_of_ne (hV.2.2 b hbV).1 (hinj.ne hl hb hlb)
    have h₂ : x b < x r := lt_of_le_of_ne (hV.2.2 b hbV).2 (hinj.ne hb hr hrb.symm)
    have hi := ((altitude_lt_iff_rev h₁).mp (hm l hl hlb)).trans
      ((altitude_lt_iff h₂).mp (hm r hr hrb))
    have hd := hcV l hV.1 b hbV r hV.2.1 h₁ h₂
    simp only [time_not, neg_lt_neg_iff] at hd
    exact hi.asymm hd
  · intro hb
    have hinjU : Set.InjOn x (U : Set Pt) :=
      hinj.mono (fun _ ha => mem_union_left _ ha)
    exact mem_boundary.mpr ⟨mem_union_left _ hb,
      (hcU.strictSupport hinjU hb).union_opposite hU hV hcV hinj⟩

theorem chain_union_boundaries {U V : Finset Pt} {l r : Pt}
    (hU : Endpoints U l r) (hV : Endpoints V l r) (hcU : Chain true U) (hcV : Chain false V)
    (hinj : Set.InjOn x ((U ∪ V : Finset Pt) : Set Pt)) :
    boundary true (U ∪ V) = U ∧ boundary false (U ∪ V) = V := by
  refine ⟨boundary_union_eq hU hV hcU hcV hinj, ?_⟩
  rw [union_comm] at hinj ⊢
  exact boundary_union_eq hV hU hcV hcU hinj

theorem chain_union_convexPos {U V : Finset Pt} {l r : Pt}
    (hU : Endpoints U l r) (hV : Endpoints V l r) (hcU : Chain true U) (hcV : Chain false V)
    (hinj : Set.InjOn x ((U ∪ V : Finset Pt) : Set Pt)) : ConvexPos (U ∪ V) := by
  obtain ⟨hcap, hcup⟩ := chain_union_boundaries hU hV hcU hcV hinj
  intro a ha
  rcases mem_union.mp ha with haU | haV
  · rw [← hcap] at haU
    exact (mem_boundary.mp haU).2.not_mem_convexHull
  · rw [← hcup] at haV
    exact (mem_boundary.mp haV).2.not_mem_convexHull

theorem ConvexPos.exists_chains {S : Finset Pt} (hS : ConvexPos S) (hn : S.Nonempty)
    (hinj : Set.InjOn x (S : Set Pt)) :
    ∃ U V l r, Endpoints U l r ∧ Endpoints V l r ∧ Chain true U ∧ Chain false V ∧ U ∪ V = S := by
  obtain ⟨l, r, hlr⟩ := exists_endpoints hn
  exact ⟨boundary true S, boundary false S, l, r, hlr.boundary hinj true, hlr.boundary hinj false,
    boundary_chain true S, boundary_chain false S, hS.boundary_union hinj⟩

theorem boundary_mem_chains {P S : Finset Pt} (hs : S ⊆ P) (hn : S.Nonempty)
    (hinj : Set.InjOn x (S : Set Pt)) (cap : Bool) :
    boundary cap S ∈ chains cap P := by
  obtain ⟨_, _, h⟩ := exists_endpoints hn
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ ha => hs (mem_boundary.mp ha).1),
    ⟨_, (h.boundary hinj cap).1⟩, boundary_chain cap S⟩

theorem numConvex_le_prodCount_add_one {P : Finset Pt} (hinj : Set.InjOn x (P : Set Pt)) :
    numConvex P ≤ prodCount P + 1 := by
  let A := P.powerset.filter ConvexPos
  let B := chains true P ×ˢ chains false P
  have he : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [ConvexPos]⟩
  have hcount : (A.erase ∅).card ≤ B.card := by
    apply card_le_card_of_injOn (fun S => (boundary true S, boundary false S))
    · intro S hS
      obtain ⟨hne, hS⟩ := mem_erase.mp hS
      have hsub := mem_powerset.mp (mem_filter.mp hS).1
      have hinjS : Set.InjOn x (S : Set Pt) := hinj.mono hsub
      have hn := nonempty_iff_ne_empty.mpr hne
      exact mem_product.mpr ⟨boundary_mem_chains hsub hn hinjS true, boundary_mem_chains hsub hn hinjS false⟩
    · intro S hS T hT hST
      have hSm := mem_filter.mp (mem_erase.mp hS).2
      have hTm := mem_filter.mp (mem_erase.mp hT).2
      rw [← hSm.2.boundary_union (hinj.mono (mem_powerset.mp hSm.1)),
        ← hTm.2.boundary_union (hinj.mono (mem_powerset.mp hTm.1))]
      exact congrArg (fun e : Finset Pt × Finset Pt => e.1 ∪ e.2) hST
  rw [card_erase_of_mem he, card_product] at hcount
  change A.card ≤ prodCount P + 1
  unfold prodCount
  omega

theorem card_chains_le_numConvex {P : Finset Pt} (hinj : Set.InjOn x (P : Set Pt)) (cap : Bool) :
    (chains cap P).card ≤ numConvex P := by
  apply card_le_card
  intro S hS
  obtain ⟨hsub, _, hc⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hsub, hc.convexPos (hinj.mono (mem_powerset.mp hsub))⟩

end Erdos838
