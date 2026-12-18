import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part008
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part020
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part022
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part026
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part030
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part064
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFoldHA
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 

 
lemma ha_exists_high (d : D) (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ M.vert (CD.c (-j)) = M.vert d := by
  obtain ⟨d', hd'v, hd'H⟩ := CD.high_ex d hd
  have hs' : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
  obtain ⟨j, hj⟩ := CD.split d' hs'
  refine ⟨j, ?_, (CA.vert_eq_of_disc_vert_eq hj).symm.trans hd'v⟩
  by_contra hjK
  push Not at hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h1 | h1
  · exact (CD.mixed j (Or.inl ⟨hjK, h1⟩) d' hj).1 hd'H
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h2 | h2
  · exact CylArc.lk_not_high_low hs' hd'H (CD.low j h1 h2 d' hj)
  · exact (CD.mixed j (Or.inr h2) d' hj).1 hd'H

 
theorem ha_Kk_eq (hS : S.IsSimple) :
    CD.Kk = n + 1 + (Finset.univ.filter fun k : Fin (CA.m + 1) =>
      ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card := by
  classical
  have hKle : CD.Kk ≤ CD.m' + 1 := by have := CD.hn; omega
  let g : Fin CD.Kk → M.Vertex := fun i =>
    M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))))
  have hginj : Injective g := by
    intro i i' h
    have h1 := CD.high_all ⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ i.isLt
      (CD.c (-(⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ : Fin (CD.m' + 1)))) h.symm
      (CD.high ⟨i'.val, lt_of_lt_of_le i'.isLt hKle⟩ i'.isLt _ rfl)
    have h2 := neg_injective (CD.hcv h1)
    exact Fin.ext (congrArg Fin.val h2).symm
  set U := Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
    with hUdef
  have hU : (U.image fun k => M.vert (CA.arc.inC k)).card = U.card := by
    apply Finset.card_image_of_injOn
    intro k hk k' hk' h
    have hk1 : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
    have hc : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
      (VFCurve.cut_vert_eq_iff_of_not hk1 _).2 h
    exact CA.simple.1 hc
  have hdisj : Disjoint (Finset.univ.image S.vertex) (U.image fun k => M.vert (CA.arc.inC k)) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.1 hv'
    exact (Finset.mem_filter.1 hk).2 i hki
  have heq : Finset.univ.image g =
      Finset.univ.image S.vertex ∪ U.image fun k => M.vert (CA.arc.inC k) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rcases CD.term_split (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1))) with
        ⟨i0, hi0⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨i0, hi0.symm⟩
      · have hv : M.vert (CD.c (-(⟨i.val, lt_of_lt_of_le i.isLt hKle⟩ : Fin (CD.m' + 1)))) =
            M.vert (CA.arc.inC k) :=
          VFCurve.vert_eq_of_cut_vert_eq (S := S)
            (show S.cut.vert _ = S.cut.vert (CA.arc.inC k) from hk)
        by_cases hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i
        · exact Or.inr ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkS⟩, hv.symm⟩
        · push Not at hkS
          obtain ⟨i0, hi0⟩ := hkS
          exact Or.inl ⟨i0, (hv.trans hi0).symm⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (S.inC i) (Or.inl ⟨i, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
      · obtain ⟨j, hj, hjv⟩ := CD.ha_exists_high (CA.arc.inC k) (Or.inr ⟨k, rfl⟩)
        exact ⟨⟨j.val, hj⟩, hjv⟩
  have h1 := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hS.1, Finset.card_univ,
    Fintype.card_fin, hU] at h1
  exact h1

 

 
def haAK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩

lemma mem_haAK_inl {A : Finset D} {z : D} : Sum.inl z ∈ CD.haAK A ↔ z ∈ A ∨ M.α z ∈ A := by
  simp only [haAK, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk, Sum.inl.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨a, ha, rfl⟩
    · exact Or.inl hw
    · right; rw [M.α_α']; exact ha
  · rintro (h | h)
    · exact ⟨z, Or.inl h, rfl⟩
    · exact ⟨z, Or.inr ⟨M.α z, h, M.α_α' z⟩, rfl⟩

lemma exists_inl_of_mem_haAK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)}
    (hx : x ∈ CD.haAK A) : ∃ z, x = Sum.inl z := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
  exact ⟨z, rfl⟩

end CylDisc

namespace CylArc

variable (CA : CylArc S)

 
def haOut (A : Finset D) (d0 : D) : Finset D := A.filter fun z => CA.disc.vert z = CA.disc.vert d0

 
def haIn (A : Finset D) (d0 : D) : Finset D :=
  A.filter fun e => CA.disc.vert (M.α e) = CA.disc.vert d0

variable {CA}

 
lemma ha_cnt_not_split {A : Finset D} (hA : M.IsFamily A) {d0 : D} (h0 : ¬ CA.Split d0) :
    (CA.haOut A d0).card = (CA.haIn A d0).card ∧ (CA.haOut A d0).card ≤ 1 := by
  have e1 : CA.haOut A d0 = A.filter fun z => M.vert z = M.vert d0 := by
    unfold haOut
    exact Finset.filter_congr fun z _ => CylArc.lk_disc_vert_iff_of_not_split h0 z
  have e2 : CA.haIn A d0 = A.filter fun e => M.head e = M.vert d0 := by
    unfold haIn
    exact Finset.filter_congr fun e _ => CylArc.lk_disc_vert_iff_of_not_split h0 (M.α e)
  rw [e1, e2]
  exact ⟨(hA.in_eq_out _).symm, hA.out_le _⟩

end CylArc

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
lemma ha_deg {A : Finset D} (hA : M.IsFamily A) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).card + (CA.haIn A d0).card := by
  classical
  have e : (CD.haAK A).filter (fun x => (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (CA.haIn A d0).image (fun e => Sum.inl (M.α e)) := by
    ext x
    rcases x with z | p
    · rw [Finset.mem_filter, mem_haAK_inl, lk_vert_inl, Finset.mem_union, Finset.mem_map,
        Finset.mem_image]
      simp only [CylArc.haOut, CylArc.haIn, Finset.mem_filter, Function.Embedding.coeFn_mk, Sum.inl.injEq]
      constructor
      · rintro ⟨hz | hz, hv⟩
        · exact Or.inl ⟨z, ⟨hz, hv⟩, rfl⟩
        · refine Or.inr ⟨M.α z, ⟨hz, ?_⟩, M.α_α' z⟩
          rw [M.α_α']; exact hv
      · rintro (⟨w, ⟨hw, hv⟩, rfl⟩ | ⟨w, ⟨hw, hv⟩, rfl⟩)
        · exact ⟨Or.inl hw, hv⟩
        · refine ⟨Or.inr ?_, hv⟩
          rw [M.α_α']; exact hw
    · rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_image]
      simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false,
        iff_false, not_and]
      intro hx
      obtain ⟨z, hz⟩ := CD.exists_inl_of_mem_haAK hx
      cases hz
  have hdisj : Disjoint ((CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((CA.haIn A d0).image
        (fun e => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hx'
    simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at hwz
    subst hwz
    exact hA.α_not_mem w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hz).1
  have hinj : Injective (fun e : D => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool))) :=
    fun a b h => M.α.injective (Sum.inl_injective h)
  show ((CD.haAK A).filter _).card = _
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_image_of_injective _ hinj]

 
lemma ha_cnt_term {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d0 : D}
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j))) :
    (CA.haOut A d0).card + (CA.haIn A d0).card = if CD.pairing.π j = j then 0 else 1 := by
  classical
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  have h0 : CA.Split d0 := CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))
  have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
  have hfix := CD.pairing_fix_iff' j
  have hjlt := j.isLt
  have hn := CD.hn
  rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
  · 
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
      (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
    have hout : CA.haOut A d0 = {d1} := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, hzv⟩
        exact hA.out_unique hzA hd1A ((CA.vert_eq_of_disc_vert_eq hzv).trans hd1v.symm)
      · rintro rfl
        exact ⟨hd1A, hd1⟩
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      have hh := CD.high j hjH (M.α e) (hev.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hev.symm h0) hh (hLo heA)
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
  · 
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inl ⟨hjH, hjM⟩)
    rw [hout, hin, if_pos hf]
    simp
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
  · 
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
    have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
      (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      have hl := CD.low j hjM hjL z (hzv.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hzv.symm h0) (hHi hzA) hl
    have hin : CA.haIn A d0 = {e1} := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heA, hev⟩
        exact hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)
      · rintro rfl
        exact ⟨he1A, he1⟩
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  · 
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inr hjL) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inr hjL)
    rw [hout, hin, if_pos hf]
    simp

lemma ha_two_cases {α : Type*} {x y a b k : α} (hab : a ≠ b) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hk : k = x ∨ k = y) : k = a ∨ k = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all

lemma ha_svNat_eq {K e1 : ℕ} (he1 : e1 ≤ 1) (j : ℕ) : (svNat K e1 j : ℤ) = stripVal K e1 j := by
  unfold svNat stripVal
  split_ifs <;> omega

 

 
theorem ha_main {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hmeet : ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w)) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.haAK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.haAK A) := by
  classical
  
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  have ht : ∀ i : Fin (CD.K hMs hZ).n, (CD.K hMs hZ).t i =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
    intro i
    show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
    rw [htD, head, addApex_α_inr, Bool.not_true]
    exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
  
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.val_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) % (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  
  have hP : ∀ i, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    refine ⟨β - u, (hstr _ _).2 ?_, (hstr _ _).2 ?_⟩
    · rw [sub_sub_cancel]; exact hu1
    · rw [sub_sub_cancel]; exact hu2
  
  have hflowA : ∀ z : D,
      (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) (Sum.inl z) = M.flow A z := by
    intro z
    show ind (CD.lkA A) (Sum.inl z) - ind (CD.lkA A) (Sum.inl (M.α z)) =
      (if z ∈ A then 1 else 0) - (if M.α z ∈ A then 1 else 0)
    simp only [CMap.ind, mem_lkA_inl]
  have hfz : ∀ z : D, -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z := by
    intro z
    have h := hb (Sum.inl z)
    rw [hflowA] at h
    have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
    rw [hα] at h
    linarith
  have hvω : ∀ z : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl z) ≠ (CD.K hMs hZ).ω :=
    fun z h => CD.lk_vert_inr_true 0 z h.symm
  have hkey : ∀ u t : ℤ, (u ≠ u + t ↔ t ≠ 0) := by
    intro u t
    constructor
    · intro h h'; apply h; omega
    · intro h h'; apply h; omega
  have hFf : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
      (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
      (x ∈ CD.haAK A ↔ -b ((CA.disc.addApex CD.m' CD.c).face x) ≠
        -b ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x))) := by
    intro x hx1 hx2
    rcases x with z | ⟨i, _ | _⟩
    · rw [mem_haAK_inl]
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, hfz z, hkey]
      have hnb : ¬ (z ∈ A ∧ M.α z ∈ A) := fun h => hA.α_not_mem z h.1 h.2
      unfold CMap.flow
      by_cases h1 : z ∈ A <;> by_cases h2 : M.α z ∈ A <;> simp [h1, h2] at hnb ⊢
    · exact absurd (CA.disc.addApex_head_inr_false i) hx2
    · exact absurd (CA.disc.addApex_vert_inr_true i) hx1
  
  have hterm : ∀ u : D, CA.Split u → ∃ i : Fin (CD.K hMs hZ).n,
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl u) = (CD.K hMs hZ).t i := by
    intro u hu
    obtain ⟨j, hj⟩ := CD.split u hu
    refine ⟨Fin.cast hKn.symm j, ?_⟩
    rw [ht]
    exact (CD.lk_vert_inl _ _).2 hj
  have hreach : ∀ w ∈ A, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i) := by
    intro w hw
    obtain ⟨t0, ht0⟩ := hmeet w hw
    have key : ∀ s : ℕ, (∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i)) ∨
        (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl ((M.famNext A)^[s] w))) := by
      intro s
      induction s with
      | zero => exact Or.inr Relation.ReflTransGen.refl
      | succ s ih =>
        rcases ih with h | h
        · exact Or.inl h
        · have huA : (M.famNext A)^[s] w ∈ A := hA.famNext_iterate_mem hw s
          have hstep : (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl (M.α ((M.famNext A)^[s] w)))) :=
            h.tail ⟨Sum.inl ((M.famNext A)^[s] w), (CD.mem_haAK_inl).2 (Or.inl huA), rfl, rfl⟩
          by_cases hsp : CA.Split (M.α ((M.famNext A)^[s] w))
          · obtain ⟨i, hi⟩ := hterm _ hsp
            exact Or.inl ⟨i, hi ▸ hstep⟩
          · right
            rw [Function.iterate_succ_apply']
            have hv : M.vert (M.α ((M.famNext A)^[s] w)) =
                M.vert (M.famNext A ((M.famNext A)^[s] w)) := (hA.vert_famNext huA).symm
            have hd := CA.disc_vert_eq_of_not_split hsp hv
            rw [← (CD.lk_vert_inl _ _).2 hd]
            exact hstep
    rcases key t0 with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hterm _ ht0
      exact ⟨i, hi ▸ h⟩
  
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) = 0 := by
    show ((CD.haAK A).filter _).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
    exact fun h => CD.lk_vert_inr_true 0 z h.symm
  refine ⟨fun F => -b F, -β, ?_, hfz, ?_, hFf, ?_⟩
  · 
    intro c c' hcc hcω
    have := hLip c c' hcc hcω
    show |-b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
      -b ((CA.disc.addApex CD.m' CD.c).cornerFace c')| ≤ 1
    rw [show -b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
        -b ((CA.disc.addApex CD.m' CD.c).cornerFace c') =
        -(b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
          b ((CA.disc.addApex CD.m' CD.c).cornerFace c')) by ring, abs_neg]
    exact this
  · 
    intro j
    show -b ((CD.K hMs hZ).gap j) = _
    rw [hval' j, ha_svNat_eq CD.he1]
    ring
  · 
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, mem_haAK_inl, M.α_α']
      rcases (CD.mem_haAK_inl).1 hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      exact hvω z
    · intro v
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · obtain ⟨j, hj⟩ := CD.split d0 h0
          rw [CD.ha_cnt_term hτ hA hSN hpos hj]
          split_ifs <;> omega
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      rw [ht i, CD.ha_deg hA, CD.ha_cnt_term hτ hA hSN hpos (j := Fin.cast hKn i) rfl]
      rfl
    · intro v hv
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · exfalso
          obtain ⟨i, hi⟩ := hterm d0 h0
          exact hv i hi
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      by_cases hπ : CD.pairing.π i = i
      · rw [hπ]; exact Relation.ReflTransGen.refl
      · obtain ⟨t, hi, hπi⟩ := hP i hπ
        have honly : ∀ k, (CD.K hMs hZ).Straddles b t k → k = i ∨ k = CD.pairing.π i := by
          intro k hk
          rcases hcount t with h0 | h2
          · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
          · obtain ⟨x, y, -, hs⟩ := Finset.card_eq_two.1 h2
            have mem : ∀ z, (CD.K hMs hZ).Straddles b t z → z = x ∨ z = y := by
              intro z hz
              have hz' : z ∈ Finset.univ.filter ((CD.K hMs hZ).Straddles b t) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
              rw [hs] at hz'
              simpa using hz'
            exact ha_two_cases (Ne.symm hπ) (mem _ hi) (mem _ hπi) (mem _ hk)
        have hR := (CD.K hMs hZ).layer_fReach hLip (Ne.symm hπ) hi hπi honly
        refine (CA.disc.addApex CD.m' CD.c).fReach_mono ?_ hR
        intro x hx
        obtain ⟨h1, h2, h3⟩ := (CD.K hMs hZ).mem_layer.1 hx
        refine (hFf x h1 h2).2 ?_
        unfold Disc.IsStep at h3
        intro h
        omega
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      rcases (CD.mem_haAK_inl).1 hx with hz | hz
      · exact hreach z hz
      · obtain ⟨i, hi⟩ := hreach (M.α z) hz
        exact ⟨i, Relation.ReflTransGen.head ⟨Sum.inl z, hx, rfl, rfl⟩ hi⟩

end CylDisc

 

namespace CylDisc

 
theorem ha_meet_of_cyc {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (CA : CylArc S) :
    ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w) := by
  classical
  intro w hw
  have hCm : M.famCycle A w ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨w, hw, rfl⟩
  obtain ⟨hCcyc, -⟩ := hA.mem_famCycles hCm
  have hCf : M.IsFamily (M.famCycle A w) := hCcyc.isFamily
  suffices h : ∃ e ∈ M.famCycle A w, ∃ i, M.vert e = S.vertex i by
    obtain ⟨e, he, i, hi⟩ := h
    obtain ⟨-, t, ht⟩ := IsFamily.mem_famCycle.1 he
    exact ⟨t, Or.inl ⟨i, by rw [ht]; exact hi⟩⟩
  by_contra hno
  push Not at hno
  have hcr := hτ.1 n S (M.famCycle A w) hCf.balanced
  unfold VFCurve.crossing at hcr
  have hz : ∀ i, ∀ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 := by
    intro i d hd
    have hdv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
    have h1 : d ∉ M.famCycle A w := fun h => hno d h i hdv
    have h2 : M.α d ∉ M.famCycle A w := by
      intro h
      have hin := hCf.in_eq_out (S.vertex i)
      have hpos : 0 < ((M.famCycle A w).filter fun x => M.head x = S.vertex i).card := by
        refine Finset.card_pos.2 ⟨M.α d, Finset.mem_filter.2 ⟨h, ?_⟩⟩
        show M.vert (M.α (M.α d)) = S.vertex i
        rw [M.α_α']; exact hdv
      have hzero : ((M.famCycle A w).filter fun x => M.vert x = S.vertex i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact hno x hx i
      omega
    unfold CMap.flow
    rw [if_neg h1, if_neg h2, sub_zero]
  have hsum0 : ∑ i, ∑ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d hd => hz i d hd
  rw [hsum0, hcyc _ hCm] at hcr
  have hclsA : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hk : det (τ.cls A) (τ.curveCls S) =
      ((M.famCycles A).card : ℤ) * det a (τ.curveCls S) := by
    rw [hclsA]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hk, ← hcr, mul_zero] at hSN
  omega

end CylDisc

end GNW.CMap
end Source_TorusFoldHA

section Source_TorusFoldHB
open Equiv Function


namespace GNW.CMap

 

section Corner

variable {E : Type*} [Fintype E] [DecidableEq E]

 

theorem hb_abs_corner_sub_le (N : CMap E) (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex} (x₀ : E)
    (hx₀ : N.vert x₀ = v)
    (hf : ∀ x, N.vert x = v → x ≠ x₀ → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  have hstep : ∀ y, b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
    intro y; rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
  have hpot : ∀ k, b (N.cornerFace ((N.σ ^ k) x₀)) =
      b (N.cornerFace x₀) + ∑ t ∈ Finset.range k, -f ((N.σ ^ (t + 1)) x₀) :=
    fun k => potential_pow' (π := N.σ) (h := fun x => -f x)
      (G := fun y => b (N.cornerFace y)) hstep k x₀
  have hvp : ∀ k, N.vert ((N.σ ^ k) x₀) = v := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
  
  have hbound : ∀ T : Finset E, (∀ x ∈ T, N.vert x = v ∧ x ≠ x₀) → |∑ x ∈ T, f x| ≤ 1 := by
    intro T hT
    have hpt : ∀ x ∈ T,
        f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
      intro x hx
      rcases hf x (hT x hx).1 (hT x hx).2 with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hp x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hq x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    rw [abs_le]
    constructor <;> omega
  have key : ∀ k k', k' ≤ k → (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) →
      (∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀) →
      |b (N.cornerFace ((N.σ ^ k) x₀)) - b (N.cornerFace ((N.σ ^ k') x₀))| ≤ 1 := by
    intro k k' hkk h1 h2
    rw [hpot k, hpot k', ← Finset.sum_range_add_sum_Ico _ hkk]
    simp only [Finset.sum_neg_distrib]
    rw [show ∀ a b c : ℤ, a + (-b + -c) - (a + -b) = -c from fun a b c => by ring, abs_neg]
    have e2 : ∑ t ∈ Finset.Ico k' k, f ((N.σ ^ (t + 1)) x₀) =
        ∑ x ∈ (Finset.Ico k' k).image (fun t => (N.σ ^ (t + 1)) x₀), f x := by
      rw [Finset.sum_image]
      intro s hs t ht hst
      simp only [Finset.coe_Ico, Set.mem_Ico] at hs ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h2 s t hlt ht.2 hst
      · exact h2 t s hlt hs.2 hst.symm
    rw [e2]
    apply hbound
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ht
    exact ⟨hvp _, h1 t ht.2⟩
  have hgood : ∀ y, N.vert y = v → ∃ k, (N.σ ^ k) x₀ = y ∧ (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) ∧
      ∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀ := by
    intro y hy
    have hex : ∃ k : ℕ, (N.σ ^ k) x₀ = y :=
      ((N.vert_eq_iff x₀ y).1 (hx₀.trans hy.symm)).exists_nat_pow_eq
    have hback : ∀ p, 0 < p → p ≤ Nat.find hex → (N.σ ^ p) x₀ ≠ x₀ := by
      intro p hp0 hpk heq
      apply Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
      have h1 : (N.σ ^ Nat.find hex) x₀ = (N.σ ^ (Nat.find hex - p)) ((N.σ ^ p) x₀) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpk]
      rw [heq] at h1
      rw [← h1]
      exact Nat.find_spec hex
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => hback (t + 1) (by omega) (by omega), ?_⟩
    intro s t hst ht heq
    apply hback (t - s) (by omega) (by omega)
    apply (N.σ ^ (s + 1)).injective
    rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← heq]
  obtain ⟨k, hk, hk1, hk2⟩ := hgood c hc
  obtain ⟨k', hk', hk1', hk2'⟩ := hgood c' hc'
  rcases le_total k' k with h | h
  · have := key k k' h hk1 hk2
    rwa [hk, hk'] at this
  · have := key k' k h hk1' hk2'
    rw [hk, hk'] at this
    rwa [abs_sub_comm]

end Corner

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 

 
lemma hb_sum_sector {τ : M.TorusCoords} (hτ : τ.IsGood) {C : Finset D} (hC : M.IsFamily C)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls C) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow C d = 1 := by
  classical
  obtain ⟨⟨d0, hd0C, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hC S hSN i
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (S.sector i).filter (· ∈ C) = {d0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hds, hdC⟩
      exact hC.out_unique hdC hd0C
        ((VFCurve.mem_sector_vert hds).trans (VFCurve.mem_sector_vert hd0s).symm)
    · rintro rfl
      exact ⟨hd0s, hd0C⟩
  have h2 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hds hαd
    have := hin (M.α d) hαd (by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']
      exact VFCurve.mem_sector_vert hds)
    rw [M.α_α'] at this
    exact this hds
  rw [h1, h2]
  simp

 
lemma hb_sum_vertex {C : Finset D} (hC : M.IsFamily C) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow C d = 0 :=
  (M.balanced_iff_balancedN C).1 hC.balanced v

 

 


lemma hb_arc_step {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (CA : CylArc S)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S)) (hpos : CA.APos A)
    (g : S.cut.Face → ℤ)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (k : Fin (CA.m + 1)) :
    g (S.cut.cornerFace (CA.arc.inC k)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
  classical
  have hex : ∃ t : ℕ, (S.cut.σ ^ t) (CA.arc.inC k) = CA.arc.outC k :=
    (CA.arc.same_vertex k).exists_nat_pow_eq
  obtain ⟨T, hTe, hTmin⟩ : ∃ T, (S.cut.σ ^ T) (CA.arc.inC k) = CA.arc.outC k ∧
      ∀ t < T, (S.cut.σ ^ t) (CA.arc.inC k) ≠ CA.arc.outC k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      apply CA.arc.ne k
      rw [h, pow_zero, Perm.one_apply] at hTe
      exact hTe
    · exact h
  have hpot : g (S.cut.cornerFace (CA.arc.outC k)) = g (S.cut.cornerFace (CA.arc.inC k)) +
      ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    rw [← hTe]
    exact potential_pow' (π := S.cut.σ) (h := fun x => M.flow A x - M.flow B x)
      (G := fun y => g (S.cut.cornerFace y)) hg T _
  have hvert : ∀ s, S.cut.vert ((S.cut.σ ^ s) (CA.arc.inC k)) = CA.arc.vertex k := by
    intro s
    induction s with
    | zero => rw [pow_zero, Perm.one_apply]; rfl
    | succ s ih => rw [pow_succ', Perm.mul_apply, S.cut.vert_σ, ih]
  have hsec : ∀ x, x ∈ CA.sector k ↔ ∃ s < T, (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = x := by
    intro x
    simp only [CylArc.sector, sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj0, rfl, hj⟩
      refine ⟨j - 1, ?_, by rw [Nat.sub_add_cancel hj0]⟩
      by_contra hjT
      exact hj T hT0 (by omega) hTe
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + 1, Nat.succ_pos s, rfl, fun j' _ hj' => hTmin j' (by omega)⟩
  have aux : ∀ s t, s < t → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ≠ (S.cut.σ ^ (t + 1)) (CA.arc.inC k) := by
    intro s t hst ht h
    have h1 : (S.cut.σ ^ (t - s)) (CA.arc.inC k) = CA.arc.inC k := by
      apply (S.cut.σ ^ (s + 1)).injective
      rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← h]
    apply hTmin (T - (t - s)) (by omega)
    have h2 : (S.cut.σ ^ T) (CA.arc.inC k) =
        (S.cut.σ ^ (T - (t - s))) ((S.cut.σ ^ (t - s)) (CA.arc.inC k)) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1] at h2
    rw [← h2]
    exact hTe
  have hinj : ∀ s t, s < T → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = (S.cut.σ ^ (t + 1)) (CA.arc.inC k) → s = t := by
    intro s t hs ht h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux s t hlt ht h
    · exact aux t s hlt hs h.symm
  
  have hnoin : ∀ s < T, M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) ∉ A := by
    intro s hs hαA
    have hys : (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ CA.sector k := (hsec _).2 ⟨s, hs, rfl⟩
    have hhead : S.cut.head (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) = CA.arc.vertex k := by
      show S.cut.vert (M.α (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)))) = CA.arc.vertex k
      rw [M.α_α']
      exact hvert (s + 1)
    exact hpos.2.1 k _ hαA hhead (by rw [M.α_α']; exact hys)
  
  have hcard : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤
      ((Finset.range T).filter (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card := by
    have hB1 : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter, Finset.mem_range] at hs ht
      refine hinj s t hs.1 ht.1 (hB.out_unique hs.2 ht.2 ?_)
      exact VFCurve.vert_eq_of_cut_vert_eq ((hvert (s + 1)).trans (hvert (t + 1)).symm)
    rcases Nat.eq_zero_or_pos ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card with h0 | hp0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 hp0
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hxv := hvert (s + 1)
      obtain ⟨d', hd'A, hd'v⟩ : ∃ d' ∈ A, S.cut.vert d' = CA.arc.vertex k := by
        by_cases hon : ∃ i, M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) = S.vertex i
        · obtain ⟨i, hi⟩ := hon
          have hxs := (TorusCoords.tight_local hτ hB S hSNB i).2.1 _ hs.2 hi
          obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
          exact ⟨d', hd'A, (((VFCurve.cut_vert_eq_outC_iff hS i d').2 hd's).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 hxs).symm).trans hxv⟩
        · push_neg at hon
          have hM : M.vert (CA.arc.inC k) = M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) :=
            VFCurve.vert_eq_of_cut_vert_eq hxv.symm
          exact hpos.2.2 k (fun i h => hon i (hM.symm.trans h))
      obtain ⟨s', hs', hs'e⟩ := (hsec d').1 (hpos.1 k d' hd'A hd'v)
      have h1 : 1 ≤ ((Finset.range T).filter
          (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card :=
        Finset.card_pos.2 ⟨s', Finset.mem_filter.2 ⟨Finset.mem_range.2 hs', by rw [hs'e]; exact hd'A⟩⟩
      omega
  have hle : ∀ s ∈ Finset.range T,
      ((if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A then (1 : ℤ) else 0) -
        (if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B then (1 : ℤ) else 0)) ≤
      M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) := by
    intro s hs
    have hnA := hnoin s (Finset.mem_range.1 hs)
    unfold CMap.flow
    rw [if_neg hnA]
    split_ifs <;> omega
  have hsum : 0 ≤ ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    refine le_trans ?_ (Finset.sum_le_sum hle)
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact sub_nonneg.2 (by exact_mod_cast hcard)
  rw [hpot]
  linarith

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 

 
lemma hb_face_step (hS : S.IsSimple) {w : D} (hw : ∀ j, w ≠ M.α (CD.c j)) :
    S.cut.face (CA.disc.φ w) = S.cut.face w := by
  obtain ⟨-, harc, -⟩ := CD.order hS
  have h1 : ∀ k, M.α w ≠ CA.arc.inC k ∧ M.α w ≠ CA.arc.outC k := by
    intro k
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := harc k
    exact ⟨fun h => hw j (by rw [hj, ← h, M.α_α']), fun h => hw j' (by rw [hj', ← h, M.α_α'])⟩
  have h2 : CA.disc.φ w = S.cut.φ w := by
    rw [φ_apply, φ_apply]
    exact VFArc.cut_σ_of_ne (A := CA.arc) h1
  rw [h2, face_φ]

 
lemma hb_face_firstHit (hS : S.IsSimple) {z : D} {j : Fin (CD.m' + 1)} {k : ℕ}
    (h : CA.disc.FirstHitAt CD.c z j k) : S.cut.face z = S.cut.face (M.α (CD.c j)) := by
  have key : ∀ t ≤ k, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (h.2 t (by omega)), ih (by omega)]
  calc S.cut.face z = S.cut.face ((CA.disc.φ ^ k) z) := (key k le_rfl).symm
    _ = S.cut.face (M.α (CD.c j)) := congrArg S.cut.face h.1

 
lemma hb_face_of_not_B (hS : S.IsSimple) {z z' : D} (hz : CA.disc.face z ≠ CD.B)
    (h : CA.disc.φ.SameCycle z z') : S.cut.face z = S.cut.face z' := by
  have hne : ∀ t j, (CA.disc.φ ^ t) z ≠ M.α (CD.c j) := by
    intro t j hj
    apply hz
    have h1 : CA.disc.face z = CA.disc.face ((CA.disc.φ ^ t) z) :=
      (CA.disc.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
    rw [h1, hj]
    exact (CA.disc.cornerFace_eq (CD.c j)).symm.trans (CD.hB j)
  have key : ∀ t, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (hne t), ih]
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (key k).symm

 
lemma hb_face_wd (hS : S.IsSimple) {z z' : D}
    (h : (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl z')) :
    S.cut.face z = S.cut.face z' := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have h' := ((CA.disc.addApex CD.m' CD.c).face_eq_iff _ _).1 h
  by_cases hz : CA.disc.face z = CD.B
  · by_cases hz' : CA.disc.face z' = CD.B
    · have hfh : ∀ w, CA.disc.face w = CD.B → ∃ j k, CA.disc.FirstHitAt CD.c w j k := by
        intro w hw
        apply exists_firstHitAt
        have h1 : CA.disc.face w = CA.disc.face (M.α (CD.c 0)) :=
          hw.trans ((CA.disc.cornerFace_eq (CD.c 0)).symm.trans (CD.hB 0)).symm
        obtain ⟨t, ht⟩ := ((CA.disc.face_eq_iff _ _).1 h1).exists_nat_pow_eq
        exact ⟨t, 0, ht⟩
      obtain ⟨j, k, hk⟩ := hfh z hz
      obtain ⟨j', k', hk'⟩ := hfh z' hz'
      have h1 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k, hk⟩
      have h2 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k', hk'⟩
      have h4 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j, false))
          (Sum.inr (j - 1, true)) := by
        rw [← addApex_φ_inr_false (M := CA.disc) (c := CD.c) j]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      have h3 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j - 1, true))
          (Sum.inr (j', false)) := h4.symm.trans (h1.symm.trans (h'.trans h2))
      obtain ⟨nn, hnn⟩ := CD.hseg (j - 1)
      rcases (addApex_face_apex_iff (M := CA.disc) hc CD.hB CD.hseg (j - 1) hnn _).1 h3 with
        h5 | h5 | ⟨_, _, h5⟩
      · simp at h5
      · have hjj : j' = j := by
          have h6 := Prod.mk.inj (Sum.inr_injective h5)
          rw [h6.1, sub_add_cancel]
        rw [CD.hb_face_firstHit hS hk, CD.hb_face_firstHit hS hk', hjj]
      · exact absurd h5 Sum.inr_ne_inl
    · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz' _).1 h'.symm
      cases Sum.inl_injective he
      exact (CD.hb_face_of_not_B hS hz' hze).symm
  · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz _).1 h'
    cases Sum.inl_injective he
    exact CD.hb_face_of_not_B hS hz hze

 
theorem heightB_core {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) (hS : S.IsSimple) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d) (hpos : CA.APos A)
    (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ)
    (hfstep : ∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z)
    (hfgap : ∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) :
    ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, (CD.K hMs hZ).IsLip φ ∧
      ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
        (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n),
        CD.Kk < n + 1 + i → i < n + 1 → CD.Kk < n + 1 + j → j < n + 1 →
        φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) - φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          (i : ℤ) - j - d := by
  classical
  obtain ⟨-, -, hSc, -, hE3'⟩ := CD.order hS
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  
  have hgd : g S.hOut - g S.hIn = d := by
    have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
    have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
      rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
      unfold TorusCoords.pairN
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
    rw [hpAB, hd] at hpair
    have hC : τ.curveCls S ≠ 0 := by
      intro h
      rw [h] at hSN
      simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
      omega
    have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
        τ.curveCls S = 0 := by
      rw [sub_smul, hpair, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
      linarith
    · exact absurd h hC
  
  have hbL : CA.bL = S.hIn := by
    have hgc : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)) :=
      fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x)))
    have hmono : ∀ k : Fin (CA.m + 1),
        g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
      intro k
      induction k using Fin.induction with
      | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
      | succ i ih =>
        have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
        rw [← CA.arc.same_face i] at h2
        linarith
    have hLR : g CA.bL ≤ g CA.bR := by
      have h := hmono (Fin.last CA.m)
      rwa [CA.arc.start, CA.arc.stop] at h
    rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
    · exfalso
      rw [hL, hR] at hLR
      linarith
    · exact hL
  obtain ⟨r₀, r₁, hE3⟩ := hE3' hbL
  
  obtain ⟨gt, hgt⟩ : ∃ gt : (CA.disc.addApex CD.m' CD.c).Face → ℤ,
      ∀ z, gt ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) = g (S.cut.face z) := by
    refine ⟨fun F => if h : ∃ z, (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) = F then
      g (S.cut.face h.choose) else 0, fun z => ?_⟩
    have h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) := ⟨z, rfl⟩
    show (if h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) then g (S.cut.face h.choose) else 0) = _
    rw [dif_pos h]
    exact congrArg g (CD.hb_face_wd hS h.choose_spec)
  obtain ⟨φ, hφ⟩ : ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, ∀ F, φ F = f F - gt F :=
    ⟨_, fun _ => rfl⟩
  have hφstep : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) =
      φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) + M.flow B e := by
    intro e
    rw [hφ, hφ, hfstep e, hgt, hgt, hg2 e, hflowAB e]
    ring
  refine ⟨φ, ?_, ?_⟩
  · 
    intro x x' hxx hxω
    have hω : ∀ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, true)) ≠
        (CA.disc.addApex CD.m' CD.c).vert x := by
      intro j h
      exact hxω (h.symm.trans (CA.disc.addApex_vert_inr_true j))
    have hx0 : ∃ x₀, (CA.disc.addApex CD.m' CD.c).vert x₀ = (CA.disc.addApex CD.m' CD.c).vert x ∧
        ∀ y, (CA.disc.addApex CD.m' CD.c).vert y = (CA.disc.addApex CD.m' CD.c).vert x →
          y ≠ x₀ → ∃ e, y = Sum.inl e := by
      by_cases h : ∃ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, false)) =
          (CA.disc.addApex CD.m' CD.c).vert x
      · obtain ⟨j, hj⟩ := h
        refine ⟨Sum.inr (j, false), hj, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exfalso
          apply hne
          have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 (hy.trans hj.symm)
          simp only [apexVLabel, Sum.inl.injEq] at h1
          rw [CD.hcv h1]
        · exact absurd hy (hω j')
      · push_neg at h
        refine ⟨x, rfl, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exact absurd hy (h j')
        · exact absurd hy (hω j')
    obtain ⟨x₀, hx₀v, hx₀⟩ := hx0
    have hfK : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α (Sum.inl e))) =
          -M.flow B e := by
      intro e
      show φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) = _
      rw [hφstep e]
      ring
    have hvert_inl : ∀ e e', (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') → M.vert e = M.vert e' := by
      intro e e' h
      have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 h
      simp only [apexVLabel, Sum.inl.injEq] at h1
      exact CA.vert_eq_of_disc_vert_eq h1
    have hfl3 : ∀ e, M.flow B e = -1 ∨ M.flow B e = 0 ∨ M.flow B e = 1 := by
      intro e
      unfold CMap.flow
      split_ifs <;> simp
    have hflp : ∀ e, M.flow B e = 1 → e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, zero_sub] at h
      split_ifs at h <;> omega
    have hfln : ∀ e, M.flow B e = -1 → M.α e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, sub_zero] at h
      split_ifs at h <;> omega
    refine hb_abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) φ
      (fun y => φ ((CA.disc.addApex CD.m' CD.c).face y) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α y)))
      (fun y => rfl) x₀ hx₀v ?_ ?_ ?_ rfl hxx.symm
    · intro y hy hne
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      simp only [hfK]
      rcases hfl3 e with h | h | h <;> rw [h] <;> norm_num
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : M.α e ∈ B := hfln e (by linarith)
      have h2 : M.α e' ∈ B := hfln e' (by linarith)
      have h3 : M.vert e = M.vert e' := hvert_inl e e' (hy.trans hy'.symm)
      have h4 := hB.in_unique h1 h2 (by
        show M.vert (M.α (M.α e)) = M.vert (M.α (M.α e'))
        rw [M.α_α', M.α_α', h3])
      rw [M.α.injective h4]
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : e ∈ B := hflp e (by linarith)
      have h2 : e' ∈ B := hflp e' (by linarith)
      rw [hB.out_unique h1 h2 (hvert_inl e e' (hy.trans hy'.symm))]
  · 
    intro i j hi hj hKi hi1 hKj hj1
    have hn := CD.hn
    have he1 := CD.he1
    have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
    
    have hmn : n + 1 ≤ CD.m' + 1 := by
      choose jf hjf using fun i => (hSc i).2
      have hinj : Injective jf := fun a b h =>
        VFCurve.outC_injective hS (by rw [← hjf a, ← hjf b, h])
      simpa using Fintype.card_le_of_injective jf hinj
    
    have hKk : n + 1 ≤ CD.Kk := by
      by_contra hlt
      push_neg at hlt
      have p1 : 2 * CD.Kk + CD.e1 - (n + 1) < CD.m' + 1 := by omega
      have h1 := (hE3 (n + 1) (by omega) p1 (by omega) le_rfl).2
      have p2 : 2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1 < CD.m' + 1 := by omega
      have h2 := (hE3 (2 * CD.Kk + CD.e1 - (n + 1) + 1) p2 (by omega) (by omega) (by omega)).1
      have e : (⟨2 * CD.Kk + CD.e1 - (n + 1), p1⟩ : Fin (CD.m' + 1)) =
          ⟨2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1, p2⟩ := Fin.ext (by simp)
      rw [e, h2] at h1
      exact VFCurve.inC_ne_outC hS _ _ h1.symm
    
    have htD : ∀ x : Fin (CD.K hMs hZ).n,
        (CD.K hMs hZ).tDart x = Sum.inr (-(Fin.cast hKn x), true) := fun x =>
      CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
        (Fin.cast hKn x)
    have hgapF : ∀ (x : Fin (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), x.val = y.val →
        (CD.K hMs hZ).gap x = (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-y)))) := by
      intro x y hxy
      have hy : Fin.cast hKn x = y := Fin.ext hxy
      rw [← (CD.K hMs hZ).face_α_tDart x, htD x, hy, addApex_α_inr, Bool.not_true,
        ← addApex_φ_inl_αc CA.disc hc (-y), face_φ]
      rfl
    have hφgap : ∀ (a : ℕ) (hx : a < (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), a = y.val →
        φ ((CD.K hMs hZ).gap ⟨a, hx⟩) =
          c0 + stripVal CD.Kk CD.e1 a - g (S.cut.face (M.α (CD.c (-y)))) := by
      intro a hx y hay
      rw [hφ, hfgap ⟨a, hx⟩, hgapF ⟨a, hx⟩ y hay, hgt]
    have hout : ∀ k, S.cut.face (M.α (S.outC k)) = S.hOut := by
      intro k
      show S.cut.face (S.cut.α (S.outC k)) = S.cut.cornerFace (S.outC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS k 0]
    have hin : ∀ k, S.cut.face (M.α (S.inC k)) = S.hIn := by
      intro k
      show S.cut.face (S.cut.α (S.inC k)) = S.cut.cornerFace (S.inC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS k 0]
    
    have hi₁ : i - 1 < CD.m' + 1 := hi
    have hp := (hE3 i hi₁ (by omega) hKi (by omega)).1
    have hpv : φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = c0 + i - g S.hOut := by
      rw [hφgap (i - 1) hi ⟨i - 1, hi₁⟩ rfl, hp, hout]
      have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
        unfold stripVal
        rw [if_pos (by omega)]
        omega
      rw [hsv]
    
    have hq2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by omega
    have hq := (hE3 (j + 1) (by omega) hq2 (by omega) (by omega)).2
    have hqv : φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) = c0 + j - g S.hIn := by
      rw [hφgap _ hj ⟨2 * CD.Kk + CD.e1 - (j + 1), hq2⟩
        (by change _ = 2 * CD.Kk + CD.e1 - (j + 1); omega), hq, hin]
      have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
        unfold stripVal
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      rw [hsv]
    rw [hpv, hqv]
    linarith

end CylDisc

end GNW.CMap
end Source_TorusFoldHB

section Source_TorusFoldConn
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 

include CD in
 
lemma fc_not_out_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {x x' : D} (hx : x ∈ A) (hxs : CA.Split x) (hx' : M.α x' ∈ A)
    (hv : CA.disc.vert x = CA.disc.vert x') : False := by
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hx
  have hL : CA.Low x' := by
    have := CylArc.lk_low_of_mem hτ hA hSN hpos hx'
    rwa [M.α_α'] at this
  have hx's : CA.Split x' := CylArc.lk_split_of_disc_vert hv hxs
  obtain ⟨j, hj⟩ := CD.split x hxs
  rcases Nat.lt_or_ge j.val CD.Kk with h1 | h1
  · exact CylArc.lk_not_high_low hx's (CD.high j h1 x' (hv.symm.trans hj)) hL
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨h1, h2⟩) x hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hxs hH (CD.low j h2 h3 x hj)
  · exact (CD.mixed j (Or.inr h3) x hj).1 hH

 
lemma fc_exists_hi {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {d : D} (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ ∃ d1 ∈ A,
      CA.disc.vert d1 = CA.disc.vert (CD.c (-j)) ∧ M.vert d1 = M.vert d := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos hd
  have hd1s : CA.Split d1 := (CA.split_iff_of_vert_eq hd1v).2 hd
  obtain ⟨j, hj⟩ := CD.split d1 hd1s
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hd1A
  refine ⟨j, ?_, d1, hd1A, hj, hd1v⟩
  by_contra hjK
  have hjK' : CD.Kk ≤ j.val := not_lt.1 hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨hjK', h2⟩) d1 hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hd1s hH (CD.low j h2 h3 d1 hj)
  · exact (CD.mixed j (Or.inr h3) d1 hj).1 hH

 
lemma fc_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  exact ⟨d1, hd1A, CD.high_all j hj d1 hd1v (CylArc.lk_high_of_mem hτ hA hSN hpos hd1A)⟩

 
lemma fc_exists_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (h1 : CD.Kk + CD.e1 ≤ j.val) (h2 : j.val < 2 * CD.Kk + CD.e1) :
    ∃ e ∈ A, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert (CD.c (-j)))).2 ⟨d1, hd1A, hd1v⟩
  exact ⟨e1, he1A, CD.low_all j h1 h2 (M.α e1) he1v (CylArc.lk_low_of_mem hτ hA hSN hpos he1A)⟩

lemma fc_K_t (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (i : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t i = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-i))) := by
  rw [CA.disc.addApex_vert_inl CD.lk_hc]
  exact CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg i

lemma fc_mem_AK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.AK A ↔ ∃ y, x = Sum.inl y ∧ (y ∈ A ∨ M.α y ∈ A) := by
  unfold AK
  simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, rfl, ?_⟩
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact Or.inl hy
    · right
      rwa [M.α_α']
  · rintro ⟨y, rfl, hy⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr ⟨M.α y, hy, M.α_α' y⟩

 

lemma fc_seg {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) {o : D} (ho : o ∈ A)
    (hov : CA.disc.vert o = CA.disc.vert (CD.c (-j))) {R : ℕ}
    (hR : CA.Split (M.α ((M.famNext A)^[R] o)))
    (hRmin : ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] o))) :
    M.head ((M.famNext A)^[R] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
  have hos : CA.Split o := CylArc.lk_split_of_disc_vert hov.symm (CD.term_split (-j))
  have hfr : ∀ r, (M.famNext A)^[r] o ∈ A := hA.famNext_iterate_mem ho
  
  have hstep : ∀ y y', (∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o)) →
      (y' ∈ A ∨ M.α y' ∈ A) → CA.disc.vert y' = CA.disc.vert (M.α y) →
      ∃ r, r ≤ R ∧ (y' = (M.famNext A)^[r] o ∨ M.α y' = (M.famNext A)^[r] o) := by
    rintro y y' ⟨r, hrR, hy | hy⟩ hy' hv
    · subst hy
      have hMv : M.vert y' = M.head ((M.famNext A)^[r] o) := CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · rcases Nat.lt_or_ge r R with hr | hr
        · refine ⟨r + 1, by omega, Or.inl ?_⟩
          rw [Function.iterate_succ_apply']
          exact (hA.famNext_eq_of (hfr r) hy' hMv).symm
        · have hrR' : r = R := by omega
          subst hrR'
          exact (CD.fc_not_out_in hτ hA hSN hpos hy' ((CA.split_iff_of_vert_eq hMv).2 hR)
            (by rw [M.α_α']; exact hfr r) hv).elim
      · refine ⟨r, hrR, Or.inr ?_⟩
        exact hA.in_unique hy' (hfr r) (by rw [CMap.head_α]; exact hMv)
    · have hMv : M.vert y' = M.vert ((M.famNext A)^[r] o) := by
        rw [← hy]; exact CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · exact ⟨r, hrR, Or.inl (hA.out_unique hy' (hfr r) hMv)⟩
      · rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy'
            (by rw [hv, hy]; rfl)).elim
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          refine ⟨r', by omega, Or.inr ?_⟩
          apply hA.in_unique hy' (hfr r')
          rw [CMap.head_α, hMv, Function.iterate_succ_apply']
          exact hA.vert_famNext (hfr r')
  
  have hall : ∀ z, (CA.disc.addApex CD.m' CD.c).FReach (CD.AK A) ((CD.K hMs hZ).t j) z →
      ∀ y, (y ∈ A ∨ M.α y ∈ A) → (CA.disc.addApex CD.m' CD.c).vert (Sum.inl y) = z →
        ∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o) := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy hyz
      rw [CD.fc_K_t hMs hZ j, CD.lk_vert_inl] at hyz
      rcases hy with hy | hy
      · exact ⟨0, Nat.zero_le _, Or.inl
          (hA.out_unique hy ho (CA.vert_eq_of_disc_vert_eq (hyz.trans hov.symm)))⟩
      · exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy (hov.trans hyz.symm)).elim
    | tail _ hst ih =>
      obtain ⟨d, hd, hdv, hdh⟩ := hst
      obtain ⟨y, rfl, hy⟩ := CD.fc_mem_AK.1 hd
      have hSy := ih y hy hdv
      intro y' hy' hy'w
      have hv : CA.disc.vert y' = CA.disc.vert (M.α y) := by
        have h := hdh.trans hy'w.symm
        rw [CD.lk_head_inl] at h
        exact h.symm
      exact hstep y y' hSy hy' hv
  have hreach := hFlink.conn j
  have hπj : (CD.pairing.π j).val = 2 * CD.Kk + CD.e1 - 1 - j.val := by
    show stripNat CD.Kk CD.e1 j = _
    unfold stripNat
    simp [hj]
  obtain ⟨e', he'A, he'v⟩ := CD.fc_exists_in hτ hA hSN hpos (CD.pairing.π j) (by omega) (by omega)
  obtain ⟨r, hrR, h | h⟩ := hall _ hreach (M.α e') (Or.inr (by rw [M.α_α']; exact he'A))
    (by rw [CD.fc_K_t hMs hZ, CD.lk_vert_inl]; exact he'v)
  · exact (hA.α_not_mem _ he'A (by rw [h]; exact hfr r)).elim
  · rw [M.α_α'] at h
    have hhead : M.head ((M.famNext A)^[r] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
      rw [← h]
      exact CA.vert_eq_of_disc_vert_eq he'v
    have hrR' : r = R := by
      by_contra hne
      exact hRmin r (lt_of_le_of_ne hrR hne)
        ((CA.split_iff_of_vert_eq hhead).2 (CD.term_split _))
    rw [← hrR']
    exact hhead

 
theorem fold_conn_core {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ}
    (hk : (M.famCycles A).card = k)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1) :
    ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => (CD.foldPairing s e hs hse heK).π a = b ∨
        M.vert (CD.c (-a)) = M.vert (CD.c (-b))) a b := by
  classical
  have hn := CD.hn
  
  obtain ⟨pF, hpF⟩ : ∃ pF : Fin CD.Kk → Fin (CD.m' + 1), ∀ t, (pF t : ℕ) = t :=
    ⟨fun t => ⟨t, by have := t.isLt; omega⟩, fun t => rfl⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : Fin CD.Kk → Fin (CD.m' + 1),
      ∀ t, (qF t : ℕ) = 2 * CD.Kk + CD.e1 - 1 - t :=
    ⟨fun t => ⟨2 * CD.Kk + CD.e1 - 1 - t, by have := t.isLt; omega⟩, fun t => rfl⟩
  have hpq : ∀ t, CD.pairing.π (pF t) = qF t := by
    intro t
    apply Fin.ext
    show stripNat CD.Kk CD.e1 (pF t) = _
    rw [hpF, hqF]
    unfold stripNat
    simp [t.isLt]
  
  have hhi : ∀ t, ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-(pF t))) :=
    fun t => CD.fc_exists_out hτ hA hSN hpos (pF t) (by rw [hpF]; exact t.isLt)
  choose o hoA hov using hhi
  have hos : ∀ t, CA.Split (o t) := fun t =>
    CylArc.lk_split_of_disc_vert (hov t).symm (CD.term_split _)
  have hoinj : ∀ t t', o t = o t' → t = t' := by
    intro t t' h
    have h1 : CA.disc.vert (CD.c (-(pF t))) = CA.disc.vert (CD.c (-(pF t'))) := by
      rw [← hov t, ← hov t', h]
    have h2 := neg_injective (CD.hcv h1)
    apply Fin.ext
    rw [← hpF t, ← hpF t', h2]
  have hfr : ∀ t r, (M.famNext A)^[r] (o t) ∈ A := fun t => hA.famNext_iterate_mem (hoA t)
  
  have hRex : ∀ t, ∃ R, CA.Split (M.α ((M.famNext A)^[R] (o t))) ∧
      ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
    intro t
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have hex : ∃ r, CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
      have h := hN (o t) (hoA t)
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      have hv : M.vert (o t) = M.head ((M.famNext A)^[N - 1] (o t)) := by
        rw [← hA.vert_famNext (hfr t (N - 1)), h]
      exact ⟨N - 1, (CA.split_iff_of_vert_eq hv).1 (hos t)⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  choose R hR hRmin using hRex
  
  have htnex : ∀ t, ∃ t' : Fin CD.Kk,
      M.vert (CD.c (-(pF t'))) = M.head ((M.famNext A)^[R t] (o t)) := by
    intro t
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (hR t)
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj']
    exact (CA.vert_eq_of_disc_vert_eq hd1).symm.trans hd1v
  choose tn htn using htnex
  have hseg : ∀ t, M.head ((M.famNext A)^[R t] (o t)) = M.vert (CD.c (-(qF t))) := by
    intro t
    rw [← hpq t]
    exact CD.fc_seg hτ hA hSN hpos hMs hZ hFlink (pF t) (by rw [hpF]; exact t.isLt) (hoA t)
      (hov t) (hR t) (hRmin t)
  have hnext : ∀ t, M.famNext A ((M.famNext A)^[R t] (o t)) = o (tn t) := by
    intro t
    apply hA.famNext_eq_of (hfr t (R t)) (hoA (tn t))
    rw [CA.vert_eq_of_disc_vert_eq (hov (tn t)), htn t]
  
  have h1 : ∀ t, M.vert (CD.c (-(qF t))) = M.vert (CD.c (-(pF (tn t)))) := by
    intro t
    rw [htn t, hseg t]
  
  have h2 : ∀ t, M.famCycle A (o (tn t)) = M.famCycle A (o t) := by
    intro t
    apply hA.famCycle_eq_of_mem (hoA t)
    refine IsFamily.mem_famCycle.2 ⟨hoA _, R t + 1, ?_⟩
    rw [Function.iterate_succ_apply', hnext]
  
  obtain ⟨-, -, -, ⟨r₀, r₁, hE3⟩, -⟩ := CD.order hS
  have hblk : ∀ t : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e →
      M.vert (o t) = S.vertex ⟨(r₀ + (t.val + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro t h1 h2
    have hi : t.val + 1 - 1 < CD.m' + 1 := by have := t.isLt; omega
    have hi' : 2 * CD.Kk + CD.e1 - (t.val + 1) < CD.m' + 1 := by omega
    have hE := (hE3 (t.val + 1) hi hi' (by omega) (by omega)).1
    have hpe : (⟨t.val + 1 - 1, hi⟩ : Fin (CD.m' + 1)) = pF t := Fin.ext (by rw [hpF]; simp)
    rw [hpe] at hE
    rw [CA.vert_eq_of_disc_vert_eq (hov t), hE]
  have hkN : (k : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    have hclsA : τ.cls A = k • a := by
      rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
    rw [hSN, hclsA]
    refine ⟨det a (τ.curveCls S), ?_⟩
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  
  have h3 : ∀ t t' : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 →
      t'.val + 1 ≤ e → M.famCycle A (o t) = M.famCycle A (o t') → t = t' := by
    intro t t' h1 h2 h1' h2' hcc
    have hC : M.famCycle A (o t) ∈ M.famCycles A :=
      IsFamily.mem_famCycles_iff.2 ⟨o t, hoA t, rfl⟩
    have hd := TorusCoords.dvd_sub_of_mem_cyc hτ hA hcyc hk S hSN hC
      ⟨o t, IsFamily.self_mem_famCycle (hoA t), hblk t h1 h2⟩
      ⟨o t', by rw [hcc]; exact IsFamily.self_mem_famCycle (hoA t'), hblk t' h1' h2'⟩
    obtain ⟨c1, hc1⟩ := hd
    obtain ⟨c2, hc2⟩ := hkN
    have e1 := Nat.mod_add_div (r₀ + (t.val + 1)) (n + 1)
    have e2 := Nat.mod_add_div (r₀ + (t'.val + 1)) (n + 1)
    have e1' : (((r₀ + (t.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t.val : ℤ) + 1) := by exact_mod_cast e1
    have e2' : (((r₀ + (t'.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t'.val : ℤ) + 1) := by exact_mod_cast e2
    have hdiff : (k : ℤ) ∣ (t.val : ℤ) - t'.val := by
      refine ⟨c1 + c2 * ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)), ?_⟩
      simp only at hc1
      linear_combination e2' - e1' + hc1 + ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)) * hc2
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiff (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  
  have h4 : ∀ t : Fin CD.Kk, ∃ t' : Fin CD.Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧
      M.famCycle A (o t') = M.famCycle A (o t) := by
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Finset D, ∀ x (hx : x < CD.Kk), g x = M.famCycle A (o ⟨x, hx⟩) :=
      ⟨fun x => if hx : x < CD.Kk then M.famCycle A (o ⟨x, hx⟩) else ∅,
        fun x hx => by simp [hx]⟩
    have hsub : (Finset.Ico (s - 1) e).image g ⊆ M.famCycles A := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      rw [Finset.mem_Ico] at hx
      rw [hg x (by omega)]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA _, rfl⟩
    have hinj : Set.InjOn g (Finset.Ico (s - 1) e : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hxK : x < CD.Kk := by omega
      have hyK : y < CD.Kk := by omega
      rw [hg x hxK, hg y hyK] at hxy
      have := h3 ⟨x, hxK⟩ ⟨y, hyK⟩ (by show s ≤ x + 1; omega) (by show x + 1 ≤ e; omega)
        (by show s ≤ y + 1; omega) (by show y + 1 ≤ e; omega) hxy
      exact congrArg Fin.val this
    have hcard : ((Finset.Ico (s - 1) e).image g).card = k := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
    have heq : (Finset.Ico (s - 1) e).image g = M.famCycles A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hk])
    intro t
    have hC : M.famCycle A (o t) ∈ (Finset.Ico (s - 1) e).image g := by
      rw [heq]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA t, rfl⟩
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 hC
    rw [Finset.mem_Ico] at hx
    have hxK : x < CD.Kk := by omega
    refine ⟨⟨x, hxK⟩, ⟨by show s ≤ x + 1; omega, by show x + 1 ≤ e; omega⟩, ?_⟩
    rw [← hg x hxK]
    exact hgx
  
  have h5 : ∀ t t' : Fin CD.Kk, M.famCycle A (o t') = M.famCycle A (o t) →
      ∃ a : ℕ, tn^[a] t = t' := by
    intro t t' hcc
    have hmem : o t' ∈ M.famCycle A (o t) := by
      rw [← hcc]
      exact IsFamily.self_mem_famCycle (hoA t')
    obtain ⟨-, m, hm⟩ := IsFamily.mem_famCycle.1 hmem
    have hclaim : ∀ m, ∃ a r, r ≤ R (tn^[a] t) ∧
        (M.famNext A)^[m] (o t) = (M.famNext A)^[r] (o (tn^[a] t)) := by
      intro m
      induction m with
      | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
      | succ m ih =>
        obtain ⟨a, r, hr, h⟩ := ih
        rcases Nat.lt_or_ge r (R (tn^[a] t)) with hlt | hge
        · refine ⟨a, r + 1, hlt, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h,
            Function.iterate_succ_apply' (M.famNext A) r]
        · have hrR : r = R (tn^[a] t) := by omega
          refine ⟨a + 1, 0, Nat.zero_le _, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h, hrR, hnext,
            Function.iterate_zero_apply, Function.iterate_succ_apply' tn]
    obtain ⟨a, r, hr, h⟩ := hclaim m
    rw [hm] at h
    refine ⟨a, ?_⟩
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      exact (hoinj _ _ h).symm
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exfalso
      have hv : M.vert (o t') = M.head ((M.famNext A)^[r'] (o (tn^[a] t))) := by
        rw [h, Function.iterate_succ_apply', hA.vert_famNext (hfr _ r')]
      exact hRmin (tn^[a] t) r' (by omega) ((CA.split_iff_of_vert_eq hv).1 (hos t'))
  
  have h6 : ∀ x : Fin (CD.m' + 1), ∃ t, M.vert (CD.c (-x)) = M.vert (CD.c (-(pF t))) := by
    intro x
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (CD.term_split (-x))
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj', ← hd1v]
    exact CA.vert_eq_of_disc_vert_eq hd1
  exact foldConn_of_tau hs hse heK CD.hn (CD.foldPairing s e hs hse heK) (fun j => rfl)
    (fun x => M.vert (CD.c (-x))) pF qF hpF hqF tn (fun t => M.famCycle A (o t))
    h1 h2 h3 h4 h5 h6

end CylDisc

end GNW.CMap
end Source_TorusFoldConn
