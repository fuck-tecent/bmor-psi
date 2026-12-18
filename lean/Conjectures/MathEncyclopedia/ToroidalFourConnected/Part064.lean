import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part011
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part062

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylLinkVert
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 

section General

variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)

 
theorem balanced_of_ne (C : Finset E) (v0 : N.Vertex)
    (h : ∀ v, v ≠ v0 → (C.filter fun d => N.vert d = v).card = (C.filter fun d => N.head d = v).card) :
    N.Balanced C := by
  have e1 : C.card = ∑ v, (C.filter fun d => N.vert d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.vert x))
  have e2 : C.card = ∑ v, (C.filter fun d => N.head d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.head x))
  have s1 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.vert d = v).card) (Finset.mem_univ v0)
  have s2 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.head d = v).card) (Finset.mem_univ v0)
  have s3 : ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.vert d = v).card =
      ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.head d = v).card :=
    Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
  intro v
  by_cases hv : v = v0
  · subst hv
    omega
  · exact h v hv

lemma flowN_ind_cases (C : Finset E) (x : E) :
    N.flowN (ind C) x = -1 ∨ N.flowN (ind C) x = 0 ∨ N.flowN (ind C) x = 1 := by
  unfold flowN ind
  split_ifs <;> simp

lemma mem_of_flowN_ind_eq_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = 1) : x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega

lemma α_mem_of_flowN_ind_eq_neg_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = -1) :
    N.α x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega

end General

 

namespace CylArc

variable {CA : CylArc S}

lemma lk_high_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hd : d ∈ A) : CA.High d :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi, fun k hk => hpos.1 k d hd hk⟩

lemma lk_low_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {e : D}
    (he : e ∈ A) : CA.Low (M.α e) :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
    fun k hk => hpos.2.1 k e he hk⟩

lemma lk_not_high_low {d : D} (hs : CA.Split d) (hh : CA.High d) (hl : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hl.1 i hi (hh.1 i hi)
  · exact hl.2 k hk (hh.2 k hk)

 
lemma lk_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hs : CA.Split d) : ∃ d' ∈ A, M.vert d' = M.vert d := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨d', hd'A, (VFCurve.mem_sector_vert hd's).trans hi.symm⟩
  · push Not at hS0
    rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd hi (hS0 i)
    have hv : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (show S.cut.vert d = S.cut.vert (CA.arc.inC k) from hk)
    obtain ⟨d', hd'A, hd'k⟩ := hpos.2.2 k (fun i h => hS0 i (hv.trans h))
    exact ⟨d', hd'A, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
      (show S.cut.vert d' = S.cut.vert (CA.arc.inC k) from hd'k)).trans hv.symm⟩

lemma lk_disc_vert_iff_of_not_split {d0 : D} (h0 : ¬ CA.Split d0) (d : D) :
    CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 :=
  ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split h0 h.symm).symm⟩

lemma lk_split_of_disc_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') (hs : CA.Split d) :
    CA.Split d' :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).1 hs

end CylArc

 

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma lk_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv

 
def lkHi (j : Fin (CD.m' + 1)) : Prop := j.val < CD.Kk

 
def lkLo (j : Fin (CD.m' + 1)) : Prop := CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1

instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkHi j) := by unfold lkHi; infer_instance
instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkLo j) := by unfold lkLo; infer_instance

 
def lkP (A : Finset D) : D ⊕ (Fin (CD.m' + 1) × Bool) → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr (i, true) => CD.lkHi (-i)
  | Sum.inr (i, false) => CD.lkLo (-i)

instance (A : Finset D) : DecidablePred (CD.lkP A) := by
  intro x
  rcases x with d | ⟨i, _ | _⟩ <;> unfold lkP <;> infer_instance

def lkA (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  Finset.univ.filter (CD.lkP A)

@[simp] lemma mem_lkA_inl {A : Finset D} {d : D} : Sum.inl d ∈ CD.lkA A ↔ d ∈ A := by
  simp [lkA, lkP]

@[simp] lemma mem_lkA_inr_true {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, true) ∈ CD.lkA A ↔ CD.lkHi (-i) := by
  simp [lkA, lkP]

@[simp] lemma mem_lkA_inr_false {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, false) ∈ CD.lkA A ↔ CD.lkLo (-i) := by
  simp [lkA, lkP]

lemma lk_vert_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert d = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_vert_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, true)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [Ne, CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_vert_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, false)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]

lemma lk_head_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert (M.α d) = CA.disc.vert d0 := by
  rw [head, addApex_α_inl]
  exact CD.lk_vert_inl _ _

lemma lk_head_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, true)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_false _ _

lemma lk_head_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, false)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_true _ _

 
lemma lk_vert_cases (v : (CA.disc.addApex CD.m' CD.c).Vertex) :
    v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true)) ∨
      ∃ d0, v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  obtain ⟨x, rfl⟩ := (CA.disc.addApex CD.m' CD.c).vert_surjective v
  rcases x with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inr ⟨CD.c i, CA.disc.addApex_vert_inr_false CD.lk_hc i⟩
  · exact Or.inl (CA.disc.addApex_vert_inr_true i)

 
def lkOut (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).vert x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)

 
def lkIn (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).head x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)

lemma mem_lkOut {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkOut A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkOut]

lemma mem_lkIn {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkIn A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).head x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkIn]

 
lemma lk_term_iff {j : Fin (CD.m' + 1)} {d0 : D} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j)))
    (i : Fin (CD.m' + 1)) : CA.disc.vert (CD.c i) = CA.disc.vert d0 ↔ -i = j := by
  constructor
  · intro h
    have := CD.hcv (h.trans hj)
    rw [this, neg_neg]
  · rintro rfl
    rw [hj, neg_neg]

 
theorem lk_vertex {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) (d0 : D) :
    (CD.lkOut A d0).card ≤ 1 ∧ (CD.lkIn A d0).card ≤ 1 ∧
      (CD.lkOut A d0).card = (CD.lkIn A d0).card ∧
      ∀ j : Fin (CD.m' + 1), CA.disc.vert d0 = CA.disc.vert (CD.c (-j)) →
        ((CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val) →
        CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  by_cases h0 : CA.Split d0
  · obtain ⟨j, hj⟩ := CD.split d0 h0
    have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
    have hterm := CD.lk_term_iff hj
    
    have hsp : ∀ d, M.vert d = M.vert d0 → CA.Split d := fun d hd =>
      (CA.split_iff_of_vert_eq hd).2 h0
    rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
    · 
      obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
      have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
        (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
      have hout : CD.lkOut A d0 = {Sum.inl d1} := by
        ext x
        rw [mem_lkOut, Finset.mem_singleton]
        rcases x with d | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_vert_inl]
          constructor
          · rintro ⟨hdA, hdv⟩
            rw [hA.out_unique hdA hd1A ((CA.vert_eq_of_disc_vert_eq hdv).trans hd1v.symm)]
          · intro h
            cases h
            exact ⟨hd1A, hd1⟩
        · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
          simp only [reduceCtorEq, iff_false, not_and]
          rintro hlo rfl
          unfold lkLo at hlo
          omega
        · simp [lk_vert_inr_true]
      have hin : CD.lkIn A d0 = {Sum.inr (-j, true)} := by
        ext x
        rw [mem_lkIn, Finset.mem_singleton]
        rcases x with e | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_head_inl]
          simp only [reduceCtorEq, iff_false, not_and]
          intro heA hev
          have hh := CD.high j hjH (M.α e) (hev.trans hj)
          exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hev)) hh (hLo heA)
        · simp [lk_head_inr_false]
        · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
          constructor
          · rintro ⟨-, rfl⟩
            simp
          · intro h
            simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
            subst h
            refine ⟨?_, by rw [neg_neg]⟩
            unfold lkHi
            rw [neg_neg]
            exact hjH
      refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
      intro j' hj' hmix
      have : -j = -j' := by
        have := CD.hcv (hj.symm.trans hj')
        exact this
      have hjj : j = j' := neg_injective this
      subst hjj
      omega
    rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
    · rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
      · 
        have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
          constructor
          · ext x
            rw [mem_lkOut]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with d | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_vert_inl]
              intro hdA hdv
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) d (hdv.trans hj)).1 (hHi hdA)
            · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
              rintro hlo rfl
              unfold lkLo at hlo
              omega
            · intro _; exact CD.lk_vert_inr_true _ _
          · ext x
            rw [mem_lkIn]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with e | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_head_inl]
              intro heA hev
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
            · intro _; exact CD.lk_head_inr_false _ _
            · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
              rintro hhi rfl
              unfold lkHi at hhi
              omega
        refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
        intro _ _ _; exact hmix
      · 
        obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
        obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
        have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
          (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
        have hout : CD.lkOut A d0 = {Sum.inr (-j, false)} := by
          ext x
          rw [mem_lkOut, Finset.mem_singleton]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            simp only [reduceCtorEq, iff_false, not_and]
            intro hdA hdv
            have hl := CD.low j hjM hjL d (hdv.trans hj)
            exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hdv)) (hHi hdA) hl
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            constructor
            · rintro ⟨-, rfl⟩
              simp
            · intro h
              simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
              subst h
              refine ⟨?_, by rw [neg_neg]⟩
              unfold lkLo
              rw [neg_neg]
              exact ⟨hjM, hjL⟩
          · simp [lk_vert_inr_true]
        have hin : CD.lkIn A d0 = {Sum.inl e1} := by
          ext x
          rw [mem_lkIn, Finset.mem_singleton]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            constructor
            · rintro ⟨heA, hev⟩
              rw [hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)]
            · intro h
              cases h
              exact ⟨he1A, he1⟩
          · simp [lk_head_inr_false]
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            simp only [reduceCtorEq, iff_false, not_and]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
        refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
        intro j' hj' hmix
        have hjj : j = j' := neg_injective (CD.hcv (hj.symm.trans hj'))
        subst hjj
        omega
    · 
      have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
        constructor
        · ext x
          rw [mem_lkOut]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            intro hdA hdv
            exact (CD.mixed j (Or.inr hjL) d (hdv.trans hj)).1 (hHi hdA)
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            rintro hlo rfl
            unfold lkLo at hlo
            omega
          · intro _; exact CD.lk_vert_inr_true _ _
        · ext x
          rw [mem_lkIn]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            intro heA hev
            exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
          · intro _; exact CD.lk_head_inr_false _ _
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
      refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
      intro _ _ _; exact hmix
  · 
    have hout : CD.lkOut A d0 = (A.filter fun d => M.vert d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkOut, Finset.mem_map]
      rcases x with d | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_vert_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · rw [mem_lkA_inr_false, lk_vert_inr_false]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
      · simp [lk_vert_inr_true]
    have hin : CD.lkIn A d0 = (A.filter fun d => M.head d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkIn, Finset.mem_map]
      rcases x with e | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_head_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · simp [lk_head_inr_false]
      · rw [mem_lkA_inr_true, lk_head_inr_true]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout, Finset.card_map]; exact hA.out_le _
    · rw [hin, Finset.card_map]; exact hA.in_le _
    · rw [hout, hin, Finset.card_map, Finset.card_map]; exact (hA.in_eq_out _).symm
    · intro j hj _
      exact absurd (CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))) h0

 
theorem lk_balanced {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    (CA.disc.addApex CD.m' CD.c).Balanced (CD.lkA A) := by
  refine balanced_of_ne _ _ ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) fun v hv => ?_
  rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
  · exact absurd h hv
  · exact (CD.lk_vertex hτ hA hSN hpos d0).2.2.1

end CylDisc

end GNW.CMap
end Source_TorusCylLinkVert

section Source_TorusCylLinkArith
namespace GNW

def svNat (K e1 i : ℕ) : ℕ :=
  if i < K then i + 1 else if i < K + e1 then K else if i < 2 * K + e1 then 2 * K + e1 - 1 - i else 0

def hStep (K e1 i : ℕ) : ℤ :=
  (if i < K then 1 else 0) - (if K + e1 ≤ i ∧ i < 2 * K + e1 then 1 else 0)

def StrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Prop :=
  (i < K ∧ u = i) ∨ (K + e1 ≤ i ∧ i < 2 * K + e1 ∧ u = ((2 * K + e1 - 1 - i : ℕ) : ℤ))

instance instDecidableStrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Decidable (StrQ K e1 u i) := by
  unfold StrQ; infer_instance

lemma svNat_zero (K e1 : ℕ) : (svNat K e1 0 : ℤ) = hStep K e1 0 := by
  unfold svNat hStep
  split_ifs <;> omega

lemma svNat_succ (K e1 i : ℕ) : (svNat K e1 (i + 1) : ℤ) = svNat K e1 i + hStep K e1 (i + 1) := by
  unfold svNat hStep
  split_ifs <;> omega

lemma isStep_sv_iff {K e1 e2 : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) {i : ℕ} (hi : i < 2 * K + e1 + e2)
    (β t : ℤ) :
    Disc.IsStep t (β - svNat K e1 ((i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2)))
      (β - svNat K e1 i) ↔ StrQ K e1 (β - t) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hp : (0 + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = 2 * K + e1 + e2 - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
  · have hp : (i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = i - 1 := by
      rw [show i + (2 * K + e1 + e2) - 1 = (i - 1) + (2 * K + e1 + e2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega

lemma card_strQ {K e1 e2 n : ℕ} (hn : n = 2 * K + e1 + e2) (u : ℤ) :
    (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 0 ∨
      (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 2 := by
  by_cases hu : 0 ≤ u ∧ u < K
  · right
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    have hk : k < K := by omega
    rw [Finset.card_eq_two]
    refine ⟨⟨k, by omega⟩, ⟨2 * K + e1 - 1 - k, by omega⟩, ?_, ?_⟩
    · intro h
      rw [Fin.mk.injEq] at h
      omega
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      unfold StrQ
      omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    unfold StrQ
    omega

lemma strQ_pair {K e1 i : ℕ} (h : stripNat K e1 i ≠ i) :
    ∃ u : ℤ, StrQ K e1 u i ∧ StrQ K e1 u (stripNat K e1 i) := by
  by_cases h1 : i < K
  · have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; simp [h1]
    refine ⟨i, ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
  · have h2 : K + e1 ≤ i ∧ i < 2 * K + e1 := by
      unfold stripNat at h; split_ifs at h <;> omega
    have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; split_ifs <;> omega
    refine ⟨((2 * K + e1 - 1 - i : ℕ) : ℤ), ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega

lemma hStep_of_fix {K e1 i : ℕ} (h : stripNat K e1 i = i) : hStep K e1 i = 0 := by
  unfold stripNat at h
  unfold hStep
  split_ifs at h ⊢ <;> omega

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

lemma pairing_val_strip (j : Fin (CD.m' + 1)) :
    (CD.pairing.π j).val = stripNat CD.Kk CD.e1 j.val := rfl

theorem pairing_noncrossing' : CD.pairing.NonCrossing := by
  intro i j h1 h2 h3
  rw [Fin.lt_def, pairing_val_strip] at h2
  rw [Fin.lt_def, pairing_val_strip, pairing_val_strip] at h3
  rw [Fin.lt_def] at h1
  unfold stripNat at h2 h3
  split_ifs at h2 h3 <;> omega

theorem pairing_leaves' : CD.pairing.leaves.card ≤ 3 := by
  have hsub : CD.pairing.leaves.map Fin.valEmbedding ⊆ {CD.Kk - 1, CD.Kk, CD.m'} := by
    intro x hx
    simp only [Finset.mem_map, Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hil := i.isLt
    have hn := CD.hn
    have he1 := CD.he1
    have he2 := CD.he2
    by_cases hlast : i.val = CD.m'
    · exact Or.inr (Or.inr hlast)
    · have hmod : (i.val + 1) % (CD.m' + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.ext_iff, pairing_val_strip, hmod] at hi
      unfold stripNat at hi
      split_ifs at hi <;> omega
  calc CD.pairing.leaves.card = (CD.pairing.leaves.map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ ({CD.Kk - 1, CD.Kk, CD.m'} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := Finset.card_le_three

theorem pairing_fix_iff' (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val := by
  rw [Fin.ext_iff, pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega

theorem pairing_high_low' (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 := by
  rw [pairing_val_strip]
  unfold stripNat
  simp only [hj, ite_true]
  omega

theorem pairing_low_high' (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk := by
  rw [pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega

end CylDisc
end CMap
end GNW
end Source_TorusCylLinkArith

section Source_TorusFoldOrder
open Equiv Function Fin.NatCast


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace CylDisc

variable {CA : CylArc S} (CD : CylDisc CA)

 
def AK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩

 
def foldPairing (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) : Pairing (CD.m' + 1) where
  π j := ⟨stripFoldNat CD.Kk CD.e1 s e j, by
    have h := stripFoldNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
    have := CD.hn; omega⟩
  invol j := by
    apply Fin.ext
    exact stripFoldNat_stripFoldNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)


 

section FinArith

open Fin.NatCast

lemma fo_mk_mod {n a : ℕ} (h : a % (n + 1) < n + 1) :
    (⟨a % (n + 1), h⟩ : Fin (n + 1)) = (a : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast]

lemma fo_cast_add_mul {n A k : ℕ} : ((A + (n + 1) * k : ℕ) : Fin (n + 1)) = (A : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mul_mod_self_left]

lemma fo_sub {n : ℕ} (p : Fin (n + 1)) {t : ℕ} (ht : t ≤ n) :
    p - (t : Fin (n + 1)) = ((p.val + (n + 1 - t) : ℕ) : Fin (n + 1)) := by
  apply Fin.ext
  rw [Fin.val_natCast, Fin.sub_def]
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show t < n + 1 by omega)]
  rw [Nat.add_comm]

lemma fo_add {n : ℕ} (p : Fin (n + 1)) (t : ℕ) :
    p + 1 + (t : Fin (n + 1)) = ((p.val + 1 + t : ℕ) : Fin (n + 1)) := by
  push_cast; simp

end FinArith

 
lemma fo_eS_eE (hS : S.IsSimple) (CA : CylArc S) : CA.eS + CA.eE ≤ CA.m + 1 := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  by_cases hm : CA.m = 0
  · by_contra hcon
    have heS : CA.eS = 1 := by omega
    have heE : CA.eE = 1 := by omega
    obtain ⟨i, hi⟩ := CA.exists_of_eS_eq_one heS
    obtain ⟨i', hi'⟩ := CA.exists_of_eE_eq_one heE
    have hlast : Fin.last CA.m = 0 := by apply Fin.ext; simp [hm]
    rw [hlast] at hi'
    have hZ : S.cut.vert (CA.arc.inC 0) = S.cut.vert (CA.arc.outC 0) :=
      (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex 0)
    have hne := CA.arc.ne 0
    have hM := VFCurve.vert_eq_of_cut_vert_eq hZ
    have hvo : ∀ j, M.vert (S.outC j) = S.vertex j := fun j => VFCurve.vert_outC S j
    have hvi : ∀ j, M.vert (S.inC j) = S.vertex j := fun j => rfl
    rcases hi with hi | hi <;> rcases hi' with hi' | hi' <;> rw [hi, hi'] at hM hZ hne
    · rw [hvi, hvi] at hM
      have := hS.1 hM; subst this; exact hne rfl
    · rw [hvi, hvo] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ
    · rw [hvo, hvi] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ.symm
    · rw [hvo, hvo] at hM
      have := hS.1 hM; subst this; exact hne rfl
  · omega

 
theorem order (hS : S.IsSimple) :
    (∀ j, (∃ i, CD.c j = S.inC i ∨ CD.c j = S.outC i) ∨
      ∃ k, CD.c j = CA.arc.inC k ∨ CD.c j = CA.arc.outC k) ∧
    (∀ k, (∃ j, CD.c j = CA.arc.inC k) ∧ ∃ j, CD.c j = CA.arc.outC k) ∧
    (∀ i, (∃ j, CD.c j = S.inC i) ∧ ∃ j, CD.c j = S.outC i) ∧
    (∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1) (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1),
      CD.Kk < n + 1 + i → i ≤ n + 1 →
      M.vert (CD.c (-⟨i - 1, hi⟩)) = S.vertex ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      M.vert (CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩)) =
        S.vertex ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) ∧
    (CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) = S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
  classical
  obtain ⟨hNd, hLS, hRE, heS1, heE1, hKkA⟩ := CA.arith
  have hNeq := CA.N_eq
  have hm1 := fo_eS_eE hS CA
  have hN2 := CA.two_le_N
  have hN := CD.hN
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val := CD.c_eq
  have hc' : ∀ j : Fin (CD.m' + 1), CD.c j = CA.ee (-j).val := fun j => by rw [← hc, neg_neg]
  have hee : ∀ j, CA.ee j = CA.w ((CA.r0 + j) % CA.N) := fun j => rfl
  have hvo : ∀ x, M.vert (S.outC x) = S.vertex x := fun x => VFCurve.vert_outC S x
  have hvi : ∀ x, M.vert (S.inC x) = S.vertex x := fun x => rfl
  have harcv : ∀ k, M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) := fun k =>
    (VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))).symm
  
  have hgetj : ∀ x, CA.IsCutC x → ∃ j, CD.c j = x := by
    intro x hx
    obtain ⟨s, hs, hws⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨-⟨j, by omega⟩, ?_⟩
    rw [hc ⟨j, by omega⟩, hee, hjs, hws]
  
  have hE3' : CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) =
        S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro hbL
    have hoL : CA.oL = false := CA.oL_eq_of_bL hS (hbL.trans VFCurve.hole_false_eq_hIn.symm)
    have hr0 := CA.r0_false hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 1) := ⟨_, rfl⟩
    have hPge : CA.m + 1 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pR.val + CA.eS + P - (CA.m + 1), CA.pL.val + CA.eS, ?_⟩
    intro i hi hi' hlo hhi
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee, CA.pos_false_lt hoL (by omega)]
      by_cases hpos : CA.eS + (i - 1) ≤ CA.m
      · have heE : CA.eE = 1 := by omega
        have hk : CA.eS + (i - 1) = (Fin.last CA.m).val := by simp; omega
        rw [CA.w_outC_fin hk, CA.outC_last_eq_holeC hS heE, hoL]
        show S.outC (CA.pR - ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i = CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) := by
          rw [← hP]; omega
        rw [e]
        have e2 : CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) =
            CA.pR.val + (n + 1 - 0) + (n + 1) * CA.m := by
          rw [Nat.mul_succ]; omega
        rw [e2, fo_cast_add_mul]
      · have h2 : CA.eS + (i - 1) ≤ CA.m + CA.lenR := by omega
        rw [CA.w_holeR (by omega) h2 rfl, hoL]
        show S.outC (CA.pR - ((CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i =
            CA.pR.val + (n + 1 - (CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE)) + (n + 1) * (CA.m + 1) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_false_lt hoL (by omega)]
      by_cases hL : i ≤ CA.lenL
      · rw [CA.w_holeL (by omega) rfl, hoL]
        show S.inC (CA.pL + 1 + ((CA.N - 1 - (CA.eS + (2 * CA.Kk + CA.eE - i)) + CA.eS : ℕ) :
          Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (CA.eS + (2 * CA.Kk + CA.eE - i)) = (0 : Fin (CA.m + 1)).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, CA.inC_zero_eq_holeC hS heS, hoL]
        show S.inC (CA.pL + 1 + ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pL.val + CA.eS + i = CA.pL.val + 1 + 0 + (n + 1) * 1 := by omega
        rw [e, fo_cast_add_mul]
  refine ⟨fun j => ?_, fun k => ⟨hgetj _ (Or.inr ⟨k, Or.inl rfl⟩), hgetj _ (Or.inr ⟨k, Or.inr rfl⟩)⟩,
    fun i => ⟨hgetj _ (Or.inl ⟨i, Or.inl rfl⟩), hgetj _ (Or.inl ⟨i, Or.inr rfl⟩)⟩, ?_, hE3'⟩
  · rw [hc' j, hee]
    exact CA.w_isCut hS (Nat.mod_lt _ (by omega))
  
  cases hoL : CA.oL with
  | false =>
    have hbL : CA.bL = S.hIn := by
      rw [CA.bL_eq_hole hS, hoL]; rfl
    obtain ⟨r₀, r₁, h⟩ := hE3' hbL
    refine ⟨r₀, r₁, fun i hi hi' hlo hhi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi hi' hlo hhi
    rw [h1, h2, hvo, hvi]
    exact ⟨rfl, rfl⟩
  | true =>
    have hr0 := CA.r0_true hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 2) := ⟨_, rfl⟩
    have hPge : CA.m + 2 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pL.val, CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2), fun i hi hi' hlo hhi => ?_⟩
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee]
      by_cases hL : i - 1 < CA.lenL
      · rw [CA.pos_true_lt hoL hL, CA.w_holeL (by omega) rfl, hoL]
        show M.vert (S.outC (CA.pL - ((CA.N - 1 - (CA.N - CA.lenL + (i - 1)) + CA.eS : ℕ) :
          Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : i - 1 - CA.lenL = (0 : Fin (CA.m + 1)).val := by simp; omega
        rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_fin hk, harcv,
          CA.inC_zero_eq_holeC hS heS, hoL]
        show M.vert (S.outC (CA.pL - ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        congr 1
        omega
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_true_ge hoL (by omega) (by omega)]
      by_cases hR : 2 * CA.Kk + CA.eE - i - CA.lenL ≤ CA.m + CA.lenR
      · rw [CA.w_holeR (by omega) hR rfl, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE : ℕ) :
          Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + (CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE) +
              (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
      · have heE : CA.eE = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) = (Fin.last CA.m).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, ← harcv, CA.outC_last_eq_holeC hS heE, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + 0 + (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]

end CylDisc

end GNW.CMap
end Source_TorusFoldOrder
