import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.Forms
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.Interface
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.MainPatch2L

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Bridge/Split.lean
-/

open Polynomial

namespace RationalFibre.Bridge

open RationalFibre

variable {k : Type*} [Field k]


 
def ThreePoles (F G : Poly2 k) : Prop :=
  ∃ s : FunField k, IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, s} = ⊤ ∧
    (∃ V ∈ poleSet F G, s ∈ V.nonunits) ∧ (∃ V ∈ poleSet F G, s - 1 ∈ V.nonunits) ∧
    (∃ V ∈ poleSet F G, s ∉ V)

 
abbrev IsFinPole (F G : Poly2 k) (t a : FunField k) : Prop :=
  a ∈ baseField F ∧ ∃ V ∈ poleSet F G, t - a ∈ V.nonunits

lemma mem_poleSet_iff {F G : Poly2 k} {V : ValuationSubring (FunField k)} :
    V ∈ poleSet F G ↔ (∀ z ∈ baseField F, z ∈ V) ∧ (algebraMap (Poly2 k) (FunField k)) G ∉ V := Iff.rfl

section Gen

variable {F : Poly2 k}

lemma gen_of_mem {t w : FunField k} (ht : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t} = ⊤)
    (hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w}) : IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} = ⊤ := by
  rw [eq_top_iff, ← ht, IntermediateField.adjoin_le_iff]
  intro x hx
  rcases hx with rfl | hx
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hmem

lemma baseField_le_adjoin (w : FunField k) :
    baseField F ≤ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} := by
  unfold baseField
  exact IntermediateField.adjoin.mono k _ _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))

lemma self_mem_adjoin (w : FunField k) : w ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} :=
  IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)

lemma sub_ne_zero_of_transcendental {t a : FunField k} (htr : Transcendental (baseField F) t)
    (ha : a ∈ baseField F) : t - a ≠ 0 := by
  intro h
  apply htr
  rw [sub_eq_zero.1 h]
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : baseField F)

end Gen

section Places

variable {F : Poly2 k} {V : ValuationSubring (FunField k)}

 
lemma sub_not_mem_nonunits (hKV : ∀ z ∈ baseField F, z ∈ V) {t c d : FunField k}
    (htc : t - c ∈ V.nonunits) (hc : c ∈ baseField F) (hd : d ∈ baseField F) (hcd : c ≠ d) :
    t - d ∉ V.nonunits := by
  have := add_not_mem_nonunits hKV htc (sub_mem hc hd) (sub_ne_zero.2 hcd)
  rwa [sub_add_sub_cancel] at this

lemma mem_of_sub_mem {t c : FunField k} (hKV : ∀ z ∈ baseField F, z ∈ V) (hc : c ∈ baseField F)
    (h : t - c ∈ V) : t ∈ V := by
  have := add_mem h (hKV c hc)
  rwa [sub_add_cancel] at this

end Places

variable [IsAlgClosed k] [CharZero k]


 
theorem trichotomy (hPR : LemmaPRWeak k) {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F) :
    HasPolyForm F G ∨ HasLaurentForm F G ∨ ThreePoles F G := by
  classical
  obtain ⟨t, ht⟩ := hF
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)
  have htrt : Transcendental (baseField F) t :=
    transcendental_generator (adjoin_generator_eq_top ht) hGtr
  
  have gdata : ∀ w : FunField k, t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} →
      IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} = ⊤ ∧
      IntermediateField.adjoin (baseField F) {w} = ⊤ ∧ Transcendental (baseField F) w := by
    intro w hw
    have h1 := gen_of_mem ht hw
    exact ⟨h1, adjoin_generator_eq_top h1, transcendental_generator (adjoin_generator_eq_top h1) hGtr⟩
  have hKA : ∀ w c, c ∈ baseField F → c ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} :=
    fun w c hc => baseField_le_adjoin w hc
  
  have hpt : ∀ V ∈ poleSet F G, t ∈ V → ∃ a, IsFinPole F G t a ∧ t - a ∈ V.nonunits := by
    intro V hV htV
    obtain ⟨c, hc, hcV⟩ := hPR F G hK t ht V hV htV
    exact ⟨c, ⟨hc, V, hV, hcV⟩, hcV⟩
  by_cases h1 : ∃ a, IsFinPole F G t a
  swap
  · 
    left
    obtain ⟨-, htop, htr⟩ := gdata t (self_mem_adjoin t)
    refine ⟨t, ht, poly_of_no_finite_pole htop htr fun V hKV htV => ?_⟩
    by_contra hG
    obtain ⟨a, hfa, -⟩ := hpt V (mem_poleSet_iff.2 ⟨hKV, hG⟩) htV
    exact h1 ⟨a, hfa⟩
  obtain ⟨a, ha, Va, hVa, hta⟩ := h1
  have hta0 : t - a ≠ 0 := sub_ne_zero_of_transcendental htrt ha
  by_cases h2 : ∃ b, IsFinPole F G t b ∧ b ≠ a
  swap
  · have honly : ∀ c, IsFinPole F G t c → c = a := fun c hc => by
      by_contra hca; exact h2 ⟨c, hc, hca⟩
    by_cases hinf : ∃ V ∈ poleSet F G, t ∉ V
    · 
      right; left
      have hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, t - a} := by
        have := add_mem (self_mem_adjoin (F := F) (t - a)) (hKA (t - a) a ha)
        rwa [sub_add_cancel] at this
      obtain ⟨hgen, htop, htr⟩ := gdata _ hmem
      obtain ⟨n, p, hn, hnd, hp0, hG⟩ := laurent_of_poles_zero_inf (z := (algebraMap (Poly2 k) (FunField k)) G) htop htr
        (fun V hKV hwV hG => by
          obtain ⟨c, hfc, hcV⟩ := hpt V (mem_poleSet_iff.2 ⟨hKV, hG⟩) (mem_of_sub_mem hKV ha hwV)
          rw [honly c hfc] at hcV; exact hcV)
        ⟨Va, hVa.1, hta, hVa.2⟩
        (by
          obtain ⟨Vi, hVi, hti⟩ := hinf
          exact ⟨Vi, hVi.1, fun hw => hti (mem_of_sub_mem hVi.1 ha hw), hVi.2⟩)
      exact ⟨t - a, hgen, n, p, hn, hnd, hp0, hG⟩
    · 
      left
      have hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, (t - a)⁻¹} := by
        have := add_mem (inv_mem (self_mem_adjoin (F := F) (t - a)⁻¹)) (hKA (t - a)⁻¹ a ha)
        rwa [inv_inv, sub_add_cancel] at this
      obtain ⟨hgen, htop, htr⟩ := gdata _ hmem
      refine ⟨(t - a)⁻¹, hgen, poly_of_no_finite_pole htop htr fun V hKV hwV => ?_⟩
      by_contra hG
      have htV : t ∈ V := by
        by_contra htV; exact hinf ⟨V, (mem_poleSet_iff.2 ⟨hKV, hG⟩), htV⟩
      obtain ⟨c, hfc, hcV⟩ := hpt V (mem_poleSet_iff.2 ⟨hKV, hG⟩) htV
      rw [honly c hfc] at hcV
      have := mul_mem_nonunits V hcV hwV
      rw [mul_inv_cancel₀ hta0] at this
      exact one_not_mem_nonunits V this
  obtain ⟨b, ⟨hb, Vb, hVb, htb⟩, hba⟩ := h2
  have hab : a ≠ b := fun h => hba h.symm
  have hd0 : b - a ≠ 0 := sub_ne_zero.2 hba
  have hdK : b - a ∈ baseField F := sub_mem hb ha
  by_cases hinf : ∃ V ∈ poleSet F G, t ∉ V
  · 
    right; right
    obtain ⟨Vi, hVi, hti⟩ := hinf
    set s := (t - a) / (b - a) with hs
    have hts : t = s * (b - a) + a := by rw [hs, div_mul_cancel₀ _ hd0, sub_add_cancel]
    have hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, s} := by
      rw [hts]
      exact add_mem (mul_mem (self_mem_adjoin s) (hKA s _ hdK)) (hKA s a ha)
    refine ⟨s, (gdata s hmem).1, ⟨Va, hVa, ?_⟩, ⟨Vb, hVb, ?_⟩, ⟨Vi, hVi, ?_⟩⟩
    · rw [hs, div_eq_mul_inv]
      exact mul_mem_nonunits Va hta (hVa.1 _ (inv_mem hdK))
    · have e : s - 1 = (t - b) * (b - a)⁻¹ := by
        rw [hs, div_sub_one hd0, div_eq_mul_inv]; ring
      rw [e]
      exact mul_mem_nonunits Vb htb (hVb.1 _ (inv_mem hdK))
    · intro hsV
      apply hti
      rw [hts]
      exact add_mem (mul_mem hsV (hVi.1 _ hdK)) (hVi.1 a ha)
  have hnoinf : ∀ V ∈ poleSet F G, t ∈ V := fun V hV => by
    by_contra htV; exact hinf ⟨V, hV, htV⟩
  have htb0 : t - b ≠ 0 := sub_ne_zero_of_transcendental htrt hb
  by_cases h3 : ∃ c, IsFinPole F G t c ∧ c ≠ a ∧ c ≠ b
  · 
    right; right
    obtain ⟨c, ⟨hc, Vc, hVc, htc⟩, hca, hcb⟩ := h3
    have htc0 : t - c ≠ 0 := sub_ne_zero_of_transcendental htrt hc
    have hbc0 : b - c ≠ 0 := sub_ne_zero.2 (fun h => hcb h.symm)
    have hac0 : a - c ≠ 0 := sub_ne_zero.2 (fun h => hca h.symm)
    set s := (b - c) * (t - a) / ((b - a) * (t - c)) with hs
    have hden : (b - a) * (t - c) ≠ 0 := mul_ne_zero hd0 htc0
    have hss : s * ((b - a) * (t - c)) = (b - c) * (t - a) := by rw [hs, div_mul_cancel₀ _ hden]
    have hq : (b - a) * s - (b - c) ≠ 0 := by
      intro h
      have : (b - c) * (a - c) = 0 := by linear_combination (-(t - c)) * h + hss
      exact mul_ne_zero hbc0 hac0 this
    have hts : t = ((b - a) * s * c - (b - c) * a) / ((b - a) * s - (b - c)) := by
      rw [eq_div_iff hq]; linear_combination hss
    have hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, s} := by
      rw [hts]
      have hsA := self_mem_adjoin (F := F) s
      have hba' := hKA s _ hdK
      have hbc' := hKA s _ (sub_mem hb hc)
      exact div_mem (sub_mem (mul_mem (mul_mem hba' hsA) (hKA s c hc)) (mul_mem hbc' (hKA s a ha)))
        (sub_mem (mul_mem hba' hsA) hbc')
    refine ⟨s, (gdata s hmem).1, ⟨Va, hVa, ?_⟩, ⟨Vb, hVb, ?_⟩, ⟨Vc, hVc, ?_⟩⟩
    · have hu := inv_mem_of_not_mem_nonunits Va (sub_not_mem_nonunits hVa.1 hta ha hc hca.symm)
      have e : s = (t - a) * ((b - c) * (b - a)⁻¹ * (t - c)⁻¹) := by
        rw [hs, div_eq_mul_inv, mul_inv]; ring
      rw [e]
      exact mul_mem_nonunits Va hta (mul_mem (mul_mem (hVa.1 _ (sub_mem hb hc))
        (hVa.1 _ (inv_mem hdK))) hu)
    · have hu := inv_mem_of_not_mem_nonunits Vb (sub_not_mem_nonunits hVb.1 htb hb hc hcb.symm)
      have e : s - 1 = (t - b) * ((a - c) * (b - a)⁻¹ * (t - c)⁻¹) := by
        rw [hs, div_sub_one hden, div_eq_mul_inv, mul_inv]; ring
      rw [e]
      exact mul_mem_nonunits Vb htb (mul_mem (mul_mem (hVb.1 _ (sub_mem ha hc))
        (hVb.1 _ (inv_mem hdK))) hu)
    · intro hsV
      have h1 : (b - c) * (t - a) ∈ Vc.nonunits := by
        have h' : (t - c) * ((b - a) * s) ∈ Vc.nonunits :=
          mul_mem_nonunits Vc htc (mul_mem (hVc.1 _ hdK) hsV)
        rw [← hss]; convert h' using 1; ring
      have h2 := mem_nonunits_of_mul Vc h1 (sub_not_mem_nonunits hVc.1 htc hc ha hca)
        (sub_ne_zero_of_transcendental htrt ha)
      exact baseField_not_mem_nonunits hVc.1 (sub_mem hb hc) hbc0 h2
  · 
    right; left
    have honly : ∀ c, IsFinPole F G t c → c = a ∨ c = b := fun c hc => by
      by_contra h; exact h3 ⟨c, hc, (not_or.1 h).1, (not_or.1 h).2⟩
    set w := (t - a) / (t - b) with hw
    have hww : w * (t - b) = t - a := by rw [hw, div_mul_cancel₀ _ htb0]
    have hw1 : w - 1 ≠ 0 := by
      intro h
      have : a - b = 0 := by linear_combination hww - (t - b) * h
      exact sub_ne_zero.2 hab this
    have hts : t = (w * b - a) / (w - 1) := by
      rw [eq_div_iff hw1]; linear_combination hww
    have hmem : t ∈ IntermediateField.adjoin k {(algebraMap (Poly2 k) (FunField k)) F, w} := by
      rw [hts]
      exact div_mem (sub_mem (mul_mem (self_mem_adjoin w) (hKA w b hb)) (hKA w a ha))
        (sub_mem (self_mem_adjoin w) (one_mem _))
    obtain ⟨hgen, htop, htr⟩ := gdata _ hmem
    
    have hat : ∀ V : ValuationSubring (FunField k), (∀ z ∈ baseField F, z ∈ V) →
        t - a ∈ V.nonunits → w ∈ V.nonunits := by
      intro V hKV h
      have hu := inv_mem_of_not_mem_nonunits V (sub_not_mem_nonunits hKV h ha hb hab)
      rw [hw, div_eq_mul_inv]
      exact mul_mem_nonunits V h hu
    
    have hbt : ∀ V : ValuationSubring (FunField k), (∀ z ∈ baseField F, z ∈ V) →
        t - b ∈ V.nonunits → w ∉ V := by
      intro V hKV h hwV
      have := mul_mem_nonunits V h hwV
      rw [mul_comm, hww] at this
      exact sub_not_mem_nonunits hKV h hb ha hba this
    obtain ⟨n, p, hn, hnd, hp0, hG⟩ := laurent_of_poles_zero_inf (z := (algebraMap (Poly2 k) (FunField k)) G) htop htr
      (fun V hKV hwV hG => by
        obtain ⟨c, hfc, hcV⟩ := hpt V (mem_poleSet_iff.2 ⟨hKV, hG⟩) (hnoinf V (mem_poleSet_iff.2 ⟨hKV, hG⟩))
        rcases honly c hfc with rfl | rfl
        · exact hat V hKV hcV
        · exact absurd hwV (hbt V hKV hcV))
      ⟨Va, hVa.1, hat Va hVa.1 hta, hVa.2⟩ ⟨Vb, hVb.1, hbt Vb hVb.1 htb, hVb.2⟩
    exact ⟨w, hgen, n, p, hn, hnd, hp0, hG⟩


 
theorem three_le_poleCount_of_not_forms (hPR : LemmaPRWeak k) {F G : Poly2 k} (hK : IsKeller F G)
    (hF : IsFieldGenerator F) (hP : ¬ HasPolyForm F G) (hL : ¬ HasLaurentForm F G) :
    3 ≤ poleCount F G := by
  rcases trichotomy hPR hK hF with h | h | ⟨s, hs, ⟨V0, hV0, h0⟩, ⟨V1, hV1, h1⟩, ⟨Vi, hVi, hi⟩⟩
  · exact absurd h hP
  · exact absurd h hL
  have hGtr : Transcendental (baseField F) ((algebraMap (Poly2 k) (FunField k)) G) :=
    transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK)
  have htop := adjoin_generator_eq_top hs
  have hfin := poleSet_finite (G := G) htop (transcendental_generator htop hGtr)
  show 2 < (poleSet F G).ncard
  refine (Set.two_lt_ncard_iff hfin).2 ⟨V0, V1, Vi, hV0, hV1, hVi, ?_, ?_, ?_⟩
  · rintro rfl
    have := sub_mem h0 h1
    rw [sub_sub_cancel] at this
    exact one_not_mem_nonunits V0 this
  · rintro rfl
    exact hi (mem_of_mem_nonunits V0 h0)
  · rintro rfl
    apply hi
    have := add_mem (mem_of_mem_nonunits V1 h1) (one_mem V1)
    rwa [sub_add_cancel] at this

end RationalFibre.Bridge
