import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Valued

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/Lift.lean
-/

open Polynomial

namespace RationalFibre.C2

section F3

variable {K : Type*} [Field K]

 
theorem exists_ne_zero_root [IsAlgClosed K] (P : K[X]) {i j : ℕ} (hij : i < j) (hi : P.coeff i ≠ 0)
    (hj : P.coeff j ≠ 0) : ∃ σ : K, σ ≠ 0 ∧ P.IsRoot σ := by
  classical
  by_contra hcon
  push Not at hcon
  have hP : P ≠ 0 := by rintro rfl; simp at hi
  have hroots : ∀ b ∈ P.roots, b = 0 := by
    intro b hb
    by_contra hb0
    exact hcon b hb0 ((mem_roots hP).1 hb)
  have hrep := Multiset.eq_replicate_of_mem hroots
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero] at hsplit
  rw [← hsplit, coeff_C_mul_X_pow] at hi hj
  split_ifs at hi hj with h1 h2
  · omega
  · exact hj rfl
  · exact hi rfl
  · exact hi rfl

end F3

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

 
theorem mem_of_monic_root {P : A[X]} (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree) {z : Ω}
    (hz : (P.map (algebraMap A Ω)).eval z = 0) : z ∈ A := by
  by_contra hzA
  have hv : 1 < A.valuation z := by
    rw [← not_le, A.valuation_le_one_iff]; exact hzA
  have hdeg' : (P.map (algebraMap A Ω)).natDegree ≤ P.natDegree := natDegree_map_le
  have hc : ∀ j, A.valuation ((P.map (algebraMap A Ω)).coeff j) ≤ 1 := by
    intro j; rw [coeff_map]; exact (A.valuation_le_one_iff _).2 (P.coeff j).2
  have := RationalFibre.IC.coeff_lt_one_of_root A hdeg hdeg' hc hv hz
  rw [coeff_map, hmon.coeff_natDegree, map_one, map_one] at this
  exact lt_irrefl _ this

lemma map_residue_surj (p : (IsLocalRing.ResidueField A)[X]) :
    p ∈ Polynomial.lifts (IsLocalRing.residue A) := by
  rw [lifts_iff_coeff_lifts]
  intro n
  exact IsLocalRing.residue_surjective (p.coeff n)


 
theorem residue_isAlgClosed [IsAlgClosed Ω] : IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root _ (fun p hmon hirr => ?_)
  obtain ⟨P, hPmap, hPdeg, hPmon⟩ := lifts_and_natDegree_eq_and_monic (map_residue_surj A p) hmon
  have hdeg1 : 1 ≤ P.natDegree := by
    rw [hPdeg]; exact Irreducible.natDegree_pos hirr
  have hdegΩ : (P.map (algebraMap A Ω)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective A Ω), degree_eq_natDegree hPmon.ne_zero]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hdeg1)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdegΩ
  have hzA : z ∈ A := mem_of_monic_root A hPmon hdeg1 hz
  refine ⟨IsLocalRing.residue A ⟨z, hzA⟩, ?_⟩
  have h0 : P.eval (⟨z, hzA⟩ : A) = 0 := by
    apply FaithfulSMul.algebraMap_injective A Ω
    rw [map_zero, ← hz, eval_map, ← eval₂_hom]
    rfl
  rw [← hPmap, eval_map, eval₂_hom, h0, map_zero]

 
theorem residue_charZero [CharZero Ω] (hn : ∀ n : ℕ, n ≠ 0 → ((n : Ω))⁻¹ ∈ A) :
    CharZero (IsLocalRing.ResidueField A) := by
  refine charZero_of_inj_zero (fun n h => ?_)
  by_contra hne
  have hn0 : (n : Ω) ≠ 0 := Nat.cast_ne_zero.2 hne
  have hu : IsUnit (n : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨((n : Ω))⁻¹, hn n hne⟩, ?_⟩
    apply Subtype.ext
    simp [hn0]
  have : IsLocalRing.residue A (n : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
  rw [map_natCast] at this
  exact this h

 
lemma prod_X_sub_C_eq (s : Multiset Ω) (hs : ∀ δ ∈ s, δ ≠ 0) :
    (s.map (fun δ => X - C δ)).prod =
      C (s.map (fun δ => -δ)).prod * (s.map (fun δ => 1 - C δ⁻¹ * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, ih (fun δ hδ => hs δ (Multiset.mem_cons_of_mem hδ)),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, map_mul]
    have h : C a * C a⁻¹ = (1 : Ω[X]) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    have : X - C a = -C a * (1 - C a⁻¹ * X) := by linear_combination (-X) * h
    rw [this]; simp only [map_neg]; ring

lemma prod_one_sub_mem_lifts (s : Multiset Ω) (hs : ∀ δ ∈ s, δ⁻¹ ∈ A) :
    (s.map (fun δ => 1 - C δ⁻¹ * X)).prod ∈ Polynomial.lifts (algebraMap A Ω) := by
  apply Subsemiring.multiset_prod_mem
  intro f hf
  obtain ⟨δ, hδ, rfl⟩ := Multiset.mem_map.1 hf
  refine ⟨1 - C (⟨δ⁻¹, hs δ hδ⟩ : A) * X, ?_⟩
  simp

lemma eval_zero_prod_one_sub (s : Multiset Ω) :
    ((s.map (fun δ => 1 - C δ⁻¹ * X)).prod).eval 0 = 1 := by
  rw [eval_multiset_prod, Multiset.map_map]
  simp

 
theorem exists_root_lift [IsAlgClosed Ω] (P : A[X])
    (hP : P.map (IsLocalRing.residue A) ≠ 0) {σ : IsLocalRing.ResidueField A}
    (hσ : (P.map (IsLocalRing.residue A)).IsRoot σ) :
    ∃ s : A, (P.map (algebraMap A Ω)).eval (s : Ω) = 0 ∧ IsLocalRing.residue A s = σ := by
  classical
  set res := IsLocalRing.residue A
  set v := A.valuation
  obtain ⟨s₀, hs₀⟩ := IsLocalRing.residue_surjective σ
  set Q : A[X] := P.comp (X + C s₀) with hQdef
  have hQbar : Q.map res = (P.map res).comp (X + C σ) := by
    rw [hQdef, map_comp, Polynomial.map_add, map_X, map_C, hs₀]
  have hQbar0 : Q.map res ≠ 0 := by
    rw [hQbar]
    intro h
    rcases (comp_eq_zero_iff.1 h) with h1 | ⟨-, h2⟩
    · exact hP h1
    · have := congrArg natDegree h2
      rw [natDegree_C, natDegree_X_add_C] at this
      exact one_ne_zero this
  have hQ0 : Q ≠ 0 := by rintro h; rw [h, Polynomial.map_zero] at hQbar0; exact hQbar0 rfl
  set QΩ := Q.map (algebraMap A Ω) with hQΩ
  have hQΩ0 : QΩ ≠ 0 := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective A Ω)).2 hQ0
  
  have hQeval0 : res (Q.eval 0) = 0 := by
    rw [← eval₂_hom, ← eval_map, hQbar, eval_comp]
    simpa using hσ
  have hv0 : v (QΩ.eval 0) < 1 := by
    have h1 : QΩ.eval 0 = ((Q.eval 0 : A) : Ω) := by
      rw [hQΩ, eval_map, ← map_zero (algebraMap A Ω), eval₂_hom]; rfl
    rw [h1]
    exact (A.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 hQeval0)
  
  have hex : ∃ δ ∈ QΩ.roots, v δ < 1 := by
    by_contra hno
    push Not at hno
    have hne : ∀ δ ∈ QΩ.roots, δ ≠ 0 := by
      intro δ hδ h0; have := hno δ hδ; rw [h0, map_zero] at this; exact not_le.2 zero_lt_one this
    have hinv : ∀ δ ∈ QΩ.roots, δ⁻¹ ∈ A := by
      intro δ hδ
      rw [← A.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ (hno δ hδ)
    have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := QΩ))
    rw [prod_X_sub_C_eq _ hne, ← mul_assoc, ← map_mul] at hsplit
    set W := (QΩ.roots.map (fun δ => 1 - C δ⁻¹ * X)).prod
    set c := QΩ.leadingCoeff * (QΩ.roots.map (fun δ => -δ)).prod
    have hc : c = QΩ.eval 0 := by
      have := congrArg (eval 0) hsplit
      rw [eval_mul, eval_C, eval_zero_prod_one_sub, mul_one] at this
      exact this
    have hW := prod_one_sub_mem_lifts A QΩ.roots hinv
    rw [lifts_iff_coeff_lifts] at hW
    
    apply hQbar0
    ext n
    rw [coeff_map, Polynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
    have hcoef : ((Q.coeff n : A) : Ω) = c * W.coeff n := by
      have : QΩ.coeff n = (C c * W).coeff n := by rw [hsplit]
      rw [coeff_C_mul, hQΩ, coeff_map] at this
      exact this
    show v ((Q.coeff n : A) : Ω) < 1
    rw [hcoef, map_mul, hc]
    obtain ⟨w, hw⟩ := hW n
    have hwv : v (W.coeff n) ≤ 1 := by rw [← hw]; exact (A.valuation_le_one_iff _).2 w.2
    calc v (QΩ.eval 0) * v (W.coeff n) ≤ v (QΩ.eval 0) * 1 := by gcongr
      _ = v (QΩ.eval 0) := mul_one _
      _ < 1 := hv0
  obtain ⟨δ, hδroot, hδv⟩ := hex
  have hδA : δ ∈ A := (A.valuation_le_one_iff δ).1 hδv.le
  refine ⟨s₀ + ⟨δ, hδA⟩, ?_, ?_⟩
  · have h1 := (mem_roots hQΩ0).1 hδroot
    rw [IsRoot, hQΩ, hQdef, Polynomial.map_comp, eval_comp] at h1
    simpa [add_comm] using h1
  · rw [map_add, hs₀]
    have : res ⟨δ, hδA⟩ = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]; exact hδv
    rw [this, add_zero]

end RationalFibre.C2
