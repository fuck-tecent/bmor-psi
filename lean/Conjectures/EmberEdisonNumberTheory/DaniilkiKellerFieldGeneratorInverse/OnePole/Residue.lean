import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.IC.Valued

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/Residue.lean
-/

open Polynomial IsLocalRing

namespace RationalFibre.OnePole

section Generic

variable {L : Type*} [Field L]

 
theorem exists_map_eq (A : ValuationSubring L) {p : L[X]} (hp : ∀ i, p.coeff i ∈ A) :
    ∃ p₀ : A[X], p₀.map (algebraMap A L) = p := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun n => ⟨⟨_, hp n⟩, rfl⟩

 
theorem coeff_comp_mem (A : ValuationSubring L) {p q : L[X]} (hp : ∀ i, p.coeff i ∈ A)
    (hq : ∀ i, q.coeff i ∈ A) (i : ℕ) : (p.comp q).coeff i ∈ A := by
  obtain ⟨p₀, rfl⟩ := exists_map_eq A hp
  obtain ⟨q₀, rfl⟩ := exists_map_eq A hq
  rw [← Polynomial.map_comp, coeff_map]
  exact Subtype.prop _

 
theorem mem_of_monic_root (A : ValuationSubring L) {q : A[X]} (hq : q.Monic) (hdeg : 1 ≤ q.natDegree)
    {z : L} (hz : (q.map (algebraMap A L)).eval z = 0) : z ∈ A := by
  by_contra hzA
  have hv : 1 < A.valuation z := by
    rw [← not_le, A.valuation_le_one_iff]; exact hzA
  have hnd : (q.map (algebraMap A L)).natDegree = q.natDegree := hq.natDegree_map _
  have h := IC.coeff_lt_one_of_root A (n := q.natDegree) hdeg hnd.le
    (fun j => by rw [coeff_map]; exact (A.valuation_le_one_iff _).2 (q.coeff j).2) hv hz
  rw [coeff_map, hq.coeff_natDegree, map_one, map_one] at h
  exact lt_irrefl _ h


 
theorem charZero_residueField {k : Type*} [Field k] [CharZero k] (A : ValuationSubring L) (f : k →+* L)
    (hf : ∀ a, f a ∈ A) : CharZero (ResidueField A) := by
  refine charZero_of_inj_zero fun n hn => by_contra fun hn0 => ?_
  have hk : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hL : ((n : A) : L) = f n := by simp
  have hu : IsUnit (n : A) := by
    rw [A.valuation_eq_one_iff]
    refine IC.valuation_eq_one_of_mem_of_inv_mem A ?_ (Subtype.prop _) ?_
    · rw [hL]; exact (map_ne_zero f).2 hk
    · rw [hL, ← map_inv₀]; exact hf _
  exact (residue_ne_zero_iff_isUnit _).2 hu (by rw [map_natCast]; exact hn)

end Generic

variable {Ω : Type*} [Field Ω]


 
theorem isAlgClosed_residueField [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) :
    IsAlgClosed (ResidueField 𝒪) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  have hlift : p ∈ lifts (residue 𝒪) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact residue_surjective _
  obtain ⟨q, hqp, hqdeg, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hp
  have hdeg : 1 ≤ q.natDegree := by
    rw [hqdeg]
    refine Nat.one_le_iff_ne_zero.2 fun h => hirr.not_isUnit ?_
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp h]
    exact isUnit_one
  have hdeg' : (q.map (algebraMap 𝒪 Ω)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hqm.map _).ne_zero, hqm.natDegree_map]
    exact_mod_cast (by omega : q.natDegree ≠ 0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg'
  have hz𝒪 : z ∈ 𝒪 := mem_of_monic_root 𝒪 hqm hdeg hz.eq_zero
  refine ⟨residue 𝒪 ⟨z, hz𝒪⟩, ?_⟩
  have h0 : q.eval (⟨z, hz𝒪⟩ : 𝒪) = 0 := by
    apply Subtype.val_injective
    have := hz.eq_zero
    rw [show z = algebraMap 𝒪 Ω ⟨z, hz𝒪⟩ from rfl, eval_map_apply] at this
    exact this
  rw [← hqp, eval_map_apply, h0, map_zero]


 
theorem exists_root_derivative_not_root {κ : Type*} [Field κ] [IsAlgClosed κ] [CharZero κ]
    {f : κ[X]} (hf : f ≠ 0) {α β : κ} (hαβ : α ≠ β) (hα : f.IsRoot α) (hβ : f.IsRoot β) :
    ∃ γ, f.derivative.IsRoot γ ∧ ¬ f.IsRoot γ := by
  classical
  by_contra H
  push Not at H
  have hle : f.derivative.roots ≤ f.roots - f.roots.dedup := by
    rw [Multiset.le_iff_count]
    intro γ
    rw [Multiset.count_sub, count_roots, count_roots]
    by_cases hγ : f.derivative.IsRoot γ
    · have hfγ := H γ hγ
      rw [derivative_rootMultiplicity_of_root hfγ, Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _)
        (Multiset.mem_dedup.2 ((mem_roots hf).2 hfγ))]
    · rw [rootMultiplicity_eq_zero hγ]
      exact Nat.zero_le _
  have hcard2 : 2 ≤ Multiset.card f.roots.dedup := by
    have hsub : ({α, β} : Finset κ) ⊆ f.roots.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset, mem_roots hf]
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hαβ, Multiset.card_toFinset] at this
    exact this
  have hdl : f.roots.dedup ≤ f.roots := Multiset.dedup_le _
  have hc := Multiset.card_le_card hle
  rw [Multiset.card_sub hdl, IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_derivative] at hc
  have hn : 2 ≤ f.natDegree := by
    calc 2 ≤ Multiset.card f.roots.dedup := hcard2
      _ ≤ Multiset.card f.roots := Multiset.card_le_card hdl
      _ = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  omega


 
theorem exists_root_lift [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) (P : 𝒪[X])
    (hP : P.map (residue 𝒪) ≠ 0) {γ : ResidueField 𝒪} (hγ : (P.map (residue 𝒪)).IsRoot γ) :
    ∃ σ : 𝒪, (P.map (algebraMap 𝒪 Ω)).IsRoot σ ∧ residue 𝒪 σ = γ := by
  classical
  obtain ⟨c, rfl⟩ := residue_surjective γ
  by_contra H
  push Not at H
  
  have hroots : ∀ δ ∈ (P.map (algebraMap 𝒪 Ω)).roots, δ - (c : Ω) ≠ 0 ∧ (δ - (c : Ω))⁻¹ ∈ 𝒪 := by
    intro δ hδ
    by_contra hbad
    have hlt : 𝒪.valuation (δ - c) < 1 := by
      rw [IC.valuation_lt_one_iff']
      by_cases h0 : δ - (c : Ω) = 0
      · exact Or.inl h0
      · exact Or.inr fun h => hbad ⟨h0, h⟩
    have hδc : δ - (c : Ω) ∈ 𝒪 := (𝒪.valuation_le_one_iff _).1 hlt.le
    have hδ𝒪 : δ ∈ 𝒪 := by simpa using add_mem hδc c.2
    apply H ⟨δ, hδ𝒪⟩ (isRoot_of_mem_roots hδ)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff]
    exact hlt
  set Q := P.map (algebraMap 𝒪 Ω) with hQ
  have hsplit : C Q.leadingCoeff * (Q.roots.map fun a => X - C a).prod = Q :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hfac : ∀ δ ∈ Q.roots,
      X - C δ = C ((c : Ω) - δ) * (1 - C (δ - (c : Ω))⁻¹ * (X - C (c : Ω))) := by
    intro δ hδ
    have h0 := (hroots δ hδ).1
    have h : ((c : Ω) - δ) * (δ - c)⁻¹ = -1 := by rw [← neg_sub, neg_mul, mul_inv_cancel₀ h0]
    have e : C ((c : Ω) - δ) * (1 - C (δ - (c : Ω))⁻¹ * (X - C (c : Ω))) =
        C ((c : Ω) - δ) - C (((c : Ω) - δ) * (δ - c)⁻¹) * (X - C (c : Ω)) := by
      rw [C_mul]; ring
    rw [e, h]
    simp only [map_neg, map_one, map_sub]
    ring
  set R := (Q.roots.map fun a => (1 - C (a - (c : Ω))⁻¹ * (X - C (c : Ω)))).prod with hR
  set κ0 := Q.leadingCoeff * (Q.roots.map fun a => (c : Ω) - a).prod with hκ0
  have hQR : Q = C κ0 * R := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul, hκ0, hR, C_mul, map_multiset_prod,
      Multiset.map_map, mul_assoc]
    rfl
  have hRl : R ∈ lifts (algebraMap 𝒪 Ω) := by
    apply Subsemiring.multiset_prod_mem
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mem_lifts]
    refine ⟨1 - C ⟨_, (hroots a ha).2⟩ * (X - C c), ?_⟩
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_C, map_X]
    rfl
  have hR1 : R.eval (c : Ω) = 1 := by
    rw [hR, eval_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    rw [Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx
    simp
  have hQc : Q.eval (c : Ω) = κ0 := by
    rw [hQR, eval_mul, eval_C, hR1, mul_one]
  have hPc : Q.eval (c : Ω) = ((P.eval c : 𝒪) : Ω) := by
    rw [hQ, show (c : Ω) = algebraMap 𝒪 Ω c from rfl, eval_map_apply]
    rfl
  have hvc : 𝒪.valuation κ0 < 1 := by
    have := hγ.eq_zero
    rw [eval_map_apply, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff] at this
    rw [← hQc, hPc]
    exact this
  apply hP
  ext n
  rw [coeff_map, coeff_zero, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff]
  have hn : ((P.coeff n : 𝒪) : Ω) = Q.coeff n := by rw [hQ, coeff_map]; rfl
  rw [hn, hQR, coeff_C_mul, map_mul]
  obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts R).1 hRl n
  have hr1 : 𝒪.valuation (R.coeff n) ≤ 1 := by
    rw [← hr]; exact (𝒪.valuation_le_one_iff _).2 r.2
  calc 𝒪.valuation κ0 * 𝒪.valuation (R.coeff n) ≤ 𝒪.valuation κ0 * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact hvc


 
theorem exists_crit_unit [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) [CharZero (ResidueField 𝒪)]
    {P : Ω[X]} (hP : ∀ i, P.coeff i ∈ 𝒪) (hu : ∃ i, 𝒪.valuation (P.coeff i) = 1)
    (h0 : 𝒪.valuation (P.eval 0) < 1) {s₁ : Ω} (hs₁ : 𝒪.valuation s₁ = 1)
    (h1 : 𝒪.valuation (P.eval s₁) < 1) :
    ∃ σ ∈ 𝒪, P.derivative.eval σ = 0 ∧ 𝒪.valuation (P.eval σ) = 1 := by
  haveI := isAlgClosed_residueField 𝒪
  obtain ⟨P₀, rfl⟩ := exists_map_eq 𝒪 hP
  have hev : ∀ x : 𝒪, (P₀.map (algebraMap 𝒪 Ω)).eval (x : Ω) = ((P₀.eval x : 𝒪) : Ω) := by
    intro x
    rw [show (x : Ω) = algebraMap 𝒪 Ω x from rfl, eval_map_apply]
    rfl
  have hres : ∀ x : 𝒪, (P₀.map (residue 𝒪)).eval (residue 𝒪 x) = residue 𝒪 (P₀.eval x) :=
    fun x => eval_map_apply _ x
  
  have hne : P₀.map (residue 𝒪) ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    rw [coeff_map] at hi
    have hunit : IsUnit (P₀.coeff i) := (𝒪.valuation_eq_one_iff _).2 hi
    intro h
    have := congrArg (fun p => p.coeff i) h
    simp only [coeff_map, coeff_zero] at this
    exact (residue_ne_zero_iff_isUnit _).2 hunit this
  
  have hs𝒪 : s₁ ∈ 𝒪 := (𝒪.valuation_le_one_iff _).1 hs₁.le
  set s : 𝒪 := ⟨s₁, hs𝒪⟩
  have hsu : residue 𝒪 s ≠ 0 :=
    (residue_ne_zero_iff_isUnit _).2 ((𝒪.valuation_eq_one_iff _).2 hs₁)
  have hroot0 : (P₀.map (residue 𝒪)).IsRoot (residue 𝒪 0) := by
    rw [IsRoot.def, hres, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff, ← hev]
    exact h0
  have hroot1 : (P₀.map (residue 𝒪)).IsRoot (residue 𝒪 s) := by
    rw [IsRoot.def, hres, residue_eq_zero_iff, 𝒪.valuation_lt_one_iff, ← hev]
    exact h1
  have hneq : residue 𝒪 0 ≠ residue 𝒪 s := by rw [map_zero]; exact hsu.symm
  obtain ⟨γ, hγ', hγ⟩ := exists_root_derivative_not_root hne hneq hroot0 hroot1
  rw [derivative_map] at hγ'
  
  have hne' : (derivative P₀).map (residue 𝒪) ≠ 0 := by
    intro h
    rw [← derivative_map] at h
    have hC := eq_C_of_derivative_eq_zero h
    have hc0 : (P₀.map (residue 𝒪)).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      have := hroot0.eq_zero
      rwa [map_zero] at this
    rw [hc0, map_zero] at hC
    exact hne hC
  obtain ⟨σ, hσ, hσγ⟩ := exists_root_lift 𝒪 (derivative P₀) hne' hγ'
  refine ⟨σ, σ.2, ?_, ?_⟩
  · rw [derivative_map]; exact hσ.eq_zero
  · rw [hev, ← 𝒪.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, ← hres, hσγ]
    exact hγ

end RationalFibre.OnePole
