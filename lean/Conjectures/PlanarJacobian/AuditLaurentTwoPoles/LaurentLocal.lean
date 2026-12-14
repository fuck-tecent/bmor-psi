import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic
import Conjectures.PlanarJacobian.AuditGeneratorOnePole

/-
Copyright 2026 Daniil Kiselev. Licensed under Apache-2.0.
Adapted from Plane Keller maps whose first coordinate is a field generator,
https://doi.org/10.5281/zenodo.24946576, revision 06d7838.
Modified for the 4.36 toolchain. Selected and regrouped auxiliary results, expanded
local symbols and adjusted proofs. Original files are identified below.
-/

-- RationalFibre/C/LemmaQ.lean
section
open Polynomial

namespace PJOnePole.C2

variable {κ : Type*} [Field κ]

noncomputable def q1 (i : κ) (P : κ[X]) : κ[X] := C i * P + X * derivative P

lemma q1_eval_zero (i : κ) (P : κ[X]) : (q1 i P).eval 0 = i * P.eval 0 := by
  simp [q1]

lemma rootMultiplicity_q1 [CharZero κ] (i : κ) {P : κ[X]} (hP : P ≠ 0) {α : κ} (hα : α ≠ 0)
    (hroot : P.IsRoot α) :
    (q1 i P).rootMultiplicity α + 1 = P.rootMultiplicity α ∧ q1 i P ≠ 0 := by
  obtain ⟨R, hPR, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP α
  have hpos : 0 < P.rootMultiplicity α := (rootMultiplicity_pos hP).2 hroot
  obtain ⟨m, hm⟩ : ∃ m, P.rootMultiplicity α = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hm] at hPR
  have hRα : R.eval α ≠ 0 := by
    intro h0; exact hR (dvd_iff_isRoot.2 h0)
  set W : κ[X] := C i * (X - C α) * R + X * (C ((m : κ) + 1) * R + (X - C α) * derivative R) with hW
  have hQ : q1 i P = W * (X - C α) ^ m := by
    rw [q1, hPR, derivative_mul, derivative_X_sub_C_pow, hW]
    simp only [add_tsub_cancel_right, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one,
      map_natCast]
    ring
  have hWα : W.eval α ≠ 0 := by
    rw [hW]
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    refine mul_ne_zero hα (mul_ne_zero ?_ hRα)
    exact_mod_cast Nat.succ_ne_zero m
  have hW0 : W ≠ 0 := by rintro h; rw [h] at hWα; simp at hWα
  have hQ0 : q1 i P ≠ 0 := by
    rw [hQ]; exact mul_ne_zero hW0 (pow_ne_zero _ (X_sub_C_ne_zero α))
  refine ⟨?_, hQ0⟩
  rw [hQ, rootMultiplicity_mul_X_sub_C_pow hW0, hm,
    rootMultiplicity_eq_zero (fun h => hWα h)]
  ring

theorem exists_root_q1_not_root [IsAlgClosed κ] [CharZero κ] (P : κ[X]) (hP0 : P.eval 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) (i : κ) (hi : i ≠ 0) (hiD : i + (P.natDegree : κ) ≠ 0) :
    ∃ σ : κ, σ ≠ 0 ∧ (q1 i P).IsRoot σ ∧ ¬ P.IsRoot σ := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hP0

  have hcoeff : (q1 i P).coeff P.natDegree = (i + P.natDegree) * P.leadingCoeff := by
    obtain ⟨D, hD⟩ : ∃ D, P.natDegree = D + 1 := ⟨P.natDegree - 1, by omega⟩
    rw [q1, coeff_add, coeff_C_mul, hD, coeff_X_mul, coeff_derivative, ← hD]
    simp only [leadingCoeff, hD]
    push_cast; ring
  have hQ0 : q1 i P ≠ 0 := by
    intro h
    have := hcoeff
    rw [h, coeff_zero] at this
    exact mul_ne_zero hiD (leadingCoeff_ne_zero.2 hP) this.symm
  have hdegQ : (q1 i P).natDegree = P.natDegree := by
    apply le_antisymm
    · rw [q1]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _)
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X]
        have := natDegree_derivative_le P
        omega
    · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact mul_ne_zero hiD (leadingCoeff_ne_zero.2 hP))
  by_contra hcon
  push Not at hcon

  have hle : (q1 i P).roots + P.roots.dedup ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro α
    rw [Multiset.count_add, count_roots, count_roots, Multiset.count_dedup]
    by_cases hQα : (q1 i P).IsRoot α
    · have hα0 : α ≠ 0 := by
        rintro rfl
        rw [IsRoot, q1_eval_zero] at hQα
        exact mul_ne_zero hi hP0 hQα
      have hPα : P.IsRoot α := hcon α hα0 hQα
      have hmem : α ∈ P.roots := (mem_roots hP).2 hPα
      rw [if_pos hmem]
      exact ((rootMultiplicity_q1 i hP hα0 hPα).1).le
    · rw [rootMultiplicity_eq_zero hQα, zero_add]
      split_ifs with hmem
      · exact (rootMultiplicity_pos hP).2 ((mem_roots hP).1 hmem)
      · exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree,
    hdegQ] at hcard
  have hded : P.roots.dedup.card = 0 := by omega
  rw [Multiset.card_eq_zero, Multiset.dedup_eq_zero] at hded
  have := IsAlgClosed.card_roots_eq_natDegree (p := P)
  rw [hded, Multiset.card_zero] at this
  omega

end PJOnePole.C2
end

-- RationalFibre/C/Lift.lean
section
open Polynomial

namespace PJOnePole.C2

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
  have := PJOnePole.IC.coeff_lt_one_of_root A hdeg hdeg' hc hv hz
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

end PJOnePole.C2
end

-- RationalFibre/C/CaseA.lean
section
open Polynomial

namespace PJOnePole.C2

lemma coeff_X_mul_derivative_sub {R : Type*} [CommRing R] (P : R[X]) (n j : ℕ) :
    (X * derivative P - C (n : R) * P).coeff j = ((j : R) - n) * P.coeff j := by
  rw [coeff_sub, coeff_C_mul]
  cases j with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma X_mul_derivative_X_pow {R : Type*} [CommRing R] (r : ℕ) :
    (X : R[X]) * derivative (X ^ r) = C (r : R) * X ^ r := by
  cases r with
  | zero => simp
  | succ k => rw [derivative_X_pow]; simp only [Nat.add_sub_cancel]; ring

lemma X_mul_derivative_sub_C_mul {R : Type*} [CommRing R] (a : R) (P : R[X]) (n : ℕ) :
    X * derivative (C a * P) - C (n : R) * (C a * P) = C a * (X * derivative P - C (n : R) * P) := by
  rw [derivative_C_mul]; ring

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

lemma exists_lift' (p : Ω[X]) (hp : ∀ n, p.coeff n ∈ A) :
    ∃ q : A[X], q.map (algebraMap A Ω) = p := by
  have : p ∈ Polynomial.lifts (algebraMap A Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, by simpa using hq⟩

lemma eval_map_coe (q : A[X]) (s : A) :
    (q.map (algebraMap A Ω)).eval (s : Ω) = ((q.eval s : A) : Ω) := by
  rw [eval_map]; exact eval₂_hom (algebraMap A Ω) s

lemma residue_eval (q : A[X]) (s : A) :
    IsLocalRing.residue A (q.eval s) = (q.map (IsLocalRing.residue A)).eval (IsLocalRing.residue A s) := by
  rw [eval_map, eval₂_hom]

lemma valuation_of_residue_ne_zero {s : A} (h : IsLocalRing.residue A s ≠ 0) :
    A.valuation (s : Ω) = 1 :=
  (A.valuation_eq_one_iff s).1 ((IsLocalRing.residue_ne_zero_iff_isUnit s).1 h)

theorem caseA [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    {i₁ i₂ : ℕ} {m : ℤ} (hm : m < 0) (hlt : i₁ < i₂)
    (h₁ : p.coeff i₁ ≠ 0) (hν₁ : ν i₁ = m) (h₂ : p.coeff i₂ ≠ 0) (hν₂ : ν i₂ = m)
    (hmin : ∀ j, p.coeff j ≠ 0 → m ≤ ν j)
    (hbetween : ∀ j, p.coeff j ≠ 0 → ν j = m → i₁ ≤ j ∧ j ≤ i₂)
    (hn₁ : i₁ ≠ n) (hn₂ : i₂ ≠ n) : False := by
  classical
  set v := A.valuation with hvdef
  set γ := v π with hγdef
  have hγ0 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0)
  set c := p.coeff i₁ with hcdef
  have hc : v c = γ ^ m := by rw [hν i₁ h₁, hν₁]
  set P1 := C c⁻¹ * p with hP1def
  have hP1coeff : ∀ j, P1.coeff j = c⁻¹ * p.coeff j := fun j => coeff_C_mul _
  have hvP1 : ∀ j, p.coeff j ≠ 0 → v (P1.coeff j) = γ ^ (ν j - m) := by
    intro j hj
    rw [hP1coeff, map_mul, map_inv₀, hc, hν j hj, zpow_sub₀ hγ0.ne', div_eq_mul_inv, mul_comm]
  have hP1int : ∀ j, v (P1.coeff j) ≤ 1 := by
    intro j
    by_cases hj : p.coeff j = 0
    · rw [hP1coeff, hj, mul_zero, map_zero]; exact zero_le'
    · rw [hvP1 j hj]
      exact (zpow_le_one_iff_right_of_lt_one₀ hγ0 hπ).2 (by linarith [hmin j hj])
  have hP1unit : ∀ j, v (P1.coeff j) = 1 ↔ (p.coeff j ≠ 0 ∧ ν j = m) := by
    intro j
    constructor
    · intro h
      by_cases hj : p.coeff j = 0
      · rw [hP1coeff, hj, mul_zero, map_zero] at h; exact absurd h zero_ne_one
      · refine ⟨hj, ?_⟩
        rw [hvP1 j hj] at h
        have := hmin j hj
        by_contra hne
        have hpos : 0 < ν j - m := by omega
        have := (zpow_lt_one_iff_right_of_lt_one₀ hγ0 hπ).2 hpos
        rw [h] at this; exact lt_irrefl _ this
    · rintro ⟨hj, hνj⟩; rw [hvP1 j hj, hνj, sub_self, zpow_zero]
  obtain ⟨PA, hPA⟩ := exists_lift' A P1 (fun j => (A.valuation_le_one_iff _).1 (hP1int j))
  set res := IsLocalRing.residue A with hresdef
  set Pb := PA.map res with hPbdef
  have hPAcoeff : ∀ j, ((PA.coeff j : A) : Ω) = P1.coeff j := by
    intro j; rw [← hPA, coeff_map]; rfl
  have hPbcoeff : ∀ j, Pb.coeff j ≠ 0 ↔ (p.coeff j ≠ 0 ∧ ν j = m) := by
    intro j
    rw [hPbdef, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, A.valuation_eq_one_iff, hPAcoeff]
    exact hP1unit j
  have hPb0 : Pb ≠ 0 := by
    intro h
    have := (hPbcoeff i₁).2 ⟨h₁, hν₁⟩
    rw [h, coeff_zero] at this; exact this rfl
  obtain ⟨R, hR, hRX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Pb hPb0 0
  set r := Pb.rootMultiplicity 0 with hrdef
  rw [map_zero, sub_zero] at hR hRX
  have hR0 : R.coeff 0 ≠ 0 := fun h => hRX (X_dvd_iff.2 h)
  have hRne : R ≠ 0 := by rintro rfl; simp at hR0
  have hlow : ∀ j < r, Pb.coeff j = 0 := by
    intro j hj; rw [hR, coeff_X_pow_mul', if_neg (by omega)]
  have hPbr : Pb.coeff r = R.coeff 0 := by rw [hR, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have hr : r = i₁ := by
    apply le_antisymm
    · by_contra h
      push Not at h
      exact ((hPbcoeff i₁).2 ⟨h₁, hν₁⟩) (hlow _ h)
    · have hne : Pb.coeff r ≠ 0 := by rw [hPbr]; exact hR0
      exact (hbetween r ((hPbcoeff r).1 hne).1 ((hPbcoeff r).1 hne).2).1
  have hdegPb : Pb.natDegree = i₂ := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_contra h
      have := (hbetween j ((hPbcoeff j).1 h).1 ((hPbcoeff j).1 h).2).2
      have hj' : i₂ < j := by exact_mod_cast hj
      omega
    · exact (hPbcoeff i₂).2 ⟨h₂, hν₂⟩
  have hdegR : R.natDegree = i₂ - i₁ := by
    have h := congrArg natDegree hR
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hRne, natDegree_X_pow, hdegPb, hr] at h
    omega

  haveI := residue_isAlgClosed A
  obtain ⟨σ, hσ0, hq1, hRσ⟩ := exists_root_q1_not_root R (by rw [← coeff_zero_eq_eval_zero]; exact hR0)
    (by rw [hdegR]; omega) ((i₁ : IsLocalRing.ResidueField A) - n)
    (sub_ne_zero.2 (Nat.cast_injective.ne hn₁))
    (by
      rw [hdegR, Nat.cast_sub hlt.le]
      have : ((i₁ : IsLocalRing.ResidueField A) - n + (i₂ - i₁)) = (i₂ : IsLocalRing.ResidueField A) - n := by
        ring
      rw [this]
      exact sub_ne_zero.2 (Nat.cast_injective.ne hn₂))

  set T : A[X] := X * derivative PA - C (n : A) * PA with hTdef
  have hTb : T.map res = X * derivative Pb - C (n : IsLocalRing.ResidueField A) * Pb := by
    rw [hTdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X, derivative_map, map_C,
      map_natCast]
  have hTbfac : T.map res = X ^ r * q1 ((r : IsLocalRing.ResidueField A) - n) R := by
    rw [hTb, hR, q1, derivative_mul, map_sub]
    have hXd := X_mul_derivative_X_pow (R := IsLocalRing.ResidueField A) r
    linear_combination R * hXd
  have hTbroot : (T.map res).IsRoot σ := by
    rw [IsRoot, hTbfac, eval_mul, hr]
    rw [IsRoot] at hq1
    rw [hq1, mul_zero]
  have hTb0 : T.map res ≠ 0 := by
    intro h
    have : (T.map res).coeff i₂ = (X * derivative Pb - C (n : IsLocalRing.ResidueField A) * Pb).coeff i₂ := by
      rw [hTb]
    rw [h, coeff_zero, coeff_X_mul_derivative_sub] at this
    exact mul_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hn₂)) ((hPbcoeff i₂).2 ⟨h₂, hν₂⟩) this.symm
  obtain ⟨s, hsroot, hsres⟩ := exists_root_lift A T hTb0 hTbroot
  have hsv : v (s : Ω) = 1 := valuation_of_residue_ne_zero A (by rw [hsres]; exact hσ0)
  have hs0 : (s : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hsv; exact zero_ne_one hsv

  have hTmap : T.map (algebraMap A Ω) = C c⁻¹ * (X * derivative p - C (n : Ω) * p) := by
    rw [hTdef, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X, ← derivative_map, map_C,
      map_natCast, hPA, hP1def, X_mul_derivative_sub_C_mul]
  have hc0 : c ≠ 0 := h₁
  have hcrit : (X * derivative p - C (n : Ω) * p).eval (s : Ω) = 0 := by
    have h := hsroot
    rw [hTmap, eval_mul, eval_C] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hc0)
  have hCVs := hCV s hs0 hcrit

  have hP1s : p.eval (s : Ω) = c * ((PA.eval s : A) : Ω) := by
    rw [← eval_map_coe, hPA, hP1def, eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hPAs : v ((PA.eval s : A) : Ω) = 1 := by
    apply valuation_of_residue_ne_zero
    rw [residue_eval, hsres, ← hPbdef, hR, eval_mul, eval_pow, eval_X]
    exact mul_ne_zero (pow_ne_zero _ hσ0) hRσ
  rw [hP1s, map_div₀, map_mul, hPAs, mul_one, map_pow, hsv, one_pow, div_one, hc] at hCVs
  have := (one_lt_zpow_iff_right_of_lt_one₀ hγ0 hπ).2 hm
  exact absurd hCVs (not_le.2 this)

end PJOnePole.C2
end

-- RationalFibre/C/CaseB.lean
section
open Polynomial

namespace PJOnePole.C2

lemma lt_mul_of_one_lt' {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≠ 0)
    (hy : 1 < y) : x < x * y := by
  by_contra h
  push Not at h
  have := mul_le_mul' (le_refl x⁻¹) h
  rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul] at this
  exact absurd hy (not_lt.2 this)

lemma pow_eq_zpow_of {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ a x : Γ} (hγ : γ ≠ 0)
    {q : ℕ} {d e f : ℤ} (ha : a ^ q = γ ^ d) (hx : x = γ ^ e * a ^ f) :
    x ^ q = γ ^ ((q : ℤ) * e + d * f) := by
  have h1 : (a ^ f) ^ q = γ ^ (d * f) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, ← zpow_mul]
  have h2 : (γ ^ e) ^ q = γ ^ ((q : ℤ) * e) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  rw [hx, mul_pow, h1, h2, ← zpow_add₀ hγ]

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

lemma natCast_mem' (l : ℕ) : (l : Ω) ∈ A := by
  induction l with
  | zero => simpa using A.zero_mem
  | succ k ih => push_cast; exact A.add_mem _ _ ih A.one_mem

theorem caseB [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    {is js : ℕ} (hisn : is < n) (hnjs : n < js)
    (his : p.coeff is ≠ 0) (hjs : p.coeff js ≠ 0) (hn : p.coeff n ≠ 0) (hνn : ν n < 0)
    (hD : ∀ l, p.coeff l ≠ 0 → l ≠ n →
      0 ≤ ((js : ℤ) - is) * (ν l - ν js) + ((l : ℤ) - js) * (ν is - ν js))
    (hDn : ((js : ℤ) - is) * (ν n - ν js) + ((n : ℤ) - js) * (ν is - ν js) < 0) : False := by
  classical
  set v := A.valuation with hvdef
  set γ := v π with hγdef
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have hγpos : 0 < γ := zero_lt_iff.2 hγ0
  set q := js - is with hqdef
  have hq0 : q ≠ 0 := by omega
  have hqZ : (q : ℤ) = (js : ℤ) - is := by rw [hqdef]; push_cast [Nat.cast_sub (by omega : is ≤ js)]; ring
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff is / p.coeff js) (Nat.pos_of_ne_zero hq0)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0] at hw
    exact div_ne_zero his hjs hw.symm
  set a := v w with hadef
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have haq : a ^ q = γ ^ (ν is - ν js) := by
    rw [hadef, ← map_pow, hw, map_div₀, hν is his, hν js hjs, zpow_sub₀ hγ0]
  set c := p.coeff js * w ^ js with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero hjs (pow_ne_zero _ hw0)
  clear_value c
  set P1 := C c⁻¹ * p.comp (C w * X) with hP1def
  have hP1coeff : ∀ l, P1.coeff l = c⁻¹ * (p.coeff l * w ^ l) := by
    intro l; rw [hP1def, coeff_C_mul, comp_C_mul_X_coeff]

  have hvP1 : ∀ l, p.coeff l ≠ 0 → v (P1.coeff l) = γ ^ (ν l - ν js) * a ^ ((l : ℤ) - js) := by
    intro l hl
    rw [hP1coeff, map_mul, map_inv₀, hcdef, map_mul, map_mul, map_pow, map_pow, hν l hl, hν js hjs,
      zpow_sub₀ hγ0, zpow_sub₀ ha0, zpow_natCast, zpow_natCast, ← hadef, mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  have hpow : ∀ l, p.coeff l ≠ 0 → v (P1.coeff l) ^ q =
      γ ^ (((js : ℤ) - is) * (ν l - ν js) + ((l : ℤ) - js) * (ν is - ν js)) := by
    intro l hl
    rw [pow_eq_zpow_of hγ0 haq (hvP1 l hl), hqZ]
    ring_nf
  have hint : ∀ l, l ≠ n → v (P1.coeff l) ≤ 1 := by
    intro l hln
    by_cases hl : p.coeff l = 0
    · rw [hP1coeff, hl, zero_mul, mul_zero, map_zero]; exact zero_le'
    · rw [← pow_le_one_iff hq0, hpow l hl]
      exact (zpow_le_one_iff_right_of_lt_one₀ hγpos hπ).2 (hD l hl hln)
  have hbig : 1 < v (P1.coeff n) := by
    by_contra h
    push Not at h
    have h1 : v (P1.coeff n) ^ q ≤ 1 := pow_le_one₀ zero_le' h
    rw [hpow n hn] at h1
    exact absurd h1 (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hπ).2 hDn))
  have hP1is : P1.coeff is = 1 := by
    rw [hP1coeff, hcdef]
    have hp : p.coeff is = w ^ q * p.coeff js := by rw [hw]; field_simp
    have hwjs : w ^ js = w ^ is * w ^ q := by rw [← pow_add]; congr 1; omega
    rw [hp, hwjs]
    field_simp
  have hP1js : P1.coeff js = 1 := by rw [hP1coeff, ← hcdef, inv_mul_cancel₀ hc0]

  set T := X * derivative P1 - C (n : Ω) * P1 with hTdef
  have hTcoeff : ∀ l, T.coeff l = ((l : Ω) - n) * P1.coeff l := fun l => coeff_X_mul_derivative_sub P1 n l
  have hTint : ∀ l, T.coeff l ∈ A := by
    intro l
    rw [hTcoeff]
    by_cases hln : l = n
    · rw [hln, sub_self, zero_mul]; exact A.zero_mem
    · exact A.mul_mem _ _ (A.sub_mem (natCast_mem' A l) (natCast_mem' A n))
        ((A.valuation_le_one_iff _).1 (hint l hln))
  obtain ⟨TA, hTA⟩ := exists_lift' A T hTint
  have hTAcoeff : ∀ l, ((TA.coeff l : A) : Ω) = T.coeff l := by
    intro l; rw [← hTA, coeff_map]; rfl
  set res := IsLocalRing.residue A with hresdef
  have hTAres : ∀ l, p.coeff l ≠ 0 → P1.coeff l = 1 →
      (TA.map res).coeff l = (l : IsLocalRing.ResidueField A) - n := by
    intro l _ h1
    rw [coeff_map]
    have : TA.coeff l = (l : A) - n := by
      apply Subtype.ext
      rw [hTAcoeff, hTcoeff, h1, mul_one]
      push_cast; rfl
    rw [this, map_sub, map_natCast, map_natCast]
  have hTis : (TA.map res).coeff is ≠ 0 := by
    rw [hTAres is his hP1is]; exact sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
  have hTjs : (TA.map res).coeff js ≠ 0 := by
    rw [hTAres js hjs hP1js]; exact sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
  haveI := residue_isAlgClosed A
  obtain ⟨σ, hσ0, hσ⟩ := exists_ne_zero_root (TA.map res) (by omega : is < js) hTis hTjs
  have hT0 : TA.map res ≠ 0 := by intro h; rw [h, coeff_zero] at hTis; exact hTis rfl
  obtain ⟨s, hsroot, hsres⟩ := exists_root_lift A TA hT0 hσ
  have hsv : v (s : Ω) = 1 := valuation_of_residue_ne_zero A (by rw [hsres]; exact hσ0)
  have hs0 : (s : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hsv; exact zero_ne_one hsv
  rw [hTA] at hsroot

  set θ := w * (s : Ω) with hθdef
  have hθ0 : θ ≠ 0 := mul_ne_zero hw0 hs0
  have hTeval : T.eval (s : Ω) = c⁻¹ * (X * derivative p - C (n : Ω) * p).eval θ := by
    rw [hTdef, hP1def]
    simp only [eval_sub, eval_mul, eval_C, eval_X, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, eval_comp, derivative_X, mul_one, eval_natCast]
    rw [hθdef]; ring
  have hcrit : (X * derivative p - C (n : Ω) * p).eval θ = 0 := by
    rw [hsroot] at hTeval
    exact (mul_eq_zero.1 hTeval.symm).resolve_left (inv_ne_zero hc0)
  have hCVθ := hCV θ hθ0 hcrit

  set Q := P1 - C (P1.coeff n) * X ^ n with hQdef
  have hQint : ∀ l, Q.coeff l ∈ A := by
    intro l
    rw [hQdef, coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hln
    · rw [hln, sub_self]; exact A.zero_mem
    · rw [sub_zero]; exact (A.valuation_le_one_iff _).1 (hint l hln)
  obtain ⟨QA, hQA⟩ := exists_lift' A Q hQint
  have hQs : v (Q.eval (s : Ω)) ≤ 1 := by
    rw [← hQA, eval_map_coe]; exact (A.valuation_le_one_iff _).2 (QA.eval s).2
  have hpθ : p.eval θ = c * P1.eval (s : Ω) := by
    rw [hP1def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, mul_inv_cancel₀ hc0,
      one_mul]
  have hP1n : P1.coeff n * c * (w ^ n)⁻¹ = p.coeff n := by
    rw [hP1coeff]; field_simp
  have hφ : p.eval θ / θ ^ n = p.coeff n + (c / θ ^ n) * Q.eval (s : Ω) := by
    have hQe : P1.eval (s : Ω) = Q.eval (s : Ω) + P1.coeff n * (s : Ω) ^ n := by
      simp only [hQdef, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hpθ, hQe, ← hP1n, hθdef]
    field_simp
    ring

  have hvpn : v (p.coeff n) = v (c / w ^ n) * v (P1.coeff n) := by
    rw [← hP1n, map_mul, map_mul, map_div₀, map_inv₀, div_eq_mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hcw0 : v (c / w ^ n) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero hc0 (pow_ne_zero _ hw0))
  have hsmall : v ((c / θ ^ n) * Q.eval (s : Ω)) < v (p.coeff n) := by
    rw [hvpn]
    have hθn : v (θ ^ n) = v (w ^ n) := by
      rw [hθdef, mul_pow, map_mul, map_pow v (s : Ω), hsv, one_pow, mul_one]
    calc v ((c / θ ^ n) * Q.eval (s : Ω)) = v (c / w ^ n) * v (Q.eval (s : Ω)) := by
          simp only [map_mul, map_div₀, hθn]
      _ ≤ v (c / w ^ n) * 1 := mul_le_mul' le_rfl hQs
      _ = v (c / w ^ n) := mul_one _
      _ < v (c / w ^ n) * v (P1.coeff n) := lt_mul_of_one_lt' hcw0 hbig
  rw [hφ, Valuation.map_add_eq_of_lt_left _ hsmall, hν n hn] at hCVθ
  exact absurd hCVθ (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hπ).2 hνn))

end PJOnePole.C2
end

-- RationalFibre/C/Comb.lean
section
namespace PJOnePole.C2

def Dq (ν : ℤ → ℤ) (i j l : ℤ) : ℤ := (j - i) * (ν l - ν j) + (l - j) * (ν i - ν j)

noncomputable def lamq (ν : ℤ → ℤ) (i j : ℤ) : ℚ := ((ν i : ℚ) - ν j) / ((j : ℚ) - i)

lemma Dq_cast (ν : ℤ → ℤ) {i j : ℤ} (hij : i < j) (l : ℤ) :
    (Dq ν i j l : ℚ) = ((j : ℚ) - i) *
      (((ν l : ℚ) + l * lamq ν i j) - ((ν j : ℚ) + j * lamq ν i j)) := by
  have hq : (j : ℚ) - i ≠ 0 := by
    have : (i : ℚ) < j := by exact_mod_cast hij
    linarith
  unfold Dq lamq
  push_cast
  field_simp
  ring

theorem comb_right (S : Finset ℤ) (n : ℤ) (ν : ℤ → ℤ)
    (hleft : ∃ i ∈ S, i < n) (hmin : ∀ j ∈ S, ν n ≤ ν j) (hstrict : ∀ i ∈ S, i < n → ν n < ν i)
    (hright : ∃ j ∈ S, n < j ∧ ν j = ν n) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ i < n ∧ n < j ∧ (∀ l ∈ S, l ≠ n → 0 ≤ Dq ν i j l) ∧ Dq ν i j n < 0 := by
  classical
  set Nn := S.filter (· < n) with hNndef
  set P := S.filter (n < ·) with hPdef
  have hNn : Nn.Nonempty := by
    obtain ⟨i, hi, hin⟩ := hleft; exact ⟨i, Finset.mem_filter.2 ⟨hi, hin⟩⟩
  have hP : P.Nonempty := by
    obtain ⟨j, hj, hnj, -⟩ := hright; exact ⟨j, Finset.mem_filter.2 ⟨hj, hnj⟩⟩
  let lam : ℤ → ℤ → ℚ := fun i j => lamq ν i j
  let m : ℤ → ℚ := fun j => Nn.inf' hNn (fun i => lam i j)
  obtain ⟨js, hjsP, hjsmax⟩ := P.exists_max_image m hP
  obtain ⟨is, hisN, hismin⟩ := Nn.exists_min_image (fun i => lam i js) hNn
  have hjsS : js ∈ S := (Finset.mem_filter.1 hjsP).1
  have hnjs : n < js := (Finset.mem_filter.1 hjsP).2
  have hisS : is ∈ S := (Finset.mem_filter.1 hisN).1
  have hisn : is < n := (Finset.mem_filter.1 hisN).2
  set l1 := lam is js with hl1
  have hm : m js = l1 :=
    le_antisymm (Finset.inf'_le _ hisN) (Finset.le_inf' _ _ (fun i hi => hismin i hi))

  have hTleft : ∀ l ∈ Nn, (ν js : ℚ) + js * l1 ≤ ν l + l * l1 := by
    intro l hl
    have hl' : l < n := (Finset.mem_filter.1 hl).2
    have hpos : (0 : ℚ) < (js : ℚ) - l := by
      have : (l : ℚ) < js := by exact_mod_cast (by omega : l < js)
      linarith
    have h1 : l1 ≤ lam l js := hismin l hl
    simp only [lam, lamq] at h1
    rw [le_div_iff₀ hpos] at h1
    nlinarith
  have hT : ∀ l ∈ S, l ≠ n → (ν js : ℚ) + js * l1 ≤ ν l + l * l1 := by
    intro l hl hln
    rcases lt_or_gt_of_ne hln with hlt | hgt
    · exact hTleft l (Finset.mem_filter.2 ⟨hl, hlt⟩)
    · have hlP : l ∈ P := Finset.mem_filter.2 ⟨hl, hgt⟩
      obtain ⟨il, hilN, hil⟩ := Finset.exists_mem_eq_inf' hNn (fun i => lam i l)
      have hil' : il < n := (Finset.mem_filter.1 hilN).2
      have h1 : lam il l ≤ l1 := by
        have := hjsmax l hlP
        simp only [m] at this hm
        rw [← hil, ← hm]; exact this
      have hpos : (0 : ℚ) < (l : ℚ) - il := by
        have : (il : ℚ) < l := by exact_mod_cast (by omega : il < l)
        linarith
      simp only [lam, lamq] at h1
      rw [div_le_iff₀ hpos] at h1
      have := hTleft il hilN
      nlinarith

  have hl1pos : 0 < l1 := by
    obtain ⟨j0, hj0S, hnj0, hj0⟩ := hright
    have hj0P : j0 ∈ P := Finset.mem_filter.2 ⟨hj0S, hnj0⟩
    obtain ⟨i0, hi0N, hi0⟩ := Finset.exists_mem_eq_inf' hNn (fun i => lam i j0)
    have hi0S : i0 ∈ S := (Finset.mem_filter.1 hi0N).1
    have hi0n : i0 < n := (Finset.mem_filter.1 hi0N).2
    have hpos : 0 < lam i0 j0 := by
      simp only [lam, lamq]
      apply div_pos
      · have := hstrict i0 hi0S hi0n
        have : (ν j0 : ℚ) < ν i0 := by exact_mod_cast (by omega : ν j0 < ν i0)
        linarith
      · have : (i0 : ℚ) < j0 := by exact_mod_cast (by omega : i0 < j0)
        linarith
    have := hjsmax j0 hj0P
    simp only [m] at this hm
    rw [hi0, hm] at this
    exact lt_of_lt_of_le hpos this
  have hq : is < js := by omega
  refine ⟨is, js, hisS, hjsS, hisn, hnjs, ?_, ?_⟩
  · intro l hl hln
    have h := hT l hl hln
    have hc := Dq_cast ν hq l
    have hqpos : (0 : ℚ) < (js : ℚ) - is := by
      have : (is : ℚ) < js := by exact_mod_cast hq
      linarith
    have : (0 : ℚ) ≤ (Dq ν is js l : ℚ) := by
      rw [hc]; apply mul_nonneg hqpos.le
      have e : lamq ν is js = l1 := rfl
      rw [e]
      linarith
    exact_mod_cast this
  · have hc := Dq_cast ν hq n
    have hqpos : (0 : ℚ) < (js : ℚ) - is := by
      have : (is : ℚ) < js := by exact_mod_cast hq
      linarith
    have hlt : (ν n : ℚ) + n * l1 < ν js + js * l1 := by
      have h1 : (ν n : ℚ) ≤ ν js := by exact_mod_cast hmin js hjsS
      have h2 : (n : ℚ) * l1 < js * l1 := by
        apply mul_lt_mul_of_pos_right _ hl1pos; exact_mod_cast hnjs
      linarith
    have : (Dq ν is js n : ℚ) < 0 := by
      rw [hc]; apply mul_neg_of_pos_of_neg hqpos
      have e : lamq ν is js = l1 := rfl
      rw [e]
      linarith
    exact_mod_cast this

lemma Dq_neg (ν : ℤ → ℤ) (i j l : ℤ) :
    Dq (fun x => ν (-x)) i j (-l) = Dq ν (-j) (-i) l := by
  unfold Dq; simp only [neg_neg]; ring

theorem comb_left (S : Finset ℤ) (n : ℤ) (ν : ℤ → ℤ)
    (hright : ∃ j ∈ S, n < j) (hmin : ∀ j ∈ S, ν n ≤ ν j) (hstrict : ∀ j ∈ S, n < j → ν n < ν j)
    (hleft : ∃ i ∈ S, i < n ∧ ν i = ν n) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ i < n ∧ n < j ∧ (∀ l ∈ S, l ≠ n → 0 ≤ Dq ν i j l) ∧ Dq ν i j n < 0 := by
  classical
  set S' := S.image (fun x => -x) with hS'
  have hmem : ∀ x, x ∈ S' ↔ -x ∈ S := by
    intro x; rw [hS', Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro h; exact ⟨-x, h, neg_neg x⟩
  obtain ⟨i', j', hi', hj', hi'n, hnj', hD, hDn⟩ := comb_right S' (-n) (fun x => ν (-x))
    (by obtain ⟨j, hj, hnj⟩ := hright; exact ⟨-j, (hmem _).2 (by simpa using hj), by omega⟩)
    (by intro j hj; simp only [neg_neg]; exact hmin _ ((hmem j).1 hj))
    (by intro i hi hin; simp only [neg_neg]; exact hstrict _ ((hmem i).1 hi) (by omega))
    (by obtain ⟨i, hi, hin, hν⟩ := hleft
        exact ⟨-i, (hmem _).2 (by simpa using hi), by omega, by simp only [neg_neg]; exact hν⟩)
  refine ⟨-j', -i', (hmem j').1 hj', (hmem i').1 hi', by omega, by omega, ?_, ?_⟩
  · intro l hl hln
    have := hD (-l) ((hmem _).2 (by simpa using hl)) (by omega)
    rwa [Dq_neg] at this
  · have := hDn
    rwa [show -n = -n from rfl, Dq_neg] at this

end PJOnePole.C2
end

-- RationalFibre/C/ClaimA.lean
section
open Polynomial

namespace PJOnePole.C2

variable {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)

theorem claimA [IsAlgClosed Ω] [CharZero (IsLocalRing.ResidueField A)]
    (p : Ω[X]) (n : ℕ) {π : Ω} (hπ0 : π ≠ 0) (hπ : A.valuation π < 1) (ν : ℕ → ℤ)
    (hν : ∀ j, p.coeff j ≠ 0 → A.valuation (p.coeff j) = A.valuation π ^ ν j)
    (hCV : ∀ θ : Ω, θ ≠ 0 → (X * derivative p - C (n : Ω) * p).eval θ = 0 →
      A.valuation (p.eval θ / θ ^ n) ≤ 1)
    (hlo : ∃ j, p.coeff j ≠ 0 ∧ j < n) (hhi : ∃ j, p.coeff j ≠ 0 ∧ n < j) :
    (∀ j, p.coeff j ≠ 0 → 0 ≤ ν j) ∨
      ∃ j, p.coeff j ≠ 0 ∧ ν j < 0 ∧ ∀ i, p.coeff i ≠ 0 → i ≠ j → ν j < ν i := by
  classical
  by_cases hall : ∀ j, p.coeff j ≠ 0 → 0 ≤ ν j
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨jn, hjn, hνjn⟩ := hall
  set S := p.support with hSdef
  have hmemS : ∀ j, j ∈ S ↔ p.coeff j ≠ 0 := fun j => mem_support_iff
  have hS : S.Nonempty := ⟨jn, (hmemS jn).2 hjn⟩
  obtain ⟨j0, hj0S, hj0min⟩ := S.exists_min_image ν hS
  have hj0 : p.coeff j0 ≠ 0 := (hmemS j0).1 hj0S
  set m := ν j0 with hmdef
  have hmin : ∀ j, p.coeff j ≠ 0 → m ≤ ν j := fun j hj => hj0min j ((hmemS j).2 hj)
  have hm : m < 0 := lt_of_le_of_lt (hmin jn hjn) hνjn
  by_cases huniq : ∀ i, p.coeff i ≠ 0 → i ≠ j0 → ν j0 < ν i
  · exact ⟨j0, hj0, hm, huniq⟩
  exfalso
  push Not at huniq
  obtain ⟨i0, hi0, hi0ne, hi0le⟩ := huniq
  have hi0m : ν i0 = m := le_antisymm hi0le (hmin i0 hi0)
  set I := S.filter (fun j => ν j = m) with hIdef
  have hmemI : ∀ j, j ∈ I ↔ p.coeff j ≠ 0 ∧ ν j = m := by
    intro j; rw [hIdef, Finset.mem_filter, hmemS]
  have hI : I.Nonempty := ⟨j0, (hmemI j0).2 ⟨hj0, rfl⟩⟩
  set i₁ := I.min' hI with hi₁def
  set i₂ := I.max' hI with hi₂def
  have hi₁I : i₁ ∈ I := I.min'_mem hI
  have hi₂I : i₂ ∈ I := I.max'_mem hI
  have hbetween : ∀ j, p.coeff j ≠ 0 → ν j = m → i₁ ≤ j ∧ j ≤ i₂ := by
    intro j hj hjm
    have hjI := (hmemI j).2 ⟨hj, hjm⟩
    exact ⟨I.min'_le j hjI, I.le_max' j hjI⟩
  have hlt : i₁ < i₂ := by
    have h1 := hbetween j0 hj0 rfl
    have h2 := hbetween i0 hi0 hi0m
    omega
  obtain ⟨h₁, hν₁⟩ := (hmemI i₁).1 hi₁I
  obtain ⟨h₂, hν₂⟩ := (hmemI i₂).1 hi₂I

  set S' : Finset ℤ := S.image (fun j : ℕ => (j : ℤ)) with hS'def
  set ν' : ℤ → ℤ := fun z => ν z.toNat with hν'def
  have hν' : ∀ j : ℕ, ν' j = ν j := fun j => by simp [hν'def]
  have hmemS' : ∀ j : ℕ, (j : ℤ) ∈ S' ↔ p.coeff j ≠ 0 := by
    intro j; rw [hS'def, Finset.mem_image, ← hmemS]
    constructor
    · rintro ⟨k, hk, hkj⟩; rw [← Nat.cast_injective hkj]; exact hk
    · intro h; exact ⟨j, h, rfl⟩
  have hS'nat : ∀ z ∈ S', ∃ j : ℕ, z = j ∧ p.coeff j ≠ 0 := by
    intro z hz
    rw [hS'def, Finset.mem_image] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact ⟨j, rfl, (hmemS j).1 hj⟩
  have hn_of : (i₁ = n ∨ i₂ = n) → p.coeff n ≠ 0 ∧ ν n = m := by
    rintro (h | h)
    · rw [← h]; exact ⟨h₁, hν₁⟩
    · rw [← h]; exact ⟨h₂, hν₂⟩

  have finishB : ∀ i j : ℤ, i ∈ S' → j ∈ S' → i < n → (n : ℤ) < j →
      (∀ l ∈ S', l ≠ n → 0 ≤ Dq ν' i j l) → Dq ν' i j n < 0 → p.coeff n ≠ 0 → ν n = m → False := by
    intro i j hi hj hin hnj hD hDn hn hνn
    obtain ⟨is, rfl, his⟩ := hS'nat i hi
    obtain ⟨js, rfl, hjs⟩ := hS'nat j hj
    have hisn : is < n := by exact_mod_cast hin
    have hnjs : n < js := by exact_mod_cast hnj
    refine caseB A p n hπ0 hπ ν hν hCV hisn hnjs his hjs hn (by rw [hνn]; exact hm) ?_ ?_
    · intro l hl hln
      have := hD l ((hmemS' l).2 hl) (by exact_mod_cast hln)
      simpa only [Dq, hν'] using this
    · simpa only [Dq, hν'] using hDn
  by_cases hA : i₁ ≠ n ∧ i₂ ≠ n
  · exact caseA A p n hπ0 hπ ν hν hCV hm hlt h₁ hν₁ h₂ hν₂ hmin hbetween hA.1 hA.2
  rw [not_and_or, not_not, not_not] at hA
  obtain ⟨hn, hνn⟩ := hn_of hA
  rcases hA with h | h
  ·
    obtain ⟨i, j, hi, hj, hin, hnj, hD, hDn⟩ := comb_right S' n ν'
      (by obtain ⟨l, hl, hln⟩ := hlo; exact ⟨l, (hmemS' l).2 hl, by exact_mod_cast hln⟩)
      (by
        intro z hz
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]; exact hmin l hl)
      (by
        intro z hz hzn
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]
        have hln : l < n := by exact_mod_cast hzn
        rcases (hmin l hl).lt_or_eq with hlt' | heq
        · exact hlt'
        · have := (hbetween l hl heq.symm).1; omega)
      ⟨i₂, (hmemS' i₂).2 h₂, by exact_mod_cast (h ▸ hlt), by rw [hν', hν', hν₂, hνn]⟩
    exact finishB i j hi hj hin hnj hD hDn hn hνn
  ·
    obtain ⟨i, j, hi, hj, hin, hnj, hD, hDn⟩ := comb_left S' n ν'
      (by obtain ⟨l, hl, hln⟩ := hhi; exact ⟨l, (hmemS' l).2 hl, by exact_mod_cast hln⟩)
      (by
        intro z hz
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]; exact hmin l hl)
      (by
        intro z hz hzn
        obtain ⟨l, rfl, hl⟩ := hS'nat z hz
        rw [hν', hν', hνn]
        have hln : n < l := by exact_mod_cast hzn
        rcases (hmin l hl).lt_or_eq with hlt' | heq
        · exact hlt'
        · have := (hbetween l hl heq.symm).2; omega)
      ⟨i₁, (hmemS' i₁).2 h₁, by exact_mod_cast (h ▸ hlt), by rw [hν', hν', hν₁, hνn]⟩
    exact finishB i j hi hj hin hnj hD hDn hn hνn

end PJOnePole.C2
end

-- RationalFibre/C/Vert2L.lean
section
open Polynomial

namespace PJOnePole

open PJOnePole.C2

section Rescale

variable {K : Type*} [Field K]

noncomputable def euler (n : ℕ) (p : K[X]) : K[X] := X * derivative p - C (n : K) * p

noncomputable def rescale (p : K[X]) (a b : K) : K[X] := C a * p.comp (C b * X)

lemma coeff_rescale (p : K[X]) (a b : K) (j : ℕ) : (rescale p a b).coeff j = a * (p.coeff j * b ^ j) := by
  rw [rescale, coeff_C_mul, comp_C_mul_X_coeff]

lemma aeval_rescale {E : Type*} [CommRing E] [Algebra K E] (p : K[X]) (a b : K) (z : E) :
    aeval z (rescale p a b) = algebraMap K E a * aeval (algebraMap K E b * z) p := by
  rw [rescale, map_mul, aeval_C, aeval_comp, map_mul, aeval_C, aeval_X]

lemma euler_rescale (n : ℕ) (p : K[X]) (a b : K) :
    euler n (rescale p a b) = rescale (euler n p) a b := by
  simp only [euler, rescale, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
    derivative_X, mul_one, sub_comp, mul_comp, X_comp, C_comp]
  ring

lemma coeff_euler (n : ℕ) (p : K[X]) (j : ℕ) : (euler n p).coeff j = ((j : K) - n) * p.coeff j :=
  coeff_X_mul_derivative_sub p n j

end Rescale

variable {k : Type*} [Field k]

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 1000000 in

theorem false_of_vertical {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} (ht0 : t ≠ 0)
    {n : ℕ} {p : (baseField F)[X]} (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hG : (algebraMap (Poly2 k) (FunField k)) G * t ^ n = aeval t p) {H Cp : Poly2 k} {c : k} (hC : Prime Cp) (hCH : Cp ∣ H)
    (hCF : Cp ∣ F - MvPolynomial.C c)
    (hJ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval t (euler n p))
    (hCV : ∀ 𝒪 : ValuationSubring (AlgebraicClosure (baseField F)),
      (∀ c : k, algebraMap (baseField F) (AlgebraicClosure (baseField F)) (algebraMap k (baseField F) c) ∈ 𝒪) →
      algebraMap (baseField F) (AlgebraicClosure (baseField F)) (Fk F) ∈ 𝒪 →
      ∀ θ : AlgebraicClosure (baseField F), θ ≠ 0 → aeval θ (euler n p) = 0 → aeval θ p / θ ^ n ∈ 𝒪) :
    False := by
  classical
  set β := algebraMap (baseField F) (FunField k) with hβdef
  set f := algebraMap (baseField F) (AlgebraicClosure (baseField F)) with hfdef
  have hind := algebraicIndependent_of_isKeller hK
  have hFtr : Transcendental k F := by simpa using hind.transcendental 0
  set P := vertPlace hK hFtr hC hCF with hPdef
  set V := P.V with hVdef
  have hVC : V = vertVal hC := rfl
  set v := V.valuation with hvdef
  set π := P.π with hπdef
  set γ := v π with hγdef
  have hγpos : 0 < γ := P.vπ_pos
  have hγ0 : γ ≠ 0 := hγpos.ne'
  have hγ1 : γ < 1 := P.π_lt
  have hπ0 : π ≠ 0 := P.π_ne
  set πK : (baseField F) := ⟨π, P.π_mem⟩ with hπKdef
  have hβπ : β πK = π := rfl
  have hπK0 : πK ≠ 0 := fun h => hπ0 (congrArg Subtype.val h)
  have hβne : ∀ x : (baseField F), x ≠ 0 → β x ≠ 0 := fun x hx => (map_ne_zero β).2 hx
  have hfne : ∀ x : (baseField F), x ≠ 0 → f x ≠ 0 := fun x hx => (map_ne_zero f).2 hx
  have hmemV : ∀ z, v z ≤ 1 ↔ z ∈ V := fun z => V.valuation_le_one_iff z

  obtain ⟨m, hm⟩ := P.discrete t ht0
  set τ := t / π ^ m with hτdef
  have hπm0 : π ^ m ≠ 0 := zpow_ne_zero _ hπ0
  have hτv : v τ = 1 := by
    rw [hτdef, map_div₀, map_zpow₀, ← hγdef, hm, div_self (zpow_ne_zero _ hγ0)]
  have hτ0 : τ ≠ 0 := div_ne_zero ht0 hπm0
  have hτV : τ ∈ V := (hmemV τ).1 hτv.le

  set b : (baseField F) := πK ^ m with hbdef
  set a : (baseField F) := (b ^ n)⁻¹ with hadef
  have hb0 : b ≠ 0 := zpow_ne_zero _ hπK0
  have ha0 : a ≠ 0 := inv_ne_zero (pow_ne_zero _ hb0)
  have hβb : β b = π ^ m := by rw [hbdef, map_zpow₀, hβπ]
  have hβbτ : β b * τ = t := by rw [hβb, hτdef]; field_simp
  set q := rescale p a b with hqdef
  have hqτ : aeval τ q = β a * aeval t p := by rw [hqdef, aeval_rescale, hβbτ]
  have hβa : β a * t ^ n = τ ^ n := by
    rw [← hβbτ, hadef, map_inv₀, map_pow, mul_pow]
    have : β b ^ n ≠ 0 := pow_ne_zero _ (hβne b hb0)
    field_simp
  have hGτ : (algebraMap (Poly2 k) (FunField k)) G * τ ^ n = aeval τ q := by
    rw [hqτ, ← hG, ← hβa]; ring
  have hEτ : aeval τ (euler n q) = β a * aeval t (euler n p) := by
    rw [hqdef, euler_rescale, aeval_rescale, hβbτ]
  have hJτ : (algebraMap (Poly2 k) (FunField k)) (jac F G) * τ ^ n = (algebraMap (Poly2 k) (FunField k)) H * aeval τ (euler n q) := by
    rw [hEτ, ← hβa]
    calc (algebraMap (Poly2 k) (FunField k)) (jac F G) * (β a * t ^ n) = β a * ((algebraMap (Poly2 k) (FunField k)) (jac F G) * t ^ n) := by ring
      _ = β a * ((algebraMap (Poly2 k) (FunField k)) H * aeval t (euler n p)) := by rw [hJ]
      _ = (algebraMap (Poly2 k) (FunField k)) H * (β a * aeval t (euler n p)) := by ring

  have hqne : ∀ j, q.coeff j ≠ 0 → β (q.coeff j) ≠ 0 := fun j hj => hβne _ hj
  let ν : ℕ → ℤ := fun j => if h : q.coeff j = 0 then 0 else Classical.choose (P.discrete _ (hqne j h))
  have hνV : ∀ j, q.coeff j ≠ 0 → v (β (q.coeff j)) = γ ^ ν j := by
    intro j hj
    simp only [ν, hj, dite_false]
    exact Classical.choose_spec (P.discrete _ (hqne j hj))

  let O : ValuationSubring (baseField F) := V.comap β
  have hO : ∀ x : (baseField F), x ∈ O ↔ β x ∈ V := fun x => Iff.rfl
  obtain ⟨𝒪, h𝒪⟩ := PJOnePole.IC.exists_comap_eq f O
  have hk𝒪 : ∀ c : k, f (algebraMap k (baseField F) c) ∈ 𝒪 := fun c => by
    rw [h𝒪, hO, ← IsScalarTower.algebraMap_apply]; exact P.k_mem c
  have hF𝒪 : f (Fk F) ∈ 𝒪 := by
    rw [h𝒪, hO]; show (algebraMap (Poly2 k) (FunField k)) F ∈ V; rw [hVC, mem_vertVal]; exact Mq_poly hC F
  haveI := PJOnePole.OnePole.charZero_residueField 𝒪 (f.comp (algebraMap k (baseField F))) hk𝒪
  set w := 𝒪.valuation with hwdef

  have htrans : ∀ x : (baseField F), x ≠ 0 → ∀ e : ℤ, v (β x) = γ ^ e → w (f x) = w (f πK) ^ e := by
    intro x hx e he
    set u := x / πK ^ e with hudef
    have hu0 : u ≠ 0 := div_ne_zero hx (zpow_ne_zero _ hπK0)
    have hvu : v (β u) = 1 := by
      rw [hudef, map_div₀, map_zpow₀, hβπ, map_div₀, map_zpow₀, he, div_self (zpow_ne_zero _ hγ0)]
    have huO : u ∈ O := (hO u).2 ((hmemV _).1 hvu.le)
    have huO' : u⁻¹ ∈ O := (hO _).2 ((hmemV _).1 (by rw [map_inv₀, map_inv₀, hvu, inv_one]))
    have hwu : w (f u) = 1 :=
      PJOnePole.IC.valuation_eq_one_of_mem_of_inv_mem 𝒪 (hfne u hu0) ((h𝒪 u).2 huO)
        (by rw [← map_inv₀]; exact (h𝒪 _).2 huO')
    have hx' : x = u * πK ^ e := by rw [hudef]; field_simp
    rw [hx', map_mul, map_mul, hwu, one_mul, map_zpow₀, map_zpow₀]
  set π' := f πK with hπ'def
  have hπ'0 : π' ≠ 0 := hfne πK hπK0
  have hπ'1 : w π' < 1 := by
    have hle : w π' ≤ 1 := by
      rw [𝒪.valuation_le_one_iff, h𝒪, hO, hβπ]; exact (hmemV π).1 hγ1.le
    refine lt_of_le_of_ne hle (fun h1 => ?_)
    have hinv : π'⁻¹ ∈ 𝒪 := by rw [← 𝒪.valuation_le_one_iff, map_inv₀, h1, inv_one]
    rw [hπ'def, ← map_inv₀, h𝒪, hO, map_inv₀, hβπ, ← hmemV, map_inv₀] at hinv
    exact absurd hinv (not_le.2 (one_lt_inv_iff₀.2 ⟨hγpos, hγ1⟩))

  set qΩ := q.map f with hqΩdef
  have hqΩc : ∀ j, qΩ.coeff j ≠ 0 ↔ q.coeff j ≠ 0 := fun j => by
    rw [hqΩdef, coeff_map]; exact map_ne_zero f
  have heulerΩ : X * derivative qΩ - C (n : (AlgebraicClosure (baseField F))) * qΩ = (euler n q).map f := by
    rw [hqΩdef, euler, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_X,
      Polynomial.derivative_map, Polynomial.map_C, map_natCast]
    simp only [map_natCast, C_eq_natCast]
  have hqcoeff : ∀ j, q.coeff j = a * (p.coeff j * b ^ j) := fun j => coeff_rescale p a b j
  have hA := claimA 𝒪 qΩ n hπ'0 hπ'1 ν
    (fun j hj => by
      have hj' := (hqΩc j).1 hj
      rw [hqΩdef, coeff_map]; exact htrans _ hj' _ (hνV j hj'))
    (fun θ hθ0 hθ => by
      rw [heulerΩ, eval_map_algebraMap, hqdef, euler_rescale, aeval_rescale] at hθ
      have hθ' : f b * θ ≠ 0 := mul_ne_zero (hfne b hb0) hθ0
      have hcrit : aeval (f b * θ) (euler n p) = 0 :=
        (mul_eq_zero.1 hθ).resolve_left (hfne a ha0)
      have hmem := hCV 𝒪 hk𝒪 hF𝒪 _ hθ' hcrit
      have e : qΩ.eval θ / θ ^ n = aeval (f b * θ) p / (f b * θ) ^ n := by
        rw [hqΩdef, eval_map_algebraMap, hqdef, aeval_rescale, hadef, map_inv₀, map_pow, mul_pow]
        have key : ∀ B y T : AlgebraicClosure (baseField F), B ≠ 0 → T ≠ 0 → B⁻¹ * y / T = y / (B * T) := by
          intro B y T hB hT; field_simp
        exact key _ _ _ (pow_ne_zero _ (hfne b hb0)) (pow_ne_zero _ hθ0)
      rw [e]; exact (𝒪.valuation_le_one_iff _).2 hmem)
    ⟨0, (hqΩc 0).2 (by rw [hqcoeff, pow_zero, mul_one]; exact mul_ne_zero ha0 hp0), by omega⟩
    ⟨p.natDegree, (hqΩc _).2 (by
      rw [hqcoeff]
      exact mul_ne_zero ha0 (mul_ne_zero (leadingCoeff_ne_zero.2 (by rintro rfl; simp at hnd))
        (pow_ne_zero _ hb0))), hnd⟩

  obtain ⟨j0, hj00, hj0⟩ := (isKeller_iff F G).1 hK
  have hJv : v ((algebraMap (Poly2 k) (FunField k)) (jac F G)) = 1 := by
    rw [hj0]
    have : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C j0) = (algebraMap k (FunField k)) j0 := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this]; exact P.valuation_k_eq_one hj00
  have hHv : v ((algebraMap (Poly2 k) (FunField k)) H) < 1 := by
    rw [hvdef, hVC]; exact (valuation_lt_one_iff_mq hC _).2 (mq_poly hC hCH)
  have hτn : v (τ ^ n) = 1 := by rw [map_pow, hτv, one_pow]
  have hsumV : ∀ r : (baseField F)[X], (∀ j, β (r.coeff j) ∈ V) → aeval τ r ∈ V := by
    intro r hr
    rw [aeval_eq_sum_range]
    refine sum_mem (fun i _ => ?_)
    rw [Algebra.smul_def]
    exact mul_mem (hr i) (pow_mem hτV i)
  rcases hA with hall | ⟨j0', hj0'ne, hνj0, huniq⟩
  ·
    have hqV : ∀ j, β (q.coeff j) ∈ V := by
      intro j
      by_cases hj : q.coeff j = 0
      · rw [hj, map_zero]; exact V.zero_mem
      · rw [← hmemV, hνV j hj]
        exact (zpow_le_one_iff_right_of_lt_one₀ hγpos hγ1).2 (hall j ((hqΩc j).2 hj))
    have hEV : aeval τ (euler n q) ∈ V := by
      refine hsumV _ (fun j => ?_)
      rw [coeff_euler, map_mul]
      refine mul_mem ?_ (hqV j)
      rw [map_sub, map_natCast, map_natCast]
      exact sub_mem (natCast_mem' V j) (natCast_mem' V n)
    have h1 := congrArg v hJτ
    rw [map_mul, map_mul, hτn, mul_one, hJv] at h1
    have : v ((algebraMap (Poly2 k) (FunField k)) H) * v (aeval τ (euler n q)) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((hmemV _).2 hEV)) hHv
    rw [← h1] at this
    exact lt_irrefl _ this
  ·
    have hj0q : q.coeff j0' ≠ 0 := (hqΩc j0').1 hj0'ne
    set N := q.natDegree + 1
    have hj0N : j0' ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hj0q))
    have hsum := aeval_eq_sum_range (p := q) τ
    rw [← Finset.add_sum_erase _ _ hj0N] at hsum
    set g := γ ^ ν j0' with hgdef
    have hmain : v (q.coeff j0' • τ ^ j0') = g := by
      rw [Algebra.smul_def, map_mul, map_pow, hτv, one_pow, mul_one]; exact hνV j0' hj0q
    have hrest : v (∑ i ∈ (Finset.range N).erase j0', q.coeff i • τ ^ i) < g := by
      refine Valuation.map_sum_lt _ (zpow_ne_zero _ hγ0) (fun i hi => ?_)
      have hij : i ≠ j0' := Finset.ne_of_mem_erase hi
      rw [Algebra.smul_def, map_mul, map_pow, hτv, one_pow, mul_one]
      by_cases hi0 : q.coeff i = 0
      · rw [hi0, map_zero, map_zero]; exact zpow_pos hγpos _
      · rw [hνV i hi0, hgdef]
        exact (zpow_lt_zpow_iff_right_of_lt_one₀ hγpos hγ1).2 (huniq i ((hqΩc i).2 hi0) hij)
    have hvq : v (aeval τ q) = g := by
      rw [hsum, Valuation.map_add_eq_of_lt_left _ (by rw [hmain]; exact hrest), hmain]
    have hqV : aeval τ q ∈ V := by
      rw [← hGτ]; exact mul_mem P.G_mem (pow_mem hτV n)
    rw [← hmemV, hvq, hgdef] at hqV
    exact absurd hqV (not_le.2 ((one_lt_zpow_iff_right_of_lt_one₀ hγpos hγ1).2 hνj0))

end PJOnePole
end
