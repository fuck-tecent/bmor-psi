import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Chart.DVR
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Chart.Unram
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerBasis
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Chart/LemmaC.lean
-/

open Polynomial

namespace RationalFibre.Chart

universe u

 

section Generic

variable {K A : Type*} [Field K] [Field A] [Algebra K A]


 
theorem exists_const_of_val_lt_one [IsAlgClosed K] (W : ValuationSubring A)
    (hK : ∀ c : K, c ≠ 0 → W.valuation (algebraMap K A c) = 1) {g : A} (hg : g ∈ W) (h : K[X])
    (h0 : h ≠ 0) (hlt : W.valuation (aeval g h) < 1) :
    ∃ c : K, W.valuation (g - algebraMap K A c) < 1 := by
  obtain ⟨d, hd⟩ : ∃ d, h.natDegree = d := ⟨_, rfl⟩
  induction d generalizing h with
  | zero =>
    exfalso
    have hc : h.coeff 0 ≠ 0 := by
      intro hc; apply h0; rw [eq_C_of_natDegree_eq_zero hd, hc, C_0]
    rw [eq_C_of_natDegree_eq_zero hd, aeval_C, hK _ hc] at hlt
    exact lt_irrefl _ hlt
  | succ d ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root h (by
      rw [degree_eq_natDegree h0, hd]; exact_mod_cast Nat.succ_ne_zero d)
    have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hrW : algebraMap K A r ∈ W := by
      by_cases hr0 : r = 0
      · rw [hr0, map_zero]; exact W.zero_mem
      · exact (W.valuation_le_one_iff _).mp (hK r hr0).le
    rcases lt_or_eq_of_le ((W.valuation_le_one_iff _).mpr (sub_mem hg hrW)) with hl | he
    · exact ⟨r, hl⟩
    · have h10 : h /ₘ (X - C r) ≠ 0 := by
        intro h1; rw [h1, mul_zero] at hfac; exact h0 hfac.symm
      have hdeg : (h /ₘ (X - C r)).natDegree = d := by
        rw [natDegree_divByMonic _ (monic_X_sub_C r), hd, natDegree_X_sub_C]; rfl
      apply ih _ h10 _ hdeg
      rw [← hfac, map_mul, map_mul] at hlt
      simpa [he] using hlt

variable (W : Subring A) (hKW : ∀ c : K, algebraMap K A c ∈ W)
include hKW

 
theorem aeval_mem_of_mem (r : K[X]) {τ : A} (hτ : τ ∈ W) : aeval τ r ∈ W := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hKW _) (pow_mem hτ i)


 
theorem aeval_taylor (x x' : Fin 2 → A) {d : A} (hd : d ∈ W) (hx : ∀ i, x i ∈ W)
    (hx' : ∀ i, ∃ t ∈ W, x' i = x i + d * t) (h : MvPolynomial (Fin 2) K) :
    MvPolynomial.aeval x h ∈ W ∧
      ∃ β ∈ W, MvPolynomial.aeval x' h = MvPolynomial.aeval x h + d * β := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨by rw [MvPolynomial.aeval_C]; exact hKW a, 0, W.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨hp1, βp, hβp, hp2⟩ := hp
    obtain ⟨hq1, βq, hβq, hq2⟩ := hq
    exact ⟨by rw [map_add]; exact add_mem hp1 hq1, βp + βq, add_mem hβp hβq,
      by rw [map_add, map_add, hp2, hq2]; ring⟩
  | mul_X p i hp =>
    obtain ⟨hp1, βp, hβp, hp2⟩ := hp
    obtain ⟨t, ht, hti⟩ := hx' i
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp1 (hx i),
      βp * x i + MvPolynomial.aeval x p * t + d * βp * t, ?_, ?_⟩
    · exact add_mem (add_mem (mul_mem hβp (hx i)) (mul_mem hp1 ht)) (mul_mem (mul_mem hd hβp) ht)
    · rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp2, hti]
      ring

end Generic

 
theorem IsUniformizer.le_ord_of_eq {A : Type*} [Field A] {W : ValuationSubring A} {τ : A}
    (hτ : IsUniformizer W τ) {a w : A} (ha : a ≠ 0) (hw : w ∈ W) (j : ℕ) (h : a = τ ^ j * w) :
    (j : ℤ) ≤ hτ.ord a := by
  have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact ha h
  have hτj : τ ^ j ≠ 0 := pow_ne_zero _ hτ.ne_zero
  rw [h, hτ.ord_mul hτj hw0, ← zpow_natCast, hτ.ord_zpow]
  have := (hτ.mem_iff hw0).mp hw
  omega

 
theorem val_add_mul_eq_one {K A : Type*} [Field K] [Field A] [Algebra K A] (W : ValuationSubring A)
    (hK : ∀ c : K, c ≠ 0 → W.valuation (algebraMap K A c) = 1) {τ β : A} (hτ : W.valuation τ < 1)
    (hβ : β ∈ W) {α : K} (hα : α ≠ 0) : W.valuation (algebraMap K A α + τ * β) = 1 := by
  have hlt : W.valuation (τ * β) < W.valuation (algebraMap K A α) := by
    rw [hK α hα, map_mul]
    calc W.valuation τ * W.valuation β ≤ W.valuation τ * 1 :=
          mul_le_mul_right ((W.valuation_le_one_iff β).mpr hβ) _
      _ < 1 := by rw [mul_one]; exact hτ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, hK α hα]

 

variable {k : Type u} [Field k]

 
noncomputable abbrev xF (k : Type u) [Field k] : FunField k :=
  algebraMap (Poly2 k) (FunField k) (MvPolynomial.X 0)

 
noncomputable abbrev yF (k : Type u) [Field k] : FunField k :=
  algebraMap (Poly2 k) (FunField k) (MvPolynomial.X 1)




 
structure ChartData (V : ValuationSubring (FunField k)) where
   
  π : FunField k
  unifV : IsUniformizer V π
   
  m : ℕ
  one_le_m : 1 ≤ m
  ord_x : unifV.ord (xF k) = -(m : ℤ)
   
  K : ℕ
  c : ℕ → k
   
  L' : Type u
  [field : Field L']
  [algL : Algebra (FunField k) L']
  [algk : Algebra k L']
  [tower : IsScalarTower k (FunField k) L']
  V' : ValuationSubring L'
  liesOver : ∀ a : FunField k, algebraMap (FunField k) L' a ∈ V' ↔ a ∈ V
  τ : L'
  unif : IsUniformizer V' τ
  tau_pow : τ ^ m * algebraMap (FunField k) L' (xF k) = 1
  ξ : L'
  xi_mem : ξ ∈ V'
  xi_transc : ∀ h : k[X], h ≠ 0 → V'.valuation (aeval ξ h) = 1
  y_eq : algebraMap (FunField k) L' (yF k) * τ ^ m =
    ∑ i ∈ Finset.range K, algebraMap k L' (c i) * τ ^ i + ξ * τ ^ K

instance chartDataField {V : ValuationSubring (FunField k)} (D : ChartData V) :
    Field D.L' := D.field

instance chartDataAlgL {V : ValuationSubring (FunField k)} (D : ChartData V) :
    Algebra (FunField k) D.L' := D.algL

instance chartDataAlgK {V : ValuationSubring (FunField k)} (D : ChartData V) :
    Algebra k D.L' := D.algk

instance chartDataTower {V : ValuationSubring (FunField k)} (D : ChartData V) :
    IsScalarTower k (FunField k) D.L' := D.tower


 
theorem map_mem_of_xy {L' : Type*} [Field L'] [Algebra (FunField k) L'] [Algebra k L']
    [IsScalarTower k (FunField k) L'] (F : IntermediateField k L')
    (hx : algebraMap (FunField k) L' (xF k) ∈ F) (hy : algebraMap (FunField k) L' (yF k) ∈ F)
    (a : FunField k) : algebraMap (FunField k) L' a ∈ F := by
  have key : ∀ P : Poly2 k, algebraMap (FunField k) L' (algebraMap (Poly2 k) (FunField k) P) ∈ F := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      have e : algebraMap (Poly2 k) (FunField k) (MvPolynomial.C c) = algebraMap k (FunField k) c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rw [e, ← IsScalarTower.algebraMap_apply]
      exact F.algebraMap_mem c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact hx
      · exact hy
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Poly2 k) a
  rw [map_div₀]
  exact div_mem (key a) (key b)

 

 
def ExpTo (k : Type u) [Field k] {A : Type*} [Field A] [Algebra k A] (W : ValuationSubring A) (τ g0 : A) (j : ℕ) : Prop :=
  ∃ c : ℕ → k, ∃ g ∈ W, g0 = ∑ i ∈ Finset.range j, algebraMap k A (c i) * τ ^ i + τ ^ j * g

 
def ExpStops (k : Type u) [Field k] {A : Type*} [Field A] [Algebra k A] (W : ValuationSubring A) (τ g0 : A) (K : ℕ)
    (c : ℕ → k) (ξ : A) : Prop :=
  ξ ∈ W ∧ (∀ h : k[X], h ≠ 0 → W.valuation (aeval ξ h) = 1) ∧
    g0 = ∑ i ∈ Finset.range K, algebraMap k A (c i) * τ ^ i + τ ^ K * ξ

section Expansion

variable {A : Type*} [Field A] [Algebra k A] (W : ValuationSubring A)
  (hk' : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k A c) = 1)
  {τ : A} (hτ : IsUniformizer W τ) {g0 : A}

include hk' in
theorem constants_mem (c : k) : algebraMap k A c ∈ W.toSubring := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact W.zero_mem
  · exact (W.valuation_le_one_iff _).mp (hk' c hc).le

include hk' hτ in
 
theorem expTo_all [IsAlgClosed k] (hg0 : g0 ∈ W) (hno : ¬ ∃ K c ξ, ExpStops k W τ g0 K c ξ)
    (j : ℕ) : ExpTo k W τ g0 j := by
  induction j with
  | zero => exact ⟨0, g0, hg0, by simp⟩
  | succ j ih =>
    obtain ⟨c, g, hgV, hg⟩ := ih
    have hnt : ¬ ∀ h : k[X], h ≠ 0 → W.valuation (aeval g h) = 1 :=
      fun ht => hno ⟨j, c, g, hgV, ht, hg⟩
    push Not at hnt
    obtain ⟨h, h0, hne⟩ := hnt
    have hlt : W.valuation (aeval g h) < 1 :=
      lt_of_le_of_ne ((W.valuation_le_one_iff _).mpr
        (aeval_mem_of_mem W.toSubring (constants_mem W hk') h hgV)) hne
    obtain ⟨cj, hcj⟩ := exists_const_of_val_lt_one W hk' hgV h h0 hlt
    have hg'V : τ⁻¹ * (g - algebraMap k A cj) ∈ W := by
      by_cases hd0 : g - algebraMap k A cj = 0
      · rw [hd0, mul_zero]; exact W.zero_mem
      · have h1 := (hτ.val_lt_one_iff hd0).mp hcj
        have hτi : τ⁻¹ ≠ 0 := inv_ne_zero hτ.ne_zero
        rw [hτ.mem_iff (mul_ne_zero hτi hd0), hτ.ord_mul hτi hd0, hτ.ord_inv hτ.ne_zero, hτ.ord_self]
        omega
    refine ⟨fun i => if i < j then c i else cj, _, hg'V, ?_⟩
    rw [Finset.sum_range_succ]
    beta_reduce
    rw [ite_eq_right (lt_irrefl j)]
    have hsum : ∑ x ∈ Finset.range j, algebraMap k A (if x < j then c x else cj) * τ ^ x =
        ∑ x ∈ Finset.range j, algebraMap k A (c x) * τ ^ x :=
      Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hsum, hg, pow_succ, mul_assoc (τ ^ j) τ, ← mul_assoc τ, mul_inv_cancel₀ hτ.ne_zero, one_mul]
    ring

include hk' hτ in

 
theorem form_of_expTo (hS : ∀ j, ExpTo k W τ g0 j) (h : MvPolynomial (Fin 2) k)
    (ha : MvPolynomial.aeval ![τ, g0] h ≠ 0) :
    ∃ e : ℕ, ∃ α : k, α ≠ 0 ∧ ∃ β ∈ W,
      MvPolynomial.aeval ![τ, g0] h = τ ^ e * (algebraMap k A α + τ * β) := by
  have hτV : τ ∈ W := hτ.mem
  have hkV' := constants_mem W hk'
  obtain ⟨j, hj⟩ : ∃ j : ℕ, hτ.ord (MvPolynomial.aeval ![τ, g0] h) < j :=
    ⟨(hτ.ord (MvPolynomial.aeval ![τ, g0] h)).toNat + 1, by omega⟩
  obtain ⟨c, g, hgV, hg⟩ := hS j
  have hsV : ∑ i ∈ Finset.range j, algebraMap k A (c i) * τ ^ i ∈ W :=
    sum_mem fun i _ => mul_mem (hkV' _) (pow_mem hτV i)
  obtain ⟨-, β₁, hβ₁, ha1⟩ := aeval_taylor W.toSubring hkV'
    ![τ, ∑ i ∈ Finset.range j, algebraMap k A (c i) * τ ^ i] ![τ, g0] (pow_mem hτV j)
    (fun i => by fin_cases i; exacts [hτV, hsV])
    (fun i => by
      fin_cases i
      · exact ⟨0, W.zero_mem, by simp⟩
      · exact ⟨g, hgV, by simpa using hg⟩) h
  have hr : aeval τ (MvPolynomial.aeval ![(X : k[X]), ∑ i ∈ Finset.range j, C (c i) * X ^ i] h) =
      MvPolynomial.aeval ![τ, ∑ i ∈ Finset.range j, algebraMap k A (c i) * τ ^ i] h := by
    have := congrArg (fun φ => φ h) (MvPolynomial.comp_aeval (R := k)
      (f := ![(X : k[X]), ∑ i ∈ Finset.range j, C (c i) * X ^ i]) (aeval τ))
    simp only [AlgHom.comp_apply] at this
    rw [this]
    have hf : (fun i => aeval τ (![(X : k[X]), ∑ i ∈ Finset.range j, C (c i) * X ^ i] i)) =
        ![τ, ∑ i ∈ Finset.range j, algebraMap k A (c i) * τ ^ i] := by
      funext i
      fin_cases i
      · simp
      · simp [map_sum]
    rw [hf]
  generalize MvPolynomial.aeval ![(X : k[X]), ∑ i ∈ Finset.range j, C (c i) * X ^ i] h = r at hr
  rw [← hr] at ha1
  generalize MvPolynomial.aeval ![τ, g0] h = a at ha hj ha1 ⊢
  have hne : ∀ w ∈ W, a ≠ τ ^ j * w := by
    intro w hw he
    have := hτ.le_ord_of_eq ha hw j he
    omega
  by_cases hr0 : r = 0
  · exfalso
    apply hne β₁ hβ₁
    rw [ha1, hr0, map_zero, zero_add]
  obtain ⟨e, r₂, hr₂, hndvd⟩ : ∃ e : ℕ, ∃ r₂ : k[X], r = (X - C 0) ^ e * r₂ ∧ ¬ (X - C 0) ∣ r₂ :=
    ⟨_, exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 0⟩
  simp only [map_zero, sub_zero] at hr₂ hndvd
  rw [X_dvd_iff] at hndvd
  obtain ⟨r₃, hr₃⟩ := X_dvd_sub_C (p := r₂)
  obtain ⟨α, hα⟩ : ∃ α, r₂.coeff 0 = α := ⟨_, rfl⟩
  rw [hα] at hr₃ hndvd
  have hβ₂ : aeval τ r₃ ∈ W := aeval_mem_of_mem W.toSubring hkV' r₃ hτV
  have har : aeval τ r = τ ^ e * (algebraMap k A α + τ * aeval τ r₃) := by
    have hr₂' : r₂ = C α + X * r₃ := by rw [← hr₃]; ring
    rw [hr₂, hr₂', map_mul, map_pow, map_add, map_mul, aeval_X, aeval_C]
  rw [har] at ha1
  by_cases hej : j ≤ e
  · exfalso
    apply hne (τ ^ (e - j) * (algebraMap k A α + τ * aeval τ r₃) + β₁)
    · exact add_mem (mul_mem (pow_mem hτV _) (add_mem (hkV' _) (mul_mem hτV hβ₂))) hβ₁
    · rw [ha1]
      obtain ⟨t, rfl⟩ : ∃ t, e = j + t := ⟨e - j, by omega⟩
      rw [Nat.add_sub_cancel_left]
      ring
  · obtain ⟨t, rfl⟩ : ∃ t, j = e + 1 + t := ⟨j - e - 1, by omega⟩
    refine ⟨e, _, hndvd, aeval τ r₃ + τ ^ t * β₁, add_mem hβ₂ (mul_mem (pow_mem hτV _) hβ₁), ?_⟩
    rw [ha1]
    ring

include hk' hτ in

 
theorem res_of_form
    (hform : ∀ h : MvPolynomial (Fin 2) k, MvPolynomial.aeval ![τ, g0] h ≠ 0 →
      ∃ e : ℕ, ∃ α : k, α ≠ 0 ∧ ∃ β ∈ W,
        MvPolynomial.aeval ![τ, g0] h = τ ^ e * (algebraMap k A α + τ * β))
    (htop : ∀ w : A, w ∈ IntermediateField.adjoin k (Set.range ![τ, g0])) :
    ∀ w ∈ W, ∃ c : k, W.valuation (w - algebraMap k A c) < 1 := by
  have hkV' := constants_mem W hk'
  have hτ1 := hτ.lt_one
  intro w hwV
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (htop w)
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨ha', rfl⟩ := (AlgHom.mem_range _).mp ha
  obtain ⟨hb', rfl⟩ := (AlgHom.mem_range _).mp hb
  by_cases hb0 : MvPolynomial.aeval ![τ, g0] hb' = 0
  · exact ⟨0, by rw [hb0, div_zero, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  by_cases ha0 : MvPolynomial.aeval ![τ, g0] ha' = 0
  · exact ⟨0, by rw [ha0, zero_div, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  obtain ⟨e, α, hα, β, hβ, hae⟩ := hform ha' ha0
  obtain ⟨e', α', hα', β', hβ', hbe⟩ := hform hb' hb0
  rw [hae, hbe] at hwV ⊢
  have hu := val_add_mul_eq_one W hk' hτ1 hβ hα
  have hu' := val_add_mul_eq_one W hk' hτ1 hβ' hα'
  have hu0 : algebraMap k A α + τ * β ≠ 0 := fun h => by
    rw [h, map_zero] at hu; exact zero_ne_one hu
  have hu'0 : algebraMap k A α' + τ * β' ≠ 0 := fun h => by
    rw [h, map_zero] at hu'; exact zero_ne_one hu'
  have hτe : ∀ n : ℕ, τ ^ n ≠ 0 := fun n => pow_ne_zero _ hτ.ne_zero
  have hord : ∀ (n : ℕ) (v : A), W.valuation v = 1 → v ≠ 0 → hτ.ord (τ ^ n * v) = n := by
    intro n v hv hv0
    rw [hτ.ord_mul (hτe n) hv0, ← zpow_natCast, hτ.ord_zpow, (hτ.val_eq_one_iff hv0).mp hv, add_zero]
  have hA := mul_ne_zero (hτe e) hu0
  have hB := mul_ne_zero (hτe e') hu'0
  have hw0 := div_ne_zero hA hB
  have hordw : hτ.ord (τ ^ e * (algebraMap k A α + τ * β) / (τ ^ e' * (algebraMap k A α' + τ * β'))) =
      (e : ℤ) - e' := by
    rw [div_eq_mul_inv, hτ.ord_mul hA (inv_ne_zero hB), hτ.ord_inv hB, hord e _ hu hu0,
      hord e' _ hu' hu'0]
    ring
  have hge := (hτ.mem_iff hw0).mp hwV
  rw [hordw] at hge
  rcases lt_or_eq_of_le (show (e' : ℤ) ≤ e by omega) with hlt | heq
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, hτ.val_lt_one_iff hw0, hordw]
    omega
  · have hee : e = e' := by exact_mod_cast heq.symm
    subst hee
    refine ⟨α / α', ?_⟩
    have hα'0 : algebraMap k A α' ≠ 0 := (RationalFibre.hom_apply_ne_zero _).mpr hα'
    have hid : τ ^ e * (algebraMap k A α + τ * β) / (τ ^ e * (algebraMap k A α' + τ * β')) -
        algebraMap k A (α / α') =
        τ * (algebraMap k A α' * β - algebraMap k A α * β') /
          ((algebraMap k A α' + τ * β') * algebraMap k A α') := by
      rw [map_div₀, mul_div_mul_left _ _ (hτe e), div_sub_div _ _ hu'0 hα'0]
      congr 1
      ring
    rw [hid, map_div₀, map_mul, map_mul, hu', hk' α' hα', mul_one, div_one]
    have hle : W.valuation (algebraMap k A α' * β - algebraMap k A α * β') ≤ 1 :=
      (W.valuation_le_one_iff _).mpr (sub_mem (mul_mem (hkV' _) hβ) (mul_mem (hkV' _) hβ'))
    calc W.valuation τ * _ ≤ W.valuation τ * 1 := mul_le_mul_right hle _
      _ < 1 := by rw [mul_one]; exact hτ1

end Expansion

 


 
theorem lemmaC_core [IsAlgClosed k] [CharZero k] (V : ValuationSubring (FunField k)) {z : FunField k}
    (hz : ∀ h : k[X], h ≠ 0 → V.valuation (aeval z h) = 1) (hx : xF k ∉ V)
    (hyx : yF k / xF k ∈ V) {π : FunField k} (hπ : IsUniformizer V π) {m : ℕ} (hm0 : 0 < m)
    (hordx : hπ.ord (xF k) = -(m : ℤ))
    {L' : Type u} [Field L'] [Algebra (FunField k) L'] [Algebra k L'] [IsScalarTower k (FunField k) L']
    [Algebra.IsAlgebraic (FunField k) L'] (V' : ValuationSubring L')
    (hover : ∀ a, algebraMap (FunField k) L' a ∈ V' ↔ a ∈ V) {η : L'}
    (hη : η ^ m = algebraMap (FunField k) L' (xF k * π ^ m)⁻¹)
    (hgen : ∀ w : L', ∃ q : (FunField k)[X], aeval η q = w) : Nonempty (ChartData V) := by
  classical
  have hx0 : xF k ≠ 0 := by intro h; rw [h] at hx; exact hx V.zero_mem
  have hε : V.valuation (xF k * π ^ m)⁻¹ = 1 := by
    rw [map_inv₀, map_mul, map_pow, hπ.val_eq hx0, ← zpow_natCast, ← zpow_add₀ hπ.val_pos.ne', hordx,
      neg_add_cancel, zpow_zero, inv_one]
  have hkL : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k (FunField k) c) = 1 := by
    intro c hc
    have := hz (C c) (C_ne_zero.mpr hc)
    rwa [aeval_C] at this
  have hn : V.valuation (m : FunField k) = 1 := by
    have := hkL (m : k) (Nat.cast_ne_zero.mpr hm0.ne')
    rwa [map_natCast] at this
  have hπ' := lemmaU hover hπ hn hε hη hgen
  have hηv := val_eta_eq_one hover hn hε hη
  obtain ⟨τ, hτdef⟩ : ∃ τ : L', τ = η * algebraMap (FunField k) L' π := ⟨_, rfl⟩
  have hτ : IsUniformizer V' τ := hπ'.of_val_eq (by rw [hτdef, map_mul, hηv, one_mul])
  have htau : τ ^ m * algebraMap (FunField k) L' (xF k) = 1 := by
    have he : (xF k * π ^ m)⁻¹ * π ^ m * xF k = 1 := by
      rw [mul_assoc, mul_comm (π ^ m), inv_mul_cancel₀ (mul_ne_zero hx0 (pow_ne_zero _ hπ.ne_zero))]
    rw [hτdef, mul_pow, hη, ← map_pow, ← map_mul, ← map_mul, he, map_one]
  have hk' : ∀ c : k, c ≠ 0 → V'.valuation (algebraMap k L' c) = 1 := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply k (FunField k) L']
    exact val'_eq_one hover (hkL c hc)
  obtain ⟨g0, hg0def⟩ : ∃ g0 : L', g0 = algebraMap (FunField k) L' (yF k / xF k) := ⟨_, rfl⟩
  have hg0V : g0 ∈ V' := by rw [hg0def]; exact (hover _).2 hyx
  have hxy : algebraMap (FunField k) L' (yF k) = algebraMap (FunField k) L' (xF k) * g0 := by
    rw [hg0def, ← map_mul, mul_div_cancel₀ _ hx0]
  by_cases hex : ∃ K c ξ, ExpStops k V' τ g0 K c ξ
  · obtain ⟨K, c, ξ, hξV, hξt, hξe⟩ := hex
    refine ⟨{
      π := π
      unifV := hπ
      m := m
      one_le_m := hm0
      ord_x := hordx
      K := K
      c := c
      L' := L'
      V' := V'
      liesOver := hover
      τ := τ
      unif := hτ
      tau_pow := htau
      ξ := ξ
      xi_mem := hξV
      xi_transc := hξt
      y_eq := ?_ }⟩
    rw [hxy, show algebraMap (FunField k) L' (xF k) * g0 * τ ^ m =
      (τ ^ m * algebraMap (FunField k) L' (xF k)) * g0 by ring, htau, one_mul, hξe, mul_comm (τ ^ K)]
  exfalso
  
  have htop : ∀ w : L', w ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) := by
    have hτF : τ ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) :=
      IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
    have hg0F : g0 ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) :=
      IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
    have hxF : algebraMap (FunField k) L' (xF k) ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) := by
      rw [eq_inv_of_mul_eq_one_right htau]
      exact inv_mem (pow_mem hτF m)
    have hyF : algebraMap (FunField k) L' (yF k) ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) := by
      rw [hxy]; exact mul_mem hxF hg0F
    have hLF := map_mem_of_xy _ hxF hyF
    have hηF : η ∈ IntermediateField.adjoin k (Set.range ![τ, g0]) := by
      have : η = τ / algebraMap (FunField k) L' π := by
        rw [hτdef, mul_div_cancel_right₀ _ ((RationalFibre.hom_apply_ne_zero _).mpr hπ.ne_zero)]
      rw [this]
      exact div_mem hτF (hLF π)
    intro w
    obtain ⟨q, rfl⟩ := hgen w
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hLF _) (pow_mem hηF i)
  have hS := expTo_all V' hk' hτ hg0V hex
  have hres := res_of_form V' hk' hτ (form_of_expTo V' hk' hτ hS) htop
  
  have hzV : z ∈ V := by
    have := hz X X_ne_zero
    rw [aeval_X] at this
    exact (V.valuation_le_one_iff z).mp this.le
  obtain ⟨c, hc⟩ := hres _ ((hover z).2 hzV)
  rw [IsScalarTower.algebraMap_apply k (FunField k) L', ← map_sub, val'_lt_one_iff hover] at hc
  have := hz (X - C c) (X_sub_C_ne_zero c)
  rw [map_sub, aeval_X, aeval_C] at this
  rw [this] at hc
  exact lt_irrefl _ hc




 
theorem lemmaC [IsAlgClosed k] [CharZero k] (V : ValuationSubring (FunField k)) {z : FunField k}
    (hz : ∀ h : k[X], h ≠ 0 → V.valuation (aeval z h) = 1) (hx : xF k ∉ V)
    (hyx : yF k / xF k ∈ V) : Nonempty (ChartData V) := by
  classical
  have hV : V ≠ ⊤ := by rintro rfl; exact hx (ValuationSubring.mem_top _)
  obtain ⟨π, hπ, hm1, -⟩ := lemmaDVR_pole V hV hz hx
  have hm : ((-hπ.ord (xF k)).toNat : ℤ) = -hπ.ord (xF k) := Int.toNat_of_nonneg (by omega)
  have hm0 : 0 < (-hπ.ord (xF k)).toNat := by omega
  have hordx : hπ.ord (xF k) = -(((-hπ.ord (xF k)).toNat : ℕ) : ℤ) := by rw [hm, neg_neg]
  generalize (-hπ.ord (xF k)).toNat = m at hm0 hordx
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root
    (X ^ m - C (algebraMap (FunField k) (AlgebraicClosure (FunField k)) (xF k * π ^ m)⁻¹))
    (by rw [degree_X_pow_sub_C hm0]; exact_mod_cast hm0.ne')
  have hηm : η ^ m = algebraMap (FunField k) (AlgebraicClosure (FunField k)) (xF k * π ^ m)⁻¹ := by
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hη
    exact hη
  have halg : IsAlgebraic (FunField k) η := Algebra.IsAlgebraic.isAlgebraic η
  haveI : FiniteDimensional (FunField k) (IntermediateField.adjoin (FunField k) {η}) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  letI : Algebra k (IntermediateField.adjoin (FunField k) {η}) :=
    ((algebraMap (FunField k) (IntermediateField.adjoin (FunField k) {η})).comp
      (algebraMap k (FunField k))).toAlgebra
  haveI : IsScalarTower k (FunField k) (IntermediateField.adjoin (FunField k) {η}) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨V', hover⟩ :=
    exists_comap_eq (algebraMap (FunField k) (IntermediateField.adjoin (FunField k) {η})) V
  have hg : (IntermediateField.AdjoinSimple.gen (FunField k) η) ^ m =
      algebraMap (FunField k) (IntermediateField.adjoin (FunField k) {η}) (xF k * π ^ m)⁻¹ := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, IntermediateField.AdjoinSimple.coe_gen, hηm]
    rfl
  have hgen : ∀ w : IntermediateField.adjoin (FunField k) {η},
      ∃ q : (FunField k)[X], aeval (IntermediateField.AdjoinSimple.gen (FunField k) η) q = w := by
    intro w
    have hw : (w : AlgebraicClosure (FunField k)) ∈ Algebra.adjoin (FunField k) {η} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]
      exact w.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).mp hw
    refine ⟨q, Subtype.ext ?_⟩
    have h1 := Polynomial.aeval_algHom_apply (IntermediateField.adjoin (FunField k) {η}).val
      (IntermediateField.AdjoinSimple.gen (FunField k) η) q
    rw [← hq]
    exact h1.symm
  exact lemmaC_core V hz hx hyx hπ hm0 hordx V' hover hg hgen

end RationalFibre.Chart
