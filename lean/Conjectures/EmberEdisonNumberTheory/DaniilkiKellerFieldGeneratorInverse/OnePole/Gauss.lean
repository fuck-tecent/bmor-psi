import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.OnePole.Vertical
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/OnePole/Gauss.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k]


 
structure VertPlace (F G : Poly2 k) where
  V : ValuationSubring (FunField k)
  π : FunField k
  π_mem : π ∈ baseField F
  π_ne : π ≠ 0
  π_lt : V.valuation π < 1
  discrete : ∀ z : FunField k, z ≠ 0 → ∃ m : ℤ, V.valuation z = V.valuation π ^ m
  k_mem : ∀ c : k, (algebraMap k (FunField k)) c ∈ V
  residue : ∀ z ∈ baseField F, z ∈ V → ∃ γ : k, V.valuation (z - (algebraMap k (FunField k)) γ) < 1
  G_mem : (algebraMap (Poly2 k) (FunField k)) G ∈ V
  G_res : ∀ γ : k, ¬ V.valuation ((algebraMap (Poly2 k) (FunField k)) G - (algebraMap k (FunField k)) γ) < 1

 
def IsGauss {F G : Poly2 k} (P : VertPlace F G) (t₁ : FunField k) : Prop :=
  t₁ ∈ P.V ∧ ∀ γ : k, ¬ P.V.valuation (t₁ - (algebraMap k (FunField k)) γ) < 1

lemma algebraMap_coeff_mem {F : Poly2 k} (f : (baseField F)[X]) (i : ℕ) :
    (algebraMap (baseField F) (FunField k)) (f.coeff i) ∈ baseField F := (f.coeff i).2

namespace VertPlace

variable {F G : Poly2 k} (P : VertPlace F G)

lemma le_one_iff {z : FunField k} : P.V.valuation z ≤ 1 ↔ z ∈ P.V := P.V.valuation_le_one_iff z

lemma vπ_pos : 0 < P.V.valuation P.π := by
  rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 P.π_ne

lemma vπ_zpow_le_one {r : ℤ} (hr : 0 ≤ r) : P.V.valuation P.π ^ r ≤ 1 :=
  (zpow_le_one_iff_right_of_lt_one₀ P.vπ_pos P.π_lt).2 hr

 
lemma le_vπ_of_lt_one {z : FunField k} (hz : P.V.valuation z < 1) :
    P.V.valuation z ≤ P.V.valuation P.π := by
  by_cases h0 : z = 0
  · rw [h0, map_zero]; exact zero_le'
  obtain ⟨m, hm⟩ := P.discrete z h0
  rw [hm] at hz ⊢
  have hm1 : 0 < m := (zpow_lt_one_iff_right_of_lt_one₀ P.vπ_pos P.π_lt).1 hz
  calc P.V.valuation P.π ^ m ≤ P.V.valuation P.π ^ (1 : ℤ) :=
        (zpow_le_zpow_iff_right_of_lt_one₀ P.vπ_pos P.π_lt).2 (by omega)
    _ = P.V.valuation P.π := zpow_one _

lemma div_π_mem {z : FunField k} (hz : P.V.valuation z < 1) : z / P.π ∈ P.V := by
  rw [← P.le_one_iff, map_div₀, div_le_one₀ P.vπ_pos]
  exact P.le_vπ_of_lt_one hz

lemma valuation_k_eq_one {c : k} (hc : c ≠ 0) : P.V.valuation ((algebraMap k (FunField k)) c) = 1 :=
  valuation_eq_one_of_mul_eq_one P.V ((P.le_one_iff).2 (P.k_mem c)) ((P.le_one_iff).2 (P.k_mem c⁻¹))
    (by rw [← map_mul, mul_inv_cancel₀ hc, map_one])

include P in
lemma G_ne_zero : (algebraMap (Poly2 k) (FunField k)) G ≠ 0 := by
  intro h; apply P.G_res 0; rw [h, map_zero, sub_zero, map_zero]; exact zero_lt_one

 
lemma not_lt_one_G_sub {z : FunField k} (hz : z ∈ baseField F) :
    ¬ P.V.valuation ((algebraMap (Poly2 k) (FunField k)) G - z) < 1 := by
  intro h
  have hzV : z ∈ P.V := by
    have : z = (algebraMap (Poly2 k) (FunField k)) G - ((algebraMap (Poly2 k) (FunField k)) G - z) := by ring
    rw [this]
    exact sub_mem P.G_mem ((P.le_one_iff).1 (le_of_lt h))
  obtain ⟨γ, hγ⟩ := P.residue z hz hzV
  apply P.G_res γ
  have : (algebraMap (Poly2 k) (FunField k)) G - (algebraMap k (FunField k)) γ = ((algebraMap (Poly2 k) (FunField k)) G - z) + (z - (algebraMap k (FunField k)) γ) := by ring
  rw [this]
  exact lt_of_le_of_lt (P.V.valuation.map_add _ _) (max_lt h hγ)

 

 
theorem exists_gauss {t : FunField k} (ht0 : t ≠ 0) {g : (baseField F)[X]}
    (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G) :
    ∃ (a : FunField k) (r : ℤ), a ∈ baseField F ∧ IsGauss P ((t - a) / P.π ^ r) := by
  classical
  set v := P.V.valuation with hv
  have hπr : ∀ r : ℤ, P.π ^ r ≠ 0 := fun r => zpow_ne_zero r P.π_ne
  let S : ℤ → Prop := fun r => ∃ a ∈ baseField F, (t - a) / P.π ^ r ∈ P.V
  
  obtain ⟨n₀, hn₀⟩ := P.discrete t ht0
  have hS0 : S n₀ := ⟨0, zero_mem _, (P.le_one_iff).1 (le_of_eq (by
    rw [sub_zero, map_div₀, map_zpow₀, hn₀, div_self (zpow_ne_zero _ P.vπ_pos.ne')]))⟩
  
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at hg; exact P.G_ne_zero hg.symm
  set n := g.natDegree
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => v ((algebraMap (baseField F) (FunField k)) (g.coeff i))) ⟨n, Finset.self_mem_range_succ n⟩
  have hgi₀ : (algebraMap (baseField F) (FunField k)) (g.coeff i₀) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact leadingCoeff_ne_zero.2 hg0 ((map_eq_zero _).1 this)
  let τ : FunField k := if v t ≤ 1 then 1 else t
  have hτ1 : 1 ≤ v τ := by
    simp only [τ]; split_ifs with h
    · rw [map_one]
    · exact le_of_lt (not_le.1 h)
  have hτt : v t ≤ v τ := by
    simp only [τ]; split_ifs with h
    · rw [map_one]; exact h
    · exact le_rfl
  have hτ0 : τ ≠ 0 := by simp only [τ]; split_ifs <;> simp [ht0]
  obtain ⟨m₀, hm₀⟩ := P.discrete ((algebraMap (baseField F) (FunField k)) (g.coeff i₀) * τ ^ n)
    (mul_ne_zero hgi₀ (pow_ne_zero _ hτ0))
  have hbound : ∀ r : ℤ, 0 ≤ r → S r → r + m₀ ≤ 0 := by
    rintro r hr ⟨a, ha, hw⟩
    by_contra hlt
    push Not at hlt
    set w := (t - a) / P.π ^ r
    have hta : t - a = P.π ^ r * w := (mul_div_cancel₀ _ (hπr r)).symm
    have hw1 : v w ≤ 1 := (P.le_one_iff).2 hw
    have hvta : v (t - a) ≤ v P.π ^ r := by
      rw [hta, map_mul, map_zpow₀]; exact mul_le_of_le_one_right' hw1
    have hva : v a ≤ v τ := by
      have : a = t - (t - a) := by ring
      rw [this]
      refine le_trans (Valuation.map_sub _ _ _) (max_le hτt ?_)
      exact le_trans hvta (le_trans (P.vπ_zpow_le_one hr) hτ1)
    
    have hdiff : (algebraMap (Poly2 k) (FunField k)) G - aeval a g = ∑ i ∈ Finset.range (n + 1), (algebraMap (baseField F) (FunField k)) (g.coeff i) *
        ((∑ j ∈ Finset.range i, t ^ j * a ^ (i - 1 - j)) * (t - a)) := by
      rw [← hg, aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [geom_sum₂_mul, Algebra.smul_def, Algebra.smul_def, mul_sub]
    have hle : v ((algebraMap (Poly2 k) (FunField k)) G - aeval a g) ≤ v ((algebraMap (baseField F) (FunField k)) (g.coeff i₀) * τ ^ n) * v P.π ^ r := by
      rw [hdiff]
      refine Valuation.map_sum_le _ fun i hi => ?_
      rw [map_mul, map_mul, map_mul, map_pow]
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hgeom : v (∑ j ∈ Finset.range i, t ^ j * a ^ (i - 1 - j)) ≤ v τ ^ n := by
        refine Valuation.map_sum_le _ fun j hj => ?_
        have hj' : j < i := Finset.mem_range.mp hj
        rw [map_mul, map_pow, map_pow]
        calc v t ^ j * v a ^ (i - 1 - j) ≤ v τ ^ j * v τ ^ (i - 1 - j) :=
              mul_le_mul' (pow_le_pow_left₀ zero_le' hτt _) (pow_le_pow_left₀ zero_le' hva _)
          _ = v τ ^ (j + (i - 1 - j)) := (pow_add _ _ _).symm
          _ ≤ v τ ^ n := pow_le_pow_right₀ hτ1 (by omega)
      calc v ((algebraMap (baseField F) (FunField k)) (g.coeff i)) * (v (∑ j ∈ Finset.range i, t ^ j * a ^ (i - 1 - j)) * v (t - a))
          ≤ v ((algebraMap (baseField F) (FunField k)) (g.coeff i₀)) * (v τ ^ n * v P.π ^ r) :=
            mul_le_mul' (hmax i hi) (mul_le_mul' hgeom hvta)
        _ = _ := (mul_assoc _ _ _).symm
    rw [hm₀, ← zpow_add₀ P.vπ_pos.ne'] at hle
    have hlt1 : v ((algebraMap (Poly2 k) (FunField k)) G - aeval a g) < 1 :=
      lt_of_le_of_lt hle ((zpow_lt_one_iff_right_of_lt_one₀ P.vπ_pos P.π_lt).2 (by omega))
    have hmem : aeval a g ∈ baseField F := by
      have : aeval a g = (algebraMap (baseField F) (FunField k)) (aeval (⟨a, ha⟩ : baseField F) g) := by
        rw [← aeval_algebraMap_apply]; rfl
      rw [this]; exact SetLike.coe_mem _
    exact P.not_lt_one_G_sub hmem hlt1
  have hbdd : ∃ b : ℤ, ∀ r, S r → r ≤ b := ⟨max 0 (-m₀), fun r hr => by
    by_cases h : 0 ≤ r
    · have := hbound r h hr; omega
    · omega⟩
  obtain ⟨r, ⟨a, ha, hmem⟩, hmaxr⟩ := Int.exists_greatest_of_bdd hbdd ⟨n₀, hS0⟩
  refine ⟨a, r, ha, hmem, fun γ hγ => ?_⟩
  have hS : S (r + 1) := by
    refine ⟨a + (algebraMap k (FunField k)) γ * P.π ^ r, add_mem ha (mul_mem (IntermediateField.algebraMap_mem _ γ)
      (Subfield.zpow_mem (baseField F).toSubfield P.π_mem r)), ?_⟩
    have e : (t - (a + (algebraMap k (FunField k)) γ * P.π ^ r)) / P.π ^ (r + 1) = ((t - a) / P.π ^ r - (algebraMap k (FunField k)) γ) / P.π := by
      have h1 := hπr r
      have h2 := P.π_ne
      rw [zpow_add₀ P.π_ne, zpow_one]
      field_simp
      ring
    rw [e]
    exact P.div_π_mem hγ
  have := hmaxr _ hS
  omega

 

 
theorem valuation_aeval_gauss [IsAlgClosed k] {t₁ : FunField k} (h₁ : IsGauss P t₁)
    {f : (baseField F)[X]} (hf : ∀ i, (algebraMap (baseField F) (FunField k)) (f.coeff i) ∈ P.V) {i₀ : ℕ}
    (hi₀ : P.V.valuation ((algebraMap (baseField F) (FunField k)) (f.coeff i₀)) = 1) : P.V.valuation (aeval t₁ f) = 1 := by
  classical
  set v := P.V.valuation with hv
  have hres : ∀ i, ∃ γ : k, v ((algebraMap (baseField F) (FunField k)) (f.coeff i) - (algebraMap k (FunField k)) γ) < 1 := fun i =>
    P.residue _ (algebraMap_coeff_mem f i) (hf i)
  choose γ hγ using hres
  set N := f.natDegree
  have hi₀N : i₀ ≤ N := by
    by_contra h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero] at hi₀
    exact zero_ne_one hi₀
  set fb : k[X] := ∑ i ∈ Finset.range (N + 1), Polynomial.C (γ i) * X ^ i
  have hfb_eval : aeval t₁ fb = ∑ i ∈ Finset.range (N + 1), (algebraMap k (FunField k)) (γ i) * t₁ ^ i := by
    simp only [fb, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have hγ₀ : γ i₀ ≠ 0 := by
    intro h0
    have := hγ i₀
    rw [h0, map_zero, sub_zero, hi₀] at this
    exact lt_irrefl _ this
  have hfb0 : fb ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff i₀) h0
    simp only [fb, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) i₀ γ,
      ite_eq_left (Finset.mem_range.2 (by omega))] at this
    exact hγ₀ this
  
  have hfb1 : v (aeval t₁ fb) = 1 := by
    have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      ((IsAlgClosed.splits fb).natDegree_eq_card_roots).symm
    rw [← hsplit, map_mul, aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
      P.valuation_k_eq_one (leadingCoeff_ne_zero.2 hfb0), one_mul, map_multiset_prod,
      Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact le_antisymm ((P.le_one_iff).2 (sub_mem h₁.1 (P.k_mem ρ))) (not_lt.1 (h₁.2 ρ))
  have hsmall : v (aeval t₁ f - aeval t₁ fb) < 1 := by
    rw [aeval_eq_sum_range, hfb_eval, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, ← sub_mul, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le' ((P.le_one_iff).2 h₁.1)))
      (hγ i)
  have : aeval t₁ f = aeval t₁ fb + (aeval t₁ f - aeval t₁ fb) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hfb1]; exact hsmall), hfb1]

 


 
theorem good_coord [IsAlgClosed k] {t : FunField k} {g : (baseField F)[X]} (hg : aeval t g = (algebraMap (Poly2 k) (FunField k)) G)
    (a lam : baseField F) (hlam : lam ≠ 0) (h₁ : IsGauss P ((t - (algebraMap (baseField F) (FunField k)) a) / (algebraMap (baseField F) (FunField k)) lam)) :
    (∀ i, (algebraMap (baseField F) (FunField k)) ((g.comp (Polynomial.C a + Polynomial.C lam * X)).coeff i) ∈ P.V) ∧
      ∃ i, 1 ≤ i ∧ P.V.valuation ((algebraMap (baseField F) (FunField k)) ((g.comp (Polynomial.C a + Polynomial.C lam * X)).coeff i)) = 1 := by
  classical
  set v := P.V.valuation with hv
  set e := g.comp (Polynomial.C a + Polynomial.C lam * X) with he
  set t₁ := (t - (algebraMap (baseField F) (FunField k)) a) / (algebraMap (baseField F) (FunField k)) lam
  have hlam' : (algebraMap (baseField F) (FunField k)) lam ≠ 0 := (RationalFibre.hom_apply_ne_zero _).2 hlam
  have heG : aeval t₁ e = (algebraMap (Poly2 k) (FunField k)) G := by
    rw [he, aeval_comp]
    simp only [map_add, map_mul, aeval_C, aeval_X, t₁]
    rw [mul_div_cancel₀ _ hlam', add_sub_cancel, hg]
  have he0 : e ≠ 0 := by rintro h; rw [h, map_zero] at heG; exact P.G_ne_zero heG.symm
  set N := e.natDegree
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (fun i => v ((algebraMap (baseField F) (FunField k)) (e.coeff i))) ⟨N, Finset.self_mem_range_succ N⟩
  have hmax' : ∀ i, v ((algebraMap (baseField F) (FunField k)) (e.coeff i)) ≤ v ((algebraMap (baseField F) (FunField k)) (e.coeff i₀)) := by
    intro i
    by_cases hi : i ≤ N
    · exact hmax i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]; exact zero_le'
  set b := e.coeff i₀
  have hb0 : b ≠ 0 := by
    intro h0
    have := hmax N (Finset.self_mem_range_succ N)
    rw [h0, map_zero, map_zero, le_zero_iff, Valuation.zero_iff,
      map_eq_zero] at this
    exact leadingCoeff_ne_zero.2 he0 this
  have hb0' : (algebraMap (baseField F) (FunField k)) b ≠ 0 := (RationalFibre.hom_apply_ne_zero _).2 hb0
  have hvb0 : v ((algebraMap (baseField F) (FunField k)) b) ≠ 0 := (Valuation.ne_zero_iff _).2 hb0'
  
  set e₀ := Polynomial.C b⁻¹ * e
  have he₀c : ∀ i, (algebraMap (baseField F) (FunField k)) (e₀.coeff i) = ((algebraMap (baseField F) (FunField k)) b)⁻¹ * (algebraMap (baseField F) (FunField k)) (e.coeff i) := by
    intro i; simp only [e₀, coeff_C_mul, map_mul, map_inv₀]
  have he₀V : ∀ i, (algebraMap (baseField F) (FunField k)) (e₀.coeff i) ∈ P.V := by
    intro i
    rw [← P.le_one_iff, he₀c, map_mul, map_inv₀]
    rw [inv_mul_le_one₀ (zero_lt_iff.2 hvb0)]
    exact hmax' i
  have he₀1 : v ((algebraMap (baseField F) (FunField k)) (e₀.coeff i₀)) = 1 := by
    rw [he₀c, inv_mul_cancel₀ hb0', map_one]
  have hGv : v ((algebraMap (Poly2 k) (FunField k)) G) = v ((algebraMap (baseField F) (FunField k)) b) := by
    have : (algebraMap (Poly2 k) (FunField k)) G = (algebraMap (baseField F) (FunField k)) b * aeval t₁ e₀ := by
      rw [← heG]; simp only [e₀, map_mul, aeval_C]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb0, map_one, one_mul]
    rw [this, map_mul, valuation_aeval_gauss P h₁ he₀V he₀1, mul_one]
  have hvb1 : v ((algebraMap (baseField F) (FunField k)) b) ≤ 1 := by rw [← hGv]; exact (P.le_one_iff).2 P.G_mem
  have hcoef : ∀ i, (algebraMap (baseField F) (FunField k)) (e.coeff i) ∈ P.V := fun i =>
    (P.le_one_iff).1 (le_trans (hmax' i) hvb1)
  refine ⟨hcoef, ?_⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ i, 1 ≤ i → v ((algebraMap (baseField F) (FunField k)) (e.coeff i)) < 1 := fun i hi =>
    lt_of_le_of_ne ((P.le_one_iff).2 (hcoef i)) (hno i hi)
  
  apply P.not_lt_one_G_sub (algebraMap_coeff_mem e 0)
  rw [← heG, aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, Algebra.smul_def, mul_one,
    (add_sub_cancel_right)]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le' ((P.le_one_iff).2 h₁.1)))
    (hlt (i + 1) (by omega))

 

 
lemma exists_normalize {f : (baseField F)[X]} (hf : f ≠ 0) :
    ∃ c : baseField F, c ≠ 0 ∧ (∀ i, (algebraMap (baseField F) (FunField k)) ((Polynomial.C c⁻¹ * f).coeff i) ∈ P.V) ∧
      ∃ i₀, (Polynomial.C c⁻¹ * f).coeff i₀ = 1 := by
  classical
  set v := P.V.valuation
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image (Finset.range (f.natDegree + 1))
    (fun i => v ((algebraMap (baseField F) (FunField k)) (f.coeff i))) ⟨f.natDegree, Finset.self_mem_range_succ _⟩
  have hmax' : ∀ i, v ((algebraMap (baseField F) (FunField k)) (f.coeff i)) ≤ v ((algebraMap (baseField F) (FunField k)) (f.coeff i₀)) := by
    intro i
    by_cases hi : i ≤ f.natDegree
    · exact hmax i (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero]; exact zero_le'
  have hc0 : f.coeff i₀ ≠ 0 := by
    intro h0
    have := hmax' f.natDegree
    rw [h0, map_zero, map_zero, le_zero_iff, Valuation.zero_iff,
      map_eq_zero] at this
    exact leadingCoeff_ne_zero.2 hf this
  refine ⟨f.coeff i₀, hc0, fun i => ?_, i₀, by rw [coeff_C_mul, inv_mul_cancel₀ hc0]⟩
  rw [← P.le_one_iff, coeff_C_mul, map_mul, map_inv₀, map_mul, map_inv₀,
    inv_mul_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((RationalFibre.hom_apply_ne_zero _).2 hc0)))]
  exact hmax' i

 
lemma mem_iff_of_gauss [IsAlgClosed k] {t₁ : FunField k} (h₁ : IsGauss P t₁) {f h : (baseField F)[X]}
    {cf ch : baseField F} (hch : ch ≠ 0)
    (hf : ∀ i, (algebraMap (baseField F) (FunField k)) ((Polynomial.C cf⁻¹ * f).coeff i) ∈ P.V)
    (hf1 : ∃ i₀, (Polynomial.C cf⁻¹ * f).coeff i₀ = 1)
    (hh : ∀ i, (algebraMap (baseField F) (FunField k)) ((Polynomial.C ch⁻¹ * h).coeff i) ∈ P.V)
    (hh1 : ∃ i₀, (Polynomial.C ch⁻¹ * h).coeff i₀ = 1) (hcf : cf ≠ 0)
    {z : FunField k} (hz : z * aeval t₁ h = aeval t₁ f) :
    z ∈ P.V ↔ (algebraMap (baseField F) (FunField k)) (cf / ch) ∈ P.V := by
  obtain ⟨i, hi⟩ := hf1
  obtain ⟨j, hj⟩ := hh1
  have uf := valuation_aeval_gauss P h₁ hf (i₀ := i) (by rw [hi, map_one, map_one])
  have uh := valuation_aeval_gauss P h₁ hh (i₀ := j) (by rw [hj, map_one, map_one])
  have ef : aeval t₁ f = (algebraMap (baseField F) (FunField k)) cf * aeval t₁ (Polynomial.C cf⁻¹ * f) := by
    rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcf, map_one, one_mul]
  have eh : aeval t₁ h = (algebraMap (baseField F) (FunField k)) ch * aeval t₁ (Polynomial.C ch⁻¹ * h) := by
    rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hch, map_one, one_mul]
  have hval : P.V.valuation z = P.V.valuation ((algebraMap (baseField F) (FunField k)) (cf / ch)) := by
    have e := congrArg P.V.valuation hz
    rw [ef, eh] at e
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, uf, uh, mul_one, mul_one] at e
    rw [map_div₀, map_div₀, ← e, mul_div_assoc, div_self ((Valuation.ne_zero_iff _).2
      ((RationalFibre.hom_apply_ne_zero _).2 hch)), mul_one]
  rw [← P.le_one_iff, ← P.le_one_iff, hval]

end VertPlace

 
theorem VertPlace.eq_of_common_gauss [IsAlgClosed k] {F G : Poly2 k} (P₁ P₂ : VertPlace F G)
    (hO : ∀ z ∈ baseField F, z ∈ P₁.V ↔ z ∈ P₂.V) {t₁ : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t₁} = ⊤)
    (htr : Transcendental (baseField F) t₁) (h₁ : IsGauss P₁ t₁) (h₂ : IsGauss P₂ t₁) :
    P₁.V = P₂.V := by
  ext z
  obtain ⟨f, h, hh0, -, hz⟩ := exists_coprime_ratio htop htr z
  by_cases hf0 : f = 0
  · have : z = 0 := by
      have hinj := (transcendental_iff_injective).1 htr
      have hht : aeval t₁ h ≠ 0 := fun e => hh0 (hinj (by rw [e, map_zero]))
      rw [hf0, map_zero] at hz
      exact (mul_eq_zero.1 hz).resolve_right hht
    rw [this]; exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  obtain ⟨cf, hcf, hf1, hf1'⟩ := P₁.exists_normalize hf0
  obtain ⟨ch, hch, hh1, hh1'⟩ := P₁.exists_normalize hh0
  have tr : ∀ (p : (baseField F)[X]), (∀ i, (algebraMap (baseField F) (FunField k)) (p.coeff i) ∈ P₁.V) →
      ∀ i, (algebraMap (baseField F) (FunField k)) (p.coeff i) ∈ P₂.V := fun p hp i =>
    (hO _ (algebraMap_coeff_mem p i)).1 (hp i)
  rw [P₁.mem_iff_of_gauss h₁ hch hf1 hf1' hh1 hh1' hcf hz,
    P₂.mem_iff_of_gauss h₂ hch (tr _ hf1) hf1' (tr _ hh1) hh1' hcf hz]
  exact hO _ (cf / ch).2


 
theorem VertPlace.gauss_of_affine {F G : Poly2 k} (P : VertPlace F G) {t₁ t₂ ε b : FunField k}
    (hεK : ε ∈ baseField F) (hbK : b ∈ baseField F) (hε : ε ∈ P.V) (hε' : ε⁻¹ ∈ P.V) (hε0 : ε ≠ 0)
    (hb : b ∈ P.V) (ht : t₂ = ε * t₁ + b) (h₂ : IsGauss P t₂) : IsGauss P t₁ := by
  have ht₁ : t₁ = ε⁻¹ * (t₂ - b) := by rw [ht]; field_simp; ring
  refine ⟨by rw [ht₁]; exact mul_mem hε' (sub_mem h₂.1 hb), fun γ hγ => ?_⟩
  have hmem : b + ε * (algebraMap k (FunField k)) γ ∈ baseField F :=
    (add_mem) hbK (mul_mem hεK (IntermediateField.algebraMap_mem _ γ))
  have hmemV : b + ε * (algebraMap k (FunField k)) γ ∈ P.V := add_mem hb (mul_mem hε (P.k_mem γ))
  obtain ⟨γ', hγ'⟩ := P.residue _ hmem hmemV
  apply h₂.2 γ'
  have e : t₂ - (algebraMap k (FunField k)) γ' = ε * (t₁ - (algebraMap k (FunField k)) γ) + (b + ε * (algebraMap k (FunField k)) γ - (algebraMap k (FunField k)) γ') := by rw [ht]; ring
  rw [e]
  refine lt_of_le_of_lt (P.V.valuation.map_add _ _) (max_lt ?_ hγ')
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.le_one_iff).2 hε)) hγ

 

 
noncomputable def vertPlace [IsAlgClosed k] [CharZero k] {F G : Poly2 k} (hK : IsKeller F G)
    (hF : Transcendental k F) {C : Poly2 k} (hC : Prime C) {c : k}
    (hCF : C ∣ F - MvPolynomial.C c) : VertPlace F G where
  V := vertVal hC
  π := (algebraMap (Poly2 k) (FunField k)) (F - MvPolynomial.C c)
  π_mem := by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)
  π_ne := by
    intro h
    have := valuation_fibre_eq hC hCF hK
    rw [h, map_zero] at this
    exact valuation_C_ne_zero hC this.symm
  π_lt := by rw [valuation_fibre_eq hC hCF hK]; exact valuation_C_lt_one hC
  discrete := fun z hz => by
    rw [valuation_fibre_eq hC hCF hK]; exact discrete_C hC hz
  k_mem := fun c' => by
    rw [IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k), MvPolynomial.algebraMap_eq]
    exact Mq_poly hC _
  residue := fun z hz hzV => exists_residue hF hC hCF hz hzV
  G_mem := Mq_poly hC G
  G_res := G_not_lt_one hC hCF hK

end RationalFibre
