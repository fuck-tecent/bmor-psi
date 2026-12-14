import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.MonoidAlgebra.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Path/L2Top.lean
-/

open Polynomial

namespace RationalFibre
namespace Path

variable {k : Type*} [Field k]

 

 
abbrev PathRing0 (k : Type*) [Field k] := AddMonoidAlgebra k ℚ

 
noncomputable def iota : PathRing0 k →ₐ[k] PathRing k :=
  AddMonoidAlgebra.mapAlgHom ℚ (Algebra.ofId k (Polynomial k))

@[simp] lemma coeff_iota (b : PathRing0 k) (e : ℚ) :
    (iota b).coeff e = Polynomial.C (b.coeff e) := by
  rw [iota, AddMonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply, Polynomial.algebraMap_eq]

@[simp] lemma iota_single (e : ℚ) (a : k) :
    iota (AddMonoidAlgebra.single e a) = AddMonoidAlgebra.single e (Polynomial.C a) := by
  rw [iota, AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply, Polynomial.algebraMap_eq]

lemma eq_zero_of_iota {b : PathRing0 k} (h : iota b = 0) : b = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  have h1 : (iota b).coeff e = 0 := by rw [h]; rfl
  rw [coeff_iota, Polynomial.C_eq_zero] at h1
  rw [h1]; rfl

 
noncomputable def deg0 (b : PathRing0 k) : ℚ := degX (iota b)

 
noncomputable def lc0 (b : PathRing0 k) : k := b.coeff (deg0 b)

lemma coeff_eq_zero_of_deg0_lt (b : PathRing0 k) {e : ℚ} (h : deg0 b < e) : b.coeff e = 0 := by
  have h1 := bdd_degX (iota b) e h
  rwa [coeff_iota, Polynomial.C_eq_zero] at h1

lemma lc0_ne_zero {b : PathRing0 k} (hb : b ≠ 0) : lc0 b ≠ 0 := by
  have h1 : iota b ≠ 0 := fun h => hb (eq_zero_of_iota h)
  have h2 := lcX_ne_zero h1
  rw [lcX, coeff_iota, Ne, Polynomial.C_eq_zero] at h2
  exact h2

 

 
noncomputable def taylorPath (π : PathRing0 k) (P : Poly2 k) : Polynomial (PathRing0 k) :=
  MvPolynomial.aeval
    ![Polynomial.C (AddMonoidAlgebra.single (1 : ℚ) (1 : k)), Polynomial.C π + Polynomial.X] P

 
theorem evPath_iota_add (π : PathRing0 k) (w : PathRing k) (P : Poly2 k) :
    evPath (iota π + w) P = (taylorPath π P).eval₂ (iota : PathRing0 k →ₐ[k] PathRing k).toRingHom w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [taylorPath, evPath, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  | add p q hp hq =>
    have h1 : taylorPath π (p + q) = taylorPath π p + taylorPath π q := by
      simp only [taylorPath, map_add]
    rw [map_add, h1, Polynomial.eval₂_add, hp, hq]
  | mul_X p j hp =>
    have h1 : taylorPath π (p * MvPolynomial.X j) =
        taylorPath π p * taylorPath π (MvPolynomial.X j) := by
      simp only [taylorPath, map_mul]
    rw [map_mul, h1, Polynomial.eval₂_mul, ← hp]
    congr 1
    fin_cases j
    · simp [taylorPath, xpow]
    · simp [taylorPath]

 
theorem eval₂_iota_single (T : Polynomial (PathRing0 k)) (s : ℚ) (θ : Polynomial k) :
    T.eval₂ (iota : PathRing0 k →ₐ[k] PathRing k).toRingHom (AddMonoidAlgebra.single s θ) =
      ∑ j ∈ T.support, iota (T.coeff j) * AddMonoidAlgebra.single ((j : ℚ) * s) (θ ^ j) := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  rfl

 

 
noncomputable def topSum (S : Finset ℕ) (b : ℕ → PathRing0 k) (s : ℚ) (c' : k) : PathRing k :=
  ∑ j ∈ S, iota (b j) * AddMonoidAlgebra.single ((j : ℚ) * s) ((X - Polynomial.C c') ^ j)

lemma coeff_topSum (S : Finset ℕ) (b : ℕ → PathRing0 k) (s : ℚ) (c' : k) (e : ℚ) :
    (topSum S b s c').coeff e =
      ∑ j ∈ S, Polynomial.C ((b j).coeff (e - j * s)) * (X - Polynomial.C c') ^ j := by
  rw [topSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidAlgebra.coeff_mul_single_apply, coeff_iota]
  simp only [sub_eq_add_neg]

 
noncomputable def topPoly (S : Finset ℕ) (b : ℕ → PathRing0 k) (s L : ℚ) : Polynomial k :=
  ∑ j ∈ S.filter (fun j => deg0 (b j) + j * s = L), Polynomial.C (lc0 (b j)) * X ^ j

lemma coeff_topPoly (S : Finset ℕ) (b : ℕ → PathRing0 k) (s L : ℚ) (n : ℕ) :
    (topPoly S b s L).coeff n = if n ∈ S ∧ deg0 (b n) + n * s = L then lc0 (b n) else 0 := by
  classical
  rw [topPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter]

 
theorem topSum_top (S : Finset ℕ) (b : ℕ → PathRing0 k) (s : ℚ) (c' : k) (L : ℚ)
    (hL : ∀ j ∈ S, deg0 (b j) + j * s ≤ L) :
    Bdd (topSum S b s c') L ∧
      (topSum S b s c').coeff L = (topPoly S b s L).comp (X - Polynomial.C c') := by
  classical
  constructor
  · intro e he
    rw [coeff_topSum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 : deg0 (b j) < e - j * s := by linarith [hL j hj]
    rw [coeff_eq_zero_of_deg0_lt _ h1, map_zero, zero_mul]
  · rw [coeff_topSum, topPoly, Polynomial.sum_comp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, lc0,
        show L - j * s = deg0 (b j) by linarith]
    · have h1 : deg0 (b j) < L - j * s := by
        have := hL j hj
        have h2 : deg0 (b j) + j * s < L := lt_of_le_of_ne this h
        linarith
      rw [coeff_eq_zero_of_deg0_lt _ h1, map_zero, zero_mul]

lemma comp_X_sub_C_comp_X_add_C (g : Polynomial k) (c' : k) :
    (g.comp (X - Polynomial.C c')).comp (X + Polynomial.C c') = g := by
  rw [Polynomial.comp_assoc]
  simp

lemma rootMultiplicity_comp_X_sub_C (g : Polynomial k) (c' : k) :
    rootMultiplicity c' (g.comp (X - Polynomial.C c')) = g.natTrailingDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree, comp_X_sub_C_comp_X_add_C]

lemma natDegree_comp_X_sub_C (g : Polynomial k) (c' : k) :
    (g.comp (X - Polynomial.C c')).natDegree = g.natDegree := by
  rw [Polynomial.natDegree_comp, natDegree_X_sub_C, mul_one]

lemma natTrailingDegree_eq_of {g : Polynomial k} {j₀ : ℕ} (h0 : g.coeff j₀ ≠ 0)
    (hlt : ∀ n < j₀, g.coeff n = 0) : g.natTrailingDegree = j₀ :=
  le_antisymm (natTrailingDegree_le_of_ne_zero h0)
    (le_natTrailingDegree (fun h => h0 (by rw [h, Polynomial.coeff_zero])) hlt)

 
theorem topSum_degX_lcX (S : Finset ℕ) (b : ℕ → PathRing0 k) (hb : ∀ j ∈ S, b j ≠ 0)
    (s : ℚ) (c' : k) (L : ℚ) (hL : ∀ j ∈ S, deg0 (b j) + j * s ≤ L)
    {j₀ : ℕ} (hj₀ : j₀ ∈ S) (hj₀L : deg0 (b j₀) + j₀ * s = L) :
    degX (topSum S b s c') = L ∧
      lcX (topSum S b s c') = (topPoly S b s L).comp (X - Polynomial.C c') := by
  obtain ⟨hbdd, htop⟩ := topSum_top S b s c' L hL
  have hg : topPoly S b s L ≠ 0 := by
    intro h
    have h1 := coeff_topPoly S b s L j₀
    rw [h, Polynomial.coeff_zero, ite_eq_left ⟨hj₀, hj₀L⟩] at h1
    exact lc0_ne_zero (hb j₀ hj₀) h1.symm
  have hne : (topSum S b s c').coeff L ≠ 0 := by
    rw [htop]
    intro h
    apply hg
    rw [← comp_X_sub_C_comp_X_add_C (topPoly S b s L) c', h, Polynomial.zero_comp]
  have hdeg := degX_eq_of hbdd hne
  exact ⟨hdeg, by rw [lcX, hdeg, htop]⟩




 
theorem topSum_piece (S : Finset ℕ) (hS : S.Nonempty) (b : ℕ → PathRing0 k)
    (hb : ∀ j ∈ S, b j ≠ 0) {β β' : ℚ} (hββ' : β < β') (c' : k)
    (hcross : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' → ∀ α : ℚ, β < α → α < β' →
      deg0 (b j) + j * (1 - α) ≠ deg0 (b j') + j' * (1 - α)) :
    degX (topSum S b (1 - β') 0) =
        degX (topSum S b (1 - β) c') -
          (rootMultiplicity c' (lcX (topSum S b (1 - β) c')) : ℚ) * (β' - β) ∧
      rootMultiplicity c' (lcX (topSum S b (1 - β) c')) =
        (lcX (topSum S b (1 - β') 0)).natDegree := by
  classical
  
  obtain ⟨jm, hjm, hmax⟩ := S.exists_max_image (fun j => deg0 (b j) + j * (1 - β)) hS
  set L := deg0 (b jm) + jm * (1 - β) with hLdef
  set M := S.filter (fun j => deg0 (b j) + j * (1 - β) = L) with hMdef
  have hMne : M.Nonempty := ⟨jm, Finset.mem_filter.mpr ⟨hjm, rfl⟩⟩
  set j₁ := M.min' hMne with hj₁def
  have hj₁M : j₁ ∈ M := M.min'_mem hMne
  have hj₁S : j₁ ∈ S := (Finset.mem_filter.mp hj₁M).1
  have hj₁L : deg0 (b j₁) + j₁ * (1 - β) = L := (Finset.mem_filter.mp hj₁M).2
  have hj₁min : ∀ j ∈ S, deg0 (b j) + j * (1 - β) = L → j₁ ≤ j := fun j hj hjL =>
    M.min'_le j (Finset.mem_filter.mpr ⟨hj, hjL⟩)
  have hdβ : (0 : ℚ) < β' - β := sub_pos.mpr hββ'
  
  have hcmp : ∀ j ∈ S, deg0 (b j) + j * (1 - β') ≤ deg0 (b j₁) + j₁ * (1 - β') ∧
      (deg0 (b j) + j * (1 - β') = deg0 (b j₁) + j₁ * (1 - β') → j ≤ j₁) := by
    intro j hj
    have key : (deg0 (b j) + j * (1 - β')) - (deg0 (b j₁) + j₁ * (1 - β')) =
        ((deg0 (b j) + j * (1 - β)) - (deg0 (b j₁) + j₁ * (1 - β))) -
          ((j : ℚ) - j₁) * (β' - β) := by ring
    have hmj := hmax j hj
    rcases lt_trichotomy j j₁ with hlt | heq | hgt
    · refine ⟨?_, fun _ => hlt.le⟩
      have hℓj : deg0 (b j) + j * (1 - β) < L := by
        refine lt_of_le_of_ne hmj fun h => ?_
        exact absurd (hj₁min j hj h) (not_le.mpr hlt)
      by_contra hcon
      push Not at hcon
      have hd : (0 : ℚ) < (j₁ : ℚ) - j := sub_pos.mpr (by exact_mod_cast hlt)
      set D₀ := L - (deg0 (b j) + j * (1 - β)) with hD₀
      have hD₀pos : 0 < D₀ := sub_pos.mpr hℓj
      set α₀ := β + D₀ / ((j₁ : ℚ) - j) with hα₀
      have hdα : ((j₁ : ℚ) - j) * (α₀ - β) = D₀ := by
        rw [hα₀, add_sub_cancel_left]
        field_simp
      have h1 : β < α₀ := by
        rw [hα₀]; linarith [div_pos hD₀pos hd]
      have h2 : α₀ < β' := by
        have h3 : D₀ < (β' - β) * ((j₁ : ℚ) - j) := by nlinarith
        have h4 : D₀ / ((j₁ : ℚ) - j) < β' - β := (div_lt_iff₀ hd).mpr h3
        rw [hα₀]; linarith
      apply hcross j hj j₁ hj₁S hlt.ne α₀ h1 h2
      linear_combination hdα - hj₁L
    · subst heq; exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hp : (0 : ℚ) < ((j : ℚ) - j₁) * (β' - β) :=
        mul_pos (sub_pos.mpr (by exact_mod_cast hgt)) hdβ
      have hlt' : deg0 (b j) + j * (1 - β') < deg0 (b j₁) + j₁ * (1 - β') := by
        rw [← hj₁L] at hmj
        linarith
      exact ⟨hlt'.le, fun h => absurd h hlt'.ne⟩
  
  obtain ⟨hdeg, hlc⟩ := topSum_degX_lcX S b hb (1 - β) c' L hmax hj₁S hj₁L
  have hmult : rootMultiplicity c' (lcX (topSum S b (1 - β) c')) = j₁ := by
    rw [hlc, rootMultiplicity_comp_X_sub_C]
    apply natTrailingDegree_eq_of
    · rw [coeff_topPoly, ite_eq_left ⟨hj₁S, hj₁L⟩]; exact lc0_ne_zero (hb j₁ hj₁S)
    · intro n hn
      rw [coeff_topPoly, ite_eq_right]
      rintro ⟨hnS, hnL⟩
      exact absurd (hj₁min n hnS hnL) (not_le.mpr hn)
  
  obtain ⟨hdeg', hlc'⟩ := topSum_degX_lcX S b hb (1 - β') 0 (deg0 (b j₁) + j₁ * (1 - β'))
    (fun j hj => (hcmp j hj).1) hj₁S rfl
  have hnat : (lcX (topSum S b (1 - β') 0)).natDegree = j₁ := by
    rw [hlc', natDegree_comp_X_sub_C]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_topPoly, ite_eq_right]
      rintro ⟨hnS, hnL⟩
      exact absurd ((hcmp n hnS).2 hnL) (not_le.mpr hn)
    · rw [coeff_topPoly, ite_eq_left ⟨hj₁S, rfl⟩]; exact lc0_ne_zero (hb j₁ hj₁S)
  refine ⟨?_, by rw [hmult, hnat]⟩
  rw [hdeg', hdeg, hmult, ← hj₁L]
  ring

end Path
end RationalFibre
