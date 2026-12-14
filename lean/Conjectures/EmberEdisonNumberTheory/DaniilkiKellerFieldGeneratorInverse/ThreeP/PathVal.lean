import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.PP
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Grid
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Poles

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/PathVal.lean
-/

open Polynomial

namespace RationalFibre.ThreeP
open RationalFibre.Path

variable {k : Type*} [Field k]

 

 
noncomputable def piA (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) : PathRing0 k :=
  ∑ i ∈ (Finset.range K).filter (fun i : ℕ => (i : ℚ) < α * m),
    AddMonoidAlgebra.single (1 - (i : ℚ) / m) (c i)

lemma pathPsi_eq_iota (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) :
    pathPsi m c K α =
      iota (piA m c K α) + AddMonoidAlgebra.single (1 - α) (X - Polynomial.C 0) := by
  rw [pathPsi, piA, map_sum, Polynomial.C_0, sub_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (iota_single _ _).symm

lemma evPath_iota_single (π : PathRing0 k) (s : ℚ) (c' : k) (P : Poly2 k) :
    evPath (iota π + AddMonoidAlgebra.single s (X - Polynomial.C c')) P =
      topSum (taylorPath π P).support (taylorPath π P).coeff s c' := by
  rw [evPath_iota_add, eval₂_iota_single]; rfl

lemma topSum_ne_zero {T : Polynomial (PathRing0 k)} (hT : T ≠ 0) (s : ℚ) (c' : k) :
    topSum T.support T.coeff s c' ≠ 0 := by
  classical
  have hS : T.support.Nonempty := Polynomial.nonempty_support_iff.mpr hT
  obtain ⟨jm, hjm, hmax⟩ := T.support.exists_max_image (fun j => deg0 (T.coeff j) + j * s) hS
  have hb : ∀ j ∈ T.support, T.coeff j ≠ 0 := fun j hj => Polynomial.mem_support_iff.mp hj
  have h := (topSum_degX_lcX T.support T.coeff hb s c' (deg0 (T.coeff jm) + jm * s)
    (fun j hj => hmax j hj) hjm rfl).2
  intro h0
  rw [h0] at h
  have hl0 : lcX (0 : PathRing k) = 0 := by simp [lcX]
  rw [hl0] at h
  have hg : topPoly T.support T.coeff s (deg0 (T.coeff jm) + jm * s) = 0 := by
    rw [← comp_X_sub_C_comp_X_add_C (topPoly _ _ _ _) c', ← h, zero_comp]
  have h1 := coeff_topPoly T.support T.coeff s (deg0 (T.coeff jm) + jm * s) jm
  rw [hg, coeff_zero, ite_eq_left ⟨hjm, rfl⟩] at h1
  exact lc0_ne_zero (hb jm hjm) h1.symm

lemma taylorPath_add (π δ : PathRing0 k) (P : Poly2 k) :
    taylorPath (π + δ) P = Polynomial.aeval (X + Polynomial.C δ) (taylorPath π P) := by
  have h : ((Polynomial.aeval (X + Polynomial.C δ)).restrictScalars k).comp
      (MvPolynomial.aeval ![Polynomial.C (AddMonoidAlgebra.single (1 : ℚ) (1 : k)),
        Polynomial.C π + X]) =
      MvPolynomial.aeval ![Polynomial.C (AddMonoidAlgebra.single (1 : ℚ) (1 : k)),
        Polynomial.C (π + δ) + X] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      AlgHom.restrictScalars_apply]
    fin_cases i
    · show (Polynomial.aeval (X + Polynomial.C δ)) (Polynomial.C _) = Polynomial.C _
      rw [Polynomial.aeval_C, Polynomial.algebraMap_eq]
    · show (Polynomial.aeval (X + Polynomial.C δ)) (Polynomial.C π + X) =
        Polynomial.C (π + δ) + X
      rw [map_add, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq,
        Polynomial.C_add]
      ring
  exact (congrArg (fun φ => φ P) h).symm

 
theorem evPath_pathPsi_ne_zero {m : ℕ} {c : ℕ → k} {K : ℕ} {P : Poly2 k} {α₀ : ℚ}
    (h₀ : evPath (pathPsi m c K α₀) P ≠ 0) (α : ℚ) : evPath (pathPsi m c K α) P ≠ 0 := by
  rw [pathPsi_eq_iota, evPath_iota_single] at h₀ ⊢
  apply topSum_ne_zero
  intro hT
  apply h₀
  have : taylorPath (piA m c K α₀) P = 0 := by
    rw [show piA m c K α₀ = piA m c K α + (piA m c K α₀ - piA m c K α) by abel, taylorPath_add,
      hT, map_zero]
  rw [this]
  simp [topSum]

 

 
structure QVal (R : Type*) [CommRing R] where
  g : R → ℚ
  mul : ∀ P Q : R, P ≠ 0 → Q ≠ 0 → g (P * Q) = g P + g Q
  add : ∀ P Q : R, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 → min (g P) (g Q) ≤ g (P + Q)
  one : g 1 = 0

section Ext

variable {R L : Type*} [CommRing R] [Nontrivial R] [Field L] (ι : R →+* L) (V : QVal R)

 
noncomputable def qfun (z : L) : ℚ := by
  classical
  exact if h : ∃ P Q : R, Q ≠ 0 ∧ z * ι Q = ι P then
    V.g h.choose - V.g h.choose_spec.choose else 0

 
noncomputable def efun (z : L) : WithTop ℚ := by
  classical
  exact if z = 0 then ⊤ else ((qfun ι V z : ℚ) : WithTop ℚ)

variable {ι V}

lemma qfun_eq (hinj : Function.Injective ι) {z : L} (hz : z ≠ 0) {P Q : R} (hQ : Q ≠ 0)
    (h : z * ι Q = ι P) : qfun ι V z = V.g P - V.g Q := by
  classical
  have hex : ∃ P Q : R, Q ≠ 0 ∧ z * ι Q = ι P := ⟨P, Q, hQ, h⟩
  simp only [qfun, dif_pos hex]
  set P' := hex.choose
  set Q' := hex.choose_spec.choose
  have hQ' : Q' ≠ 0 := hex.choose_spec.choose_spec.1
  have h' : z * ι Q' = ι P' := hex.choose_spec.choose_spec.2
  have hιQ : ι Q ≠ 0 := fun h0 => hQ (hinj (h0.trans (map_zero ι).symm))
  have hιQ' : ι Q' ≠ 0 := fun h0 => hQ' (hinj (h0.trans (map_zero ι).symm))
  have hP : P ≠ 0 := by rintro rfl; rw [map_zero] at h; exact mul_ne_zero hz hιQ h
  have hP' : P' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h'; exact mul_ne_zero hz hιQ' h'
  have hprod : P * Q' = P' * Q := by
    apply hinj
    rw [map_mul, map_mul, ← h, ← h']; ring
  have hg := congrArg V.g hprod
  rw [V.mul _ _ hP hQ', V.mul _ _ hP' hQ] at hg
  linarith

variable (hinj : Function.Injective ι) (hgen : ∀ z : L, ∃ P Q : R, Q ≠ 0 ∧ z * ι Q = ι P)
include hinj hgen

lemma efun_mul (x y : L) : efun ι V (x * y) = efun ι V x + efun ι V y := by
  classical
  by_cases hx : x = 0
  · simp [efun, hx]
  by_cases hy : y = 0
  · simp [efun, hy]
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hgen x
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hgen y
  have hιQ₁ : ι Q₁ ≠ 0 := fun h0 => hQ₁ (hinj (h0.trans (map_zero ι).symm))
  have hιQ₂ : ι Q₂ ≠ 0 := fun h0 => hQ₂ (hinj (h0.trans (map_zero ι).symm))
  have hP₁ : P₁ ≠ 0 := by rintro rfl; rw [map_zero] at h₁; exact mul_ne_zero hx hιQ₁ h₁
  have hP₂ : P₂ ≠ 0 := by rintro rfl; rw [map_zero] at h₂; exact mul_ne_zero hy hιQ₂ h₂
  have hQ12 : Q₁ * Q₂ ≠ 0 := fun h0 => mul_ne_zero hιQ₁ hιQ₂ (by rw [← map_mul, h0, map_zero])
  simp only [efun, hx, hy, mul_ne_zero hx hy, if_false]
  rw [qfun_eq hinj hx hQ₁ h₁, qfun_eq hinj hy hQ₂ h₂,
    qfun_eq hinj (mul_ne_zero hx hy) (P := P₁ * P₂) (Q := Q₁ * Q₂) hQ12
      (by rw [map_mul, map_mul, ← h₁, ← h₂]; ring),
    V.mul _ _ hP₁ hP₂, V.mul _ _ hQ₁ hQ₂, ← WithTop.coe_add]
  congr 1; ring

lemma efun_add (x y : L) : min (efun ι V x) (efun ι V y) ≤ efun ι V (x + y) := by
  classical
  by_cases hx : x = 0
  · simp [efun, hx]
  by_cases hy : y = 0
  · simp [efun, hy]
  by_cases hxy : x + y = 0
  · simp [efun, hxy]
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hgen x
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hgen y
  have hιQ₁ : ι Q₁ ≠ 0 := fun h0 => hQ₁ (hinj (h0.trans (map_zero ι).symm))
  have hιQ₂ : ι Q₂ ≠ 0 := fun h0 => hQ₂ (hinj (h0.trans (map_zero ι).symm))
  have hP₁ : P₁ ≠ 0 := by rintro rfl; rw [map_zero] at h₁; exact mul_ne_zero hx hιQ₁ h₁
  have hP₂ : P₂ ≠ 0 := by rintro rfl; rw [map_zero] at h₂; exact mul_ne_zero hy hιQ₂ h₂
  have hne : ∀ A B : R, ι A ≠ 0 → ι B ≠ 0 → A * B ≠ 0 := fun A B hA hB h0 =>
    mul_ne_zero hA hB (by rw [← map_mul, h0, map_zero])
  have hιP₁ : ι P₁ ≠ 0 := by rw [← h₁]; exact mul_ne_zero hx hιQ₁
  have hιP₂ : ι P₂ ≠ 0 := by rw [← h₂]; exact mul_ne_zero hy hιQ₂
  have hsum : ι (P₁ * Q₂ + P₂ * Q₁) = (x + y) * ι (Q₁ * Q₂) := by
    rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring
  have hsum0 : P₁ * Q₂ + P₂ * Q₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hsum
    exact mul_ne_zero hxy (by rw [map_mul]; exact mul_ne_zero hιQ₁ hιQ₂) hsum.symm
  simp only [efun, hx, hy, hxy, if_false]
  rw [qfun_eq hinj hx hQ₁ h₁, qfun_eq hinj hy hQ₂ h₂,
    qfun_eq hinj hxy (P := P₁ * Q₂ + P₂ * Q₁) (Q := Q₁ * Q₂) (hne _ _ hιQ₁ hιQ₂) hsum.symm,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  have h3 := V.add _ _ (hne _ _ hιP₁ hιQ₂) (hne _ _ hιP₂ hιQ₁) hsum0
  rw [V.mul _ _ hP₁ hQ₂, V.mul _ _ hP₂ hQ₁] at h3
  rw [V.mul _ _ hQ₁ hQ₂]
  rcases le_total (V.g P₁ - V.g Q₁) (V.g P₂ - V.g Q₂) with h | h
  · rw [min_eq_left h]
    rw [min_eq_left (by linarith)] at h3
    linarith
  · rw [min_eq_right h]
    rw [min_eq_right (by linarith)] at h3
    linarith

 
noncomputable def extVal : AddValuation L (WithTop ℚ) :=
  AddValuation.of (efun ι V) (by simp [efun])
    (by
      classical
      have h1 : qfun ι V (1 : L) = 0 := by
        rw [qfun_eq hinj one_ne_zero (P := 1) (Q := 1) one_ne_zero (by simp), sub_self]
      simp [efun, h1])
    (efun_add hinj hgen) (efun_mul hinj hgen)


lemma extVal_apply (z : L) (hz : z ≠ 0) :
    extVal (V := V) hinj hgen z = ((qfun ι V z : ℚ) : WithTop ℚ) := by
  classical
  show efun ι V z = _
  simp [efun, hz]

end Ext

 

 
theorem L2_affine {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) (F : Poly2 k) {N : ℕ} (hN : 0 < N)
    (hden : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) F, ∃ z : ℤ, x * N = z)
    {i : ℕ} (hi : i < K * N)
    (hF : evPath (pathPsi m c K ((i : ℚ) / (m * N))) F ≠ 0)
    {α : ℚ} (hα1 : (i : ℚ) / (m * N) < α) (hα2 : α ≤ ((i + 1 : ℕ) : ℚ) / (m * N)) :
    ordPath m c K α F = ordPath m c K ((i : ℚ) / (m * N)) F -
      (rootMultiplicity (cstar c N i) (lcPath m c K ((i : ℚ) / (m * N)) F) : ℚ) *
        (α - (i : ℚ) / (m * N)) := by
  have hk0 : i / N < K := (Nat.div_lt_iff_lt_mul hN).mpr hi
  have ht : i % N < N := Nat.mod_lt i hN
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hi' : (i : ℚ) = N * ((i / N : ℕ) : ℚ) + ((i % N : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod i N).symm
  have hβm : (i : ℚ) / (m * N) * m = ((i / N : ℕ) : ℚ) + ((i % N : ℕ) : ℚ) / N := by
    rw [hi']; field_simp; try ring
  have hβ'm : ((i + 1 : ℕ) : ℚ) / (m * N) * m =
      ((i / N : ℕ) : ℚ) + (((i % N : ℕ) : ℚ) + 1) / N := by
    push_cast; rw [hi']; field_simp; try ring
  set π := piB m c (i / N) with hπ
  set β := (i : ℚ) / (m * N) with hβ
  set β' := ((i + 1 : ℕ) : ℚ) / (m * N) with hβ'
  
  set f := α * m - ((i / N : ℕ) : ℚ) with hf
  have hf0 : 0 < f := by
    have h1 : β * m < α * m := mul_lt_mul_of_pos_right hα1 hmq
    have h2 : (0 : ℚ) ≤ ((i % N : ℕ) : ℚ) / N := by positivity
    rw [hf]; linarith
  have hf1 : f ≤ 1 := by
    have h1 : α * m ≤ β' * m := mul_le_mul_of_nonneg_right hα2 hmq.le
    have h2 : (((i % N : ℕ) : ℚ) + 1) / N ≤ 1 := by
      rw [div_le_one hNq]
      have : ((i % N : ℕ) : ℚ) + 1 ≤ N := by exact_mod_cast ht
      exact this
    rw [hf]; linarith
  have hψα : pathPsi m c K α = iota π + AddMonoidAlgebra.single (1 - α) (X - Polynomial.C 0) :=
    pathPsi_mid c hk0 hf0 hf1 (by rw [hf]; ring)
  have hψ : pathPsi m c K β =
      iota π + AddMonoidAlgebra.single (1 - β) (X - Polynomial.C (cstar c N i)) := by
    unfold cstar
    by_cases ht0 : i % N = 0
    · rw [ite_eq_left ht0]
      apply pathPsi_left hm c hk0
      rw [hβm, ht0]; simp
    · rw [ite_eq_right ht0]
      have htpos : (0 : ℚ) < ((i % N : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      exact pathPsi_mid c hk0 (div_pos htpos hNq)
        (by rw [div_le_one hNq]; exact_mod_cast ht.le) hβm
  set T := taylorPath π F with hT
  have e1 : evPath (pathPsi m c K β) F = topSum T.support T.coeff (1 - β) (cstar c N i) := by
    rw [hψ, evPath_iota_add, eval₂_iota_single]; rfl
  have e2 : evPath (pathPsi m c K α) F = topSum T.support T.coeff (1 - α) 0 := by
    rw [hψα, evPath_iota_add, eval₂_iota_single]; rfl
  have hS : T.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hF
    rw [e1, topSum, h, Finset.sum_empty]
  have hb : ∀ j ∈ T.support, T.coeff j ≠ 0 := fun j hj => Polynomial.mem_support_iff.mp hj
  have hcross : ∀ j ∈ T.support, ∀ j' ∈ T.support, j ≠ j' → ∀ α' : ℚ, β < α' → α' < α →
      deg0 (T.coeff j) + j * (1 - α') ≠ deg0 (T.coeff j') + j' * (1 - α') := by
    intro j hj j' hj' hne α' h1 h2 heq
    obtain ⟨z, hz⟩ := hden (i / N) hk0 α' (mem_crossings hj hj' hne heq)
    exact no_grid_point hm hN hz h1 (lt_of_lt_of_le h2 hα2)
  have := topSum_piece T.support hS T.coeff hb hα1 (cstar c N i) hcross
  simp only [ordPath, lcPath, e1, e2]
  exact this.1

 

 
noncomputable def pcoef (m : ℕ) (c : ℕ → k) (α : ℚ) : k :=
  if ((⌊α * m⌋₊ : ℕ) : ℚ) = α * m then c ⌊α * m⌋₊ else 0

lemma cstar_eq_pcoef {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (c : ℕ → k) (i : ℕ) :
    cstar c N i = pcoef m c ((i : ℚ) / (m * N)) := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hx : (i : ℚ) / (m * N) * m = (i : ℚ) / N := by field_simp
  unfold cstar pcoef
  rw [hx]
  by_cases h : i % N = 0
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    have hiq : (i : ℚ) / N = (q : ℚ) := by rw [hq]; push_cast; field_simp
    rw [ite_eq_left h, hiq, Nat.floor_natCast, ite_eq_left rfl, hq, Nat.mul_div_cancel_left q hN]
  · rw [ite_eq_right h, ite_eq_right]
    intro heq
    apply h
    have h2 : (i : ℚ) = (⌊(i : ℚ) / N⌋₊ : ℚ) * N := by rw [heq]; field_simp
    have h3 : i = ⌊(i : ℚ) / N⌋₊ * N := by exact_mod_cast h2
    rw [h3, Nat.mul_mod_left]

 
theorem ordPath_right {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) (P : Poly2 k)
    (hP : ∀ α, evPath (pathPsi m c K α) P ≠ 0) {α : ℚ} (h0 : 0 ≤ α) (h1 : α < (K : ℚ) / m) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ δ, 0 ≤ δ → δ ≤ ε →
      ordPath m c K (α + δ) P =
        ordPath m c K α P - (rootMultiplicity (pcoef m c α) (lcPath m c K α P) : ℚ) * δ := by
  obtain ⟨N, hN, hdP, -, i, -, rfl⟩ := exists_grid_through hm c K P P h0 h1.le
  have hmN : (0 : ℚ) < m * N := by positivity
  have hiKN : i < K * N := by
    have : (i : ℚ) < K * N := by
      have := h1
      rw [div_lt_div_iff₀ hmN (by exact_mod_cast hm : (0 : ℚ) < m)] at this
      have hmq : (0 : ℚ) < m := by exact_mod_cast hm
      nlinarith
    exact_mod_cast this
  refine ⟨1 / (m * N), by positivity, fun δ hδ0 hδ1 => ?_⟩
  rcases eq_or_lt_of_le hδ0 with hδ | hδ
  · rw [← hδ]; simp
  have := L2_affine hm c K P hN hdP hiKN (hP _) (α := (i : ℚ) / (m * N) + δ) (by linarith)
    (by
      have e : ((i + 1 : ℕ) : ℚ) / (m * N) = (i : ℚ) / (m * N) + 1 / (m * N) := by
        push_cast; field_simp
      rw [e]; linarith)
  rw [this, cstar_eq_pcoef hm hN]
  ring

 
theorem ordPath_gridAffine {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) (P : Poly2 k) {N : ℕ}
    (hN : 0 < N) (hden : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) P, ∃ z : ℤ, x * N = z)
    (hP : ∀ α, evPath (pathPsi m c K α) P ≠ 0) :
    GridAffine (fun α => ordPath m c K α P) ((m : ℚ) * N) (K * N) := by
  intro i hi α h1 h2
  have hmN : (0 : ℚ) < m * N := by positivity
  have e : ((i : ℚ) + 1) / (m * N) = ((i + 1 : ℕ) : ℚ) / (m * N) := by push_cast; ring
  simp only
  rw [e] at h2 ⊢
  have hend := L2_affine hm c K P hN hden hi (hP _) (α := ((i + 1 : ℕ) : ℚ) / (m * N))
    (by apply div_lt_div_of_pos_right _ hmN; exact_mod_cast Nat.lt_succ_self i) le_rfl
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; ring
  · rw [L2_affine hm c K P hN hden hi (hP _) h h2, hend]
    have e2 : ((i + 1 : ℕ) : ℚ) / (m * N) - (i : ℚ) / (m * N) = 1 / (m * N) := by
      push_cast; field_simp; ring
    rw [e2]
    field_simp
    ring

 
lemma ordPath_C (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) {a : k} (ha : a ≠ 0) :
    ordPath m c K α (MvPolynomial.C a) = 0 := by
  have e : evPath (pathPsi m c K α) (MvPolynomial.C a) =
      AddMonoidAlgebra.single (0 : ℚ) (Polynomial.C a) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  rw [ordPath, e]
  apply degX_eq_of (bdd_single_zero _)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  exact Polynomial.C_ne_zero.mpr ha

end RationalFibre.ThreeP
