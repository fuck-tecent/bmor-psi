import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.PathVPath
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Residue

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Chain.lean
-/

open Polynomial

namespace RationalFibre.ThreeP
open RationalFibre.Path

variable {k : Type*} [Field k]


 

lemma gcd_red {A B lcP lcQ p : k[X]} {n : ℕ} (hQ0 : lcQ ≠ 0)
    (heq : hom B n lcP lcQ = p * hom A n lcP lcQ) :
    ∃ g N D : k[X], g ≠ 0 ∧ lcP = g * N ∧ lcQ = g * D ∧ IsCoprime N D ∧
      hom B n N D = p * hom A n N D := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g, g = GCDMonoid.gcd lcP lcQ := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := fun h0 => hQ0 ((gcd_eq_zero_iff lcP lcQ).1 (hgdef ▸ h0)).2
  have hgP : g * (lcP / g) = lcP := by
    rw [hgdef]; exact EuclideanDomain.mul_div_cancel' (hgdef ▸ hg0) (gcd_dvd_left lcP lcQ)
  have hgQ : g * (lcQ / g) = lcQ := by
    rw [hgdef]; exact EuclideanDomain.mul_div_cancel' (hgdef ▸ hg0) (gcd_dvd_right lcP lcQ)
  refine ⟨g, lcP / g, lcQ / g, hg0, hgP.symm, hgQ.symm, by rw [hgdef]; exact isCoprime_div_gcd_div_gcd hQ0, ?_⟩
  have e : hom B n (g * (lcP / g)) (g * (lcQ / g)) = p * hom A n (g * (lcP / g)) (g * (lcQ / g)) := by
    rw [hgP, hgQ]; exact heq
  rw [hom_smul, hom_smul] at e
  have hgn : g ^ n ≠ 0 := pow_ne_zero n hg0
  apply mul_left_cancel₀ hgn
  rw [e]
  ring

lemma lin_of_root {p : k[X]} (hp : p.natDegree = 1) {z : k} (hz : p.IsRoot z) :
    ∃ l : k, l ≠ 0 ∧ p = C l * (X - C z) := by
  have h1 := eq_X_add_C_of_natDegree_le_one hp.le
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hl : p.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hp0
    rwa [leadingCoeff, hp] at this
  refine ⟨p.coeff 1, hl, ?_⟩
  have h2 : eval z (C (p.coeff 1) * X + C (p.coeff 0)) = 0 := by
    rw [← h1]
    exact hz
  simp only [eval_add, eval_mul, eval_C, eval_X] at h2
  have h3 : p.coeff 0 = -(p.coeff 1 * z) := by linear_combination h2
  conv_lhs => rw [h1]
  rw [h3, C_neg, C_mul]
  ring

 

lemma bdd_single (e : ℚ) (θ : Polynomial k) : Bdd (AddMonoidAlgebra.single e θ) e := by
  intro e' he
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (ne_of_lt he)]

lemma coeff_single_same (e : ℚ) (θ : Polynomial k) : (AddMonoidAlgebra.single e θ).coeff e = θ := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

lemma ordPath_X0 (m : ℕ) (c : ℕ → k) (K : ℕ) (α : ℚ) :
    ordPath m c K α (MvPolynomial.X 0) = 1 := by
  rw [ordPath, evPath_X0, xpow]
  exact degX_eq_of (bdd_single 1 1) (by rw [coeff_single_same]; exact one_ne_zero)

lemma iota_C' (a : k) : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C a) = algebraMap k (FunField k) a := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma nonconst_of_keller {F G : Poly2 k} (hK : IsKeller F G) :
    0 < F.totalDegree ∧ 0 < G.totalDegree := by
  constructor
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    apply jac_ne_zero_of_isKeller hK
    rw [h0, jac_C_left]
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    apply jac_ne_zero_of_isKeller hK
    rw [h0, jac_C_right]

lemma degX_chart_F {m : ℕ} {c : ℕ → k} {K : ℕ} {F : Poly2 k}
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) F).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) F).coeff 0 ≠ Polynomial.C a) :
    degX (evPath (chartPsi m c K) F) = 0 :=
  degX_eq_of hP (by have := hp 0; rwa [Polynomial.C_0] at this)

section Chart

variable [CharZero k] {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ)
  (hnz0 : ∀ P : Poly2 k, P ≠ 0 → evPath (chartPsi m c K) P ≠ 0)

lemma pathVal_pow (α : ℚ) {z : FunField k} (hz : z ≠ 0) (n : ℕ) :
    pathVal hm c K hnz0 α (z ^ n) = n * pathVal hm c K hnz0 α z := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one (algebraMap (Poly2 k) (FunField k)),
      pathVal_poly hm c K hnz0 α one_ne_zero, ordPath_one, neg_zero]
  | succ n ih =>
    rw [pow_succ, pathVal_mul hm c K hnz0 α (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

include hm in
 
theorem upos_of_PP {F G : Poly2 k} (hK : IsKeller F G)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) F).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) F).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) G)) :
    ∀ α : ℚ, 0 ≤ α → α < (K : ℚ) / m → 0 < ordPath m c K α F := by
  obtain ⟨⟨-, -⟩, h2, h3, h4, -⟩ := lemmaPP_keller hK hm K c hP hp hQ
  obtain ⟨hdF, hdG⟩ := nonconst_of_keller hK
  have hdFq : (0 : ℚ) < F.totalDegree := by exact_mod_cast hdF
  have hdGq : (0 : ℚ) < G.totalDegree := by exact_mod_cast hdG
  have hend : ordPath m c K ((K : ℚ) / m) F = 0 := by
    rw [ordPath, pathPsi_end hm]
    exact degX_chart_F hP hp
  intro α h0 h1
  rcases lt_or_ge α (ppXStar m c K F G) with hα | hα
  · have hb := h2 α h0 hα
    have hr := h3 α h0 hα.le
    have hx2 : ppXStar m c K F G < 2 := by
      unfold ppXStar
      have : 0 < degX (evPath (chartPsi m c K) G) * ((F.totalDegree : ℚ) + G.totalDegree) /
          G.totalDegree := div_pos (mul_pos hQ (by positivity)) hdGq
      linarith
    by_contra hneg
    push Not at hneg
    have h5 : ordPath m c K α G * F.totalDegree ≤ 0 := by
      rw [hr]
      exact mul_nonpos_of_nonpos_of_nonneg hneg hdGq.le
    have hG0 : ordPath m c K α G ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hc hdFq
      linarith
    linarith
  · obtain ⟨e1, e2⟩ := h4 α hα h1.le
    obtain ⟨e3, e4⟩ := h4 _ (hα.trans h1.le) le_rfl
    rw [hend] at e3
    linarith

 
theorem chain {F G : Poly2 k} (hK : IsKeller F G) {s : FunField k} (h : IsPureTwo k ((algebraMap (Poly2 k) (FunField k)) F) s)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) F).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) F).coeff 0 ≠ Polynomial.C a)
    (hQ : 0 < degX (evPath (chartPsi m c K) G))
    {α₁ : ℚ} (hx1 : ppXStar m c K F G < α₁) (hα1E : α₁ < (K : ℚ) / m)
    (hζ : ∀ z : FunField k, z ≠ 0 →
      zeta h z = ((pathVal hm c K hnz0 α₁ z / ordPath m c K α₁ F : ℚ) : WithTop ℚ))
    {a : Option k} {ε : ℚ} (hε : 0 < ε)
    (hcl : ∀ α, α₁ < α → α ≤ α₁ + ε → inClass s (pathV hm c K hnz0 α) a)
    {d : ℕ} (hzx : zeta h ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0)) = ((-(d : ℚ) : ℚ) : WithTop ℚ))
    {A B : k[X]}
    (hAB : ((-(d : ℚ) : ℚ) : WithTop ℚ) <
      zeta h ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0) * evT k s B - ((algebraMap (Poly2 k) (FunField k)) F) ^ d * evT k s A)) :
    ∃ N D : k[X], ∃ l c' : k, l ≠ 0 ∧ IsCoprime N D ∧
      (∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * N - C r0 * D ≠ 0) ∧
      hom B (max A.natDegree B.natDegree) N D =
        (C l * (X - C c')) ^ d * hom A (max A.natDegree B.natDegree) N D ∧
      AtPt N D c' a := by
  classical
  obtain ⟨⟨hx0, -⟩, -, -, h4, h5⟩ := lemmaPP_keller hK hm K c hP hp hQ
  have hα0 : 0 ≤ α₁ := hx0.trans hx1.le
  have hF0 : F ≠ 0 := by
    intro h0
    apply hp 0
    rw [h0, map_zero (evPath (chartPsi m c K)), Polynomial.C_0]
    rfl
  have hoF : 0 < ordPath m c K α₁ F := upos_of_PP hm c K hK hP hp hQ α₁ hα0 hα1E
  
  have hdeg1 : (lcPath m c K α₁ F).natDegree = 1 := h5 α₁ hx1 hα1E.le
  obtain ⟨ε₀, hε₀, hr0⟩ :=
    ordPath_right hm c K F (evPath_ne_zero_all hm c K hnz0 hF0) hα0 hα1E
  have hδ₀pos : 0 < min ε₀ ((K : ℚ) / m - α₁) := lt_min hε₀ (by linarith)
  have hslope := hr0 _ hδ₀pos.le (min_le_left _ _)
  obtain ⟨a1, a2⟩ := h4 α₁ hx1.le hα1E.le
  obtain ⟨b1, b2⟩ := h4 (α₁ + min ε₀ ((K : ℚ) / m - α₁)) (by linarith)
    (by linarith [min_le_right ε₀ ((K : ℚ) / m - α₁)])
  have hmult : (rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ F) : ℚ) = 1 := by
    have e : (rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ F) : ℚ) *
        min ε₀ ((K : ℚ) / m - α₁) = 1 * min ε₀ ((K : ℚ) / m - α₁) := by linarith
    exact mul_right_cancel₀ hδ₀pos.ne' e
  have hp0 : lcPath m c K α₁ F ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg1
    exact zero_ne_one hdeg1
  have hroot : (lcPath m c K α₁ F).IsRoot (pcoef m c α₁) := by
    rw [← rootMultiplicity_pos hp0]
    have : rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ F) = 1 := by exact_mod_cast hmult
    omega
  obtain ⟨l, hl, hpl⟩ := lin_of_root hdeg1 hroot
  
  obtain ⟨oF, hoFe⟩ : ∃ x, ordPath m c K α₁ F = x := ⟨_, rfl⟩
  rw [hoFe] at hoF
  have hoF0 : oF ≠ 0 := hoF.ne'
  have hζ' : ∀ z : FunField k, z ≠ 0 →
      zeta h z = ((pathVal hm c K hnz0 α₁ z / oF : ℚ) : WithTop ℚ) := by
    intro z hz
    rw [hζ z hz, hoFe]
  have hvz : ∀ z : FunField k, z ≠ 0 → ∀ r : ℚ, zeta h z = ((r : ℚ) : WithTop ℚ) →
      pathVal hm c K hnz0 α₁ z = r * oF := by
    intro z hz r hr
    rw [hζ' z hz, WithTop.coe_eq_coe] at hr
    rw [← hr]
    field_simp
  have hvlt : ∀ z : FunField k, z ≠ 0 → ∀ r : ℚ, ((r : ℚ) : WithTop ℚ) < zeta h z →
      r * oF < pathVal hm c K hnz0 α₁ z := by
    intro z hz r hr
    rw [hζ' z hz, WithTop.coe_lt_coe, lt_div_iff₀ hoF] at hr
    exact hr
  
  have hoFd : oF * d = 1 := by
    have := hvz _ (iota_ne_zero (MvPolynomial.X_ne_zero 0)) _ hzx
    rw [pathVal_poly hm c K hnz0 α₁ (MvPolynomial.X_ne_zero 0), ordPath_X0] at this
    linear_combination this
  
  have hs0 : s ≠ 0 :=
    (AddValuation.ne_top_iff (zeta h)).mp (by rw [zeta_t h]; exact WithTop.zero_ne_top)
  obtain ⟨P₀, Q₀, hQ₀, hPQ₀⟩ := ff_gen s
  have hP₀ := num_ne_zero hs0 hQ₀ hPQ₀
  have hvs : pathVal hm c K hnz0 α₁ s = 0 := by
    rw [hvz s hs0 0 (by rw [zeta_t h]; rfl), zero_mul]
  obtain ⟨q, hqQ⟩ : ∃ x, ordPath m c K α₁ Q₀ = x := ⟨_, rfl⟩
  have hqP : ordPath m c K α₁ P₀ = q := by
    have := pathVal_frac hm c K hnz0 α₁ hs0 hQ₀ hPQ₀
    rw [hvs, hqQ] at this
    linarith
  have hEP : evPath (pathPsi m c K α₁) P₀ ≠ 0 := evPath_ne_zero_all hm c K hnz0 hP₀ α₁
  have hEQ : evPath (pathPsi m c K α₁) Q₀ ≠ 0 := evPath_ne_zero_all hm c K hnz0 hQ₀ α₁
  have hbP : Bdd (evPath (pathPsi m c K α₁) P₀) q := by
    rw [← hqP]
    exact bdd_degX _
  have hbQ : Bdd (evPath (pathPsi m c K α₁) Q₀) q := by
    rw [← hqQ]
    exact bdd_degX _
  have hbF : Bdd (evPath (pathPsi m c K α₁) F) oF := by
    rw [← hoFe]
    exact bdd_degX _
  obtain ⟨lcP, hlcP⟩ : ∃ x, (evPath (pathPsi m c K α₁) P₀).coeff q = x := ⟨_, rfl⟩
  obtain ⟨lcQ, hlcQ⟩ : ∃ x, (evPath (pathPsi m c K α₁) Q₀).coeff q = x := ⟨_, rfl⟩
  have hlcPP : lcPath m c K α₁ P₀ = lcP := by
    rw [← hlcP, ← hqP]
    rfl
  have hlcQQ : lcPath m c K α₁ Q₀ = lcQ := by
    rw [← hlcQ, ← hqQ]
    rfl
  have hlcP0 : lcP ≠ 0 := by
    rw [← hlcPP]
    exact lcX_ne_zero hEP
  have hlcQ0 : lcQ ≠ 0 := by
    rw [← hlcQQ]
    exact lcX_ne_zero hEQ
  have hpF : (evPath (pathPsi m c K α₁) F).coeff oF = lcPath m c K α₁ F := by
    rw [← hoFe]
    rfl
  
  have hcomb : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) →
      MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀ ≠ 0 ∧
      ordPath m c K α₁ (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) = q ∧
      C r1 * lcP - C r0 * lcQ ≠ 0 ∧
      lcPath m c K α₁ (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) =
        C r1 * lcP - C r0 * lcQ := by
    intro r0 r1 hr
    have hιR : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) =
        (algebraMap k (FunField k) r1 * s - algebraMap k (FunField k) r0) * (algebraMap (Poly2 k) (FunField k)) Q₀ := by
      rw [map_sub, map_mul, map_mul, ← hPQ₀, iota_C', iota_C']
      ring
    have hζw : zeta h (algebraMap k (FunField k) r1 * s - algebraMap k (FunField k) r0) = 0 := by
      by_cases hr1 : r1 = 0
      · have hr0 : r0 ≠ 0 := hr.resolve_right (not_not.mpr hr1)
        rw [hr1, map_zero, zero_mul, zero_sub, AddValuation.map_neg, zeta_const h hr0]
      · have e1 : r1 * (r0 / r1) = r0 := by field_simp
        have e : algebraMap k (FunField k) r1 * s - algebraMap k (FunField k) r0 =
            algebraMap k (FunField k) r1 * (s - algebraMap k (FunField k) (r0 / r1)) := by
          rw [mul_sub, ← map_mul, e1]
        rw [e, AddValuation.map_mul, zeta_const h hr1, zeta_t_sub h, add_zero]
    have hw0 : algebraMap k (FunField k) r1 * s - algebraMap k (FunField k) r0 ≠ 0 := by
      intro h0
      rw [h0, AddValuation.map_zero] at hζw
      exact WithTop.top_ne_zero hζw
    have hvw : pathVal hm c K hnz0 α₁
        (algebraMap k (FunField k) r1 * s - algebraMap k (FunField k) r0) = 0 := by
      rw [hvz _ hw0 0 (by rw [hζw]; rfl), zero_mul]
    have hιR0 : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) ≠ 0 := by
      rw [hιR]
      exact mul_ne_zero hw0 (iota_ne_zero hQ₀)
    have hR0 : MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀ ≠ 0 := fun h0 =>
      hιR0 (by rw [h0, map_zero])
    have hoR : ordPath m c K α₁ (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) = q := by
      have e1 := pathVal_poly hm c K hnz0 α₁ hR0
      rw [hιR, pathVal_mul hm c K hnz0 α₁ hw0 (iota_ne_zero hQ₀), hvw,
        pathVal_poly hm c K hnz0 α₁ hQ₀, hqQ] at e1
      linarith
    obtain ⟨-, hcoef⟩ := evPath_comb (pathPsi m c K α₁) r0 r1 P₀ Q₀ hbP hbQ
    rw [hlcP, hlcQ] at hcoef
    have hER := evPath_ne_zero_all hm c K hnz0 hR0 α₁
    have hlcR : lcPath m c K α₁ (MvPolynomial.C r1 * P₀ - MvPolynomial.C r0 * Q₀) =
        C r1 * lcP - C r0 * lcQ := by
      rw [← hcoef, ← hoR]
      rfl
    refine ⟨hR0, hoR, ?_, hlcR⟩
    rw [← hlcR]
    exact lcX_ne_zero hER
  
  have htop : hom B (max A.natDegree B.natDegree) lcP lcQ =
      (lcPath m c K α₁ F) ^ d * hom A (max A.natDegree B.natDegree) lcP lcQ := by
    have hιhom : ∀ C' : k[X], C'.natDegree ≤ max A.natDegree B.natDegree →
        (algebraMap (Poly2 k) (FunField k)) (hom C' (max A.natDegree B.natDegree) P₀ Q₀) =
          (algebraMap (Poly2 k) (FunField k)) Q₀ ^ (max A.natDegree B.natDegree) * evT k s C' := by
      intro C' hC'
      have e := hom_map (IsScalarTower.toAlgHom k (Poly2 k) (FunField k)) C'
        (max A.natDegree B.natDegree) P₀ Q₀
      simp only [IsScalarTower.coe_toAlgHom'] at e
      rw [e, ← hPQ₀]
      have e2 := hom_smul C' (max A.natDegree B.natDegree) ((algebraMap (Poly2 k) (FunField k)) Q₀) s 1
      rw [mul_one, mul_comm ((algebraMap (Poly2 k) (FunField k)) Q₀) s] at e2
      rw [e2, hom_one C' hC', aeval_def]
      rfl
    have hιW : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0 * hom B (max A.natDegree B.natDegree) P₀ Q₀ -
        F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀) =
        (algebraMap (Poly2 k) (FunField k)) Q₀ ^ (max A.natDegree B.natDegree) *
          ((algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0) * evT k s B - ((algebraMap (Poly2 k) (FunField k)) F) ^ d * evT k s A) := by
      rw [map_sub, map_mul, map_mul, map_pow, hιhom B (le_max_right _ _),
        hιhom A (le_max_left _ _)]
      ring
    have hzero : (evPath (pathPsi m c K α₁) (MvPolynomial.X 0 *
        hom B (max A.natDegree B.natDegree) P₀ Q₀ -
        F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀)).coeff
          (1 + (max A.natDegree B.natDegree : ℕ) * q) = 0 := by
      by_cases hW0 : MvPolynomial.X 0 * hom B (max A.natDegree B.natDegree) P₀ Q₀ -
          F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀ = 0
      · rw [hW0, map_zero]
        rfl
      · have hιW0 := iota_ne_zero hW0
        have hw'0 : (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.X 0) * evT k s B - ((algebraMap (Poly2 k) (FunField k)) F) ^ d * evT k s A ≠ 0 := by
          intro h0
          apply hιW0
          rw [hιW, h0, mul_zero]
        have hQn : (algebraMap (Poly2 k) (FunField k)) Q₀ ^ (max A.natDegree B.natDegree) ≠ 0 := pow_ne_zero _ (iota_ne_zero hQ₀)
        have e1 := pathVal_poly hm c K hnz0 α₁ hW0
        rw [hιW, pathVal_mul hm c K hnz0 α₁ hQn hw'0,
          pathVal_pow hm c K hnz0 α₁ (iota_ne_zero hQ₀), pathVal_poly hm c K hnz0 α₁ hQ₀,
          hqQ] at e1
        have e3 := hvlt _ hw'0 _ hAB
        have hdoF : -(d : ℚ) * oF = -1 := by linear_combination -hoFd
        rw [hdoF] at e3
        have hoW : degX (evPath (pathPsi m c K α₁) (MvPolynomial.X 0 *
            hom B (max A.natDegree B.natDegree) P₀ Q₀ -
            F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀)) <
              1 + (max A.natDegree B.natDegree : ℕ) * q := by
          have e5 : ordPath m c K α₁ (MvPolynomial.X 0 * hom B (max A.natDegree B.natDegree) P₀ Q₀ -
              F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀) =
              degX (evPath (pathPsi m c K α₁) (MvPolynomial.X 0 *
                hom B (max A.natDegree B.natDegree) P₀ Q₀ -
                F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀)) := rfl
          rw [← e5]
          linarith
        exact bdd_degX _ _ hoW
    have hEW : evPath (pathPsi m c K α₁) (MvPolynomial.X 0 *
        hom B (max A.natDegree B.natDegree) P₀ Q₀ -
        F ^ d * hom A (max A.natDegree B.natDegree) P₀ Q₀) =
        xpow 1 * hom B (max A.natDegree B.natDegree) (evPath (pathPsi m c K α₁) P₀)
          (evPath (pathPsi m c K α₁) Q₀) -
        (evPath (pathPsi m c K α₁) F) ^ d * hom A (max A.natDegree B.natDegree)
          (evPath (pathPsi m c K α₁) P₀) (evPath (pathPsi m c K α₁) Q₀) := by
      rw [map_sub, map_mul, map_mul, map_pow, evPath_X0, hom_map, hom_map]
    obtain ⟨hbB, hcB⟩ := hom_top B (max A.natDegree B.natDegree) hbP hbQ
    obtain ⟨hbA, hcA⟩ := hom_top A (max A.natDegree B.natDegree) hbP hbQ
    obtain ⟨hbFd, hcFd⟩ := bdd_pow hbF d
    have e4 : (d : ℚ) * oF + (max A.natDegree B.natDegree : ℕ) * q =
        1 + (max A.natDegree B.natDegree : ℕ) * q := by linear_combination hoFd
    have hx : Bdd (xpow 1 : PathRing k) 1 := bdd_single 1 1
    have hc := hzero
    rw [hEW, Path.coeff_sub, coeff_mul_top' hx hbB rfl, coeff_mul_top' hbFd hbA e4, hcB, hcA,
      hcFd, hlcP, hlcQ, hpF] at hc
    have h1 : (xpow 1 : PathRing k).coeff 1 = 1 := coeff_single_same 1 1
    rw [h1, one_mul, sub_eq_zero] at hc
    exact hc
  
  obtain ⟨g, N, D, hg0, hPg, hQg, hND, heqND⟩ := gcd_red hlcQ0 htop
  have hN0 : N ≠ 0 := by
    intro h0
    apply hlcP0
    rw [hPg, h0, mul_zero]
  have hD0 : D ≠ 0 := by
    intro h0
    apply hlcQ0
    rw [hQg, h0, mul_zero]
  have hnc : ∀ r0 r1 : k, (r0 ≠ 0 ∨ r1 ≠ 0) → C r1 * N - C r0 * D ≠ 0 := by
    intro r0 r1 hr h0
    apply (hcomb r0 r1 hr).2.2.1
    rw [hPg, hQg]
    linear_combination g * h0
  refine ⟨N, D, l, pcoef m c α₁, hl, hND, hnc, by rw [heqND, hpl], ?_⟩
  
  obtain ⟨εQ, hεQ, hrQ⟩ :=
    ordPath_right hm c K Q₀ (evPath_ne_zero_all hm c K hnz0 hQ₀) hα0 hα1E
  have hmultQ : rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ Q₀) =
      rootMultiplicity (pcoef m c α₁) g + rootMultiplicity (pcoef m c α₁) D := by
    rw [hlcQQ, hQg, rootMultiplicity_mul (by rw [← hQg]; exact hlcQ0)]
  cases a with
  | none =>
    obtain ⟨εP, hεP, hrP⟩ :=
      ordPath_right hm c K P₀ (evPath_ne_zero_all hm c K hnz0 hP₀) hα0 hα1E
    have hδpos : 0 < min ε (min εP εQ) := lt_min hε (lt_min hεP hεQ)
    have hcl' := hcl (α₁ + min ε (min εP εQ)) (by linarith)
      (by linarith [min_le_left ε (min εP εQ)])
    change pathV hm c K hnz0 _ s < 0 at hcl'
    rw [pathV_eq hm c K hnz0 _ hs0, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      pathVal_frac hm c K hnz0 _ hs0 hQ₀ hPQ₀,
      hrP _ hδpos.le ((min_le_right _ _).trans (min_le_left _ _)),
      hrQ _ hδpos.le ((min_le_right _ _).trans (min_le_right _ _)), hqP, hqQ] at hcl'
    have hlt : (rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ P₀) : ℚ) <
        rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ Q₀) := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hδpos.le]
    have hmultP : rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ P₀) =
        rootMultiplicity (pcoef m c α₁) g + rootMultiplicity (pcoef m c α₁) N := by
      rw [hlcPP, hPg, rootMultiplicity_mul (by rw [← hPg]; exact hlcP0)]
    rw [hmultP, hmultQ] at hlt
    have hlt' : 0 < rootMultiplicity (pcoef m c α₁) D := by
      have : rootMultiplicity (pcoef m c α₁) N < rootMultiplicity (pcoef m c α₁) D := by
        exact_mod_cast (by push_cast at hlt; linarith :
          (rootMultiplicity (pcoef m c α₁) N : ℚ) < rootMultiplicity (pcoef m c α₁) D)
      omega
    exact ((rootMultiplicity_pos hD0).mp hlt').eq_zero
  | some e =>
    obtain ⟨hR0, hoR, hlcR0, hlcR⟩ := hcomb e 1 (Or.inr one_ne_zero)
    obtain ⟨εR, hεR, hrR⟩ := ordPath_right hm c K _ (evPath_ne_zero_all hm c K hnz0 hR0) hα0 hα1E
    have hδpos : 0 < min ε (min εQ εR) := lt_min hε (lt_min hεQ hεR)
    have hcl' := hcl (α₁ + min ε (min εQ εR)) (by linarith)
      (by linarith [min_le_left ε (min εQ εR)])
    change 0 < pathV hm c K hnz0 _ (s - algebraMap k (FunField k) e) at hcl'
    have hse0 : s - algebraMap k (FunField k) e ≠ 0 := by
      intro h0
      have := zeta_t_sub h e
      rw [h0, AddValuation.map_zero] at this
      exact WithTop.top_ne_zero this
    have hseR : (s - algebraMap k (FunField k) e) * (algebraMap (Poly2 k) (FunField k)) Q₀ =
        (algebraMap (Poly2 k) (FunField k)) (MvPolynomial.C 1 * P₀ - MvPolynomial.C e * Q₀) := by
      rw [map_sub, map_mul, map_mul, ← hPQ₀, iota_C', iota_C', map_one]
      ring
    rw [pathV_eq hm c K hnz0 _ hse0, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      pathVal_frac hm c K hnz0 _ hse0 hQ₀ hseR,
      hrR _ hδpos.le ((min_le_right _ _).trans (min_le_right _ _)),
      hrQ _ hδpos.le ((min_le_right _ _).trans (min_le_left _ _)), hoR, hqQ] at hcl'
    have hlt : (rootMultiplicity (pcoef m c α₁) (lcPath m c K α₁ Q₀) : ℚ) <
        rootMultiplicity (pcoef m c α₁)
          (lcPath m c K α₁ (MvPolynomial.C 1 * P₀ - MvPolynomial.C e * Q₀)) := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hδpos.le]
    have hRg : C 1 * lcP - C e * lcQ = g * (N - C e * D) := by
      rw [hPg, hQg, C_1]
      ring
    have hNe0 : N - C e * D ≠ 0 := by
      intro h0
      apply hlcR0
      rw [hRg, h0, mul_zero]
    have hmultR : rootMultiplicity (pcoef m c α₁)
        (lcPath m c K α₁ (MvPolynomial.C 1 * P₀ - MvPolynomial.C e * Q₀)) =
        rootMultiplicity (pcoef m c α₁) g + rootMultiplicity (pcoef m c α₁) (N - C e * D) := by
      rw [hlcR, hRg, rootMultiplicity_mul (by rw [← hRg]; exact hlcR0)]
    rw [hmultR, hmultQ] at hlt
    have hlt' : 0 < rootMultiplicity (pcoef m c α₁) (N - C e * D) := by
      have : rootMultiplicity (pcoef m c α₁) D < rootMultiplicity (pcoef m c α₁) (N - C e * D) := by
        exact_mod_cast (by push_cast at hlt; linarith :
          (rootMultiplicity (pcoef m c α₁) D : ℚ) < rootMultiplicity (pcoef m c α₁) (N - C e * D))
      omega
    have hev := ((rootMultiplicity_pos hNe0).mp hlt').eq_zero
    rw [eval_sub, eval_mul, eval_C] at hev
    show N.eval (pcoef m c α₁) = e * D.eval (pcoef m c α₁)
    linear_combination hev

end Chart

end RationalFibre.ThreeP
