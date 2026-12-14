import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.BezoutFrame

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

private lemma coeff_finset_sum_poly {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

-- Core bivariate Bezout lemma via Sylvester resultant + Gauss's lemma over FractionRing (Polynomial ℝ)
lemma bezout_bivariate_bound {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (f g : Polynomial (Polynomial ℝ))
    (hf_deg : f.natDegree = d1) (hg_deg : g.natDegree = d2)
    (hf_tot : ∀ k ≤ d1, (f.coeff (d1 - k)).natDegree ≤ k)
    (hg_tot : ∀ k ≤ d2, (g.coeff (d2 - k)).natDegree ≤ k)
    (pts : Finset (ℝ × ℝ))
    (hinj : ∀ p ∈ pts, ∀ q ∈ pts, p.1 = q.1 → p = q)
    (hvan : ∀ p ∈ pts,
      (f.map (Polynomial.evalRingHom p.1)).eval p.2 = 0 ∧
      (g.map (Polynomial.evalRingHom p.1)).eval p.2 = 0) :
    pts.card ≤ d1 * d2 ∨
    ∃ h q1 q2 : Polynomial (Polynomial ℝ), 1 ≤ h.natDegree ∧ f = h * q1 ∧ g = h * q2 := by
  classical
  let R : Polynomial ℝ := (sylvMatrix d1 d2 f g).det
  by_cases hR : R ≠ 0
  · left
    have hR_deg : R.natDegree ≤ d1 * d2 := sylvMatrix_det_natDegree_le f g hf_tot hg_tot
    have hsub : pts.image Prod.fst ⊆ R.roots.toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot]
      dsimp only [R]
      rw [eval_sylvMatrix_det]
      have hf' : (f.map (Polynomial.evalRingHom p.1)).natDegree ≤ d1 :=
        Polynomial.natDegree_map_le.trans hf_deg.le
      have hg' : (g.map (Polynomial.evalRingHom p.1)).natDegree ≤ d2 :=
        Polynomial.natDegree_map_le.trans hg_deg.le
      exact sylvMatrix_det_eq_zero_of_common_root (by omega) _ _ hf' hg' p.2 (hvan p hp).1 (hvan p hp).2
    have hcard_img : (pts.image Prod.fst).card = pts.card :=
      Finset.card_image_iff.mpr (fun p hp q hq h => hinj p hp q hq h)
    calc pts.card = (pts.image Prod.fst).card := hcard_img.symm
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ d1 * d2 := hR_deg
  · push Not at hR
    right
    let K := FractionRing (Polynomial ℝ)
    let φ : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
    have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℝ) K
    let fK : Polynomial K := f.map φ
    let gK : Polynomial K := g.map φ
    have hfK_deg : fK.natDegree = d1 := by
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hf_deg]
    have hgK_deg : gK.natDegree = d2 := by
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hg_deg]
    have hdetK : (sylvMatrix d1 d2 fK gK).det = 0 := by
      have hmap : (sylvMatrix d1 d2 fK gK).det = φ R := by
        dsimp only [R]
        rw [RingHom.map_det]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvMatrix, Matrix.of_apply]
        split_ifs <;> simp [fK, gK, Polynomial.coeff_map]
      rw [hmap, hR, map_zero]
    let hK := EuclideanDomain.gcd fK gK
    have hhK_deg : 1 ≤ hK.natDegree :=
      not_isCoprime_of_sylvMatrix_det_eq_zero hd1 hd2 fK gK hfK_deg hgK_deg hdetK
    obtain ⟨den, hden⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial ℝ))
      (hK.support.image hK.coeff) id
    have hden_ne : (den : Polynomial ℝ) ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hφ_den_ne : φ (den : Polynomial ℝ) ≠ 0 := fun h0 => hden_ne (hφ_inj (h0.trans (map_zero φ).symm))
    have hex_c : ∀ k : ℕ, ∃ c : Polynomial ℝ, φ c = φ (den : Polynomial ℝ) * hK.coeff k := by
      intro k
      by_cases hk : k ∈ hK.support
      · obtain ⟨c, hc⟩ := hden (hK.coeff k) (Finset.mem_image_of_mem _ hk)
        refine ⟨c, ?_⟩
        simpa [Algebra.smul_def, φ] using hc
      · have h0 : hK.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        exact ⟨0, by rw [h0, mul_zero, map_zero]⟩
    let hR0 : Polynomial (Polynomial ℝ) :=
      ∑ k ∈ Finset.range (hK.natDegree + 1),
        Polynomial.monomial k (Classical.choose (hex_c k))
    have hhR0_map : hR0.map φ = Polynomial.C (φ (den : Polynomial ℝ)) * hK := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      simp only [hR0, coeff_finset_sum_poly, Polynomial.coeff_monomial]
      by_cases hk : k < hK.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simpa using Classical.choose_spec (hex_c k)
        · intro b _ hne; simp [Ne.symm hne]
        · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
      · rw [Finset.sum_eq_zero (fun b hb => by
            have hlt := Finset.mem_range.mp hb
            have hne : b ≠ k := by omega
            simp [hne])]
        rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hhR0_deg : hR0.natDegree = hK.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj, hhR0_map]
      rw [Polynomial.natDegree_C_mul hφ_den_ne]
    let h := hR0.primPart
    have hh_prim : h.IsPrimitive := Polynomial.isPrimitive_primPart hR0
    have hh_deg : 1 ≤ h.natDegree := by
      dsimp only [h]; rw [Polynomial.natDegree_primPart, hhR0_deg]; exact hhK_deg
    have hh_map_dvd_hK : h.map φ ∣ hK := by
      have heq := congrArg (Polynomial.map φ) (Polynomial.eq_C_content_mul_primPart hR0)
      rw [hhR0_map, Polynomial.map_mul, Polynomial.map_C] at heq
      refine ⟨Polynomial.C ((φ (den : Polynomial ℝ))⁻¹ * φ hR0.content), ?_⟩
      calc hK = Polynomial.C (φ (den : Polynomial ℝ))⁻¹ * (Polynomial.C (φ (den : Polynomial ℝ)) * hK) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hφ_den_ne, map_one, one_mul]
        _ = Polynomial.C (φ (den : Polynomial ℝ))⁻¹ * (Polynomial.C (φ hR0.content) * h.map φ) := by rw [heq]
        _ = h.map φ * Polynomial.C ((φ (den : Polynomial ℝ))⁻¹ * φ hR0.content) := by
            rw [Polynomial.C_mul]; ring
    have hh_dvd_f : h ∣ f :=
      (hh_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr
        (hh_map_dvd_hK.trans (EuclideanDomain.gcd_dvd_left fK gK))
    have hh_dvd_g : h ∣ g :=
      (hh_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr
        (hh_map_dvd_hK.trans (EuclideanDomain.gcd_dvd_right fK gK))
    obtain ⟨q1, hq1⟩ := hh_dvd_f
    obtain ⟨q2, hq2⟩ := hh_dvd_g
    exact ⟨h, q1, q2, hh_deg, hq1, hq2⟩

-- Dehomogenization of QuadForm and CubicForm
noncomputable def dehomogQuad (Q : QuadForm) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C (Q 0) + Polynomial.C (Q 1) * Polynomial.X + Polynomial.C (Q 3) * Polynomial.X ^ 2) +
  Polynomial.C (Polynomial.C (Q 2) + Polynomial.C (Q 4) * Polynomial.X) * Polynomial.X +
  Polynomial.C (Polynomial.C (Q 5)) * Polynomial.X ^ 2

noncomputable def dehomogCubic (F : CubicForm) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C (F 0) + Polynomial.C (F 1) * Polynomial.X +
    Polynomial.C (F 3) * Polynomial.X ^ 2 + Polynomial.C (F 6) * Polynomial.X ^ 3) +
  Polynomial.C (Polynomial.C (F 2) + Polynomial.C (F 4) * Polynomial.X +
    Polynomial.C (F 7) * Polynomial.X ^ 2) * Polynomial.X +
  Polynomial.C (Polynomial.C (F 5) + Polynomial.C (F 8) * Polynomial.X) * Polynomial.X ^ 2 +
  Polynomial.C (Polynomial.C (F 9)) * Polynomial.X ^ 3

lemma eval_dehomogQuad (Q : QuadForm) (t z : ℝ) :
    ((dehomogQuad Q).map (Polynomial.evalRingHom t)).eval z = evalQuad Q (1, t, z) := by
  simp only [dehomogQuad, evalQuad, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom]
  ring

lemma eval_dehomogCubic (F : CubicForm) (t z : ℝ) :
    ((dehomogCubic F).map (Polynomial.evalRingHom t)).eval z = evalCubic F (1, t, z) := by
  simp only [dehomogCubic, evalCubic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom]
  ring

private lemma natDegree_lin_le {R : Type*} [Semiring R] (a b : R) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [← pow_one Polynomial.X]; exact Polynomial.natDegree_C_mul_X_pow_le b 1

private lemma natDegree_quad_le {R : Type*} [Semiring R] (a b c : R) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((natDegree_lin_le a b).trans (by omega)) ?_)
  exact Polynomial.natDegree_C_mul_X_pow_le c 2

private lemma natDegree_cubic_le {R : Type*} [Semiring R] (a b c d : R) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 +
      Polynomial.C d * Polynomial.X ^ 3).natDegree ≤ 3 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((natDegree_quad_le a b c).trans (by omega)) ?_)
  exact Polynomial.natDegree_C_mul_X_pow_le d 3

lemma dehomogQuad_props (Q : QuadForm) (h5 : Q 5 ≠ 0) :
    (dehomogQuad Q).natDegree = 2 ∧
    (dehomogQuad Q).coeff 2 = Polynomial.C (Q 5) ∧
    ∀ k ≤ 2, ((dehomogQuad Q).coeff (2 - k)).natDegree ≤ k := by
  have hc0 : (dehomogQuad Q).coeff 0 =
      Polynomial.C (Q 0) + Polynomial.C (Q 1) * Polynomial.X + Polynomial.C (Q 3) * Polynomial.X ^ 2 := by
    simp only [dehomogQuad, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hc1 : (dehomogQuad Q).coeff 1 = Polynomial.C (Q 2) + Polynomial.C (Q 4) * Polynomial.X := by
    simp only [dehomogQuad, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hc2 : (dehomogQuad Q).coeff 2 = Polynomial.C (Q 5) := by
    simp only [dehomogQuad, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hdeg_le : (dehomogQuad Q).natDegree ≤ 2 := natDegree_quad_le _ _ _
  have hdeg : (dehomogQuad Q).natDegree = 2 := by
    apply le_antisymm hdeg_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hc2]; exact Polynomial.C_ne_zero.mpr h5
  refine ⟨hdeg, hc2, fun k hk => ?_⟩
  interval_cases k
  · simp [hc2]
  · rw [show 2 - 1 = 1 by rfl, hc1]; exact natDegree_lin_le _ _
  · rw [show 2 - 2 = 0 by rfl, hc0]; exact natDegree_quad_le _ _ _

lemma dehomogCubic_props (F : CubicForm) (h9 : F 9 ≠ 0) :
    (dehomogCubic F).natDegree = 3 ∧
    (dehomogCubic F).coeff 3 = Polynomial.C (F 9) ∧
    ∀ k ≤ 3, ((dehomogCubic F).coeff (3 - k)).natDegree ≤ k := by
  have hc0 : (dehomogCubic F).coeff 0 =
      Polynomial.C (F 0) + Polynomial.C (F 1) * Polynomial.X +
      Polynomial.C (F 3) * Polynomial.X ^ 2 + Polynomial.C (F 6) * Polynomial.X ^ 3 := by
    simp only [dehomogCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hc1 : (dehomogCubic F).coeff 1 =
      Polynomial.C (F 2) + Polynomial.C (F 4) * Polynomial.X + Polynomial.C (F 7) * Polynomial.X ^ 2 := by
    simp only [dehomogCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hc2 : (dehomogCubic F).coeff 2 = Polynomial.C (F 5) + Polynomial.C (F 8) * Polynomial.X := by
    simp only [dehomogCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hc3 : (dehomogCubic F).coeff 3 = Polynomial.C (F 9) := by
    simp only [dehomogCubic, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  have hdeg_le : (dehomogCubic F).natDegree ≤ 3 := natDegree_cubic_le _ _ _ _
  have hdeg : (dehomogCubic F).natDegree = 3 := by
    apply le_antisymm hdeg_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hc3]; exact Polynomial.C_ne_zero.mpr h9
  refine ⟨hdeg, hc3, fun k hk => ?_⟩
  interval_cases k
  · simp [hc3]
  · rw [show 3 - 1 = 2 by rfl, hc2]; exact natDegree_lin_le _ _
  · rw [show 3 - 2 = 1 by rfl, hc1]; exact natDegree_quad_le _ _ _
  · rw [show 3 - 3 = 0 by rfl, hc0]; exact natDegree_cubic_le _ _ _ _

-- Reconstruct LinForm from degree-1 bivariate polynomial with total-degree bound
lemma linForm_of_deg1_biv (h : Polynomial (Polynomial ℝ)) (hdeg : h.natDegree = 1)
    (htot : ∀ k ≤ 1, (h.coeff (1 - k)).natDegree ≤ k) :
    ∃ L : LinForm, L ≠ 0 ∧ ∀ t z : ℝ,
      (h.map (Polynomial.evalRingHom t)).eval z = evalLin L (1, t, z) := by
  let a0 := (h.coeff 0).coeff 0
  let a1 := (h.coeff 0).coeff 1
  let a2 := (h.coeff 1).coeff 0
  let L : LinForm := ![a0, a1, a2]
  have hdeg1 : (h.coeff 1).natDegree = 0 := Nat.eq_zero_of_le_zero (htot 0 (by omega))
  have hdeg0 : (h.coeff 0).natDegree ≤ 1 := htot 1 (by omega)
  have hne : L ≠ 0 := by
    intro h0
    have ha2 : a2 = 0 := congrFun h0 2
    have hc1_eq : h.coeff 1 = Polynomial.C a2 := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
    have hcoeff_ne : h.coeff 1 ≠ 0 := by
      rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; omega)
    rw [hc1_eq, ha2, map_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨L, hne, fun t z => ?_⟩
  have h_eq : h = Polynomial.C (h.coeff 0) + Polynomial.C (h.coeff 1) * Polynomial.X := by
    ext n; match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 2)]
      simp
  have hc0_eq : h.coeff 0 = Polynomial.C a0 + Polynomial.C a1 * Polynomial.X := by
    ext n; match n with
    | 0 => simp [a0]
    | 1 => simp [a1]
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (h.coeff 0).natDegree < n + 2)]
      simp
  have hc1_eq : h.coeff 1 = Polynomial.C a2 := Polynomial.eq_C_of_natDegree_eq_zero hdeg1
  rw [h_eq, hc0_eq, hc1_eq]
  simp only [evalLin, L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.coe_evalRingHom]
  ring

-- Reconstruct QuadForm from degree-2 bivariate polynomial with total-degree bound
lemma quadForm_of_deg2_biv (h : Polynomial (Polynomial ℝ)) (hdeg : h.natDegree = 2)
    (htot : ∀ k ≤ 2, (h.coeff (2 - k)).natDegree ≤ k) :
    ∃ Q : QuadForm, ∀ t z : ℝ,
      (h.map (Polynomial.evalRingHom t)).eval z = evalQuad Q (1, t, z) := by
  let Q : QuadForm := ![(h.coeff 0).coeff 0, (h.coeff 0).coeff 1, (h.coeff 1).coeff 0,
    (h.coeff 0).coeff 2, (h.coeff 1).coeff 1, (h.coeff 2).coeff 0]
  have hdeg2 : (h.coeff 2).natDegree = 0 := Nat.eq_zero_of_le_zero (htot 0 (by omega))
  have hdeg1 : (h.coeff 1).natDegree ≤ 1 := htot 1 (by omega)
  have hdeg0 : (h.coeff 0).natDegree ≤ 2 := htot 2 (by omega)
  have h_eq : h = Polynomial.C (h.coeff 0) + Polynomial.C (h.coeff 1) * Polynomial.X +
      Polynomial.C (h.coeff 2) * Polynomial.X ^ 2 := by
    ext n; match n with
    | 0 => simp [Polynomial.coeff_X_pow]
    | 1 => simp [Polynomial.coeff_X_pow]
    | 2 => simp [Polynomial.coeff_X_pow]
    | n + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 3)]
      simp
  have hc0_eq : h.coeff 0 = Polynomial.C ((h.coeff 0).coeff 0) +
      Polynomial.C ((h.coeff 0).coeff 1) * Polynomial.X +
      Polynomial.C ((h.coeff 0).coeff 2) * Polynomial.X ^ 2 := by
    ext n; match n with
    | 0 => simp [Polynomial.coeff_X_pow]
    | 1 => simp [Polynomial.coeff_X_pow]
    | 2 => simp [Polynomial.coeff_X_pow]
    | n + 3 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (h.coeff 0).natDegree < n + 3)]
      simp
  have hc1_eq : h.coeff 1 = Polynomial.C ((h.coeff 1).coeff 0) +
      Polynomial.C ((h.coeff 1).coeff 1) * Polynomial.X := by
    ext n; match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (h.coeff 1).natDegree < n + 2)]
      simp
  have hc2_eq : h.coeff 2 = Polynomial.C ((h.coeff 2).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg2
  refine ⟨Q, fun t z => ?_⟩
  rw [h_eq, hc0_eq, hc1_eq, hc2_eq]
  simp only [evalQuad, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.coe_evalRingHom]
  ring

-- Two QuadForms agreeing on all (1, t, z) are equal
lemma quadForm_eq_of_eval_one {Q1 Q2 : QuadForm}
    (h : ∀ t z : ℝ, evalQuad Q1 (1, t, z) = evalQuad Q2 (1, t, z)) : Q1 = Q2 := by
  apply quadForm_ext_eval
  intro v
  by_cases hx : v.1 ≠ 0
  · have hv : v = smul3 v.1 (1, v.2.1 / v.1, v.2.2 / v.1) := by
      simp only [smul3]; exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
    rw [hv, evalQuad_smul, evalQuad_smul, h]
  · push Not at hx
    have hs : ∀ s : ℝ, s ≠ 0 → evalQuad Q1 (s, v.2.1, v.2.2) = evalQuad Q2 (s, v.2.1, v.2.2) := by
      intro s hs0
      have hv : (s, v.2.1, v.2.2) = smul3 s (1, v.2.1 / s, v.2.2 / s) := by
        simp only [smul3]; exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
      rw [hv, evalQuad_smul, evalQuad_smul, h]
    have h1 := hs 1 (by norm_num)
    have h2 := hs 2 (by norm_num)
    have h3 := hs 3 (by norm_num)
    simp only [evalQuad, hx] at h1 h2 h3 ⊢
    linarith

-- Two CubicForms agreeing on all (1, t, z) are equal
lemma cubicForm_eq_of_eval_one {F1 F2 : CubicForm}
    (h : ∀ t z : ℝ, evalCubic F1 (1, t, z) = evalCubic F2 (1, t, z)) : F1 = F2 := by
  apply cubicForm_ext_eval
  intro v
  by_cases hx : v.1 ≠ 0
  · have hv : v = smul3 v.1 (1, v.2.1 / v.1, v.2.2 / v.1) := by
      simp only [smul3]; exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
    rw [hv, evalCubic_smul, evalCubic_smul, h]
  · push Not at hx
    have hs : ∀ s : ℝ, s ≠ 0 → evalCubic F1 (s, v.2.1, v.2.2) = evalCubic F2 (s, v.2.1, v.2.2) := by
      intro s hs0
      have hv : (s, v.2.1, v.2.2) = smul3 s (1, v.2.1 / s, v.2.2 / s) := by
        simp only [smul3]; exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
      rw [hv, evalCubic_smul, evalCubic_smul, h]
    have h1 := hs 1 (by norm_num)
    have h2 := hs 2 (by norm_num)
    have h3 := hs 3 (by norm_num)
    have h4 := hs 4 (by norm_num)
    simp only [evalCubic, hx] at h1 h2 h3 h4 ⊢
    linarith

end Conjectures.Goldbach.GreenTao2013
