import Mathlib

namespace Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
noncomputable section
open Polynomial

variable {K : Type*} [Field K]

private lemma algMap_C (c : K) :
    algebraMap (Polynomial K) (RatFunc K) (C c) = algebraMap K (RatFunc K) c := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]

private lemma algMap_poly_injective :
    Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
  IsFractionRing.injective (Polynomial K) (RatFunc K)

private lemma algMap_poly_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) p ≠ 0 := fun hz =>
  hp (algMap_poly_injective (by simpa using hz))

private lemma monomial_eq {R : Type*} [Semiring R] (n : ℕ) (a : R) :
    Polynomial.monomial n a = C a * Polynomial.X ^ n :=
  Polynomial.C_mul_X_pow_eq_monomial.symm

private lemma aeval_ratFunc_X (p : Polynomial K) :
    Polynomial.aeval (RatFunc.X : RatFunc K) p = algebraMap (Polynomial K) (RatFunc K) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c =>
    rw [monomial_eq, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algMap_C]
    rfl

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply (R := R), map_sum]
  simp only [Polynomial.lcoeff_apply]

private lemma mul_coeff_add_of_natDegree_le {p q : Polynomial K} {d1 d2 : ℕ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    (p * q).coeff (d1 + d2) = p.coeff d1 * q.coeff d2 := by
  conv_lhs => rw [Polynomial.as_sum_range' p (d1 + 1) (Nat.lt_succ_of_le hp)]
  rw [Finset.sum_mul, coeff_finset_sum, Finset.sum_eq_single d1]
  · rw [monomial_eq, mul_assoc, coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp
  · intro i hi hne
    have hid1 : i < d1 := by have := Finset.mem_range.mp hi; omega
    rw [monomial_eq, mul_assoc, coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [show i ≤ d1 + d2 by omega, ↓reduceIte]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self d1))).elim

private lemma pow_coeff_mul_of_natDegree_le {p : Polynomial K} {d : ℕ}
    (hp : p.natDegree ≤ d) (j : ℕ) :
    (p ^ j).coeff (j * d) = (p.coeff d) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    rw [mul_coeff_add_of_natDegree_le
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left j hp)) hp, ih]

private def homog (N : ℕ) (f a b : Polynomial K) : Polynomial K :=
  ∑ i ∈ Finset.range (N + 1), C (f.coeff i) * a ^ i * b ^ (N - i)

private lemma homog_ratFunc {N : ℕ} {f a b : Polynomial K}
    (hf : f.natDegree ≤ N) (hb : b ≠ 0) :
    algebraMap (Polynomial K) (RatFunc K) (homog N f a b) =
      (algebraMap (Polynomial K) (RatFunc K) b) ^ N *
        Polynomial.aeval (algebraMap (Polynomial K) (RatFunc K) a /
          algebraMap (Polynomial K) (RatFunc K) b) f := by
  have hb' : algebraMap (Polynomial K) (RatFunc K) b ≠ 0 := algMap_poly_ne_zero hb
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  simp only [homog, map_sum, map_mul, map_pow, algMap_C]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow]
  have hpow : (algebraMap (Polynomial K) (RatFunc K) b) ^ N =
      (algebraMap (Polynomial K) (RatFunc K) b) ^ (N - i) *
        (algebraMap (Polynomial K) (RatFunc K) b) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiN]
  rw [hpow]
  have hbi : (algebraMap (Polynomial K) (RatFunc K) b) ^ i ≠ 0 := pow_ne_zero i hb'
  field_simp [hbi]

private lemma homog_mul {r s : ℕ} {f g a b : Polynomial K}
    (hf : f.natDegree ≤ r) (hg : g.natDegree ≤ s) (hb : b ≠ 0) :
    homog (r + s) (f * g) a b = homog r f a b * homog s g a b := by
  apply algMap_poly_injective
  rw [map_mul, homog_ratFunc ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add hf hg)) hb,
    homog_ratFunc hf hb, homog_ratFunc hg hb, map_mul, pow_add]
  ring

private lemma homog_coeff_top {m d : ℕ} {f a b : Polynomial K}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (homog m f a b).coeff (m * d) =
      ∑ i ∈ Finset.range (m + 1), f.coeff i * (a.coeff d) ^ i * (b.coeff d) ^ (m - i) := by
  simp only [homog, coeff_finset_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, coeff_C_mul]
  have hmd : m * d = i * d + (m - i) * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le him]
  rw [hmd, mul_coeff_add_of_natDegree_le
    ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left i ha))
    ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (m - i) hb)),
    pow_coeff_mul_of_natDegree_le ha i, pow_coeff_mul_of_natDegree_le hb (m - i)]
  ring

private lemma homog_linear (c : K) (a b : Polynomial K) :
    homog 1 (Polynomial.X - C c) a b = a - C c * b := by
  simp only [homog, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, pow_zero, mul_one, Nat.sub_zero,
    pow_one, coeff_X_one, coeff_C_succ, sub_zero, Nat.sub_self, map_one, one_mul, map_neg]
  ring

private lemma exists_coprime_rep (u : RatFunc K) :
    ∃ a b : Polynomial K, b ≠ 0 ∧ IsCoprime a b ∧
      u = algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b := by
  classical
  obtain ⟨⟨a0, ⟨b0, hb0⟩⟩, hu⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
  have hb0_ne : b0 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb0
  let g := EuclideanDomain.gcd a0 b0
  have hg_ne : g ≠ 0 := by
    intro h
    exact hb0_ne (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left a0 b0
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right a0 b0
  change a0 = g * a at ha
  change b0 = g * b at hb
  have hb_ne : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    exact hb0_ne hb
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA a0 b0, EuclideanDomain.gcdB a0 b0, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab a0 b0
    apply mul_left_cancel₀ hg_ne
    calc
      g * (EuclideanDomain.gcdA a0 b0 * a + EuclideanDomain.gcdB a0 b0 * b)
          = (g * a) * EuclideanDomain.gcdA a0 b0 + (g * b) * EuclideanDomain.gcdB a0 b0 := by ring
      _ = a0 * EuclideanDomain.gcdA a0 b0 + b0 * EuclideanDomain.gcdB a0 b0 := by rw [← ha, ← hb]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  refine ⟨a, b, hb_ne, hcop, ?_⟩
  have hspec : algebraMap (Polynomial K) (RatFunc K) b0 * u =
      algebraMap (Polynomial K) (RatFunc K) a0 := by
    rw [← hu]
    exact IsLocalization.mk'_spec' (RatFunc K) a0 ⟨b0, hb0⟩
  have hg' := algMap_poly_ne_zero hg_ne
  have hb' := algMap_poly_ne_zero hb_ne
  rw [ha, hb, map_mul, map_mul] at hspec
  apply eq_div_of_mul_eq hb'
  apply mul_left_cancel₀ hg'
  linear_combination hspec

private def swapPoly : Polynomial (Polynomial K) →+* Polynomial (Polynomial K) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

private lemma swapPoly_C (f : Polynomial K) : swapPoly (C f) = f.map C := by
  simp [swapPoly]

private lemma swapPoly_X : swapPoly (Polynomial.X : Polynomial (Polynomial K)) = C Polynomial.X := by
  simp [swapPoly]

private lemma swapPoly_map_C (f : Polynomial K) : swapPoly (f.map C) = C f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.map_monomial, monomial_eq, monomial_eq, map_mul, map_pow, swapPoly_C,
      swapPoly_X, Polynomial.map_C, ← map_pow, ← map_mul]

private lemma swapPoly_invol (P : Polynomial (Polynomial K)) : swapPoly (swapPoly P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n f =>
    rw [monomial_eq, map_mul, map_pow, swapPoly_C, swapPoly_X, map_mul, map_pow,
      swapPoly_map_C, swapPoly_C, Polynomial.map_X]

private lemma swapPoly_injective : Function.Injective (@swapPoly K _) :=
  Function.LeftInverse.injective swapPoly_invol

private lemma coeff_coeff_swapPoly (P : Polynomial (Polynomial K)) (j k : ℕ) :
    ((swapPoly P).coeff k).coeff j = (P.coeff j).coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n f =>
    rw [monomial_eq, map_mul, map_pow, swapPoly_C, swapPoly_X]
    rw [← C_pow, coeff_mul_C, coeff_map, coeff_C_mul_X_pow]
    by_cases hjn : j = n
    · subst hjn
      simp [Polynomial.coeff_X_pow]
    · simp [hjn, Polynomial.coeff_X_pow]

private lemma natDegree_coeff_le_swapPoly (P : Polynomial (Polynomial K)) (j : ℕ) :
    (P.coeff j).natDegree ≤ (swapPoly P).natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [← coeff_coeff_swapPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hk, coeff_zero]

private lemma eq_map_C_of_swapPoly_natDegree_eq_zero {P : Polynomial (Polynomial K)}
    (h0 : (swapPoly P).natDegree = 0) :
    ∃ q : Polynomial K, P = q.map C := by
  let q := (swapPoly P).coeff 0
  refine ⟨q, ?_⟩
  have hC : swapPoly P = C q := Polynomial.eq_C_of_natDegree_eq_zero h0
  calc
    P = swapPoly (swapPoly P) := (swapPoly_invol P).symm
    _ = swapPoly (C q) := congrArg swapPoly hC
    _ = q.map C := swapPoly_C q

private lemma alg_poly_of_rep (E : IntermediateField K (RatFunc K))
    (a b : Polynomial K) (hb : b ≠ 0)
    (hu : algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b ∈ E)
    (hnotK : algebraMap (Polynomial K) (RatFunc K) a /
      algebraMap (Polynomial K) (RatFunc K) b ∉ (⊥ : IntermediateField K (RatFunc K))) :
    let uE : E := ⟨_, hu⟩
    let Q : Polynomial E := a.map (algebraMap K E) - C uE * b.map (algebraMap K E)
    Q ≠ 0 ∧ Q.natDegree ≤ max a.natDegree b.natDegree ∧
      Polynomial.aeval (RatFunc.X : RatFunc K) Q = 0 := by
  intro uE Q
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff : ∀ k, algebraMap K (RatFunc K) (a.coeff k) -
        uE.val * algebraMap K (RatFunc K) (b.coeff k) = 0 := by
      intro k
      have hk := congrArg (fun p : Polynomial E => (p.coeff k).val) h0
      simpa [Q, Polynomial.coeff_map, Polynomial.coeff_C_mul] using hk
    obtain ⟨k0, hk0⟩ : ∃ k0, b.coeff k0 ≠ 0 := ⟨b.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hb⟩
    have hu_eq : uE.val = algebraMap K (RatFunc K) (a.coeff k0 / b.coeff k0) := by
      have hk := hcoeff k0
      have hb0 : algebraMap K (RatFunc K) (b.coeff k0) ≠ 0 := fun hz =>
        hk0 ((algebraMap K (RatFunc K)).injective (by simpa using hz))
      rw [map_div₀]
      apply eq_div_of_mul_eq hb0
      linear_combination -hk
    exact hnotK (IntermediateField.mem_bot.mpr ⟨a.coeff k0 / b.coeff k0, hu_eq.symm⟩)
  have hQ_deg : Q.natDegree ≤ max a.natDegree b.natDegree := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_map_le.trans (le_max_left _ _)
    · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_map_le).trans
        (le_max_right _ _)
  have hQ_eval : Polynomial.aeval (RatFunc.X : RatFunc K) Q = 0 := by
    have hb' := algMap_poly_ne_zero hb
    simp only [Q, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap,
      aeval_ratFunc_X]
    change algebraMap (Polynomial K) (RatFunc K) a -
      (algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b) *
        algebraMap (Polynomial K) (RatFunc K) b = 0
    rw [div_mul_cancel₀ _ hb', sub_self]
  exact ⟨hQ_ne, hQ_deg, hQ_eval⟩

private lemma ratFunc_eq_adjoin_X (E : IntermediateField K (RatFunc K)) :
    IntermediateField.adjoin E ({RatFunc.X} : Set (RatFunc K)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, _, _, hz⟩ := exists_coprime_rep z
  rw [hz]
  have hpoly : ∀ p : Polynomial K,
      algebraMap (Polynomial K) (RatFunc K) p ∈
        IntermediateField.adjoin E ({RatFunc.X} : Set (RatFunc K)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [monomial_eq, map_mul, map_pow, algMap_C]
      have hC : algebraMap K (RatFunc K) c = algebraMap E (RatFunc K) (algebraMap K E c) := rfl
      rw [hC]
      refine mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem ?_ n)
      exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact div_mem (hpoly a) (hpoly b)

private lemma clear_denom_primPart (mF : Polynomial (RatFunc K)) (hmF_mon : mF.Monic) :
    ∃ (c : RatFunc K) (M : Polynomial (Polynomial K)),
      c ≠ 0 ∧ M.IsPrimitive ∧ M.natDegree = mF.natDegree ∧
      M.map (algebraMap (Polynomial K) (RatFunc K)) = C c * mF := by
  classical
  have hrep : ∀ i, ∃ p q : Polynomial K, q ≠ 0 ∧
      mF.coeff i = algebraMap (Polynomial K) (RatFunc K) p /
        algebraMap (Polynomial K) (RatFunc K) q := fun i => by
    obtain ⟨p, q, hq, _, heq⟩ := exists_coprime_rep (mF.coeff i)
    exact ⟨p, q, hq, heq⟩
  choose p q hq hpq using hrep
  let h : Polynomial K := ∏ i ∈ Finset.range (mF.natDegree + 1), q i
  have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  let M0 : Polynomial (Polynomial K) :=
    ∑ i ∈ Finset.range (mF.natDegree + 1),
      Polynomial.monomial i (p i * ∏ k ∈ (Finset.range (mF.natDegree + 1)).erase i, q k)
  have hM0 : M0.map (algebraMap (Polynomial K) (RatFunc K)) =
      C (algebraMap (Polynomial K) (RatFunc K) h) * mF := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hi : i ≤ mF.natDegree
    · have himem : i ∈ Finset.range (mF.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hM0i : M0.coeff i = p i * ∏ k ∈ (Finset.range (mF.natDegree + 1)).erase i, q k := by
        dsimp only [M0]
        rw [coeff_finset_sum, Finset.sum_eq_single i]
        · simp [Polynomial.coeff_monomial]
        · intro x _ hxi
          simp [Polynomial.coeff_monomial, hxi]
        · intro hni; exact (hni himem).elim
      rw [hM0i, map_mul, map_prod, hpq i]
      have hprod : algebraMap (Polynomial K) (RatFunc K) h =
          algebraMap (Polynomial K) (RatFunc K) (q i) *
            ∏ k ∈ (Finset.range (mF.natDegree + 1)).erase i,
              algebraMap (Polynomial K) (RatFunc K) (q k) := by
        dsimp [h]
        rw [← Finset.mul_prod_erase _ _ himem, map_mul, map_prod]
      have hqi' := algMap_poly_ne_zero (hq i)
      rw [hprod]
      field_simp [hqi']
    · have hM0i : M0.coeff i = 0 := by
        dsimp only [M0]
        rw [coeff_finset_sum]
        apply Finset.sum_eq_zero
        intro x hx
        have hxi : x ≠ i := by have := Finset.mem_range.mp hx; omega
        simp [Polynomial.coeff_monomial, hxi]
      rw [hM0i, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hM0_ne : M0 ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at hM0
    have hc_ne : C (algebraMap (Polynomial K) (RatFunc K) h) ≠ 0 := by
      simp [algMap_poly_ne_zero hh_ne]
    exact (mul_ne_zero hc_ne hmF_mon.ne_zero) hM0.symm
  let M : Polynomial (Polynomial K) := M0.primPart
  have hM_prim : M.IsPrimitive := Polynomial.isPrimitive_primPart M0
  have hcont_ne : M0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hM0_ne
  have hM_eq : M0 = C M0.content * M := Polynomial.eq_C_content_mul_primPart M0
  let c : RatFunc K := algebraMap (Polynomial K) (RatFunc K) h /
    algebraMap (Polynomial K) (RatFunc K) M0.content
  have hc_ne : c ≠ 0 := div_ne_zero (algMap_poly_ne_zero hh_ne) (algMap_poly_ne_zero hcont_ne)
  have hM_map : M.map (algebraMap (Polynomial K) (RatFunc K)) = C c * mF := by
    have h1 := hM0
    rw [hM_eq, Polynomial.map_mul, Polynomial.map_C] at h1
    have hc' := algMap_poly_ne_zero hcont_ne
    have hinv : C (algebraMap (Polynomial K) (RatFunc K) M0.content)⁻¹ *
        (C (algebraMap (Polynomial K) (RatFunc K) M0.content) *
          M.map (algebraMap (Polynomial K) (RatFunc K))) =
        M.map (algebraMap (Polynomial K) (RatFunc K)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul]
    rw [← hinv, h1, ← mul_assoc, ← map_mul]
    simp only [c, div_eq_inv_mul]
  have hM_deg : M.natDegree = mF.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective algMap_poly_injective, hM_map,
      Polynomial.natDegree_C_mul hc_ne]
  exact ⟨c, M, hc_ne, hM_prim, hM_deg, hM_map⟩

private lemma luroth_deg_eq (E : IntermediateField K (RatFunc K))
    (m : Polynomial E) (hm_mon : m.Monic) (hm_eq : m = minpoly E (RatFunc.X : RatFunc K))
    (j0 : ℕ) (a b : Polynomial K) (hb : b ≠ 0) (hcop : IsCoprime a b)
    (hr_eq : (m.coeff j0).val =
      algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b)
    (hnotK : algebraMap (Polynomial K) (RatFunc K) a /
      algebraMap (Polynomial K) (RatFunc K) b ∉ (⊥ : IntermediateField K (RatFunc K))) :
    max a.natDegree b.natDegree = m.natDegree := by
  classical
  let d := max a.natDegree b.natDegree
  let r : RatFunc K := (m.coeff j0).val
  have hrE : r ∈ E := (m.coeff j0).property
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have ha0 : a.natDegree = 0 := by dsimp [d] at h0; omega
    have hb0 : b.natDegree = 0 := by dsimp [d] at h0; omega
    apply hnotK
    rw [IntermediateField.mem_bot]
    let c0 : K := a.coeff 0 / b.coeff 0
    refine ⟨c0, ?_⟩
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, Polynomial.eq_C_of_natDegree_eq_zero hb0]
    rw [algMap_C, algMap_C, map_div₀]
  let mF : Polynomial (RatFunc K) := m.map (algebraMap E (RatFunc K))
  have hmF_mon : mF.Monic := hm_mon.map _
  have hmF_deg : mF.natDegree = m.natDegree := hm_mon.natDegree_map _
  obtain ⟨c, M, hc_ne, hM_prim, hM_deg0, hM_map⟩ := clear_denom_primPart mF hmF_mon
  have hM_deg : M.natDegree = m.natDegree := hM_deg0.trans hmF_deg
  have hd_le_swapM : d ≤ (swapPoly M).natDegree := by
    have hcoeff_n : M.coeff m.natDegree ≠ 0 := by
      rw [← hM_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hM_prim.ne_zero
    have hratio : b * M.coeff j0 = a * M.coeff m.natDegree := by
      apply algMap_poly_injective
      simp only [map_mul]
      have hj_map := congrArg (fun p : Polynomial (RatFunc K) => p.coeff j0) hM_map
      have hn_map := congrArg (fun p : Polynomial (RatFunc K) => p.coeff m.natDegree) hM_map
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hj_map hn_map
      have hmFn : mF.coeff m.natDegree = 1 := by
        rw [show mF.coeff m.natDegree = (m.coeff m.natDegree).val from by simp [mF],
          hm_mon.coeff_natDegree]; rfl
      have hmFj : mF.coeff j0 = r := by simp [mF, r]
      rw [hmFn, mul_one] at hn_map
      rw [hmFj] at hj_map
      dsimp only [r] at hj_map
      rw [hr_eq] at hj_map
      have hb' := algMap_poly_ne_zero hb
      rw [hj_map, hn_map]
      field_simp [hb']
    have hb_dvd : b ∣ M.coeff m.natDegree := hcop.symm.dvd_of_dvd_mul_left ⟨M.coeff j0, hratio.symm⟩
    have ha_dvd : a ∣ M.coeff j0 := hcop.dvd_of_dvd_mul_left ⟨M.coeff m.natDegree, hratio⟩
    have hbd : b.natDegree ≤ (swapPoly M).natDegree :=
      (Polynomial.natDegree_le_of_dvd hb_dvd hcoeff_n).trans (natDegree_coeff_le_swapPoly M m.natDegree)
    have had : a.natDegree ≤ (swapPoly M).natDegree := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hMj_ne : M.coeff j0 ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hratio
          exact (mul_ne_zero ha0 hcoeff_n) hratio.symm
        exact (Polynomial.natDegree_le_of_dvd ha_dvd hMj_ne).trans (natDegree_coeff_le_swapPoly M j0)
    exact max_le had hbd
  let G : Polynomial (Polynomial K) := a.map C * C b - C a * b.map C
  have hG_map : G.map (algebraMap (Polynomial K) (RatFunc K)) =
      C (algebraMap (Polynomial K) (RatFunc K) b) *
        (a.map (algebraMap K (RatFunc K)) - C r * b.map (algebraMap K (RatFunc K))) := by
    have hmap_comp : ∀ p : Polynomial K,
        (p.map C).map (algebraMap (Polynomial K) (RatFunc K)) = p.map (algebraMap K (RatFunc K)) := by
      intro p
      rw [Polynomial.map_map]
      congr 1
    have hb' := algMap_poly_ne_zero hb
    simp only [G, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hmap_comp]
    dsimp only [r]
    rw [hr_eq]
    ext k
    simp only [coeff_sub, coeff_mul_C, coeff_C_mul, coeff_map]
    field_simp [hb']
  have hG_swap : swapPoly G = -G := by
    simp only [G, map_sub, map_mul, swapPoly_map_C, swapPoly_C]
    ring
  have hG_deg : G.natDegree = d := by
    apply le_antisymm
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact ((Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_C, add_zero]; exact Polynomial.natDegree_map_le)).trans
            (le_max_left _ _)
      · exact ((Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_map_le)).trans
            (le_max_right _ _)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hcoeff_d : G.coeff d = C (a.coeff d) * b - C (b.coeff d) * a := by
        simp only [G, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_map]
        ring
      rw [hcoeff_d]
      intro hz
      have hsub : C (a.coeff d) * b = C (b.coeff d) * a := sub_eq_zero.mp hz
      by_cases hbd : b.coeff d = 0
      · have ha_eq_d : a.natDegree = d := by
          by_contra hne
          have hbe : b.natDegree = d := by dsimp [d] at hne ⊢; omega
          have hlc : b.coeff b.natDegree = 0 := by rw [hbe]; exact hbd
          exact (Polynomial.leadingCoeff_ne_zero.mpr hb) hlc
        have had : a.coeff d ≠ 0 := by
          rw [← ha_eq_d]
          apply Polynomial.leadingCoeff_ne_zero.mpr
          intro ha0
          have hdeg0 : a.natDegree = 0 := by rw [ha0]; simp
          omega
        rw [hbd, map_zero, zero_mul] at hsub
        exact (mul_ne_zero (by simp [had]) hb) hsub
      · apply hnotK
        rw [IntermediateField.mem_bot]
        let c0 : K := a.coeff d / b.coeff d
        refine ⟨c0, ?_⟩
        have ha_eq : a = C c0 * b := by
          apply mul_left_cancel₀ (show C (b.coeff d) ≠ 0 by simp [hbd])
          dsimp [c0]
          rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hbd, hsub]
        have hb' := algMap_poly_ne_zero hb
        conv_rhs => rw [ha_eq]
        rw [map_mul, algMap_C, mul_div_cancel_right₀ _ hb']
  have hG_ne : G ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hG_deg
    omega
  have hmF_dvd_G : mF ∣ G.map (algebraMap (Polynomial K) (RatFunc K)) := by
    have hE_dvd : m ∣ a.map (algebraMap K E) - C ⟨r, hrE⟩ * b.map (algebraMap K E) := by
      rw [hm_eq]
      apply minpoly.dvd E (RatFunc.X : RatFunc K)
      have h := (alg_poly_of_rep E a b hb (by rw [← hr_eq]; exact hrE) hnotK).2.2
      have hsub_eq : (⟨r, hrE⟩ : E) =
          ⟨algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b,
            by rw [← hr_eq]; exact hrE⟩ := Subtype.ext hr_eq
      rw [hsub_eq]
      exact h
    rcases hE_dvd with ⟨R, hR⟩
    refine ⟨C (algebraMap (Polynomial K) (RatFunc K) b) * R.map (algebraMap E (RatFunc K)), ?_⟩
    rw [hG_map]
    have hR' := congrArg (Polynomial.map (algebraMap E (RatFunc K))) hR
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map] at hR'
    have hcomp : (algebraMap E (RatFunc K)).comp (algebraMap K E) = algebraMap K (RatFunc K) := rfl
    rw [hcomp] at hR'
    change _ = mF * (C (algebraMap (Polynomial K) (RatFunc K) b) * R.map (algebraMap E (RatFunc K)))
    rw [show (algebraMap E (RatFunc K)) ⟨r, hrE⟩ = r from rfl] at hR'
    linear_combination C (algebraMap (Polynomial K) (RatFunc K) b) * hR'
  have hM_dvd_G : M ∣ G := by
    rw [hM_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc K), hM_map]
    rcases hmF_dvd_G with ⟨R, hR⟩
    refine ⟨C c⁻¹ * R, ?_⟩
    rw [hR]
    calc
      mF * R = C 1 * (mF * R) := by simp
      _ = C (c * c⁻¹) * (mF * R) := by rw [mul_inv_cancel₀ hc_ne]
      _ = C c * mF * (C c⁻¹ * R) := by rw [map_mul]; ring
  rcases hM_dvd_G with ⟨Q, hGQ⟩
  have hQ_ne : Q ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hGQ; exact hG_ne hGQ
  have hswapQ_zero : (swapPoly Q).natDegree = 0 := by
    have hswapG_deg : (swapPoly G).natDegree = d := by
      rw [hG_swap, Polynomial.natDegree_neg, hG_deg]
    have hadd : (swapPoly G).natDegree = (swapPoly M).natDegree + (swapPoly Q).natDegree := by
      rw [hGQ, map_mul, Polynomial.natDegree_mul
        (fun z => hM_prim.ne_zero (swapPoly_injective (by simpa using z)))
        (fun z => hQ_ne (swapPoly_injective (by simpa using z)))]
    omega
  obtain ⟨q, hQq⟩ := eq_map_C_of_swapPoly_natDegree_eq_zero hswapQ_zero
  have hq_deg : q.natDegree = 0 := by
    have hq_dvd_coeff : ∀ k : ℕ, q ∣ C (b.coeff k) * a - C (a.coeff k) * b := by
      intro k
      have h1 : swapPoly G = swapPoly M * C q := by
        rw [hGQ, map_mul, hQq, swapPoly_map_C]
      have hk := congrArg (fun P : Polynomial (Polynomial K) => P.coeff k) h1
      rw [hG_swap, coeff_neg, Polynomial.coeff_mul_C] at hk
      have hGk : G.coeff k = C (a.coeff k) * b - C (b.coeff k) * a := by
        simp only [G, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_map]; ring
      rw [hGk, neg_sub] at hk
      exact ⟨(swapPoly M).coeff k, by rw [hk, mul_comm]⟩
    obtain ⟨k0, hk0⟩ : ∃ k0, b.coeff k0 ≠ 0 := ⟨b.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hb⟩
    by_contra hq_pos
    have hq_not_unit : ¬ IsUnit q := fun hu => hq_pos (Polynomial.natDegree_eq_zero_of_isUnit hu)
    have hzero : ∀ k, b.coeff k * a.coeff k0 - b.coeff k0 * a.coeff k = 0 := by
      intro k
      set ck := b.coeff k * a.coeff k0 - b.coeff k0 * a.coeff k
      have h1 := hq_dvd_coeff k
      have h2 := hq_dvd_coeff k0
      have hb_div : q ∣ C ck * b := by
        have hlin : C (b.coeff k0) * (C (b.coeff k) * a - C (a.coeff k) * b) -
            C (b.coeff k) * (C (b.coeff k0) * a - C (a.coeff k0) * b) = C ck * b := by
          simp only [ck, map_sub, map_mul]; ring
        rw [← hlin]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have ha_div : q ∣ C ck * a := by
        have hlin : C (a.coeff k0) * (C (b.coeff k) * a - C (a.coeff k) * b) -
            C (a.coeff k) * (C (b.coeff k0) * a - C (a.coeff k0) * b) = C ck * a := by
          simp only [ck, map_sub, map_mul]; ring
        rw [← hlin]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      rcases hcop with ⟨ua, ub, hub⟩
      have hc_div : q ∣ C ck := by
        have hlin : ua * (C ck * a) + ub * (C ck * b) = C ck := by
          calc
            ua * (C ck * a) + ub * (C ck * b) = C ck * (ua * a + ub * b) := by ring
            _ = C ck * 1 := by rw [hub]
            _ = C ck := mul_one _
        rw [← hlin]
        exact dvd_add (dvd_mul_of_dvd_right ha_div _) (dvd_mul_of_dvd_right hb_div _)
      by_contra hck
      exact hq_not_unit (isUnit_of_dvd_unit hc_div (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hck)))
    let c0 : K := a.coeff k0 / b.coeff k0
    have ha_eq : a = C c0 * b := by
      ext k
      rw [coeff_C_mul]
      have hk := hzero k
      dsimp [c0]
      field_simp [hk0]
      linear_combination -hk
    apply hnotK
    rw [IntermediateField.mem_bot]
    refine ⟨c0, ?_⟩
    have hb' := algMap_poly_ne_zero hb
    conv_rhs => rw [ha_eq]
    rw [map_mul, algMap_C, mul_div_cancel_right₀ _ hb']
  have hQ_deg : Q.natDegree = 0 := by
    rw [hQq, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hq_deg]
  change d = m.natDegree
  rw [← hG_deg, hGQ, Polynomial.natDegree_mul hM_prim.ne_zero hQ_ne, hM_deg, hQ_deg, add_zero]

theorem luroth_theorem (E : IntermediateField K (RatFunc K))
    (hE : E ≠ ⊥) :
    ∃ r : RatFunc K, r ∈ E ∧ E = IntermediateField.adjoin K {r} := by
  classical
  have hex_u : ∃ u ∈ E, u ∉ (⊥ : IntermediateField K (RatFunc K)) := by
    by_contra h
    push Not at h
    exact hE (le_antisymm (fun x hx => h x hx) bot_le)
  obtain ⟨u, huE, hu_notK⟩ := hex_u
  obtain ⟨au, bu, hbu, _, hu_eq⟩ := exists_coprime_rep u
  rw [hu_eq] at huE hu_notK
  have halg_u := alg_poly_of_rep E au bu hbu huE hu_notK
  have hX_int : IsIntegral E (RatFunc.X : RatFunc K) :=
    isAlgebraic_iff_isIntegral.mp ⟨_, halg_u.1, halg_u.2.2⟩
  let m : Polynomial E := minpoly E (RatFunc.X : RatFunc K)
  have hm_mon : m.Monic := minpoly.monic hX_int
  have hm_ne : m ≠ 0 := hm_mon.ne_zero
  have hex_j : ∃ j : ℕ, (m.coeff j).val ∉ (⊥ : IntermediateField K (RatFunc K)) := by
    by_contra hall
    push Not at hall
    choose c hc using fun j => IntermediateField.mem_bot.mp (hall j)
    let mK : Polynomial K := ∑ j ∈ Finset.range (m.natDegree + 1), Polynomial.monomial j (c j)
    have hm_eq : m = mK.map (algebraMap K E) := by
      ext j
      rw [Polynomial.coeff_map]
      by_cases hj : j ≤ m.natDegree
      · have hmKj : mK.coeff j = c j := by
          dsimp only [mK]
          rw [coeff_finset_sum, Finset.sum_eq_single j]
          · simp [Polynomial.coeff_monomial]
          · intro x _ hxj; simp [Polynomial.coeff_monomial, hxj]
          · intro hnj; exact (hnj (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
        rw [hmKj]
        exact (hc j).symm
      · have hmKj : mK.coeff j = 0 := by
          dsimp only [mK]
          rw [coeff_finset_sum]
          apply Finset.sum_eq_zero
          intro x hx
          have hxj : x ≠ j := by have := Finset.mem_range.mp hx; omega
          simp [Polynomial.coeff_monomial, hxj]
        rw [hmKj, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hmK_ne : mK ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hm_eq
      exact hm_ne hm_eq
    have hmK_eval : algebraMap (Polynomial K) (RatFunc K) mK = 0 := by
      have hev : Polynomial.aeval (RatFunc.X : RatFunc K) m = 0 := minpoly.aeval E _
      rw [hm_eq, Polynomial.aeval_map_algebraMap, aeval_ratFunc_X] at hev
      exact hev
    exact hmK_ne (algMap_poly_injective (by simpa using hmK_eval))
  obtain ⟨j0, hj0⟩ := hex_j
  let r : RatFunc K := (m.coeff j0).val
  have hrE : r ∈ E := (m.coeff j0).property
  obtain ⟨a, b, hb, hcop, hr_eq⟩ := exists_coprime_rep r
  let d : ℕ := max a.natDegree b.natDegree
  have hnotK : algebraMap (Polynomial K) (RatFunc K) a /
      algebraMap (Polynomial K) (RatFunc K) b ∉ (⊥ : IntermediateField K (RatFunc K)) := by
    rw [← hr_eq]; exact hj0
  have hd_eq_n : d = m.natDegree := luroth_deg_eq E m hm_mon rfl j0 a b hb hcop hr_eq hnotK
  let Kr : IntermediateField K (RatFunc K) := IntermediateField.adjoin K {r}
  have hKr_le_E : Kr ≤ E := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hrE)
  have hKr_r : r ∈ Kr := IntermediateField.subset_adjoin K {r} (Set.mem_singleton r)
  have halg_r := alg_poly_of_rep Kr a b hb (by rw [← hr_eq]; exact hKr_r) hnotK
  have hX_int_Kr : IsIntegral Kr (RatFunc.X : RatFunc K) :=
    isAlgebraic_iff_isIntegral.mp ⟨_, halg_r.1, halg_r.2.2⟩
  have hmin_Kr_le : (minpoly Kr (RatFunc.X : RatFunc K)).natDegree ≤ d :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd Kr _ halg_r.2.2) halg_r.1).trans halg_r.2.1
  have hfin_E : Module.finrank E (RatFunc K) = m.natDegree := by
    have h1 := IntermediateField.adjoin.finrank hX_int
    rw [ratFunc_eq_adjoin_X E] at h1
    have h2 : Module.finrank E (⊤ : IntermediateField E (RatFunc K)) =
        Module.finrank E (RatFunc K) :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h2, h1]
  have hfin_Kr : Module.finrank Kr (RatFunc K) = (minpoly Kr (RatFunc.X : RatFunc K)).natDegree := by
    have h1 := IntermediateField.adjoin.finrank hX_int_Kr
    rw [ratFunc_eq_adjoin_X Kr] at h1
    have h2 : Module.finrank Kr (⊤ : IntermediateField Kr (RatFunc K)) =
        Module.finrank Kr (RatFunc K) :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← h2, h1]
  have : FiniteDimensional Kr (RatFunc K) := by
    have h1 : FiniteDimensional Kr (IntermediateField.adjoin Kr ({RatFunc.X} : Set (RatFunc K))) :=
      IntermediateField.adjoin.finiteDimensional hX_int_Kr
    rw [ratFunc_eq_adjoin_X Kr] at h1
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  let incl : Kr →ₐ[K] E := IntermediateField.inclusion hKr_le_E
  let : Algebra Kr E := incl.toRingHom.toAlgebra
  have : IsScalarTower Kr E (RatFunc K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional Kr E := Module.Finite.left Kr E (RatFunc K)
  have : FiniteDimensional E (RatFunc K) := Module.Finite.right Kr E (RatFunc K)
  have : Module.Free Kr E := Module.Free.of_divisionRing Kr E
  have htower := Module.finrank_mul_finrank Kr E (RatFunc K)
  have hfin_pos : 0 < Module.finrank E (RatFunc K) := Module.finrank_pos
  have hfin_KrE_pos : 0 < Module.finrank Kr E := Module.finrank_pos
  have hfin_KrE_eq_one : Module.finrank Kr E = 1 := by
    have hle : Module.finrank Kr E * Module.finrank E (RatFunc K) ≤ Module.finrank E (RatFunc K) := by
      rw [htower, hfin_Kr, hfin_E]
      dsimp only [d] at hd_eq_n hmin_Kr_le
      rw [← hd_eq_n]
      exact hmin_Kr_le
    nlinarith
  refine ⟨r, hrE, le_antisymm ?_ hKr_le_E⟩
  intro x hxE
  have hsurj : Function.Surjective (Algebra.linearMap Kr E) := by
    have hinj : Function.Injective (Algebra.linearMap Kr E) := (algebraMap Kr E).injective
    have hfin_eq : Module.finrank Kr Kr = Module.finrank Kr E := by
      rw [Module.finrank_self, hfin_KrE_eq_one]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj
  obtain ⟨y, hy⟩ := hsurj ⟨x, hxE⟩
  have hxy : x = y.val := congrArg Subtype.val hy.symm
  rw [hxy]
  exact y.property

private lemma ratFunc_mem_adjoin_iff (r u : RatFunc K) :
    u ∈ IntermediateField.adjoin K ({r} : Set (RatFunc K)) ↔
      ∃ A B : Polynomial K, B.aeval r ≠ 0 ∧ IsCoprime A B ∧
        u = A.aeval r / B.aeval r := by
  classical
  constructor
  · intro hu
    let S : Subfield (RatFunc K) := {
      carrier := {x | ∃ A B : Polynomial K, B.aeval r ≠ 0 ∧ x = A.aeval r / B.aeval r}
      mul_mem' := by
        rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
        exact ⟨A1 * A2, B1 * B2, by rw [map_mul]; exact mul_ne_zero hB1 hB2, by simp [div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩, add_mem' := by
        rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
        refine ⟨A1 * B2 + A2 * B1, B1 * B2, by rw [map_mul]; exact mul_ne_zero hB1 hB2, ?_⟩
        simp only [map_add, map_mul]
        field_simp [hB1, hB2]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨A1, B1, hB1, rfl⟩
        exact ⟨-A1, B1, hB1, by simp [neg_div]⟩
      inv_mem' := by
        rintro x ⟨A1, B1, hB1, rfl⟩
        by_cases hA1 : A1.aeval r = 0
        · exact ⟨0, 1, by simp, by simp [hA1]⟩
        · exact ⟨B1, A1, hA1, by simp [inv_div]⟩
    }
    let F : IntermediateField K (RatFunc K) := {
      S with
      algebraMap_mem' := fun c => ⟨C c, 1, by simp, by simp⟩
    }
    have hle : IntermediateField.adjoin K ({r} : Set (RatFunc K)) ≤ F := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨Polynomial.X, 1, by simp, by simp⟩
    obtain ⟨A0, B0, hB0, hu_eq⟩ := hle hu
    let g := EuclideanDomain.gcd A0 B0
    have hg_ne : g ≠ 0 := by
      intro h
      have hB0_z : B0 = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h).2
      rw [hB0_z, map_zero] at hB0
      exact hB0 rfl
    obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left A0 B0
    obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right A0 B0
    change A0 = g * A at hA
    change B0 = g * B at hB
    have hB_aeval : B.aeval r ≠ 0 := by
      rw [hB, map_mul] at hB0
      exact right_ne_zero_of_mul hB0
    have hg_aeval : g.aeval r ≠ 0 := by
      rw [hB, map_mul] at hB0
      exact left_ne_zero_of_mul hB0
    have hcop : IsCoprime A B := by
      refine ⟨EuclideanDomain.gcdA A0 B0, EuclideanDomain.gcdB A0 B0, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc
        g * (EuclideanDomain.gcdA A0 B0 * A + EuclideanDomain.gcdB A0 B0 * B)
            = (g * A) * EuclideanDomain.gcdA A0 B0 + (g * B) * EuclideanDomain.gcdB A0 B0 := by ring
        _ = A0 * EuclideanDomain.gcdA A0 B0 + B0 * EuclideanDomain.gcdB A0 B0 := by rw [← hA, ← hB]
        _ = g := (EuclideanDomain.gcd_eq_gcd_ab A0 B0).symm
        _ = g * 1 := (mul_one g).symm
    refine ⟨A, B, hB_aeval, hcop, ?_⟩
    rw [hu_eq, hA, hB, map_mul, map_mul]
    field_simp [hg_aeval, hB_aeval]
  · rintro ⟨A, B, _, _, rfl⟩
    have haeval : ∀ p : Polynomial K,
        p.aeval r ∈ IntermediateField.adjoin K ({r} : Set (RatFunc K)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n c =>
        rw [monomial_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (pow_mem (IntermediateField.subset_adjoin K {r} (Set.mem_singleton r)) n)
    exact div_mem (haeval A) (haeval B)

private lemma poly_eq_comp_of_mem_adjoin_poly (v f : Polynomial K) (hv : 1 ≤ v.natDegree)
    (hf : algebraMap (Polynomial K) (RatFunc K) f ∈
      IntermediateField.adjoin K ({algebraMap (Polynomial K) (RatFunc K) v} : Set (RatFunc K))) :
    ∃ A : Polynomial K, f = A.comp v := by
  obtain ⟨A, B, hB_aeval, hcop, hdiv⟩ := (ratFunc_mem_adjoin_iff _ _).mp hf
  have haeval_comp : ∀ p : Polynomial K,
      p.aeval (algebraMap (Polynomial K) (RatFunc K) v) =
        algebraMap (Polynomial K) (RatFunc K) (p.comp v) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
    | monomial n c =>
      rw [monomial_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        map_mul, map_pow, algMap_C]
  rw [haeval_comp, haeval_comp] at hdiv
  rw [haeval_comp] at hB_aeval
  have hmul : f * B.comp v = A.comp v := by
    apply algMap_poly_injective
    rw [map_mul, hdiv, div_mul_cancel₀ _ hB_aeval]
  rcases hcop with ⟨U, V, hUV⟩
  have hcomp_one : U.comp v * A.comp v + V.comp v * B.comp v = 1 := by
    have h1 := congrArg (fun p : Polynomial K => p.comp v) hUV
    simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using h1
  have hB_unit : IsUnit (B.comp v) := by
    apply isUnit_of_dvd_one
    rw [← hcomp_one]
    exact dvd_add (dvd_mul_of_dvd_right ⟨f, by rw [← hmul, mul_comm]⟩ _) (dvd_mul_left _ _)
  have hB_comp_deg : (B.comp v).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB_unit
  rw [Polynomial.natDegree_comp] at hB_comp_deg
  have hB_deg : B.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hB_comp_deg with h | h
    · exact h
    · omega
  have hB_ne : B ≠ 0 := by
    intro hz; rw [hz, Polynomial.zero_comp, map_zero] at hB_aeval; exact hB_aeval rfl
  have hc_ne : B.coeff 0 ≠ 0 := by
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero hB_deg
    intro hc; rw [hc, map_zero] at h0; exact hB_ne h0
  refine ⟨C (B.coeff 0)⁻¹ * A, ?_⟩
  have hB_eq : B.comp v = C (B.coeff 0) := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hB_deg]
    exact Polynomial.C_comp
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← hmul, hB_eq]
  rw [mul_comm f (C (B.coeff 0)), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]

private lemma exists_poly_gen_of_nonconst_mem (r : RatFunc K) (a b f : Polynomial K)
    (hb : b ≠ 0) (hcop : IsCoprime a b)
    (hr_eq : r = algebraMap (Polynomial K) (RatFunc K) a / algebraMap (Polynomial K) (RatFunc K) b)
    (hd2 : 2 ≤ max a.natDegree b.natDegree) (hf_deg : 1 ≤ f.natDegree)
    (hf_mem : algebraMap (Polynomial K) (RatFunc K) f ∈
      IntermediateField.adjoin K ({r} : Set (RatFunc K))) :
    ∃ v : Polynomial K, v.natDegree = max a.natDegree b.natDegree ∧
      IntermediateField.adjoin K ({r} : Set (RatFunc K)) =
        IntermediateField.adjoin K ({algebraMap (Polynomial K) (RatFunc K) v} : Set (RatFunc K)) := by
  let d := max a.natDegree b.natDegree
  obtain ⟨A1, B1, hB1_aeval, hcop1, hf_div⟩ := (ratFunc_mem_adjoin_iff r _).mp hf_mem
  have hB1_ne : B1 ≠ 0 := by
    intro hz; rw [hz, map_zero] at hB1_aeval; exact hB1_aeval rfl
  let N := max A1.natDegree B1.natDegree
  have hHA_eq := homog_ratFunc (N := N) (f := A1) (a := a) (b := b) (le_max_left _ _) hb
  have hHB_eq := homog_ratFunc (N := N) (f := B1) (a := a) (b := b) (le_max_right _ _) hb
  have hmul_hom : f * homog N B1 a b = homog N A1 a b := by
    apply algMap_poly_injective
    rw [map_mul, hHA_eq, hHB_eq, ← hr_eq, hf_div]
    have hbN : (algebraMap (Polynomial K) (RatFunc K) b) ^ N ≠ 0 :=
      pow_ne_zero N (algMap_poly_ne_zero hb)
    field_simp [hB1_aeval, hbN]
  have hHB_dvd_HA : homog N B1 a b ∣ homog N A1 a b := ⟨f, by rw [← hmul_hom, mul_comm]⟩
  rcases hcop1 with ⟨U1, V1, hUV1⟩
  let L := max (U1.natDegree + N) (V1.natDegree + N)
  have hU_deg : U1.natDegree ≤ L - N := by dsimp [L]; omega
  have hV_deg : V1.natDegree ≤ L - N := by dsimp [L]; omega
  have hbez_hom : homog (L - N) U1 a b * homog N A1 a b +
      homog (L - N) V1 a b * homog N B1 a b = b ^ L := by
    apply algMap_poly_injective
    have hLN : L - N + N = L := Nat.sub_add_cancel (by dsimp [L]; omega)
    rw [map_add, map_mul, map_mul, homog_ratFunc hU_deg hb, homog_ratFunc (le_max_left _ _) hb,
      homog_ratFunc hV_deg hb, homog_ratFunc (le_max_right _ _) hb, map_pow]
    have h1 := congrArg (Polynomial.aeval (algebraMap (Polynomial K) (RatFunc K) a /
      algebraMap (Polynomial K) (RatFunc K) b)) hUV1
    simp only [map_add, map_mul, map_one] at h1
    calc
      _ = (algebraMap (Polynomial K) (RatFunc K) b) ^ (L - N + N) *
            (Polynomial.aeval _ U1 * Polynomial.aeval _ A1 +
              Polynomial.aeval _ V1 * Polynomial.aeval _ B1) := by rw [pow_add]; ring
      _ = (algebraMap (Polynomial K) (RatFunc K) b) ^ L * 1 := by rw [hLN, h1]
      _ = (algebraMap (Polynomial K) (RatFunc K) b) ^ L := mul_one _
  have hHB_dvd_bL : homog N B1 a b ∣ b ^ L := by
    rw [← hbez_hom]
    exact dvd_add (dvd_mul_of_dvd_right hHB_dvd_HA _) (dvd_mul_left _ _)
  by_cases hm0 : B1.natDegree = 0
  · have hN_pos : 1 ≤ N := by
      by_contra hN0
      have hA0 : A1.natDegree = 0 := by dsimp [N] at hN0; omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.eq_C_of_natDegree_eq_zero hm0] at hf_div
      simp only [Polynomial.aeval_C] at hf_div
      have hf_C : f = C (A1.coeff 0 / B1.coeff 0) := by
        apply algMap_poly_injective
        rw [hf_div, algMap_C, map_div₀]
      rw [hf_C, Polynomial.natDegree_C] at hf_deg
      omega
    have hHB_val : homog N B1 a b = C (B1.coeff 0) * b ^ N := by
      simp only [homog]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul, zero_mul]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos N))).elim
    have hb_dvd_HA : b ∣ homog N A1 a b := by
      have h1 : b ∣ b ^ N := dvd_pow_self b (by omega)
      have h2 : b ^ N ∣ homog N B1 a b := ⟨C (B1.coeff 0), by rw [hHB_val, mul_comm]⟩
      exact h1.trans (h2.trans hHB_dvd_HA)
    have hb_dvd_lead : b ∣ C (A1.coeff N) * a ^ N := by
      have hsplit : homog N A1 a b = C (A1.coeff N) * a ^ N +
          ∑ i ∈ Finset.range N, C (A1.coeff i) * a ^ i * b ^ (N - i) := by
        rw [homog, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      have hsum_dvd : b ∣ ∑ i ∈ Finset.range N, C (A1.coeff i) * a ^ i * b ^ (N - i) := by
        apply Finset.dvd_sum
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
      have hsub := dvd_sub hb_dvd_HA hsum_dvd
      rwa [hsplit, add_sub_cancel_right] at hsub
    have hAN_ne : A1.coeff N ≠ 0 := by
      have hAN : A1.natDegree = N := by dsimp [N]; omega
      rw [← hAN]
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro hA0
      have : A1.natDegree = 0 := by rw [hA0]; simp
      omega
    have hb_unit : IsUnit b := by
      have h1 : b ∣ a ^ N := by
        rcases hb_dvd_lead with ⟨k, hk⟩
        refine ⟨C (A1.coeff N)⁻¹ * k, ?_⟩
        apply mul_left_cancel₀ (show C (A1.coeff N) ≠ 0 by simp [hAN_ne])
        calc
          C (A1.coeff N) * a ^ N = b * k := hk
          _ = C 1 * (b * k) := by simp
          _ = C (A1.coeff N * (A1.coeff N)⁻¹) * (b * k) := by rw [mul_inv_cancel₀ hAN_ne]
          _ = C (A1.coeff N) * (b * (C (A1.coeff N)⁻¹ * k)) := by rw [map_mul]; ring
      exact (hcop.symm.pow_right (n := N)).isUnit_of_dvd h1
    have hb_deg0 : b.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb_unit
    have hb0_ne : b.coeff 0 ≠ 0 := by
      have h0 := Polynomial.eq_C_of_natDegree_eq_zero hb_deg0
      intro hc; rw [hc, map_zero] at h0; exact hb h0
    let v : Polynomial K := C (b.coeff 0)⁻¹ * a
    have hv_deg : v.natDegree = d := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hb0_ne)]
      dsimp [d]; omega
    have hv_eq_r : algebraMap (Polynomial K) (RatFunc K) v = r := by
      rw [hr_eq]
      conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0]
      simp only [v, map_mul, algMap_C, map_inv₀, div_eq_inv_mul]
    exact ⟨v, hv_deg, by rw [hv_eq_r]⟩
  · let m := B1.natDegree
    have hm_pos : 1 ≤ m := by omega
    let Htilde : Polynomial K := homog m B1 a b
    have hHB_factor : homog N B1 a b = b ^ (N - m) * Htilde := by
      apply algMap_poly_injective
      have hNm : N - m + m = N := Nat.sub_add_cancel (le_max_right _ _)
      rw [map_mul, map_pow, homog_ratFunc (le_max_right _ _) hb, homog_ratFunc le_rfl hb,
        ← mul_assoc, ← pow_add, hNm]
    have hHt_dvd_bL : Htilde ∣ b ^ L := (dvd_mul_left Htilde (b ^ (N - m))).trans (hHB_factor ▸ hHB_dvd_bL)
    have hHt_cop_b : IsCoprime Htilde b := by
      have hsplit : Htilde = C (B1.coeff m) * a ^ m +
          ∑ i ∈ Finset.range m, C (B1.coeff i) * a ^ i * b ^ (m - i) := by
        rw [show Htilde = homog m B1 a b from rfl, homog, Finset.sum_range_succ, Nat.sub_self,
          pow_zero, mul_one, add_comm]
      have hsum_dvd : b ∣ ∑ i ∈ Finset.range m, C (B1.coeff i) * a ^ i * b ^ (m - i) := by
        apply Finset.dvd_sum
        intro i hi
        have him : i < m := Finset.mem_range.mp hi
        exact dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
      rcases hsum_dvd with ⟨s, hs⟩
      have hlead_ne : B1.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB1_ne
      have hcop_lead : IsCoprime (C (B1.coeff m) * a ^ m) b := by
        have hC_cop : IsCoprime (C (B1.coeff m)) b :=
          ⟨C (B1.coeff m)⁻¹, 0, by rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ hlead_ne, map_one]⟩
        exact hC_cop.mul_left hcop.pow_left
      rcases hcop_lead with ⟨u, v, huv⟩
      refine ⟨u, v - u * s, ?_⟩
      rw [hsplit, hs]
      linear_combination huv
    have hHt_unit : IsUnit Htilde := (hHt_cop_b.pow_right (n := L)).isUnit_of_dvd hHt_dvd_bL
    have hHt_deg0 : Htilde.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hHt_unit
    have hd2' : 2 ≤ d := hd2
    have htop_zero : Htilde.coeff (m * d) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hHt_deg0]; nlinarith)
    rw [homog_coeff_top (le_max_left _ _) (le_max_right _ _)] at htop_zero
    have hbd_ne : b.coeff d ≠ 0 := by
      intro hbd0
      have ha_eq : a.natDegree = d := by
        by_contra hne
        have hbe : b.natDegree = d := by dsimp [d] at hne ⊢; omega
        have hlc : b.coeff b.natDegree = 0 := by rw [hbe]; exact hbd0
        exact (Polynomial.leadingCoeff_ne_zero.mpr hb) hlc
      have had_ne : a.coeff d ≠ 0 := by
        rw [← ha_eq]
        apply Polynomial.leadingCoeff_ne_zero.mpr
        intro ha0
        have : a.natDegree = 0 := by rw [ha0]; simp
        omega
      have hsum : ∑ i ∈ Finset.range (m + 1),
          B1.coeff i * (a.coeff d) ^ i * (b.coeff d) ^ (m - i) =
          B1.coeff m * (a.coeff d) ^ m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i hi hne
          have him : i < m := by rw [Finset.mem_range] at hi; omega
          rw [hbd0, zero_pow (by omega), mul_zero]
        · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
      rw [hsum] at htop_zero
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hB1_ne) (pow_ne_zero m had_ne)) htop_zero
    let lam : K := a.coeff d / b.coeff d
    have hB1_root : B1.eval lam = 0 := by
      rw [Polynomial.eval_eq_sum_range]
      change ∑ i ∈ Finset.range (m + 1), B1.coeff i * lam ^ i = 0
      have hmul_b : (b.coeff d) ^ m *
          ∑ i ∈ Finset.range (m + 1), B1.coeff i * lam ^ i = 0 := by
        rw [Finset.mul_sum, ← htop_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : (b.coeff d) ^ m = (b.coeff d) ^ (m - i) * (b.coeff d) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel him]
        rw [hpow]
        dsimp [lam]
        rw [div_pow]
        have hbi : (b.coeff d) ^ i ≠ 0 := pow_ne_zero i hbd_ne
        dsimp only [d] at hbi ⊢
        field_simp [hbi]
      exact (mul_eq_zero.mp hmul_b).resolve_left (pow_ne_zero m hbd_ne)
    obtain ⟨B2, hB2⟩ := Polynomial.dvd_iff_isRoot.mpr hB1_root
    have hB2_ne : B2 ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hB2; exact hB1_ne hB2
    have hB2_deg : B2.natDegree = m - 1 := by
      have h1 := congrArg Polynomial.natDegree hB2
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hB2_ne,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    have hHt_fac : Htilde = (a - C lam * b) * homog (m - 1) B2 a b := by
      have hm1 : 1 + (m - 1) = m := by omega
      have h := homog_mul (r := 1) (s := m - 1) (f := Polynomial.X - C lam) (g := B2) (a := a) (b := b)
        (by rw [Polynomial.natDegree_X_sub_C]) (by omega) hb
      rw [hm1, ← hB2, homog_linear] at h
      exact h
    have hlin_unit : IsUnit (a - C lam * b) := isUnit_of_mul_isUnit_left (hHt_fac ▸ hHt_unit)
    have hlin_deg0 : (a - C lam * b).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hlin_unit
    let u0 : K := (a - C lam * b).coeff 0
    have hu0_ne : u0 ≠ 0 := by
      have h0 : a - C lam * b = C u0 := Polynomial.eq_C_of_natDegree_eq_zero hlin_deg0
      intro hc; rw [hc, map_zero] at h0; exact hlin_unit.ne_zero h0
    have ha_eq : a = C lam * b + C u0 := by
      have h0 : a - C lam * b = C u0 := Polynomial.eq_C_of_natDegree_eq_zero hlin_deg0
      linear_combination h0
    have hb_deg_eq : b.natDegree = d := by
      apply le_antisymm (le_max_right _ _)
      have ha_le : a.natDegree ≤ b.natDegree := by
        rw [ha_eq]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_C]; omega))
      exact max_le ha_le le_rfl
    refine ⟨b, hb_deg_eq, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hr_in : r = algebraMap K (RatFunc K) lam +
          algebraMap K (RatFunc K) u0 / algebraMap (Polynomial K) (RatFunc K) b := by
        have hb' := algMap_poly_ne_zero hb
        rw [hr_eq, ha_eq, map_add, map_mul, algMap_C, algMap_C]
        field_simp [hb']
      rw [hr_in]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (div_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)))
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hb_in : algebraMap (Polynomial K) (RatFunc K) b =
          algebraMap K (RatFunc K) u0 / (r - algebraMap K (RatFunc K) lam) := by
        have hb' := algMap_poly_ne_zero hb
        have hdiff : r - algebraMap K (RatFunc K) lam =
            algebraMap K (RatFunc K) u0 / algebraMap (Polynomial K) (RatFunc K) b := by
          rw [hr_eq, ha_eq, map_add, map_mul, algMap_C, algMap_C]
          field_simp [hb']
          ring
        have hu0' : algebraMap K (RatFunc K) u0 ≠ 0 := fun z =>
          hu0_ne ((algebraMap K (RatFunc K)).injective (by simpa using z))
        rw [hdiff]
        field_simp [hb', hu0']
      rw [hb_in]
      exact div_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
          (IntermediateField.algebraMap_mem _ _))

theorem poly_luroth_gen (P Q : Polynomial K)
    (hnot_top : IntermediateField.adjoin K
      ({algebraMap (Polynomial K) (RatFunc K) P,
        algebraMap (Polynomial K) (RatFunc K) Q} : Set (RatFunc K)) ≠ ⊤) :
    ∃ (v A B : Polynomial K), 2 ≤ v.natDegree ∧ P = A.comp v ∧ Q = B.comp v := by
  let M : IntermediateField K (RatFunc K) := IntermediateField.adjoin K
    ({algebraMap (Polynomial K) (RatFunc K) P,
      algebraMap (Polynomial K) (RatFunc K) Q} : Set (RatFunc K))
  have hP_mem : algebraMap (Polynomial K) (RatFunc K) P ∈ M :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hQ_mem : algebraMap (Polynomial K) (RatFunc K) Q ∈ M :=
    IntermediateField.subset_adjoin K _ (by simp)
  by_cases hM_bot : M = ⊥
  · obtain ⟨cP, hcP⟩ := IntermediateField.mem_bot.mp (hM_bot ▸ hP_mem)
    obtain ⟨cQ, hcQ⟩ := IntermediateField.mem_bot.mp (hM_bot ▸ hQ_mem)
    have hP_C : P = C cP := algMap_poly_injective (by rw [algMap_C, hcP])
    have hQ_C : Q = C cQ := algMap_poly_injective (by rw [algMap_C, hcQ])
    exact ⟨Polynomial.X ^ 2, C cP, C cQ, by simp,
      by rw [Polynomial.C_comp]; exact hP_C, by rw [Polynomial.C_comp]; exact hQ_C⟩
  obtain ⟨r, hrM, hMr⟩ := luroth_theorem M hM_bot
  obtain ⟨a, b, hb, hcop, hr_eq⟩ := exists_coprime_rep r
  let d := max a.natDegree b.natDegree
  have hd_ge_2 : 2 ≤ d := by
    by_contra hlt
    have hd_le_1 : d ≤ 1 := by omega
    have ha_le : a.natDegree ≤ 1 := (le_max_left _ _).trans hd_le_1
    have hb_le : b.natDegree ≤ 1 := (le_max_right _ _).trans hd_le_1
    have hr_notK : r ∉ (⊥ : IntermediateField K (RatFunc K)) := by
      intro hbot
      apply hM_bot
      rw [hMr, eq_bot_iff]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hbot)
    have hlin : a = C (a.coeff 0) + C (a.coeff 1) * Polynomial.X ∧
        b = C (b.coeff 0) + C (b.coeff 1) * Polynomial.X := by
      constructor <;>
      · ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    have hdet : a.coeff 1 * b.coeff 0 - a.coeff 0 * b.coeff 1 ≠ 0 := by
      intro h0
      apply hr_notK
      rw [IntermediateField.mem_bot]
      by_cases hb1 : b.coeff 1 = 0
      · have hb0 : b.coeff 0 ≠ 0 := by
          intro hz; apply hb; rw [hlin.2, hz, hb1]; simp
        have ha1 : a.coeff 1 = 0 := by
          rw [hb1, mul_zero, sub_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_right hb0
        let c0 : K := a.coeff 0 / b.coeff 0
        refine ⟨c0, ?_⟩
        conv_rhs => rw [hr_eq, hlin.1, hlin.2, ha1, hb1]
        simp only [map_zero, zero_mul, add_zero, algMap_C, c0, map_div₀]
      · let c1 : K := a.coeff 1 / b.coeff 1
        refine ⟨c1, ?_⟩
        have ha_eq : a = C c1 * b := by
          have h0' : a.coeff 0 = c1 * b.coeff 0 := by
            dsimp [c1]; field_simp [hb1]; linear_combination -h0
          have h1' : a.coeff 1 = c1 * b.coeff 1 := by
            dsimp [c1]; exact (div_mul_cancel₀ _ hb1).symm
          calc
            a = C (a.coeff 0) + C (a.coeff 1) * Polynomial.X := hlin.1
            _ = C c1 * (C (b.coeff 0) + C (b.coeff 1) * Polynomial.X) := by
                rw [h0', h1', map_mul, map_mul]; ring
            _ = C c1 * b := by rw [← hlin.2]
        have hb' := algMap_poly_ne_zero hb
        conv_rhs => rw [hr_eq, ha_eq]
        rw [map_mul, algMap_C, mul_div_cancel_right₀ _ hb']
    have hX_mem : (RatFunc.X : RatFunc K) ∈ M := by
      have hdenom_ne : algebraMap K (RatFunc K) (a.coeff 1) -
          r * algebraMap K (RatFunc K) (b.coeff 1) ≠ 0 := by
        intro h0
        apply hr_notK
        rw [IntermediateField.mem_bot]
        by_cases hb1 : b.coeff 1 = 0
        · rw [hb1, map_zero, mul_zero, sub_zero] at h0
          have ha1 : a.coeff 1 = 0 := (algebraMap K (RatFunc K)).injective (by simpa using h0)
          rw [ha1, hb1, zero_mul, mul_zero, sub_self] at hdet
          exact (hdet rfl).elim
        · refine ⟨a.coeff 1 / b.coeff 1, ?_⟩
          have hb1' : algebraMap K (RatFunc K) (b.coeff 1) ≠ 0 := fun z =>
            hb1 ((algebraMap K (RatFunc K)).injective (by simpa using z))
          rw [map_div₀]
          symm
          apply eq_div_of_mul_eq hb1'
          linear_combination -h0
      have hX_eq : (RatFunc.X : RatFunc K) =
          (r * algebraMap K (RatFunc K) (b.coeff 0) - algebraMap K (RatFunc K) (a.coeff 0)) /
            (algebraMap K (RatFunc K) (a.coeff 1) - r * algebraMap K (RatFunc K) (b.coeff 1)) := by
        have hb' := algMap_poly_ne_zero hb
        have hab_rel : r * algebraMap (Polynomial K) (RatFunc K) b =
            algebraMap (Polynomial K) (RatFunc K) a := by
          rw [hr_eq, div_mul_cancel₀ _ hb']
        have ha_ev : algebraMap (Polynomial K) (RatFunc K) a =
            algebraMap K (RatFunc K) (a.coeff 0) +
              algebraMap K (RatFunc K) (a.coeff 1) * RatFunc.X := by
          conv_lhs => rw [hlin.1]
          simp only [map_add, map_mul, algMap_C]; rfl
        have hb_ev : algebraMap (Polynomial K) (RatFunc K) b =
            algebraMap K (RatFunc K) (b.coeff 0) +
              algebraMap K (RatFunc K) (b.coeff 1) * RatFunc.X := by
          conv_lhs => rw [hlin.2]
          simp only [map_add, map_mul, algMap_C]; rfl
        rw [ha_ev, hb_ev] at hab_rel
        apply eq_div_of_mul_eq hdenom_ne
        linear_combination -hab_rel
      rw [hX_eq]
      exact div_mem
        (sub_mem (mul_mem hrM (IntermediateField.algebraMap_mem M _)) (IntermediateField.algebraMap_mem M _))
        (sub_mem (IntermediateField.algebraMap_mem M _) (mul_mem hrM (IntermediateField.algebraMap_mem M _)))
    apply hnot_top
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin M ({RatFunc.X} : Set (RatFunc K)) := by
      rw [ratFunc_eq_adjoin_X M]; trivial
    have hle : IntermediateField.adjoin M ({RatFunc.X} : Set (RatFunc K)) ≤
        (⊥ : IntermediateField M (RatFunc K)) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      change RatFunc.X ∈ (⊥ : IntermediateField M (RatFunc K))
      rw [IntermediateField.mem_bot]
      exact ⟨⟨RatFunc.X, hX_mem⟩, rfl⟩
    obtain ⟨⟨x, hxM⟩, hxz⟩ := IntermediateField.mem_bot.mp (hle hz)
    exact hxz ▸ hxM
  have hex_nc : ∃ f : Polynomial K, 1 ≤ f.natDegree ∧
      algebraMap (Polynomial K) (RatFunc K) f ∈ IntermediateField.adjoin K ({r} : Set (RatFunc K)) := by
    by_cases hP1 : 1 ≤ P.natDegree
    · exact ⟨P, hP1, hMr ▸ hP_mem⟩
    · by_cases hQ1 : 1 ≤ Q.natDegree
      · exact ⟨Q, hQ1, hMr ▸ hQ_mem⟩
      · exfalso
        have hP0 : P.natDegree = 0 := by omega
        have hQ0 : Q.natDegree = 0 := by omega
        apply hM_bot
        rw [eq_bot_iff]
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ (rfl | rfl)
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, algMap_C]
          exact IntermediateField.mem_bot.mpr ⟨P.coeff 0, rfl⟩
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, algMap_C]
          exact IntermediateField.mem_bot.mpr ⟨Q.coeff 0, rfl⟩
  obtain ⟨f, hf_deg, hf_mem⟩ := hex_nc
  obtain ⟨v, hv_deg, hKv⟩ := exists_poly_gen_of_nonconst_mem r a b f hb hcop hr_eq hd_ge_2 hf_deg hf_mem
  have hv_ge_2 : 2 ≤ v.natDegree := by omega
  have hP_in : algebraMap (Polynomial K) (RatFunc K) P ∈
      IntermediateField.adjoin K ({algebraMap (Polynomial K) (RatFunc K) v} : Set (RatFunc K)) := by
    rw [← hKv, ← hMr]; exact hP_mem
  have hQ_in : algebraMap (Polynomial K) (RatFunc K) Q ∈
      IntermediateField.adjoin K ({algebraMap (Polynomial K) (RatFunc K) v} : Set (RatFunc K)) := by
    rw [← hKv, ← hMr]; exact hQ_mem
  obtain ⟨A, hA⟩ := poly_eq_comp_of_mem_adjoin_poly v P (by omega) hP_in
  obtain ⟨B, hB⟩ := poly_eq_comp_of_mem_adjoin_poly v Q (by omega) hQ_in
  exact ⟨v, A, B, hv_ge_2, hA, hB⟩

end
end Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
