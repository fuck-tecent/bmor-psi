import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.LurothConductor

/-!
# Abhyankar-Moh-Suzuki Theorem via Makar-Limanov Elementary Proof

This module proves:
1. `ams_divisibility`: If `f₀, g₀ : Polynomial ℂ` have positive degrees and
   `∃ R : A, eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X`, then
   `f₀.natDegree ∣ g₀.natDegree ∨ g₀.natDegree ∣ f₀.natDegree`.
2. `rectify_smooth_curve_to_line`: Under the same hypotheses, there exists a polynomial
   automorphism `Φ : Fin 2 → A` (`Inv Φ`) mapping `(f₀(t), g₀(t))` to `(c * t + d, 0)`
   with `c ≠ 0`, and hence mapping `V(H)` onto `{v = 0}`.
-/

noncomputable section

namespace AsymCurve

open MvPolynomial

/-! ### Part 1: The ring `L = ℂ[f, f⁻¹][g]`, lex order, and `gapL` -/

abbrev LPoly := Polynomial (LaurentPolynomial ℂ)

abbrev MonIdx := Lex (ℤ × ℤ)

def mkIdx (j : ℕ) (i : ℤ) : MonIdx := toLex ((j : ℤ), i)

noncomputable def coeffL (h : LPoly) (p : MonIdx) : ℂ :=
  if 0 ≤ (ofLex p).1 then (h.coeff (ofLex p).1.toNat).coeff (ofLex p).2 else 0

lemma coeffL_mkIdx (h : LPoly) (j : ℕ) (i : ℤ) :
    coeffL h (mkIdx j i) = (h.coeff j).coeff i := by
  simp [coeffL, mkIdx]

lemma coeffL_zero (p : MonIdx) : coeffL 0 p = 0 := by
  simp [coeffL]

lemma coeffL_add (h₁ h₂ : LPoly) (p : MonIdx) :
    coeffL (h₁ + h₂) p = coeffL h₁ p + coeffL h₂ p := by
  simp only [coeffL, Polynomial.coeff_add]
  split_ifs
  · rfl
  · simp

lemma coeffL_sub (h₁ h₂ : LPoly) (p : MonIdx) :
    coeffL (h₁ - h₂) p = coeffL h₁ p - coeffL h₂ p := by
  simp only [coeffL, Polynomial.coeff_sub]
  split_ifs
  · rfl
  · simp

lemma coeffL_neg (h : LPoly) (p : MonIdx) :
    coeffL (-h) p = -coeffL h p := by
  simp only [coeffL, Polynomial.coeff_neg]
  split_ifs
  · rfl
  · simp

lemma coeffL_C_mul (c : ℂ) (h : LPoly) (p : MonIdx) :
    coeffL (Polynomial.C (LaurentPolynomial.C c) * h) p = c * coeffL h p := by
  simp only [coeffL, Polynomial.coeff_C_mul]
  split_ifs
  · change (LaurentPolynomial.C c * h.coeff (ofLex p).1.toNat).coeff (ofLex p).2 = _
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  · simp

lemma laurent_coeff_T_mul (k : ℤ) (q : LaurentPolynomial ℂ) (i : ℤ) :
    (LaurentPolynomial.T k * q).coeff i = q.coeff (i - k) := by
  induction q using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add]
    change (LaurentPolynomial.T k * a).coeff i + (LaurentPolynomial.T k * b).coeff i =
      a.coeff (i - k) + b.coeff (i - k)
    rw [ha, hb]
  | C_mul_T m c =>
    have hmul : LaurentPolynomial.T k * (LaurentPolynomial.C c * LaurentPolynomial.T m) =
        LaurentPolynomial.C c * LaurentPolynomial.T (k + m) := by
      rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add]
    have hsingle : ∀ (n : ℤ) (a : ℂ),
        (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff = Finsupp.single n a := fun n a => by
      rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
    rw [hmul, hsingle, hsingle, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : k + m = i
    · have h2 : m = i - k := by omega
      rw [if_pos h, if_pos h2]
    · have h2 : m ≠ i - k := by omega
      rw [if_neg h, if_neg h2]

lemma coeffL_T_mul (k : ℤ) (h : LPoly) (p : MonIdx) :
    coeffL (Polynomial.C (LaurentPolynomial.T k) * h) p = coeffL h (p - toLex (0, k)) := by
  simp only [coeffL, Polynomial.coeff_C_mul]
  have h1 : (ofLex (p - toLex (0, k))).1 = (ofLex p).1 := by
    change (ofLex p).1 - 0 = (ofLex p).1; ring
  have h2 : (ofLex (p - toLex (0, k))).2 = (ofLex p).2 - k := rfl
  rw [h1, h2]
  split_ifs
  · exact laurent_coeff_T_mul k _ _
  · rfl

noncomputable def suppL (h : LPoly) : Finset MonIdx :=
  h.support.biUnion fun j => (h.coeff j).coeff.support.image fun i => mkIdx j i

lemma mem_suppL_iff (h : LPoly) (p : MonIdx) :
    p ∈ suppL h ↔ coeffL h p ≠ 0 := by
  unfold suppL
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hi⟩
    obtain ⟨i, hi_supp, rfl⟩ := Finset.mem_image.mp hi
    rw [coeffL_mkIdx]
    exact Finsupp.mem_support_iff.mp hi_supp
  · intro hne
    have h0 : 0 ≤ (ofLex p).1 := by
      by_contra hlt
      exact hne (by simp [coeffL, hlt])
    have hc : (h.coeff (ofLex p).1.toNat).coeff (ofLex p).2 ≠ 0 := by
      simpa [coeffL, h0] using hne
    refine ⟨(ofLex p).1.toNat, Polynomial.mem_support_iff.mpr (fun h0' => hc (by rw [h0']; rfl)), ?_⟩
    rw [Finset.mem_image]
    refine ⟨(ofLex p).2, Finsupp.mem_support_iff.mpr hc, ?_⟩
    apply ofLex.injective
    ext
    · change ((ofLex p).1.toNat : ℤ) = (ofLex p).1; exact Int.toNat_of_nonneg h0
    · rfl

lemma suppL_eq_empty_iff (h : LPoly) : suppL h = ∅ ↔ h = 0 := by
  constructor
  · intro hemp
    apply Polynomial.ext; intro j
    ext i
    have hnot : mkIdx j i ∉ suppL h := by rw [hemp]; simp
    rw [mem_suppL_iff, coeffL_mkIdx, not_not] at hnot
    exact hnot
  · rintro rfl
    ext p; simp [mem_suppL_iff, coeffL_zero]

lemma suppL_nonempty_iff (h : LPoly) : (suppL h).Nonempty ↔ h ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, suppL_eq_empty_iff]

lemma laurent_coeff_mul_eq_sum (q₁ q₂ : LaurentPolynomial ℂ) (i : ℤ) :
    (q₁ * q₂).coeff i =
      ∑ k₁ ∈ q₁.coeff.support, ∑ k₂ ∈ q₂.coeff.support,
        if k₁ + k₂ = i then q₁.coeff k₁ * q₂.coeff k₂ else 0 := by
  have hsingle : ∀ (n : ℤ) (a : ℂ),
      (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff = Finsupp.single n a := fun n a => by
    rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
  have h1 : ∀ a b : LaurentPolynomial ℂ,
      (a * b).coeff i =
        a.coeff.sum fun k₁ c₁ => b.coeff.sum fun k₂ c₂ => if k₁ + k₂ = i then c₁ * c₂ else 0 := by
    intro a b
    induction a using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      rw [add_mul]
      change (x * b).coeff i + (y * b).coeff i =
        (x.coeff + y.coeff).sum fun k₁ c₁ => b.coeff.sum fun k₂ c₂ =>
          if k₁ + k₂ = i then c₁ * c₂ else 0
      rw [hx, hy, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [← Finsupp.sum_add]; apply Finsupp.sum_congr; intro k₂ _; split_ifs <;> ring)]
    | C_mul_T m c =>
      rw [hsingle, Finsupp.sum_single_index (by simp)]
      induction b using LaurentPolynomial.induction_on' with
      | add x y hx hy =>
        rw [mul_add]
        change ((LaurentPolynomial.C c * LaurentPolynomial.T m) * x).coeff i +
          ((LaurentPolynomial.C c * LaurentPolynomial.T m) * y).coeff i =
          (x.coeff + y.coeff).sum fun k₂ c₂ => if m + k₂ = i then c * c₂ else 0
        rw [hx, hy, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)]
      | C_mul_T n d =>
        have hmul : (LaurentPolynomial.C c * LaurentPolynomial.T m) *
            (LaurentPolynomial.C d * LaurentPolynomial.T n) =
            LaurentPolynomial.C (c * d) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T m), LaurentPolynomial.T_mul,
            mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        rw [hmul, hsingle, hsingle, Finsupp.single_apply, Finsupp.sum_single_index (by simp)]
  exact h1 q₁ q₂

lemma coeffL_mul_eq_sum (h₁ h₂ : LPoly) (p : MonIdx) :
    coeffL (h₁ * h₂) p =
      ∑ p₁ ∈ suppL h₁, ∑ p₂ ∈ suppL h₂, if p₁ + p₂ = p then coeffL h₁ p₁ * coeffL h₂ p₂ else 0 := by
  have hsum_biUnion : ∀ (h : LPoly) (F : MonIdx → ℂ),
      ∑ q ∈ suppL h, F q =
        ∑ j ∈ h.support, ∑ i ∈ (h.coeff j).coeff.support, F (mkIdx j i) := by
    intro h F
    unfold suppL
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_image]
      intro i₁ _ i₂ _ heq
      have := congrArg (fun x => (ofLex x).2) heq
      exact this
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hx₂
      have := congrArg (fun x => (ofLex x).1) heq
      dsimp [mkIdx] at this
      exact hne (by exact_mod_cast this.symm)
  rw [hsum_biUnion h₁]
  simp_rw [hsum_biUnion h₂]
  by_cases hp0 : 0 ≤ (ofLex p).1
  · set j := (ofLex p).1.toNat
    set i := (ofLex p).2
    have hp_eq : p = mkIdx j i := by
      apply ofLex.injective; ext
      · exact (Int.toNat_of_nonneg hp0).symm
      · rfl
    rw [hp_eq, coeffL_mkIdx, Polynomial.coeff_mul]
    have hcoeff_sum : ∀ s : Finset (ℕ × ℕ),
        (∑ x ∈ s, h₁.coeff x.1 * h₂.coeff x.2).coeff i =
          ∑ x ∈ s, (h₁.coeff x.1 * h₂.coeff x.2).coeff i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (h₁.coeff a.1 * h₂.coeff a.2).coeff i +
          (∑ x ∈ s, h₁.coeff x.1 * h₂.coeff x.2).coeff i = _
        rw [ih]
    rw [hcoeff_sum]
    simp_rw [laurent_coeff_mul_eq_sum]
    have hmk_eq : ∀ (j₁ j₂ : ℕ) (i₁ i₂ : ℤ),
        (mkIdx j₁ i₁ + mkIdx j₂ i₂ = mkIdx j i) ↔ (j₁ + j₂ = j ∧ i₁ + i₂ = i) := by
      intro j₁ j₂ i₁ i₂
      constructor
      · intro h
        have h1 := congrArg (fun x => (ofLex x).1) h
        have h2 := congrArg (fun x => (ofLex x).2) h
        exact ⟨by dsimp [mkIdx] at h1; omega, h2⟩
      · rintro ⟨h1, h2⟩
        apply ofLex.injective; ext
        · change (j₁ : ℤ) + (j₂ : ℤ) = (j : ℤ); omega
        · exact h2
    simp_rw [hmk_eq, coeffL_mkIdx]
    -- Reorder sums over (j₁, j₂) with j₁ + j₂ = j
    have h_inner : ∀ (j₁ j₂ : ℕ),
        ∑ i₁ ∈ (h₁.coeff j₁).coeff.support, ∑ i₂ ∈ (h₂.coeff j₂).coeff.support,
          (if j₁ + j₂ = j ∧ i₁ + i₂ = i then (h₁.coeff j₁).coeff i₁ * (h₂.coeff j₂).coeff i₂ else 0) =
        if j₁ + j₂ = j then
          ∑ i₁ ∈ (h₁.coeff j₁).coeff.support, ∑ i₂ ∈ (h₂.coeff j₂).coeff.support,
            (if i₁ + i₂ = i then (h₁.coeff j₁).coeff i₁ * (h₂.coeff j₂).coeff i₂ else 0)
        else 0 := by
      intro j₁ j₂
      by_cases hj : j₁ + j₂ = j
      · rw [if_pos hj]; simp [hj]
      · rw [if_neg hj]; simp [hj]
    have hswap :
        ∑ j₁ ∈ h₁.support, ∑ i₁ ∈ (h₁.coeff j₁).coeff.support,
          ∑ j₂ ∈ h₂.support, ∑ i₂ ∈ (h₂.coeff j₂).coeff.support,
            (if j₁ + j₂ = j ∧ i₁ + i₂ = i then (h₁.coeff j₁).coeff i₁ * (h₂.coeff j₂).coeff i₂ else 0) =
        ∑ j₁ ∈ h₁.support, ∑ j₂ ∈ h₂.support,
          if j₁ + j₂ = j then
            ∑ i₁ ∈ (h₁.coeff j₁).coeff.support, ∑ i₂ ∈ (h₂.coeff j₂).coeff.support,
              (if i₁ + i₂ = i then (h₁.coeff j₁).coeff i₁ * (h₂.coeff j₂).coeff i₂ else 0)
          else 0 := by
      apply Finset.sum_congr rfl; intro j₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j₂ _
      exact h_inner j₁ j₂
    rw [hswap]
    let F : ℕ × ℕ → ℂ := fun x =>
      ∑ i₁ ∈ (h₁.coeff x.1).coeff.support, ∑ i₂ ∈ (h₂.coeff x.2).coeff.support,
        if i₁ + i₂ = i then (h₁.coeff x.1).coeff i₁ * (h₂.coeff x.2).coeff i₂ else 0
    change ∑ x ∈ _, F x =
      ∑ j₁ ∈ h₁.support, ∑ j₂ ∈ h₂.support, if j₁ + j₂ = j then F (j₁, j₂) else 0
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
    · intro x hx hnot
      rw [Finset.mem_filter] at hnot
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hnotmem : x ∉ h₁.support ×ˢ h₂.support := fun hm => hnot ⟨hm, hadd⟩
      rw [Finset.mem_product, not_and_or] at hnotmem
      dsimp only [F]
      rcases hnotmem with h1 | h2
      · have : h₁.coeff x.1 = 0 := Polynomial.notMem_support_iff.mp h1
        rw [this]; simp
      · have : h₂.coeff x.2 = 0 := Polynomial.notMem_support_iff.mp h2
        rw [this]; simp
  · rw [coeffL, if_neg hp0]
    symm
    apply Finset.sum_eq_zero; intro j₁ _
    apply Finset.sum_eq_zero; intro i₁ _
    apply Finset.sum_eq_zero; intro j₂ _
    apply Finset.sum_eq_zero; intro i₂ _
    rw [if_neg]
    intro heq
    have h1 := congrArg (fun x => (ofLex x).1) heq
    dsimp [mkIdx] at h1
    omega

lemma exists_add_of_mem_suppL_mul {h₁ h₂ : LPoly} {p : MonIdx} (hp : p ∈ suppL (h₁ * h₂)) :
    ∃ p₁ ∈ suppL h₁, ∃ p₂ ∈ suppL h₂, p₁ + p₂ = p := by
  rw [mem_suppL_iff, coeffL_mul_eq_sum] at hp
  by_contra h
  push Not at h
  apply hp
  apply Finset.sum_eq_zero; intro p₁ hp₁
  apply Finset.sum_eq_zero; intro p₂ hp₂
  rw [if_neg (h p₁ hp₁ p₂ hp₂)]

def IsPolyL (h : LPoly) : Prop :=
  ∀ j : ℕ, ∀ i : ℤ, i < 0 → (h.coeff j).coeff i = 0

noncomputable def negSuppL (h : LPoly) : Finset MonIdx :=
  (suppL h).filter fun p => (ofLex p).2 < 0

lemma mem_negSuppL_iff (h : LPoly) (p : MonIdx) :
    p ∈ negSuppL h ↔ coeffL h p ≠ 0 ∧ (ofLex p).2 < 0 := by
  rw [negSuppL, Finset.mem_filter, mem_suppL_iff]

lemma isPolyL_iff_negSuppL_empty (h : LPoly) :
    IsPolyL h ↔ negSuppL h = ∅ := by
  constructor
  · intro hp
    ext p
    simp only [Finset.notMem_empty, iff_false, mem_negSuppL_iff, not_and]
    intro hne hlt
    have h0 : 0 ≤ (ofLex p).1 := by
      by_contra h; exact hne (by simp [coeffL, h])
    exact hne (by simp [coeffL, h0, hp _ _ hlt])
  · intro hemp j i hi
    have hnot : mkIdx j i ∉ negSuppL h := by rw [hemp]; simp
    rw [mem_negSuppL_iff, coeffL_mkIdx] at hnot
    by_contra hne
    exact hnot ⟨hne, hi⟩

lemma not_isPolyL_iff_negSuppL_nonempty (h : LPoly) :
    ¬ IsPolyL h ↔ (negSuppL h).Nonempty := by
  rw [isPolyL_iff_negSuppL_empty, Finset.nonempty_iff_ne_empty]

noncomputable def topL (h : LPoly) (hne : h ≠ 0) : MonIdx :=
  (suppL h).max' ((suppL_nonempty_iff h).mpr hne)

noncomputable def topNegL (h : LPoly) (hneg : ¬ IsPolyL h) : MonIdx :=
  (negSuppL h).max' ((not_isPolyL_iff_negSuppL_nonempty h).mp hneg)

lemma topL_mem (h : LPoly) (hne : h ≠ 0) : topL h hne ∈ suppL h :=
  Finset.max'_mem _ _

lemma le_topL {h : LPoly} (hne : h ≠ 0) {p : MonIdx} (hp : p ∈ suppL h) :
    p ≤ topL h hne :=
  Finset.le_max' _ p hp

lemma topNegL_mem (h : LPoly) (hneg : ¬ IsPolyL h) : topNegL h hneg ∈ negSuppL h :=
  Finset.max'_mem _ _

lemma le_topNegL {h : LPoly} (hneg : ¬ IsPolyL h) {p : MonIdx} (hp : p ∈ negSuppL h) :
    p ≤ topNegL h hneg :=
  Finset.le_max' _ p hp

lemma topL_of_monic {h : LPoly} (hm : h.Monic) :
    topL h hm.ne_zero = mkIdx h.natDegree 0 := by
  apply le_antisymm
  · rw [topL, Finset.max'_le_iff]
    intro p hp
    rw [mem_suppL_iff] at hp
    have h0 : 0 ≤ (ofLex p).1 := by by_contra hlt; exact hp (by simp [coeffL, hlt])
    have hc : (h.coeff (ofLex p).1.toNat).coeff (ofLex p).2 ≠ 0 := by simpa [coeffL, h0] using hp
    have hdeg : (ofLex p).1.toNat ≤ h.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (fun h0' => hc (by rw [h0']; rfl))
    by_cases heq : (ofLex p).1.toNat = h.natDegree
    · have hlc : h.coeff h.natDegree = 1 := hm.leadingCoeff
      rw [heq, hlc] at hc
      have hi0 : (ofLex p).2 = 0 := by
        by_contra hne
        apply hc
        change (Finsupp.single (0 : ℤ) (1 : ℂ)) (ofLex p).2 = 0
        rw [Finsupp.single_apply]
        exact if_neg (Ne.symm hne)
      have hp_eq : p = mkIdx h.natDegree 0 := by
        apply ofLex.injective; ext
        · change (ofLex p).1 = (h.natDegree : ℤ); omega
        · exact hi0
      rw [hp_eq]
    · left
      change (ofLex p).1 < (h.natDegree : ℤ); omega
  · apply le_topL hm.ne_zero
    rw [mem_suppL_iff, coeffL_mkIdx]
    have hlc : h.coeff h.natDegree = 1 := hm.leadingCoeff
    rw [hlc]
    change (Finsupp.single (0 : ℤ) (1 : ℂ)) 0 ≠ 0
    simp

lemma coeffL_topL_of_monic {h : LPoly} (hm : h.Monic) :
    coeffL h (topL h hm.ne_zero) = 1 := by
  rw [topL_of_monic hm, coeffL_mkIdx]
  have hlc : h.coeff h.natDegree = 1 := hm.leadingCoeff
  rw [hlc]
  change (Finsupp.single (0 : ℤ) (1 : ℂ)) 0 = 1
  simp

lemma topNegL_lt_topL {h : LPoly} (hm : h.Monic) (hneg : ¬ IsPolyL h) :
    topNegL h hneg < topL h hm.ne_zero := by
  have hmem := topNegL_mem h hneg
  have hle : topNegL h hneg ≤ topL h hm.ne_zero :=
    le_topL hm.ne_zero (Finset.mem_of_mem_filter _ hmem)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlt : (ofLex (topNegL h hneg)).2 < 0 := (mem_negSuppL_iff h _).mp hmem |>.2
  rw [heq, topL_of_monic hm] at hlt
  exact lt_irrefl 0 hlt

noncomputable def gapL (h : LPoly) : WithTop MonIdx := by
  classical
  exact if hneg : ¬ IsPolyL h then
    if hne : h ≠ 0 then ↑(topL h hne - topNegL h hneg) else ⊤
  else ⊤

lemma gapL_eq_top_of_isPolyL {h : LPoly} (hp : IsPolyL h) : gapL h = ⊤ := by
  unfold gapL; rw [dif_neg (not_not.mpr hp)]

lemma gapL_of_not_isPolyL {h : LPoly} (hne : h ≠ 0) (hneg : ¬ IsPolyL h) :
    gapL h = ↑(topL h hne - topNegL h hneg) := by
  unfold gapL; rw [dif_pos hneg, dif_pos hne]

lemma isPolyL_of_gapL_eq_top {h : LPoly} (hne : h ≠ 0) (htop : gapL h = ⊤) :
    IsPolyL h := by
  by_contra hneg
  rw [gapL_of_not_isPolyL hne hneg] at htop
  exact WithTop.coe_ne_top htop

lemma gapL_le_sub_of_mem_negSuppL {h : LPoly} (hne : h ≠ 0) {p : MonIdx}
    (hp : p ∈ negSuppL h) :
    gapL h ≤ ↑(topL h hne - p) := by
  have hneg : ¬ IsPolyL h := (not_isPolyL_iff_negSuppL_nonempty h).mpr ⟨p, hp⟩
  rw [gapL_of_not_isPolyL hne hneg, WithTop.coe_le_coe]
  exact sub_le_sub_left (le_topNegL hneg hp) _

lemma gapL_mul_ge {h₁ h₂ : LPoly} (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) :
    min (gapL h₁) (gapL h₂) ≤ gapL (h₁ * h₂) := by
  by_cases hneg : ¬ IsPolyL (h₁ * h₂)
  · have hm12 := hm₁.mul hm₂
    rw [gapL_of_not_isPolyL hm12.ne_zero hneg]
    set p := topNegL (h₁ * h₂) hneg
    have hp_mem := topNegL_mem (h₁ * h₂) hneg
    have hp_supp : p ∈ suppL (h₁ * h₂) := Finset.mem_of_mem_filter _ hp_mem
    have hp_lt : (ofLex p).2 < 0 := (mem_negSuppL_iff _ _).mp hp_mem |>.2
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := exists_add_of_mem_suppL_mul hp_supp
    have htop12 : topL (h₁ * h₂) hm12.ne_zero = topL h₁ hm₁.ne_zero + topL h₂ hm₂.ne_zero := by
      rw [topL_of_monic hm12, topL_of_monic hm₁, topL_of_monic hm₂, hm₁.natDegree_mul hm₂]
      apply ofLex.injective; ext
      · change ((h₁.natDegree + h₂.natDegree : ℕ) : ℤ) = (h₁.natDegree : ℤ) + (h₂.natDegree : ℤ); omega
      · simp [mkIdx]
    have hneg_or : (ofLex p₁).2 < 0 ∨ (ofLex p₂).2 < 0 := by
      have hsum : (ofLex p₁).2 + (ofLex p₂).2 = (ofLex p).2 := congrArg (fun x => (ofLex x).2) hp_eq
      omega
    rcases hneg_or with h1 | h2
    · refine (min_le_left _ _).trans ?_
      have hp₁_neg : p₁ ∈ negSuppL h₁ := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₁, h1⟩
      refine (gapL_le_sub_of_mem_negSuppL hm₁.ne_zero hp₁_neg).trans ?_
      rw [WithTop.coe_le_coe, htop12, ← hp_eq]
      have hle₂ : p₂ ≤ topL h₂ hm₂.ne_zero := le_topL hm₂.ne_zero hp₂
      have : topL h₁ hm₁.ne_zero - p₁ ≤ (topL h₁ hm₁.ne_zero + topL h₂ hm₂.ne_zero) - (p₁ + p₂) := by
        rw [add_sub_add_comm]; exact le_add_of_nonneg_right (sub_nonneg.mpr hle₂)
      exact this
    · refine (min_le_right _ _).trans ?_
      have hp₂_neg : p₂ ∈ negSuppL h₂ := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₂, h2⟩
      refine (gapL_le_sub_of_mem_negSuppL hm₂.ne_zero hp₂_neg).trans ?_
      rw [WithTop.coe_le_coe, htop12, ← hp_eq]
      have hle₁ : p₁ ≤ topL h₁ hm₁.ne_zero := le_topL hm₁.ne_zero hp₁
      have : topL h₂ hm₂.ne_zero - p₂ ≤ (topL h₁ hm₁.ne_zero + topL h₂ hm₂.ne_zero) - (p₁ + p₂) := by
        rw [add_sub_add_comm]; exact le_add_of_nonneg_left (sub_nonneg.mpr hle₁)
      exact this
  · rw [gapL_eq_top_of_isPolyL (not_not.mp hneg)]; exact le_top

lemma pow_topNegL_and_coeff {h : LPoly} (hm : h.Monic) (hneg : ¬ IsPolyL h) :
    ∀ d : ℕ, 0 < d →
      (∀ p ∈ negSuppL (h ^ d), p ≤ (d - 1) • topL h hm.ne_zero + topNegL h hneg) ∧
      coeffL (h ^ d) ((d - 1) • topL h hm.ne_zero + topNegL h hneg) =
        (d : ℂ) * coeffL h (topNegL h hneg) := by
  set t := topL h hm.ne_zero
  set u := topNegL h hneg
  have hu_lt : u < t := topNegL_lt_topL hm hneg
  have ht_coeff : coeffL h t = 1 := coeffL_topL_of_monic hm
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simp only [zero_add, pow_one, Nat.sub_self, zero_smul, Nat.cast_one, one_mul]
      exact ⟨fun p hp => le_topNegL hneg hp, trivial⟩
    · obtain ⟨ih_le, ih_coeff⟩ := ih (by omega)
      have hmd : (h ^ d).Monic := hm.pow d
      have htop_d : topL (h ^ d) hmd.ne_zero = d • t := by
        rw [topL_of_monic hmd, Polynomial.Monic.natDegree_pow hm]
        dsimp only [t]; rw [topL_of_monic hm]
        apply ofLex.injective; ext
        · change ((d * h.natDegree : ℕ) : ℤ) = d • (h.natDegree : ℤ); simp [nsmul_eq_mul]
        · simp [mkIdx]
      have hcoeff_top_d : coeffL (h ^ d) (d • t) = 1 := by
        rw [← htop_d]; exact coeffL_topL_of_monic hmd
      have htarget_eq : (d + 1 - 1) • t + u = d • t + u := by simp
      rw [htarget_eq, pow_succ]
      constructor
      · intro p hp
        have hp_supp : p ∈ suppL (h ^ d * h) := Finset.mem_of_mem_filter _ hp
        have hp_lt : (ofLex p).2 < 0 := (mem_negSuppL_iff _ _).mp hp |>.2
        obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := exists_add_of_mem_suppL_mul hp_supp
        have hneg_or : (ofLex p₁).2 < 0 ∨ (ofLex p₂).2 < 0 := by
          have hsum : (ofLex p₁).2 + (ofLex p₂).2 = (ofLex p).2 := congrArg (fun x => (ofLex x).2) hp_eq
          omega
        rcases hneg_or with h1 | h2
        · have hp₁_neg : p₁ ∈ negSuppL (h ^ d) :=
            (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₁, h1⟩
          have hle₁ := ih_le p₁ hp₁_neg
          have hle₂ : p₂ ≤ t := le_topL hm.ne_zero hp₂
          have hsum_eq : (d - 1) • t + u + t = d • t + u := by
            have : (d - 1) • t + t = d • t := by
              rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
            rw [add_right_comm, this]
          rw [← hp_eq, ← hsum_eq]
          exact add_le_add hle₁ hle₂
        · have hp₂_neg : p₂ ∈ negSuppL h :=
            (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₂, h2⟩
          have hle₁ : p₁ ≤ d • t := htop_d ▸ le_topL hmd.ne_zero hp₁
          have hle₂ : p₂ ≤ u := le_topNegL hneg hp₂_neg
          rw [← hp_eq]
          exact add_le_add hle₁ hle₂
      · rw [coeffL_mul_eq_sum]
        set p_prev : MonIdx := (d - 1) • t + u
        have hprev_ne : p_prev ≠ d • t := by
          intro heq
          have h1 : (d - 1) • t + u < (d - 1) • t + t := add_lt_add_right hu_lt _
          have h2 : (d - 1) • t + t = d • t := by
            rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          rw [h2] at h1
          exact ne_of_lt h1 heq
        have hinner : ∀ p₁ ∈ suppL (h ^ d),
            (∑ p₂ ∈ suppL h, if p₁ + p₂ = d • t + u then coeffL (h ^ d) p₁ * coeffL h p₂ else 0) =
            if p₁ = p_prev then coeffL (h ^ d) p_prev * coeffL h t
            else if p₁ = d • t then coeffL (h ^ d) (d • t) * coeffL h u
            else 0 := by
          intro p₁ hp₁
          have hp₁_le : p₁ ≤ d • t := htop_d ▸ le_topL hmd.ne_zero hp₁
          by_cases h1 : p₁ = p_prev
          · subst h1
            rw [if_pos rfl]
            have ht_mem : t ∈ suppL h := topL_mem h hm.ne_zero
            rw [Finset.sum_eq_single t]
            · have heq : p_prev + t = d • t + u := by
                dsimp only [p_prev]; rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
              rw [if_pos heq]
            · intro p₂ _ hne
              rw [if_neg]; intro heq
              have heq2 : p_prev + t = d • t + u := by
                dsimp only [p_prev]; rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
              exact hne (add_left_cancel (heq.trans heq2.symm))
            · intro hnot; exact absurd ht_mem hnot
          · rw [if_neg h1]
            by_cases h2 : p₁ = d • t
            · subst h2
              rw [if_pos rfl]
              have hu_mem : u ∈ suppL h := Finset.mem_of_mem_filter _ (topNegL_mem h hneg)
              rw [Finset.sum_eq_single u]
              · rw [if_pos rfl]
              · intro p₂ _ hne
                rw [if_neg]; intro heq
                exact hne (add_left_cancel heq)
              · intro hnot; exact absurd hu_mem hnot
            · rw [if_neg h2]
              apply Finset.sum_eq_zero; intro p₂ hp₂
              rw [if_neg]; intro heq
              have hlt_neg : (ofLex (d • t + u)).2 < 0 := by
                have ht2 : (ofLex t).2 = 0 := by dsimp only [t]; rw [topL_of_monic hm]; rfl
                have hdt2 : (ofLex (d • t)).2 = 0 := by
                  change d • (ofLex t).2 = 0; simp [ht2]
                have hu2 : (ofLex u).2 < 0 := (mem_negSuppL_iff _ _).mp (topNegL_mem h hneg) |>.2
                change (ofLex (d • t)).2 + (ofLex u).2 < 0
                linarith
              have hsum2 : (ofLex p₁).2 + (ofLex p₂).2 = (ofLex (d • t + u)).2 :=
                congrArg (fun x => (ofLex x).2) heq
              have hneg_or : (ofLex p₁).2 < 0 ∨ (ofLex p₂).2 < 0 := by omega
              rcases hneg_or with hn1 | hn2
              · have hp₁_le_prev : p₁ ≤ p_prev :=
                  ih_le p₁ ((mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₁, hn1⟩)
                have hp₁_lt : p₁ < p_prev := lt_of_le_of_ne hp₁_le_prev h1
                have hp₂_le : p₂ ≤ t := le_topL hm.ne_zero hp₂
                have hlt : p₁ + p₂ < p_prev + t := add_lt_add_of_lt_of_le hp₁_lt hp₂_le
                have heq2 : p_prev + t = d • t + u := by
                  dsimp only [p_prev]; rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
                rw [heq, heq2] at hlt
                exact lt_irrefl _ hlt
              · have hp₁_lt : p₁ < d • t := lt_of_le_of_ne hp₁_le h2
                have hp₂_le : p₂ ≤ u :=
                  le_topNegL hneg ((mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₂, hn2⟩)
                have hlt : p₁ + p₂ < d • t + u := add_lt_add_of_lt_of_le hp₁_lt hp₂_le
                rw [heq] at hlt
                exact lt_irrefl _ hlt
        rw [Finset.sum_congr rfl hinner]
        have hdt_mem : d • t ∈ suppL (h ^ d) := htop_d ▸ topL_mem (h ^ d) hmd.ne_zero
        have hprev_mem : p_prev ∈ suppL (h ^ d) := by
          rw [mem_suppL_iff, ih_coeff]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr hd0)
            ((mem_negSuppL_iff _ _).mp (topNegL_mem h hneg)).1
        have hsplit : (∑ p₁ ∈ suppL (h ^ d),
            if p₁ = p_prev then coeffL (h ^ d) p_prev * coeffL h t
            else if p₁ = d • t then coeffL (h ^ d) (d • t) * coeffL h u else 0) =
            coeffL (h ^ d) p_prev * coeffL h t + coeffL (h ^ d) (d • t) * coeffL h u := by
          rw [← Finset.add_sum_erase _ _ hprev_mem, if_pos rfl]
          congr 1
          rw [Finset.sum_eq_single (d • t)]
          · rw [if_neg hprev_ne.symm, if_pos rfl]
          · intro x hx_mem hx; rw [if_neg (fun h => (Finset.mem_erase.mp hx_mem).1 h), if_neg hx]
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨hprev_ne.symm, hdt_mem⟩) hnot
        rw [hsplit, ih_coeff, ht_coeff, hcoeff_top_d, mul_one, one_mul]
        push_cast; ring

lemma gapL_pow {h : LPoly} (hm : h.Monic) {d : ℕ} (hd : 0 < d) :
    gapL (h ^ d) = gapL h := by
  by_cases hneg : ¬ IsPolyL h
  · obtain ⟨hle, hcoeff⟩ := pow_topNegL_and_coeff hm hneg d hd
    set u' : MonIdx := (d - 1) • topL h hm.ne_zero + topNegL h hneg
    have hu'_coeff : coeffL (h ^ d) u' ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        ((mem_negSuppL_iff _ _).mp (topNegL_mem h hneg)).1
    have hu'_lt : (ofLex u').2 < 0 := by
      have ht2 : (ofLex (topL h hm.ne_zero)).2 = 0 := by rw [topL_of_monic hm]; rfl
      have hdt2 : (ofLex ((d - 1) • topL h hm.ne_zero)).2 = 0 := by
        change (d - 1) • (ofLex (topL h hm.ne_zero)).2 = 0; simp [ht2]
      have hu2 : (ofLex (topNegL h hneg)).2 < 0 :=
        ((mem_negSuppL_iff _ _).mp (topNegL_mem h hneg)).2
      change (ofLex ((d - 1) • topL h hm.ne_zero)).2 + (ofLex (topNegL h hneg)).2 < 0
      linarith
    have hu'_mem : u' ∈ negSuppL (h ^ d) := (mem_negSuppL_iff _ _).mpr ⟨hu'_coeff, hu'_lt⟩
    have hneg_d : ¬ IsPolyL (h ^ d) := (not_isPolyL_iff_negSuppL_nonempty _).mpr ⟨u', hu'_mem⟩
    have htopNeg_d : topNegL (h ^ d) hneg_d = u' :=
      le_antisymm (Finset.max'_le _ _ _ (fun p hp => hle p hp)) (le_topNegL hneg_d hu'_mem)
    have hmd := hm.pow d
    have htop_d : topL (h ^ d) hmd.ne_zero = d • topL h hm.ne_zero := by
      rw [topL_of_monic hmd, Polynomial.Monic.natDegree_pow hm, topL_of_monic hm]
      apply ofLex.injective; ext
      · change ((d * h.natDegree : ℕ) : ℤ) = d • (h.natDegree : ℤ); simp [nsmul_eq_mul]
      · simp [mkIdx]
    rw [gapL_of_not_isPolyL hmd.ne_zero hneg_d, gapL_of_not_isPolyL hm.ne_zero hneg,
      htop_d, htopNeg_d]
    congr 1
    dsimp only [u']
    have : d • topL h hm.ne_zero = (d - 1) • topL h hm.ne_zero + topL h hm.ne_zero := by
      rw [← succ_nsmul, Nat.sub_add_cancel hd]
    rw [this, add_sub_add_left_eq_sub]
  · have hpoly : IsPolyL h := not_not.mp hneg
    have hpoly_d : IsPolyL (h ^ d) := by
      clear hd
      induction d with
      | zero =>
        intro j i hi
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · change (Finsupp.single (0 : ℤ) (1 : ℂ)) i = 0
          exact Finsupp.single_eq_of_ne (ne_of_lt hi)
        · rfl
      | succ k ih =>
        rw [pow_succ, isPolyL_iff_negSuppL_empty]
        ext p; simp only [Finset.notMem_empty, iff_false, mem_negSuppL_iff, not_and]
        intro hne hlt
        obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := exists_add_of_mem_suppL_mul ((mem_suppL_iff _ _).mpr hne)
        have hsum : (ofLex p₁).2 + (ofLex p₂).2 = (ofLex p).2 := congrArg (fun x => (ofLex x).2) hp_eq
        have h1 : ¬ ((ofLex p₁).2 < 0) := fun hlt1 => by
          have : p₁ ∈ negSuppL (h ^ k) := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₁, hlt1⟩
          rw [(isPolyL_iff_negSuppL_empty _).mp ih] at this; simp at this
        have h2 : ¬ ((ofLex p₂).2 < 0) := fun hlt2 => by
          have : p₂ ∈ negSuppL h := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₂, hlt2⟩
          rw [(isPolyL_iff_negSuppL_empty _).mp hpoly] at this; simp at this
        omega
    rw [gapL_eq_top_of_isPolyL hpoly, gapL_eq_top_of_isPolyL hpoly_d]

lemma negSuppL_T_mul_lt {h : LPoly} (hm : h.Monic) {i : ℤ} (hi : 0 ≤ i)
    {g_bound : MonIdx} (hg : ↑g_bound ≤ gapL h) {p : MonIdx}
    (hp : p ∈ negSuppL (Polynomial.C (LaurentPolynomial.T i) * h)) :
    p ≤ toLex ((h.natDegree : ℤ), i) - g_bound := by
  have hmem := (mem_negSuppL_iff _ _).mp hp
  rw [coeffL_T_mul] at hmem
  set q : MonIdx := p - toLex (0, i)
  have hq_lt : (ofLex q).2 < 0 := by
    change (ofLex p).2 - i < 0; linarith [hmem.2]
  have hq_mem : q ∈ negSuppL h := (mem_negSuppL_iff _ _).mpr ⟨hmem.1, hq_lt⟩
  have hle := hg.trans (gapL_le_sub_of_mem_negSuppL hm.ne_zero hq_mem)
  rw [WithTop.coe_le_coe, topL_of_monic hm] at hle
  have hp_eq : p = q + toLex (0, i) := by simp [q]
  have htop_eq : toLex ((h.natDegree : ℤ), i) = mkIdx h.natDegree 0 + toLex (0, i) := by
    apply ofLex.injective; ext <;> simp [mkIdx]
  rw [hp_eq, htop_eq]
  have hq_le : q ≤ mkIdx h.natDegree 0 - g_bound := le_sub_iff_add_le.mpr (by
    have := le_sub_iff_add_le.mp hle; rwa [add_comm] at this)
  calc q + toLex (0, i)
      ≤ (mkIdx h.natDegree 0 - g_bound) + toLex (0, i) := add_le_add_left hq_le _
    _ = mkIdx h.natDegree 0 + toLex (0, i) - g_bound := by abel

lemma coeffL_T_mul_monic_top {h : LPoly} (hm : h.Monic) (i : ℤ) :
    coeffL (Polynomial.C (LaurentPolynomial.T i) * h) (mkIdx h.natDegree i) = 1 ∧
    ∀ p ∈ suppL (Polynomial.C (LaurentPolynomial.T i) * h), p ≤ mkIdx h.natDegree i := by
  have hsub : mkIdx h.natDegree i - toLex (0, i) = topL h hm.ne_zero := by
    rw [topL_of_monic hm]
    apply ofLex.injective; ext <;> simp [mkIdx]
  constructor
  · rw [coeffL_T_mul, hsub, coeffL_topL_of_monic hm]
  · intro p hp
    rw [mem_suppL_iff, coeffL_T_mul] at hp
    have hq : p - toLex (0, i) ≤ topL h hm.ne_zero :=
      le_topL hm.ne_zero ((mem_suppL_iff _ _).mpr hp)
    rw [← hsub] at hq
    exact sub_le_sub_iff_right _ |>.mp hq

/-! ### Part 2: Embedding `A → LPoly`, evaluation `LPoly → RatFunc ℂ`, and mixed-radix standard basis -/

noncomputable def toL : A →+* LPoly :=
  eval₂Hom (Polynomial.C.comp LaurentPolynomial.C)
    ![Polynomial.C (LaurentPolynomial.T 1), Polynomial.X]

lemma isPolyL_zero : IsPolyL 0 := fun _ _ _ => rfl

lemma isPolyL_one : IsPolyL 1 := fun j i hi => by
  rw [Polynomial.coeff_one]; split_ifs
  · change (Finsupp.single (0 : ℤ) (1 : ℂ)) i = 0
    exact Finsupp.single_eq_of_ne (ne_of_lt hi)
  · rfl

lemma isPolyL_add {h₁ h₂ : LPoly} (h1 : IsPolyL h₁) (h2 : IsPolyL h₂) :
    IsPolyL (h₁ + h₂) := fun j i hi => by
  rw [Polynomial.coeff_add]
  change (h₁.coeff j).coeff i + (h₂.coeff j).coeff i = 0
  rw [h1 j i hi, h2 j i hi, add_zero]

lemma isPolyL_sub {h₁ h₂ : LPoly} (h1 : IsPolyL h₁) (h2 : IsPolyL h₂) :
    IsPolyL (h₁ - h₂) := fun j i hi => by
  rw [Polynomial.coeff_sub]
  change (h₁.coeff j).coeff i - (h₂.coeff j).coeff i = 0
  rw [h1 j i hi, h2 j i hi, sub_zero]

lemma isPolyL_mul {h₁ h₂ : LPoly} (h1 : IsPolyL h₁) (h2 : IsPolyL h₂) :
    IsPolyL (h₁ * h₂) := by
  rw [isPolyL_iff_negSuppL_empty]
  ext p
  simp only [Finset.notMem_empty, iff_false, mem_negSuppL_iff, not_and]
  intro hne hlt
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := exists_add_of_mem_suppL_mul ((mem_suppL_iff _ _).mpr hne)
  have hsum : (ofLex p₁).2 + (ofLex p₂).2 = (ofLex p).2 := congrArg (fun x => (ofLex x).2) hp_eq
  have hn1 : ¬ ((ofLex p₁).2 < 0) := fun h => by
    have hm : p₁ ∈ negSuppL h₁ := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₁, h⟩
    rw [(isPolyL_iff_negSuppL_empty _).mp h1] at hm; simp at hm
  have hn2 : ¬ ((ofLex p₂).2 < 0) := fun h => by
    have hm : p₂ ∈ negSuppL h₂ := (mem_negSuppL_iff _ _).mpr ⟨(mem_suppL_iff _ _).mp hp₂, h⟩
    rw [(isPolyL_iff_negSuppL_empty _).mp h2] at hm; simp at hm
  omega

lemma isPolyL_pow {h : LPoly} (hp : IsPolyL h) (k : ℕ) : IsPolyL (h ^ k) := by
  induction k with
  | zero => exact isPolyL_one
  | succ k ih => rw [pow_succ]; exact isPolyL_mul ih hp

lemma isPolyL_C_laurent {q : LaurentPolynomial ℂ} (hq : ∀ i < 0, q.coeff i = 0) :
    IsPolyL (Polynomial.C q) := fun j i hi => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hq i hi
  · rfl

lemma isPolyL_X : IsPolyL (Polynomial.X : LPoly) := fun j i hi => by
  rw [Polynomial.coeff_X]; split_ifs
  · change (Finsupp.single (0 : ℤ) (1 : ℂ)) i = 0
    exact Finsupp.single_eq_of_ne (ne_of_lt hi)
  · rfl

lemma isPolyL_toL (P : A) : IsPolyL (toL P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [toL, eval₂Hom_C, RingHom.comp_apply]
    apply isPolyL_C_laurent; intro i hi
    have h1 : (LaurentPolynomial.C a).coeff = Finsupp.single (0 : ℤ) a := by
      have := LaurentPolynomial.single_eq_C_mul_T a 0
      rw [LaurentPolynomial.T_zero, mul_one] at this; rw [← this]; rfl
    rw [h1, Finsupp.single_eq_of_ne (ne_of_lt hi)]
  | add p q hp hq => rw [map_add]; exact isPolyL_add hp hq
  | mul_X p i hp =>
    rw [map_mul]; apply isPolyL_mul hp
    fin_cases i
    · simp only [toL, eval₂Hom_X', Matrix.cons_val_zero]
      apply isPolyL_C_laurent; intro k hk
      have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ).coeff = Finsupp.single (1 : ℤ) (1 : ℂ) := by
        have := LaurentPolynomial.single_eq_C_mul_T (1 : ℂ) 1
        rw [map_one, one_mul] at this; rw [← this]; rfl
      rw [h1, Finsupp.single_eq_of_ne (by omega)]
    · simp only [toL, eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact isPolyL_X

lemma toL_eq_toPolyY_map (P : A) :
    toL P = (toPolyY P).map (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [toL, toPolyY, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, hp]
    have hi : toL (X i) =
        (toPolyY (X i)).map (Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)) := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, toL, toPolyY, eval₂Hom_X', Matrix.cons_val_zero,
          Polynomial.map_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      · simp only [Fin.mk_one, Fin.isValue, toL, toPolyY, eval₂Hom_X', Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Polynomial.map_X]
    rw [hi]

noncomputable def lpToRF (f₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) :
    LaurentPolynomial ℂ →+* RatFunc ℂ where
  toFun q := q.coeff.sum fun k c => algebraMap ℂ (RatFunc ℂ) c * (algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀) ^ k
  map_zero' := Finsupp.sum_zero_index
  map_one' := by
    have h1 : (1 : LaurentPolynomial ℂ).coeff = Finsupp.single (0 : ℤ) (1 : ℂ) := rfl
    rw [h1, Finsupp.sum_single_index (by simp)]; simp
  map_add' a b := Finsupp.sum_add_index' (by simp) (fun k c₁ c₂ => by rw [map_add, add_mul])
  map_mul' a b := by
    set ιf := algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀
    have hιf : ιf ≠ 0 := RatFunc.algebraMap_ne_zero hf₀
    have hsingle : ∀ (n : ℤ) (c : ℂ),
        (LaurentPolynomial.C c * LaurentPolynomial.T n).coeff = Finsupp.single n c := fun n c => by
      rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
    induction a using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      rw [add_mul]
      have hadd : (x * b + y * b).coeff = (x * b).coeff + (y * b).coeff := rfl
      change (x * b + y * b).coeff.sum _ = (x.coeff + y.coeff).sum _ * b.coeff.sum _
      rw [hadd,
        Finsupp.sum_add_index' (by simp) (fun k c₁ c₂ => by rw [map_add, add_mul]),
        Finsupp.sum_add_index' (by simp) (fun k c₁ c₂ => by rw [map_add, add_mul]), hx, hy, add_mul]
    | C_mul_T m c =>
      induction b using LaurentPolynomial.induction_on' with
      | add x y hx hy =>
        rw [mul_add]
        have hadd : ((LaurentPolynomial.C c * LaurentPolynomial.T m) * x +
            (LaurentPolynomial.C c * LaurentPolynomial.T m) * y).coeff =
            ((LaurentPolynomial.C c * LaurentPolynomial.T m) * x).coeff +
            ((LaurentPolynomial.C c * LaurentPolynomial.T m) * y).coeff := rfl
        change ((LaurentPolynomial.C c * LaurentPolynomial.T m) * x +
            (LaurentPolynomial.C c * LaurentPolynomial.T m) * y).coeff.sum _ =
            _ * (x.coeff + y.coeff).sum _
        rw [hadd,
          Finsupp.sum_add_index' (by simp) (fun k c₁ c₂ => by rw [map_add, add_mul]),
          Finsupp.sum_add_index' (by simp) (fun k c₁ c₂ => by rw [map_add, add_mul]), hx, hy, mul_add]
      | C_mul_T n d =>
        have hmul : (LaurentPolynomial.C c * LaurentPolynomial.T m) *
            (LaurentPolynomial.C d * LaurentPolynomial.T n) =
            LaurentPolynomial.C (c * d) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T m), LaurentPolynomial.T_mul,
            mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        rw [hmul, hsingle, hsingle, hsingle,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), map_mul, zpow_add₀ hιf]
        ring

lemma lpToRF_apply (f₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) (q : LaurentPolynomial ℂ) :
    lpToRF f₀ hf₀ q =
      q.coeff.sum fun k c => algebraMap ℂ (RatFunc ℂ) c * (algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀) ^ k :=
  rfl

lemma lpToRF_C (f₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) (c : ℂ) :
    lpToRF f₀ hf₀ (LaurentPolynomial.C c) = algebraMap ℂ (RatFunc ℂ) c := by
  have h1 : (LaurentPolynomial.C c).coeff = Finsupp.single (0 : ℤ) c := by
    have := LaurentPolynomial.single_eq_C_mul_T c 0
    rw [LaurentPolynomial.T_zero, mul_one] at this; rw [← this]; rfl
  rw [lpToRF_apply, h1, Finsupp.sum_single_index (by simp), zpow_zero, mul_one]

lemma lpToRF_T (f₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) (k : ℤ) :
    lpToRF f₀ hf₀ (LaurentPolynomial.T k) = (algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀) ^ k := by
  have h1 : (LaurentPolynomial.T k : LaurentPolynomial ℂ).coeff = Finsupp.single k (1 : ℂ) := by
    have := LaurentPolynomial.single_eq_C_mul_T (1 : ℂ) k
    rw [map_one, one_mul] at this; rw [← this]; rfl
  rw [lpToRF_apply, h1, Finsupp.sum_single_index (by simp), map_one, one_mul]

noncomputable def evL (f₀ g₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) : LPoly →+* RatFunc ℂ :=
  Polynomial.eval₂RingHom (lpToRF f₀ hf₀) (algebraMap (Polynomial ℂ) (RatFunc ℂ) g₀)

lemma evL_toL (f₀ g₀ : Polynomial ℂ) (hf₀ : f₀ ≠ 0) (P : A) :
    evL f₀ g₀ hf₀ (toL P) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (eval₂Hom Polynomial.C ![f₀, g₀] P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [toL, eval₂Hom_C, RingHom.comp_apply, evL, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, lpToRF_C]
    exact IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ) a
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    have hi : evL f₀ g₀ hf₀ (toL (X i)) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) (eval₂Hom Polynomial.C ![f₀, g₀] (X i)) := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, toL, evL, eval₂Hom_X', Matrix.cons_val_zero,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, lpToRF_T, zpow_one]
      · simp only [Fin.mk_one, Fin.isValue, toL, evL, eval₂Hom_X', Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hi]

/-! ### Mixed-radix standard monomial basis -/

def degRadix (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => degRadix a k * a k

lemma degRadix_pos {a : ℕ → ℕ} {k : ℕ} (ha : ∀ l < k, 0 < a l) :
    0 < degRadix a k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    exact Nat.mul_pos (ih fun l hl => ha l (Nat.lt_succ_of_lt hl)) (ha k (Nat.lt_succ_self k))

def digitRadix (a : ℕ → ℕ) (idx l : ℕ) : ℕ :=
  (idx / degRadix a l) % a l

lemma digitRadix_lt {a : ℕ → ℕ} {l : ℕ} (ha : 0 < a l) (idx : ℕ) :
    digitRadix a idx l < a l :=
  Nat.mod_lt _ ha

lemma degRadix_dvd_of_le {a : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) :
    degRadix a m ∣ degRadix a n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact dvd_refl _
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; exact dvd_refl _
    · exact (ih (by omega)).trans (dvd_mul_right _ _)

lemma sum_digitRadix_mul {a : ℕ → ℕ} {k : ℕ} (ha : ∀ l < k, 0 < a l) :
    ∀ idx < degRadix a k, ∑ l ∈ Finset.range k, digitRadix a idx l * degRadix a l = idx := by
  induction k with
  | zero =>
    intro idx hidx
    simp [degRadix] at hidx
    simp [hidx]
  | succ k ih =>
    intro idx hidx
    rw [Finset.sum_range_succ]
    have hDk : 0 < degRadix a k := degRadix_pos fun l hl => ha l (Nat.lt_succ_of_lt hl)
    have hak : 0 < a k := ha k (Nat.lt_succ_self k)
    have hmod_lt : idx % degRadix a k < degRadix a k := Nat.mod_lt idx hDk
    have hdiv_lt : idx / degRadix a k < a k := by
      have : degRadix a (k + 1) = degRadix a k * a k := rfl
      rw [this] at hidx
      exact Nat.div_lt_of_lt_mul hidx
    have hdig_k : digitRadix a idx k = idx / degRadix a k := Nat.mod_eq_of_lt hdiv_lt
    have hdig_lt : ∀ l ∈ Finset.range k,
        digitRadix a idx l = digitRadix a (idx % degRadix a k) l := by
      intro l hl
      have hlk : l < k := Finset.mem_range.mp hl
      have hdvd : degRadix a (l + 1) ∣ degRadix a k := degRadix_dvd_of_le (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hdiv_eq : idx / degRadix a l =
          (idx % degRadix a k) / degRadix a l + (idx / degRadix a k) * (a l * q) := by
        have hDl : 0 < degRadix a l := degRadix_pos fun j hj => ha j (by omega)
        set rem := idx % degRadix a k
        set quo := idx / degRadix a k
        have heq1 : idx = rem + degRadix a k * quo := (Nat.mod_add_div idx (degRadix a k)).symm
        have heq2 : degRadix a k = degRadix a l * (a l * q) := by
          rw [hq, degRadix, mul_assoc]
        have heq3 : idx = rem + degRadix a l * (a l * q * quo) := by
          rw [heq1, heq2, mul_assoc]
        rw [heq3, Nat.add_mul_div_left _ _ hDl]
        ring
      unfold digitRadix
      rw [hdiv_eq, ← mul_assoc, mul_comm (idx / degRadix a k) (a l), mul_assoc, Nat.add_mul_mod_self_left]
    rw [Finset.sum_congr rfl (fun l hl => by rw [hdig_lt l hl]),
      ih (fun l hl => ha l (Nat.lt_succ_of_lt hl)) _ hmod_lt, hdig_k, mul_comm, Nat.mod_add_div]

lemma digitRadix_of_sum {a : ℕ → ℕ} {k : ℕ} (ha : ∀ l < k, 0 < a l)
    {e : ℕ → ℕ} (he : ∀ l < k, e l < a l) :
    (∑ l ∈ Finset.range k, e l * degRadix a l) < degRadix a k ∧
    ∀ l < k, digitRadix a (∑ j ∈ Finset.range k, e j * degRadix a j) l = e l := by
  induction k with
  | zero => exact ⟨by simp [degRadix], fun l hl => by omega⟩
  | succ k ih =>
    obtain ⟨hsum_lt, hdig_ih⟩ := ih (fun l hl => ha l (Nat.lt_succ_of_lt hl))
      (fun l hl => he l (Nat.lt_succ_of_lt hl))
    set S := ∑ j ∈ Finset.range k, e j * degRadix a j
    have hDk : 0 < degRadix a k := degRadix_pos fun l hl => ha l (Nat.lt_succ_of_lt hl)
    have hek : e k < a k := he k (Nat.lt_succ_self k)
    have hlt_succ : S + e k * degRadix a k < degRadix a (k + 1) := by
      have : degRadix a (k + 1) = degRadix a k * a k := rfl
      rw [this]
      have h1 : (e k + 1) * degRadix a k ≤ a k * degRadix a k := Nat.mul_le_mul_right _ hek
      linarith
    rw [Finset.sum_range_succ]
    refine ⟨hlt_succ, fun l hl => ?_⟩
    by_cases hlk : l = k
    · subst hlk
      unfold digitRadix
      rw [Nat.add_mul_div_right _ _ hDk, Nat.div_eq_of_lt hsum_lt, zero_add, Nat.mod_eq_of_lt hek]
    · have hlt : l < k := by omega
      have hDl : 0 < degRadix a l := degRadix_pos fun j hj => ha j (by omega)
      have hdvd : degRadix a (l + 1) ∣ degRadix a k := degRadix_dvd_of_le (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hmul_eq : e k * degRadix a k = degRadix a l * (a l * (q * e k)) := by
        rw [hq, degRadix]; ring
      unfold digitRadix
      rw [hmul_eq, Nat.add_mul_div_left _ _ hDl, Nat.add_mul_mod_self_left]
      exact hdig_ih l hlt

noncomputable def bStd (g : ℕ → LPoly) (a : ℕ → ℕ) (k idx : ℕ) : LPoly :=
  ∏ l ∈ Finset.range (k + 1), (g l) ^ (digitRadix a idx l)

lemma bStd_monic_and_deg {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ l ≤ k, 0 < a l)
    (hg_mon : ∀ l ≤ k, (g l).Monic)
    (hg_deg : ∀ l ≤ k, (g l).natDegree = degRadix a l)
    {idx : ℕ} (hidx : idx < degRadix a (k + 1)) :
    (bStd g a k idx).Monic ∧ (bStd g a k idx).natDegree = idx := by
  have hprod : ∀ m ≤ k + 1,
      (∏ l ∈ Finset.range m, (g l) ^ (digitRadix a idx l)).Monic ∧
      (∏ l ∈ Finset.range m, (g l) ^ (digitRadix a idx l)).natDegree =
        ∑ l ∈ Finset.range m, digitRadix a idx l * degRadix a l := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Polynomial.monic_one, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨hmon_m, hdeg_m⟩ := ih (by omega)
      have hgm := hg_mon m (by omega)
      have hpow_mon : ((g m) ^ (digitRadix a idx m)).Monic := hgm.pow _
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      refine ⟨hmon_m.mul hpow_mon, ?_⟩
      rw [hmon_m.natDegree_mul hpow_mon, hdeg_m, hgm.natDegree_pow, hg_deg m (by omega)]
  obtain ⟨hm, hd⟩ := hprod (k + 1) (le_refl _)
  exact ⟨hm, hd.trans (sum_digitRadix_mul (fun l hl => ha l (Nat.lt_succ_iff.mp hl)) idx hidx)⟩

lemma bStd_isPolyL {g : ℕ → LPoly} {a : ℕ → ℕ} {k : ℕ}
    (hg_poly : ∀ l ≤ k, IsPolyL (g l)) (idx : ℕ) :
    IsPolyL (bStd g a k idx) := by
  unfold bStd
  have hind : ∀ m ≤ k + 1, IsPolyL (∏ l ∈ Finset.range m, (g l) ^ (digitRadix a idx l)) := by
    intro m
    induction m with
    | zero => intro _; exact isPolyL_one
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ]
      exact isPolyL_mul (ih (by omega)) (isPolyL_pow (hg_poly m (by omega)) _)
  exact hind (k + 1) (le_refl _)

/-! ### Part 3: `RatFunc` integer-degree helpers, no low-degree relation, and Lemma 3(a) -/

lemma intDegree_pow {x : RatFunc ℂ} (hx : x ≠ 0) (k : ℕ) :
    (x ^ k).intDegree = (k : ℤ) * x.intDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero k hx) hx, ih]
    push_cast; ring

lemma intDegree_zpow {x : RatFunc ℂ} (hx : x ≠ 0) (k : ℤ) :
    (x ^ k).intDegree = k * x.intDegree := by
  cases k with
  | ofNat m =>
    change (x ^ (m : ℤ)).intDegree = (m : ℤ) * x.intDegree
    rw [zpow_natCast, intDegree_pow hx m]
  | negSucc m =>
    rw [zpow_negSucc, RatFunc.intDegree_inv, intDegree_pow hx (m + 1), Int.negSucc_eq]
    push_cast; ring

lemma intDegree_C_mul {c : ℂ} (hc : c ≠ 0) {x : RatFunc ℂ} (hx : x ≠ 0) :
    (algebraMap ℂ (RatFunc ℂ) c * x).intDegree = x.intDegree := by
  have hc_ne : algebraMap ℂ (RatFunc ℂ) c ≠ 0 := by simpa using hc
  rw [RatFunc.intDegree_mul hc_ne hx]
  have hC0 : (algebraMap ℂ (RatFunc ℂ) c).intDegree = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ), RatFunc.intDegree_polynomial]
    change ((Polynomial.C c).natDegree : ℤ) = 0
    rw [Polynomial.natDegree_C]; rfl
  rw [hC0, zero_add]

lemma exists_cancel_intDegree {x y : RatFunc ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : x.intDegree = y.intDegree) :
    ∃ c : ℂ, c ≠ 0 ∧ (x - algebraMap ℂ (RatFunc ℂ) c * y = 0 ∨
      (x - algebraMap ℂ (RatFunc ℂ) c * y).intDegree < x.intDegree) := by
  set cx : ℂ := x.num.leadingCoeff / x.denom.leadingCoeff
  set cy : ℂ := y.num.leadingCoeff / y.denom.leadingCoeff
  have hxn : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hxd : x.denom ≠ 0 := x.denom_ne_zero
  have hyn : y.num ≠ 0 := RatFunc.num_ne_zero hy
  have hyd : y.denom ≠ 0 := y.denom_ne_zero
  have hcx : cx ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hxn)
    (Polynomial.leadingCoeff_ne_zero.mpr hxd)
  have hcy : cy ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hyn)
    (Polynomial.leadingCoeff_ne_zero.mpr hyd)
  set c : ℂ := cx / cy
  have hc : c ≠ 0 := div_ne_zero hcx hcy
  refine ⟨c, hc, ?_⟩
  by_cases hsub0 : x - algebraMap ℂ (RatFunc ℂ) c * y = 0
  · exact Or.inl hsub0
  · right
    set P : Polynomial ℂ := x.num * y.denom - Polynomial.C c * (y.num * x.denom)
    set Q : Polynomial ℂ := x.denom * y.denom
    have hQ : Q ≠ 0 := mul_ne_zero hxd hyd
    have hfrac : x - algebraMap ℂ (RatFunc ℂ) c * y =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q := by
      have h1 : x = algebraMap _ _ x.num / algebraMap _ _ x.denom := x.num_div_denom.symm
      have h2 : y = algebraMap _ _ y.num / algebraMap _ _ y.denom := y.num_div_denom.symm
      have hC : algebraMap ℂ (RatFunc ℂ) c = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) :=
        IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ) c
      rw [h1, h2, hC]
      have hxd' : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom ≠ 0 := RatFunc.algebraMap_ne_zero hxd
      have hyd' : algebraMap (Polynomial ℂ) (RatFunc ℂ) y.denom ≠ 0 := RatFunc.algebraMap_ne_zero hyd
      dsimp only [P, Q]
      simp only [map_sub, map_mul]
      field_simp [hxd', hyd']
    have hP : P ≠ 0 := fun h0 => hsub0 (by rw [hfrac, h0, map_zero, zero_div])
    rw [hfrac, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    set D := (x.num * y.denom).natDegree
    have hD1 : (x.num * y.denom).natDegree = x.num.natDegree + y.denom.natDegree :=
      Polynomial.natDegree_mul hxn hyd
    have hD2 : (Polynomial.C c * (y.num * x.denom)).natDegree = D := by
      rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_mul hyn hxd]
      dsimp only [D]; rw [hD1]
      have hx_int : (x.num.natDegree : ℤ) - (x.denom.natDegree : ℤ) =
          (y.num.natDegree : ℤ) - (y.denom.natDegree : ℤ) := heq
      omega
    have hP_lt : P.natDegree < D := by
      have hle : P.natDegree ≤ D := (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (le_of_eq hD2))
      refine lt_of_le_of_ne hle ?_
      intro heqD
      have hlc_ne : P.coeff D ≠ 0 := by rw [← heqD]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
      apply hlc_ne
      dsimp only [P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have h1 : (x.num * y.denom).coeff D = x.num.leadingCoeff * y.denom.leadingCoeff := by
        rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
      have h2 : (y.num * x.denom).coeff D = y.num.leadingCoeff * x.denom.leadingCoeff := by
        have hD' : D = (y.num * x.denom).natDegree := by
          rw [← hD2, Polynomial.natDegree_C_mul hc]
        rw [hD', ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
      rw [h1, h2]
      have hxl : x.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hxd
      have hyl : y.num.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hyn
      have hydl : y.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hyd
      dsimp only [c, cx, cy]
      field_simp [hxl, hyl, hydl]
      ring
    have hQdeg : Q.natDegree = x.denom.natDegree + y.denom.natDegree := Polynomial.natDegree_mul hxd hyd
    change (P.natDegree : ℤ) - (Q.natDegree : ℤ) < (x.num.natDegree : ℤ) - (x.denom.natDegree : ℤ)
    omega

lemma intDegree_sum_distinct {α : Type*} [DecidableEq α] (S : Finset α)
    (v : α → RatFunc ℂ) (hne : ∀ x ∈ S, v x ≠ 0)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (v x).intDegree ≠ (v y).intDegree)
    (hS : S.Nonempty) :
    ∑ x ∈ S, v x ≠ 0 ∧
    (∑ x ∈ S, v x).intDegree = (S.image fun x => (v x).intDegree).max' (hS.image _) ∧
    ∃ x₀ ∈ S, (∑ x ∈ S, v x).intDegree = (v x₀).intDegree := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨hs_ne, hs_max, x₁, hx₁, hs_eq⟩ := ih
        (fun x hx => hne x (Finset.mem_insert_of_mem hx))
        (fun x hx y hy hxy => hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        hs
      have ha_ne : v a ≠ 0 := hne a (Finset.mem_insert_self a s)
      have hne_deg : (v a).intDegree ≠ (∑ x ∈ s, v x).intDegree := by
        rw [hs_eq]
        exact hinj a (Finset.mem_insert_self a s) x₁ (Finset.mem_insert_of_mem hx₁)
          (fun h => ha (h ▸ hx₁))
      have hsum_ne : v a + ∑ x ∈ s, v x ≠ 0 := by
        intro h0
        have h1 : v a = -(∑ x ∈ s, v x) := eq_neg_of_add_eq_zero_left h0
        apply hne_deg
        rw [h1, RatFunc.intDegree_neg]
      have hsum_deg : (v a + ∑ x ∈ s, v x).intDegree = max (v a).intDegree (∑ x ∈ s, v x).intDegree := by
        have hle := RatFunc.intDegree_add_le hsum_ne
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)] at hle ⊢
          apply le_antisymm hle
          by_contra hlt2
          have h1 : (∑ x ∈ s, v x) = (v a + ∑ x ∈ s, v x) + (-v a) := by ring
          have h2 := RatFunc.intDegree_add_le (x := v a + ∑ x ∈ s, v x) (y := -v a) (by rw [← h1]; exact hs_ne)
          rw [← h1, RatFunc.intDegree_neg] at h2
          omega
        · rw [max_eq_left (le_of_lt hgt)] at hle ⊢
          apply le_antisymm hle
          by_contra hlt2
          have h1 : v a = (v a + ∑ x ∈ s, v x) + (-(∑ x ∈ s, v x)) := by ring
          have h2 := RatFunc.intDegree_add_le (x := v a + ∑ x ∈ s, v x) (y := -(∑ x ∈ s, v x))
            (by rw [← h1]; exact ha_ne)
          rw [← h1, RatFunc.intDegree_neg] at h2
          omega
      rw [Finset.sum_insert ha]
      refine ⟨hsum_ne, ?_, ?_⟩
      · have himg : (insert a s).image (fun x => (v x).intDegree) =
            insert (v a).intDegree (s.image fun x => (v x).intDegree) := Finset.image_insert _ _ _
        have hmax_eq : ((insert a s).image fun x => (v x).intDegree).max' (hS.image _) =
            (insert (v a).intDegree (s.image fun x => (v x).intDegree)).max' (Finset.insert_nonempty _ _) := by
          congr 1
        rw [hsum_deg, hs_max, hmax_eq, Finset.max'_insert _ _ (hs.image _)]
      · rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · exact ⟨x₁, Finset.mem_insert_of_mem hx₁, by rw [hsum_deg, max_eq_right (le_of_lt hlt), hs_eq]⟩
        · exact ⟨a, Finset.mem_insert_self a s, by rw [hsum_deg, max_eq_left (le_of_lt hgt)]⟩
    · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hemp
      refine ⟨?_, ?_, a, Finset.mem_insert_self a ∅, ?_⟩
      · simpa using hne a (Finset.mem_insert_self a ∅)
      · simp
      · simp

lemma intDegree_dvd_of_mem_adjoin {f₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree)
    {z : RatFunc ℂ} (hz_mem : z ∈ IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀})
    (hz_ne : z ≠ 0) : (f₀.natDegree : ℤ) ∣ z.intDegree := by
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let K_f : IntermediateField ℂ (RatFunc ℂ) :=
    { carrier := {w | ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ w = ι (P.comp f₀) / ι (Q.comp f₀)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by
        simp [ι, (IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ) c).symm]⟩
      , add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        have h1 : ι (Q₁.comp f₀) ≠ 0 := RatFunc.algebraMap_ne_zero (fun h0 => hQ₁ (by
          apply Polynomial.funext; intro r
          have hd : (f₀ - Polynomial.C r).natDegree = f₀.natDegree :=
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
          have hne : f₀ - Polynomial.C r ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
          obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f₀ - Polynomial.C r) (by
            rw [Polynomial.degree_eq_natDegree hne, hd]; exact_mod_cast (by omega : f₀.natDegree ≠ 0))
          have hft : f₀.eval t = r := sub_eq_zero.mp (by simpa using ht)
          have := congrArg (Polynomial.eval t) h0
          simpa [Polynomial.eval_comp, hft] using this))
        have h2 : ι (Q₂.comp f₀) ≠ 0 := RatFunc.algebraMap_ne_zero (fun h0 => hQ₂ (by
          apply Polynomial.funext; intro r
          have hd : (f₀ - Polynomial.C r).natDegree = f₀.natDegree :=
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
          have hne : f₀ - Polynomial.C r ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
          obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f₀ - Polynomial.C r) (by
            rw [Polynomial.degree_eq_natDegree hne, hd]; exact_mod_cast (by omega : f₀.natDegree ≠ 0))
          have hft : f₀.eval t = r := sub_eq_zero.mp (by simpa using ht)
          have := congrArg (Polynomial.eval t) h0
          simpa [Polynomial.eval_comp, hft] using this))
        simp only [Polynomial.add_comp, Polynomial.mul_comp, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]; ring
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by
          simp only [Polynomial.mul_comp, map_mul, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨Q, P, hP, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin ℂ {ι f₀} ≤ K_f := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  obtain ⟨P, Q, hQ, hPQ⟩ := hle hz_mem
  have hP_comp_ne : P.comp f₀ ≠ 0 := fun h0 => hz_ne (by rw [hPQ, h0, map_zero, zero_div])
  have hQ_comp_ne : Q.comp f₀ ≠ 0 := fun h0 => hz_ne (by rw [hPQ, h0, map_zero, div_zero])
  rw [hPQ, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hP_comp_ne)
    (RatFunc.algebraMap_ne_zero hQ_comp_ne), RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_comp, Polynomial.natDegree_comp]
  refine ⟨(P.natDegree : ℤ) - (Q.natDegree : ℤ), ?_⟩
  push_cast; ring

lemma no_low_deg_rel_of_epimorphism {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X)
    (Q : Polynomial (RatFunc ℂ)) (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree < f₀.natDegree)
    (hQ_coeff : ∀ j, Q.coeff j ∈ IntermediateField.adjoin ℂ {algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀}) :
    Q.eval (algebraMap (Polynomial ℂ) (RatFunc ℂ) g₀) ≠ 0 := by
  classical
  set ι := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  -- Express each Q.coeff j as ι (p j.comp f₀) / ι (q j.comp f₀)
  let K_f : IntermediateField ℂ (RatFunc ℂ) :=
    { carrier := {w | ∃ p q : Polynomial ℂ, q ≠ 0 ∧ w = ι (p.comp f₀) / ι (q.comp f₀)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by
        simp [ι, (IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ) c).symm]⟩
      , add_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        have hcomp_ne : ∀ P : Polynomial ℂ, P ≠ 0 → P.comp f₀ ≠ 0 := fun P hP h0 => hP (by
          apply Polynomial.funext; intro r
          have hd : (f₀ - Polynomial.C r).natDegree = f₀.natDegree :=
            Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
          have hne : f₀ - Polynomial.C r ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
          obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f₀ - Polynomial.C r) (by
            rw [Polynomial.degree_eq_natDegree hne, hd]; exact_mod_cast (by omega : f₀.natDegree ≠ 0))
          have hft : f₀.eval t = r := sub_eq_zero.mp (by simpa using ht)
          have := congrArg (Polynomial.eval t) h0
          simpa [Polynomial.eval_comp, hft] using this)
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [Polynomial.add_comp, Polynomial.mul_comp, map_add, map_mul]
        rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (hcomp_ne Q₁ hQ₁))
          (RatFunc.algebraMap_ne_zero (hcomp_ne Q₂ hQ₂))]; ring
      mul_mem' := by
        rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
        exact ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, by simp [Polynomial.mul_comp, div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨P, Q, hQ, rfl⟩
        by_cases hP : P = 0
        · subst hP; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨Q, P, hP, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin ℂ {ι f₀} ≤ K_f := by
    rw [IntermediateField.adjoin_simple_le_iff]; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  have hcomp_ne : ∀ P : Polynomial ℂ, P ≠ 0 → P.comp f₀ ≠ 0 := fun P hP h0 => hP (by
    apply Polynomial.funext; intro r
    have hd : (f₀ - Polynomial.C r).natDegree = f₀.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
    have hne : f₀ - Polynomial.C r ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hd; omega
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f₀ - Polynomial.C r) (by
      rw [Polynomial.degree_eq_natDegree hne, hd]; exact_mod_cast (by omega : f₀.natDegree ≠ 0))
    have hft : f₀.eval t = r := sub_eq_zero.mp (by simpa using ht)
    have := congrArg (Polynomial.eval t) h0
    simpa [Polynomial.eval_comp, hft] using this)
  have hex : ∀ j : ℕ, ∃ p q : Polynomial ℂ, q ≠ 0 ∧ Q.coeff j = ι (p.comp f₀) / ι (q.comp f₀) :=
    fun j => hle (hQ_coeff j)
  choose p q hq_ne hQ_eq using hex
  set D_den : Polynomial ℂ := ∏ j ∈ Q.support, q j
  have hD_ne : D_den ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hq_ne j)
  set P_poly : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Q.support, Polynomial.monomial j (p j * ∏ k ∈ Q.support.erase j, q k)
  intro hev0
  -- Show for all t : ℂ, (P_poly.map (Polynomial.evalRingHom (f₀.eval t))).eval (g₀.eval t) = 0
  have hP_van : ∀ t : ℂ, (P_poly.map (Polynomial.evalRingHom (f₀.eval t))).eval (g₀.eval t) = 0 := by
    have hpoly0 : ∑ j ∈ Q.support, ((p j * ∏ k ∈ Q.support.erase j, q k).comp f₀) * g₀ ^ j = 0 := by
      apply RatFunc.algebraMap_injective ℂ
      rw [map_zero, map_sum]
      have hmul0 : ι (D_den.comp f₀) * Q.eval (ι g₀) = 0 := by rw [hev0, mul_zero]
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum] at hmul0
      rw [← hmul0]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hQ_eq j, map_mul, map_pow, Polynomial.mul_comp, map_mul]
      have hD_split : D_den.comp f₀ = (q j).comp f₀ * (∏ k ∈ Q.support.erase j, q k).comp f₀ := by
        dsimp only [D_den]
        rw [← Finset.mul_prod_erase Q.support q hj, Polynomial.mul_comp]
      rw [hD_split, map_mul]
      have hqj_ne : ι ((q j).comp f₀) ≠ 0 := RatFunc.algebraMap_ne_zero (hcomp_ne (q j) (hq_ne j))
      field_simp [hqj_ne]
      ring
    intro t
    have ht0 := congrArg (Polynomial.evalRingHom t) hpoly0
    rw [map_zero, map_sum] at ht0
    rw [← ht0]
    dsimp only [P_poly]
    rw [Polynomial.map_sum]
    change Polynomial.evalRingHom (g₀.eval t) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_comp]
  -- Pick u₀ avoiding roots of f₀.derivative and roots of leading coeff of P_poly
  have hP_sum_coeff : ∀ j : ℕ, P_poly.coeff j =
      ∑ k ∈ Q.support, (Polynomial.monomial k (p k * ∏ l ∈ Q.support.erase k, q l)).coeff j := fun j =>
    map_sum (Polynomial.lcoeff _ j) _ Q.support
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    have hd_mem : Q.natDegree ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ_ne
    have hc := congrArg (fun x : Polynomial (Polynomial ℂ) => x.coeff Q.natDegree) h0
    rw [Polynomial.coeff_zero, hP_sum_coeff, Finset.sum_eq_single Q.natDegree] at hc
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hc
      have hprod_ne : (∏ k ∈ Q.support.erase Q.natDegree, q k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k hk => hq_ne k)
      have hp_zero : p Q.natDegree = 0 := (mul_eq_zero.mp hc).resolve_right hprod_ne
      have hQ_lc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      apply hQ_lc
      rw [hQ_eq Q.natDegree, hp_zero, Polynomial.zero_comp, map_zero, zero_div]
    · intro k _ hkn; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hkn)]
    · intro hnot; exact absurd hd_mem hnot
  have hP_deg : P_poly.natDegree < f₀.natDegree := by
    have hle_Q : P_poly.natDegree ≤ Q.natDegree := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hP_sum_coeff]
      apply Finset.sum_eq_zero; intro k hk
      have hkle : k ≤ Q.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    omega
  set d_poly := Polynomial.derivative f₀
  have hd_ne : d_poly ≠ 0 := by
    intro h0
    have hlc : d_poly.coeff (f₀.natDegree - 1) = (f₀.natDegree : ℂ) * f₀.coeff f₀.natDegree := by
      have := Polynomial.coeff_derivative f₀ (f₀.natDegree - 1)
      rw [Nat.sub_add_cancel hf₀, Nat.cast_sub hf₀, Nat.cast_one, sub_add_cancel, mul_comm] at this
      exact this
    rw [h0, Polynomial.coeff_zero] at hlc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Polynomial.leadingCoeff_ne_zero.mpr (fun h => by rw [h, Polynomial.natDegree_zero] at hf₀; omega)) hlc.symm
  have hPlc_ne : P_poly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  set bad : Finset ℂ := (d_poly.roots.toFinset.image f₀.eval) ∪ P_poly.leadingCoeff.roots.toFinset
  obtain ⟨u₀, hu₀⟩ := (Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet bad)).nonempty
  have hu₀_not : u₀ ∉ bad := fun hm => hu₀.2 (Finset.mem_coe.mpr hm)
  set Pu : Polynomial ℂ := P_poly.map (Polynomial.evalRingHom u₀)
  have hPu_ne : Pu ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : Polynomial ℂ => x.coeff P_poly.natDegree) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.leadingCoeff] at hc
    exact hu₀_not (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPlc_ne).mpr hc)))
  have hPu_deg : Pu.natDegree < f₀.natDegree := Polynomial.natDegree_map_le.trans_lt hP_deg
  -- Show f₀ - C u₀ has f₀.natDegree distinct roots, and g₀ maps them injectively into Pu.roots!
  set fu := f₀ - Polynomial.C u₀
  have hfu_deg : fu.natDegree = f₀.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
  have hfu_ne : fu ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hfu_deg; omega
  have hfu_card : fu.roots.card = f₀.natDegree := by
    rw [← (IsAlgClosed.splits fu).natDegree_eq_card_roots, hfu_deg]
  have hnodup_fu : fu.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t; by_contra hgt
    have hge2 : 2 ≤ fu.rootMultiplicity t := by rw [← Polynomial.count_roots]; omega
    obtain ⟨w, hw⟩ := (pow_dvd_pow _ hge2).trans (Polynomial.pow_rootMultiplicity_dvd fu t)
    have hd0 : d_poly.eval t = 0 := by
      have hderiv : Polynomial.derivative fu = d_poly := by simp [fu, d_poly]
      rw [← hderiv, hw, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp [pow_two]
    have hft : f₀.eval t = u₀ := sub_eq_zero.mp (by
      simpa [fu] using (Polynomial.mem_roots hfu_ne).mp (Multiset.count_pos.mp (by omega)))
    exact hu₀_not (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr hd0), hft⟩))
  have hg_inj : ∀ t₁ ∈ fu.roots, ∀ t₂ ∈ fu.roots, g₀.eval t₁ = g₀.eval t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hg_eq
    have hf₁ : f₀.eval t₁ = u₀ := sub_eq_zero.mp (by simpa [fu] using (Polynomial.mem_roots hfu_ne).mp ht₁)
    have hf₂ : f₀.eval t₂ = u₀ := sub_eq_zero.mp (by simpa [fu] using (Polynomial.mem_roots hfu_ne).mp ht₂)
    have hφ_ev : ∀ (P : A) (t : ℂ), (eval₂Hom Polynomial.C ![f₀, g₀] P).eval t =
        eval ![f₀.eval t, g₀.eval t] P := by
      intro P t
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
    have h1 := congrArg (Polynomial.eval t₁) hR
    have h2 := congrArg (Polynomial.eval t₂) hR
    rw [hφ_ev, Polynomial.eval_X, hf₁] at h1
    rw [hφ_ev, Polynomial.eval_X, hf₂, ← hg_eq] at h2
    exact h1.symm.trans h2
  have hsub : fu.roots.toFinset.image g₀.eval ⊆ Pu.roots.toFinset := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    have hft : f₀.eval t = u₀ := sub_eq_zero.mp (by
      simpa [fu] using (Polynomial.mem_roots hfu_ne).mp (Multiset.mem_toFinset.mp ht))
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPu_ne).mpr ?_)
    have := hP_van t
    rwa [hft] at this
  have hcard_le := Finset.card_le_card hsub
  have hcard_img : (fu.roots.toFinset.image g₀.eval).card = f₀.natDegree := by
    rw [Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ h =>
      hg_inj t₁ (Multiset.mem_toFinset.mp ht₁) t₂ (Multiset.mem_toFinset.mp ht₂) h),
      Multiset.toFinset_card_of_nodup hnodup_fu, hfu_card]
  have hcard_Pu : Pu.roots.toFinset.card ≤ Pu.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Pu)
  omega


end AsymCurve
