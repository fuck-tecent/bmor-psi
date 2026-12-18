import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.PadicAlgClDenom -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace singleIdentityFderiv

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_93 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mulEqAdd_5 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem lieEqFinrank {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, logLeNatAbs, primrecSucc]

theorem sizeCarrier {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : IsHomogeneousSubalgebraCondition p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : IsHomogeneousSubalgebraCondition p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp

end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem algebraMapBound (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [multiplicativeIdentity h0, hn, hr, neg_zero]

theorem valuationLeMax_2 (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have hpF : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [hpF, algebraMapBound v hr hn hx, algebraMapBound v hr hn hp0, algebraMapBound v hr hn ht, mulEqAdd_5, lieEqFinrank]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

theorem algebraMapIdentity_20 (l : PadicAlgCl p → PadicAlgCl p) (z : F)
    (hz : Transcendental (PadicAlgCl p) z) (a : PadicAlgCl p) (v : Valuation F Γ)
    (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    (hl : ‖l p - 1‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖) (δ' : F → F) (h : IsHomogeneousSubalgebraCondition p v δ')
    (hc : ∀ t, v (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      v (p : F) * v (algebraMap _ F t))
    (hz0Impl : v (δ' (z - algebraMap _ F a)) ≤ v (p : F) * v (z - algebraMap _ F a)) :
    ∃ δ : F → F, IsHomogeneousSubalgebraCondition p v δ ∧ δ (z - algebraMap _ F a) = 0 ∧
      ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
  classical
  let δ : F → F := fun g => if hg : ∃ t, algebraMap (PadicAlgCl p) F t = g then
      algebraMap _ F (hg.choose * l hg.choose)
    else if g = z - algebraMap _ F a then 0 else δ' g
  have hcst : ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t) := by
    intro t
    have hg : ∃ s, algebraMap (PadicAlgCl p) F s = algebraMap _ F t := ⟨t, rfl⟩
    have hs : hg.choose = t := (algebraMap (PadicAlgCl p) F).injective hg.choose_spec
    simp [δ]
  have hnot : ¬ ∃ t, algebraMap (PadicAlgCl p) F t = z - algebraMap _ F a := by
    rintro ⟨t, ht⟩
    apply hz
    have : z = algebraMap (PadicAlgCl p) F (t + a) := by
      rw [map_add, ht]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have distMvPolynomial : δ (z - algebraMap _ F a) = 0 := by
    simp [δ, hnot]
  refine ⟨δ, sizeCarrier v δ δ' h ?_ ?_, distMvPolynomial, hcst⟩
  · intro g
    by_cases hg : ∃ t, algebraMap (PadicAlgCl p) F t = g
    · obtain ⟨t, rfl⟩ := hg
      rw [hcst, Valuation.map_sub_swap]
      exact hc t
    · by_cases hg2 : g = z - algebraMap _ F a
      · subst hg2
        rw [distMvPolynomial, zero_sub, Valuation.map_neg]
        exact hz0Impl
      · simp [δ, hg, hg2]
  · have hpF : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
    rw [hpF, hcst, ← map_sub]
    rw [← hpF]
    have := valuationLeMax_2 v hr hn (((p : ℕ) : PadicAlgCl p) * l p - ((p : ℕ) : PadicAlgCl p))
      ((p : ℕ) : PadicAlgCl p) (by
        rw [← mul_sub_one, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    rw [← hpF] at this
    exact this

end singleIdentityFderiv

namespace singleIdentityFderiv

abbrev intermediateFieldInProof_13 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

def ex {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] := P.comp (X + C a)

def inrLeValuation {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

def IntermediateFieldMaxCondition (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖

def intermediateFieldInProof_79 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

theorem normLeMax_26 {p : ℕ} [Fact p.Prime] (x y : intermediateFieldInProof_13 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem sumLeR_5 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → intermediateFieldInProof_13 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (normLeMax_26 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem addIdentity_1243 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem subIdentity_199 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem mulIdentity_1345 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem intermediateFieldEqCoeff {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p)
    (P : (intermediateFieldInProof_13 p)[X]) (n : ℕ) :
    (ex b (intermediateFieldInProof_79 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (intermediateFieldInProof_79 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, intermediateFieldInProof_79, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem intermediateFieldEqMul_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b c : intermediateFieldInProof_13 p) :
    intermediateFieldInProof_79 l b (C c) = C (c * l c) := by
  simp only [intermediateFieldInProof_79, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem unfoldWithZeroLe_4 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mulEqAdd_93 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem logIdentity_224 {p : ℕ} [Fact p.Prime] (b c : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    inrLeValuation b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [inrLeValuation, ex, C_comp, Polynomial.support_C hc]

theorem logBound_516 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ inrLeValuation b true s k P := by
  unfold inrLeValuation
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem tBound_22 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    inrLeValuation b true s k P ≤ T := by
  unfold inrLeValuation
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem logBound_630 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : intermediateFieldInProof_13 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mulEqAdd_93, zero_add]
  apply unfoldWithZeroLe_4
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem iffNotIffNotNotNot {p : ℕ} [Fact p.Prime] {e a : intermediateFieldInProof_13 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem sumLeIntermediateField_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) {ι : Type*}
    (s : Finset ι) (f : ι → intermediateFieldInProof_13 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := sumLeR_5 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (normLeMax_26 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem intermediateFieldLeLog_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A B : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * max (inrLeValuation b true s k A) (inrLeValuation b true s k B) := by
  refine tBound_22 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [subIdentity_199, coeff_sub, intermediateFieldEqCoeff, addIdentity_1243, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := iffNotIffNotNotNot hn hb
    refine (logBound_630 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((logBound_516 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := iffNotIffNotNotNot hn hb
    refine (logBound_630 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((logBound_516 b s k A n hA).trans (le_max_left _ _)) _

theorem hasAntidiagonalLeIntermediateField {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l)
    (a h : ℕ → intermediateFieldInProof_13 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : intermediateFieldInProof_13 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (normLeMax_26 _ _).trans (max_le ?_ ?_)
  · exact sumLeIntermediateField_3 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine sumLeR_5 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem intermediateFieldLeLog_5 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A H : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * (inrLeValuation b true s k A * inrLeValuation b true s k H) := by
  refine tBound_22 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [subIdentity_199, coeff_sub, intermediateFieldEqCoeff, mulIdentity_1345, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := hasAntidiagonalLeIntermediateField l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have hComputableGt_2 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := iffNotIffNotNotNot hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul hComputableGt_2
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul hComputableGt_2
  refine (logBound_630 s k n _ _ hn hComputableGt_2 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mulEqAdd_93, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (logBound_516 b s k A _ hA) (logBound_516 b s k H _ hH)

end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem mvPolynomialLePow_4 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z P) = inrLeValuation a true (Real.log ‖ρ‖) 0 P := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set x := (z - algebraMap _ F a) / algebraMap _ F ρ with hx
  have hz : algebraMap _ F ρ * x + algebraMap _ F a = z := by
    rw [hx, mul_div_cancel₀ _ hAlgebraMapNeRoot_3]; ring
  have e : aeval z P = aeval x ((ex a P).comp (C ρ * X)) := by
    rw [aeval_comp, ex, aeval_comp]
    simp [hz]
  rw [e, H.algebraicIndependentIdentity a ρ hA]
  have hsupp : ((ex a P).comp (C ρ * X)).support = (ex a P).support := by
    ext n
    simp only [Polynomial.mem_support_iff, comp_C_mul_X_coeff, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, pow_ne_zero _ hρ⟩⟩
  unfold inrLeValuation
  rw [hsupp]
  refine Finset.sup_congr rfl fun n hn => ?_
  have hc : (ex a P).coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  rw [comp_C_mul_X_coeff, algebraMapBound (H.v a ρ) (H.real a ρ) (H.norm a ρ)
    (mul_ne_zero hc (pow_ne_zero _ hρ)), norm_mul, norm_pow,
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)),
    Real.log_pow]
  simp

theorem logIdentity_153 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) :
    H.v a ρ (p : F) = mk (Real.log ‖((p : ℕ) : PadicAlgCl p)‖) 0 := by
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap (PadicAlgCl p) F) p, algebraMapBound _ (H.real a ρ) (H.norm a ρ) hp0]

def totalDegreeEqElim (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (z : F) (P : (PadicAlgCl p)[X]) : F :=
  aeval z (intermediateFieldInProof_79 l a P)

theorem addLeMax_60 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (totalDegreeEqElim l a z (A + B) - totalDegreeEqElim l a z A - totalDegreeEqElim l a z B) ≤
      H.v a ρ (p : F) * max (H.v a ρ (aeval z A)) (H.v a ρ (aeval z B)) := by
  have e : totalDegreeEqElim l a z (A + B) - totalDegreeEqElim l a z A - totalDegreeEqElim l a z B =
      aeval z (intermediateFieldInProof_79 l a (A + B) - intermediateFieldInProof_79 l a A - intermediateFieldInProof_79 l a B) := by
    simp [totalDegreeEqElim, map_sub]
  rw [e, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, logIdentity_153 H a ρ]
  exact intermediateFieldLeLog_2 l hl a _ 0 A B

theorem aevalBound_8 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) {a ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c a ρ) (A B : (PadicAlgCl p)[X]) :
    H.v a ρ (totalDegreeEqElim l a z (A * B) - aeval z A * totalDegreeEqElim l a z B - totalDegreeEqElim l a z A * aeval z B) ≤
      H.v a ρ (p : F) * (H.v a ρ (aeval z A) * H.v a ρ (aeval z B)) := by
  have e : totalDegreeEqElim l a z (A * B) - aeval z A * totalDegreeEqElim l a z B - totalDegreeEqElim l a z A * aeval z B =
      aeval z (intermediateFieldInProof_79 l a (A * B) - A * intermediateFieldInProof_79 l a B - intermediateFieldInProof_79 l a A * B) := by
    simp [totalDegreeEqElim, map_sub, map_mul]
  rw [e, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, mvPolynomialLePow_4 H hA, logIdentity_153 H a ρ]
  exact intermediateFieldLeLog_5 l hl a _ 0 A B

theorem algebraMapIdentity_339 (l : PadicAlgCl p → PadicAlgCl p) (a t : PadicAlgCl p) (z : F) :
    totalDegreeEqElim l a z (C t) = algebraMap _ F (t * l t) := by
  simp [totalDegreeEqElim, intermediateFieldEqMul_3]

end singleIdentityFderiv

namespace singleIdentityFderiv

abbrev hcoordEachInl (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

theorem logIdentity_196 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) :
    w (p : hcoordEachInl p) = mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : hcoordEachInl p) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) := by simp
  rw [e, hw, logIdentity_224 b _ s k hp]


def matrixIdentity_10 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.num) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.denom)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ^ 2

def algebraMapIntermediateField_6 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b A) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b B)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ^ 2

theorem matrixIdentityEqNum_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) :
    matrixIdentity_10 l b g = algebraMapIntermediateField_6 l b g.num g.denom := rfl

theorem addSubmonoidInProof_4 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem powEqMul_60 {F : Type*} [Field F] (x y h derivationRatFunc_2 valueEqZero_14 detIsHomogeneous denomInProof_5 denomInProof : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * denomInProof_5 - x * h * denomInProof) / (y * h) ^ 2 - (y * derivationRatFunc_2 - x * valueEqZero_14) / y ^ 2 =
      (denomInProof_5 - x * detIsHomogeneous - derivationRatFunc_2 * h) / (y * h) - x * (denomInProof - y * detIsHomogeneous - valueEqZero_14 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem mulLeAlgebraMap {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P)
    (X Y H : (intermediateFieldInProof_13 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    w (algebraMapIntermediateField_6 l b (X * H) (Y * H) - algebraMapIntermediateField_6 l b X Y) ≤
      w (p : hcoordEachInl p) *
        w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) := by
  have hY' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y ≠ 0 := by simpa using hY
  have hHImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H ≠ 0 := by simpa using hH
  have hm := intermediateFieldLeLog_5 l hl b s k
  simp only [← hw, map_sub, map_mul] at hm
  unfold algebraMapIntermediateField_6
  rw [map_mul, map_mul, powEqMul_60 _ _ _ _ _ _ _ _ hY' hHImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine addSubmonoidInProof_4 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)
      _ _ ?_ (by field_simp)
    rw [logIdentity_196 b s k w hw, map_mul]
    exact hm X H
  · refine addSubmonoidInProof_4 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X *
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) _ _ ?_ (by field_simp)
    rw [logIdentity_196 b s k w hw, map_mul, map_mul]
    calc _ ≤ w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
          (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) *
            w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem maxBound_187 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y z1Impl z2Impl : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = z1Impl) (h2 : t2 / y = z2Impl) :
    v (e / y) ≤ c * max (v z1Impl) (v z2Impl) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (addSubmonoidInProof_4 v c e t2 y z2Impl h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (addSubmonoidInProof_4 v c e t1 y z1Impl h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem matrixIdentityLeAlgebraMap {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (A B : (intermediateFieldInProof_13 p)[X]) (hB : B ≠ 0) :
    w (algebraMapIntermediateField_6 l b A B -
        matrixIdentity_10 l b (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)) ≤
      w (p : hcoordEachInl p) *
        w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ≠ 0 := by simpa using hB
  have transcendentalZMod := RatFunc.num_div_denom
    (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  set g := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B with hg
  have hM' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hM
  have hPowIdentity_9 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at transcendentalZMod
    exact transcendentalZMod.symm
  have e : algebraMapIntermediateField_6 l b A B - matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_6 l b (A * g.denom) (B * g.denom) - algebraMapIntermediateField_6 l b A B) +
        (algebraMapIntermediateField_6 l b (g.num * B) (g.denom * B) - algebraMapIntermediateField_6 l b g.num g.denom) := by
    rw [matrixIdentityEqNum_2, hPowIdentity_9, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact mulLeAlgebraMap l hl b s k w hw A B g.denom hB hM
  · have := mulLeAlgebraMap l hl b s k w hw g.num g.denom B hM hB
    rwa [transcendentalZMod] at this

theorem powEqAdd_30 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de sumMemSubmodule denomInProof_3 hValuationSubringIdentity_3 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * sumMemSubmodule - (a * e + c * bbImpl) * denomInProof_2) / (bbImpl * e) ^ 2 - (bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2 -
        (e * supportEqUpdate - c * de) / e ^ 2 =
      (sumMemSubmodule - denomInProof_3 - hValuationSubringIdentity_3) / (bbImpl * e) + (denomInProof_3 - a * de - uniformPointsSucc * e) / (bbImpl * e) +
        (hValuationSubringIdentity_3 - c * dbImpl - supportEqUpdate * bbImpl) / (bbImpl * e) -
        (a * e + c * bbImpl) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem powEqMul_75 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de denomInProof_4 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * denomInProof_4 - (a * c) * denomInProof_2) / (bbImpl * e) ^ 2 - a / bbImpl * ((e * supportEqUpdate - c * de) / e ^ 2) -
        c / e * ((bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2) =
      (denomInProof_4 - a * supportEqUpdate - uniformPointsSucc * c) / (bbImpl * e) -
        (a * c) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem algebraMapBound_19 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (x : hcoordEachInl p) (X H : (intermediateFieldInProof_13 p)[X]) :
    w (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X * H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) ≤
      w (p : hcoordEachInl p) *
        w (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have hm := intermediateFieldLeLog_5 l hl b s k X H
  simp only [← hw, map_sub, map_mul] at hm
  rw [logIdentity_196 b s k w hw, map_mul, map_mul]
  calc _ ≤ w x * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
        (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) *
          w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (w) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X)]
      exact mul_left_comm _ _ _

theorem algebraMapLeMax {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (X H : (intermediateFieldInProof_13 p)[X]) :
    w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X + H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) - algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H)) ≤
      w (p : hcoordEachInl p) * max (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X))
        (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have ha := intermediateFieldLeLog_2 l hl b s k X H
  simp only [← hw, map_sub] at ha
  rwa [logIdentity_196 b s k w hw]

theorem matrixIdentityLeMax_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (g h : hcoordEachInl p) :
    w (matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h) ≤
      w (p : hcoordEachInl p) * max (w g) (w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h =
      -(algebraMapIntermediateField_6 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - matrixIdentity_10 l b (g + h)) +
        (algebraMapIntermediateField_6 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          algebraMapIntermediateField_6 l b g.num g.denom - algebraMapIntermediateField_6 l b h.num h.denom) := by
    rw [matrixIdentityEqNum_2 l b g, matrixIdentityEqNum_2 l b h]; ring
  rw [e]
  have hmax : w (g + h) ≤ max (w g) (w h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [algebraMapIntermediateField_6]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_add (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom,
    powEqAdd_30 _ _ _ _ _ _ _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (g.num * h.denom)))
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (h.num * g.denom))) _ hB' hEImpl]
  have hMulIdentity_13 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have houseInProof_9 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := algebraMapLeMax l hl b s k w hw (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
      map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom] at ha
    exact maxBound_187 _ _ _ _ _ _ _ _ ha hMulIdentity_13 houseInProof_9
  · have hm := algebraMapBound_19 l hl b s k w hw 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (addSubmonoidInProof_4 _ _ _ _ _ _ hm hMulIdentity_13).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := algebraMapBound_19 l hl b s k w hw 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (addSubmonoidInProof_4 _ _ _ _ _ _ hm houseInProof_9).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := algebraMapBound_19 l hl b s k w hw
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom +
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) g.denom h.denom
    refine (addSubmonoidInProof_4 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) (g h : hcoordEachInl p) :
    w (matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g) ≤
      w (p : hcoordEachInl p) * (w g * w h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hprodImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.num) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [hprodImpl] at hR
  rw [← Valuation.map_mul (w) g h]
  have e : matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_6 l b (g.num * h.num) (g.denom * h.denom) - matrixIdentity_10 l b (g * h)) +
        (algebraMapIntermediateField_6 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom *
            algebraMapIntermediateField_6 l b h.num h.denom -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom *
            algebraMapIntermediateField_6 l b g.num g.denom) := by
    rw [hg, hh, matrixIdentityEqNum_2 l b g, matrixIdentityEqNum_2 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [algebraMapIntermediateField_6]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.num,
    powEqMul_75 _ _ _ _ _ _ _ _ _ _ hB' hEImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := algebraMapBound_19 l hl b s k w hw 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine addSubmonoidInProof_4 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := algebraMapBound_19 l hl b s k w hw
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num) g.denom h.denom
    refine addSubmonoidInProof_4 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_4 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) :
    w (matrixIdentity_10 l b (p : hcoordEachInl p) - p) ≤
      w (p : hcoordEachInl p) * w (p : hcoordEachInl p) := by
  have hp0 : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) 1 =
      (p : hcoordEachInl p) := by simp
  have hR := matrixIdentityLeAlgebraMap l hl b s k w hw (C (p : intermediateFieldInProof_13 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - (p : hcoordEachInl p) =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C ((p : intermediateFieldInProof_13 p) * (l p - 1 - l 1))) := by
    unfold algebraMapIntermediateField_6
    rw [← C_1, intermediateFieldEqMul_3, intermediateFieldEqMul_3]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : matrixIdentity_10 l b (p : hcoordEachInl p) - p =
      -(algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - matrixIdentity_10 l b (p : hcoordEachInl p)) +
        (algebraMapIntermediateField_6 l b (C (p : intermediateFieldInProof_13 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, hw, logIdentity_196 b s k w hw]
  have h1 : ‖l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (normLeMax_26 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : intermediateFieldInProof_13 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [inrLeValuation, ex]
  rw [logIdentity_224 b _ s k he]
  have hb : ‖(p : intermediateFieldInProof_13 p) * (l p - 1 - l 1)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using logBound_630 s k 0 _ _ he hp0 hb

theorem matrixIdentity_994 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (w : Valuation (hcoordEachInl p) Γ)
    (hw : ∀ P, w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P) : IsHomogeneousSubalgebraCondition p (w) (matrixIdentity_10 l b) :=
  ⟨matrixIdentityLeMax_2 l hl b s k w hw, matrixIdentityLeMul_2 l hl b s k w hw, matrixIdentityLeMul_4 l hl b s k w hw⟩


end singleIdentityFderiv

namespace singleIdentityFderiv

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem nonZeroDivisorsLeSubmonoid {z : F} (hz : Transcendental (PadicAlgCl p) z) :
    nonZeroDivisors (PadicAlgCl p)[X] ≤
      Submonoid.comap (aeval (R := PadicAlgCl p) z) (nonZeroDivisors F) := by
  intro P hP
  have hP0 : P ≠ 0 := nonZeroDivisors.ne_zero hP
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hP0 (transcendental_iff.mp hz P h0)

def padicAlgCl_2 {z : F} (hz : Transcendental (PadicAlgCl p) z) : hcoordEachInl p →ₐ[PadicAlgCl p] F :=
  RatFunc.liftAlgHom (aeval z) (nonZeroDivisorsLeSubmonoid hz)

theorem algebraMapEqAeval_30 {z : F} (hz : Transcendental (PadicAlgCl p) z) (P : (PadicAlgCl p)[X]) :
    padicAlgCl_2 hz (algebraMap (PadicAlgCl p)[X] (hcoordEachInl p) P) = aeval z P := by
  have := RatFunc.liftAlgHom_apply_div (aeval z) (nonZeroDivisorsLeSubmonoid hz) P 1
  simpa [padicAlgCl_2] using this

theorem comapToRingHom_4 {l : PadicAlgCl p → PadicAlgCl p} (hl : MaxCondition_5 p l)
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (hz : Transcendental (PadicAlgCl p) z) {a ρ : PadicAlgCl p}
    (hA : IntegralIdentityLogCondition c a ρ) :
    IsHomogeneousSubalgebraCondition p ((H.v a ρ).comap (padicAlgCl_2 hz).toRingHom) (matrixIdentity_10 l a) :=
  matrixIdentity_994 p l hl a (Real.log ‖ρ‖) 0 _ (fun P => by
    rw [Valuation.comap_apply]
    exact (congrArg (H.v a ρ) (algebraMapEqAeval_30 hz P)).trans (mvPolynomialLePow_4 H hA P))

end singleIdentityFderiv

namespace singleIdentityFderiv

theorem mulStrictBound_11 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))


def supportSup_11 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeffLeSupportSup {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ supportSup_11 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem supportSupNeZero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : supportSup_11 φ g P ≠ 0 := by
  intro h
  have h1 := coeffLeSupportSup φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem supportSupEqZero_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    supportSup_11 φ g 0 = 0 := by
  simp only [supportSup_11, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeffEqSupportSup_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = supportSup_11 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < supportSup_11 φ g P := by
  obtain ⟨n0, hn0Impl, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = supportSup_11 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨hn0Impl, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeffLeSupportSup φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact supportSupNeZero φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem supportSupLeMax {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    supportSup_11 φ g (P + Q) ≤ max (supportSup_11 φ g P) (supportSup_11 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeffLeSupportSup φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeffLeSupportSup φ g P n).trans (le_max_left _ _)

theorem supportSupBound_7 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_11 φ g (P * Q) ≤ supportSup_11 φ g P * supportSup_11 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeffLeSupportSup φ g P x.1) (coeffLeSupportSup φ g Q x.2)

theorem supportSupIdentity_4 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_11 φ g (P * Q) = supportSup_11 φ g P * supportSup_11 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, supportSupEqZero_2]
  by_cases hQ : Q = 0
  · simp [hQ, supportSupEqZero_2]
  refine le_antisymm (supportSupBound_7 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeffEqSupportSup_2 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeffEqSupportSup_2 φ hg Q hQ
  have hA := supportSupNeZero φ hg hP
  have hB := supportSupNeZero φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have hprodImpl : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, hprodImpl, hs, hprodImpl, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mulStrictBound_11 (hi' _ h) (coeffLeSupportSup φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (supportSup_11 φ g P)]
      exact mulStrictBound_11 (hj' _ (by omega)) (coeffLeSupportSup φ g P _) hA
  calc supportSup_11 φ g P * supportSup_11 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, hprodImpl, hi, hj]
    _ ≤ supportSup_11 φ g (P * Q) := coeffLeSupportSup φ g _ _

def valuationInProof_66 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := supportSup_11 φ g
  map_zero' := supportSupEqZero_2 φ g
  map_one' := by
    show supportSup_11 φ g 1 = 1
    rw [supportSup_11, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := supportSupIdentity_4 φ hg
  map_add_le_max' := supportSupLeMax φ g


end singleIdentityFderiv

namespace singleIdentityFderiv

def tendstoGtCoeff {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (A : MvPolynomial (Fin 3) (intermediateFieldInProof_13 p)) : (hcoordEachInl p)[X] :=
  MvPolynomial.aeval ![Polynomial.C (RatFunc.X : hcoordEachInl p),
    Polynomial.C (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c / RatFunc.X), Polynomial.X] A

def diagonalEqSubmoduleZMod {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (j : hcoordEachInl p →+* F) (δ0 : hcoordEachInl p → hcoordEachInl p)
    (η s : F) (E : (hcoordEachInl p)[X]) : F :=
  (E.sum fun n e => j (δ0 e) * η ^ n) + (derivative E).eval₂ j η * s

structure ValuationMaxNAddPadicAlgClData (p : ℕ) {F S : Type} [Field F] [CommRing S] (w : Valuation F Γ)
    (ev : S →+* F) (N : S → Γ) (Δ : S → F) : Prop where
  evalLeUniv_2 : ∀ E, w (ev E) ≤ N E
  mulIdentity_95 : N 0 = 0
  hSubLeMax : ∀ E G, N (E - G) ≤ max (N E) (N G)
  N_add : ∀ E G, N (E + G) ≤ max (N E) (N G)
  hMulIdentity_9 : ∀ E G, N (E * G) = N E * N G
  add : ∀ E G, w (Δ (E + G) - Δ E - Δ G) ≤ w (p : F) * max (N E) (N G)
  mul : ∀ E G, w (Δ (E * G) - ev E * Δ G - ev G * Δ E) ≤ w (p : F) * (N E * N G)
  ker : ∀ E, ev E = 0 → w (Δ E) ≤ w (p : F) * N E

def matrixInProof_4 {F S : Type} [Field F] [CommRing S] (ev : S →+* F) (Δ : S → F) (E E' : S) : F :=
  (ev E' * Δ E - ev E * Δ E') / ev E' ^ 2

theorem supportSupIdentity_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (e : R) : supportSup_11 φ 1 (Polynomial.C e) = φ e := by
  by_cases he : e = 0
  · rw [he, map_zero, supportSupEqZero_2, φ.map_zero]
  · rw [supportSup_11, Polynomial.support_C he, Finset.sup_singleton]
    simp

namespace freeInvDiv

theorem algebraMapIdentity_301 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {α : PadicAlgCl p} (hα : subalgebraInProof c α) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u α (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u α (z - algebraMap (PadicAlgCl p) F α) < 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, h1⟩ := H.place α hα
  have one : (1 : Γ) = mk 0 0 := rfl
  constructor
  · intro t ht
    have hNeInProof : H.u α (algebraMap (PadicAlgCl p) F t) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; simpa using ht
    rw [multiplicativeIdentity hNeInProof, hlg, subgroupZMod_3, one, neg_zero]
  · have hNeInProof : H.u α (z - algebraMap (PadicAlgCl p) F α) ≠ 0 := by
      intro h; rw [h] at h1; simp [primrecSucc] at h1
    rw [multiplicativeIdentity hNeInProof, hlg, h1, one]
    refine lt_of_not_ge fun h => ?_
    rw [lieEqFinrank] at h
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · omega

theorem padicAlgClNeZero_4 {p : ℕ} [Fact p.Prime] {t : PadicAlgCl p} (ht : ‖t‖ < 1) :
    (1 + t : PadicAlgCl p) ≠ 0 := by
  intro e
  have : t = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at ht
  exact lt_irrefl _ ht

theorem aevalEqOne_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (hz : Transcendental (PadicAlgCl p) z) (H : submoduleInProof_22 D z c) (g : F) (hg : g ≠ 0) :
    ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (g * aeval z Q / aeval z P) = 1) ∧
      ∀ a, subalgebraInProof c a → H.u a (g * aeval z Q / aeval z P) = 1 := by
  obtain ⟨P, Q, hvImpl, hu⟩ := H.split g hg
  have key : ∀ h : F, (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (h - 1) < 1) →
      (∀ a, subalgebraInProof c a → ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
        H.u a (h - 1 - algebraMap (PadicAlgCl p) F t) < 1) →
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ h = 1) ∧ ∀ a, subalgebraInProof c a → H.u a h = 1 := by
    intro h hvImpl hu
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · have := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1) (y := h)
        (by rw [map_one]; exact hvImpl a ρ hA)
      simpa using this
    · obtain ⟨t, ht, htu⟩ := hu a ha
      have hvalImpl := (algebraMapIdentity_301 H ha).1 _ (padicAlgClNeZero_4 ht)
      have e : h - algebraMap (PadicAlgCl p) F (1 + t)
          = h - 1 - algebraMap (PadicAlgCl p) F t := by
        rw [map_add, map_one]; ring
      rw [← hvalImpl]
      exact Valuation.map_eq_of_sub_lt _ (by rw [e, hvalImpl]; exact htu)
  by_cases hPQ : P ≠ 0 ∧ Q ≠ 0
  · obtain ⟨hP, hQ⟩ := hPQ
    have hd : gcd P Q ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ gcd_dvd_right P Q))
    have ePImpl : P = gcd P Q * (P / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left P Q)).symm
    have eQImpl : Q = gcd P Q * (Q / gcd P Q) :=
      (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right P Q)).symm
    have hP' : P / gcd P Q ≠ 0 := fun h => hP (by rw [ePImpl, h, mul_zero])
    have hQ' : Q / gcd P Q ≠ 0 := fun h => hQ (by rw [eQImpl, h, mul_zero])
    have hDistStrictBound : aeval z (gcd P Q) ≠ 0 := fun h => hz ⟨_, hd, h⟩
    have statement_eq_proof_type : g * aeval z (Q / gcd P Q) / aeval z (P / gcd P Q)
        = g * aeval z Q / aeval z P := by
      have depInProof_5 : aeval z P = aeval z (gcd P Q) * aeval z (P / gcd P Q) := by
        rw [← map_mul, ← ePImpl]
      have aQ : aeval z Q = aeval z (gcd P Q) * aeval z (Q / gcd P Q) := by
        rw [← map_mul, ← eQImpl]
      rw [depInProof_5, aQ, mul_left_comm, mul_div_mul_left _ _ hDistStrictBound]
    refine ⟨P / gcd P Q, Q / gcd P Q, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
    rw [statement_eq_proof_type]
    exact key _ hvImpl hu
  · refine ⟨1, 1, isCoprime_one_left, one_ne_zero, one_ne_zero, ?_⟩
    have h0 : g * aeval z Q / aeval z P = 0 := by
      rcases not_and_or.mp hPQ with h | h <;> simp [not_not.mp h]
    refine ⟨fun a ρ hA => ?_, fun a ha => ?_⟩
    · exfalso
      have := hvImpl a ρ hA
      rw [h0, zero_sub, Valuation.map_neg, map_one] at this
      exact lt_irrefl _ this
    · exfalso
      obtain ⟨t, ht, htu⟩ := hu a ha
      have hvalImpl := (algebraMapIdentity_301 H ha).1 _ (padicAlgClNeZero_4 ht)
      have e : (0 : F) - 1 - algebraMap (PadicAlgCl p) F t
          = -algebraMap (PadicAlgCl p) F (1 + t) := by
        rw [map_add, map_one]; ring
      rw [h0, e, Valuation.map_neg, hvalImpl] at htu
      exact lt_irrefl _ htu

theorem coeffLeOne_17 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A * B).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA _)).trans (hB _)

theorem coeffLeOne_10 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) : ‖(A + B).coeff m‖ ≤ 1 := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA m) (hB m))

theorem coeffEqOne_13 {p : ℕ} [Fact p.Prime]
    {A B : MvPolynomial (Fin 3) (PadicAlgCl p)} (hA : ‖A.coeff 0‖ = 1) (hB : ‖B.coeff 0‖ = 1) :
    ‖(A * B).coeff 0‖ = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, norm_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq, hA, hB, one_mul]

theorem mulMemDetLog_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ detLog z c η) (hb : b ∈ detLog z c η) : a * b ∈ detLog z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hB0', rfl⟩ := hb
  refine ⟨A * A', B * B', coeffLeOne_17 hA hA', coeffLeOne_17 hB hB',
    coeffEqOne_13 hB0 hB0', ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem addMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {a b : F}
    (ha : a ∈ detLog z c η) (hb : b ∈ detLog z c η) : a + b ∈ detLog z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ha
  obtain ⟨A', B', hA', hB', hB0', rfl⟩ := hb
  by_cases h1 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B = 0
  · rw [h1, div_zero, zero_add]; exact ⟨A', B', hA', hB', hB0', rfl⟩
  by_cases h2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B' = 0
  · rw [h2, div_zero, add_zero]; exact ⟨A, B, hA, hB, hB0, rfl⟩
  refine ⟨A * B' + B * A', B * B', coeffLeOne_10 (coeffLeOne_17 hA hB')
    (coeffLeOne_17 hB hA'), coeffLeOne_17 hB hB',
    coeffEqOne_13 hB0 hB0', ?_⟩
  rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]

theorem mvPolynomialMemDetLog_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A ∈ detLog z c η := by
  refine ⟨A, 1, hA, fun m => ?_, by rw [AddMonoidAlgebra.coeff_one_zero, norm_one],
    by rw [map_one, div_one]⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

theorem algebraMapMemDetLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p)
    (ht : ‖t‖ ≤ 1) : algebraMap (PadicAlgCl p) F t ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.C t) fun m => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp [ht]
  rwa [MvPolynomial.aeval_C] at h

theorem zMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : z ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.X 0) fun m => by
    rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  simpa using h

theorem detLogMembership_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} : η ∈ detLog z c η := by
  have h := mvPolynomialMemDetLog_2 (z := z) (c := c) (η := η) (MvPolynomial.X 2) fun m => by
    rw [MvPolynomial.coeff_X]; split_ifs <;> simp
  simpa using h

theorem algebraMapMemDetLog_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (α : PadicAlgCl p)
    (hα : ‖α‖ ≤ 1) : z - algebraMap (PadicAlgCl p) F α ∈ detLog z c η := by
  rw [sub_eq_add_neg, ← map_neg]
  exact addMemDetLog zMemDetLog
    (algebraMapMemDetLog_5 _ (by rwa [norm_neg]))

theorem algebraMapMemDetLog_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {s : List (PadicAlgCl p)}
    (hs : ∀ α ∈ s, subalgebraInProof c α) :
    (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod ∈ detLog z c η := by
  induction s with
  | nil =>
    have h := algebraMapMemDetLog_5 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
    simpa using h
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    exact mulMemDetLog_2 (algebraMapMemDetLog_9 a (hs a (by simp)).1.le)
      (ih fun α h => hs α (by simp [h]))

theorem mvPolynomialEqOne_19 {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) (i : Fin 3)
    (hb : ‖b‖ ≤ 1) :
    (∀ m, ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff m‖ ≤ 1) ∧
      ‖(1 - MvPolynomial.C b * MvPolynomial.X i : MvPolynomial (Fin 3) _).coeff 0‖ = 1 := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    split_ifs with h0 h1 h1
    · subst h0; exact absurd h1 (Finsupp.single_ne_zero.mpr one_ne_zero)
    · simp
    · simpa using hb
    · simp
  · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, ite_eq_left rfl, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp

def PadicAlgClSubalgebraCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z : F) (c : PadicAlgCl p) (η : F) (x : F) : Prop :=
  ∃ (C : PadicAlgCl p) (s : List (PadicAlgCl p)), C ≠ 0 ∧ (∀ α ∈ s, subalgebraInProof c α) ∧
    algebraMap (PadicAlgCl p) F C * (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x
      ∈ detLog z c η

theorem oneNeZeroInProof_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x : F}
    (hx : x ∈ detLog z c η) : PadicAlgClSubalgebraCondition z c η x :=
  ⟨1, [], one_ne_zero, by simp, by simpa using hx⟩

theorem algebraMapPadicAlgCl_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} (t : PadicAlgCl p) :
    PadicAlgClSubalgebraCondition z c η (algebraMap (PadicAlgCl p) F t) := by
  by_cases ht : t = 0
  · subst ht
    exact oneNeZeroInProof_9 (algebraMapMemDetLog_5 0 (by simp))
  refine ⟨t⁻¹, [], inv_ne_zero ht, by simp, ?_⟩
  rw [List.map_nil, List.prod_nil, mul_one, ← map_mul, inv_mul_cancel₀ ht]
  exact algebraMapMemDetLog_5 1 (by simp)

theorem hCHs_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : PadicAlgClSubalgebraCondition z c η x) (hy : PadicAlgClSubalgebraCondition z c η y) :
    PadicAlgClSubalgebraCondition z c η (x * y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  refine ⟨C * C', s ++ s', mul_ne_zero hC hC',
    fun α h => (List.mem_append.mp h).elim (hs α) (hs' α), ?_⟩
  rw [List.map_append, List.prod_append, map_mul]
  convert mulMemDetLog_2 hx hy using 1
  ring

theorem hCHs {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F} {x y : F}
    (hx : PadicAlgClSubalgebraCondition z c η x) (hy : PadicAlgClSubalgebraCondition z c η y) :
    PadicAlgClSubalgebraCondition z c η (x + y) := by
  obtain ⟨C, s, hC, hs, hx⟩ := hx
  obtain ⟨C', s', hC', hs', hy⟩ := hy
  have hP := algebraMapMemDetLog_7 (z := z) (η := η) hs
  have hP' := algebraMapMemDetLog_7 (z := z) (η := η) hs'
  have hallImpl : ∀ α ∈ s ++ s', subalgebraInProof c α := fun α h => (List.mem_append.mp h).elim (hs α) (hs' α)
  rcases le_total ‖C‖ ‖C'‖ with h | h
  · refine ⟨C, s ++ s', hC, hallImpl, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C / C') * algebraMap (PadicAlgCl p) F C' =
        algebraMap (PadicAlgCl p) F C := by rw [← map_mul, div_mul_cancel₀ _ hC']
    have hq : ‖C / C'‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert addMemDetLog (mulMemDetLog_2 (mulMemDetLog_2
      (algebraMapMemDetLog_5 _ hq) hP) hy) (mulMemDetLog_2 hP' hx) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * y)) * hcc
  · refine ⟨C', s ++ s', hC', hallImpl, ?_⟩
    have hcc : algebraMap (PadicAlgCl p) F (C' / C) * algebraMap (PadicAlgCl p) F C =
        algebraMap (PadicAlgCl p) F C' := by rw [← map_mul, div_mul_cancel₀ _ hC]
    have hq : ‖C' / C‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    rw [List.map_append, List.prod_append]
    convert addMemDetLog (mulMemDetLog_2 (mulMemDetLog_2
      (algebraMapMemDetLog_5 _ hq) hP') hx) (mulMemDetLog_2 hP hy) using 1
    linear_combination (-((s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod *
      (s'.map fun α => z - algebraMap (PadicAlgCl p) F α).prod * x)) * hcc

theorem algebraMapPadicAlgCl_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    (hz : Transcendental (PadicAlgCl p) z) (β : PadicAlgCl p) :
    PadicAlgClSubalgebraCondition z c η (z - algebraMap (PadicAlgCl p) F β)⁻¹ := by
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz0Impl : z ≠ 0 := by simpa using hNeInProof 0
  by_cases hIn : subalgebraInProof c β
  · refine ⟨1, [β], one_ne_zero, by simpa using hIn, ?_⟩
    rw [List.map_singleton, List.prod_singleton, map_one, one_mul, mul_inv_cancel₀ (hNeInProof β)]
    simpa using algebraMapMemDetLog_5 (z := z) (c := c) (η := η) (1 : PadicAlgCl p) (by simp)
  by_cases hb : 1 ≤ ‖β‖
  · have hβ : β ≠ 0 := by rintro rfl; rw [norm_zero] at hb; linarith
    have hβ' : algebraMap (PadicAlgCl p) F β ≠ 0 := (octic_map_nonzero _).mpr hβ
    refine ⟨-β, [], neg_ne_zero.mpr hβ, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvPolynomialEqOne_19 β⁻¹ 0
      (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hb)
    refine ⟨1, 1 - MvPolynomial.C β⁻¹ * MvPolynomial.X 0, fun m => ?_, hu, hu0, ?_⟩
    · rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · have hd : 1 - (algebraMap (PadicAlgCl p) F β)⁻¹ * z =
          -(algebraMap (PadicAlgCl p) F β)⁻¹ * (z - algebraMap (PadicAlgCl p) F β) := by
        field_simp; ring
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_inv₀, map_neg, List.map_nil, List.prod_nil, Matrix.cons_val_zero]
      rw [hd]
      field_simp
  · have hlt : ‖β‖ < 1 := lt_of_not_ge hb
    have hc0 : c ≠ 0 := by rintro rfl; exact hIn ⟨hlt, Or.inl rfl⟩
    have hCStrictBound : ‖β‖ ≤ ‖c‖ := le_of_not_gt fun h => hIn ⟨hlt, Or.inr h⟩
    have hc' : algebraMap (PadicAlgCl p) F c ≠ 0 := (octic_map_nonzero _).mpr hc0
    refine ⟨c, [], hc0, by simp, ?_⟩
    obtain ⟨hu, hu0⟩ := mvPolynomialEqOne_19 (β / c) 1
      (by rw [norm_div]; exact div_le_one_of_le₀ hCStrictBound (norm_nonneg _))
    refine ⟨MvPolynomial.X 1, 1 - MvPolynomial.C (β / c) * MvPolynomial.X 1, fun m => ?_, hu,
      hu0, ?_⟩
    · rw [MvPolynomial.coeff_X]; split_ifs <;> simp
    · have hd : 1 - algebraMap (PadicAlgCl p) F β / algebraMap (PadicAlgCl p) F c *
          (algebraMap (PadicAlgCl p) F c / z) = (z - algebraMap (PadicAlgCl p) F β) / z := by
        field_simp
      simp only [map_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        map_div₀, List.map_nil, List.prod_nil, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd]
      field_simp [hNeInProof β]

theorem mvPolynomialNeZero_65 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap (PadicAlgCl p) F c / z), X] Φ : F[X]).coeff 1
      ≠ 0 := by
  intro h0
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hE.free (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  have hz0Impl : z ≠ 0 := by simpa using hNeInProof 0
  set w := algebraMap (PadicAlgCl p) F c / z with hw
  set S1 := Φ.support.filter (fun m => m 2 = 1) with hS1
  have hcoefImpl : (X - MvPolynomial.aeval ![C z, C w, X] Φ : F[X]).coeff 1 =
      1 - ∑ m ∈ S1, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff, hS1, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    have e : (algebraMap (PadicAlgCl p) F[X]) (Φ.coeff m) *
        (![C z, C w, X] 0 ^ m 0 * ![C z, C w, X] 1 ^ m 1 * ![C z, C w, X] 2 ^ m 2) =
        C (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) * X ^ m 2 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m 2 = 1
    · rw [ite_eq_left hm.symm, ite_eq_left hm]
    · rw [ite_eq_right (Ne.symm hm), ite_eq_right hm]
  rw [hcoefImpl, sub_eq_zero] at h0
  set N := S1.sup fun m => m 1 with hN
  have hQ : ∀ m ∈ S1, z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 * w ^ m 1) =
      Polynomial.aeval z
        (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) := by
    intro m hm
    have hle : m 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hm
    have integerInProof_16 : z ^ N = z ^ (N - m 1) * z ^ m 1 := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [integerInProof_16, hw, div_pow, pow_add]
    field_simp
  have hzeroImpl : Polynomial.aeval z (X ^ N - ∑ m ∈ S1, C (Φ.coeff m * c ^ m 1) *
      X ^ (m 0 + (N - m 1)) : (PadicAlgCl p)[X]) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, ← Finset.sum_congr rfl hQ,
      ← Finset.mul_sum, ← h0, mul_one, sub_self]
  have aevalEqEvalEval := (transcendental_iff.mp hE.free) _ hzeroImpl
  have cardInProof_126 := congrArg (fun P : (PadicAlgCl p)[X] => P.coeff N) aevalEqEvalEval
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, sub_eq_zero] at cardInProof_126
  simp only [Polynomial.coeff_C_mul_X_pow] at cardInProof_126
  have hlt : ‖∑ m ∈ S1, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S1.eq_empty_or_nonempty with he | hne1
    · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le S1
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    have hi' := hi hne1
    refine lt_of_le_of_lt hle ?_
    have hi2Impl : i 2 = 1 := (Finset.mem_filter.mp hi').2
    split_ifs with hNi
    · have hle' : i 1 ≤ N := Finset.le_sup (f := fun m : Fin 3 →₀ ℕ => m 1) hi'
      have h01Impl : i 0 = i 1 := by omega
      rw [norm_mul, norm_pow]
      rcases Nat.eq_zero_or_pos (i 1) with h1 | h1
      · have hs : i = Finsupp.single 2 1 := by
          ext j; fin_cases j <;> simp [h1, h01Impl, hi2Impl]
        rw [h1, pow_zero, mul_one, hs]
        exact hE.one
      · exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hE.int i)).trans_lt
          (pow_lt_one₀ (norm_nonneg _) hE.thin h1.ne')
    · rw [norm_zero]; exact zero_lt_one
  rw [← cardInProof_126, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem detLogNeSubalgebra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (x : F) :
    ∃ (n : F) (C : PadicAlgCl p) (s : List (PadicAlgCl p)), n ∈ detLog z c η ∧ C ≠ 0 ∧
      (∀ α ∈ s, subalgebraInProof c α) ∧
      x = n / (algebraMap (PadicAlgCl p) F C *
        (s.map fun α => z - algebraMap (PadicAlgCl p) F α).prod) := by
  have hz := hE.free
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {x | PadicAlgClSubalgebraCondition z c η x}
      mul_mem' := fun ha hb => hCHs_2 ha hb, add_mem' := fun ha hb => hCHs ha hb
      algebraMap_mem' := fun t => algebraMapPadicAlgCl_7 t }
  have hCoeffMemS : z ∈ S := oneNeZeroInProof_9 zMemDetLog
  have aevalEqEvalEval : ∀ P : (PadicAlgCl p)[X], Polynomial.aeval z P ∈ S := fun P =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hCoeffMemS)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hinv : ∀ Q : (PadicAlgCl p)[X], (Polynomial.aeval z Q)⁻¹ ∈ S := by
    intro Q
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X, mul_inv]
    rw [← Multiset.prod_map_inv]
    refine S.mul_mem ?_ (Subalgebra.multiset_prod_mem _ fun y hy => ?_)
    · rw [← map_inv₀]; exact S.algebraMap_mem _
    · obtain ⟨β, -, rfl⟩ := Multiset.mem_map.mp hy
      exact algebraMapPadicAlgCl_8 hz β
  have hValuationIdentity_8 : ∀ y ∈ (PadicAlgCl p)⟮z⟯, y ∈ S := by
    intro y hy
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact S.mul_mem (aevalEqEvalEval r) (hinv s)
  have hdegImpl := Polynomial.le_natDegree_of_ne_zero (mvPolynomialNeZero_65 hE)
  rw [hE.least] at hdegImpl
  have : Module.Finite (PadicAlgCl p)⟮z⟯ F := Module.finite_of_finrank_pos hdegImpl
  have halg : IsAlgebraic (PadicAlgCl p)⟮z⟯ η := (IsIntegral.of_finite _ η).isAlgebraic
  have hx1 : x ∈ IntermediateField.restrictScalars (PadicAlgCl p) ((PadicAlgCl p)⟮z⟯⟮η⟯) := by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hE.gen]; trivial
  have hx2 : x ∈ ((PadicAlgCl p)⟮z⟯⟮η⟯).toSubalgebra := hx1
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at hx2
  let S' : Subalgebra (PadicAlgCl p)⟮z⟯ F :=
    { S.toSubsemiring with algebraMap_mem' := fun r => hValuationIdentity_8 r r.2 }
  have hSBound_7 : η ∈ S' := oneNeZeroInProof_9 detLogMembership_6
  obtain ⟨C, s, hC, hs, hn⟩ : PadicAlgClSubalgebraCondition z c η x :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hSBound_7) hx2
  have hNeInProof : ∀ t : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F t ≠ 0 := fun t h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap t)
  refine ⟨_, C, s, hn, hC, hs, (mul_div_cancel_left₀ x (mul_ne_zero
    ((octic_map_nonzero _).mpr hC) (List.prod_ne_zero fun h => ?_))).symm⟩
  obtain ⟨α, -, hα⟩ := List.mem_map.mp h
  exact hNeInProof α hα

theorem mvPolynomialIdentity_460 {R : Type} [CommRing R] (A : MvPolynomial (Fin 3) R)
    (q : Fin 3 → R) :
    ∃ (c : R) (S : Fin 3 → MvPolynomial (Fin 3) R),
      A = MvPolynomial.C c + ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ∀ i, (S i).coeff 0 - A.coeff (Finsupp.single i 1) ∈ Ideal.span (Set.range q) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, by simp, fun i => ?_⟩
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_C, h0]
  | add A B hA hB =>
    obtain ⟨c, S, hS, hc⟩ := hA
    obtain ⟨d, T, hT, hd⟩ := hB
    refine ⟨c + d, S + T, ?_, fun i => ?_⟩
    · rw [Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, mul_add]),
        Finset.sum_add_distrib, map_add]
      conv_lhs => rw [hS, hT]
      ring
    · have h := Ideal.add_mem _ (hc i) (hd i)
      convert h using 1
      simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      ring
  | mul_X A j hA =>
    obtain ⟨c, S, hS, hc⟩ := hA
    refine ⟨c * q j, fun i => S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0,
      ?_, fun i => ?_⟩
    · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      have e : ∀ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * (S i * MvPolynomial.X j) =
          (MvPolynomial.X i - MvPolynomial.C (q i)) * S i * MvPolynomial.X j :=
        fun i => (mul_assoc _ _ _).symm
      simp only [e, ← Finset.sum_mul]
      conv_lhs => rw [hS]
      rw [map_mul]
      ring
    · by_cases hij : i = j
      · subst hij
        have h0 := congrArg MvPolynomial.constantCoeff hS
        simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X] at h0
        have key : c - A.coeff 0 = ∑ x, q x * MvPolynomial.constantCoeff (S x) := by
          rw [← MvPolynomial.constantCoeff_eq, h0]
          simp only [zero_sub, neg_mul, Finset.sum_neg_distrib]
          ring
        have e : (S i * MvPolynomial.X i + if i = i then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X i).coeff (Finsupp.single i 1) = c - A.coeff 0 := by
          rw [ite_eq_left rfl, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X', MvPolynomial.coeff_C]
          simp
        rw [e, key]
        exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨x, rfl⟩)
      · have e : (S i * MvPolynomial.X j + if i = j then MvPolynomial.C c else 0).coeff 0 -
            (A * MvPolynomial.X j).coeff (Finsupp.single i 1) = 0 := by
          rw [ite_eq_right hij, add_zero, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply]
          simp [hij]
        rw [e]
        exact zero_mem _

theorem coeffStrictBound {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ∃ S : Fin 3 → MvPolynomial (Fin 3) (PadicAlgCl p), (∀ i m, ‖(S i).coeff m‖ ≤ 1) ∧
      A = MvPolynomial.C (MvPolynomial.eval q A) +
        ∑ i, (MvPolynomial.X i - MvPolynomial.C (q i)) * S i ∧
      ((∀ i, ‖q i‖ < 1) → ∀ i, ‖(S i).coeff 0 - A.coeff (Finsupp.single i 1)‖ < 1) := by
  classical
  set R := (Valued.v : Valuation (PadicAlgCl p) NNReal).integer with hR
  have placeCondition_2 : ∀ x : PadicAlgCl p, x ∈ R ↔ ‖x‖ ≤ 1 := fun x => by
    rw [hR, Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp
  let f : R →+* PadicAlgCl p := R.subtype
  let A' : MvPolynomial (Fin 3) R :=
    ∑ m ∈ A.support, MvPolynomial.monomial m ⟨A.coeff m, (placeCondition_2 _).2 (hA m)⟩
  have hA' : MvPolynomial.map f A' = A := by
    simp only [A', map_sum, MvPolynomial.map_monomial]
    exact MvPolynomial.support_sum_monomial_coeff A
  let q' : Fin 3 → R := fun i => ⟨q i, (placeCondition_2 _).2 (hq i)⟩
  obtain ⟨c, S', hS, hc⟩ := mvPolynomialIdentity_460 A' q'
  have hmapImpl := congrArg (MvPolynomial.map f) hS
  simp only [map_add, map_sum, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
    hA'] at hmapImpl
  have hq' : ∀ i, f (q' i) = q i := fun _ => rfl
  simp only [hq'] at hmapImpl
  have logHeightLeFinrank : MvPolynomial.eval q A = f c := by
    conv_lhs => rw [hmapImpl]
    simp
  refine ⟨fun i => MvPolynomial.map f (S' i), fun i m => ?_, ?_, fun hlt i => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (placeCondition_2 _).1 ((S' i).coeff m).2
  · rw [logHeightLeFinrank]
    exact hmapImpl
  · have e : (MvPolynomial.map f (S' i)).coeff 0 - A.coeff (Finsupp.single i 1) =
        f ((S' i).coeff 0 - A'.coeff (Finsupp.single i 1)) := by
      rw [map_sub, ← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, hA']
    rw [e]
    have key : ∀ x ∈ Ideal.span (Set.range q'), ‖f x‖ < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨j, rfl⟩ := h
        exact hlt j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((placeCondition_2 _).1 a.2)).trans_lt hx
    exact key _ (hc i)

theorem coeffLeOne_9 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P * Q).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_mul]
  refine sumLeR_5 _ _ 1 zero_le_one fun y _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (hP y.1) (hQ y.2) (norm_nonneg _) zero_le_one

theorem coeffLeOne_6 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P + Q).coeff m‖ ≤ 1 :=
  fun m => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact (normLeMax_26 _ _).trans (max_le (hP m) (hQ m))

theorem coeffLeOne_11 {p : ℕ} [Fact p.Prime] {P Q : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hQ : ∀ m, ‖Q.coeff m‖ ≤ 1) : ∀ m, ‖(P - Q).coeff m‖ ≤ 1 :=
  fun m => by
    rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (normLeMax_26 _ _).trans (max_le (hP m) (by rw [norm_neg]; exact hQ m))

theorem mvPolynomialLeOne_35 {p : ℕ} [Fact p.Prime] {e : PadicAlgCl p} (he : ‖e‖ ≤ 1) :
    ∀ m, ‖(MvPolynomial.C e : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [he]

theorem mvPolynomialLeOne_31 {p : ℕ} [Fact p.Prime] (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := fun m => by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; split_ifs <;> simp

theorem normEqOne_43 {p : ℕ} [Fact p.Prime] {s : PadicAlgCl p} (hs : ‖s‖ < 1) :
    ‖1 - s‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (normLeMax_26 _ _).trans (max_le (by simp) (by rw [norm_neg]; exact hs.le))
  · by_contra h
    have h2 := normLeMax_26 (1 - s) s
    rw [sub_add_cancel, norm_one] at h2
    exact lt_irrefl _ (h2.trans_lt (max_lt (lt_of_not_ge h) hs))

theorem mvPolynomialLtOne {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (q : Fin 3 → PadicAlgCl p) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q P - P.coeff 0‖ < 1 := by
  obtain ⟨S, hS, errInProof_14, -⟩ := coeffStrictBound P q hP fun i => (hq i).le
  have h0 := congrArg MvPolynomial.constantCoeff errInProof_14
  simp only [map_add, map_mul, map_sub, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, Fin.sum_univ_three] at h0
  have e : MvPolynomial.eval q P - P.coeff 0 = q 0 * MvPolynomial.constantCoeff (S 0) +
      q 1 * MvPolynomial.constantCoeff (S 1) + q 2 * MvPolynomial.constantCoeff (S 2) := by
    rw [← MvPolynomial.constantCoeff_eq, h0]; ring
  have t : ∀ i, ‖q i * MvPolynomial.constantCoeff (S i)‖ < 1 := fun i => by
    have := hS i 0
    rw [← MvPolynomial.constantCoeff_eq] at this
    rw [norm_mul]
    nlinarith [norm_nonneg (q i), norm_nonneg (MvPolynomial.constantCoeff (S i)), hq i]
  rw [e]
  exact (normLeMax_26 _ _).trans_lt
    (max_lt ((normLeMax_26 _ _).trans_lt (max_lt (t 0) (t 1))) (t 2))

theorem mvPolynomialLeOne_61 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) : v (MvPolynomial.aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hc a
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hx i)).trans hP

theorem mvPolynomialLtOne_11 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1) (hx : ∀ i, v (x i) ≤ 1)
    (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1) (hq : ∀ i, ‖q i‖ ≤ 1)
    (P : MvPolynomial (Fin 3) (PadicAlgCl p)) (hP : ∀ m, ‖P.coeff m‖ ≤ 1) :
    v (MvPolynomial.aeval x P - algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)) < 1 := by
  obtain ⟨S, -, errInProof_14, -⟩ := coeffStrictBound P q hP hq
  have h := congrArg (MvPolynomial.aeval x) errInProof_14
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three] at h
  rw [h, add_sub_cancel_left]
  have t : ∀ i, v ((x i - algebraMap (PadicAlgCl p) F (q i)) *
      MvPolynomial.aeval x (S i)) < 1 := fun i => by
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_right' (mvPolynomialLeOne_61 v x hc hx _)).trans_lt (hxq i)
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (t 0) (t 1)) (t 2)

theorem mvPolynomialEqOne_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p)
    (hc : ∀ a : PadicAlgCl p, a ≠ 0 → v (algebraMap (PadicAlgCl p) F a) = 1)
    (hx : ∀ i, v (x i) ≤ 1) (hxq : ∀ i, v (x i - algebraMap (PadicAlgCl p) F (q i)) < 1)
    (hq : ∀ i, ‖q i‖ < 1) (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) : v (MvPolynomial.aeval x P) = 1 := by
  have hc' : ∀ a : PadicAlgCl p, v (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hc a ha).le
  have hr := mvPolynomialLtOne_11 v x q hc' hx hxq (fun i => (hq i).le) P hP
  have he := mvPolynomialLtOne P q hP hq
  have hNeInProof : MvPolynomial.eval q P ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, h0] at he; exact lt_irrefl _ he
  have h1 := hc _ hNeInProof
  rw [← sub_add_cancel (MvPolynomial.aeval x P)
    (algebraMap (PadicAlgCl p) F (MvPolynomial.eval q P)),
    Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hr), h1]

theorem eNeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} {η : F}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) {n : F} (hn : n ∈ detLog z c η) {α : PadicAlgCl p} (hα : subalgebraInProof c α)
    (hu : H.u α n < 1) :
    ∃ e : PadicAlgCl p, e ≠ 0 ∧
      algebraMap (PadicAlgCl p) F e * n / (z - algebraMap (PadicAlgCl p) F α) ∈ detLog z c η := by
  classical
  obtain ⟨hcst, hZImpl⟩ := algebraMapIdentity_301 H hα
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hn
  obtain ⟨t, ht, algebraMapInProof_172⟩ := hF.value α hα
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → F, x = ![z, algebraMap (PadicAlgCl p) F c / z, η] :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → PadicAlgCl p, q = ![α, c / α, t] := ⟨_, rfl⟩
  rw [← hx] at hu
  have hx0 : x 0 = z := by rw [hx]; rfl
  have hx1 : x 1 = algebraMap (PadicAlgCl p) F c / z := by rw [hx]; rfl
  have hx2 : x 2 = η := by rw [hx]; rfl
  have hq0Impl : q 0 = α := by rw [hq]; rfl
  have hq1Impl : q 1 = c / α := by rw [hq]; rfl
  have hq2Impl : q 2 = t := by rw [hq]; rfl
  have oneLeExpExp : η = MvPolynomial.aeval x Φ := by rw [hx]; exact hE.root
  have hZne : z - algebraMap (PadicAlgCl p) F α ≠ 0 := fun h =>
    hE.free ⟨Polynomial.X - Polynomial.C α, Polynomial.X_sub_C_ne_zero α, by simpa using h⟩
  have hα0 : c ≠ 0 → α ≠ 0 := fun hc0 h => by
    rcases hα.2 with h' | h'
    · exact hc0 h'
    · rw [h, norm_zero] at h'; exact absurd h' (not_lt.mpr (norm_nonneg c))
  obtain ⟨e, he⟩ : ∃ e : PadicAlgCl p, e = if c = 0 then 1 else α := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]; split_ifs with hc0
    · exact one_ne_zero
    · exact hα0 hc0
  have hLtSuccIffIdentity_2 : ‖e‖ ≤ 1 := by
    rw [he]; split_ifs
    · simp
    · exact hα.1.le
  have hNormEqBy_48 : ‖c / α‖ < 1 := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hα0 hc0))]
      exact hα.2.resolve_left hc0
  have hqnImpl : ∀ i, ‖q i‖ < 1 := by
    intro i; fin_cases i
    · show ‖q 0‖ < 1; rw [hq0Impl]; exact hα.1
    · show ‖q 1‖ < 1; rw [hq1Impl]; exact hNormEqBy_48
    · show ‖q 2‖ < 1; rw [hq2Impl]; exact ht
  have hqleImpl : ∀ i, ‖q i‖ ≤ 1 := fun i => (hqnImpl i).le
  have hw : algebraMap (PadicAlgCl p) F e * (x 1 - algebraMap (PadicAlgCl p) F (q 1)) =
      -x 1 * (z - algebraMap (PadicAlgCl p) F α) := by
    rw [hx1, hq1Impl, he]
    split_ifs with hc0
    · simp [hc0]
    · have ha : algebraMap (PadicAlgCl p) F α ≠ 0 := (octic_map_nonzero _).mpr (hα0 hc0)
      have hz0Impl : z ≠ 0 := fun h => hE.free ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
      rw [map_div₀]
      field_simp
      ring
  have hcle : ∀ a : PadicAlgCl p, H.u α (algebraMap (PadicAlgCl p) F a) ≤ 1 := fun a => by
    by_cases ha : a = 0
    · simp [ha]
    · exact (hcst a ha).le
  have hAlgebraMapEqBy_69 : H.u α (x 1 - algebraMap (PadicAlgCl p) F (q 1)) < 1 := by
    by_cases hc0 : c = 0
    · rw [hx1, hq1Impl]; subst hc0; simp
    · have hα' := hα0 hc0
      have hz1Impl : H.u α z = 1 := by
        have e1 := Valuation.map_add_eq_of_lt_right (H.u α)
          (show H.u α (z - algebraMap (PadicAlgCl p) F α) <
            H.u α (algebraMap (PadicAlgCl p) F α) by rw [hcst α hα']; exact hZImpl)
        rwa [sub_add_cancel, hcst α hα'] at e1
      have hw1 : H.u α (x 1) ≤ 1 := by
        rw [hx1, Valuation.map_div, hcst c hc0, hz1Impl, div_one]
      have h := congrArg (H.u α) hw
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg, hcst e he0, one_mul] at h
      rw [h]
      exact (mul_le_of_le_one_left' hw1).trans_lt hZImpl
  have hxq : ∀ i, H.u α (x i - algebraMap (PadicAlgCl p) F (q i)) < 1 := by
    intro i; fin_cases i
    · show H.u α (x 0 - algebraMap (PadicAlgCl p) F (q 0)) < 1; rw [hx0, hq0Impl]; exact hZImpl
    · exact hAlgebraMapEqBy_69
    · show H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1; rw [hx2, hq2Impl]; exact algebraMapInProof_172
  have hLamIdentity_2 : ∀ i, H.u α (x i) ≤ 1 := fun i => by
    rw [← sub_add_cancel (x i) (algebraMap (PadicAlgCl p) F (q i))]
    exact (Valuation.map_add _ _ _).trans (max_le (hxq i).le (hcle _))
  have hBuImpl := mvPolynomialEqOne_34 (H.u α) x q hcst hLamIdentity_2 hxq hqnImpl B hB hB0
  have hBDistinct : MvPolynomial.aeval x B ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hBuImpl; exact zero_ne_one hBuImpl
  rw [Valuation.map_div, hBuImpl, div_one] at hu
  have hA0Impl : MvPolynomial.eval q A = 0 := by
    by_contra h
    have h2 := Valuation.map_sub_lt _ hu (mvPolynomialLtOne_11 _ x q hcle hLamIdentity_2 hxq hqleImpl A hA)
    rw [sub_sub_cancel, hcst _ h] at h2
    exact lt_irrefl _ h2
  have hMatrixEqBy_3 : MvPolynomial.eval q Φ = t := by
    have h1 := mvPolynomialLtOne_11 _ x q hcle hLamIdentity_2 hxq hqleImpl Φ hE.int
    rw [← oneLeExpExp] at h1
    have h2 : H.u α (x 2 - algebraMap (PadicAlgCl p) F (q 2)) < 1 := hxq 2
    rw [hx2, hq2Impl] at h2
    have h3 := Valuation.map_sub_lt _ h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub] at h3
    by_contra h
    rw [hcst _ (sub_ne_zero.mpr h)] at h3
    exact lt_irrefl _ h3
  obtain ⟨S, hS, hASImpl, -⟩ := coeffStrictBound A q hA hqleImpl
  obtain ⟨T, hT, hGetIdentity, hT0Impl⟩ := coeffStrictBound Φ q hE.int hqleImpl
  have hT2Impl : ‖(T 2).coeff 0‖ < 1 := by
    have h := hT0Impl hqnImpl 2
    rw [← sub_add_cancel ((T 2).coeff 0) (Φ.coeff (Finsupp.single 2 1))]
    exact (normLeMax_26 _ _).trans_lt (max_lt h hE.one)
  have eA := congrArg (MvPolynomial.aeval x) hASImpl
  have hConeEquivFrame := congrArg (MvPolynomial.aeval x) hGetIdentity
  simp only [map_add, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_three, hA0Impl, hMatrixEqBy_3, map_zero, zero_add] at eA hConeEquivFrame
  rw [← oneLeExpExp] at hConeEquivFrame
  rw [hx0, hq0Impl, hx2, hq2Impl] at eA hConeEquivFrame
  have hEncardEqLtOfLeOfLt : ∀ m, ‖(MvPolynomial.C 1 - T 2).coeff m‖ ≤ 1 :=
    coeffLeOne_11 (mvPolynomialLeOne_35 (by simp)) (hT 2)
  have hMvPolynomialIdentity_95 : ‖(MvPolynomial.C 1 - T 2).coeff 0‖ = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ite_eq_left rfl]
    exact normEqOne_43 hT2Impl
  have hUuImpl := mvPolynomialEqOne_34 (H.u α) x q hcst hLamIdentity_2 hxq hqnImpl _ hEncardEqLtOfLeOfLt hMvPolynomialIdentity_95
  have hUne : MvPolynomial.aeval x (MvPolynomial.C 1 - T 2) ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hUuImpl; exact zero_ne_one hUuImpl
  refine ⟨e, he0, (MvPolynomial.C 1 - T 2) *
      (MvPolynomial.C e * S 0 - MvPolynomial.X 1 * S 1) +
      S 2 * (MvPolynomial.C e * T 0 - MvPolynomial.X 1 * T 1),
    B * (MvPolynomial.C 1 - T 2), ?_, coeffLeOne_9 hB hEncardEqLtOfLeOfLt, ?_, ?_⟩
  · exact coeffLeOne_6
      (coeffLeOne_9 hEncardEqLtOfLeOfLt (coeffLeOne_11 (coeffLeOne_9 (mvPolynomialLeOne_35 hLtSuccIffIdentity_2)
        (hS 0)) (coeffLeOne_9 (mvPolynomialLeOne_31 1) (hS 1))))
      (coeffLeOne_9 (hS 2) (coeffLeOne_11 (coeffLeOne_9 (mvPolynomialLeOne_35 hLtSuccIffIdentity_2)
        (hT 0)) (coeffLeOne_9 (mvPolynomialLeOne_31 1) (hT 1))))
  · have h : (B * (MvPolynomial.C 1 - T 2)).coeff 0 =
        B.coeff 0 * (MvPolynomial.C 1 - T 2).coeff 0 :=
      map_mul MvPolynomial.constantCoeff B _
    rw [h, norm_mul, hB0, hMvPolynomialIdentity_95, one_mul]
  · rw [← hx]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X] at hUne ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (mul_ne_zero hBDistinct hZne) (mul_ne_zero hBDistinct hUne)]
    linear_combination (MvPolynomial.aeval x B) *
      (algebraMap (PadicAlgCl p) F e * (1 - MvPolynomial.aeval x (T 2)) * eA +
        (1 - MvPolynomial.aeval x (T 2)) * MvPolynomial.aeval x (S 1) * hw +
        algebraMap (PadicAlgCl p) F e * MvPolynomial.aeval x (S 2) * hConeEquivFrame +
        MvPolynomial.aeval x (S 2) * MvPolynomial.aeval x (T 1) * hw)

theorem dMemPow {R : Type} [CommRing R] (I : Ideal R) {Q d y : R} (hQ : Q ∈ I)
    (N : ℕ) (hy : y ∈ I ^ N) (h : (1 - Q) * d = y) : d ∈ I ^ N := by
  have key : ∀ k, k ≤ N → d ∈ I ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd : d = y + Q * d := by rw [← h]; ring
      rw [hd]
      refine Ideal.add_mem _ (Ideal.pow_le_pow_right hk hy) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hQ (ih (by omega))
  exact key N le_rfl

theorem mulMemIdeal_7 {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (c x : R) (h : ∀ N : ℕ, x ∈ Ideal.span {c} ⊔ I ^ N) :
    ∃ r ∈ I, (1 - r) * x ∈ Ideal.span {c} := by
  set J := Ideal.span {c}
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule R (R ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h i)
    have hx : (Ideal.Quotient.mk J x : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, Algebra.smul_def,
        mul_one, Ideal.Quotient.algebraMap_eq]
    rw [hx]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I _).mp hmem
  refine ⟨r, r.2, ?_⟩
  have h2 : Ideal.Quotient.mk J ((r : R) * x) = Ideal.Quotient.mk J x := by
    rw [map_mul]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hr
    exact hr
  have h3 := Ideal.Quotient.eq.mp h2
  have e : (1 - (r : R)) * x = -((r : R) * x - x) := by ring
  rw [e]
  exact J.neg_mem h3

namespace NAddBotIsPrincipalTheory

def subringPadicAlgCl_2 {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Subring (PadicAlgCl p) := {
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact (mul_le_mul ha.2 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  one_mem' := ⟨L.one_mem, by simp⟩, add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨L.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨L.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩ }

theorem finrankEqPow_2 {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : PadicAlgCl p} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have hn : (minpoly ℚ_[p] x).natDegree ≤ finrank ℚ_[p] L := by
    have h := minpoly.natDegree_le (A := ℚ_[p]) (⟨x, hx⟩ : L)
    rwa [IntermediateField.minpoly_eq] at h
  have hpos : 0 < (minpoly ℚ_[p] x).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint h0
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hn
  have hpowImpl : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hpos.ne']
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, hpowImpl, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul]

theorem xEqMul_6 {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    {x y : PadicAlgCl p} (hx : x ∈ subringPadicAlgCl_2 L) (hy : y ∈ subringPadicAlgCl_2 L)
    (h0 : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : ∃ w ∈ subringPadicAlgCl_2 L, x = y * w := by
  refine ⟨x * y⁻¹, ⟨L.mul_mem hx.1 (L.inv_mem hy.1), ?_⟩, by field_simp⟩
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hxy (norm_nonneg _)

theorem isPrincipalIdealRingInProof {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    IsPrincipalIdealRing (subringPadicAlgCl_2 L) := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_isPrincipal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hN : (finrank ℚ_[p] L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hneg : ∀ (x : subringPadicAlgCl_2 L) (m : ℤ),
      ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ m → m ≤ 0 := by
    intro x m hm
    have h1 : (p : ℝ) ^ m ≤ 1 := hm ▸ pow_le_one₀ (norm_nonneg _) x.2.2
    by_contra h
    exact absurd h1 (not_le.mpr (one_lt_zpow₀ hp1 (lt_of_not_ge h)))
  have hex : ∃ k : ℕ, ∃ y ∈ I, y ≠ 0 ∧
      ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-(k : ℤ)) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨m, hm⟩ := finrankEqPow_2 L y.2.1 (fun h => hy0 (Subtype.ext h))
    have hle := hneg y m hm
    exact ⟨(-m).toNat, y, hy, hy0, by rw [hm]; congr 1; omega⟩
  obtain ⟨y, hy, hy0, hyk⟩ := Nat.find_spec hex
  refine ⟨y, le_antisymm ?_ ?_⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    obtain ⟨m, hm⟩ := finrankEqPow_2 L x.2.1 (fun h => hx0 (Subtype.ext h))
    have hle := hneg x m hm
    have hminImpl := Nat.find_min' hex (m := (-m).toNat) ⟨x, hx, hx0, by rw [hm]; congr 1; omega⟩
    have hxy : ‖(x : PadicAlgCl p)‖ ≤ ‖(y : PadicAlgCl p)‖ := by
      have h2 : ‖(x : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial ≤
          ‖(y : PadicAlgCl p)‖ ^ (finrank ℚ_[p] L).factorial := by
        rw [hm, hyk]; exact zpow_le_zpow_right₀ hp1.le (by omega)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hN).mp h2
    obtain ⟨w, hw, hxw⟩ := xEqMul_6 L x.2 y.2
      (fun h => hy0 (Subtype.ext h)) hxy
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨w, hw⟩, Subtype.ext (by simp [hxw, mul_comm])⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy

theorem xEqMul_4 {p : ℕ} [Fact p.Prime] (S : Finset (PadicAlgCl p)) :
    ∃ O : Subring (PadicAlgCl p), IsNoetherianRing O ∧ (∀ s ∈ S, ‖s‖ ≤ 1 → s ∈ O) ∧
      (∀ x ∈ O, ‖x‖ ≤ 1) ∧ ∀ x ∈ O, ∀ y ∈ O, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ w ∈ O, x = y * w := by
  classical
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := isPrincipalIdealRingInProof (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p)))
  refine ⟨subringPadicAlgCl_2 (IntermediateField.adjoin ℚ_[p] (S : Set (PadicAlgCl p))),
    inferInstance, fun s hs h1 => ⟨IntermediateField.subset_adjoin _ _ hs, h1⟩,
    fun x hx => hx.2, fun x hx y hy h0 hxy => xEqMul_6 _ hx hy h0 hxy⟩

theorem prodLtOne_7 {A Γ₀ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) {ι : Type*} (s : Finset ι) (a b : ι → A) (ha : ∀ i, v (a i) ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) < 1) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : v (∏ i ∈ s, b i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one fun i _ => hb i
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha j)) ih
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hB) (hab j)

theorem mvPolynomialLtOne_13 {A Γ₀ R : Type*} [CommRing A]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing R] (v : Valuation A Γ₀) (f : R →+* A)
    (P : MvPolynomial (Fin 3) R) (hP : ∀ m, v (f (P.coeff m)) ≤ 1) (x y : Fin 3 → A)
    (hx : ∀ i, v (x i) ≤ 1) (hy : ∀ i, v (y i) ≤ 1) (hxy : ∀ i, v (x i - y i) < 1) :
    v (MvPolynomial.eval₂ f x P - MvPolynomial.eval₂ f y P) < 1 := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt v one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hP d)) ?_
  refine prodLtOne_7 v Finset.univ (fun i => x i ^ d i) (fun i => y i ^ d i)
    (fun i => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i => by rw [map_pow]; exact pow_le_one' (hy i) _) fun i => ?_
  show v (x i ^ d i - y i ^ d i) < 1
  induction d i with
  | zero => simp
  | succ n ih =>
    have e : x i ^ (n + 1) - y i ^ (n + 1) = x i ^ n * (x i - y i) + (x i ^ n - y i ^ n) * y i :=
      by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' (hx i) _)) (hxy i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hy i)) ih

theorem padicAlgClLeOne_2 {p : ℕ} [Fact p.Prime] (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (normLeMax_26 _ _).trans (max_le ih (by simp))

theorem mvPolynomialLtOne_23 {p : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hP : ∀ m, ‖P.coeff m‖ ≤ 1) (h0 : ‖P.coeff 0‖ < 1) (x : Fin 3 → PadicAlgCl p)
    (hx : ∀ i, ‖x i‖ < 1) : ‖MvPolynomial.eval x P‖ < 1 := by
  classical
  rw [MvPolynomial.eval_eq']
  have term : ∀ d, ‖P.coeff d * ∏ i, x i ^ d i‖ < 1 := by
    intro d
    rw [norm_mul, norm_prod]
    by_cases hd : d = 0
    · subst hd; simpa using h0
    · obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
        by_contra h; exact hd (Finsupp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      have hprodImpl : ∏ i, ‖x i ^ d i‖ < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : ‖x j ^ d j‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (hx j) hj
        have h2 : ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i).le
        calc ‖x j ^ d j‖ * ∏ i ∈ Finset.univ.erase j, ‖x i ^ d i‖ ≤ ‖x j ^ d j‖ * 1 :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact h1
      calc ‖P.coeff d‖ * ∏ i, ‖x i ^ d i‖ ≤ 1 * ∏ i, ‖x i ^ d i‖ :=
            mul_le_mul_of_nonneg_right (hP d) (Finset.prod_nonneg fun i _ => norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hprodImpl
  by_cases hs : P.support = ∅
  · rw [hs]; simp
  · have hNeInProof : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    set C := P.support.sup' hNeInProof fun d => ‖P.coeff d * ∏ i, x i ^ d i‖ with hC
    have hcomapImpl : C < 1 := (Finset.sup'_lt_iff hNeInProof).mpr fun d _ => term d
    have hC0Impl : 0 ≤ C := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hNeInProof.choose_spec)
    exact lt_of_le_of_lt (sumLeR_5 _ _ C hC0Impl fun d hd =>
      Finset.le_sup' (fun d => ‖P.coeff d * ∏ i, x i ^ d i‖) hd) hcomapImpl
end NAddBotIsPrincipalTheory
end freeInvDiv
end singleIdentityFderiv
end Arithmetic.PadicValuationGraphs
end
end
