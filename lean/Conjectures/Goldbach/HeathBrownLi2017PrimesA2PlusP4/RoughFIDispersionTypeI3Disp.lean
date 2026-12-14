import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Bilin

/-!
# Type I Dispersion Closure (Dispersion Engine): Main-Term Comparison and L² Cancellation

Provides the two core dispersion theorems for a dyadic block `M ∈ [X^(25/100), X^(46/100)]`:
1. `abs_sum_canonicalPairMainTerm_sub_dispMainTerm_le`: bounds
   `|(∑_{w₁,w₂,det≠0} canonicalPairMainTerm) - dispMainTerm|` by `C * M * X^(1/2) / (log X)^10`
   from the fixed-`z` Jacobi cancellation bound at `(X, M)`.
2. `disp_L2_sum_le`: single-`M` L² dispersion norm bound
   `∑_{z ∈ zBox X M} ((∑_{w ∈ P_M} gaussPosWeight) - dispModelE)^2 ≤ C_diag * X^(1/1000) * boxRoughMainTerm + C_off * M * X^(1/2) / (log X)^10`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 2: Main-Term Comparison (`canonicalPairMainTerm` vs `dispMainTerm`) -/

section MainTermComparison

/-- Pointwise fixed-`z` Jacobi cancellation bound predicate for a single `(X, M)`. -/
def FixedZJacobiAt (X z₀ H G₀ M T_τ : ℕ) : Prop :=
  ∀ z : ℝ × ℝ, z.1 ≠ 0 ∨ z.2 ≠ 0 →
    |∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs
        let q_odd := q / 2 ^ (q.factorization 2)
        if q_odd.divisors.card ≤ T_τ then
          boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z * dispC8 w₁ w₂ *
          (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
          (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
        else 0| ≤
      (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10)

/-- Upper bound `pairInteriorSum X z₀ H w₁ w₂ <= (boxP2 X)^2`. -/
private lemma pairInteriorSum_le_boxP2_sq {X z₀ H : ℕ} (hX : 100000 ≤ X) (hH : 1 ≤ H)
    (w₁ w₂ : GaussianInt) :
    pairInteriorSum X z₀ H w₁ w₂ ≤ (boxP2 X : ℝ) ^ 2 := by
  unfold pairInteriorSum
  have h1 : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        if isInteriorBox X z₀ H w₁ w₂ j₁ j₂ then
          ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)
        else 0) ≤
      ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ) := by
    refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
    split_ifs
    · exact le_refl _
    · positivity
  have h2 : (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ((subRoughs X z₀ H j₁).card : ℝ) * ((subRoughs X z₀ H j₂).card : ℝ)) =
      ((boxRoughs X z₀).card : ℝ) ^ 2 := by
    have hsum : (∑ j ∈ Finset.range H, ((subRoughs X z₀ H j).card : ℝ)) = ((boxRoughs X z₀).card : ℝ) := by
      rw [← Nat.cast_sum, sum_card_subRoughs_eq hX hH]
    rw [← hsum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => by rw [Finset.mul_sum]
  have hR_le : ((boxRoughs X z₀).card : ℝ) ≤ (boxP2 X : ℝ) := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := fun b hb => by
      have hbI := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1
      exact Finset.mem_Icc.mpr ⟨by have := (box_params_ge hX).1; omega, hbI.2⟩
    have hc := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
    exact_mod_cast hc
  exact h1.trans (h2 ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)

/-- Integrating the fixed-`z` Jacobi cancellation bound over `ℝ × ℝ` via compact support on `[-R, R]^2`. -/
private lemma abs_sum_intJ_pair_le
    {X z₀ H G₀ M T_τ : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hJac : FixedZJacobiAt X z₀ H G₀ M T_τ) :
    |∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs
        let q_odd := q / 2 ^ (q.factorization 2)
        if q_odd.divisors.card ≤ T_τ then
          dispC8 w₁ w₂ *
            (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
            (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
            (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
        else 0| ≤
      4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) := by
  set Pset := primaryPrimitiveSet M
  let F : GaussianInt → GaussianInt → ℝ × ℝ → ℝ := fun w₁ w₂ z =>
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    if q_odd.divisors.card ≤ T_τ then
      boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
    else 0
  have hint_F : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      Integrable (F w₁ w₂) volume := by
    intro w₁ _ w₂ hw₂
    have hdet := (Finset.mem_filter.mp hw₂).2
    dsimp only [F]
    set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
    by_cases htau : q_odd.divisors.card ≤ T_τ
    · simp_rw [ite_eq_left htau]
      exact (((boxDensityF_mul_integrable (X := X) (z₀ := z₀) (H := H) hdet).mul_const _).mul_const _).mul_const _
    · simp_rw [ite_eq_right htau]; exact integrable_zero _ _ _
  have hpull' : (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs
        let q_odd := q / 2 ^ (q.factorization 2)
        if q_odd.divisors.card ≤ T_τ then
          dispC8 w₁ w₂ *
            (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
            (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
            (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
        else 0) =
      ∫ z : ℝ × ℝ, ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z := by
    have h1 : ∀ w₁ ∈ Pset,
        (∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
              (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
          else 0) =
        ∫ z : ℝ × ℝ, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z := by
      intro w₁ hw₁
      have h2 : ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (let q := (detIm w₁ w₂).natAbs
           let q_odd := q / 2 ^ (q.factorization 2)
           if q_odd.divisors.card ≤ T_τ then
             dispC8 w₁ w₂ *
               (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
               (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
               (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
           else 0) = ∫ z : ℝ × ℝ, F w₁ w₂ z := by
        intro w₂ _; dsimp only [F]
        set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
        by_cases htau : q_odd.divisors.card ≤ T_τ
        · simp_rw [ite_eq_left htau]; rw [integral_mul_const, integral_mul_const, integral_mul_const]; ring
        · simp_rw [ite_eq_right htau, integral_zero]
      rw [Finset.sum_congr rfl h2, ← integral_finsetSum _ (fun w₂ hw₂ => hint_F w₁ hw₁ w₂ hw₂)]
    rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ (fun w₁ hw₁ => integrable_finsetSum _ (fun w₂ hw₂ => hint_F w₁ hw₁ w₂ hw₂))]
  rw [hpull']
  set R : ℝ := Real.sqrt ((X : ℝ) / (M : ℝ))
  set Sq : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  set B : ℝ := (M : ℝ) ^ 2 / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10)
  have hpt_bd : ∀ z : ℝ × ℝ,
      |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z| ≤
      Sq.indicator (fun _ => B) z := by
    intro z
    by_cases hz_in : z ∈ Sq
    · rw [Set.indicator_of_mem hz_in]
      by_cases hz0 : z.1 ≠ 0 ∨ z.2 ≠ 0
      · exact hJac z hz0
      · have hz_eq : z = (0, 0) := by push Not at hz0; exact Prod.ext hz0.1 hz0.2
        have hzero : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z = 0 := by
          intro w₁ hw₁ w₂ _
          have h0 : boxDensityF X z₀ H w₁ z = 0 := by
            by_contra hne
            have hs := (boxDensityF_support_zBox hX hH hM hw₁ hne).1
            rw [hz_eq] at hs; norm_num at hs
          dsimp only [F]; split_ifs <;> simp [h0]
        rw [Finset.sum_eq_zero fun w₁ hw₁ => Finset.sum_eq_zero fun w₂ hw₂ => hzero w₁ hw₁ w₂ hw₂, abs_zero]
        dsimp only [B]; positivity
    · rw [Set.indicator_of_notMem hz_in]
      have hzero : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z = 0 := by
        intro w₁ hw₁ w₂ _
        have h0 : boxDensityF X z₀ H w₁ z = 0 := by
          by_contra hne
          have hs := (boxDensityF_support_zBox hX hH hM hw₁ hne).2
          apply hz_in
          have hz1 : |z.1| ≤ R := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          have hz2 : |z.2| ≤ R := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
          exact ⟨abs_le.mp hz1, abs_le.mp hz2⟩
        dsimp only [F]; split_ifs <;> simp [h0]
      rw [Finset.sum_eq_zero fun w₁ hw₁ => Finset.sum_eq_zero fun w₂ hw₂ => hzero w₁ hw₁ w₂ hw₂, abs_zero]
  have hint_sum : Integrable (fun z : ℝ × ℝ => ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z) volume :=
    integrable_finsetSum _ fun w₁ hw₁ => integrable_finsetSum _ fun w₂ hw₂ => hint_F w₁ hw₁ w₂ hw₂
  have hint_Sq : Integrable (Sq.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hvol_Sq : (volume Sq).toReal = 4 * ((X : ℝ) / (M : ℝ)) := by
    dsimp only [Sq]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by dsimp only [R]; linarith [Real.sqrt_nonneg ((X : ℝ) / (M : ℝ))])]
    have hsq : (R - -R) * (R - -R) = 4 * R ^ 2 := by ring
    rw [hsq, Real.sq_sqrt (by positivity)]
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  calc |∫ z : ℝ × ℝ, ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z|
      ≤ ∫ z : ℝ × ℝ, |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F w₁ w₂ z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ × ℝ, Sq.indicator (fun _ => B) z :=
        integral_mono hint_sum.abs hint_Sq hpt_bd
    _ = (volume Sq).toReal * B := by
        rw [integral_indicator_const _ (measurableSet_Icc.prod measurableSet_Icc), smul_eq_mul]; rfl
    _ = 4 * ((X : ℝ) / (M : ℝ)) * B := by rw [hvol_Sq]
    _ = 4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) := by
        dsimp only [B]; field_simp [hM_ne]

/-- Bounding the sum of `mainJ_pair - intJ_pair` via `boxDensityF_integral_sub_pairInteriorSum_le_pure`. -/
private lemma abs_sum_mainJ_sub_intJ_le
    {X z₀ H G₀ M T_τ : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1)) (hM : 1 ≤ M) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        ((let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
              (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))
          else 0) -
         (let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          if q_odd.divisors.card ≤ T_τ then
            dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
              (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
          else 0))| ≤
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Pset := primaryPrimitiveSet M
  let f : ℕ → ℝ := fun q => ((q.divisors.card : ℝ) ^ 2) / (q : ℝ)
  have hf_nn : ∀ q, 0 ≤ f q := fun q => by dsimp only [f]; positivity
  have hpt : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      |((let q := (detIm w₁ w₂).natAbs
         let q_odd := q / 2 ^ (q.factorization 2)
         if q_odd.divisors.card ≤ T_τ then
           dispC8 w₁ w₂ *
             (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
             (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
             (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))
         else 0) -
        (let q := (detIm w₁ w₂).natAbs
         let q_odd := q / 2 ^ (q.factorization 2)
         if q_odd.divisors.card ≤ T_τ then
           dispC8 w₁ w₂ *
             (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
             (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
             (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
         else 0))| ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * f (detIm w₁ w₂).natAbs := by
    intro w₁ hw₁ w₂ hw₂
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂P, hdet⟩
    dsimp only
    set q := (detIm w₁ w₂).natAbs
    set q_odd := q / 2 ^ (q.factorization 2)
    by_cases htau : q_odd.divisors.card ≤ T_τ
    · rw [ite_eq_left htau, ite_eq_left htau]
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hqodd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
      have hqodd_dvd : q_odd ∣ q := Nat.ordCompl_dvd q 2
      have htau_le : (q_odd.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hqodd_dvd)
      have hc8_le : dispC8 w₁ w₂ ≤ 4 :=
        dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1 (mem_primaryPrimitiveSet_iff.mp hw₂P).2.2.1
      have hc8_nn : 0 ≤ dispC8 w₁ w₂ := dispC8_nonneg w₁ w₂
      have hg_le : (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) ≤
          (q.divisors.card : ℝ) := by
        have h1 : (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) ≤
            ∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun g hg => by simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.1⟩) (fun _ _ _ => by positivity)
        have h2 : (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) =
            (q_odd : ℝ) / (Nat.totient q_odd : ℝ) := by
          have h3 := div_totient_eq_inv_mul_sum_sqf hqodd_pos
          have hne : (q_odd : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_odd ≠ 0)
          field_simp [hne] at h3 ⊢; linarith
        have h3 : (q_odd : ℝ) / (Nat.totient q_odd : ℝ) ≤ (q_odd.divisors.card : ℝ) := by
          rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hqodd_pos)]
          have := self_le_totient_mul_divisors hqodd_pos
          exact_mod_cast (by linarith [mul_comm (Nat.totient q_odd) q_odd.divisors.card] :
            q_odd ≤ q_odd.divisors.card * Nat.totient q_odd)
        exact h1.trans (h2 ▸ h3.trans htau_le)
      have hjac_le : |∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤ (q.divisors.card : ℝ) := by
        calc _ ≤ ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
              rcases jacobiSym.trichotomy (canonicalLam2 w₁ w₂ : ℤ) d with h | h | h <;> simp [h]
          _ = ((q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d)).card : ℝ) := by simp
          _ ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ ≤ (q.divisors.card : ℝ) := htau_le
      have hint_diff : |pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) -
            ∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z| ≤
          (16 * (H : ℝ) * (W : ℝ) ^ 2) / (q : ℝ) := by
        rw [abs_sub_comm]
        exact boxDensityF_integral_sub_pairInteriorSum_le_pure hX hH hH4 hdet
      have hg_nn : 0 ≤ ∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc8_nn, abs_of_nonneg hg_nn]
      calc dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              |∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| *
              |pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ) -
                ∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z|
          ≤ 4 * (q.divisors.card : ℝ) * (q.divisors.card : ℝ) * ((16 * (H : ℝ) * (W : ℝ) ^ 2) / (q : ℝ)) := by gcongr
        _ = (64 * (H : ℝ) * (W : ℝ) ^ 2) * f q := by dsimp only [f]; ring
    · rw [ite_eq_right htau, ite_eq_right htau, sub_self, abs_zero]; positivity
  have hsum_f := sum_pairs_of_detIm_le hM f hf_nn
  have hdiv2 := sum_divisors_pow_div_le 2 (2 * M) (by omega)
  calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          |((let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
             if q_odd.divisors.card ≤ T_τ then
               dispC8 w₁ w₂ * (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
                 (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
                 (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ)) else 0) -
            (let q := (detIm w₁ w₂).natAbs; let q_odd := q / 2 ^ (q.factorization 2)
             if q_odd.divisors.card ≤ T_τ then
               dispC8 w₁ w₂ * (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
                 (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
                 (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z) else 0))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          (64 * (H : ℝ) * (W : ℝ) ^ 2) * f (detIm w₁ w₂).natAbs :=
        Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpt w₁ hw₁ w₂ hw₂
    _ = (64 * (H : ℝ) * (W : ℝ) ^ 2) *
          ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), f (detIm w₁ w₂).natAbs := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (180 * (M : ℝ) * ∑ q ∈ Finset.Icc 1 (2 * M), f q) :=
        mul_le_mul_of_nonneg_left hsum_f (by positivity)
    _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ (2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv2 (by positivity)) (by positivity)
    _ = 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 := by norm_num; ring

/-- Comparing `∑ canonicalPairMainTerm` with `dispMainTerm` at a single `(X, M)` given `FixedZJacobiAt`. -/
theorem abs_sum_canonicalPairMainTerm_sub_dispMainTerm_le
    {X z₀ H G₀ M T_τ : ℕ} {C_g : ℝ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (_hG₀ : 1 ≤ G₀) (hT : 1 ≤ T_τ)
    (hCg : (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          let q := (detIm w₁ w₂).natAbs
          let q_odd := q / 2 ^ (q.factorization 2)
          (1 / (q : ℝ)) *
            (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
            ((Nat.divisors q_odd).card : ℝ)) ≤
      C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5)))
    (hJac : FixedZJacobiAt X z₀ H G₀ M T_τ) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    |(∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          canonicalPairMainTerm X z₀ H w₁ w₂) - dispMainTerm X z₀ H M G₀| ≤
      4 * (boxP2 X : ℝ) ^ 2 *
        (C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) +
      4 * (boxP2 X : ℝ) ^ 2 *
        (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ)) +
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 +
      4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set Pset := primaryPrimitiveSet M
  -- For each off-diagonal pair `(w₁, w₂)`, define the 3 pieces of `canonicalPairMainTerm - dispMainTerm_term`
  let tailG : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    (dispC8 w₁ w₂ / (q : ℝ)) *
      (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
      (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
      pairInteriorSum X z₀ H w₁ w₂
  let tailT : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    if T_τ < q_odd.divisors.card then
      (dispC8 w₁ w₂ / (q : ℝ)) *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
        pairInteriorSum X z₀ H w₁ w₂
    else 0
  let mainJ_pair : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    if q_odd.divisors.card ≤ T_τ then
      dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
        (pairInteriorSum X z₀ H w₁ w₂ / (q : ℝ))
    else 0
  let intJ_pair : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    if q_odd.divisors.card ≤ T_τ then
      dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
        (∫ z : ℝ × ℝ, boxDensityF X z₀ H w₁ z * boxDensityF X z₀ H w₂ z)
    else 0
  -- Exact algebraic decomposition per off-diagonal pair
  have hdecomp :
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), canonicalPairMainTerm X z₀ H w₁ w₂) -
        dispMainTerm X z₀ H M G₀ =
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailG w₁ w₂) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailT w₁ w₂) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), (mainJ_pair w₁ w₂ - intJ_pair w₁ w₂)) +
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), intJ_pair w₁ w₂) := by
    unfold dispMainTerm
    change (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), canonicalPairMainTerm X z₀ H w₁ w₂) -
      (∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), _) = _
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂P, hdet⟩
    have hfac := sqRoots_two_mul_div_totient_eq hw₁ hw₂P hdet
    dsimp only at hfac
    set q := (detIm w₁ w₂).natAbs
    set q_odd := q / 2 ^ (q.factorization 2)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
    have hqodd_pos : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
    have hqodd_odd : Odd q_odd := by
      have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      rw [Nat.odd_iff]; omega
    have hcan_eq : canonicalPairMainTerm X z₀ H w₁ w₂ =
        (dispC8 w₁ w₂ / (q : ℝ)) *
          (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
          (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) *
          pairInteriorSum X z₀ H w₁ w₂ := by
      unfold canonicalPairMainTerm pairMainTerm pairInteriorSum dispC8
      rw [hfac]
    have hg_set_eq : (oddSqfUpTo G₀).filter (fun g => g ∣ q_odd) =
        q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀) := by
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors, mem_oddSqfUpTo_iff]
      constructor
      · rintro ⟨⟨hg1, hgG, _, hgsqf⟩, hgd⟩; exact ⟨⟨hgd, by omega⟩, hgsqf, hgG⟩
      · rintro ⟨⟨hgd, _⟩, hgsqf, hgG⟩
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgd hqodd_pos
        have hg_odd : Odd g := by rcases hgd with ⟨r, hr⟩; rw [hr] at hqodd_odd; exact (Nat.odd_mul.mp hqodd_odd).1
        exact ⟨⟨hg1, hgG, hg_odd, hgsqf⟩, hgd⟩
    have hg_split : (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) =
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) +
        (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (q_odd.divisors.filter Squarefree) (fun g => g ≤ G₀)
        (fun g => (1 : ℝ) / (Nat.totient g : ℝ))).symm
      rw [h1]; congr 1
      · refine Finset.sum_congr (by ext g; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl
      · refine Finset.sum_congr (by ext g; simp only [Finset.mem_filter, not_le]) fun _ _ => rfl
    have hd_split : (∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
        1 + ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ) := by
      have h1mem : 1 ∈ q_odd.divisors.filter Squarefree :=
        Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), squarefree_one⟩
      have hsub : q_odd.divisors.filter Squarefree =
          insert 1 (q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d)) := by
        ext d; simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hdvd, hne⟩, hsqf⟩
          by_cases hd1 : d = 1
          · exact Or.inl hd1
          · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hqodd_pos
            exact Or.inr ⟨⟨hdvd, hne⟩, hsqf, by omega⟩
        · rintro (rfl | ⟨h1, h2, _⟩)
          · exact ⟨⟨one_dvd _, by omega⟩, squarefree_one⟩
          · exact ⟨h1, h2⟩
      have hnot : 1 ∉ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d) := by
        simp only [Finset.mem_filter]; omega
      rw [hsub, Finset.sum_insert hnot, jacobiSym.one_right, Int.cast_one]
    rw [hcan_eq, hg_set_eq, hg_split]
    dsimp only [tailG, tailT, mainJ_pair, intJ_pair]
    by_cases htau : q_odd.divisors.card ≤ T_τ
    · have hnot : ¬ T_τ < q_odd.divisors.card := by omega
      rw [ite_eq_right hnot, ite_eq_left htau, hd_split]; ring
    · have hlt : T_τ < q_odd.divisors.card := by omega
      rw [ite_eq_left hlt, ite_eq_right htau, hd_split]; ring
  -- Bound each of the 4 sums
  have h1_bd : |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailG w₁ w₂| ≤
      4 * (boxP2 X : ℝ) ^ 2 *
        (C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) := by
    have hpt : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        |tailG w₁ w₂| ≤ 4 * (boxP2 X : ℝ) ^ 2 *
          ((1 / ((detIm w₁ w₂).natAbs : ℝ)) *
            (∑ g ∈ (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.filter Squarefree).filter
              (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
            ((((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors).card : ℝ)) := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂P, _⟩
      dsimp only [tailG]
      set q := (detIm w₁ w₂).natAbs
      set q_odd := q / 2 ^ (q.factorization 2)
      have hc8_le : dispC8 w₁ w₂ ≤ 4 :=
        dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1 (mem_primaryPrimitiveSet_iff.mp hw₂P).2.2.1
      have hc8_nn : 0 ≤ dispC8 w₁ w₂ := dispC8_nonneg w₁ w₂
      have hjac_le : |∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤
          (q_odd.divisors.card : ℝ) := by
        calc _ ≤ ∑ d ∈ q_odd.divisors.filter Squarefree, |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
              rcases jacobiSym.trichotomy (canonicalLam2 w₁ w₂ : ℤ) d with h | h | h <;> simp [h]
          _ = ((q_odd.divisors.filter Squarefree).card : ℝ) := by simp
          _ ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hpi_nn : 0 ≤ pairInteriorSum X z₀ H w₁ w₂ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hpi_le := pairInteriorSum_le_boxP2_sq (z₀ := z₀) hX hH w₁ w₂
      have hg_nn : 0 ≤ ∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hc8_nn (Nat.cast_nonneg _)),
        abs_of_nonneg hg_nn, abs_of_nonneg hpi_nn]
      calc (dispC8 w₁ w₂ / (q : ℝ)) *
              (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
              |∑ d ∈ q_odd.divisors.filter Squarefree, (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| *
              pairInteriorSum X z₀ H w₁ w₂
          ≤ (4 / (q : ℝ)) *
              (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (q_odd.divisors.card : ℝ) * (boxP2 X : ℝ) ^ 2 := by gcongr
        _ = 4 * (boxP2 X : ℝ) ^ 2 *
              ((1 / (q : ℝ)) *
                (∑ g ∈ (q_odd.divisors.filter Squarefree).filter (fun g => G₀ < g), (1 : ℝ) / (Nat.totient g : ℝ)) *
                (q_odd.divisors.card : ℝ)) := by ring
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), |tailG w₁ w₂| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), 4 * (boxP2 X : ℝ) ^ 2 * _ :=
          Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpt w₁ hw₁ w₂ hw₂
      _ = 4 * (boxP2 X : ℝ) ^ 2 * _ := by simp_rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCg (by positivity)
  have h2_bd : |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailT w₁ w₂| ≤
      4 * (boxP2 X : ℝ) ^ 2 *
        (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ)) := by
    have hpt : ∀ w₁ ∈ Pset, ∀ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        |tailT w₁ w₂| ≤ 4 * (boxP2 X : ℝ) ^ 2 *
          (let q := (detIm w₁ w₂).natAbs
           let q_odd := q / 2 ^ (q.factorization 2)
           if T_τ < q_odd.divisors.card then
             (1 / (q : ℝ)) * (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
               (q_odd.divisors.card : ℝ)
           else 0) := by
      intro w₁ hw₁ w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂P, _⟩
      dsimp only [tailT]
      set q := (detIm w₁ w₂).natAbs
      set q_odd := q / 2 ^ (q.factorization 2)
      by_cases hlt : T_τ < q_odd.divisors.card
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        have hc8_le : dispC8 w₁ w₂ ≤ 4 :=
          dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1 (mem_primaryPrimitiveSet_iff.mp hw₂P).2.2.1
        have hc8_nn : 0 ≤ dispC8 w₁ w₂ := dispC8_nonneg w₁ w₂
        have hg_sub : (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) ≤
            ∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun g hg => by simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.1⟩) (fun _ _ _ => by positivity)
        have hjac_le : |∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
              (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤ (q_odd.divisors.card : ℝ) := by
          calc _ ≤ ∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                  |(jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                rcases jacobiSym.trichotomy (canonicalLam2 w₁ w₂ : ℤ) d with h | h | h <;> simp [h]
            _ = ((q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d)).card : ℝ) := by simp
            _ ≤ (q_odd.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        have hpi_nn : 0 ≤ pairInteriorSum X z₀ H w₁ w₂ :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        have hpi_le := pairInteriorSum_le_boxP2_sq (z₀ := z₀) hX hH w₁ w₂
        have hg_nn : 0 ≤ ∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hc8_nn (Nat.cast_nonneg _)),
          abs_of_nonneg hg_nn, abs_of_nonneg hpi_nn]
        calc _ ≤ (4 / (q : ℝ)) * (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
                (q_odd.divisors.card : ℝ) * (boxP2 X : ℝ) ^ 2 := by gcongr
          _ = 4 * (boxP2 X : ℝ) ^ 2 *
                ((1 / (q : ℝ)) * (∑ g ∈ q_odd.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient g : ℝ)) *
                  (q_odd.divisors.card : ℝ)) := by ring
      · rw [ite_eq_right hlt, ite_eq_right hlt, abs_zero, mul_zero]
    calc _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), |tailT w₁ w₂| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₁ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), 4 * (boxP2 X : ℝ) ^ 2 * _ :=
          Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpt w₁ hw₁ w₂ hw₂
      _ = 4 * (boxP2 X : ℝ) ^ 2 * _ := by simp_rw [← Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pairs_large_tau_tail_le hM hT) (by positivity)
  have h3_bd : |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), (mainJ_pair w₁ w₂ - intJ_pair w₁ w₂)| ≤
      11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 :=
    abs_sum_mainJ_sub_intJ_le hX hH hH4 hM
  -- Bound the integral of the fixed-`z` Jacobi sum over `ℝ × ℝ`
  have h4_bd : |∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), intJ_pair w₁ w₂| ≤
      4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) :=
    abs_sum_intJ_pair_le hX hH hM hJac
  rw [hdecomp]
  set A1 := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailG w₁ w₂
  set A2 := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), tailT w₁ w₂
  set A3 := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), (mainJ_pair w₁ w₂ - intJ_pair w₁ w₂)
  set A4 := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0), intJ_pair w₁ w₂
  have htri : |A1 + A2 + A3 + A4| ≤ |A1| + |A2| + |A3| + |A4| := by
    have t1 := abs_add_le (A1 + A2 + A3) A4
    have t2 := abs_add_le (A1 + A2) A3
    have t3 := abs_add_le A1 A2
    linarith only [t1, t2, t3]
  linarith only [htri, h1_bd, h2_bd, h3_bd, h4_bd]

end MainTermComparison

/-! ## Section 3: Single-`M` L² Dispersion Cancellation -/

section L2Dispersion

/-- Count of `w ∈ primaryPrimitiveSet M` with `w.norm.natAbs ∣ n` is at most `(Nat.divisors n).card^2`. -/
private lemma card_primaryPrimitiveSet_norm_dvd_n_le {M n : ℕ} (hn : 1 ≤ n) :
    ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs ∣ n)).card ≤
      (Nat.divisors n).card ^ 2 := by
  have hmaps : ∀ w ∈ (primaryPrimitiveSet M).filter (fun w => w.norm.natAbs ∣ n),
      w.norm.natAbs ∈ n.divisors := fun w hw =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hw).2, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hper : ∀ m ∈ n.divisors,
      (((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs ∣ n)).filter
        (fun w => w.norm.natAbs = m)).card ≤ (Nat.divisors n).card := by
    intro m hm
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm_dvd hn
    set F := ((primaryPrimitiveSet M).filter (fun w => w.norm.natAbs ∣ n)).filter (fun w => w.norm.natAbs = m)
    by_cases hodd : Odd m
    · have hspec : ∀ w ∈ F, IsPrimary w ∧ IsPrimitive w ∧ w.norm = (m : ℤ) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hw1, heq⟩
        have hpp := mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw1).1
        have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
        exact ⟨hpp.2.2.1, hpp.2.2.2, by rw [← Int.natAbs_of_nonneg hwn_nn, heq]⟩
      exact (card_primaryPrimitive_norm_eq_le_divisors hm1 hodd hspec).trans
        (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hm_dvd))
    · have hemp : F = ∅ := by
        ext w; simp only [F, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hwP, _⟩, heq⟩
        have hpp := mem_primaryPrimitiveSet_iff.mp hwP
        have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
        have hre_odd : ¬ (2 : ℤ) ∣ w.re := by intro hd; have := Int.emod_eq_zero_of_dvd hd; linarith [hpp.2.2.1.1]
        have him_even : (2 : ℤ) ∣ w.im := Int.dvd_of_emod_eq_zero hpp.2.2.1.2.1
        have hnot2 : ¬ (2 : ℤ) ∣ w.norm := by
          rw [gnorm_eq]; intro hd
          have h3 : (2 : ℤ) ∣ w.re * w.re := by
            have : w.re * w.re = w.re ^ 2 + w.im ^ 2 - w.im ^ 2 := by ring
            rw [this]; exact dvd_sub hd (dvd_pow him_even (by norm_num))
          exact hre_odd (Int.prime_two.dvd_or_dvd h3 |>.elim id id)
        have hodd_w : Odd w.norm.natAbs := by
          rw [Nat.odd_iff]; by_contra hev
          exact hnot2 (by rw [← Int.natAbs_of_nonneg hwn_nn]; exact_mod_cast (by omega : 2 ∣ w.norm.natAbs))
        exact hodd (heq ▸ hodd_w)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  calc _ ≤ ∑ _m ∈ n.divisors, (Nat.divisors n).card := Finset.sum_le_sum hper
    _ = (Nat.divisors n).card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]

/-- Exact diagonal + off-diagonal expansion of `∑ z ∈ zBox X M, (∑ w ∈ P_M, gaussPosWeight X z₀ w z)^2`. -/
private lemma sum_gaussPos_sq_eq_diag_add_offdiag (X z₀ M : ℕ) :
    (∑ z ∈ zBox X M, (∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) ^ 2) =
    (∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (gaussPosWeight X z₀ w z) ^ 2) +
    ∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z := by
  set Pset := primaryPrimitiveSet M
  have hexp : (∑ z ∈ zBox X M, (∑ w ∈ Pset, gaussPosWeight X z₀ w z) ^ 2) =
      ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset, ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z := by
    have h1 : ∀ z ∈ zBox X M, (∑ w ∈ Pset, gaussPosWeight X z₀ w z) ^ 2 =
        ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z := fun z _ => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun w₁ _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm
  rw [hexp]
  have hdiag_eq : (∑ z ∈ zBox X M, ∑ w ∈ Pset, (gaussPosWeight X z₀ w z) ^ 2) =
      ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ = 0),
        ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
    have hfilt : Pset.filter (fun w₂ => detIm w₁ w₂ = 0) = {w₁} := by
      ext w₂; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw₂, h0⟩
        have hpp1 := mem_primaryPrimitiveSet_iff.mp hw₁
        have hpp2 := mem_primaryPrimitiveSet_iff.mp hw₂
        exact (eq_of_detIm_eq_zero hpp1.2.2.1 hpp1.2.2.2 hpp2.2.2.1 hpp2.2.2.2 h0).symm
      · rintro rfl; refine ⟨hw₁, ?_⟩; unfold detIm; ring
    rw [hfilt, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hdiag_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not Pset (fun w₂ => detIm w₁ w₂ = 0)
    (fun w₂ => ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z)
  rw [← hsplit]

/-- Numeric absorption of the 4 error terms from `abs_sum_canonicalPairMainTerm_sub_dispMainTerm_le`. -/
private lemma disp_L2_can_err_le
    {X H G₀ M T_τ : ℕ} {C_g : ℝ}
    (hX : 100000 ≤ X) (hM1 : 1 ≤ M) (hCg_pos : 0 < C_g)
    (hlog10B : (10000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hlogCg : 1000 * C_g ≤ Real.log (X : ℝ))
    (hG0_ge_half : (Real.log (X : ℝ)) ^ 25 / 2 ≤ (G₀ : ℝ))
    (hT_ge : (Real.log (X : ℝ) / 4) ^ 20 / 2 ≤ (T_τ : ℝ))
    (hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hP2_sq : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hP1_sq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 64 ≤ (boxP1 X : ℝ) ^ 2)
    (hHW2_le : (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    let T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
    4 * (boxP2 X : ℝ) ^ 2 *
      (C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) +
    4 * (boxP2 X : ℝ) ^ 2 *
      (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ)) +
    11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 +
    4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) ≤ 2000000 * T := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog10B]
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg h1]
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have h3a : 4 * (boxP2 X : ℝ) ^ 2 *
        (C_g * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 / ((G₀ : ℝ) ^ ((3 : ℝ) / 5))) ≤ T := by
    have hG35 : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (G₀ : ℝ) ^ ((3 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (by positivity) hG0_ge_half (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 5)
      have h2 : ((Real.log (X : ℝ)) ^ 25 / 2) ^ ((3 : ℝ) / 5) =
          (Real.log (X : ℝ)) ^ 15 / (2 : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast _ 25,
          ← Real.rpow_mul hlog_pos.le]; norm_num
      have h2le : (2 : ℝ) ^ ((3 : ℝ) / 5) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2le).trans (h2 ▸ h1)
    have hlog2 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog2M_nn hlog2M_le 2
      linarith only [this, show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
    have hfrac : (16 * C_g * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2) ≤
        1 / (Real.log (X : ℝ)) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 : 16 * C_g * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 10 * 2 =
          (32 * C_g) * (Real.log (X : ℝ)) ^ 12 := by ring
      have h15 : (Real.log (X : ℝ)) ^ 15 = (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ 12 := by ring
      have h3ge : 32 * C_g ≤ (Real.log (X : ℝ)) ^ 3 := by
        have h1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 :=
          le_self_pow₀ (by linarith only [hlog10B]) (by norm_num)
        linarith only [h1, hlogCg, hCg_pos]
      nlinarith only [h12, h15, h3ge, pow_nonneg hlog_pos.le 12]
    calc _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) *
              (C_g * (M : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hP2_sq (by norm_num))
              (div_le_div₀ (by positivity) (by gcongr) (by positivity) hG35) (by positivity) (by positivity)
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * ((16 * C_g * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2)) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (Real.log (X : ℝ)) ^ 10) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  have h3b : 4 * (boxP2 X : ℝ) ^ 2 *
        (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 / (T_τ : ℝ)) ≤ T := by
    have hlog8 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 8 ≤ 256 * (Real.log (X : ℝ)) ^ 8 := by
      have := pow_le_pow_left₀ hlog2M_nn hlog2M_le 8
      linarith only [this, show (2 * Real.log (X : ℝ)) ^ 8 = 256 * (Real.log (X : ℝ)) ^ 8 by ring]
    have hfrac : (4 * 180 * 256 * (Real.log (X : ℝ)) ^ 8) / ((Real.log (X : ℝ) / 4) ^ 20 / 2) ≤
        1 / (Real.log (X : ℝ)) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow20 : (Real.log (X : ℝ) / 4) ^ 20 / 2 = (Real.log (X : ℝ)) ^ 20 / (2 * (4 : ℝ) ^ 20) := by
        rw [div_pow, div_div]; ring
      rw [hpow20]
      have h18 : 4 * 180 * 256 * (Real.log (X : ℝ)) ^ 8 * (Real.log (X : ℝ)) ^ 10 =
          184320 * (Real.log (X : ℝ)) ^ 18 := by ring
      have h20 : (Real.log (X : ℝ)) ^ 20 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 18 := by ring
      have h2ge : 184320 * (2 * (4 : ℝ) ^ 20) ≤ (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000000000) hlog10B 2
        linarith only [this, show 184320 * (2 * (4 : ℝ) ^ 20) ≤ (10000000000 : ℝ) ^ 2 by norm_num]
      have hmul := mul_le_mul_of_nonneg_right h2ge (pow_nonneg hlog_pos.le 18)
      rw [one_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (4 : ℝ) ^ 20)]
      linarith only [h18, h20, hmul]
    calc _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) *
              (180 * (M : ℝ) * (256 * (Real.log (X : ℝ)) ^ 8) / ((Real.log (X : ℝ) / 4) ^ 20 / 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hP2_sq (by norm_num))
              (div_le_div₀ (by positivity) (by gcongr) (by positivity) hT_ge) (by positivity) (by positivity)
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) *
            ((4 * 180 * 256 * (Real.log (X : ℝ)) ^ 8) / ((Real.log (X : ℝ) / 4) ^ 20 / 2)) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (Real.log (X : ℝ)) ^ 10) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = T := by dsimp only [T]; ring
  have h3c : 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 ≤
      1500000 * T := by
    have hlog4 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ hlog2M_nn hlog2M_le 4
      linarith only [this, show (2 * Real.log (X : ℝ)) ^ 4 = 16 * (Real.log (X : ℝ)) ^ 4 by ring]
    have hlog_ne : (Real.log (X : ℝ)) ≠ 0 := hlog_pos.ne'
    calc 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4
        = 11520 * (M : ℝ) * ((H : ℝ) * (W : ℝ) ^ 2) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 4 := by ring
      _ ≤ 11520 * (M : ℝ) * (8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) *
            (16 * (Real.log (X : ℝ)) ^ 4) := by gcongr
      _ = 1474560 * T := by dsimp only [T]; field_simp [hlog_ne]; ring
      _ ≤ 1500000 * T := by linarith only [hT_nn]
  have h3d : 4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) ≤ 256 * T := by
    have hX_split : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hden : (X : ℝ) ^ ((1 : ℝ) / 2) / 64 * (Real.log (X : ℝ)) ^ 10 ≤
        (boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 :=
      mul_le_mul_of_nonneg_right hP1_sq_ge (by positivity)
    have hne : (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    calc 4 * (X : ℝ) * (M : ℝ) / ((boxP1 X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10)
        ≤ 4 * (X : ℝ) * (M : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 64 * (Real.log (X : ℝ)) ^ 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 256 * T := by
          dsimp only [T]
          have hlog_ne : Real.log (X : ℝ) ≠ 0 := hlog_pos.ne'
          field_simp [hne, hlog_ne]; nlinarith only [hX_split]
  linarith only [h3a, h3b, h3c, h3d, hT_nn]

/-- Numeric absorption of the 3 error terms from `dispModelE_cross_sum_sub_main_le`. -/
private lemma disp_L2_cross_err_le
    {X H G₀ M : ℕ}
    (hX : 100000 ≤ X) (hM1 : 1 ≤ M) (hG0_1 : 1 ≤ G₀)
    (hM_lo : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hlog10B : (10000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hX01_ge : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25)
    (hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14)
    (hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogG0_le : Real.log (G₀ : ℝ) + 1 ≤ 26 * Real.log (X : ℝ))
    (hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hHW2_le : (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    let T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
    432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) +
    23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
      (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) +
    23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 ≤ 3 * T := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog10B]
  have hlog200_nn : 0 ≤ (Real.log (X : ℝ)) ^ 200 := pow_nonneg hlog_pos.le 200
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg h1]
  have hlogG0_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG0_1
    linarith [Real.log_nonneg h1]
  have hlog_pow_le : ∀ n : ℕ, n ≤ 200 → (Real.log (X : ℝ)) ^ n ≤ (Real.log (X : ℝ)) ^ 200 := fun n hn =>
    pow_le_pow_right₀ (by linarith only [hlog10B]) hn
  have h4a : 432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) ≤ T := by
    have hM_le_X12 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      hM_hi.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    have hKM : (boxK X : ℝ) + (M : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hK_le, hM_le_X12]
    have hG_le_M : 864 * (G₀ : ℝ) * (Real.log (X : ℝ)) ^ 10 ≤ (M : ℝ) := by
      have h35 : (Real.log (X : ℝ)) ^ 35 ≤ (Real.log (X : ℝ)) ^ 200 := hlog_pow_le 35 (by norm_num)
      have hX25 : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      have hmul : (G₀ : ℝ) * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 35 := by
        calc (G₀ : ℝ) * (Real.log (X : ℝ)) ^ 10
            ≤ (Real.log (X : ℝ)) ^ 25 * (Real.log (X : ℝ)) ^ 10 :=
              mul_le_mul_of_nonneg_right hG0_le (by positivity)
          _ = (Real.log (X : ℝ)) ^ 35 := by ring
      linarith only [hmul, h35, hlog200_nn, hX01_ge, hX25, hM_lo]
    dsimp only [T]; rw [le_div_iff₀ (by positivity)]
    calc 432 * (G₀ : ℝ) * ((boxK X : ℝ) + (M : ℝ)) * (Real.log (X : ℝ)) ^ 10
        ≤ 432 * (G₀ : ℝ) * (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (X : ℝ)) ^ 10 := by gcongr
      _ = (864 * (G₀ : ℝ) * (Real.log (X : ℝ)) ^ 10) * (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hG_le_M (by positivity)
  have h4b : 23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) ≤ T := by
    have hsmall : 23040 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14 ≤
        1 / (Real.log (X : ℝ)) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2ge : 23040 * 8 * 2 * 26 ≤ (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000000000) hlog10B 2
        linarith only [this, show (23040 * 8 * 2 * 26 : ℝ) ≤ (10000000000 : ℝ) ^ 2 by norm_num]
      have h12 : 23040 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 10 =
          (23040 * 8 * 2 * 26) * (Real.log (X : ℝ)) ^ 12 := by ring
      have h14 : (Real.log (X : ℝ)) ^ 14 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 12 := by ring
      nlinarith only [h2ge, h12, h14, pow_nonneg hlog_pos.le 12]
    calc 23040 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
            (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1)
        = 23040 * (M : ℝ) * ((H : ℝ) * (W : ℝ) ^ 2) *
            (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by ring
      _ ≤ 23040 * (M : ℝ) * (8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) *
            (2 * Real.log (X : ℝ)) * (26 * Real.log (X : ℝ)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) *
            (23040 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (Real.log (X : ℝ)) ^ 10) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = T := by dsimp only [T]; ring
  have h4c : 23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 ≤ T := by
    have hHG : 23328 * (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 ≤ (X : ℝ) ^ ((4 : ℝ) / 100) := by
      have h74 : (Real.log (X : ℝ)) ^ 74 ≤ (Real.log (X : ℝ)) ^ 200 := hlog_pow_le 74 (by norm_num)
      have hX04 : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((4 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      have hmul : (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 74 := by
        calc (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10
            ≤ (Real.log (X : ℝ)) ^ 14 * ((Real.log (X : ℝ)) ^ 25) ^ 2 * (Real.log (X : ℝ)) ^ 10 := by gcongr
          _ = (Real.log (X : ℝ)) ^ 74 := by ring
      linarith only [hmul, h74, hlog200_nn, hX01_ge, hX04]
    have hm : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((4 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    dsimp only [T]; rw [le_div_iff₀ (by positivity)]
    calc 23328 * (M : ℝ) ^ 2 * (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10
        = (M : ℝ) * ((M : ℝ) * (23328 * (H : ℝ) * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10)) := by ring
      _ ≤ (M : ℝ) * ((X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((4 : ℝ) / 100)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hm]
  linarith only [h4a, h4b, h4c]

/-- Numeric absorption of the 3 error terms from `dispModelE_sq_sum_sub_main_le`. -/
private lemma disp_L2_sq_err_le
    {X H G₀ M : ℕ}
    (hX : 100000 ≤ X) (hM1 : 1 ≤ M) (hG0_1 : 1 ≤ G₀)
    (hM_lo : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hlog10B : (10000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hX01_ge : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 100))
    (hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25)
    (hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14)
    (hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogG0_le : Real.log (G₀ : ℝ) + 1 ≤ 26 * Real.log (X : ℝ))
    (hP1_sq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 64 ≤ (boxP1 X : ℝ) ^ 2)
    (hHW2_le : (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) :
    let W := (boxP2 X - (boxP1 X - 1)) / H + 1
    let T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
    10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 +
    200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
      ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 +
    11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
      (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) ≤ 4 * T := by
  dsimp only
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  set T := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog10B]
  have hlog200_nn : 0 ≤ (Real.log (X : ℝ)) ^ 200 := pow_nonneg hlog_pos.le 200
  have hlog2M_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg h1]
  have hlogG0_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG0_1
    linarith [Real.log_nonneg h1]
  have hlog_pow_le : ∀ n : ℕ, n ≤ 200 → (Real.log (X : ℝ)) ^ n ≤ (Real.log (X : ℝ)) ^ 200 := fun n hn =>
    pow_le_pow_right₀ (by linarith only [hlog10B]) hn
  have hX_split : (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hXpos]; norm_num
  have h5a : 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2 ≤ T := by
    have hG2_le_M : 10368 * 64 * (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 ≤ (M : ℝ) := by
      have h60 : (Real.log (X : ℝ)) ^ 60 ≤ (Real.log (X : ℝ)) ^ 200 := hlog_pow_le 60 (by norm_num)
      have hX25 : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      have hmul : (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 60 := by
        calc (G₀ : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10
            ≤ ((Real.log (X : ℝ)) ^ 25) ^ 2 * (Real.log (X : ℝ)) ^ 10 := by gcongr
          _ = (Real.log (X : ℝ)) ^ 60 := by ring
      linarith only [hmul, h60, hlog200_nn, hX01_ge, hX25, hM_lo]
    have hne : (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    calc 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / (boxP1 X : ℝ) ^ 2
        ≤ 10368 * (G₀ : ℝ) ^ 2 * (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 64) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP1_sq_ge
      _ = (10368 * 64 * (G₀ : ℝ) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          field_simp [hne]; nlinarith only [hX_split]
      _ ≤ ((M : ℝ) / (Real.log (X : ℝ)) ^ 10) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hG2_le_M) (by positivity)
      _ = T := by dsimp only [T]; ring
  have h5b : 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
        ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2 ≤ 2 * T := by
    have hsq_split : (M : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ)) =
        (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_div hXpos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have hm1 : (M : ℝ) ^ ((1 : ℝ) / 2) * (M : ℝ) ^ ((1 : ℝ) / 2) = (M : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      have hne : (M : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      field_simp [hne]; nlinarith only [hm1]
    have hsub1 : 200000000 * 64 * (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 ≤ T := by
      have hM12 : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) := by
        calc (M : ℝ) ^ ((1 : ℝ) / 2)
            ≤ ((X : ℝ) ^ ((46 : ℝ) / 100)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hM_hi (by norm_num)
          _ = (X : ℝ) ^ ((23 : ℝ) / 100) := by rw [← Real.rpow_mul hXpos.le]; norm_num
      have hbig : 200000000 * 64 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 10 ≤
          (X : ℝ) ^ ((27 : ℝ) / 100) := by
        have h138 : (Real.log (X : ℝ)) ^ 138 ≤ (Real.log (X : ℝ)) ^ 200 := hlog_pow_le 138 (by norm_num)
        have h138_mul : (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 138 := by
          calc (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 10
              ≤ ((Real.log (X : ℝ)) ^ 14) ^ 2 * ((Real.log (X : ℝ)) ^ 25) ^ 4 * (Real.log (X : ℝ)) ^ 10 := by gcongr
            _ = (Real.log (X : ℝ)) ^ 138 := by ring
        have hX10 : (12800 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((27 : ℝ) / 100) := by
          have h1 : (12800 : ℝ) ≤ (X : ℝ) ^ ((26 : ℝ) / 100) := by
            have h200 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 200 := one_le_pow₀ (by linarith only [hlog10B])
            have h01 : (12800 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by linarith only [hX01_ge, h200]
            exact h01.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
          have hm : (X : ℝ) ^ ((26 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) = (X : ℝ) ^ ((27 : ℝ) / 100) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          nlinarith only [h1, hm, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 100)]
        linarith only [h138_mul, h138, hlog200_nn, hX01_ge, hX10]
      have hm : (X : ℝ) ^ ((23 : ℝ) / 100) * (X : ℝ) ^ ((27 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      dsimp only [T]; rw [le_div_iff₀ (by positivity)]
      calc 200000000 * 64 * (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 10
          = (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 2) * (200000000 * 64 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 10)) := by ring
        _ ≤ (M : ℝ) * ((X : ℝ) ^ ((23 : ℝ) / 100) * (X : ℝ) ^ ((27 : ℝ) / 100)) := by gcongr
        _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hm]
    have hsub2 : 200000000 * 64 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 / (X : ℝ) ^ ((1 : ℝ) / 2) ≤ T := by
      have hbig : 200000000 * 64 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 10 ≤
          (X : ℝ) ^ ((54 : ℝ) / 100) := by
        have h188 : (Real.log (X : ℝ)) ^ 188 ≤ (Real.log (X : ℝ)) ^ 200 := hlog_pow_le 188 (by norm_num)
        have h188_mul : (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 188 := by
          calc (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 10
              ≤ ((Real.log (X : ℝ)) ^ 14) ^ 2 * ((Real.log (X : ℝ)) ^ 25) ^ 6 * (Real.log (X : ℝ)) ^ 10 := by gcongr
            _ = (Real.log (X : ℝ)) ^ 188 := by ring
        have hX10 : (12800 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((54 : ℝ) / 100) := by
          have h1 : (12800 : ℝ) ≤ (X : ℝ) ^ ((53 : ℝ) / 100) := by
            have h200 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 200 := one_le_pow₀ (by linarith only [hlog10B])
            have h01 : (12800 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by linarith only [hX01_ge, h200]
            exact h01.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
          have hm : (X : ℝ) ^ ((53 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) = (X : ℝ) ^ ((54 : ℝ) / 100) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          nlinarith only [h1, hm, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 100)]
        linarith only [h188_mul, h188, hlog200_nn, hX01_ge, hX10]
      have hm : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((54 : ℝ) / 100) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      dsimp only [T]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 200000000 * 64 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 10
          = (M : ℝ) * ((M : ℝ) * (200000000 * 64 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 * (Real.log (X : ℝ)) ^ 10)) := by ring
        _ ≤ (M : ℝ) * ((X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((54 : ℝ) / 100)) := by gcongr
        _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hm]; nlinarith only [hX_split]
    have hne : (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    calc 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
            ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / (boxP1 X : ℝ) ^ 2
        ≤ 200000000 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 *
            ((G₀ : ℝ) ^ 4 * Real.sqrt ((X : ℝ) / (M : ℝ)) + (G₀ : ℝ) ^ 6) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 64) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP1_sq_ge
      _ = 200000000 * 64 * ((M : ℝ) ^ 2 * Real.sqrt ((X : ℝ) / (M : ℝ))) * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 / (X : ℝ) ^ ((1 : ℝ) / 2) +
          200000000 * 64 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 / (X : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ = 200000000 * 64 * (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 4 +
          200000000 * 64 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 * (G₀ : ℝ) ^ 6 / (X : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [hsq_split]; congr 1; field_simp [hne]
      _ ≤ T + T := add_le_add hsub1 hsub2
      _ = 2 * T := by ring
  have h5c : 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
        (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) ≤ T := by
    have hsmall : 11520 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14 ≤
        1 / (Real.log (X : ℝ)) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2ge : 11520 * 8 * 2 * 26 ≤ (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10000000000) hlog10B 2
        linarith only [this, show (11520 * 8 * 2 * 26 : ℝ) ≤ (10000000000 : ℝ) ^ 2 by norm_num]
      have h12 : 11520 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 10 =
          (11520 * 8 * 2 * 26) * (Real.log (X : ℝ)) ^ 12 := by ring
      have h14 : (Real.log (X : ℝ)) ^ 14 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 12 := by ring
      nlinarith only [h2ge, h12, h14, pow_nonneg hlog_pos.le 12]
    calc 11520 * (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 *
            (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1)
        = 11520 * (M : ℝ) * ((H : ℝ) * (W : ℝ) ^ 2) *
            (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by ring
      _ ≤ 11520 * (M : ℝ) * (8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) *
            (2 * Real.log (X : ℝ)) * (26 * Real.log (X : ℝ)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) *
            (11520 * 8 * 2 * 26 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (Real.log (X : ℝ)) ^ 10) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = T := by dsimp only [T]; ring
  linarith only [h5a, h5b, h5c]

/-- Elementary parameter inequalities for a single `(X, M)` in `disp_L2_sum_le`. -/
private lemma disp_L2_param_bounds
    {X M : ℕ}
    (hX100 : 100000 ≤ X)
    (hH_1 : 1 ≤ Nat.floor ((Real.log (X : ℝ)) ^ 14))
    (hM1 : 1 ≤ M)
    (hM_lo : (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hlog10B : (10000000000 : ℝ) ≤ Real.log (X : ℝ))
    (hpowX : (1000000 : ℝ) * (Real.log (X : ℝ) + 1) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 100)) :
    let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
    let H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
    let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
    let T_τ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
    (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) ∧
    (Real.log (X : ℝ)) ^ 25 / 2 ≤ (G₀ : ℝ) ∧
    1 ≤ G₀ ∧
    (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 ∧
    G₀ < z₀ ∧
    (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 ∧
    M ≤ X ∧
    Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) ∧
    Real.log (G₀ : ℝ) + 1 ≤ 26 * Real.log (X : ℝ) ∧
    (Real.log (X : ℝ) / 4) ^ 20 / 2 ≤ (T_τ : ℝ) ∧
    1 ≤ T_τ ∧
    (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
    (X : ℝ) ^ ((1 : ℝ) / 2) / 64 ≤ (boxP1 X : ℝ) ^ 2 ∧
    (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
    (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14 := by
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
  set T_τ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog10k : (10000 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlog10B]
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog10k]
  have hX_tiny : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 200 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le (by linarith only []) 200) (by norm_num)).trans hpowX
  have h200 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 200 := one_le_pow₀ (by linarith only [hlog10k])
  have hX01_big : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by linarith only [hX_tiny, h200]
  have hG0_ge_half : (Real.log (X : ℝ)) ^ 25 / 2 ≤ (G₀ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 25)
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 :=
      (by linarith only [hlog10k] : (1000 : ℝ) ≤ Real.log (X : ℝ)).trans
        (le_self_pow₀ (by linarith only [hlog10k]) (by norm_num))
    linarith only [hfl, hbig]
  have hG0_1 : 1 ≤ G₀ := Nat.le_floor (by
    have hbig : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hlog10k])
    exact_mod_cast hbig)
  have hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 := Nat.floor_le (by positivity)
  have hG0_lt_z0 : G₀ < z₀ := by
    have hltR : (G₀ : ℝ) < (z₀ : ℝ) := by
      have hz_fl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 30)
      have h5 : (10000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 5 :=
        hlog10k.trans (le_self_pow₀ (by linarith only [hlog10k]) (by norm_num))
      have h25 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 25 := one_le_pow₀ (by linarith only [hlog10k])
      have h30 : (Real.log (X : ℝ)) ^ 30 = (Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ 25 :=
        pow_add (Real.log (X : ℝ)) 5 25
      nlinarith only [hG0_le, hz_fl, h5, h25, h30]
    exact_mod_cast hltR
  have hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 := Nat.floor_le (by positivity)
  have hH_ge_half : (Real.log (X : ℝ)) ^ 14 / 2 ≤ (H : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 14)
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 :=
      (by linarith only [hlog10k] : (1000 : ℝ) ≤ Real.log (X : ℝ)).trans
        (le_self_pow₀ (by linarith only [hlog10k]) (by norm_num))
    linarith only [hfl, hbig]
  have hM_le_X : M ≤ X := by
    have h1 : (X : ℝ) ^ ((46 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    rw [Real.rpow_one] at h1
    exact_mod_cast hM_hi.trans h1
  have h2M_le_X : ((2 * M : ℕ) : ℝ) ≤ (X : ℝ) := by
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ ((54 : ℝ) / 100) :=
      (by linarith only [hX01_big] : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    have hm : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((54 : ℝ) / 100) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    push_cast; nlinarith only [hM_hi, h2, hm, Real.rpow_nonneg hXpos.le ((46 : ℝ) / 100)]
  have hlog2M_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by positivity) h2M_le_X; linarith only [h, hlog10k]
  have hlogG0_le : Real.log (G₀ : ℝ) + 1 ≤ 26 * Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast hG0_1) hG0_le
    rw [Real.log_pow] at h1
    have hll := (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith only [hlog10k] : Real.log (X : ℝ) - 1 ≤ Real.log (X : ℝ))
    push_cast at h1; linarith only [h1, hll, hlog10k]
  have hlogM_ge : Real.log (X : ℝ) / 4 ≤ Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hM_lo
    rw [Real.log_rpow hXpos] at h1; linarith only [h1]
  have hT_ge : (Real.log (X : ℝ) / 4) ^ 20 / 2 ≤ (T_τ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (M : ℝ)) ^ 20)
    have hpow := pow_le_pow_left₀ (by positivity) hlogM_ge 20
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ) / 4) ^ 20 :=
      (by linarith only [hlog10k] : (1000 : ℝ) ≤ Real.log (X : ℝ) / 4).trans
        (le_self_pow₀ (by linarith only [hlog10k]) (by norm_num))
    linarith only [hfl, hpow, hbig]
  have hT1 : 1 ≤ T_τ := Nat.le_floor (by
    have hpow := pow_le_pow_left₀ (by positivity) hlogM_ge 20
    have hbig : (1 : ℝ) ≤ (Real.log (X : ℝ) / 4) ^ 20 := one_le_pow₀ (by linarith only [hlog10k])
    push_cast; linarith only [hpow, hbig])
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold boxP2
    exact (by exact_mod_cast Nat.div_le_self _ 2 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤ _).trans
      (Nat.floor_le (by positivity))
  have hP2_sq : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    have hX14_big : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      (by linarith only [hX01_big] : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    unfold boxP1
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hmR : 4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) +
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) =
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
      exact_mod_cast Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
    have hmod : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 ≤ 3)
    linarith only [hfl, hmR, hmod, hX14_big]
  have hP1_sq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 64 ≤ (boxP1 X : ℝ) ^ 2 := by
    calc (X : ℝ) ^ ((1 : ℝ) / 2) / 64
        = ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ (boxP1 X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hP1_ge 2
  have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    unfold boxK
    have h1 : ((Nat.sqrt X / 4 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast Nat.div_le_self _ 4
    have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
      exact_mod_cast (show (Nat.sqrt X) ^ 2 ≤ X by rw [sq]; exact Nat.sqrt_le X)
    rw [Real.sqrt_eq_rpow] at h2; linarith only [h1, h2]
  set W := (boxP2 X - (boxP1 X - 1)) / H + 1
  have hHW2_le : (H : ℝ) * (W : ℝ) ^ 2 ≤ 8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14 := by
    have hW_le : (W : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) := by
      have h1 : (W : ℝ) ≤ (boxP2 X : ℝ) / (H : ℝ) + 1 := by
        dsimp only [W]; push_cast
        have hd : (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (H : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hH_1)]
          exact_mod_cast (Nat.div_mul_le_self _ H).trans (Nat.sub_le _ _)
        linarith only [hd]
      have hH_le_X14 : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h14 : (Real.log (X : ℝ)) ^ 14 ≤ (Real.log (X : ℝ)) ^ 200 :=
          pow_le_pow_right₀ (by linarith only [hlog10k]) (by norm_num)
        have h200_nn : 0 ≤ (Real.log (X : ℝ)) ^ 200 := pow_nonneg hlog_pos.le 200
        have hX14 := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (1 : ℝ) / 100 ≤ (1 : ℝ) / 4)
        linarith only [hH_le, h14, h200_nn, hX_tiny, hX14]
      have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) := (one_le_div (by exact_mod_cast hH_1)).mpr hH_le_X14
      have hPH : (boxP2 X : ℝ) / (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) :=
        div_le_div_of_nonneg_right hP2_le (by positivity)
      linarith only [h1, h1_le, hPH,
        show (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) + (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) =
          2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) by ring]
    have hW2 : (W : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2 := by
      calc (W : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 2
        _ = 4 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / (H : ℝ) ^ 2 := by ring
        _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
    calc (H : ℝ) * (W : ℝ) ^ 2 ≤ (H : ℝ) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hW2 (Nat.cast_nonneg _)
      _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) := by field_simp [hHne]
      _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 14 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hH_ge_half
      _ = 8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14 := by ring
  exact ⟨hX_tiny, hG0_ge_half, hG0_1, hG0_le, hG0_lt_z0, hH_le, hM_le_X,
    hlog2M_le, hlogG0_le, hT_ge, hT1, hP2_sq, hP1_sq_ge, hK_le, hHW2_le⟩

/-- Uniform single-`M` L² dispersion cancellation theorem for `X^(25/100) <= M <= X^(46/100)`. -/
theorem disp_L2_sum_le :
    ∃ (X₀ : ℕ) (C_diag C_off : ℝ), 100000 ≤ X₀ ∧ 0 < C_diag ∧ 0 < C_off ∧
      ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
        let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
        ∀ M : ℕ, (X : ℝ) ^ ((25 : ℝ) / 100) ≤ (M : ℝ) → (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) →
          let T_τ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
          FixedZJacobiAt X z₀ H G₀ M T_τ →
          (∑ z ∈ zBox X M,
            ((∑ w ∈ primaryPrimitiveSet M, gaussPosWeight X z₀ w z) -
              dispModelE X z₀ H M G₀ z) ^ 2) ≤
            C_diag * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀ +
            C_off * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 := by
  obtain ⟨X₁, hX₁, hoff25⟩ := eventually_posOffdiagBoundTerm_small_25
  obtain ⟨C_off0, hCoff0_pos, hoff_thm⟩ := offdiag_pos_mainTerm_error_bound ((1 : ℝ) / 1000000) (by norm_num)
  obtain ⟨C_g, hCg_pos, hCg_thm⟩ := sum_pairs_large_g_tail_le
  obtain ⟨Cd2, hCd2_pos, hdiv2⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 2000) (by norm_num)
  obtain ⟨X₂, hX₂, hpow_small⟩ := eventually_mul_log_add_one_pow_le_rpow 1000000 200 (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)
  have hev_log : ∀ᶠ X : ℕ in Filter.atTop, max 10000000000 (1000 * C_g) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (max 10000000000 (1000 * C_g)))
  rw [Filter.eventually_atTop] at hev_log
  rcases hev_log with ⟨X₃, hX₃⟩
  refine ⟨max (max X₁ X₂) (max X₃ 100000), Cd2 ^ 2 + 1, C_off0 + 5000000,
    le_trans (le_max_right _ _) (le_max_right _ _), by positivity, by positivity, fun X hX => ?_⟩
  dsimp only
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_big := hX₃ X hX3
  have hlog10B : (10000000000 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlogCg : 1000 * C_g ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_big
  have hpowX := hpow_small X hX2
  rcases hoff25 X hX1 with ⟨hz0_3, hz0_P1, hH_1, h4H, hQ0_2, hM_off⟩
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 25)
  set Q₀ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))
  set k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ))))
  intro M hM_lo hM_hi hJac
  set T_τ := Nat.floor ((Real.log (M : ℝ)) ^ 20)
  rcases hM_off M hM_lo hM_hi with ⟨hM1, hQ0_2M, hposOff_le⟩
  obtain ⟨hX_tiny, hG0_ge_half, hG0_1, hG0_le, hG0_lt_z0, hH_le, hM_le_X,
      hlog2M_le, hlogG0_le, hT_ge, hT1, hP2_sq, hP1_sq_ge, hK_le, hHW2_le⟩ :=
    disp_L2_param_bounds hX100 hH_1 hM1 hM_lo hM_hi hlog10B hpowX
  -- Expand L² dispersion norm: `1 - 2 + 1 = 0` on `dispMainTerm`!
  set Pset := primaryPrimitiveSet M
  set S_diag : ℝ := ∑ z ∈ zBox X M, ∑ w ∈ Pset, (gaussPosWeight X z₀ w z) ^ 2
  set S_off : ℝ := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    ∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z
  set S_can : ℝ := ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    canonicalPairMainTerm X z₀ H w₁ w₂
  set S_cross : ℝ := ∑ z ∈ zBox X M, dispModelE X z₀ H M G₀ z * ∑ w ∈ Pset, gaussPosWeight X z₀ w z
  set S_E2 : ℝ := ∑ z ∈ zBox X M, (dispModelE X z₀ H M G₀ z) ^ 2
  set DM : ℝ := dispMainTerm X z₀ H M G₀
  have hL2_id :
      (∑ z ∈ zBox X M, ((∑ w ∈ Pset, gaussPosWeight X z₀ w z) - dispModelE X z₀ H M G₀ z) ^ 2) =
      S_diag + (S_off - S_can) + (S_can - DM) - 2 * (S_cross - DM) + (S_E2 - DM) := by
    have hsq : ∀ z ∈ zBox X M,
        ((∑ w ∈ Pset, gaussPosWeight X z₀ w z) - dispModelE X z₀ H M G₀ z) ^ 2 =
        (∑ w ∈ Pset, gaussPosWeight X z₀ w z) ^ 2 -
        2 * (dispModelE X z₀ H M G₀ z * ∑ w ∈ Pset, gaussPosWeight X z₀ w z) +
        (dispModelE X z₀ H M G₀ z) ^ 2 := fun z _ => by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_gaussPos_sq_eq_diag_add_offdiag]
    dsimp only [S_diag, S_off, S_cross, S_E2]; ring
  -- Term 1: Diagonal bound via `gaussPos_diag_sum_le`
  have hDiag_le : S_diag ≤ (Cd2 ^ 2 + 1) * (X : ℝ) ^ ((1 : ℝ) / 1000) * boxRoughMainTerm X z₀ := by
    set Cg_nat := Nat.floor (Cd2 ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) + 1
    have hCg_ok : ∀ n ∈ Finset.Icc 2 X,
        (Pset.filter (fun w => (1 : ℝ) ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ Cg_nat := by
      intro n hn
      have hnI := Finset.mem_Icc.mp hn
      have h1 : (Pset.filter (fun w => (1 : ℝ) ≠ 0 ∧ w.norm.natAbs ∣ n)).card =
          (Pset.filter (fun w => w.norm.natAbs ∣ n)).card := by
        congr 1; ext w; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hw, _, hd⟩ => ⟨hw, hd⟩, fun ⟨hw, hd⟩ => ⟨hw, one_ne_zero, hd⟩⟩
      rw [h1]
      have h2 := card_primaryPrimitiveSet_norm_dvd_n_le (M := M) (by omega : 1 ≤ n)
      have h3 : ((Nat.divisors n).card : ℝ) ^ 2 ≤ Cd2 ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) := by
        have hd := hdiv2 n (by omega)
        calc ((Nat.divisors n).card : ℝ) ^ 2
            ≤ (Cd2 * (n : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
          _ = Cd2 ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 2000)) ^ 2 := by ring
          _ = Cd2 ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2000)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
          _ ≤ Cd2 ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnI.2) (by norm_num)) (sq_nonneg _)
      have h4 : ((Pset.filter (fun w => w.norm.natAbs ∣ n)).card : ℝ) ≤ (Cg_nat : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Cd2 ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000))
        have hcast : ((Pset.filter (fun w => w.norm.natAbs ∣ n)).card : ℝ) ≤ ((Nat.divisors n).card : ℝ) ^ 2 := by
          exact_mod_cast h2
        dsimp only [Cg_nat]; push_cast; linarith only [hcast, h3, hlt]
      exact_mod_cast h4
    have hd_raw := gaussPos_diag_sum_le (X := X) (z₀ := z₀) (M := M) (C_gauss := Cg_nat) (B := 1)
      hX100 hz0_3 hM1 zero_le_one (fun _ => 1) (fun _ => by norm_num) hCg_ok
    simp only [one_pow, one_mul] at hd_raw
    have hCg_R : (Cg_nat : ℝ) ≤ (Cd2 ^ 2 + 1) * (X : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hfl := Nat.floor_le (show 0 ≤ Cd2 ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) by positivity)
      have hX1000 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hX1R (by norm_num)
      dsimp only [Cg_nat]; push_cast; linarith only [hfl, hX1000]
    exact hd_raw.trans (mul_le_mul_of_nonneg_right hCg_R (boxRoughMainTerm_nonneg X z₀))
  -- Target scale `T = M * X^(1/2) / (log X)^10`
  set T : ℝ := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  -- Term 2: `|S_off - S_can| <= C_off0 * T`
  have hOff_le : |S_off - S_can| ≤ C_off0 * T := by
    have h1 := hoff_thm X z₀ H M k Q₀ hX100 hz0_3 hz0_P1 hH_1 h4H hM1 hQ0_2 hQ0_2M
    have h2 : |S_off - S_can| ≤ ∑ w₁ ∈ Pset, ∑ w₂ ∈ Pset.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
          canonicalPairMainTerm X z₀ H w₁ w₂| := by
      dsimp only [S_off, S_can]; simp_rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left hposOff_le hCoff0_pos.le))
  -- Term 3: `|S_can - DM| <= 2000000 * T`
  have hCan_le : |S_can - DM| ≤ 2000000 * T := by
    have hraw := abs_sum_canonicalPairMainTerm_sub_dispMainTerm_le hX100 hH_1 h4H hM1 hG0_1 hT1
      (hCg_thm M G₀ hM1 hG0_1) hJac
    have habs := disp_L2_can_err_le hX100 hM1 hCg_pos hlog10B hlogCg hG0_ge_half hT_ge
      hlog2M_le hP2_sq hP1_sq_ge hHW2_le
    dsimp only at hraw habs
    exact hraw.trans habs
  -- Term 4: `|S_cross - DM| <= 3 * T` via `dispModelE_cross_sum_sub_main_le`
  have hCross_le : |S_cross - DM| ≤ 3 * T := by
    have hraw := dispModelE_cross_sum_sub_main_le (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀)
      hX100 hz0_3 hH_1 h4H hM1 hG0_1 hG0_lt_z0
    have habs := disp_L2_cross_err_le hX100 hM1 hG0_1 hM_lo hM_hi hlog10B hX_tiny hG0_le hH_le
      hlog2M_le hlogG0_le hK_le hHW2_le
    dsimp only at hraw habs
    exact hraw.trans habs
  -- Term 5: `|S_E2 - DM| <= 4 * T` via `dispModelE_sq_sum_sub_main_le`
  have hE2_le : |S_E2 - DM| ≤ 4 * T := by
    have hraw := dispModelE_sq_sum_sub_main_le (X := X) (z₀ := z₀) (H := H) (M := M) (G₀ := G₀)
      hX100 hH_1 h4H hM1 hM_le_X hG0_1
    have habs := disp_L2_sq_err_le hX100 hM1 hG0_1 hM_lo hM_hi hlog10B hX_tiny hG0_le hH_le
      hlog2M_le hlogG0_le hP1_sq_ge hHW2_le
    dsimp only at hraw habs
    exact hraw.trans habs
  -- Combine all 5 bounds!
  have hS_off_le : S_off - S_can ≤ C_off0 * T := (abs_le.mp hOff_le).2
  have hS_can_le : S_can - DM ≤ 2000000 * T := (abs_le.mp hCan_le).2
  have hS_cross_ge : -(3 * T) ≤ S_cross - DM := (abs_le.mp hCross_le).1
  have hS_E2_le : S_E2 - DM ≤ 4 * T := (abs_le.mp hE2_le).2
  rw [hL2_id]
  have hT_eq : (C_off0 + 5000000) * (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 =
      (C_off0 + 5000000) * T := by dsimp only [T]; ring
  rw [hT_eq]
  linarith only [hDiag_le, hS_off_le, hS_can_le, hS_cross_ge, hS_E2_le, hT_nn]

end L2Dispersion

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
