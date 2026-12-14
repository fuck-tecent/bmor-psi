import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bombieri–Fischer Height Product Inequality & Discrete Parseval Norm Bounds

This module provides completely elementary (integral-free!) multivariate height bounds over `ℂ`:
1. `l1Norm P := ∑ e ∈ P.support, ‖P.coeff e‖` and `fischerSq P := ∑ e ∈ P.support, (∏ i, (e i)!) * ‖P.coeff e‖^2`.
2. `fischerSq_mul_ge`: Weyl–Reznick–Bombieri inequality `fischerSq P * fischerSq Q ≤ fischerSq (P * Q)`
   for homogeneous `P` and arbitrary `Q` in `MvPolynomial σ ℂ`, proved directly from 1-D Vandermonde
   (`Nat.add_choose_eq`).
3. Multinomial comparison between `fischerSq P` and `l1Norm P`, yielding product height lower bounds.
4. `norm_coeff_le_sup_rootsOfUnity`: finite discrete Parseval bound recovering `‖P.coeff e‖` from
   evaluations on roots of unity `ζ ^ r`.
-/

namespace Nesterenko1996.Criterion

open MvPolynomial

section NormsAndFischer

/-- `L¹` coefficient norm `∑ e ∈ P.support, ‖P.coeff e‖` of `P : MvPolynomial σ ℂ`. -/
noncomputable def l1Norm {σ : Type*} (P : MvPolynomial σ ℂ) : ℝ :=
  ∑ e ∈ P.support, ‖P.coeff e‖

/-- Product of coordinate factorials `∏ i : σ, (e i)!` as a natural number. -/
def multiFact {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) : ℕ :=
  ∏ i : σ, (e i).factorial

/-- Fischer squared norm `∑ e ∈ P.support, (multiFact e : ℝ) * ‖P.coeff e‖ ^ 2`. -/
noncomputable def fischerSq {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) : ℝ :=
  ∑ e ∈ P.support, (multiFact e : ℝ) * ‖P.coeff e‖ ^ 2

lemma multiFact_pos {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) : 0 < multiFact e :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (e i)

lemma l1Norm_nonneg {σ : Type*} (P : MvPolynomial σ ℂ) : 0 ≤ l1Norm P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma fischerSq_nonneg {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) : 0 ≤ fischerSq P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

lemma l1Norm_zero {σ : Type*} : l1Norm (0 : MvPolynomial σ ℂ) = 0 := by
  simp [l1Norm]

lemma l1Norm_C {σ : Type*} (c : ℂ) : l1Norm (MvPolynomial.C c : MvPolynomial σ ℂ) = ‖c‖ := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · have hsupp : (MvPolynomial.C c : MvPolynomial σ ℂ).support = {0} := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases h : 0 = e
      · subst h; simp [hc]
      · simp [h, Ne.symm h]
    rw [l1Norm, hsupp, Finset.sum_singleton, MvPolynomial.coeff_C, ite_eq_left rfl]

lemma fischerSq_C {σ : Type*} [Fintype σ] (c : ℂ) :
    fischerSq (MvPolynomial.C c : MvPolynomial σ ℂ) = ‖c‖ ^ 2 := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [fischerSq]
  · have hsupp : (MvPolynomial.C c : MvPolynomial σ ℂ).support = {0} := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases h : 0 = e
      · subst h; simp [hc]
      · simp [h, Ne.symm h]
    rw [fischerSq, hsupp, Finset.sum_singleton, MvPolynomial.coeff_C, ite_eq_left rfl]
    simp [multiFact]

lemma norm_coeff_le_l1Norm {σ : Type*} (P : MvPolynomial σ ℂ) (e : σ →₀ ℕ) :
    ‖P.coeff e‖ ≤ l1Norm P := by
  classical
  by_cases he : e ∈ P.support
  · exact Finset.single_le_sum (fun u _ => norm_nonneg (P.coeff u)) he
  · rw [Finsupp.notMem_support_iff.mp he, norm_zero]
    exact l1Norm_nonneg P

lemma l1Norm_pos_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℂ} (hP : P ≠ 0) : 0 < l1Norm P := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP
  exact lt_of_lt_of_le (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp he))
    (norm_coeff_le_l1Norm P e)

lemma l1Norm_ge_one_of_int_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    1 ≤ l1Norm (P.map (Int.castRingHom ℂ)) := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP
  have hc_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have h1 : (1 : ℝ) ≤ ‖((P.coeff e : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hge : (1 : ℤ) ≤ |P.coeff e| := Int.one_le_abs hc_ne
    exact_mod_cast hge
  have h2 : ‖(P.map (Int.castRingHom ℂ)).coeff e‖ = ‖((P.coeff e : ℤ) : ℂ)‖ := by
    rw [MvPolynomial.coeff_map]; rfl
  exact h1.trans (h2 ▸ norm_coeff_le_l1Norm _ e)

lemma l1Norm_add_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  have hsubP : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  have hP_eq : l1Norm P = ∑ e ∈ P.support ∪ Q.support, ‖P.coeff e‖ :=
    Finset.sum_subset Finset.subset_union_left fun e _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, norm_zero]
  have hQ_eq : l1Norm Q = ∑ e ∈ P.support ∪ Q.support, ‖Q.coeff e‖ :=
    Finset.sum_subset Finset.subset_union_right fun e _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, norm_zero]
  have hPQ_eq : l1Norm (P + Q) = ∑ e ∈ P.support ∪ Q.support, ‖(P + Q).coeff e‖ :=
    Finset.sum_subset hsubP fun e _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, norm_zero]
  rw [hP_eq, hQ_eq, hPQ_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact norm_add_le _ _

lemma l1Norm_C_mul {σ : Type*} (c : ℂ) (P : MvPolynomial σ ℂ) :
    l1Norm (MvPolynomial.C c * P) = ‖c‖ * l1Norm P := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · have hsupp : (MvPolynomial.C c * P).support = P.support := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
      exact and_iff_right hc
    rw [l1Norm, hsupp, l1Norm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_C_mul, norm_mul]

lemma l1Norm_mul_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  classical
  let sumSupp := (P.support ×ˢ Q.support).image (fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) => ab.1 + ab.2)
  calc l1Norm (P * Q)
      = ∑ e ∈ (P * Q).support, ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, P.coeff ab.1 * Q.coeff ab.2‖ := by
          refine Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_mul]
    _ ≤ ∑ e ∈ (P * Q).support, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, ‖P.coeff ab.1‖ * ‖Q.coeff ab.2‖ :=
          Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => by rw [norm_mul])
    _ ≤ ∑ e ∈ sumSupp, ∑ ab ∈ (P.support ×ˢ Q.support).filter (fun ab => ab.1 + ab.2 = e),
          ‖P.coeff ab.1‖ * ‖Q.coeff ab.2‖ := by
          have hsub : (P * Q).support ⊆ sumSupp := by
            intro e he
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
            obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
            exact Finset.mem_image.mpr ⟨ab, Finset.mem_product.mpr
              ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
               MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩,
              Finset.HasAntidiagonal.mem_antidiagonal.mp hab⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
          refine Finset.sum_le_sum fun e _ => ?_
          have hzero : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
              ab ∉ (P.support ×ˢ Q.support).filter (fun ab => ab.1 + ab.2 = e) →
              ‖P.coeff ab.1‖ * ‖Q.coeff ab.2‖ = 0 := fun ab hab hnot => by
            simp only [Finset.mem_filter, Finset.mem_product, MvPolynomial.mem_support_iff,
              Finset.HasAntidiagonal.mem_antidiagonal.mp hab, and_true, not_and_or, not_not] at hnot
            rcases hnot with h1 | h2
            · rw [h1, norm_zero, zero_mul]
            · rw [h2, norm_zero, mul_zero]
          have hsub_f : (P.support ×ˢ Q.support).filter (fun ab => ab.1 + ab.2 = e) ⊆
              Finset.HasAntidiagonal.antidiagonal e := fun ab hab =>
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hab).2
          exact le_of_eq (Finset.sum_subset hsub_f hzero).symm
    _ = ∑ ab ∈ P.support ×ˢ Q.support, ‖P.coeff ab.1‖ * ‖Q.coeff ab.2‖ := by
          rw [Finset.sum_fiberwise_of_maps_to (g := fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) => ab.1 + ab.2)]
          intro ab hab
          exact Finset.mem_image_of_mem _ hab
    _ = l1Norm P * l1Norm Q := by
          rw [Finset.sum_product, l1Norm, l1Norm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

lemma norm_eval_le_l1Norm_mul_pow {σ : Type*} [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous d) (v : σ → ℂ) {M : ℝ} (hv : ∀ i : σ, ‖v i‖ ≤ M) :
    ‖MvPolynomial.eval v P‖ ≤ l1Norm P * M ^ d := by
  rw [MvPolynomial.eval_eq', l1Norm, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, norm_prod]
  have hdeg : ∑ i : σ, e i = d := by
    have hw := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : ∏ i : σ, ‖v i ^ e i‖ ≤ M ^ d := by
    calc ∏ i : σ, ‖v i ^ e i‖
        = ∏ i : σ, ‖v i‖ ^ e i := Finset.prod_congr rfl fun i _ => norm_pow _ _
      _ ≤ ∏ i : σ, M ^ e i := by
            gcongr with i _
            exact hv i
      _ = M ^ (∑ i : σ, e i) := Finset.prod_pow_eq_pow_sum Finset.univ e M
      _ = M ^ d := by rw [hdeg]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Key 1-D Vandermonde identity in factorial form:
for `a₁ + b₁ = a₂ + b₂`,
`∑ m ∈ range (min a₁ a₂ + 1), if a₂ ≤ b₁ + m then ... = (a₁ + b₁)!`. -/
private lemma vandermonde_fact_1d (a₁ b₁ a₂ b₂ : ℕ) (heq : a₁ + b₁ = a₂ + b₂) :
    (∑ m ∈ Finset.range (min a₁ a₂ + 1),
      if a₂ ≤ b₁ + m then
        ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) /
          ((m.factorial * (a₁ - m).factorial * (a₂ - m).factorial * (b₁ + m - a₂).factorial : ℕ) : ℝ)
      else 0) = ((a₁ + b₁).factorial : ℝ) := by
  have hterm : ∀ m ∈ Finset.range (min a₁ a₂ + 1),
      (if a₂ ≤ b₁ + m then
        ((a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial : ℕ) : ℝ) /
          ((m.factorial * (a₁ - m).factorial * (a₂ - m).factorial * (b₁ + m - a₂).factorial : ℕ) : ℝ)
      else 0) =
      ((a₁.factorial * b₁.factorial : ℕ) : ℝ) *
        ((a₂.choose m * b₂.choose (a₁ - m) : ℕ) : ℝ) := by
    intro m hm
    have hm_le : m ≤ min a₁ a₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hma1 : m ≤ a₁ := hm_le.trans (min_le_left _ _)
    have hma2 : m ≤ a₂ := hm_le.trans (min_le_right _ _)
    by_cases hcond : a₂ ≤ b₁ + m
    · rw [ite_eq_left hcond]
      have hb2_ge : a₁ - m ≤ b₂ := by omega
      have hsub_eq : b₂ - (a₁ - m) = b₁ + m - a₂ := by omega
      have hch1 : a₂.choose m * m.factorial * (a₂ - m).factorial = a₂.factorial :=
        Nat.choose_mul_factorial_mul_factorial hma2
      have hch2 : b₂.choose (a₁ - m) * (a₁ - m).factorial * (b₁ + m - a₂).factorial = b₂.factorial := by
        rw [← hsub_eq]; exact Nat.choose_mul_factorial_mul_factorial hb2_ge
      have hden_pos : (0 : ℝ) < ((m.factorial * (a₁ - m).factorial * (a₂ - m).factorial *
          (b₁ + m - a₂).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos m)
          (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      rw [div_eq_iff hden_pos.ne']
      norm_cast
      calc a₁.factorial * a₂.factorial * b₁.factorial * b₂.factorial
          = a₁.factorial * b₁.factorial * a₂.factorial * b₂.factorial := by ring
        _ = a₁.factorial * b₁.factorial * (a₂.choose m * m.factorial * (a₂ - m).factorial) *
              (b₂.choose (a₁ - m) * (a₁ - m).factorial * (b₁ + m - a₂).factorial) := by rw [hch1, hch2]
        _ = a₁.factorial * b₁.factorial * (a₂.choose m * b₂.choose (a₁ - m)) *
              (m.factorial * (a₁ - m).factorial * (a₂ - m).factorial * (b₁ + m - a₂).factorial) := by ring
    · rw [ite_eq_right hcond]
      have hgt : b₂ < a₁ - m := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, mul_zero, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvand : ∑ m ∈ Finset.range (min a₁ a₂ + 1), a₂.choose m * b₂.choose (a₁ - m) =
      (a₂ + b₂).choose a₁ := by
    have h1 : ∑ m ∈ Finset.range (a₁ + 1), a₂.choose m * b₂.choose (a₁ - m) = (a₂ + b₂).choose a₁ := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => a₂.choose x * b₂.choose y)]
    rw [← h1]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a₁ a₂))) fun m hm hnot => ?_
    have hm_gt : a₂ < m := by
      have h1' : m ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h2' : ¬ m ≤ min a₁ a₂ := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      omega
    rw [Nat.choose_eq_zero_of_lt hm_gt, zero_mul]
  rw [← Nat.cast_sum, hvand, ← heq]
  have hch : (a₁ + b₁).choose a₁ * a₁.factorial * b₁.factorial = (a₁ + b₁).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a₁ b₁)
  norm_cast
  calc a₁.factorial * b₁.factorial * (a₁ + b₁).choose a₁
      = (a₁ + b₁).choose a₁ * a₁.factorial * b₁.factorial := by ring
    _ = (a₁ + b₁).factorial := hch

/-- **Weyl–Reznick–Bombieri inequality**: for any homogeneous `P` and arbitrary `Q` in
`MvPolynomial σ ℂ`, `fischerSq P * fischerSq Q ≤ fischerSq (P * Q)`. -/
theorem fischerSq_mul_ge {σ : Type*} [Fintype σ] [DecidableEq σ] {d₁ : ℕ}
    {P Q : MvPolynomial σ ℂ} (hP : P.IsHomogeneous d₁) :
    fischerSq P * fischerSq Q ≤ fischerSq (P * Q) := by
  classical
  set B := max P.totalDegree Q.totalDegree + 1
  -- Finite box of multi-indices `μ, δ : σ →₀ ℕ` with coordinates `≤ B`
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun _ : σ => Finset.range (B + 1)).image Finsupp.equivFunOnFinite.symm
  have hmem_box : ∀ e : σ →₀ ℕ, (∀ i : σ, e i ≤ B) → e ∈ box := fun e he => by
    refine Finset.mem_image.mpr ⟨fun i => e i, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (he i)), ?_⟩
    ext i; simp
  have hP_box : ∀ e ∈ P.support, ∀ i : σ, e i ≤ B := fun e he i => by
    have h1 : e i ≤ e.sum fun _ k => k := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : e.sum (fun _ k => k) ≤ P.totalDegree := Finset.le_sup (f := fun u => u.sum fun _ k => k) he
    omega
  have hQ_box : ∀ e ∈ Q.support, ∀ i : σ, e i ≤ B := fun e he i => by
    have h1 : e i ≤ e.sum fun _ k => k := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : e.sum (fun _ k => k) ≤ Q.totalDegree := Finset.le_sup (f := fun u => u.sum fun _ k => k) he
    omega
  -- Define `W μ δ := ∑_{α ∈ P.supp, β ∈ Q.supp, μ ≤ α, β + μ = δ + α} (α!/(α-μ)!) (β!/δ!) conj(P_α) Q_β`
  let W : (σ →₀ ℕ) → (σ →₀ ℕ) → ℂ := fun μ δ =>
    ∑ α ∈ P.support, ∑ β ∈ Q.support,
      if (∀ i : σ, μ i ≤ α i) ∧ β + μ = δ + α then
        (((∏ i : σ, ((α i).factorial : ℝ) / ((α i - μ i).factorial : ℝ)) *
          (∏ i : σ, ((β i).factorial : ℝ) / ((δ i).factorial : ℝ)) : ℝ) : ℂ) *
          starRingEnd ℂ (P.coeff α) * Q.coeff β
      else 0
  -- Identity: `(fischerSq (P * Q) : ℂ) = ∑ μ ∈ box, ∑ δ ∈ box, ((δ! / μ! : ℝ) : ℂ) * W μ δ * conj (W μ δ)`
  have hW_id : fischerSq (P * Q) =
      ∑ μ ∈ box, ∑ δ ∈ box, ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 := by
    have hC : (fischerSq (P * Q) : ℂ) =
        ∑ μ ∈ box, ∑ δ ∈ box,
          (((multiFact δ : ℝ) / (multiFact μ : ℝ) : ℝ) : ℂ) * (W μ δ * starRingEnd ℂ (W μ δ)) := by
      -- Expand LHS as quadruple sum over `(α₁, β₁, α₂, β₂)` with `α₁ + β₁ = α₂ + β₂`
      have hLHS : (fischerSq (P * Q) : ℂ) =
          ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
            if α₁ + β₁ = α₂ + β₂ then
              ((multiFact (α₁ + β₁) : ℝ) : ℂ) *
                (P.coeff α₁ * Q.coeff β₁ * starRingEnd ℂ (P.coeff α₂) * starRingEnd ℂ (Q.coeff β₂))
            else 0 := by
        have hbox2 : (P * Q).support ⊆ (P.support ×ˢ Q.support).image (fun ab => ab.1 + ab.2) := by
          intro γ hγ
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hγ
          obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
          exact Finset.mem_image.mpr ⟨ab, Finset.mem_product.mpr
            ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
             MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩,
            Finset.HasAntidiagonal.mem_antidiagonal.mp hab⟩
        rw [fischerSq, Complex.ofReal_sum]
        rw [Finset.sum_subset hbox2 (fun γ _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, sq, mul_zero, mul_zero, Complex.ofReal_zero])]
        have hcoeff_eq : ∀ γ : σ →₀ ℕ, (P * Q).coeff γ =
            ∑ α ∈ P.support, ∑ β ∈ Q.support, if α + β = γ then P.coeff α * Q.coeff β else 0 := fun γ => by
          rw [MvPolynomial.coeff_mul]
          let S_γ := (P.support ×ˢ Q.support).filter (fun ab => ab.1 + ab.2 = γ)
          have h1 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ, P.coeff ab.1 * Q.coeff ab.2 =
              ∑ ab ∈ S_γ, P.coeff ab.1 * Q.coeff ab.2 := by
            refine (Finset.sum_subset (fun ab hab =>
              Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hab).2) ?_).symm
            intro ab hab hnot
            simp only [Finset.mem_filter, Finset.mem_product, MvPolynomial.mem_support_iff,
              Finset.HasAntidiagonal.mem_antidiagonal.mp hab, and_true, not_and_or, not_not] at hnot
            rcases hnot with h1 | h2
            · rw [h1, zero_mul]
            · rw [h2, mul_zero]
          rw [h1, Finset.sum_filter, Finset.sum_product]
        have hstep : ∀ γ ∈ (P.support ×ˢ Q.support).image (fun ab => ab.1 + ab.2),
            (((multiFact γ : ℝ) * ‖(P * Q).coeff γ‖ ^ 2 : ℝ) : ℂ) =
            ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
              if α₁ + β₁ = γ ∧ α₂ + β₂ = γ then
                ((multiFact γ : ℝ) : ℂ) *
                  (P.coeff α₁ * Q.coeff β₁ * starRingEnd ℂ (P.coeff α₂) * starRingEnd ℂ (Q.coeff β₂))
              else 0 := fun γ _ => by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hcoeff_eq γ]
          simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α₁ _ => Finset.sum_congr rfl fun β₁ _ =>
            Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun β₂ _ => ?_
          by_cases h1 : α₁ + β₁ = γ <;> by_cases h2 : α₂ + β₂ = γ
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, map_mul]; ring
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; simp
          · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 h.1)]
          · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 h.1)]
        rw [Finset.sum_congr rfl hstep]
        -- Swap `γ` inside the quadruple sum; unique `γ = α₁ + β₁` survives when `α₁ + β₁ = α₂ + β₂`
        simp_rw [Finset.sum_comm (s := (P.support ×ˢ Q.support).image (fun ab => ab.1 + ab.2))]
        refine Finset.sum_congr rfl fun α₁ hα₁ => Finset.sum_congr rfl fun β₁ hβ₁ =>
          Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun β₂ _ => ?_
        by_cases heq : α₁ + β₁ = α₂ + β₂
        · rw [ite_eq_left heq, Finset.sum_eq_single (α₁ + β₁)]
          · rw [ite_eq_left ⟨rfl, heq.symm⟩]
          · intro γ _ hne; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hne h1.symm
          · intro hnot
            exact (hnot (Finset.mem_image.mpr ⟨(α₁, β₁), Finset.mem_product.mpr ⟨hα₁, hβ₁⟩, rfl⟩)).elim
        · rw [ite_eq_right heq]
          refine Finset.sum_eq_zero fun γ _ => ?_
          rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)
      -- Expand RHS as quadruple sum over `(α₂, β₁, α₁, β₂)` (matching `P_{α₁} conj(P_{α₂}) Q_{β₁} conj(Q_{β₂})`)
      rw [hLHS]
      have hRHS_expand :
          ∑ μ ∈ box, ∑ δ ∈ box,
            (((multiFact δ : ℝ) / (multiFact μ : ℝ) : ℝ) : ℂ) * (W μ δ * starRingEnd ℂ (W μ δ)) =
          ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
            (∑ μ ∈ box, ∑ δ ∈ box,
              if (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ ∧ (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁ then
                ((((multiFact δ : ℝ) / (multiFact μ : ℝ)) *
                  ((∏ i, ((α₂ i).factorial : ℝ) / ((α₂ i - μ i).factorial : ℝ)) *
                   (∏ i, ((β₁ i).factorial : ℝ) / ((δ i).factorial : ℝ))) *
                  ((∏ i, ((α₁ i).factorial : ℝ) / ((α₁ i - μ i).factorial : ℝ)) *
                   (∏ i, ((β₂ i).factorial : ℝ) / ((δ i).factorial : ℝ))) : ℝ) : ℂ) *
                (P.coeff α₁ * Q.coeff β₁ * starRingEnd ℂ (P.coeff α₂) * starRingEnd ℂ (Q.coeff β₂))
              else 0) := by
        have htermW : ∀ μ δ,
            (((multiFact δ : ℝ) / (multiFact μ : ℝ) : ℝ) : ℂ) * (W μ δ * starRingEnd ℂ (W μ δ)) =
            ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
              if (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ ∧ (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁ then
                ((((multiFact δ : ℝ) / (multiFact μ : ℝ)) *
                  ((∏ i, ((α₂ i).factorial : ℝ) / ((α₂ i - μ i).factorial : ℝ)) *
                   (∏ i, ((β₁ i).factorial : ℝ) / ((δ i).factorial : ℝ))) *
                  ((∏ i, ((α₁ i).factorial : ℝ) / ((α₁ i - μ i).factorial : ℝ)) *
                   (∏ i, ((β₂ i).factorial : ℝ) / ((δ i).factorial : ℝ))) : ℝ) : ℂ) *
                (P.coeff α₁ * Q.coeff β₁ * starRingEnd ℂ (P.coeff α₂) * starRingEnd ℂ (Q.coeff β₂))
              else 0 := fun μ δ => by
          dsimp only [W]
          simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          -- Current sum order: `α₂ ∈ P.supp`, `β₁ ∈ Q.supp`, `α₁ ∈ P.supp`, `β₂ ∈ Q.supp`
          -- Swap `β₁` with `α₁` → `(α₂, α₁, β₁, β₂)`, then `α₂` with `α₁` → `(α₁, α₂, β₁, β₂)`,
          -- then `α₂` with `β₁` → `(α₁, β₁, α₂, β₂)`!
          conv_lhs =>
            arg 2; ext α₂
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β₁ _ => ?_
          refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun β₂ _ => ?_
          by_cases h1 : (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ <;>
            by_cases h2 : (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]
            simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
              RingHom.id_apply, Complex.ofReal_mul]
            ring
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
            simp
          · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
          · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
        simp_rw [htermW]
        -- Pull `(α₁, β₁, α₂, β₂)` outside `(μ, δ)`!
        have hswap4 : ∀ (f : (σ →₀ ℕ) → (σ →₀ ℕ) → (σ →₀ ℕ) → (σ →₀ ℕ) → (σ →₀ ℕ) → ℂ),
            (∑ δ ∈ box, ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
              f δ α₁ β₁ α₂ β₂) =
            ∑ α₁ ∈ P.support, ∑ β₁ ∈ Q.support, ∑ α₂ ∈ P.support, ∑ β₂ ∈ Q.support,
              ∑ δ ∈ box, f δ α₁ β₁ α₂ β₂ := fun f => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₂ _ => ?_
          exact Finset.sum_comm
        simp_rw [hswap4]
      rw [hRHS_expand]
      refine Finset.sum_congr rfl fun α₁ hα₁ => Finset.sum_congr rfl fun β₁ hβ₁ =>
        Finset.sum_congr rfl fun α₂ hα₂ => Finset.sum_congr rfl fun β₂ hβ₂ => ?_
      by_cases heq : α₁ + β₁ = α₂ + β₂
      · rw [ite_eq_left heq]
        -- For each `μ`, there is a unique `δ` with `δ + α₂ = β₁ + μ` (namely `δ i = β₁ i + μ i - α₂ i`),
        -- and the sum over `μ` factors coordinatewise into `∏ i, vandermonde_fact_1d`!
        have hinner : ∑ μ ∈ box, ∑ δ ∈ box,
            (if (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ ∧ (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁ then
              ((((multiFact δ : ℝ) / (multiFact μ : ℝ)) *
                ((∏ i, ((α₂ i).factorial : ℝ) / ((α₂ i - μ i).factorial : ℝ)) *
                 (∏ i, ((β₁ i).factorial : ℝ) / ((δ i).factorial : ℝ))) *
                ((∏ i, ((α₁ i).factorial : ℝ) / ((α₁ i - μ i).factorial : ℝ)) *
                 (∏ i, ((β₂ i).factorial : ℝ) / ((δ i).factorial : ℝ))) : ℝ) : ℂ)
            else 0) = ((multiFact (α₁ + β₁) : ℝ) : ℂ) := by
          have hreal : (∑ μ ∈ box, ∑ δ ∈ box,
              if (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ ∧ (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁ then
                ((multiFact δ : ℝ) / (multiFact μ : ℝ)) *
                ((∏ i, ((α₂ i).factorial : ℝ) / ((α₂ i - μ i).factorial : ℝ)) *
                 (∏ i, ((β₁ i).factorial : ℝ) / ((δ i).factorial : ℝ))) *
                ((∏ i, ((α₁ i).factorial : ℝ) / ((α₁ i - μ i).factorial : ℝ)) *
                 (∏ i, ((β₂ i).factorial : ℝ) / ((δ i).factorial : ℝ)))
              else 0) = (multiFact (α₁ + β₁) : ℝ) := by
            -- Collapse `δ` sum for each `μ`
            have hδ_sum : ∀ μ ∈ box,
                (∑ δ ∈ box,
                  if (∀ i, μ i ≤ α₂ i) ∧ β₁ + μ = δ + α₂ ∧ (∀ i, μ i ≤ α₁ i) ∧ β₂ + μ = δ + α₁ then
                    ((multiFact δ : ℝ) / (multiFact μ : ℝ)) *
                    ((∏ i, ((α₂ i).factorial : ℝ) / ((α₂ i - μ i).factorial : ℝ)) *
                     (∏ i, ((β₁ i).factorial : ℝ) / ((δ i).factorial : ℝ))) *
                    ((∏ i, ((α₁ i).factorial : ℝ) / ((α₁ i - μ i).factorial : ℝ)) *
                     (∏ i, ((β₂ i).factorial : ℝ) / ((δ i).factorial : ℝ)))
                  else 0) =
                if (∀ i, μ i ≤ min (α₁ i) (α₂ i)) ∧ (∀ i, α₂ i ≤ β₁ i + μ i) then
                  ∏ i : σ, (((α₁ i).factorial * (α₂ i).factorial * (β₁ i).factorial * (β₂ i).factorial : ℕ) : ℝ) /
                    (((μ i).factorial * (α₁ i - μ i).factorial * (α₂ i - μ i).factorial *
                      (β₁ i + μ i - α₂ i).factorial : ℕ) : ℝ)
                else 0 := by
              intro μ _
              by_cases hcond : (∀ i, μ i ≤ min (α₁ i) (α₂ i)) ∧ (∀ i, α₂ i ≤ β₁ i + μ i)
              · rw [ite_eq_left hcond]
                let δ₀ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => β₁ i + μ i - α₂ i
                have hδ₀_at : ∀ i : σ, δ₀ i = β₁ i + μ i - α₂ i := fun _ => rfl
                have hδ₀_box : δ₀ ∈ box := hmem_box δ₀ fun i => by
                  have h1 : β₁ i ≤ B := hQ_box β₁ hβ₁ i
                  have h2 : μ i ≤ α₂ i := (hcond.1 i).trans (min_le_right _ _)
                  rw [hδ₀_at i]
                  omega
                have hδ₀_eq2 : β₁ + μ = δ₀ + α₂ := by
                  ext i; simp only [Finsupp.add_apply, hδ₀_at i]
                  have := hcond.2 i; omega
                have hδ₀_eq1 : β₂ + μ = δ₀ + α₁ := by
                  ext i
                  have hi := DFunLike.congr_fun heq i
                  simp only [Finsupp.add_apply, hδ₀_at i] at hi ⊢
                  have := hcond.2 i; omega
                rw [Finset.sum_eq_single δ₀]
                · rw [ite_eq_left ⟨fun i => (hcond.1 i).trans (min_le_right _ _), hδ₀_eq2,
                    fun i => (hcond.1 i).trans (min_le_left _ _), hδ₀_eq1⟩]
                  dsimp only [multiFact]
                  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
                  simp_rw [← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ => ?_
                  rw [hδ₀_at i]
                  have hd_ne : ((β₁ i + μ i - α₂ i).factorial : ℝ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
                  push_cast
                  field_simp [hd_ne]
                · intro δ _ hne
                  rw [ite_eq_right]
                  rintro ⟨_, h2, _, _⟩
                  apply hne
                  ext i
                  have hi := DFunLike.congr_fun h2 i
                  simp only [Finsupp.add_apply, hδ₀_at i] at hi ⊢
                  omega
                · intro hnot; exact (hnot hδ₀_box).elim
              · rw [ite_eq_right hcond]
                refine Finset.sum_eq_zero fun δ _ => ?_
                rw [ite_eq_right]
                rintro ⟨h1, h2, h3, _⟩
                apply hcond
                refine ⟨fun i => le_min (h3 i) (h1 i), fun i => ?_⟩
                have hi := DFunLike.congr_fun h2 i
                simp only [Finsupp.add_apply] at hi; omega
            rw [Finset.sum_congr rfl hδ_sum]
            -- Rewrite sum over `μ ∈ box` with `∀ i, μ i ≤ min (α₁ i) (α₂ i)` as `Fintype.piFinset` product!
            let boxMin := Fintype.piFinset fun i : σ => Finset.range (min (α₁ i) (α₂ i) + 1)
            have hsub_min : boxMin.image Finsupp.equivFunOnFinite.symm ⊆ box := by
              intro μ hμ
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hμ
              refine hmem_box _ fun i => ?_
              have hfi : f i ≤ min (α₁ i) (α₂ i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
              have h1 := hP_box α₁ hα₁ i
              change f i ≤ B
              exact (hfi.trans (min_le_left _ _)).trans h1
            rw [← Finset.sum_subset hsub_min (fun μ _ hnot => by
              rw [ite_eq_right]
              rintro ⟨h1, _⟩
              apply hnot
              refine Finset.mem_image.mpr ⟨fun i => μ i, Fintype.mem_piFinset.mpr fun i =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 i)), ?_⟩
              ext i; simp)]
            rw [Finset.sum_image (fun f₁ _ f₂ _ h => Finsupp.equivFunOnFinite.symm.injective h)]
            have hfactor : ∀ f ∈ boxMin,
                (if (∀ i, (Finsupp.equivFunOnFinite.symm f) i ≤ min (α₁ i) (α₂ i)) ∧
                    (∀ i, α₂ i ≤ β₁ i + (Finsupp.equivFunOnFinite.symm f) i) then
                  ∏ i : σ, (((α₁ i).factorial * (α₂ i).factorial * (β₁ i).factorial * (β₂ i).factorial : ℕ) : ℝ) /
                    ((((Finsupp.equivFunOnFinite.symm f) i).factorial *
                      (α₁ i - (Finsupp.equivFunOnFinite.symm f) i).factorial *
                      (α₂ i - (Finsupp.equivFunOnFinite.symm f) i).factorial *
                      (β₁ i + (Finsupp.equivFunOnFinite.symm f) i - α₂ i).factorial : ℕ) : ℝ)
                else 0) =
                ∏ i : σ, if α₂ i ≤ β₁ i + f i then
                  (((α₁ i).factorial * (α₂ i).factorial * (β₁ i).factorial * (β₂ i).factorial : ℕ) : ℝ) /
                    (((f i).factorial * (α₁ i - f i).factorial * (α₂ i - f i).factorial *
                      (β₁ i + f i - α₂ i).factorial : ℕ) : ℝ)
                else 0 := fun f hf => by
              have hle : ∀ i, f i ≤ min (α₁ i) (α₂ i) := fun i =>
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf i))
              by_cases hall : ∀ i, α₂ i ≤ β₁ i + f i
              · rw [ite_eq_left ⟨by simpa using hle, by simpa using hall⟩]
                refine Finset.prod_congr rfl fun i _ => ?_
                simp [hall i]
              · rw [ite_eq_right (fun h => hall (by simpa using h.2))]
                push Not at hall
                obtain ⟨i₀, hi₀⟩ := hall
                symm
                refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
                rw [ite_eq_right (not_le.mpr hi₀)]
            rw [Finset.sum_congr rfl hfactor]
            dsimp only [boxMin]
            rw [← Finset.prod_univ_sum (f := fun i k =>
              if α₂ i ≤ β₁ i + k then
                (((α₁ i).factorial * (α₂ i).factorial * (β₁ i).factorial * (β₂ i).factorial : ℕ) : ℝ) /
                  (((k).factorial * (α₁ i - k).factorial * (α₂ i - k).factorial *
                    (β₁ i + k - α₂ i).factorial : ℕ) : ℝ)
              else 0)]
            dsimp only [multiFact]
            rw [Nat.cast_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : α₁ i + β₁ i = α₂ i + β₂ i := DFunLike.congr_fun heq i
            exact vandermonde_fact_1d (α₁ i) (β₁ i) (α₂ i) (β₂ i) hi
          rw [← hreal, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          split_ifs <;> simp
        rw [← hinner, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        split_ifs <;> simp
      · rw [ite_eq_right heq]
        symm
        refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun δ _ => ?_
        rw [ite_eq_right]
        rintro ⟨_, h1, _, h2⟩
        apply heq
        ext i
        have hi1 := DFunLike.congr_fun h1 i
        have hi2 := DFunLike.congr_fun h2 i
        simp only [Finsupp.add_apply] at hi1 hi2 ⊢
        omega
    have hR : ((∑ μ ∈ box, ∑ δ ∈ box, ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 : ℝ) : ℂ) =
        ∑ μ ∈ box, ∑ δ ∈ box,
          (((multiFact δ : ℝ) / (multiFact μ : ℝ) : ℝ) : ℂ) * (W μ δ * starRingEnd ℂ (W μ δ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.mul_conj']
    exact Complex.ofReal_injective (hC.trans hR.symm)
  -- Keep ONLY `μ ∈ P.support`, `δ ∈ Q.support`: by homogeneity of `P`, `W μ δ = (multiFact μ) * conj(P_μ) * Q_δ`!
  rw [hW_id]
  have hP_sub : P.support ⊆ box := fun μ hμ => hmem_box μ (hP_box μ hμ)
  have hQ_sub : Q.support ⊆ box := fun δ hδ => hmem_box δ (hQ_box δ hδ)
  have hnonneg : ∀ μ δ, 0 ≤ ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 := fun μ δ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hW_diag : ∀ μ ∈ P.support, ∀ δ ∈ Q.support,
      ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 =
        ((multiFact μ : ℝ) * ‖P.coeff μ‖ ^ 2) * ((multiFact δ : ℝ) * ‖Q.coeff δ‖ ^ 2) := by
    intro μ hμ δ hδ
    have hμ_deg : ∑ i : σ, μ i = d₁ := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hμ)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hW_val : W μ δ = ((multiFact μ : ℝ) : ℂ) * starRingEnd ℂ (P.coeff μ) * Q.coeff δ := by
      dsimp only [W]
      rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single δ]
        · rw [ite_eq_left ⟨fun _ => le_rfl, rfl⟩]
          congr 2
          dsimp only [multiFact]
          rw [Nat.cast_prod]
          have h1 : ∀ i : σ, ((μ i).factorial : ℝ) / ((μ i - μ i).factorial : ℝ) = ((μ i).factorial : ℝ) := by
            intro i; simp
          have h2 : ∀ i : σ, ((δ i).factorial : ℝ) / ((δ i).factorial : ℝ) = 1 := fun i =>
            div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_congr rfl fun i _ => h2 i,
            Finset.prod_const_one, mul_one]
        · intro β _ hne
          rw [ite_eq_right]
          rintro ⟨_, hadd⟩
          exact hne (add_right_cancel hadd)
        · intro hnot; exact (hnot hδ).elim
      · intro α hα hne
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [ite_eq_right]
        rintro ⟨hle, _⟩
        apply hne
        have hα_deg : ∑ i : σ, α i = d₁ := by
          have hw := hP (MvPolynomial.mem_support_iff.mp hα)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
        ext i
        by_contra hne_i
        have hlt_i : μ i < α i := lt_of_le_of_ne (hle i) (Ne.symm hne_i)
        have hlt_sum : ∑ j : σ, μ j < ∑ j : σ, α j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt_i⟩
        omega
      · intro hnot; exact (hnot hμ).elim
    rw [hW_val, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Complex.norm_conj]
    have hμ_ne : (multiFact μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_pos μ).ne'
    field_simp [hμ_ne]
  calc fischerSq P * fischerSq Q
      = ∑ μ ∈ P.support, ∑ δ ∈ Q.support,
          ((multiFact μ : ℝ) * ‖P.coeff μ‖ ^ 2) * ((multiFact δ : ℝ) * ‖Q.coeff δ‖ ^ 2) := by
          rw [fischerSq, fischerSq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [Finset.mul_sum]
    _ = ∑ μ ∈ P.support, ∑ δ ∈ Q.support, ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 :=
          Finset.sum_congr rfl fun μ hμ => Finset.sum_congr rfl fun δ hδ => (hW_diag μ hμ δ hδ).symm
    _ ≤ ∑ μ ∈ P.support, ∑ δ ∈ box, ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun δ _ _ => hnonneg μ δ
    _ ≤ ∑ μ ∈ box, ∑ δ ∈ box, ((multiFact δ : ℝ) / (multiFact μ : ℝ)) * ‖W μ δ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun μ _ _ => Finset.sum_nonneg fun δ _ => hnonneg μ δ

/-! ### Multinomial Comparison Between `fischerSq` and `l1Norm` -/

lemma multiFact_le_factorial_sum {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) :
    multiFact e ≤ (∑ i : σ, e i).factorial := by
  classical
  have hgen : ∀ s : Finset σ, (∏ i ∈ s, (e i).factorial) ≤ (∑ i ∈ s, e i).factorial := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      calc (e a).factorial * ∏ i ∈ s, (e i).factorial
          ≤ (e a).factorial * (∑ i ∈ s, e i).factorial := Nat.mul_le_mul_left _ ih
        _ ≤ (e a + ∑ i ∈ s, e i).factorial := by
            have h := Nat.add_choose_mul_factorial_mul_factorial (e a) (∑ i ∈ s, e i)
            have hc : 1 ≤ (e a + ∑ i ∈ s, e i).choose (∑ i ∈ s, e i) :=
              Nat.choose_pos (Nat.le_add_left _ _)
            nlinarith
  exact hgen Finset.univ

lemma factorial_sum_le_card_pow_mul_multiFact {σ : Type*} [Fintype σ] (e : σ →₀ ℕ) :
    (∑ i : σ, e i).factorial ≤ (Fintype.card σ) ^ (∑ i : σ, e i) * multiFact e := by
  classical
  have hgen : ∀ s : Finset σ,
      (∑ i ∈ s, e i).factorial ≤ s.card ^ (∑ i ∈ s, e i) * ∏ i ∈ s, (e i).factorial := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set m := e a
      set n := ∑ i ∈ s, e i
      set k := s.card
      have hchoose : (m + n).choose m * k ^ n ≤ (k + 1) ^ (m + n) := by
        rw [add_comm k 1, add_pow]
        have hmem : m ∈ Finset.range (m + n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun j => 1 ^ j * k ^ (m + n - j) * (m + n).choose j)
          (fun _ _ => Nat.zero_le _) hmem
        simp only [one_pow, one_mul, Nat.add_sub_cancel_left] at hle
        simpa [mul_comm] using hle
      have hfact : (m + n).factorial = (m + n).choose m * m.factorial * n.factorial := by
        have h := Nat.add_choose_mul_factorial_mul_factorial n m
        rw [add_comm n m] at h
        linarith
      calc (m + n).factorial
          = (m + n).choose m * m.factorial * n.factorial := hfact
        _ ≤ (m + n).choose m * m.factorial * (k ^ n * ∏ i ∈ s, (e i).factorial) :=
            Nat.mul_le_mul_left _ ih
        _ = ((m + n).choose m * k ^ n) * (m.factorial * ∏ i ∈ s, (e i).factorial) := by ring
        _ ≤ (k + 1) ^ (m + n) * (m.factorial * ∏ i ∈ s, (e i).factorial) :=
            Nat.mul_le_mul_right _ hchoose
  simpa [multiFact] using hgen Finset.univ

lemma support_card_le_of_isHomogeneous {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous d) :
    P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm
  have hsub : P.support ⊆ box := by
    intro e he
    have hdeg : ∑ i : σ, e i = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    refine Finset.mem_image.mpr ⟨fun i => e i, Fintype.mem_piFinset.mpr fun i => ?_, by ext i; simp⟩
    have hi : e i ≤ d := hdeg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  calc P.support.card
      ≤ box.card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card := Finset.card_image_le
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

lemma fischerSq_le_factorial_mul_l1Norm_sq {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous d) :
    fischerSq P ≤ (d.factorial : ℝ) * (l1Norm P) ^ 2 := by
  have h1 : fischerSq P ≤ (d.factorial : ℝ) * ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2 := by
    rw [fischerSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hdeg : ∑ i : σ, e i = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hmf : (multiFact e : ℝ) ≤ (d.factorial : ℝ) := by
      exact_mod_cast (hdeg ▸ multiFact_le_factorial_sum e)
    exact mul_le_mul_of_nonneg_right hmf (sq_nonneg _)
  have h2 : ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2 ≤ (l1Norm P) ^ 2 := by
    rw [l1Norm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => norm_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have h0 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 : ∀ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        (s.card : ℝ) * (f a) ^ 2 - 2 * f a * ∑ b ∈ s, f b + ∑ b ∈ s, (f b) ^ 2 := fun a _ => by
      have hsq : ∀ b ∈ s, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * f a * f b + (f b) ^ 2 :=
        fun b _ => by ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

lemma factorial_mul_l1Norm_sq_le_fischerSq {σ : Type*} [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous d) :
    (d.factorial : ℝ) * (l1Norm P) ^ 2 ≤
      (((d + 1) ^ Fintype.card σ * (Fintype.card σ) ^ d : ℕ) : ℝ) * fischerSq P := by
  have hcs : (l1Norm P) ^ 2 ≤ (P.support.card : ℝ) * ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2 := by
    rw [l1Norm]
    exact sq_sum_le_card_mul_sum_sq_real P.support (fun e => ‖P.coeff e‖)
  have hcard : (P.support.card : ℝ) ≤ ((d + 1) ^ Fintype.card σ : ℕ) := by
    exact_mod_cast support_card_le_of_isHomogeneous hP
  have hmf : (d.factorial : ℝ) * ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2 ≤
      ((Fintype.card σ) ^ d : ℕ) * fischerSq P := by
    rw [fischerSq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hdeg : ∑ i : σ, e i = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    have hnat : d.factorial ≤ (Fintype.card σ) ^ d * multiFact e :=
      hdeg ▸ factorial_sum_le_card_pow_mul_multiFact e
    have hr : (d.factorial : ℝ) ≤ ((Fintype.card σ) ^ d : ℕ) * (multiFact e : ℝ) := by
      exact_mod_cast hnat
    calc (d.factorial : ℝ) * ‖P.coeff e‖ ^ 2
        ≤ (((Fintype.card σ) ^ d : ℕ) * (multiFact e : ℝ)) * ‖P.coeff e‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = ((Fintype.card σ) ^ d : ℕ) * ((multiFact e : ℝ) * ‖P.coeff e‖ ^ 2) := by ring
  calc (d.factorial : ℝ) * (l1Norm P) ^ 2
      ≤ (d.factorial : ℝ) * ((P.support.card : ℝ) * ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
    _ = (P.support.card : ℝ) * ((d.factorial : ℝ) * ∑ e ∈ P.support, ‖P.coeff e‖ ^ 2) := by ring
    _ ≤ ((d + 1) ^ Fintype.card σ : ℕ) * (((Fintype.card σ) ^ d : ℕ) * fischerSq P) := by
        exact mul_le_mul hcard hmf
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          (Nat.cast_nonneg _)
    _ = (((d + 1) ^ Fintype.card σ * (Fintype.card σ) ^ d : ℕ) : ℝ) * fischerSq P := by
        push_cast; ring

lemma fischerSq_prod_ge {ι σ : Type*} [Fintype σ] (s : Finset ι)
    (F : ι → MvPolynomial σ ℂ) (d : ι → ℕ)
    (hF : ∀ i ∈ s, (F i).IsHomogeneous (d i)) :
    ∏ i ∈ s, fischerSq (F i) ≤ fischerSq (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : (1 : MvPolynomial σ ℂ) = MvPolynomial.C 1 := by simp
    rw [h1, fischerSq_C]
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haH : (F a).IsHomogeneous (d a) := hF a (Finset.mem_insert_self a s)
    have hsH : ∀ i ∈ s, (F i).IsHomogeneous (d i) := fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)
    calc fischerSq (F a) * ∏ i ∈ s, fischerSq (F i)
        ≤ fischerSq (F a) * fischerSq (∏ i ∈ s, F i) :=
          mul_le_mul_of_nonneg_left (ih hsH) (fischerSq_nonneg _)
      _ ≤ fischerSq (F a * ∏ i ∈ s, F i) := fischerSq_mul_ge haH

lemma fischerSq_C_mul {σ : Type*} [Fintype σ] (c : ℂ) (P : MvPolynomial σ ℂ) :
    fischerSq (MvPolynomial.C c * P) = ‖c‖ ^ 2 * fischerSq P := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [fischerSq]
  · have hsupp : (MvPolynomial.C c * P).support = P.support := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
      exact and_iff_right hc
    rw [fischerSq, hsupp, fischerSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.coeff_C_mul, norm_mul, mul_pow]
    ring

private lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

/-- Product height lower bound for a factorization `R = C a * ∏ i ∈ s, F i` of homogeneous polynomials.
With `N = Fintype.card σ` and `D = ∑ i ∈ s, d i`, we have
`‖a‖ * ∏ i ∈ s, l1Norm (F i) ≤ ((2 ^ N * max N 1 * (D + 1)) ^ D : ℝ) * l1Norm R`. -/
lemma l1Norm_prod_le_of_eq_C_mul_prod {ι σ : Type*} [Fintype σ] (s : Finset ι)
    (a : ℂ) (F : ι → MvPolynomial σ ℂ) (d : ι → ℕ)
    (hF : ∀ i ∈ s, (F i).IsHomogeneous (d i)) :
    ‖a‖ * ∏ i ∈ s, l1Norm (F i) ≤
      (((2 ^ Fintype.card σ * max (Fintype.card σ) 1 * (∑ i ∈ s, d i + 1)) ^ (∑ i ∈ s, d i) : ℕ) : ℝ) *
        l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i) := by
  set N := Fintype.card σ
  set D := ∑ i ∈ s, d i
  set Cnat : ℕ := (2 ^ N * max N 1 * (D + 1)) ^ D
  have hprod_hom : (∏ i ∈ s, F i).IsHomogeneous D := by
    classical
    dsimp only [D]
    clear Cnat D
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one σ ℂ
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact (hF x (Finset.mem_insert_self x t)).mul
        (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
  have hR_hom : (MvPolynomial.C a * ∏ i ∈ s, F i).IsHomogeneous D := by
    simpa using (MvPolynomial.isHomogeneous_C σ a).mul hprod_hom
  -- Compare squares via `fischerSq_prod_ge`
  have hsq : (‖a‖ * ∏ i ∈ s, l1Norm (F i)) ^ 2 ≤
      ((Cnat : ℝ) * l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2 := by
    have hprod_fact : (1 : ℝ) ≤ ∏ i ∈ s, ((d i).factorial : ℝ) :=
      real_one_le_prod s _ fun i _ => by exact_mod_cast Nat.factorial_pos (d i)
    have h1 : (∏ i ∈ s, l1Norm (F i)) ^ 2 ≤
        ∏ i ∈ s, (((d i + 1) ^ N * N ^ (d i) : ℕ) : ℝ) * fischerSq (F i) := by
      rw [← Finset.prod_pow]
      calc ∏ i ∈ s, (l1Norm (F i)) ^ 2
          ≤ (∏ i ∈ s, ((d i).factorial : ℝ)) * ∏ i ∈ s, (l1Norm (F i)) ^ 2 :=
            le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => sq_nonneg _) hprod_fact
        _ = ∏ i ∈ s, ((d i).factorial : ℝ) * (l1Norm (F i)) ^ 2 := by rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ i ∈ s, (((d i + 1) ^ N * N ^ (d i) : ℕ) : ℝ) * fischerSq (F i) :=
            real_prod_le_prod s _ _
              (fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
              (fun i hi => factorial_mul_l1Norm_sq_le_fischerSq (hF i hi))
    have hconst_prod :
        ∏ i ∈ s, (((d i + 1) ^ N * N ^ (d i) : ℕ) : ℝ) ≤ (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) := by
      have hnat : ∏ i ∈ s, ((d i + 1) ^ N * N ^ (d i)) ≤ (2 ^ N * max N 1) ^ D := by
        calc ∏ i ∈ s, ((d i + 1) ^ N * N ^ (d i))
            ≤ ∏ i ∈ s, ((2 ^ (d i)) ^ N * (max N 1) ^ (d i)) := by
              refine Finset.prod_le_prod fun i _ => ?_
              exact Nat.mul_le_mul (Nat.pow_le_pow_left (nat_succ_le_two_pow (d i)) N)
                (Nat.pow_le_pow_left (le_max_left N 1) (d i))
          _ = ∏ i ∈ s, (2 ^ N * max N 1) ^ (d i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← pow_mul, mul_comm (d i) N, pow_mul, ← mul_pow]
          _ = (2 ^ N * max N 1) ^ D := by rw [Finset.prod_pow_eq_pow_sum]
      exact_mod_cast hnat
    have hfactD : (D.factorial : ℝ) ≤ (((D + 1) ^ D : ℕ) : ℝ) := by
      have hnat : D.factorial ≤ (D + 1) ^ D := by
        calc D.factorial ≤ D ^ D := Nat.factorial_le_pow D
          _ ≤ (D + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ D) D
      exact_mod_cast hnat
    have hCnat_le : (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) * (((D + 1) ^ D : ℕ) : ℝ) ≤ (Cnat : ℝ) ^ 2 := by
      have h1_le : (1 : ℝ) ≤ (Cnat : ℝ) := by
        have hpos : 1 ≤ Cnat := Nat.one_le_pow _ _ (by positivity)
        exact_mod_cast hpos
      have heq : (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) * (((D + 1) ^ D : ℕ) : ℝ) = (Cnat : ℝ) := by
        dsimp only [Cnat]
        rw [← Nat.cast_mul, ← mul_pow]
      rw [heq, sq]
      exact le_mul_of_one_le_right (by positivity) h1_le
    calc (‖a‖ * ∏ i ∈ s, l1Norm (F i)) ^ 2
        = ‖a‖ ^ 2 * (∏ i ∈ s, l1Norm (F i)) ^ 2 := by ring
      _ ≤ ‖a‖ ^ 2 * (∏ i ∈ s, (((d i + 1) ^ N * N ^ (d i) : ℕ) : ℝ) * fischerSq (F i)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (∏ i ∈ s, (((d i + 1) ^ N * N ^ (d i) : ℕ) : ℝ)) *
            (‖a‖ ^ 2 * ∏ i ∈ s, fischerSq (F i)) := by
          rw [Finset.prod_mul_distrib]; ring
      _ ≤ (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) * (‖a‖ ^ 2 * fischerSq (∏ i ∈ s, F i)) := by
          refine mul_le_mul hconst_prod
            (mul_le_mul_of_nonneg_left (fischerSq_prod_ge s F d hF) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => fischerSq_nonneg _))
            (Nat.cast_nonneg _)
      _ = (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) * fischerSq (MvPolynomial.C a * ∏ i ∈ s, F i) := by
          rw [fischerSq_C_mul]
      _ ≤ (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) *
            ((D.factorial : ℝ) * (l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2) :=
          mul_le_mul_of_nonneg_left (fischerSq_le_factorial_mul_l1Norm_sq hR_hom) (Nat.cast_nonneg _)
      _ ≤ (((2 ^ N * max N 1) ^ D : ℕ) : ℝ) *
            ((((D + 1) ^ D : ℕ) : ℝ) * (l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfactD (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = ((((2 ^ N * max N 1) ^ D : ℕ) : ℝ) * (((D + 1) ^ D : ℕ) : ℝ)) *
            (l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2 := by ring
      _ ≤ (Cnat : ℝ) ^ 2 * (l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2 :=
          mul_le_mul_of_nonneg_right hCnat_le (sq_nonneg _)
      _ = ((Cnat : ℝ) * l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i)) ^ 2 := by ring
  have hL_nn : 0 ≤ ‖a‖ * ∏ i ∈ s, l1Norm (F i) :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => l1Norm_nonneg _)
  have hR_nn : 0 ≤ (Cnat : ℝ) * l1Norm (MvPolynomial.C a * ∏ i ∈ s, F i) :=
    mul_nonneg (Nat.cast_nonneg _) (l1Norm_nonneg _)
  nlinarith

/-! ### Finite Discrete Parseval Bound on Roots of Unity -/

/-- Primitive `B`-th root of unity `exp(2πi / B)`. -/
noncomputable def rootOfUnity (B : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (B : ℂ))

lemma norm_rootOfUnity_pow (B k : ℕ) : ‖(rootOfUnity B) ^ k‖ = 1 := by
  rw [norm_pow, rootOfUnity]
  have h : (2 * Real.pi * Complex.I / (B : ℂ)) = ((2 * Real.pi / (B : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma sum_rootsOfUnity_orthog {B : ℕ} (hB : 0 < B) {a b : ℕ} (ha : a < B) (hb : b < B) :
    ∑ r : Fin B, (rootOfUnity B ^ (r : ℕ)) ^ a * starRingEnd ℂ ((rootOfUnity B ^ (r : ℕ)) ^ b) =
      if a = b then (B : ℂ) else 0 := by
  set w : ℂ := Complex.exp (((2 * Real.pi * ((a : ℤ) - (b : ℤ)) / (B : ℝ) : ℝ) : ℂ) * Complex.I)
  have hterm : ∀ r : Fin B,
      (rootOfUnity B ^ (r : ℕ)) ^ a * starRingEnd ℂ ((rootOfUnity B ^ (r : ℕ)) ^ b) = w ^ (r : ℕ) := by
    intro r
    rw [rootOfUnity, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_natCast, Int.cast_natCast]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun r => w ^ r) B]
  by_cases hab : a = b
  · subst hab
    have hw1 : w = 1 := by simp [w]
    rw [ite_eq_left rfl, hw1]
    simp
  · rw [ite_eq_right hab]
    have hwB : w ^ B = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (B : ℂ) * (((2 * Real.pi * ((a : ℤ) - (b : ℤ)) / (B : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
        push_cast
        field_simp [hB0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hre : (2 * Real.pi * ((a : ℤ) - (b : ℤ)) / (B : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have hI : (((2 * Real.pi * ((a : ℤ) - (b : ℤ)) / (B : ℝ) : ℝ) : ℂ) * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          simpa [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hk
        have := mul_right_cancel₀ Complex.I_ne_zero hI
        exact Complex.ofReal_injective this
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hBr : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
      have hint_r : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) = (k : ℝ) * (B : ℝ) := by
        have h1' : (2 * Real.pi) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) =
            (2 * Real.pi) * ((k : ℝ) * (B : ℝ)) := by
          have hmul := congrArg (· * (B : ℝ)) hre
          rw [div_mul_cancel₀ _ hBr] at hmul
          push_cast at hmul ⊢
          linarith
        exact mul_left_cancel₀ h2pi h1'
      have hint : (a : ℤ) - (b : ℤ) = k * (B : ℤ) := by exact_mod_cast hint_r
      have hlt : |(a : ℤ) - (b : ℤ)| < (B : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      have hne0 : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hint; exact hne0 hint
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      have habs : |(a : ℤ) - (b : ℤ)| = |k| * (B : ℤ) := by
        rw [hint, abs_mul, abs_of_pos (Int.natCast_pos.mpr hB)]
      nlinarith
    rw [geom_sum_eq hw_ne, hwB, sub_self, zero_div]

/-- Finite discrete Parseval coefficient bound: if `∀ e ∈ P.support, ∀ i, e i < B` and
`‖eval (fun i => ζ ^ (r i)) P‖ ≤ M` for all `r : σ → Fin B`, then every coefficient satisfies
`‖P.coeff e₀‖ ≤ M`. -/
lemma norm_coeff_le_sup_rootsOfUnity {σ : Type*} [Fintype σ] {B : ℕ} (hB : 0 < B)
    (P : MvPolynomial σ ℂ) (hdeg : ∀ e ∈ P.support, ∀ i : σ, e i < B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ r : σ → Fin B, ‖MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P‖ ≤ M)
    (e₀ : σ →₀ ℕ) : ‖P.coeff e₀‖ ≤ M := by
  classical
  by_cases he₀ : e₀ ∈ P.support
  · have he₀_lt : ∀ i : σ, e₀ i < B := hdeg e₀ he₀
    have hid : ((B : ℂ) ^ Fintype.card σ) * P.coeff e₀ =
        ∑ r : σ → Fin B,
          MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P *
            starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i)) := by
      have hexp : ∀ r : σ → Fin B,
          MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P =
            ∑ e ∈ P.support, P.coeff e * ∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e i) := fun r => by
        rw [MvPolynomial.eval_eq']
      simp_rw [hexp, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single e₀]
      · simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [mul_comm]
        congr 1
        have hprod_sum :
            (∑ r : σ → Fin B,
              (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i)) *
                starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i))) =
            ∏ i : σ, ∑ k : Fin B,
              (rootOfUnity B ^ (k : ℕ)) ^ (e₀ i) * starRingEnd ℂ ((rootOfUnity B ^ (k : ℕ)) ^ (e₀ i)) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_prod, ← Finset.prod_mul_distrib]
        rw [hprod_sum]
        have h1 : ∀ i : σ,
            (∑ k : Fin B, (rootOfUnity B ^ (k : ℕ)) ^ (e₀ i) *
              starRingEnd ℂ ((rootOfUnity B ^ (k : ℕ)) ^ (e₀ i))) = (B : ℂ) := fun i => by
          rw [sum_rootsOfUnity_orthog hB (he₀_lt i) (he₀_lt i), ite_eq_left rfl]
        rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ]
      · intro e he hne
        simp_rw [mul_assoc, ← Finset.mul_sum]
        suffices h0 : (∑ r : σ → Fin B,
            (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e i)) *
              starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i))) = 0 by
          rw [h0, mul_zero]
        have hprod_sum :
            (∑ r : σ → Fin B,
              (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e i)) *
                starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i))) =
            ∏ i : σ, ∑ k : Fin B,
              (rootOfUnity B ^ (k : ℕ)) ^ (e i) * starRingEnd ℂ ((rootOfUnity B ^ (k : ℕ)) ^ (e₀ i)) := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_prod, ← Finset.prod_mul_distrib]
        rw [hprod_sum]
        have hex : ∃ i : σ, e i ≠ e₀ i := by
          by_contra hall
          push Not at hall
          exact hne (Finsupp.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [sum_rootsOfUnity_orthog hB (hdeg e he i₀) (he₀_lt i₀), ite_eq_right hi₀]
      · intro hnot; exact (hnot he₀).elim
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hid
    simp only [norm_mul, norm_pow, Complex.norm_natCast] at hnorm
    have hle : ((B : ℝ) ^ Fintype.card σ) * ‖P.coeff e₀‖ ≤ ((B : ℝ) ^ Fintype.card σ) * M := by
      rw [hnorm]
      calc ‖∑ r : σ → Fin B, MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P *
              starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i))‖
          ≤ ∑ r : σ → Fin B, ‖MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P *
              starRingEnd ℂ (∏ i : σ, (rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i))‖ := norm_sum_le _ _
        _ ≤ ∑ _r : σ → Fin B, M := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul, Complex.norm_conj, norm_prod]
            have h1 : ∏ i : σ, ‖(rootOfUnity B ^ (r i : ℕ)) ^ (e₀ i)‖ = 1 := by
              refine Finset.prod_eq_one fun i _ => ?_
              rw [← pow_mul, norm_rootOfUnity_pow]
            rw [h1, mul_one]
            exact hbound r
        _ = ((B : ℝ) ^ Fintype.card σ) * M := by
            simp [Finset.card_univ, Fintype.card_fin]
    have hBpos : (0 : ℝ) < (B : ℝ) ^ Fintype.card σ := by positivity
    exact le_of_mul_le_mul_left hle hBpos
  · rw [Finsupp.notMem_support_iff.mp he₀, norm_zero]
    exact hM

lemma l1Norm_le_of_sup_rootsOfUnity {σ : Type*} [Fintype σ] {B : ℕ} (hB : 0 < B)
    (P : MvPolynomial σ ℂ) (hdeg : ∀ e ∈ P.support, ∀ i : σ, e i < B)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ r : σ → Fin B, ‖MvPolynomial.eval (fun i => rootOfUnity B ^ (r i : ℕ)) P‖ ≤ M) :
    l1Norm P ≤ ((B : ℝ) ^ Fintype.card σ) * M := by
  classical
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun _ : σ => Finset.range B).image Finsupp.equivFunOnFinite.symm
  have hsub : P.support ⊆ box := by
    intro e he
    refine Finset.mem_image.mpr ⟨fun i => e i, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (hdeg e he i), by ext i; simp⟩
  have hcard : P.support.card ≤ B ^ Fintype.card σ := by
    calc P.support.card ≤ box.card := Finset.card_le_card hsub
      _ ≤ (Fintype.piFinset fun _ : σ => Finset.range B).card := Finset.card_image_le
      _ = B ^ Fintype.card σ := by simp [Fintype.card_piFinset]
  calc l1Norm P
      ≤ ∑ _e ∈ P.support, M :=
        Finset.sum_le_sum fun e _ => norm_coeff_le_sup_rootsOfUnity hB P hdeg hM hbound e
    _ = (P.support.card : ℝ) * M := by simp
    _ ≤ ((B : ℝ) ^ Fintype.card σ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

end NormsAndFischer

end Nesterenko1996.Criterion
