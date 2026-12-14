import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.SawtoothVaaler
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VaughanTypeI
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VaughanTypeII

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## von Mangoldt Discrepancy Sum and Prime-Power Reduction -/

/-- Discrepancy coefficient `(1_{PS(γ)}(n) * n^(1-γ) / γ) - 1`. -/
def discCoeff (γ : ℝ) (n : ℕ) : ℝ :=
  (by classical exact if isPS γ n then (n : ℝ) ^ (1 - γ) / γ else 0) - 1

/-- von Mangoldt version of the Piatetski-Shapiro quadratic discrepancy sum over `1 .. P`. -/
def D_vonM (γ : ℝ) (P : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 P,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)

private lemma abs_discCoeff_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {P n : ℕ}
    (hn1 : 1 ≤ n) (hnP : n ≤ P) :
    |discCoeff γ n| ≤ (2 / γ) * (P : ℝ) ^ (1 - γ) := by
  classical
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hP_pow : (1 : ℝ) ≤ (P : ℝ) ^ (1 - γ) := Real.one_le_rpow hP1 (by linarith)
  have h1_le_inv : (1 : ℝ) ≤ 1 / γ := (one_le_div hγ0).mpr hγ1
  unfold discCoeff
  by_cases hps : isPS γ n
  · rw [ite_eq_left hps]
    have hn_le : (n : ℝ) ^ (1 - γ) ≤ (P : ℝ) ^ (1 - γ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnP) (by linarith)
    have hdiv : (n : ℝ) ^ (1 - γ) / γ ≤ (P : ℝ) ^ (1 - γ) / γ :=
      div_le_div_of_nonneg_right hn_le hγ0.le
    have htri : |(n : ℝ) ^ (1 - γ) / γ - 1| ≤ (n : ℝ) ^ (1 - γ) / γ + 1 := by
      have hnn : 0 ≤ (n : ℝ) ^ (1 - γ) / γ := by positivity
      calc |(n : ℝ) ^ (1 - γ) / γ - 1| ≤ |(n : ℝ) ^ (1 - γ) / γ| + |(1 : ℝ)| := abs_sub _ _
        _ = (n : ℝ) ^ (1 - γ) / γ + 1 := by rw [abs_of_nonneg hnn, abs_one]
    have h1le : (1 : ℝ) ≤ (P : ℝ) ^ (1 - γ) / γ := by
      rw [le_div_iff₀ hγ0]; linarith
    have heq : (P : ℝ) ^ (1 - γ) / γ + (P : ℝ) ^ (1 - γ) / γ = (2 / γ) * (P : ℝ) ^ (1 - γ) := by ring
    linarith
  · rw [ite_eq_right hps, zero_sub, abs_neg, abs_one]
    have h1le : (1 : ℝ) ≤ (P : ℝ) ^ (1 - γ) / γ := by
      rw [le_div_iff₀ hγ0]; linarith
    have heq : (2 / γ) * (P : ℝ) ^ (1 - γ) = 2 * ((P : ℝ) ^ (1 - γ) / γ) := by ring
    linarith

/-- Prime-power difference `‖D_ps - D_vonM‖` reduced directly to `norm_T_sub_S_prime_le`. -/
lemma norm_D_ps_sub_D_vonM_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {P : ℕ} (hP : 5 ≤ P) (α : ℝ) :
    ‖D_ps γ P α - D_vonM γ P α‖ ≤
      (8 / γ) * (P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * (Real.log (P : ℝ) + 1) ^ 2 := by
  classical
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hdiff : D_ps γ P α - D_vonM γ P α =
      -∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2) := by
    unfold D_ps F_ps S_hua quadSum D_vonM
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : 5 ≤ n ∧ n.Prime
    · rw [ite_eq_right (not_not.mpr hp)]
      unfold wPS wPrime discCoeff
      rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp.2]
      by_cases hps : isPS γ n
      · have h3 : 5 ≤ n ∧ n.Prime ∧ isPS γ n := ⟨hp.1, hp.2, hps⟩
        rw [ite_eq_left h3, ite_eq_left hps]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      · have h3 : ¬ (5 ≤ n ∧ n.Prime ∧ isPS γ n) := fun hh => hps hh.2.2
        rw [ite_eq_right h3, ite_eq_right hps]
        simp only [Complex.ofReal_zero, Complex.ofReal_sub, Complex.ofReal_one]
        ring
    · rw [ite_eq_left hp]
      unfold wPS wPrime
      have h3 : ¬ (5 ≤ n ∧ n.Prime ∧ isPS γ n) := fun hh => hp ⟨hh.1, hh.2.1⟩
      rw [ite_eq_right h3, ite_eq_right hp]
      simp only [Complex.ofReal_zero]
      ring
  -- Non-prime sum of `Λ(n)` equals `‖T_sum P 0 - S_prime P 0‖`
  have hbad_sum : ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
      ArithmeticFunction.vonMangoldt n ≤
      4 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2 := by
    have heq : T_sum P 0 - S_prime P 0 =
        ((∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
          ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
      have hS : S_prime P 0 =
          ∑ n ∈ (Icc 1 P).filter (fun n => 5 ≤ n ∧ n.Prime),
            (ArithmeticFunction.vonMangoldt n : ℂ) := by
        unfold S_prime
        have hset : (Icc 5 P).filter Nat.Prime = (Icc 1 P).filter (fun n => 5 ≤ n ∧ n.Prime) := by
          ext n; simp only [mem_filter, mem_Icc]
          exact ⟨fun ⟨⟨h5, hle⟩, hp⟩ => ⟨⟨by omega, hle⟩, h5, hp⟩,
            fun ⟨⟨_, hle⟩, h5, hp⟩ => ⟨⟨h5, hle⟩, hp⟩⟩
        rw [hset]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [zero_mul, ePhase_zero, mul_one, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2.2]
      have hT : T_sum P 0 = ∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) := by
        unfold T_sum
        refine Finset.sum_congr rfl fun n _ => by rw [zero_mul, ePhase_zero, mul_one]
      rw [hT, hS, Complex.ofReal_sum]
      have hpart := Finset.sum_filter_add_sum_filter_not (Icc 1 P) (fun n => 5 ≤ n ∧ n.Prime)
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      exact (eq_sub_of_add_eq' hpart).symm
    have hnn : 0 ≤ ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
        ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hnorm := congrArg norm heq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
    rw [← hnorm]
    exact norm_T_sub_S_prime_le P hP 0
  rw [hdiff, norm_neg]
  calc ‖∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖
      ≤ ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)),
          ArithmeticFunction.vonMangoldt n * ((2 / γ) * (P : ℝ) ^ (1 - γ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hI := mem_Icc.mp (mem_filter.mp hn).1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_ePhase, mul_one]
        exact mul_le_mul_of_nonneg_left (abs_discCoeff_le hγ0 hγ1 hI.1 hI.2)
          ArithmeticFunction.vonMangoldt_nonneg
    _ = (∑ n ∈ (Icc 1 P).filter (fun n => ¬ (5 ≤ n ∧ n.Prime)), ArithmeticFunction.vonMangoldt n) *
          ((2 / γ) * (P : ℝ) ^ (1 - γ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ) + 1) ^ 2) * ((2 / γ) * (P : ℝ) ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_right hbad_sum (by positivity)
    _ = (8 / γ) * (Real.sqrt (P : ℝ) * (P : ℝ) ^ (1 - γ)) * (Real.log (P : ℝ) + 1) ^ 2 := by ring
    _ = (8 / γ) * (P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * (Real.log (P : ℝ) + 1) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP_pos]

/-! ## Finite Abel Summation for Monotone Increasing Weight -/

private lemma abel_increasing_Ioc_bound {a b : ℕ} (hab : a ≤ b)
    (W : ℕ → ℝ) (hW_nn : ∀ n, 0 ≤ W n) (hW_mono : ∀ n, W n ≤ W (n + 1))
    (g : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ r ∈ Ioc a b, ‖∑ n ∈ Ioc a r, g n‖ ≤ M) :
    ‖∑ n ∈ Ioc a b, (W n : ℂ) * g n‖ ≤ 2 * W b * M := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Ioc_eq_empty_of_le le_rfl, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hW_nn a)) hM
  · let pref : ℕ → ℂ := fun r => ∑ n ∈ Ioc a r, g n
    let f : ℕ → ℂ := fun n => if a < n then g n else 0
    have hpf : ∀ r : ℕ, ∑ n ∈ range (r + 1), f n = pref r := by
      intro r; dsimp only [f, pref]; rw [← Finset.sum_filter]
      congr 1; ext n; simp only [mem_filter, mem_range, mem_Ioc]; omega
    have hpa : pref a = 0 := by simp [pref]
    have hparts : ∑ n ∈ Ioc a b, (W n : ℂ) * g n =
        (W b : ℂ) * pref b - ∑ n ∈ Ioc a (b - 1), ((W (n + 1) - W n : ℝ) : ℂ) * pref n := by
      calc ∑ n ∈ Ioc a b, (W n : ℂ) * g n
          = ∑ n ∈ Ioc a b, (W n : ℂ) * f n :=
            Finset.sum_congr rfl fun n hn => by simp [f, (mem_Ioc.mp hn).1]
        _ = (W b : ℂ) * pref b - ∑ n ∈ Ioc a (b - 1), ((W (n + 1) : ℂ) - (W n : ℂ)) * pref n := by
            simpa only [hpf, hpa, smul_eq_mul, mul_zero, sub_zero] using
              Finset.sum_Ioc_by_parts (fun n : ℕ => (W n : ℂ)) f hlt
        _ = _ := by simp_rw [Complex.ofReal_sub]
    rw [hparts]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(W b : ℂ) * pref b‖ ≤ W b * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nn b)]
      exact mul_le_mul_of_nonneg_left (hg b (mem_Ioc.mpr ⟨hlt, le_rfl⟩)) (hW_nn b)
    have htele : ∑ n ∈ Ioc a (b - 1), (W (n + 1) - W n) = W b - W (a + 1) := by
      have heq : Ioc a (b - 1) = Ico (a + 1) b := by
        ext n; simp only [mem_Ioc, mem_Ico]; omega
      rw [heq]
      exact Finset.sum_Ico_sub W (show a + 1 ≤ b by omega)
    have h2 : ‖∑ n ∈ Ioc a (b - 1), ((W (n + 1) - W n : ℝ) : ℂ) * pref n‖ ≤ W b * M := by
      calc _ ≤ ∑ n ∈ Ioc a (b - 1), ‖((W (n + 1) - W n : ℝ) : ℂ) * pref n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc a (b - 1), (W (n + 1) - W n) * M := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hdiff_nn : 0 ≤ W (n + 1) - W n := sub_nonneg.mpr (hW_mono n)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
            have hn2 := (mem_Ioc.mp hn).2
            exact mul_le_mul_of_nonneg_left
              (hg n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, by omega⟩)) hdiff_nn
        _ = (W b - W (a + 1)) * M := by rw [← Finset.sum_mul, htele]
        _ ≤ W b * M := by nlinarith [hW_nn (a + 1)]
    linarith

/-! ## Dyadic Sawtooth Discrepancy Bound -/

/-- Helper splitting a symmetric sum over `(Icc (-H) H).filter (≠ 0)` into `+k` and `-k`. -/
private lemma sum_Icc_neg_pos_nonzero (H : ℕ) (f : ℤ → ℝ) :
    ∑ h ∈ (Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0), f h =
      (∑ k ∈ Icc 1 H, f (k : ℤ)) + (∑ k ∈ Icc 1 H, f (-(k : ℤ))) := by
  have hsplit : (Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0) =
      (Icc 1 H).image (fun k : ℕ => (k : ℤ)) ∪ (Icc 1 H).image (fun k : ℕ => -(k : ℤ)) := by
    ext h
    simp only [mem_filter, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; refine ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; refine ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Icc 1 H).image (fun k : ℕ => (k : ℤ)))
      ((Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    obtain ⟨k₁, hk1, rfl⟩ := mem_image.mp h1
    obtain ⟨k₂, hk2, heq⟩ := mem_image.mp h2
    have := (mem_Icc.mp hk1).1
    have := (mem_Icc.mp hk2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_image fun k₁ _ k₂ _ heq => by exact_mod_cast heq
  · exact Finset.sum_image fun k₁ _ k₂ _ heq => by omega

/-- Helper splitting `Icc (-H) H` into `0`, `+k`, and `-k`. -/
private lemma sum_Icc_neg_pos (H : ℕ) (f : ℤ → ℝ) :
    ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), f h =
      f 0 + (∑ k ∈ Icc 1 H, f (k : ℤ)) + (∑ k ∈ Icc 1 H, f (-(k : ℤ))) := by
  have h0 : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0]
  have herase : (Icc (-(H : ℤ)) (H : ℤ)).erase 0 =
      (Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0) := by
    ext h; simp only [mem_erase, mem_filter, and_comm]
  rw [herase, sum_Icc_neg_pos_nonzero, add_assoc]

/-- Conjugation symmetry for real-weighted quadratic-rpow exponential sums. -/
private lemma norm_sum_conj_sign (s : Finset ℕ) (w : ℕ → ℝ) (α : ℝ) (φ : ℕ → ℝ) :
    ‖∑ n ∈ s, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * ePhase (-(φ n))‖ =
    ‖∑ n ∈ s, (w n : ℂ) * ePhase ((-α) * (n : ℝ) ^ 2) * ePhase (φ n)‖ := by
  rw [← Complex.norm_conj, map_sum]
  exact congrArg norm (Finset.sum_congr rfl fun n _ => by
    simp only [map_mul, Complex.conj_ofReal, star_ePhase, neg_neg, neg_mul])

private lemma norm_sum_diff_conj_sign (s : Finset ℕ) (w : ℕ → ℝ) (α : ℝ) (φ₁ φ₀ : ℕ → ℝ) :
    ‖∑ n ∈ s, (w n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * (ePhase (-(φ₁ n)) - ePhase (-(φ₀ n)))‖ =
    ‖∑ n ∈ s, (w n : ℂ) * ePhase ((-α) * (n : ℝ) ^ 2) * (ePhase (φ₁ n) - ePhase (φ₀ n))‖ := by
  rw [← Complex.norm_conj, map_sum]
  exact congrArg norm (Finset.sum_congr rfl fun n _ => by
    simp only [map_mul, map_sub, Complex.conj_ofReal, star_ePhase, neg_neg, neg_mul])

/-- Dyadic bound on the von Mangoldt discrepancy sum over `Ioc (X / 2) X`. -/
lemma dyadic_D_vonM_bound {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ α : ℝ,
      ‖∑ n ∈ Ioc (X / 2) X,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) *
          ePhase (α * (n : ℝ) ^ 2)‖ ≤
      C * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_v, hCv_pos, hvaughan⟩ := vaughan_quad_rpow_sum_bound hγ_lo hγ_hi
  let C_big : ℝ := (2 / γ) * ((4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3) * C_v +
      432 * Real.pi ^ 2 * 10001) + 20002
  let C_small : ℝ := (2 / γ) * ((2 ^ 30 : ℕ) : ℝ) ^ 3
  let C : ℝ := max C_big C_small
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_right _ _), fun X hX α => ?_⟩
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  by_cases hbig : 2 ^ 30 ≤ X
  · -- Split `discCoeff γ n` into increment error + `(n^(1-γ)/γ) * sawtooth difference`
    let incErr : ℕ → ℝ := fun n => (n : ℝ) ^ (1 - γ) / γ * (((n : ℝ) + 1) ^ γ - (n : ℝ) ^ γ) - 1
    let sawDiff : ℕ → ℝ := fun n => saw (-(((n : ℝ) + 1) ^ γ)) - saw (-((n : ℝ) ^ γ))
    have hdecomp :
        ∑ n ∈ Ioc (X / 2) X,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2) =
        (∑ n ∈ Ioc (X / 2) X,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (incErr n : ℂ) * ePhase (α * (n : ℝ) ^ 2)) +
        (∑ n ∈ Ioc (X / 2) X,
          (((n : ℝ) ^ (1 - γ) / γ : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * (sawDiff n : ℂ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
      have hind := isPS_indicator_eq hγ0 hγ_hi.le hn1
      have hcoeff : discCoeff γ n = incErr n + (n : ℝ) ^ (1 - γ) / γ * sawDiff n := by
        classical
        unfold discCoeff incErr sawDiff
        have hmul : (if isPS γ n then (n : ℝ) ^ (1 - γ) / γ else 0) =
            (n : ℝ) ^ (1 - γ) / γ * (if isPS γ n then (1 : ℝ) else 0) := by
          split_ifs <;> ring
        rw [hmul, hind]; ring
      rw [hcoeff]; push_cast; ring
    rw [hdecomp]
    -- Part 1: Increment error `≤ 2 * (log X + 1) ≤ 20002 * X^(999/1000)`
    have hpart1 : ‖∑ n ∈ Ioc (X / 2) X,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (incErr n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
        20002 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
      have h1 : ‖∑ n ∈ Ioc (X / 2) X,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (incErr n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
          2 * (Real.log (X : ℝ) + 1) := by
        calc _ ≤ ∑ n ∈ Ioc (X / 2) X,
                ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (incErr n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Ioc (X / 2) X, (Real.log (X : ℝ) + 1) * (2 / (X : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn_mem := mem_Ioc.mp hn
              have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
              have hn_pos : (0 : ℝ) < n := by linarith
              have hlam : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) + 1 := by
                have := ArithmeticFunction.vonMangoldt_le_log.trans
                  (Real.log_le_log hn_pos (show (n : ℝ) ≤ (X : ℝ) by exact_mod_cast hn_mem.2))
                linarith
              have herr : |incErr n| ≤ 2 / (X : ℝ) := by
                have hni := normalized_increment_error hγ0 hγ_hi.le hn_ge1
                have hn_ge : (X : ℝ) / 2 ≤ (n : ℝ) := by
                  have : X ≤ 2 * n := by omega
                  have : (X : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
                  linarith
                have hinv : 1 / (n : ℝ) ≤ 2 / (X : ℝ) := by
                  rw [div_le_div_iff₀ hn_pos hX_pos]; linarith
                exact hni.trans hinv
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_ePhase, mul_one]
              exact mul_le_mul hlam herr (abs_nonneg _) (by linarith [Real.log_nonneg hX_ge1])
          _ = ((Ioc (X / 2) X).card : ℝ) * ((Real.log (X : ℝ) + 1) * (2 / (X : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X : ℝ) * ((Real.log (X : ℝ) + 1) * (2 / (X : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity [Real.log_nonneg hX_ge1])
              rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le X (X / 2)
          _ = 2 * (Real.log (X : ℝ) + 1) := by field_simp [hX_pos.ne']
      have hl := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 10000) (by norm_num) hX
      have h10001 : (1 : ℝ) / ((1 : ℝ) / 10000) + 1 = 10001 := by norm_num
      rw [h10001] at hl
      have hexp : (X : ℝ) ^ ((1 : ℝ) / 10000) ≤ (X : ℝ) ^ ((999 : ℝ) / 1000) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      calc _ ≤ 2 * (Real.log (X : ℝ) + 1) := h1
        _ ≤ 2 * (10001 * (X : ℝ) ^ ((1 : ℝ) / 10000)) := by linarith
        _ ≤ 2 * (10001 * (X : ℝ) ^ ((999 : ℝ) / 1000)) := by linarith
        _ = 20002 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by ring
    -- Part 2: Strip `(n^(1-γ) / γ)` by Abel summation, then apply Vaaler + Vaughan!
    let H : ℕ := max 2 ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊
    have hH2 : 2 ≤ H := le_max_left _ _
    have hX255_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
      have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hbig
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((30 : ℝ) * ((2 : ℝ) / 55)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (30 : ℕ)) ^ ((2 : ℝ) / 55) := by
            rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hH_ge_half : (X : ℝ) ^ ((2 : ℝ) / 55) / 2 ≤ (H : ℝ) := by
      have hfl : 2 ≤ ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := Nat.le_floor hX255_ge2
      have hHeq : H = ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := max_eq_right hfl
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((2 : ℝ) / 55))
      rw [← hHeq] at hlt; linarith
    have hH_pos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    have hXhalf_pow : ((X / 2 : ℕ) : ℝ) + 1 ≥ (X : ℝ) / 2 := by
      have : X ≤ 2 * (X / 2 + 1) := by omega
      have : (X : ℝ) ≤ 2 * (((X / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hpow_cancel : (X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) ≤ 2 := by
      have h1 : (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) ≤ ((X : ℝ) / 2) ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hXhalf_pow (by linarith)
      have h2 : ((X : ℝ) / 2) ^ (γ - 1) = (2 : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ - 1) := by
        rw [Real.div_rpow hX_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(γ - 1) = 1 - γ by ring]; ring
      have h3 : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - γ ≤ 1)
      calc (X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)
          ≤ (X : ℝ) ^ (1 - γ) * ((2 : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ - 1)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
        _ = (2 : ℝ) ^ (1 - γ) * ((X : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ - 1)) := by ring
        _ = (2 : ℝ) ^ (1 - γ) := by rw [← Real.rpow_add hX_pos, show (1 - γ) + (γ - 1) = 0 by ring,
            Real.rpow_zero, mul_one]
        _ ≤ 2 := h3
    -- Uniform bound on `‖∑ n ∈ Ioc (X/2) r, Λ n * ePhase (α n²) * sawDiff n‖` for all `r ∈ Ioc (X/2) X`
    let M_saw : ℝ := (2 * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) +
        54 * Real.pi ^ 2 / (H : ℝ) * (4 + 4 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (H : ℝ))) *
          (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) +
        (54 * Real.pi ^ 2 / (H : ℝ)) * (2 * (X : ℝ) * (Real.log (X : ℝ) + 1))
    have hMsaw_nn : 0 ≤ M_saw := by dsimp only [M_saw]; positivity [Real.log_nonneg hX_ge1]
    have hinner_saw : ∀ r ∈ Ioc (X / 2) X,
        ‖∑ n ∈ Ioc (X / 2) r,
          (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * (sawDiff n : ℂ)‖ ≤ M_saw := by
      intro r hr
      have hr_lt : X / 2 < r := (mem_Ioc.mp hr).1
      have hr_le : r ≤ X := (mem_Ioc.mp hr).2
      have hv := vaaler_saw_diff_bound hH2 (Ioc (X / 2) r)
        ArithmeticFunction.vonMangoldt
        (fun n => ePhase (α * (n : ℝ) ^ 2))
        (fun n => -((n : ℝ) ^ γ))
        (fun n => -(((n : ℝ) + 1) ^ γ))
        (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        (fun _ _ => norm_ePhase _)
      -- Vaughan bound helper for any `β : ℝ` and `r' ∈ Ioc (X/2) r`
      have hv_any : ∀ β : ℝ, ∀ r' ∈ Ioc (X / 2) r,
          ∑ k ∈ Icc 1 H, ‖∑ n ∈ Ioc (X / 2) r',
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (β * (n : ℝ) ^ 2)) *
              ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖ ≤ C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by
        intro β r' hr'
        have hr'_X : r' ∈ Ioc (X / 2) X := mem_Ioc.mpr ⟨(mem_Ioc.mp hr').1, (mem_Ioc.mp hr').2.trans hr_le⟩
        have hbd := hvaughan X hX r' hr'_X β
        dsimp only at hbd
        refine (Finset.sum_congr rfl fun k _ => ?_).trans_le hbd
        exact congrArg norm (Finset.sum_congr rfl fun n _ => by rw [mul_assoc, ← ePhase_add])
      -- Bound the Vaaler main term (first term of `hv`)
      have hV_main :
          ∑ h ∈ (Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
            (1 / (2 * Real.pi * |(h : ℝ)|)) *
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                (ePhase ((h : ℝ) * -(((n : ℝ) + 1) ^ γ)) - ePhase ((h : ℝ) * -((n : ℝ) ^ γ)))‖ ≤
          2 * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
        rw [sum_Icc_neg_pos_nonzero]
        have hpos_part : ∑ k ∈ Icc 1 H,
            (1 / (2 * Real.pi * |((k : ℤ) : ℝ)|)) *
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                (ePhase (((k : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) - ePhase (((k : ℤ) : ℝ) * -((n : ℝ) ^ γ)))‖ ≤
            (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
          have hrew : ∑ k ∈ Icc 1 H,
              (1 / (2 * Real.pi * |((k : ℤ) : ℝ)|)) *
                ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                  (ePhase (((k : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) - ePhase (((k : ℤ) : ℝ) * -((n : ℝ) ^ γ)))‖ =
              (1 / (2 * Real.pi)) * ∑ k ∈ Icc 1 H, (1 / (k : ℝ)) *
                ‖∑ n ∈ Ioc (X / 2) r, ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((-α) * (n : ℝ) ^ 2)) *
                  (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ))‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
            have habs : |((k : ℤ) : ℝ)| = (k : ℝ) := by push_cast; exact abs_of_pos hk_pos
            have hconj := norm_sum_diff_conj_sign (Ioc (X / 2) r) ArithmeticFunction.vonMangoldt α
              (fun n => (k : ℝ) * ((n : ℝ) + 1) ^ γ) (fun n => (k : ℝ) * (n : ℝ) ^ γ)
            have harg : ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                (ePhase (((k : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) - ePhase (((k : ℤ) : ℝ) * -((n : ℝ) ^ γ))) =
                ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                  (ePhase (-((k : ℝ) * ((n : ℝ) + 1) ^ γ)) - ePhase (-((k : ℝ) * (n : ℝ) ^ γ))) := by
              refine Finset.sum_congr rfl fun n _ => by push_cast; simp only [mul_neg]
            rw [harg, hconj, habs]; ring
          rw [hrew]
          have habel := abel_shift_phase_bound hr_lt (Icc 1 H)
            (fun k hk => by have := (mem_Icc.mp hk).1; omega) hγ0 hγ_hi.le
            (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((-α) * (n : ℝ) ^ 2))
            (by positivity) (hv_any (-α))
          calc (1 / (2 * Real.pi)) * _ ≤
                (1 / (2 * Real.pi)) * (2 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) *
                  (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000))) :=
              mul_le_mul_of_nonneg_left habel (by positivity)
            _ = (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
              field_simp [Real.pi_ne_zero]
        have hneg_part : ∑ k ∈ Icc 1 H,
            (1 / (2 * Real.pi * |((-(k : ℤ) : ℤ) : ℝ)|)) *
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                (ePhase (((-(k : ℤ) : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) -
                 ePhase (((-(k : ℤ) : ℤ) : ℝ) * -((n : ℝ) ^ γ)))‖ ≤
            (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
          have hrew : ∑ k ∈ Icc 1 H,
              (1 / (2 * Real.pi * |((-(k : ℤ) : ℤ) : ℝ)|)) *
                ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                  (ePhase (((-(k : ℤ) : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) -
                   ePhase (((-(k : ℤ) : ℤ) : ℝ) * -((n : ℝ) ^ γ)))‖ =
              (1 / (2 * Real.pi)) * ∑ k ∈ Icc 1 H, (1 / (k : ℝ)) *
                ‖∑ n ∈ Ioc (X / 2) r, ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)) *
                  (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ))‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
            have habs : |((-(k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
              push_cast; rw [abs_neg, abs_of_pos hk_pos]
            have harg : ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) *
                (ePhase (((-(k : ℤ) : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) -
                 ePhase (((-(k : ℤ) : ℤ) : ℝ) * -((n : ℝ) ^ γ))) =
                ∑ n ∈ Ioc (X / 2) r, ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)) *
                  (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ)) := by
              refine Finset.sum_congr rfl fun n _ => by push_cast; simp only [neg_mul, mul_neg, neg_neg]
            rw [harg, habs]; ring
          rw [hrew]
          have habel := abel_shift_phase_bound hr_lt (Icc 1 H)
            (fun k hk => by have := (mem_Icc.mp hk).1; omega) hγ0 hγ_hi.le
            (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2))
            (by positivity) (hv_any α)
          calc (1 / (2 * Real.pi)) * _ ≤
                (1 / (2 * Real.pi)) * (2 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) *
                  (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000))) :=
              mul_le_mul_of_nonneg_left habel (by positivity)
            _ = (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
              field_simp [Real.pi_ne_zero]
        linarith
      -- Bound the Vaaler error term (second term of `hv`, at `α = 0`!)
      have hV_err :
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((h : ℝ) * -(((n : ℝ) + 1) ^ γ))‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((h : ℝ) * -((n : ℝ) ^ γ))‖) ≤
          2 * (X : ℝ) * (Real.log (X : ℝ) + 1) +
            (4 + 4 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (H : ℝ)) *
              (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
        rw [sum_Icc_neg_pos]
        -- `h = 0` term
        have h0_term :
            ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((0 : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ))‖ +
            ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((0 : ℤ) : ℝ) * -((n : ℝ) ^ γ))‖ ≤
            2 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
          have htriv : ∀ φ : ℕ → ℝ,
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (φ n)‖ ≤
              (X : ℝ) * (Real.log (X : ℝ) + 1) := by
            intro φ
            calc _ ≤ ∑ n ∈ Ioc (X / 2) r, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (φ n)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _n ∈ Ioc (X / 2) r, (Real.log (X : ℝ) + 1) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_ePhase, mul_one]
                  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (mem_Ioc.mp hn).1; omega)
                  have := ArithmeticFunction.vonMangoldt_le_log.trans
                    (Real.log_le_log hn_pos (show (n : ℝ) ≤ (X : ℝ) by exact_mod_cast ((mem_Ioc.mp hn).2.trans hr_le)))
                  linarith
              _ = ((Ioc (X / 2) r).card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) := by
                  apply mul_le_mul_of_nonneg_right _ (by linarith [Real.log_nonneg hX_ge1])
                  rw [Nat.card_Ioc]
                  exact_mod_cast ((Nat.sub_le r (X / 2)).trans hr_le)
          exact (add_le_add (htriv _) (htriv _)).trans_eq (by ring)
        -- Shared bound for `1 ≤ k ≤ H` (both `+k` and `-k` reduce to positive `k` via conjugation!)
        have hpos_k : ∑ k ∈ Icc 1 H,
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ)‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖) ≤
            (2 + 2 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (H : ℝ)) *
              (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
          have hv0 : ∑ k ∈ Icc 1 H,
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖ ≤
              C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000) := by
            have h1 := hv_any 0 r (mem_Ioc.mpr ⟨hr_lt, le_rfl⟩)
            refine (Finset.sum_congr rfl fun k _ => ?_).trans_le h1
            exact congrArg norm (Finset.sum_congr rfl fun n _ => by rw [zero_mul, ePhase_zero, mul_one])
          have hdiff_k : ∑ k ∈ Icc 1 H,
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ))‖ ≤
              2 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) * (H : ℝ) *
                (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) := by
            have habel0 := abel_shift_phase_bound (P := C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) hr_lt (Icc 1 H)
              (fun k hk => by have := (mem_Icc.mp hk).1; omega) hγ0 hγ_hi.le
              (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
              (by positivity) (fun r' hr' => by
                have h1 := hv_any 0 r' hr'
                refine (Finset.sum_congr rfl fun k _ => ?_).trans_le h1
                exact congrArg norm (Finset.sum_congr rfl fun n _ => by rw [zero_mul, ePhase_zero, mul_one]))
            calc ∑ k ∈ Icc 1 H, ‖∑ n ∈ Ioc (X / 2) r, _‖
                ≤ ∑ k ∈ Icc 1 H, ((H : ℝ) * (1 / (k : ℝ))) * ‖∑ n ∈ Ioc (X / 2) r, _‖ := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by have := (mem_Icc.mp hk).1; omega)
                  have hk_le : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast (mem_Icc.mp hk).2
                  have hge1 : (1 : ℝ) ≤ (H : ℝ) * (1 / (k : ℝ)) := by
                    rw [mul_one_div, one_le_div hk_pos]; exact hk_le
                  simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
              _ = (H : ℝ) * ∑ k ∈ Icc 1 H, (1 / (k : ℝ)) * ‖∑ n ∈ Ioc (X / 2) r, _‖ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ (H : ℝ) * (2 * Real.pi * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1) *
                    (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000))) :=
                  mul_le_mul_of_nonneg_left habel0 hH_pos.le
              _ = _ := by ring
          have htri_k : ∀ k ∈ Icc 1 H,
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ)‖ ≤
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖ +
              ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ))‖ := by
            intro k _
            have hadd : (∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ)) =
                (∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)) +
                (∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) *
                  (ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ) - ePhase ((k : ℝ) * (n : ℝ) ^ γ))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => by ring
            rw [hadd]; exact norm_add_le _ _
          have hsum_tri := Finset.sum_le_sum htri_k
          rw [Finset.sum_add_distrib] at hsum_tri
          rw [Finset.sum_add_distrib]
          linarith only [hsum_tri, hv0, hdiff_k]
        have heq_pos : ∑ k ∈ Icc 1 H,
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((k : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ))‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((k : ℤ) : ℝ) * -((n : ℝ) ^ γ))‖) =
            ∑ k ∈ Icc 1 H,
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ)‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 := norm_sum_conj_sign (Ioc (X / 2) r) ArithmeticFunction.vonMangoldt 0
            (fun n => (k : ℝ) * ((n : ℝ) + 1) ^ γ)
          have h2 := norm_sum_conj_sign (Ioc (X / 2) r) ArithmeticFunction.vonMangoldt 0
            (fun n => (k : ℝ) * (n : ℝ) ^ γ)
          simp only [zero_mul, neg_zero, ePhase_zero, mul_one] at h1 h2
          have ha1 : ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((k : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ)) =
              ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (-((k : ℝ) * ((n : ℝ) + 1) ^ γ)) :=
            Finset.sum_congr rfl fun n _ => by push_cast; simp only [mul_neg]
          have ha2 : ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((k : ℤ) : ℝ) * -((n : ℝ) ^ γ)) =
              ∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (-((k : ℝ) * (n : ℝ) ^ γ)) :=
            Finset.sum_congr rfl fun n _ => by push_cast; simp only [mul_neg]
          rw [ha1, ha2, h1, h2]
        have heq_neg : ∑ k ∈ Icc 1 H,
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((-(k : ℤ) : ℤ) : ℝ) * -(((n : ℝ) + 1) ^ γ))‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (((-(k : ℤ) : ℤ) : ℝ) * -((n : ℝ) ^ γ))‖) =
            ∑ k ∈ Icc 1 H,
            (‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * ((n : ℝ) + 1) ^ γ)‖ +
             ‖∑ n ∈ Ioc (X / 2) r, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase ((k : ℝ) * (n : ℝ) ^ γ)‖) := by
          refine Finset.sum_congr rfl fun k _ => by
            push_cast; simp only [neg_mul, mul_neg, neg_neg]
        rw [heq_pos, heq_neg]
        linarith only [h0_term, hpos_k]
      exact hv.trans ((add_le_add hV_main (mul_le_mul_of_nonneg_left hV_err (by positivity))).trans_eq
        (by dsimp only [M_saw]; ring))
    -- Apply Abel summation to strip `(n^(1-γ) / γ)`
    have hpart2_abel := abel_increasing_Ioc_bound (Nat.div_le_self X 2)
      (fun n => (n : ℝ) ^ (1 - γ) / γ)
      (fun n => by positivity)
      (fun n => div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) (by linarith)) hγ0.le)
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * (sawDiff n : ℂ))
      hMsaw_nn hinner_saw
    -- Multiply `M_saw` by `2 * X^(1-γ) / γ` and bound every term by `X^(999/1000)`!
    have hX_div_H : (X : ℝ) ^ (1 - γ) / (H : ℝ) ≤ 2 := by
      have h1 : (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      rw [div_le_iff₀ hH_pos]; linarith
    have h0_final : (X : ℝ) ^ (1 - γ) / (H : ℝ) * (2 * (X : ℝ) * (Real.log (X : ℝ) + 1)) ≤
        4 * 10001 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
      have hl := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 10000) (by norm_num) hX
      have h10001 : (1 : ℝ) / ((1 : ℝ) / 10000) + 1 = 10001 := by norm_num
      rw [h10001] at hl
      have hdiv : (X : ℝ) ^ (1 - γ) / (H : ℝ) ≤ 2 * (X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55) := by
        rw [div_le_iff₀ hH_pos]
        calc (X : ℝ) ^ (1 - γ) = (X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55) * (X : ℝ) ^ ((2 : ℝ) / 55) := by
              rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ ≤ (X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55) * (2 * (H : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55) * (H : ℝ) := by ring
      calc (X : ℝ) ^ (1 - γ) / (H : ℝ) * (2 * (X : ℝ) * (Real.log (X : ℝ) + 1))
          ≤ (2 * (X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55)) *
              (2 * (X : ℝ) * (10001 * (X : ℝ) ^ ((1 : ℝ) / 10000))) :=
            mul_le_mul hdiv (mul_le_mul_of_nonneg_left hl (by positivity))
              (by positivity [Real.log_nonneg hX_ge1]) (by positivity)
        _ = 4 * 10001 * ((X : ℝ) ^ ((1 - γ) - (2 : ℝ) / 55) * (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10000)) := by
            rw [Real.rpow_one]; ring
        _ ≤ 4 * 10001 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by norm_num)
    have hX9985 : (X : ℝ) ^ ((9985 : ℝ) / 10000) ≤ (X : ℝ) ^ ((999 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hpart2 : 2 * ((X : ℝ) ^ (1 - γ) / γ) * M_saw ≤
        (2 / γ) * ((4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3) * C_v +
          432 * Real.pi ^ 2 * 10001) * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
      have hexp_M : (X : ℝ) ^ (1 - γ) * M_saw =
          (2 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) +
           216 * Real.pi ^ 2 * ((X : ℝ) ^ (1 - γ) / (H : ℝ)) +
           216 * Real.pi ^ 3 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1))) *
            (C_v * (X : ℝ) ^ ((9985 : ℝ) / 10000)) +
          54 * Real.pi ^ 2 * ((X : ℝ) ^ (1 - γ) / (H : ℝ) * (2 * (X : ℝ) * (Real.log (X : ℝ) + 1))) := by
        dsimp only [M_saw]; field_simp [hH_pos.ne']; ring
      have hA_le : 2 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) +
          216 * Real.pi ^ 2 * ((X : ℝ) ^ (1 - γ) / (H : ℝ)) +
          216 * Real.pi ^ 3 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) ≤
          4 + 432 * Real.pi ^ 2 + 432 * Real.pi ^ 3 := by
        have h1 : 2 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) ≤ 4 := by
          linarith only [hpow_cancel]
        have h2 : 216 * Real.pi ^ 2 * ((X : ℝ) ^ (1 - γ) / (H : ℝ)) ≤ 432 * Real.pi ^ 2 := by
          have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
          nlinarith only [hpi2, hX_div_H]
        have h3 : 216 * Real.pi ^ 3 * ((X : ℝ) ^ (1 - γ) * (((X / 2 : ℕ) : ℝ) + 1) ^ (γ - 1)) ≤
            432 * Real.pi ^ 3 := by
          have hpi3 : 0 ≤ Real.pi ^ 3 := by positivity
          nlinarith only [hpi3, hpow_cancel]
        linarith only [h1, h2, h3]
      have hA_le' : 4 + 432 * Real.pi ^ 2 + 432 * Real.pi ^ 3 ≤
          4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3 := by
        have hpi3 : 0 ≤ Real.pi ^ 3 := by positivity
        linarith only [hpi3]
      have hcomb : (X : ℝ) ^ (1 - γ) * M_saw ≤
          ((4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3) * C_v + 432 * Real.pi ^ 2 * 10001) *
            (X : ℝ) ^ ((999 : ℝ) / 1000) := by
        rw [hexp_M]
        have h1 := mul_le_mul (hA_le.trans hA_le') (mul_le_mul_of_nonneg_left hX9985 hCv_pos.le)
          (by positivity) (by positivity)
        have h2 : 54 * Real.pi ^ 2 * ((X : ℝ) ^ (1 - γ) / (H : ℝ) * (2 * (X : ℝ) * (Real.log (X : ℝ) + 1))) ≤
            54 * Real.pi ^ 2 * (4 * 10001 * (X : ℝ) ^ ((999 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left h0_final (by positivity)
        have h2' : 54 * Real.pi ^ 2 * (4 * 10001 * (X : ℝ) ^ ((999 : ℝ) / 1000)) ≤
            432 * Real.pi ^ 2 * 10001 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by
          have hpos : 0 ≤ Real.pi ^ 2 * (X : ℝ) ^ ((999 : ℝ) / 1000) := by positivity
          linarith only [hpos]
        exact (add_le_add h1 (h2.trans h2')).trans_eq (by ring)
      calc 2 * ((X : ℝ) ^ (1 - γ) / γ) * M_saw = (2 / γ) * ((X : ℝ) ^ (1 - γ) * M_saw) := by ring
        _ ≤ (2 / γ) * (((4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3) * C_v + 432 * Real.pi ^ 2 * 10001) *
              (X : ℝ) ^ ((999 : ℝ) / 1000)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = _ := by ring
    have hCbig : C_big ≤ C := le_max_left _ _
    calc ‖_ + _‖ ≤ ‖∑ n ∈ Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * (incErr n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ +
            ‖∑ n ∈ Ioc (X / 2) X, (((n : ℝ) ^ (1 - γ) / γ : ℝ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2) * (sawDiff n : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ 20002 * (X : ℝ) ^ ((999 : ℝ) / 1000) +
            (2 / γ) * ((4 + 432 * Real.pi ^ 2 + 864 * Real.pi ^ 3) * C_v +
              432 * Real.pi ^ 2 * 10001) * (X : ℝ) ^ ((999 : ℝ) / 1000) :=
          (add_le_add hpart1 (hpart2_abel.trans hpart2))
      _ = C_big * (X : ℝ) ^ ((999 : ℝ) / 1000) := by dsimp only [C_big]; ring
      _ ≤ C * (X : ℝ) ^ ((999 : ℝ) / 1000) := mul_le_mul_of_nonneg_right hCbig (by positivity)
  · -- Small `X < 2^30`: trivial bound
    push_neg at hbig
    have hX_le : (X : ℝ) ≤ ((2 ^ 30 : ℕ) : ℝ) := by exact_mod_cast hbig.le
    have h1_le_Xpow : (1 : ℝ) ≤ (X : ℝ) ^ ((999 : ℝ) / 1000) :=
      Real.one_le_rpow hX_ge1 (by norm_num)
    have htriv : ‖∑ n ∈ Ioc (X / 2) X,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ ≤
        C_small := by
      calc _ ≤ ∑ n ∈ Ioc (X / 2) X,
              ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc (X / 2) X, ((2 ^ 30 : ℕ) : ℝ) * ((2 / γ) * ((2 ^ 30 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_mem := mem_Ioc.mp hn
            have hn1 : 1 ≤ n := by omega
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, norm_ePhase, mul_one]
            have hlam : ArithmeticFunction.vonMangoldt n ≤ ((2 ^ 30 : ℕ) : ℝ) := by
              have h1 : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log.trans
                  ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
              exact h1.trans (by exact_mod_cast (hn_mem.2.trans hbig.le))
            have hdc : |discCoeff γ n| ≤ (2 / γ) * ((2 ^ 30 : ℕ) : ℝ) := by
              have h1 := abs_discCoeff_le hγ0 hγ_hi.le hn1 hn_mem.2
              have h2 : (X : ℝ) ^ (1 - γ) ≤ ((2 ^ 30 : ℕ) : ℝ) := by
                calc (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
                  _ = (X : ℝ) := Real.rpow_one _
                  _ ≤ ((2 ^ 30 : ℕ) : ℝ) := hX_le
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            exact mul_le_mul hlam hdc (abs_nonneg _) (by positivity)
        _ = ((Ioc (X / 2) X).card : ℝ) * (((2 ^ 30 : ℕ) : ℝ) * ((2 / γ) * ((2 ^ 30 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ 30 : ℕ) : ℝ) * (((2 ^ 30 : ℕ) : ℝ) * ((2 / γ) * ((2 ^ 30 : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Ioc]
            exact_mod_cast ((Nat.sub_le X (X / 2)).trans hbig.le)
        _ = C_small := by dsimp only [C_small]; ring
    calc _ ≤ C_small * 1 := by linarith
      _ ≤ C * (X : ℝ) ^ ((999 : ℝ) / 1000) :=
          mul_le_mul (le_max_right _ _) h1_le_Xpow zero_le_one (by positivity)

/-! ## Dyadic Reassembly and Final Uniform Discrepancy Bound -/

/-- Uniform supremum bound `sup_α ‖D_ps γ P α‖ ≤ C * P^(999/1000)` for `γ ∈ (28/29, 1)`. -/
theorem D_ps_sup_bound {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P → ∀ α : ℝ,
      ‖D_ps γ P α‖ ≤ C * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C_d, hCd_pos, hdyad⟩ := dyadic_D_vonM_bound hγ_lo hγ_hi
  -- Step 1: Dyadic induction for `D_vonM` with constant `4 * C_d`
  have hvonM : ∀ P : ℕ, 1 ≤ P → ∀ α : ℝ,
      ‖D_vonM γ P α‖ ≤ (4 * C_d) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ih =>
      intro hP α
      by_cases hP1 : P = 1
      · subst hP1
        have heq : Icc 1 1 = Ioc (1 / 2) 1 := by ext n; simp only [mem_Icc, mem_Ioc]; omega
        unfold D_vonM
        rw [heq]
        have h1 := hdyad 1 le_rfl α
        simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1 ⊢
        linarith
      · have hP2 : 2 ≤ P := by omega
        have hhalf1 : 1 ≤ P / 2 := by omega
        have hsplit : Icc 1 P = Icc 1 (P / 2) ∪ Ioc (P / 2) P := by
          ext n; simp only [mem_Icc, mem_Ioc, mem_union]; omega
        have hdisj : Disjoint (Icc 1 (P / 2)) (Ioc (P / 2) P) := by
          rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
        unfold D_vonM
        rw [hsplit, Finset.sum_union hdisj]
        have h1 := ih (P / 2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf1 α
        have h2 := hdyad P (by omega) α
        have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
        have hhalf_pow : ((P / 2 : ℕ) : ℝ) ^ ((999 : ℝ) / 1000) ≤
            (3 / 4 : ℝ) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
          have hle : ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) / 2 := by
            have hnat : 2 * (P / 2) ≤ P := Nat.mul_div_le P 2
            have hreal : (2 : ℝ) * ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hnat
            linarith
          have h12 : ((1 : ℝ) / 2) ^ ((999 : ℝ) / 1000) ≤ (3 / 4 : ℝ) := by
            have hmono : ((1 : ℝ) / 2) ^ ((999 : ℝ) / 1000) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            have hsq : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) 2,
                ← Real.rpow_mul (by norm_num)]
              norm_num
            exact hmono.trans (le_of_sq_le_sq hsq (by norm_num))
          calc ((P / 2 : ℕ) : ℝ) ^ ((999 : ℝ) / 1000)
              ≤ ((P : ℝ) / 2) ^ ((999 : ℝ) / 1000) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
            _ = ((1 : ℝ) / 2) ^ ((999 : ℝ) / 1000) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
                rw [show (P : ℝ) / 2 = (1 / 2 : ℝ) * (P : ℝ) by ring,
                  Real.mul_rpow (by norm_num) hP_pos.le]
            _ ≤ (3 / 4 : ℝ) * (P : ℝ) ^ ((999 : ℝ) / 1000) :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
        calc ‖_ + _‖ ≤ ‖D_vonM γ (P / 2) α‖ +
                ‖∑ n ∈ Ioc (P / 2) P, (ArithmeticFunction.vonMangoldt n : ℂ) * (discCoeff γ n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
              norm_add_le _ _
          _ ≤ (4 * C_d) * ((P / 2 : ℕ) : ℝ) ^ ((999 : ℝ) / 1000) + C_d * (P : ℝ) ^ ((999 : ℝ) / 1000) :=
              (add_le_add h1 h2)
          _ ≤ (4 * C_d) * ((3 / 4 : ℝ) * (P : ℝ) ^ ((999 : ℝ) / 1000)) + C_d * (P : ℝ) ^ ((999 : ℝ) / 1000) :=
              (add_le_add (mul_le_mul_of_nonneg_left hhalf_pow (by positivity)) le_rfl)
          _ = (4 * C_d) * (P : ℝ) ^ ((999 : ℝ) / 1000) := by ring
  -- Step 2: Combine with `norm_D_ps_sub_D_vonM_le` for `P ≥ 5` (and trivial for `P < 5`)
  let C_pp : ℝ := (8 / γ) * (101 : ℝ) ^ 2
  refine ⟨4 * C_d + C_pp, by positivity, fun P hP α => ?_⟩
  by_cases hP5 : 5 ≤ P
  · have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have h1 := hvonM P hP α
    have h2 := norm_D_ps_sub_D_vonM_le hγ0 hγ_hi.le hP5 α
    have hl := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 100) (by norm_num) hP
    have h101 : (1 : ℝ) / ((1 : ℝ) / 100) + 1 = 101 := by norm_num
    rw [h101] at hl
    have h2' : (8 / γ) * (P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * (Real.log (P : ℝ) + 1) ^ 2 ≤
        C_pp * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
      have hl2 : (Real.log (P : ℝ) + 1) ^ 2 ≤ (101 : ℝ) ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 100) := by
        calc (Real.log (P : ℝ) + 1) ^ 2 ≤ (101 * (P : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg hP_ge1]) hl 2
          _ = (101 : ℝ) ^ 2 * ((P : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := by ring
          _ = (101 : ℝ) ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 100) := by
              rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 100)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
      calc (8 / γ) * (P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * (Real.log (P : ℝ) + 1) ^ 2
          ≤ (8 / γ) * (P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * ((101 : ℝ) ^ 2 * (P : ℝ) ^ ((2 : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = C_pp * ((P : ℝ) ^ ((1 : ℝ) / 2 + (1 - γ)) * (P : ℝ) ^ ((2 : ℝ) / 100)) := by
            dsimp only [C_pp]; ring
        _ ≤ C_pp * (P : ℝ) ^ ((999 : ℝ) / 1000) := by
            rw [← Real.rpow_add hP_pos]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)) (by positivity)
    have htri : ‖D_ps γ P α‖ ≤ ‖D_ps γ P α - D_vonM γ P α‖ + ‖D_vonM γ P α‖ := by
      have := norm_add_le (D_ps γ P α - D_vonM γ P α) (D_vonM γ P α)
      simpa only [sub_add_cancel] using this
    linarith [htri, h1, h2, h2']
  · -- For `P < 5`, BOTH `wPS` and `wPrime` vanish on `Icc 1 P`, so `D_ps γ P α = 0`!
    have h0 : D_ps γ P α = 0 := by
      unfold D_ps F_ps S_hua quadSum wPS wPrime
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnP : n ≤ P := (mem_Icc.mp hn).2
      have hlt5 : ¬ 5 ≤ n := by omega
      have h1 : ¬ (5 ≤ n ∧ n.Prime ∧ isPS γ n) := fun h => hlt5 h.1
      have h2 : ¬ (5 ≤ n ∧ n.Prime) := fun h => hlt5 h.1
      simp [h1, h2]
    rw [h0, norm_zero]
    positivity

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
