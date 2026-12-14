import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.FareyPhase

/- FareyHigh -/
section SourceFareyHigh

-- Adapted for v4.36 from Yafu Wang, goldbach-endpoint-29-225, 0072732, Apache 2.0.
-- Adapted from GoldbachT12/L15/FejerKernel.lean from Wang
section
/-! The finite triangular weights, their nonnegative kernel and the probability correlation. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def fejerCoeff (H : ℕ) (j : ℤ) : ℝ := ((H - j.natAbs : ℕ) : ℝ) / H

def fejerKernel (H : ℕ) (α : Torus) : ℝ := ‖dirichletPrefix H α‖ ^ 2 / H

theorem fejerKernel_nonneg (H : ℕ) (α : Torus) : 0 ≤ fejerKernel H α := by
  unfold fejerKernel
  positivity

theorem fejerKernel_neg (H : ℕ) (α : Torus) : fejerKernel H (-α) = fejerKernel H α := by
  simp only [fejerKernel, ← norm_dirichletBlock_eq H, norm_dirichletBlock_neg]

theorem fejerCoeff_nonneg (H : ℕ) (j : ℤ) : 0 ≤ fejerCoeff H j := by
  unfold fejerCoeff
  positivity

theorem fejerCoeff_le_one {H : ℕ} (hH : 0 < H) (j : ℤ) : fejerCoeff H j ≤ 1 := by
  unfold fejerCoeff
  rw [div_le_one (by exact_mod_cast hH)]
  exact_mod_cast Nat.sub_le H j.natAbs

theorem fejerCoeff_zero {H : ℕ} (hH : 0 < H) : fejerCoeff H 0 = 1 := by
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  simp [fejerCoeff, hH']

theorem fejerCoeff_half {M u : ℕ} (hM : 0 < M) (hMu : M ≤ u) (hu : u < 2 * M) :
    1 / 2 ≤ fejerCoeff (2 * M) ((u : ℤ) - M) := by
  have h : ((u : ℤ) - M).natAbs = u - M := by omega
  rw [fejerCoeff, h, le_div_iff₀ (by positivity)]
  have hh : M ≤ 2 * M - (u - M) := by omega
  push_cast
  linarith [show (M : ℝ) ≤ (↑(2 * M - (u - M)) : ℝ) by exact_mod_cast hh]

private def difference (ab : ℕ × ℕ) : ℤ := (ab.1 : ℤ) - ab.2

private theorem difference_fiber_card (H : ℕ) (j : ℤ) :
    (((Finset.range H).product (Finset.range H)).filter (fun ab ↦ difference ab = j)).card =
      H - j.natAbs := by
  let a := j.toNat
  let b := (-j).toNat
  have hab : a + b = j.natAbs := Int.toNat_add_toNat_neg_eq_natAbs j
  have hj : (a : ℤ) - b = j := by dsimp [a, b]; omega
  have hmin : a = 0 ∨ b = 0 := by dsimp [a, b]; omega
  rw [← hab, ← Finset.card_range (H - (a + b))]
  refine Finset.card_nbij' (fun ab ↦ ab.1 - a) (fun k ↦ (k + a, k + b)) ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    have hm := Finset.mem_filter.mp huv
    have h := Finset.mem_product.mp hm.1
    have hu := Finset.mem_range.mp h.1
    have hv := Finset.mem_range.mp h.2
    have hd := hm.2
    change (u : ℤ) - v = j at hd
    apply Finset.mem_range.mpr
    change u - a < H - (a + b)
    rcases hmin with ha | hb <;> omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show k + a < H by omega),
      Finset.mem_range.mpr (show k + b < H by omega)⟩, ?_⟩
    change ((k + a : ℕ) : ℤ) - (k + b : ℕ) = j
    omega
  · intro ⟨u, v⟩ huv
    have hd := (Finset.mem_filter.mp huv).2
    change (u : ℤ) - v = j at hd
    apply Prod.ext <;> dsimp <;> omega
  · intro k _
    exact Nat.add_sub_cancel k a

theorem fejer_expansion (H : ℕ) (α : Torus) :
    (fejerKernel H α : ℂ) =
      ∑ j ∈ Finset.Ioo (-(H : ℤ)) H, (fejerCoeff H j : ℂ) * phase j α := by
  let P := (Finset.range H).product (Finset.range H)
  let J := Finset.Ioo (-(H : ℤ)) H
  have hd (ab : ℕ × ℕ) (hab : ab ∈ P) : difference ab ∈ J := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    apply Finset.mem_Ioo.mpr
    dsimp [difference]
    omega
  have hs : (∑ n ∈ Finset.range H, ∑ m ∈ Finset.range H, phase ((n : ℤ) - m) α) =
      ∑ j ∈ J, ((↑(H - j.natAbs) : ℂ)) * phase j α := calc
    _ = ∑ ab ∈ P, phase (difference ab) α := by
      exact (Finset.sum_product' (Finset.range H) (Finset.range H)
        (fun n m ↦ phase ((n : ℤ) - m) α)).symm
    _ = ∑ j ∈ J, ∑ _ab ∈ P with difference _ab = j, phase j α :=
      (Finset.sum_fiberwise_of_maps_to' hd (fun j ↦ phase j α)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, difference_fiber_card, nsmul_eq_mul]
  have hsq := norm_sum_phase_sq (Finset.range H) (fun _ ↦ (1 : ℂ)) (fun n ↦ (n : ℤ)) α
  simp only [one_mul, map_one] at hsq
  change ((‖dirichletPrefix H α‖ ^ 2 : ℝ) : ℂ) = _ at hsq
  rw [fejerKernel, Complex.ofReal_div, hsq, hs, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fejerCoeff, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  ring

/-- Autocorrelation at `h` with the convention `h = x-y`. -/
def correlation (p : ProbabilityWeight) (h : ℤ) : ℝ :=
  ∑ x ∈ p.coeff.support, ∑ y ∈ p.coeff.support,
    if x - y = h then p.coeff x * p.coeff y else 0

theorem correlation_nonneg (p : ProbabilityWeight) (h : ℤ) : 0 ≤ correlation p h := by
  unfold correlation
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split
  · exact mul_nonneg (p.nonneg x) (p.nonneg y)
  · rfl

theorem correlation_zero (p : ProbabilityWeight) : correlation p 0 = p.squareMass := by
  classical
  simp only [correlation, ProbabilityWeight.squareMass, sub_eq_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [pow_two]
  · intro y _ hy
    exact ite_eq_right hy.symm
  · intro h; exact (h hx).elim

theorem integral_probability_character (p : ProbabilityWeight) (h : ℤ) :
    ∫ α : Torus, (↑(‖p.fourier α‖ ^ 2) : ℂ) * phase (-h) α ∂haar = (correlation p h : ℂ) := by
  have hterm (x y : ℤ) : Integrable (fun α : Torus ↦
      (p.coeff x : ℂ) * (p.coeff y : ℂ) * phase (x - y - h) α) haar :=
    (continuous_const.mul (continuous_phase (x - y - h))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ProbabilityWeight.fourier, fourierSum, norm_sum_phase_sq, Complex.conj_ofReal,
    Finset.sum_mul, mul_assoc, ← phase_add, ← sub_eq_add_neg]
  simp only [← mul_assoc]
  rw [integral_finsetSum _ (fun x _ ↦ integrable_finsetSum _ (fun y _ ↦ hterm x y))]
  simp only [correlation, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ (fun y _ ↦ hterm x y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul, integral_phase]
  by_cases hxy : x - y = h <;> simp [sub_eq_zero, hxy]






end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/PrimeRows.lean from Wang
section
/-! Expanding the positive complete row while keeping its second variable on the short side. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem continuous_probability_fourier (p : ProbabilityWeight) : Continuous p.fourier := by
  unfold ProbabilityWeight.fourier fourierSum
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_phase n)

theorem continuous_fejerKernel (H : ℕ) : Continuous (fejerKernel H) := by
  unfold fejerKernel dirichletPrefix
  exact ((continuous_finsetSum (Finset.range H) fun n _ ↦ continuous_phase (n : ℤ)).norm.pow 2).div_const
    (H : ℝ)

def rowFrequencies (H : ℕ) : Finset ℤ := Finset.Ioo (-(H : ℤ)) H

def probabilityFejer (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) : ℝ :=
  ∫ γ : Torus, ‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) ∂haar

theorem probabilityFejer_nonneg (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) :
    0 ≤ probabilityFejer p H n n' α :=
  integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (fejerKernel_nonneg _ _))

theorem probabilityFejer_expansion (p : ProbabilityWeight) (H : ℕ) (n n' : ℤ) (α : Torus) :
    (probabilityFejer p H n n' α : ℂ) = ∑ j ∈ rowFrequencies H,
      ((fejerCoeff H j * correlation p (j * n') : ℝ) : ℂ) * phase (j * n) α := by
  let c (j : ℤ) : ℂ := (fejerCoeff H j : ℂ) * phase (j * n) α
  let f (j : ℤ) (γ : Torus) : ℂ := (↑(‖p.fourier γ‖^2) : ℂ) * phase (-(j * n')) γ
  have hfi (j : ℤ) : Integrable (fun γ ↦ c j * f j γ) haar := by
    have hcont : Continuous (f j) :=
      (Complex.continuous_ofReal.comp ((continuous_probability_fourier p).norm.pow 2)).mul
        (continuous_phase (-(j * n')))
    exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ γ : Torus, ((‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) : ℝ) : ℂ) ∂haar :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = ∫ γ : Torus, ∑ j ∈ rowFrequencies H, c j * f j γ ∂haar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
      change ((‖p.fourier γ‖^2 * fejerKernel H (n • α - n' • γ) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, fejer_expansion, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, f]
      rw [phase_sub_arg, ← phase_mul j n α, ← phase_mul j n' γ, ← phase_neg]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ ↦ hfi j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, show (∫ γ, f j γ ∂haar) = (correlation p (j * n') : ℂ) from
        integral_probability_character p (j * n'), Complex.ofReal_mul]
      dsimp only [c]
      ring

/-- L15's Fejér row: a complete first short interval and a restricted second short side. -/
def primeRow (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) : ℝ :=
  ∑ n' ∈ short, ∑ r ∈ Finset.range N, probabilityFejer p (2 * M) (N + r : ℕ) n' α

theorem primeRow_nonneg (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) :
    0 ≤ primeRow p M N short α :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ probabilityFejer_nonneg ..

theorem primeRow_expansion (p : ProbabilityWeight) (M N : ℕ) (short : Finset ℕ) (α : Torus) :
    (primeRow p M N short α : ℂ) = ∑ n' ∈ short, ∑ j ∈ rowFrequencies (2 * M),
      ((fejerCoeff (2 * M) j * correlation p (j * n') : ℝ) : ℂ) * dirichletBlock N (j • α) := by
  simp only [primeRow, Complex.ofReal_sum, probabilityFejer_expansion]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dirichletBlock, Finset.mul_sum, ← phase_mul, mul_comm j]

theorem primeRow_upper (p : ProbabilityWeight) {M : ℕ} (hM : 0 < M) (N : ℕ)
    (short : Finset ℕ) (α : Torus) :
    primeRow p M N short α ≤ (N : ℝ) * short.card * p.squareMass +
      ∑ n' ∈ short, ∑ j ∈ (rowFrequencies (2 * M)).erase 0,
        correlation p (j * n') * ‖dirichletBlock N (j • α)‖ := by
  classical
  let J := rowFrequencies (2 * M)
  have hj : (0 : ℤ) ∈ J := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hM' : 0 < 2 * M := by omega
  have hrow : ‖(primeRow p M N short α : ℂ)‖ = primeRow p M N short α :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (primeRow_nonneg ..))
  rw [← hrow, primeRow_expansion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n' ∈ short, (∑ j ∈ J,
        (fejerCoeff (2 * M) j * correlation p (j * n')) * ‖dirichletBlock N (j • α)‖) := by
      refine Finset.sum_le_sum fun n' _ ↦ (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (fejerCoeff_nonneg _ _)
        (correlation_nonneg _ _))]
    _ ≤ ∑ n' ∈ short, ((∑ j ∈ J.erase 0,
        correlation p (j * n') * ‖dirichletBlock N (j • α)‖) + (N : ℝ) * p.squareMass) := by
      refine Finset.sum_le_sum fun n' _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ hj]
      have hzero : ‖dirichletBlock N (0 : Torus)‖ = N := by
        simp [dirichletBlock, phase, Finset.sum_const, nsmul_eq_mul]
      simp only [zero_mul, zero_zsmul, fejerCoeff_zero hM', correlation_zero, one_mul, hzero,
        mul_comm p.squareMass]
      refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (correlation_nonneg _ _) (fejerCoeff_le_one hM' j)) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring





end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/PrimeDivisors.lean from Wang
section
/-! Bounds for the distinct prime divisors and all divisors of a nonzero difference. -/

open scoped BigOperators

namespace GoldbachT12
namespace L15

theorem prime_divisor_count {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ n) : (s.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have hsub : s ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2, hn⟩
  have hprod : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
  have hpow : 2 ^ s.card ≤ n := calc
    _ = ∏ _p ∈ s, 2 := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp ↦ (hs p hp).1.two_le)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod
  have hreal : (2 : ℝ) ^ s.card ≤ (n : ℝ) := by exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal

/-- The divisor function admits a uniform subpower bound. -/
theorem divisor_count_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K * (n : ℝ)^ε := by
  let r : ℝ := (2 : ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let A : ℝ := max 1 (r - 1)⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hAr : 1 ≤ A * (r - 1) := calc
    _ = (r - 1)⁻¹ * (r - 1) := (inv_mul_cancel₀ (sub_pos.mpr hr).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hr.le)
  have hnsmall (k : ℕ) : (k : ℝ) + 1 ≤ A * r ^ k := calc
    _ ≤ A * (1 + (k : ℝ) * (r - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left hAr (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow (by linarith) k) hA0
  have hnlarge (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, add_comm] using
      one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 2 by norm_num) k
  refine ⟨A ^ B, pow_pos (zero_lt_one.trans_le hA) _, ?_⟩
  intro n hn
  let P := n.primeFactors
  let a (p : ℕ) : ℝ := if p < B then A else 1
  have hprodA : (∏ p ∈ P, a p) ≤ A ^ B := by
    have hsub : P.filter (· < B) ⊆ Finset.range B := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hc : (P.filter (· < B)).card ≤ B := by simpa using Finset.card_le_card hsub
    dsimp only [a]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    exact pow_le_pow_right₀ hA hc
  have hprodN : (∏ p ∈ P, ((p : ℝ)^ε) ^ n.factorization p) = (n : ℝ)^ε := by
    have heq (p : ℕ) : ((p : ℝ)^ε) ^ n.factorization p = ((p ^ n.factorization p : ℕ) : ℝ)^ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (α := ℝ) _), mul_comm ε,
        Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) _), ← Nat.cast_pow]
    simp_rw [heq]
    calc
      _ = (∏ p ∈ P, ((p ^ n.factorization p : ℕ) : ℝ)) ^ ε :=
        Real.finsetProd_rpow P (fun p ↦ ((p ^ n.factorization p : ℕ) : ℝ))
          (fun p _ ↦ Nat.cast_nonneg _) ε
      _ = _ := by
        have hN : ∏ p ∈ P, p ^ n.factorization p = n := (Nat.prod_primeFactors_pow_factorization hn).symm
        rw [← Nat.cast_prod, hN]
  have hfactor (p : ℕ) (hp : p ∈ P) :
      (n.factorization p : ℝ) + 1 ≤ a p * ((p : ℝ)^ε) ^ n.factorization p := by
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpε : r ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) htwo hε.le
    by_cases hpB : p < B
    · dsimp only [a]
      rw [ite_eq_left hpB]
      exact (hnsmall _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hpε _) hA0)
    · have hBP : (B : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt hpB
      have hb : (2 : ℝ) ^ (1 / ε) ≤ (B : ℝ) := Nat.le_ceil _
      have hl := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (hb.trans hBP) hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hε.ne', Real.rpow_one] at hl
      dsimp only [a]
      rw [ite_eq_right hpB, one_mul]
      exact (hnlarge _).trans (pow_le_pow_left₀ (by norm_num) hl _)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ P, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]; push_cast; rfl
    _ ≤ ∏ p ∈ P, a p * ((p : ℝ)^ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun p _ ↦ by positivity) hfactor
    _ = (∏ p ∈ P, a p) * (n : ℝ)^ε := by rw [Finset.prod_mul_distrib, hprodN]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprodA (Real.rpow_nonneg (Nat.cast_nonneg _) _)




end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/PrimeCharge.lean from Wang
section
/-! Charging each nonzero difference to the primes that divide it. -/

open scoped BigOperators

namespace GoldbachT12
namespace L15

noncomputable section

theorem support_difference_bound (p : ProbabilityWeight) {P : ℝ} (hp : p.HasSpanAtMost P)
    {x y : ℤ} (hx : x ∈ p.coeff.support) (hy : y ∈ p.coeff.support) : ((x - y).natAbs : ℝ) ≤ P := by
  obtain ⟨m, hm⟩ := hp
  have hx₁ : (m : ℝ) ≤ x := by exact_mod_cast (hm x hx).1
  have hy₁ : (m : ℝ) ≤ y := by exact_mod_cast (hm y hy).1
  have hx₂ : (x : ℝ) - m ≤ P := by simpa only [Int.cast_sub] using (hm x hx).2
  have hy₂ : (y : ℝ) - m ≤ P := by simpa only [Int.cast_sub] using (hm y hy).2
  have ha : ((x - y).natAbs : ℝ) = |((x - y : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ha, Int.cast_sub, abs_le]
  constructor <;> linarith

theorem prime_divisors_of_difference {x y : ℤ} (hxy : x ≠ y) {A : Finset ℕ}
    (hA : ∀ n ∈ A, Nat.Prime n) :
    ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) * Real.log 2 ≤ Real.log (x - y).natAbs := by
  refine prime_divisor_count (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy)) _ fun n hn ↦ ?_
  obtain ⟨hnA, hnD⟩ := Finset.mem_filter.mp hn
  exact ⟨hA n hnA, Int.natCast_dvd.mp hnD⟩

/-- A fixed nonzero difference determines at most one quotient for each short prime. -/
theorem correlation_prime_charge (p : ProbabilityWeight) (A : Finset ℕ) (J : Finset ℤ)
    (hA : ∀ n ∈ A, Nat.Prime n) (hJ : (0 : ℤ) ∉ J) (cost : ℕ → ℤ → ℝ)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hcard : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) ≤ D)
    (hcost : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, ∀ n ∈ A, ∀ j ∈ J,
      x - y = j * n → cost n j ≤ B) :
    ∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * cost n j ≤ D * B := by
  classical
  let S₀ := p.coeff.support
  let w : ℤ → ℝ := p.coeff
  let charge (x y : ℤ) (n : ℕ) (j : ℤ) := if x - y = j * n then cost n j else 0
  have hsum (x y : ℤ) (hx : x ∈ S₀) (hy : y ∈ S₀) : ∑ n ∈ A, ∑ j ∈ J, charge x y n j ≤ D * B := by
    by_cases hxy : x = y
    · have hz (n : ℕ) (hn : n ∈ A) (j : ℤ) (hj : j ∈ J) : charge x y n j = 0 := by
        have hj0 : j ≠ 0 := fun h ↦ hJ (h ▸ hj)
        have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (hA n hn).ne_zero
        exact ite_eq_right (by rw [hxy, sub_self]; exact (mul_ne_zero hj0 hn0).symm)
      rw [show (∑ n ∈ A, ∑ j ∈ J, charge x y n j) = 0 from
        Finset.sum_eq_zero (fun n hn ↦ Finset.sum_eq_zero (fun j hj ↦ hz n hn j hj))]
      exact mul_nonneg hD hB
    · calc
        _ ≤ ∑ n ∈ A, if (n : ℤ) ∣ x - y then B else 0 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (hA n hn).ne_zero
          by_cases hex : ∃ j ∈ J, x - y = j * n
          · obtain ⟨j, hj, hd⟩ := hex
            rw [Finset.sum_eq_single j]
            · have hdiv : (n : ℤ) ∣ x - y := ⟨j, hd.trans (mul_comm _ _)⟩
              simpa [charge, hd, hdiv] using hcost x hx y hy n hn j hj hd
            · intro k hk hkj
              exact ite_eq_right fun h ↦ hkj (mul_right_cancel₀ hn0 (h.symm.trans hd))
            · exact fun h ↦ (h hj).elim
          · rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (fun h ↦ hex ⟨j, hj, h⟩))]
            split <;> simp [hB]
        _ = ((A.filter (fun n : ℕ ↦ (n : ℤ) ∣ x - y)).card : ℝ) * B := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcard x hx y hy hxy) hB
  have hswap : (∑ n ∈ A, ∑ j ∈ J, correlation p (j * n) * cost n j) =
      ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * (∑ n ∈ A, ∑ j ∈ J, charge x y n j) := calc
    _ = ∑ n ∈ A, ∑ j ∈ J, ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * charge x y n j := by
      simp only [correlation, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, charge, w, S₀]
    _ = ∑ x ∈ S₀, ∑ y ∈ S₀, ∑ n ∈ A, ∑ j ∈ J, (w x * w y) * charge x y n j := by
      simp only [Finset.sum_comm (s := J) (t := S₀), Finset.sum_comm (s := A) (t := S₀)]
    _ = _ := by simp only [Finset.mul_sum]
  rw [hswap]
  calc
    _ ≤ ∑ x ∈ S₀, ∑ y ∈ S₀, (w x * w y) * (D * B) := by
      refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_left (hsum x y hx hy) (mul_nonneg (p.nonneg x) (p.nonneg y))
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, S₀, w, p.mass_one, one_mul]





end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/RationalSamples.lean from Wang
section
/-! Complete numerator samples at a common offset, used to bound the Farey envelope. -/

open scoped BigOperators ComplexConjugate

namespace GoldbachT12
namespace L15

noncomputable section

def rationalPoint (b : ℤ) (q : ℕ) : Torus := ((b : ℝ) / (q : ℝ) : ℝ)

theorem phase_add_arg (h : ℤ) (x y : Torus) : phase h (x + y) = phase h x * phase h y := by
  simp only [phase, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem phase_nsmul_arg (h : ℤ) (q : ℕ) (α : Torus) : phase h (q • α) = phase h α ^ q := by
  induction q with
  | zero => simp [phase]
  | succ q ih => rw [succ_nsmul, phase_add_arg, ih, pow_succ]

private theorem nsmul_reciprocal (b : ℕ) (q : ℕ) : b • rationalPoint 1 q = rationalPoint b q := by
  unfold rationalPoint
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  push_cast
  congr 1
  ring

theorem complete_rational_character {q : ℕ} (hq : 0 < q) (h : ℤ) :
    ∑ b ∈ Finset.range q, phase h (rationalPoint b q) = if (q : ℤ) ∣ h then (q : ℂ) else 0 := by
  let α := rationalPoint 1 q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx : h • α = rationalPoint h q := by
    unfold α rationalPoint
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    push_cast
    congr 1
    ring
  have hz : phase h α = 1 ↔ (q : ℤ) ∣ h := by
    have hu : phase h α = 1 ↔ h • α = 0 := by
      rw [phase, fourier_apply]
      have h1 : ((AddCircle.toCircle (0 : Torus) : Circle) : ℂ) = 1 := by simp
      rw [← h1]
      exact Subtype.coe_injective.eq_iff.trans ((AddCircle.injective_toCircle one_ne_zero).eq_iff)
    rw [hu, hx, rationalPoint, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul, mul_one, eq_div_iff hq'] at hk
      refine ⟨k, ?_⟩
      exact_mod_cast hk.symm.trans (mul_comm _ _)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      push_cast
      rw [mul_comm, mul_div_cancel_right₀ _ hq']
  have hp : phase h α ^ q = 1 := by
    rw [← phase_nsmul_arg, show q • α = rationalPoint q q from nsmul_reciprocal q q, rationalPoint]
    push_cast
    rw [div_self hq', AddCircle.coe_period]
    simp [phase]
  simp only [← nsmul_reciprocal, ← show α = rationalPoint 1 q by rfl, phase_nsmul_arg]
  by_cases hd : (q : ℤ) ∣ h
  · simp [hz.mpr hd, hd, Finset.sum_const, nsmul_eq_mul]
  · rw [ite_eq_right hd]
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt hz.mp hd))
    rw [geom_sum_mul, hp, sub_self, zero_mul]

private def sampleWeight (Q : ℕ) (h : ℤ) : ℝ :=
  ∑ q ∈ Finset.Ico Q (2 * Q), if (q : ℤ) ∣ h then (q : ℝ) else 0

private theorem sampleWeight_nonneg (Q : ℕ) (h : ℤ) : 0 ≤ sampleWeight Q h := by
  unfold sampleWeight
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

private theorem sampleWeight_zero (Q : ℕ) : sampleWeight Q 0 ≤ 2 * (Q : ℝ)^2 := calc
  _ ≤ ∑ _q ∈ Finset.Ico Q (2 * Q), (2 * (Q : ℝ)) := by
    unfold sampleWeight
    refine Finset.sum_le_sum fun q hq ↦ ?_
    simpa using (show (q : ℝ) ≤ 2 * Q by exact_mod_cast (Finset.mem_Ico.mp hq).2.le)
  _ = _ := by
    simp only [Finset.sum_const, Nat.card_Ico, show 2 * Q - Q = Q by omega, nsmul_eq_mul]
    ring

private theorem sampleWeight_ne_zero (Q : ℕ) {h : ℤ} (hh : h ≠ 0) {D : ℝ}
    (hD : (h.natAbs.divisors.card : ℝ) ≤ D) : sampleWeight Q h ≤ 2 * Q * D := by
  classical
  let I := Finset.Ico Q (2 * Q)
  let J := I.filter fun q : ℕ ↦ (q : ℤ) ∣ h
  have hJ : J ⊆ h.natAbs.divisors := fun q hq ↦ Nat.mem_divisors.mpr
    ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hq).2, Int.natAbs_ne_zero.mpr hh⟩
  have hc : (J.card : ℝ) ≤ D := (by exact_mod_cast Finset.card_le_card hJ :
    (J.card : ℝ) ≤ (h.natAbs.divisors.card : ℝ)).trans hD
  unfold sampleWeight
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _q ∈ J, (2 * (Q : ℝ)) := Finset.sum_le_sum fun q hq ↦ by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2.le
    _ = (2 * (Q : ℝ)) * J.card := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- The shared-offset square mean over a denominator block, with the diagonal separated. -/
theorem rational_samples_square_le (p : ProbabilityWeight) {Q : ℕ} (hQ : 0 < Q) (β : Torus) {D : ℝ}
    (hD : 0 ≤ D) (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D) :
    ∑ q ∈ Finset.Ico Q (2 * Q), ∑ b ∈ Finset.range q, ‖p.fourier (rationalPoint b q + β)‖^2 ≤
      2 * (Q : ℝ)^2 * p.squareMass + 2 * Q * D := by
  classical
  let I := Finset.Ico Q (2 * Q)
  let A := p.coeff.support
  let w : ℤ → ℝ := p.coeff
  let c (x y : ℤ) : ℂ := (w x : ℂ) * (w y : ℂ) * phase (x - y) β
  let lhs : ℝ := ∑ q ∈ I, ∑ b ∈ Finset.range q, ‖p.fourier (rationalPoint b q + β)‖^2
  have hterm (q b : ℕ) : (‖p.fourier (rationalPoint b q + β)‖^2 : ℝ) =
      (∑ x ∈ A, ∑ y ∈ A, c x y * phase (x - y) (rationalPoint b q)).re := by
    have hc := norm_sum_phase_sq A (fun x ↦ (w x : ℂ)) id (rationalPoint b q + β)
    simp only [id_eq, Complex.conj_ofReal] at hc
    have h0 := congrArg Complex.re hc
    rw [Complex.ofReal_re] at h0
    change ‖p.fourier (rationalPoint b q + β)‖^2 = _ at h0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [phase_add_arg]
    dsimp only [c]
    ring
  have hlhs : lhs = (∑ x ∈ A, ∑ y ∈ A, c x y * (sampleWeight Q (x - y) : ℂ)).re := calc
    _ = (∑ q ∈ I, ∑ b ∈ Finset.range q, ∑ x ∈ A, ∑ y ∈ A,
        c x y * phase (x - y) (rationalPoint b q)).re := by
      simp only [lhs, hterm, Complex.re_sum]
    _ = (∑ q ∈ I, ∑ x ∈ A, ∑ y ∈ A, c x y * (if (q : ℤ) ∣ x-y then (q : ℂ) else 0)).re := by
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := hQ.trans_le (Finset.mem_Ico.mp hq).1
      simp only [Finset.sum_comm (s := Finset.range q) (t := A), ← Finset.mul_sum,
        complete_rational_character hq']
    _ = _ := by
      congr 1
      simp only [sampleWeight, Complex.ofReal_sum, ← Finset.mul_sum,
        Finset.sum_comm (s := I) (t := A), Complex.ofReal_natCast, apply_ite Complex.ofReal,
        Complex.ofReal_zero, I]
  have hw (x : ℤ) : 0 ≤ w x := p.nonneg x
  have hsplit (x y : ℤ) (hx : x ∈ A) (hy : y ∈ A) :
     (c x y * (sampleWeight Q (x - y) : ℂ)).re ≤
        (if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) + w x * w y * (2 * Q * D) := by
    by_cases hxy : x = y
    · subst y
      simp only [c, sub_self, phase_zero, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, ite_true]
      have h₁ := mul_le_mul_of_nonneg_left (sampleWeight_zero Q) (mul_nonneg (hw x) (hw x))
      have h₂ : 0 ≤ w x * w x * (2 * Q * D) :=
        mul_nonneg (mul_nonneg (hw x) (hw x)) (by positivity)
      simpa only [pow_two] using h₁.trans (le_add_of_nonneg_right h₂)
    · have h₁ : ‖c x y * (sampleWeight Q (x - y) : ℂ)‖ ≤ w x * w y * (2 * Q * D) := by
        simp only [c, norm_mul, norm_phase, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hw x), Real.norm_of_nonneg (hw y),
          Real.norm_of_nonneg (sampleWeight_nonneg ..)]
        exact mul_le_mul_of_nonneg_left (sampleWeight_ne_zero Q (sub_ne_zero.mpr hxy) (hdiv x hx y hy hxy))
          (mul_nonneg (p.nonneg x) (p.nonneg y))
      simpa only [ite_eq_right hxy, zero_add] using (Complex.re_le_norm _).trans h₁
  change lhs ≤ _
  rw [hlhs, Complex.re_sum]
  simp only [Complex.re_sum]
  refine (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hsplit x y hx hy).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have hdiag (x : ℤ) (hx : x ∈ A) :
      (∑ y ∈ A, if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) = w x^2 * (2 * (Q : ℝ)^2) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h hx).elim
  have hc : ∑ x ∈ A, (∑ y ∈ A, if x = y then w x^2 * (2 * (Q : ℝ)^2) else 0) =
      p.squareMass * (2 * (Q : ℝ)^2) := by
    change _ = (∑ x ∈ A, w x^2) * (2 * (Q : ℝ)^2)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hdiag
  rw [hc]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, A, w, p.mass_one, one_mul]
  ring




end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/Schur.lean from Wang
section
/-! Continuous Schur estimates on measurable subsets of the circle. -/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

theorem integrable_of_continuous_compact {T E : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [CompactSpace T] [NormedAddCommGroup E] {μ : Measure T}
    [IsFiniteMeasure μ] {f : T → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem symmetric_schur {V : Set Torus} (hV : MeasurableSet V) {K : Torus × Torus → ℝ}
    (hK : Continuous K) (hK₀ : ∀ x, 0 ≤ K x) (hKswap : ∀ x y, K (y, x) = K (x, y))
    {z : Torus → ℂ} (hz : Continuous z) {B : ℝ}
    (hrow : ∀ x ∈ V, ∫ y in V, K (x, y) ∂haar ≤ B) :
    ∫ xy : Torus × Torus, ‖z xy.1‖ * ‖z xy.2‖ * K xy
        ∂((haar.restrict V).prod (haar.restrict V)) ≤ B * ∫ x in V, ‖z x‖^2 ∂haar := by
  let μ := haar.restrict V
  let f (xy : Torus × Torus) := ‖z xy.1‖^2 * K xy
  have hfcont : Continuous f := ((hz.comp continuous_fst).norm.pow 2).mul hK
  have hfi : Integrable f (μ.prod μ) := integrable_of_continuous_compact hfcont
  have hfi' : Integrable (fun xy : Torus × Torus ↦ f xy.swap) (μ.prod μ) :=
    integrable_of_continuous_compact (hfcont.comp continuous_swap)
  have hinner : (fun x ↦ ∫ y, f (x, y) ∂μ) = (fun x ↦ ‖z x‖^2 * ∫ y, K (x, y) ∂μ) := by
    funext x
    change (∫ y, ‖z x‖^2 * K (x, y) ∂μ) = _
    rw [integral_const_mul]
  have hleft : Integrable (fun xy : Torus × Torus ↦ ‖z xy.1‖ * ‖z xy.2‖ * K xy) (μ.prod μ) :=
    integrable_of_continuous_compact (((hz.comp continuous_fst).norm.mul
      (hz.comp continuous_snd).norm).mul hK)
  change ∫ xy : Torus × Torus, ‖z xy.1‖ * ‖z xy.2‖ * K xy ∂(μ.prod μ) ≤ _
  calc
    _ ≤ ∫ xy : Torus × Torus, (1 / 2 : ℝ) * (f xy + f xy.swap) ∂(μ.prod μ) := by
      refine integral_mono hleft ((hfi.add hfi').const_mul _) fun xy ↦ ?_
      obtain ⟨x, y⟩ := xy
      have hab : ‖z x‖ * ‖z y‖ ≤ (1 / 2 : ℝ) * (‖z x‖^2 + ‖z y‖^2) := by
        nlinarith [sq_nonneg (‖z x‖ - ‖z y‖)]
      dsimp only [f, Prod.swap]
      rw [hKswap x y, ← add_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hab (hK₀ (x, y))
    _ = ∫ xy : Torus × Torus, f xy ∂(μ.prod μ) := by
      rw [integral_const_mul, integral_add hfi hfi', integral_prod_swap f]
      ring
    _ = ∫ x in V, ‖z x‖^2 * (∫ y in V, K (x, y) ∂haar) ∂haar := by
      rw [integral_prod f hfi, hinner]
    _ ≤ ∫ x in V, ‖z x‖^2 * B ∂haar := by
      refine setIntegral_mono_on ?_ (integrable_of_continuous_compact ((hz.norm.pow 2).mul_const B))
        hV (fun x hx ↦ mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _))
      have h := hfi.integral_prod_left
      rw [hinner] at h
      exact h
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- The quadratic pairing for a finite family, written as an integral on the product circle. -/
theorem pairing_square_integral {ι : Type*} (I : Finset ι) (k : ι → ℝ)
    (g : ι → Torus → ℂ) (hg : ∀ i ∈ I, Continuous (g i)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    ((∑ i ∈ I, k i * ‖∫ x, g i x ∂μ‖^2 : ℝ) : ℂ) =
      ∫ xy : Torus × Torus, ∑ i ∈ I, (k i : ℂ) * (g i xy.1 * conj (g i xy.2)) ∂(μ.prod μ) := by
  rw [Complex.ofReal_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', integral_const_mul]
    rw [integral_prod_mul (g i) (fun y ↦ conj (g i y)), integral_conj]
  · intro i hi
    exact integrable_of_continuous_compact (continuous_const.mul
      (((hg i hi).comp continuous_fst).mul (Complex.continuous_conj.comp ((hg i hi).comp continuous_snd))))

def shortMode (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x : Torus) : ℂ :=
  ∑ n ∈ A, b n * phase (u * n) x

theorem continuous_shortMode (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) : Continuous (shortMode A b u) :=
  continuous_finsetSum _ (fun _ _ ↦ continuous_const.mul (continuous_phase _))

def symmetricKernel (H : ℕ) (A : Finset ℕ) (xy : Torus × Torus) : ℝ :=
  ∑ n ∈ A, ∑ m ∈ A, fejerKernel H ((n : ℤ) • xy.1 - (m : ℤ) • xy.2)

theorem symmetricKernel_continuous (H : ℕ) (A : Finset ℕ) : Continuous (symmetricKernel H A) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ (continuous_fejerKernel H).comp
    (((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd))

theorem symmetricKernel_nonneg (H : ℕ) (A : Finset ℕ) (xy : Torus × Torus) : 0 ≤ symmetricKernel H A xy :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ fejerKernel_nonneg ..

theorem symmetricKernel_swap (H : ℕ) (A : Finset ℕ) (x y : Torus) :
    symmetricKernel H A (y, x) = symmetricKernel H A (x, y) := by
  unfold symmetricKernel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  change fejerKernel H ((m : ℤ) • y - (n : ℤ) • x) = fejerKernel H ((n : ℤ) • x - (m : ℤ) • y)
  rw [← neg_sub ((n : ℤ) • x), fejerKernel_neg]

private theorem phase_pair (u : ℤ) (n m : ℕ) (x y : Torus) :
    phase (u * n) x * conj (phase (u * m) y) = phase u ((n : ℤ) • x - (m : ℤ) • y) := by
  rw [phase_sub_arg, phase_mul, phase_mul]

theorem short_gram_expansion (H : ℕ) (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x y : Torus) :
    ∑ j ∈ rowFrequencies H, (fejerCoeff H j : ℂ) *
        (shortMode A b (u + j) x * conj (shortMode A b (u + j) y)) =
      ∑ n ∈ A, ∑ m ∈ A, (b n * conj (b m)) * (phase u ((n : ℤ) • x - (m : ℤ) • y) *
        fejerKernel H ((n : ℤ) • x - (m : ℤ) • y)) := by
  simp only [shortMode, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := rowFrequencies H) (t := A)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm (s := rowFrequencies H) (t := A)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fejer_expansion, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    _ = (b n * conj (b m)) * ((fejerCoeff H j : ℂ) *
        (phase ((u+j)*n) x * conj (phase ((u+j)*m) y))) := by ring
    _ = _ := by rw [phase_pair, phase_add]; ring

theorem norm_short_gram_le (H : ℕ) (A : Finset ℕ) (b : ℕ → ℂ) (u : ℤ) (x y : Torus)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n ∈ A, ‖b n‖ ≤ B) :
    ‖∑ j ∈ rowFrequencies H, (fejerCoeff H j : ℂ) *
        (shortMode A b (u + j) x * conj (shortMode A b (u + j) y))‖ ≤
      B^2 * symmetricKernel H A (x, y) := by
  rw [short_gram_expansion, symmetricKernel, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  simp only [norm_mul, Complex.norm_conj, norm_phase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (fejerKernel_nonneg ..), pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb m hm) (norm_nonneg _) hB)
    (fejerKernel_nonneg ..)





end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/FareyArcs.lean from Wang
section
/-! Comparing circle arcs with real intervals at a common rational denominator. -/

open scoped BigOperators
open Filter MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def centeredArc (t : Torus) (w : ℝ) : Set Torus := {x | ‖x - t‖ ≤ w}

theorem measurableSet_centeredArc (t : Torus) (w : ℝ) : MeasurableSet (centeredArc t w) :=
  (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet

theorem integral_centeredArc_le (t : Torus) (w : ℝ) {f : Torus → ℝ} (hf : Continuous f)
    (h₀ : ∀ α, 0 ≤ f α) :
    ∫ x in centeredArc t w, f x ∂haar ≤ ∫ x in Set.Icc (-w) w, f (t + (x : Torus)) := by
  let T : Set ℝ := Set.Ioc (-(1 / 2)) (-(1 / 2) + 1)
  let g := (centeredArc t w).indicator f
  let F (x : ℝ) := f (t + (x : Torus))
  have hF : Continuous F := hf.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ)))
  have hI : IntegrableOn F (Set.Icc (-w) w) volume := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hm : MeasurableSet (centeredArc t w) := measurableSet_centeredArc t w
  rw [← integral_indicator hm]
  change (∫ x, g x ∂haar) ≤ _
  rw [← integral_add_left_eq_self g t]
  have hv : (volume : Measure Torus) = haar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp [haar]
  rw [← hv, ← AddCircle.integral_preimage (T := (1 : ℝ)) (-(1 / 2)) (fun x ↦ g (t + x))]
  have hel (x : ℝ) (hx : x ∈ T) : g (t + (x : Torus)) = (Set.Icc (-w) w).indicator F x := by
    have hx' : |x| ≤ |(1 : ℝ)| / 2 := by
      have hh : -(1 / 2 : ℝ) < x ∧ x ≤ -(1 / 2 : ℝ) + 1 := hx
      rw [abs_one, abs_le]
      constructor <;> linarith
    have hxnorm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hx'
    have hi : t + (x : Torus) ∈ centeredArc t w ↔ x ∈ Set.Icc (-w) w := by
      change ‖t + (x : Torus) - t‖ ≤ w ↔ _
      rw [add_sub_cancel_left, hxnorm]
      exact abs_le
    by_cases h : x ∈ Set.Icc (-w) w
    · rw [Set.indicator_of_mem h]
      exact Set.indicator_of_mem (hi.mpr h) f
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_of_notMem (fun hh ↦ h (hi.mp hh)) f
  change (∫ x in T, g (t + (x : Torus))) ≤ _
  rw [setIntegral_congr_fun measurableSet_Ioc hel, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  exact setIntegral_mono_set hI (Eventually.of_forall (fun x ↦ h₀ _)) Set.inter_subset_left.eventuallySubset

private theorem rationalPoint_emod (b : ℤ) {q : ℕ} (hq : q ≠ 0) :
    rationalPoint (b % (q : ℤ)) q = rationalPoint b q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h₁ := Int.emod_add_mul_ediv b (q : ℤ)
  have h₂ : (b : ℝ) / q = (((b % (q : ℤ)) : ℤ) : ℝ) / q + ((b / (q : ℤ) : ℤ) : ℝ) := by
    have hh : (((b % (q : ℤ)) : ℤ) : ℝ) + (q : ℝ) * ((b / (q : ℤ) : ℤ) : ℝ) = b := by
      exact_mod_cast h₁
    field_simp
    linarith
  unfold rationalPoint
  rw [h₂, AddCircle.coe_add]
  have hy : (((b / (q : ℤ) : ℤ) : ℝ) : Torus) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨_, by rw [zsmul_eq_mul, mul_one]⟩
  rw [hy, add_zero]

theorem chart_arc_mem {X Q : ℕ} {H : ℝ} (hX : 0 < X) (hQ : 0 < Q) (chart : FareyChart X)
    (α : Torus) (hq : chart.denominator α ∈ Finset.Ico Q (2 * Q)) (hH : chart.height α ≤ H) :
    ∃ q ∈ Finset.Ico Q (2 * Q), ∃ b ∈ Finset.range q,
      α ∈ centeredArc (rationalPoint b q) (H / ((Q : ℝ) * X)) := by
  let q := chart.denominator α
  let a := chart.numerator α
  have hq₀ : 0 < q := chart.denominator_pos α
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq₀
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hm₀ : 0 ≤ a % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq₀.ne')
  have hm₁ : a % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq₀)
  let b := (a % (q : ℤ)).toNat
  refine ⟨q, hq, b, Finset.mem_range.mpr (show b < q by dsimp [b]; omega), ?_⟩
  have hb : (b : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hm₀
  have hrep : rationalPoint b q + (chart.offset α : Torus) = α := by
    rw [hb, rationalPoint_emod _ hq₀.ne', rationalPoint, ← AddCircle.coe_add]
    exact chart.represents α
  have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hq).1
  have hβ : |chart.offset α| ≤ H / ((Q : ℝ) * X) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hβ' := mul_le_mul_of_nonneg_right hqQ (show 0 ≤ (X : ℝ) * |chart.offset α| by positivity)
    have hEq : chart.height α = (q : ℝ) * (1 + X * |chart.offset α|) := rfl
    linarith only [hEq, hH, hβ', hq'.le]
  change ‖α - rationalPoint b q‖ ≤ _
  rw [← hrep, add_sub_cancel_left]
  exact (by simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (m := chart.offset α)) :
    ‖(chart.offset α : Torus)‖ ≤ |chart.offset α|).trans hβ




end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/FareyEnvelope.lean from Wang
section
/-! The large-spectrum Farey envelope, with dyadic denominator and height shells. -/

open Filter MeasureTheory
open scoped BigOperators

namespace GoldbachT12
namespace L15

noncomputable section

theorem integral_finset_cover_le {T ι : Type*} [MeasurableSpace T] {μ : Measure T}
    {U : Set T} (hU : MeasurableSet U) {f : T → ℝ} (hf : Integrable f μ) (h₀ : ∀ x, 0 ≤ f x)
    (I : Finset ι) (A : ι → Set T) (hA : ∀ i ∈ I, MeasurableSet (A i))
    (hcover : ∀ x ∈ U, ∃ i ∈ I, x ∈ A i) :
    ∫ x in U, f x ∂μ ≤ ∑ i ∈ I, ∫ x in A i, f x ∂μ := by
  classical
  let g (i : ι) := (A i).indicator f
  have hg (i : ι) (hi : i ∈ I) : Integrable (g i) μ := hf.indicator (hA i hi)
  have hg₀ (i : ι) (x : T) : 0 ≤ g i x := by
    by_cases hx : x ∈ A i
    · simpa only [g, Set.indicator_of_mem hx] using h₀ x
    · simp [g, Set.indicator_of_notMem hx]
  calc
    _ ≤ ∫ x in U, (∑ i ∈ I, g i x) ∂μ := by
      refine setIntegral_mono_on hf.integrableOn
        (integrable_finsetSum _ (fun i hi ↦ (hg i hi).integrableOn)) hU fun x hx ↦ ?_
      obtain ⟨i, hi, hix⟩ := hcover x hx
      have hh := Finset.single_le_sum (fun j (_ : j ∈ I) ↦ hg₀ j x) hi
      simpa only [g, Set.indicator_of_mem hix] using hh
    _ ≤ ∫ x, (∑ i ∈ I, g i x) ∂μ := setIntegral_le_integral
      (integrable_finsetSum _ hg) (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun i _ ↦ hg₀ i x)
    _ = _ := by
      rw [integral_finsetSum _ hg]
      exact Finset.sum_congr rfl fun i hi ↦ integral_indicator (hA i hi)

theorem farey_height_measurable {X : ℕ} (chart : FareyChart X) : Measurable chart.height := by
  have h : Measurable (fun q : ℕ ↦ (q : ℝ)) := measurable_of_countable _
  exact (h.comp chart.denominator_measurable).mul (measurable_const.add
    (measurable_const.mul (continuous_abs.measurable.comp chart.offset_measurable)))

theorem measurableSet_probability_spectrum (p : ProbabilityWeight) (σ : ℝ) : MeasurableSet (S p σ) :=
  (isClosed_le continuous_const (continuous_probability_fourier p).norm).measurableSet

theorem measurableSet_upper_spectrum {X : ℕ} (p : ProbabilityWeight) (σ ρ : ℝ)
    (chart : FareyChart X) : MeasurableSet (S' p σ ρ chart) :=
  (measurableSet_probability_spectrum p σ).inter (measurableSet_le measurable_const (farey_height_measurable chart))

theorem farey_height_ge_denominator {X : ℕ} (chart : FareyChart X) (α : Torus) :
    (chart.denominator α : ℝ) ≤ chart.height α := by
  unfold FareyChart.height
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem farey_height_ge_one {X : ℕ} (chart : FareyChart X) (α : Torus) : 1 ≤ chart.height α :=
  (show (1 : ℝ) ≤ (chart.denominator α : ℝ) by exact_mod_cast chart.denominator_pos α).trans
    (farey_height_ge_denominator chart α)

theorem wide_farey_height_le {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X) (α : Torus) :
    chart.toFareyChart.height α ≤ 3 * (X : ℝ) := by
  have hq : 0 < (chart.denominator α : ℝ) := by exact_mod_cast chart.denominator_pos α
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hsq : 1 ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hX₁)
  have hqX : (chart.denominator α : ℝ) ≤ X := by
    exact_mod_cast (chart.denominator_le α).trans (Nat.sqrt_le_self X)
  have hoff := (le_div_iff₀ (by positivity : 0 < (chart.denominator α : ℝ) * Real.sqrt X)).mp (chart.offset_le α)
  have hnorm : (chart.denominator α : ℝ) * |chart.offset α| ≤ 2 := calc
    _ ≤ (chart.denominator α : ℝ) * |chart.offset α| * Real.sqrt X :=
      le_mul_of_one_le_right (by positivity) hsq
    _ ≤ _ := by nlinarith only [hoff]
  unfold FareyChart.height
  nlinarith only [hqX, mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (α := ℝ) X)]

private theorem farey_shell_fourier {X Q : ℕ} (hX : 0 < X) (hQ : 0 < Q) (chart : FareyChart X)
    (p : ProbabilityWeight) {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D)
    {V : Set Torus} (hV : MeasurableSet V)
    (hden : ∀ α ∈ V, chart.denominator α ∈ Finset.Ico Q (2 * Q))
    (hheight : ∀ α ∈ V, chart.height α ≤ H) :
    ∫ α in V, ‖p.fourier α‖^2 ∂haar ≤ 4 * H / X * ((Q : ℝ) * p.squareMass + D) := by
  let I := Finset.Ico Q (2 * Q)
  let w := H / ((Q : ℝ) * X)
  let arcs (qb : (_ : ℕ) × ℕ) := centeredArc (rationalPoint qb.2 qb.1) w
  let f (α : Torus) := ‖p.fourier α‖^2
  let R := Set.Icc (-w) w
  have hf : Continuous f := (continuous_probability_fourier p).norm.pow 2
  have hA (qb : (_ : ℕ) × ℕ) : MeasurableSet (arcs qb) := measurableSet_centeredArc _ _
  have hcover (α : Torus) (hα : α ∈ V) : ∃ qb ∈ I.sigma (fun q ↦ Finset.range q), α ∈ arcs qb := by
    obtain ⟨q, hq, b, hb, ha⟩ := chart_arc_mem hX hQ chart α (hden α hα) (hheight α hα)
    exact ⟨⟨q,b⟩, Finset.mem_sigma.mpr ⟨hq,hb⟩, ha⟩
  let off (q b : ℕ) (t : ℝ) := f (rationalPoint b q + (t : Torus))
  have hoff (q b : ℕ) : IntegrableOn (off q b) R volume :=
    (hf.comp (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ)))).continuousOn.integrableOn_compact isCompact_Icc
  have hint : IntegrableOn (fun t ↦ ∑ q ∈ I, ∑ b ∈ Finset.range q, off q b t) R volume :=
    integrable_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun b _ ↦ hoff q b))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  calc
    _ ≤ ∑ qb ∈ I.sigma (fun q ↦ Finset.range q), ∫ α in arcs qb, f α ∂haar :=
      integral_finset_cover_le hV (integrable_of_continuous_compact hf) (fun _ ↦ sq_nonneg _) _ arcs
        (fun qb _ ↦ hA qb) hcover
    _ ≤ ∑ qb ∈ I.sigma (fun q ↦ Finset.range q), ∫ t in R, off qb.1 qb.2 t :=
      Finset.sum_le_sum fun qb _ ↦ integral_centeredArc_le _ _ hf (fun _ ↦ sq_nonneg _)
    _ = ∫ t in R, ∑ q ∈ I, ∑ b ∈ Finset.range q, off q b t := by
      rw [Finset.sum_sigma, integral_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun b _ ↦ hoff q b))]
      exact Finset.sum_congr rfl fun q _ ↦ (integral_finsetSum _ (fun b _ ↦ hoff q b)).symm
    _ ≤ ∫ _t in R, 2 * (Q : ℝ)^2 * p.squareMass + 2 * Q * D :=
      setIntegral_mono_on hint (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc (fun t _ ↦ rational_samples_square_le p hQ (t : Torus) hD hdiv)
    _ = _ := by
      have hs : 0 ≤ w - -w := by linarith
      simp only [integral_const, R, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal hs, smul_eq_mul, w]
      field_simp
      ring

private def heightShell {X : ℕ} (chart : FareyChart X) (i j : ℕ) : Set Torus :=
  {α | chart.denominator α ∈ Finset.Ico (2^j) (2 * 2^j)} ∩
  {α | (2 : ℝ)^i ≤ chart.height α ∧ chart.height α < 2 * (2 : ℝ)^i}

private theorem heightShell_measurable {X : ℕ} (chart : FareyChart X) (i j : ℕ) :
    MeasurableSet (heightShell chart i j) := by
  refine (chart.denominator_measurable (Finset.finite_toSet _).measurableSet).inter ?_
  exact (measurableSet_le measurable_const (farey_height_measurable chart)).inter
    (measurableSet_lt (farey_height_measurable chart) measurable_const)

private theorem nat_dyad_mem {n : ℕ} (hn : 0 < n) : n ∈ Finset.Ico (2^Nat.log 2 n) (2 * 2^Nat.log 2 n) := by
  refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn.ne', ?_⟩
  simpa only [pow_succ, Nat.mul_comm 2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

private theorem real_dyad_mem {b : ℝ} (hb : 1 ≤ b) :
    (2 : ℝ)^Nat.log 2 ⌊b⌋₊ ≤ b ∧ b < 2 * (2 : ℝ)^Nat.log 2 ⌊b⌋₊ := by
  have hb' : 0 < ⌊b⌋₊ := Nat.floor_pos.mpr hb
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (nat_dyad_mem hb')
  refine ⟨(by exact_mod_cast hlo : (2 : ℝ)^Nat.log 2 ⌊b⌋₊ ≤ (⌊b⌋₊ : ℝ)).trans
    (Nat.floor_le (by linarith)), ?_⟩
  exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ b)).mp hhi

/-- L15 (1) with an explicit dyadic count and a uniform divisor budget. -/
theorem integral_farey_envelope {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y →
      ((x - y).natAbs.divisors.card : ℝ) ≤ D) :
    ∫ α in S' p σ ρ chart.toFareyChart, ((X : ℝ) / chart.toFareyChart.height α)^2 ∂haar ≤
      16 * (Nat.log 2 (3 * X) + 1 : ℝ)^2 * (σ^2)⁻¹ * X * (p.squareMass + D / (X : ℝ)^ρ) := by
  classical
  let c := chart.toFareyChart
  let U := S' p σ ρ c
  let I := Finset.range (Nat.log 2 (3 * X) + 1)
  let G (α : Torus) : ℝ := ((X : ℝ) / c.height α)^2
  let A (ij : ℕ × ℕ) := U ∩ heightShell c ij.1 ij.2
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hU : MeasurableSet U := measurableSet_upper_spectrum p σ ρ c
  have hA (ij : ℕ × ℕ) : MeasurableSet (A ij) := hU.inter (heightShell_measurable c _ _)
  have hmass : 0 ≤ p.squareMass := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG₀ (α : Torus) : 0 ≤ G α := sq_nonneg _
  have hGint : Integrable G haar := by
    apply (integrable_const ((X : ℝ)^2)).mono'
      ((measurable_const.div (farey_height_measurable c)).pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall fun α ↦ ?_
    change ‖G α‖ ≤ (X : ℝ)^2
    rw [Real.norm_of_nonneg (hG₀ α)]
    exact pow_le_pow_left₀ (div_nonneg hX'.le (zero_le_one.trans (farey_height_ge_one c α)))
      (div_le_self hX'.le (farey_height_ge_one c α)) 2
  have hcover (α : Torus) (hα : α ∈ U) : ∃ ij ∈ I.product I, α ∈ A ij := by
    let i := Nat.log 2 ⌊c.height α⌋₊
    let j := Nat.log 2 (c.denominator α)
    have hi : i ≤ Nat.log 2 (3 * X) := Nat.log_mono_right (Nat.floor_le_of_le (by
      exact_mod_cast wide_farey_height_le hX chart α))
    have hj0 : c.denominator α ≤ 3 * X := (c.denominator_le α).trans ((Nat.sqrt_le_self X).trans (by omega))
    have hj : j ≤ Nat.log 2 (3 * X) := Nat.log_mono_right hj0
    exact ⟨(i,j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, hα, nat_dyad_mem (c.denominator_pos α),
        real_dyad_mem (farey_height_ge_one c α)⟩
  let C : ℝ := 16 * (σ^2)⁻¹ * X * (p.squareMass + D / (X : ℝ)^ρ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hshell (ij : ℕ × ℕ) : ∫ α in A ij, G α ∂haar ≤ C := by
    by_cases hne : (A ij).Nonempty
    · obtain ⟨α₀,hα₀⟩ := hne
      let H := (2 : ℝ)^ij.1
      let Q : ℕ := 2^ij.2
      let b : ℝ := (σ^2)⁻¹ * ((X : ℝ) / H)^2
      have hHp : 0 < H := by dsimp [H]; positivity
      have hQp : 0 < Q := by dsimp [Q]; positivity
      have hQH : (Q : ℝ) ≤ 2 * H := calc
        _ ≤ (c.denominator α₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hα₀.2.1).1
        _ ≤ c.height α₀ := farey_height_ge_denominator c α₀
        _ ≤ _ := hα₀.2.2.2.le
      have hρ : (X : ℝ)^ρ ≤ 2 * H := hα₀.1.2.trans hα₀.2.2.2.le
      have hGdom (α : Torus) (hα : α ∈ A ij) : G α ≤ b * ‖p.fourier α‖^2 := by
        have hL : σ ≤ ‖p.fourier α‖ := hα.1.1
        have hLp := pow_le_pow_left₀ hσ.le hL 2
        have h₁ : ((X : ℝ) / c.height α)^2 ≤ ((X : ℝ) / H)^2 := by
          exact pow_le_pow_left₀ (div_nonneg hX'.le ((farey_height_ge_one c α).trans' zero_le_one))
            (div_le_div_of_nonneg_left hX'.le hHp hα.2.2.1) 2
        have h₂ : (1 : ℝ) ≤ (σ^2)⁻¹ * ‖p.fourier α‖^2 := by
          rw [inv_mul_eq_div, one_le_div (by positivity)]
          exact hLp
        dsimp [G, b]
        refine h₁.trans ?_
        calc
          _ ≤ ((X : ℝ) / H)^2 * ((σ^2)⁻¹ * ‖p.fourier α‖^2) :=
            le_mul_of_one_le_right (sq_nonneg _) h₂
          _ = _ := by ring
      have hpow : 0 < (X : ℝ)^ρ := Real.rpow_pos_of_pos hX' _
      calc
        _ ≤ ∫ α in A ij, b * ‖p.fourier α‖^2 ∂haar :=
          setIntegral_mono_on hGint.integrableOn (integrable_of_continuous_compact
            (continuous_const.mul ((continuous_probability_fourier p).norm.pow 2))) (hA ij) hGdom
        _ ≤ b * (4 * (2 * H) / X * ((Q : ℝ) * p.squareMass + D)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (farey_shell_fourier (by omega) hQp c p (by positivity) hD hdiv
            (hA ij) (fun α hα ↦ hα.2.1) (fun α hα ↦ hα.2.2.2.le)) (by dsimp [b]; positivity)
        _ = 8 * (σ^2)⁻¹ * X * ((Q : ℝ) / H * p.squareMass + D / H) := by
          dsimp only [b]
          field_simp
          ring
        _ ≤ C := by
          have hratio : (Q : ℝ) / H ≤ 2 := (div_le_iff₀ hHp).mpr hQH
          have hratio' : D / H ≤ 2 * (D / (X : ℝ)^ρ) := by
            rw [← mul_div_assoc, div_le_div_iff₀ hHp hpow]
            nlinarith only [mul_le_mul_of_nonneg_left hρ hD]
          have hsum := add_le_add (mul_le_mul_of_nonneg_right hratio hmass) hratio'
          dsimp [C]
          have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 8 * (σ^2)⁻¹ * X by positivity)
          nlinarith only [hm]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, setIntegral_empty]
      exact hC
  calc
    _ ≤ ∑ ij ∈ I.product I, ∫ α in A ij, G α ∂haar :=
      integral_finset_cover_le hU hGint hG₀ _ A (fun ij _ ↦ hA ij) hcover
    _ ≤ ∑ _ij ∈ I.product I, C := Finset.sum_le_sum fun ij _ ↦ hshell ij
    _ = _ := by
      have hc : (I.product I).card = I.card * I.card := Finset.card_product I I
      rw [Finset.sum_const, nsmul_eq_mul, hc]
      simp only [I, Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, C]
      ring



end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/L15/L2.lean from Wang
section
/-! Cauchy–Schwarz in a form convenient for the mixed integral in L15. -/

open MeasureTheory

namespace GoldbachT12
namespace L15

noncomputable section

def squareIntegral (U : Set Torus) (F : Torus → ℂ) : ℝ :=
  ∫ α in U, ‖F α‖^2 ∂haar

def mixedIntegral (U : Set Torus) (F W : Torus → ℂ) : ℝ :=
  ∫ α in U, ‖F α‖ * ‖W α‖ ∂haar

theorem squareIntegral_nonneg (U : Set Torus) (F : Torus → ℂ) : 0 ≤ squareIntegral U F :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

theorem squareIntegral_mono {U V : Set Torus} {F : Torus → ℂ} (hF : MemLp F 2 haar)
    (hUV : U ⊆ V) : squareIntegral U F ≤ squareIntegral V F :=
  setIntegral_mono_set (hF.integrable_norm_pow (by decide)).integrableOn
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)) hUV.eventuallySubset

theorem mixed_integrable {F W : Torus → ℂ} (hF : MemLp F 2 haar) (hW : MemLp W 2 haar) :
    Integrable (fun α ↦ ‖F α‖ * ‖W α‖) haar := by
  have hs := (hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
    (hW.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  apply hs.mono' (hF.aestronglyMeasurable.norm.mul hW.aestronglyMeasurable.norm)
  refine Filter.Eventually.of_forall fun α ↦ ?_
  change ‖‖F α‖ * ‖W α‖‖ ≤ ‖F α‖^2 + ‖W α‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith only [sq_nonneg (‖F α‖ - ‖W α‖), sq_nonneg (‖F α‖), sq_nonneg (‖W α‖)]

theorem mixed_cauchy_le {U : Set Torus} {F W : Torus → ℂ} (hF : MemLp F 2 haar)
    (hW : MemLp W 2 haar) {B : ℝ} (hB : 0 ≤ B)
    (hprod : squareIntegral U F * squareIntegral U W ≤ B^2) : mixedIntegral U F W ≤ B := by
  have hc : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hi (f : Torus → ℂ) (hf : MemLp f 2 haar) : MemLp f (ENNReal.ofReal (2 : ℝ)) (haar.restrict U) := by
    simpa using hf.restrict U
  have h := integral_mul_norm_le_Lp_mul_Lq hc (hi F hF) (hi W hW)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans ?_
  apply le_of_sq_le_sq _ hB
  change (Real.sqrt (squareIntegral U F) * Real.sqrt (squareIntegral U W))^2 ≤ B^2
  rw [mul_pow, Real.sq_sqrt (squareIntegral_nonneg U F), Real.sq_sqrt (squareIntegral_nonneg U W)]
  exact hprod



end
end L15
end GoldbachT12
end


-- Adapted from GoldbachT12/Endpoint/TypeIClosure.lean from Wang
section
/-! Squaring the Type I envelope on a probability spectrum. -/

open MeasureTheory

namespace GoldbachT12.Endpoint

theorem probabilitySpectrum_measureReal_le (p : ProbabilityWeight) {σ : ℝ} (hσ : 0 < σ)
    {U : Set Torus} (hU : MeasurableSet U) (hsub : U ⊆ S p σ) :
    haar.real U ≤ (σ^2)⁻¹*p.squareMass := by
  have hi : Integrable (fun α ↦ ‖p.fourier α‖^2) haar :=
    L15.integrable_of_continuous_compact ((L15.continuous_probability_fourier p).norm.pow 2)
  have hc : ∫ α in U, σ^2 ∂haar ≤ ∫ α in U, ‖p.fourier α‖^2 ∂haar := by
    refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hU (fun α hα ↦ ?_)
    exact pow_le_pow_left₀ hσ.le (hsub hα) 2
  have hf : (∫ α in U, ‖p.fourier α‖^2 ∂haar) ≤ p.squareMass := by
    rw [← L15.integral_sq_fourier p]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hc
  have hσz : 0 < σ^2 := pow_pos hσ 2
  have h := (le_inv_mul_iff₀ hσz).mpr (hc.trans hf)
  exact h

theorem typeI_squareIntegral_of_envelope {X : ℕ} (hX : 1 ≤ X) (chart : WideFareyChart X)
    (p : ProbabilityWeight) {σ ρ D A K : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ p.coeff.support, ∀ y ∈ p.coeff.support, x ≠ y → ((x-y).natAbs.divisors.card:ℝ) ≤ D)
    {F : Torus → ℂ} (hF : MemLp F 2 haar)
    (hpoint : ∀ α ∈ S' p σ ρ chart.toFareyChart, ‖F α‖ ≤ K*(A+(X:ℝ)/chart.toFareyChart.height α)) :
    L15.squareIntegral (S' p σ ρ chart.toFareyChart) F ≤ 2*K^2 *
      (A^2*((σ^2)⁻¹*p.squareMass) +
      16*(Nat.log 2 (3*X)+1:ℝ)^2*(σ^2)⁻¹*X*(p.squareMass+D/(X:ℝ)^ρ)) := by
  let U := S' p σ ρ chart.toFareyChart
  let g (α : Torus) := ((X:ℝ)/chart.toFareyChart.height α)^2
  have hU : MeasurableSet U := L15.measurableSet_upper_spectrum ..
  have hg : Integrable g haar := by
    refine (integrable_const ((X:ℝ)^2)).mono'
      ((measurable_const.div (L15.farey_height_measurable chart.toFareyChart)).pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun α ↦ ?_
    have h₁ := L15.farey_height_ge_one chart.toFareyChart α
    change ‖((X:ℝ)/chart.toFareyChart.height α)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) h₁) 2
  have hbound (α : Torus) (hα : α ∈ U) : ‖F α‖^2 ≤ (2*K^2)*(A^2+g α) := by
    have ht : (A+(X:ℝ)/chart.toFareyChart.height α)^2 ≤ 2*(A^2+g α) := by
      dsimp only [g]
      nlinarith only [sq_nonneg (A-(X:ℝ)/chart.toFareyChart.height α)]
    calc
      _ ≤ (K*(A+(X:ℝ)/chart.toFareyChart.height α))^2 := pow_le_pow_left₀ (norm_nonneg _) (hpoint α hα) _
      _ = K^2*(A+(X:ℝ)/chart.toFareyChart.height α)^2 := mul_pow ..
      _ ≤ K^2*(2*(A^2+g α)) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = _ := by ring
  have hm := probabilitySpectrum_measureReal_le p hσ hU (fun _ h ↦ h.1)
  have hE := L15.integral_farey_envelope hX chart p (ρ := ρ) hσ hD hdiv
  calc
    _ ≤ ∫ α in U, (2*K^2)*(A^2+g α) ∂haar :=
      setIntegral_mono_on (hF.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).integrableOn
        (((integrable_const _).add hg).const_mul _).integrableOn hU hbound
    _ = 2*K^2*(A^2*haar.real U+ ∫ α in U, g α ∂haar) := by
      rw [integral_const_mul,integral_add (integrable_const _).integrableOn hg.integrableOn,
        setIntegral_const, smul_eq_mul,mul_comm (haar.real U)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hE) (by positivity)




end GoldbachT12.Endpoint
end

end SourceFareyHigh
