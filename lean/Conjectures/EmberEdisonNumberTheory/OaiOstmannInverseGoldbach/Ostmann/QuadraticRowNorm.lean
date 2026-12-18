import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCoprimeJacobiPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallMomentError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticExtraDivisors
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticDivisorDyadicPartition
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticBilinearTwist
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveAdditiveStart
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Mathlib.Data.Nat.Cast.Order.Field
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCoprimeEnergy
import Mathlib.Algebra.Order.Chebyshev

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOddWeightPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_integer_weight_finite {M : ℕ} (hM : 0 < M) (F : ℤ → ℂ) :
    (∑' m : ℤ, F m * quadraticSieveWeight ((m : ℝ) / M)) =
      ∑ m ∈ Finset.Icc 1 (3 * M), F m * quadraticSieveWeight ((m : ℝ) / M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  calc
    _ = ∑ m ∈ Finset.Icc (1 : ℤ) (3 * M),
        F m * quadraticSieveWeight ((m : ℝ) / M) := by
      apply tsum_eq_sum
      intro m hm
      have hz : quadraticSieveWeight ((m : ℝ) / M) = 0 := by
        by_cases hlo : m ≤ 0
        · apply quadraticSieveWeight_eq_zero (Or.inl ?_)
          have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hlo
          exact (div_nonpos_of_nonpos_of_nonneg hmR hMR.le).trans (by norm_num)
        · have hhi : (3 * M : ℤ) < m := by
            simp only [Finset.mem_Icc] at hm
            omega
          apply quadraticSieveWeight_eq_zero (Or.inr ?_)
          apply (le_div_iff₀ hMR).mpr
          have hh : (3 : ℝ) * M < m := by exact_mod_cast hhi
          nlinarith
      rw [hz, mul_zero]
    _ = _ := by
      apply Finset.sum_bij (fun m _ => m.toNat)
      · intro m hm
        have hh := Finset.mem_Icc.mp hm
        apply Finset.mem_Icc.mpr
        constructor
        · omega
        · omega
      · intro m hm n hn he
        have hm₀ : 0 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hn₀ : 0 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        omega
      · intro m hm
        refine ⟨(m : ℤ), ?_, by simp⟩
        have hh := Finset.mem_Icc.mp hm
        apply Finset.mem_Icc.mpr
        constructor <;> exact_mod_cast (by omega : _)
      · intro m hm
        have hm₀ : 0 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have he : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm₀
        have hr : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast he
        rw [he, hr]

theorem quadratic_odd_kernel_poisson {M D q : ℕ} (hM : 0 < M) [NeZero D] [NeZero q]
    (hq : Squarefree q) (ho : Odd q) :
    (∑ m ∈ quadraticOddRange (3 * M), quadraticSieveWeight ((m : ℝ) / M) *
      (if (m : ℤ).gcd D = 1 then (1 : ℂ) else 0) * (jacobiSym m q : ℂ)) =
    quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
      (ArithmeticFunction.moebius e : ℂ) *
        (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
        ∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
          𝓕 quadraticSieveWeight ((h : ℝ) * M / ((e : ℝ) * q)) := by
  have hD : 2 * D ≠ 0 := mul_ne_zero (by decide) (NeZero.ne D)
  have : NeZero (2 * D) := ⟨hD⟩
  rw [← quadratic_coprime_jacobi_poisson hq ho quadraticSieveWeight
    (show (0 : ℝ) < M by exact_mod_cast hM),
    quadratic_integer_weight_finite hM]
  unfold quadraticOddRange
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Int.cast_natCast]
  rw [quadratic_odd_coprime_mask]
  have hg : ((m : ℤ).gcd D = 1) ↔ m.Coprime D := by
    simp only [Int.gcd, Int.natAbs_natCast]
  simp only [hg]
  by_cases hm : Odd m
  · rw [ite_eq_left hm, ite_eq_left hm]
    ring
  · rw [ite_eq_right hm, ite_eq_right hm]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFirstMomentTransform.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate FourierTransform

noncomputable def quadraticFirstKernelTransform (M D q : ℕ) : ℂ :=
  quadraticGaussMultiplier q * ∑ e ∈ (2 * D).divisors,
    (ArithmeticFunction.moebius e : ℂ) *
      (((M : ℝ) / ((e : ℝ) * Real.sqrt q) : ℝ) : ℂ) *
      ∑' h : ℤ, (jacobiSym ((e : ℤ) * h) q : ℂ) *
        𝓕 quadraticSieveWeight ((h : ℝ) * M / ((e : ℝ) * q))

noncomputable def quadraticFirstMomentTransform (M N : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
    v z.1 * conj (v z.2) * quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2)

theorem quadratic_first_moment_transform {M : ℕ} (hM : 0 < M) (N : ℕ) (v : ℕ → ℂ) :
    (quadraticSmoothEnergy M N v : ℂ) = quadraticFirstMomentTransform M N v := by
  rw [quadratic_smooth_energy_gcd]
  unfold quadraticFirstMomentTransform
  apply Finset.sum_congr rfl
  intro D hD
  have : NeZero D := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hD).1⟩
  simp only [quadraticGcdKernelSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hq := quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2
    (Finset.mem_filter.mp ht).2.2
  have ho := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
  have : NeZero (quadraticPairKernel z.1 z.2) := ⟨hq.ne_zero⟩
  calc
    _ = v z.1 * conj (v z.2) *
        ∑ m ∈ quadraticOddRange (3 * M), quadraticSieveWeight ((m : ℝ) / M) *
          (if (m : ℤ).gcd D = 1 then (1 : ℂ) else 0) *
            (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by rw [quadratic_odd_kernel_poisson hM hq ho]; rfl

theorem quadratic_rough_moment_error (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N K : ℕ, 0 < M → ∀ J : ℝ, 1 ≤ J → ∀ v : ℕ → ℂ,
      ‖(quadraticRoughEnergy M N K v : ℂ) -
        (quadraticFirstMomentTransform M N v - quadraticSmallMomentCore M N K J v)‖ ≤
      (C * Real.sqrt M * K / J ^ A) * N * quadraticSieveEnergy N v := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_moment_error A
  refine ⟨C, hC, ?_⟩
  intro M N K hM J hJ v
  have he := congrArg (fun x : ℝ => (x : ℂ)) (quadratic_smooth_energy_split M N K v)
  rw [Complex.ofReal_add, quadratic_first_moment_transform hM] at he
  have hid : (quadraticRoughEnergy M N K v : ℂ) -
      (quadraticFirstMomentTransform M N v - quadraticSmallMomentCore M N K J v) =
      -((quadraticSmallEnergy M N K v : ℂ) - quadraticSmallMomentCore M N K J v) := by
    rw [he]
    ring
  rw [hid, norm_neg]
  exact hc M N K hM J hJ v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticRoughDiagonal (M N K : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ n ∈ oddSquarefreeRange N, ‖v n‖ ^ 2 *
    ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
      quadraticSieveBump ((m : ℝ) / M) * (jacobiSym m n : ℝ) ^ 2

noncomputable def quadraticRoughOffDiagonal (M N K : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ z ∈ ((oddSquarefreeRange N).product (oddSquarefreeRange N)).filter (fun z => z.1 ≠ z.2),
    v z.1 * conj (v z.2) * ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
      quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)

theorem quadratic_rough_diagonal_bound (M N K : ℕ) (v : ℕ → ℂ) :
    quadraticRoughDiagonal M N K v ≤ (3 * M : ℝ) * quadraticSieveEnergy N v := by
  have hcard : (quadraticRoughKernelRange (3 * M) K).card ≤ 3 * M := by
    apply le_trans (Finset.card_filter_le _ _)
    apply le_trans (Finset.card_filter_le _ _)
    simp
  have hsum (n : ℕ) : (∑ m ∈ quadraticRoughKernelRange (3 * M) K,
      quadraticSieveBump ((m : ℝ) / M) * (jacobiSym m n : ℝ) ^ 2) ≤ (3 * M : ℝ) := by
    calc
      _ ≤ ∑ _m ∈ quadraticRoughKernelRange (3 * M) K, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        have hJ : (jacobiSym m n : ℝ) ^ 2 ≤ 1 := by
          rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> rw [h] <;> norm_num
        exact (mul_le_mul (quadraticSieveBump_le_one _) hJ (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = ((quadraticRoughKernelRange (3 * M) K).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  unfold quadraticRoughDiagonal quadraticSieveEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hh := mul_le_mul_of_nonneg_left (hsum n) (sq_nonneg ‖v n‖)
  simpa only [mul_comm] using hh

theorem quadratic_rough_diagonal_decomposition (M N K : ℕ) (v : ℕ → ℂ) :
    (quadraticRoughEnergy M N K v : ℂ) =
      (quadraticRoughDiagonal M N K v : ℂ) + quadraticRoughOffDiagonal M N K v := by
  let S := oddSquarefreeRange N
  let F : ℕ × ℕ → ℂ := fun z => v z.1 * conj (v z.2) *
    ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
      quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)
  have he : (quadraticRoughEnergy M N K v : ℂ) = ∑ z ∈ S.product S, F z := by
    unfold quadraticRoughEnergy
    push_cast
    simp_rw [quadraticTranspose_norm_sq_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [F]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [quadraticSieveWeight_apply]
    ring
  have hd : (∑ z ∈ (S.product S).filter (fun z => z.1 = z.2), F z) =
      (quadraticRoughDiagonal M N K v : ℂ) := by
    have hs : (∑ z ∈ (S.product S).filter (fun z => z.1 = z.2), F z) = ∑ n ∈ S, F (n, n) := by
      rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.sum_ite_eq, hn, ite_true]
    rw [hs]
    unfold quadraticRoughDiagonal
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    dsimp [F]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [quadraticSieveWeight_apply, ← Complex.mul_conj']
    ring
  rw [he, ← hd]
  exact (Finset.sum_filter_add_sum_filter_not (S.product S) (fun z => z.1 = z.2) F).symm

theorem quadratic_rough_energy_off_diagonal (M N K : ℕ) (v : ℕ → ℂ) :
    quadraticRoughEnergy M N K v ≤
      (3 * M : ℝ) * quadraticSieveEnergy N v + ‖quadraticRoughOffDiagonal M N K v‖ := by
  have he := congrArg Complex.re (quadratic_rough_diagonal_decomposition M N K v)
  simp only [Complex.ofReal_re, Complex.add_re] at he
  rw [he]
  exact add_le_add (quadratic_rough_diagonal_bound M N K v) (Complex.re_le_norm _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOffDiagonalPairSums.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticSmallPairSum (M K D q : ℕ) : ℂ :=
  ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
    (jacobiSym b q : ℂ) * ∑' c : ℕ+,
      (1 : DirichletCharacter ℂ (2 * (q * D))) (c : ZMod (2 * (q * D))) *
        quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)

noncomputable def quadraticSmallPairCore (M K D q : ℕ) (J : ℝ) : ℂ :=
  ∑ b ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
    (jacobiSym b q : ℂ) * quadraticSmallDyadicCore quadraticSieveWeight M b J (2 * (q * D)) b

theorem quadratic_small_pair_sum_eq {M N D : ℕ} (hM : 0 < M) (K : ℕ)
    {z : ℕ × ℕ} (hz : z ∈ quadraticGcdPairs N D) :
    (∑ m ∈ quadraticSmallKernelRange (3 * M) K,
      quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)) =
        quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2) := by
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  rw [quadratic_small_pair_transform hM K (Finset.mem_filter.mp hs).2.2
    (Finset.mem_filter.mp ht).2.2]
  unfold quadraticSmallPairSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  rw [hg]
  have he : (∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (z.1 * z.2)))
      (c : ZMod (2 * (z.1 * z.2))) * quadraticSieveWeight ((c : ℝ) ^ 2 * b / M)) =
      ∑' c : ℕ+, (1 : DirichletCharacter ℂ (2 * (quadraticPairKernel z.1 z.2 * D)))
      (c : ZMod (2 * (quadraticPairKernel z.1 z.2 * D))) *
        quadraticSieveWeight ((c : ℝ) ^ 2 * b / M) := by
    apply tsum_congr
    intro c
    rw [quadratic_principal_pair_reduction hg]
  rw [he]
  by_cases hb : D.Coprime b
  · rw [ite_eq_left hb.symm, ite_eq_left hb, one_mul]
  · rw [ite_eq_right (fun h => hb h.symm), ite_eq_right hb, zero_mul, zero_mul]

theorem quadratic_odd_pair_poisson {M N D : ℕ} (hM : 0 < M)
    {z : ℕ × ℕ} (hz : z ∈ quadraticGcdPairs N D) :
    (∑ m ∈ quadraticOddRange (3 * M),
      quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)) =
        quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) := by
  obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have hsf := quadraticPairKernel_squarefree (Finset.mem_filter.mp hs).2.2
    (Finset.mem_filter.mp ht).2.2
  have ho := quadraticPairKernel_odd (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1
  have hD : 0 < D := by
    rw [← hg]
    exact Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero (quadraticPairKernel z.1 z.2) := ⟨hsf.ne_zero⟩
  unfold quadraticFirstKernelTransform
  rw [← quadratic_odd_kernel_poisson (D := D) hM hsf ho]
  apply Finset.sum_congr rfl
  intro m _
  have hj := congrArg (fun x : ℤ => (x : ℂ))
    (jacobi_pair_kernel (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp ht).2.2 (m : ℤ))
  rw [hg] at hj
  push_cast at hj
  rw [mul_assoc, hj]
  split_ifs <;> ring

theorem quadratic_rough_pair_transform {M N D : ℕ} (hM : 0 < M) (K : ℕ)
    {z : ℕ × ℕ} (hz : z ∈ quadraticGcdPairs N D) :
    (∑ m ∈ quadraticRoughKernelRange (3 * M) K,
      quadraticSieveWeight ((m : ℝ) / M) * (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ)) =
      quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
        quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2) := by
  have hs : (quadraticOddRange (3 * M)).filter
      (fun m => ¬ K < quadraticSquarefreePart m) = quadraticSmallKernelRange (3 * M) K := by
    ext m
    simp only [quadraticOddRange, quadraticSmallKernelRange, Finset.mem_filter, not_lt]
    tauto
  have he := Finset.sum_filter_add_sum_filter_not (quadraticOddRange (3 * M))
    (fun m => K < quadraticSquarefreePart m)
    (fun m => quadraticSieveWeight ((m : ℝ) / M) *
      (jacobiSym m z.1 : ℂ) * (jacobiSym m z.2 : ℂ))
  rw [hs, quadratic_small_pair_sum_eq hM K hz, quadratic_odd_pair_poisson hM hz] at he
  exact eq_sub_of_add_eq he

theorem quadratic_gcd_off_diagonal (N : ℕ) (v : ℕ → ℂ) (E : ℕ → ℕ × ℕ → ℂ) :
    quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else E D z) =
      ∑ z ∈ ((oddSquarefreeRange N).product (oddSquarefreeRange N)).filter (fun z => z.1 ≠ z.2),
        v z.1 * conj (v z.2) * E (z.1.gcd z.2) z := by
  unfold quadraticGcdRemainder
  have he : (∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
      v z.1 * conj (v z.2) * (if z.1 = z.2 then 0 else E D z)) =
      ∑ D ∈ Finset.Icc 1 N, ∑ z ∈ quadraticGcdPairs N D,
      v z.1 * conj (v z.2) * (if z.1 = z.2 then 0 else E (z.1.gcd z.2) z) := by
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [he, ← quadratic_pair_sum_gcd, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z.1 = z.2 <;> simp [hz]

theorem quadratic_rough_off_diagonal_transform {M : ℕ} (hM : 0 < M)
    (N K : ℕ) (v : ℕ → ℂ) :
    quadraticRoughOffDiagonal M N K v = quadraticGcdRemainder N v (fun D z =>
      if z.1 = z.2 then 0 else
        quadraticFirstKernelTransform M D (quadraticPairKernel z.1 z.2) -
          quadraticSmallPairSum M K D (quadraticPairKernel z.1 z.2)) := by
  rw [quadratic_gcd_off_diagonal]
  unfold quadraticRoughOffDiagonal
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply quadratic_rough_pair_transform hM K
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, rfl⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticOffDiagonalBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticDiagonalKernel (N : ℕ) (v : ℕ → ℂ)
    (E : ℕ → ℕ × ℕ → ℂ) : ℂ :=
  ∑ n ∈ oddSquarefreeRange N, (‖v n‖ ^ 2 : ℂ) * E n (n, n)

theorem quadratic_gcd_kernel_pairs (N : ℕ) (v : ℕ → ℂ) (E : ℕ → ℕ × ℕ → ℂ) :
    quadraticGcdRemainder N v E =
      ∑ z ∈ (oddSquarefreeRange N).product (oddSquarefreeRange N),
        v z.1 * conj (v z.2) * E (z.1.gcd z.2) z := by
  rw [quadratic_pair_sum_gcd]
  unfold quadraticGcdRemainder
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

theorem quadratic_gcd_kernel_diagonal (N : ℕ) (v : ℕ → ℂ) (E : ℕ → ℕ × ℕ → ℂ) :
    quadraticGcdRemainder N v E = quadraticDiagonalKernel N v E +
      quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else E D z) := by
  rw [quadratic_gcd_kernel_pairs, quadratic_gcd_off_diagonal]
  have hd : (∑ z ∈ ((oddSquarefreeRange N).product (oddSquarefreeRange N)).filter
      (fun z => z.1 = z.2), v z.1 * conj (v z.2) * E (z.1.gcd z.2) z) =
      quadraticDiagonalKernel N v E := by
    rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    unfold quadraticDiagonalKernel
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.sum_ite_eq, hn, ite_true, Nat.gcd_self, ← Complex.mul_conj']
  rw [← hd]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem quadratic_gcd_kernel_unit {N n : ℕ} (hn : n ∈ oddSquarefreeRange N)
    (E : ℕ → ℕ × ℕ → ℂ) :
    quadraticGcdRemainder N (fun m => if m = n then 1 else 0) E = E n (n, n) := by
  rw [quadratic_gcd_kernel_pairs, Finset.product_eq_sprod, Finset.sum_product]
  simp [hn]

theorem quadratic_energy_unit {N n : ℕ} (hn : n ∈ oddSquarefreeRange N) :
    quadraticSieveEnergy N (fun m => if m = n then 1 else 0) = 1 := by
  unfold quadraticSieveEnergy
  rw [Finset.sum_eq_single_of_mem n hn]
  · simp
  · intro m _ hm
    simp [hm]

theorem quadratic_off_diagonal_of_bound (N : ℕ) (E : ℕ → ℕ × ℕ → ℂ)
    {T : ℝ}
    (h : ∀ v : ℕ → ℂ, ‖quadraticGcdRemainder N v E‖ ≤ T * quadraticSieveEnergy N v)
    (v : ℕ → ℂ) :
    ‖quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else E D z)‖ ≤
      2 * T * quadraticSieveEnergy N v := by
  have hp (n : ℕ) (hn : n ∈ oddSquarefreeRange N) : ‖E n (n, n)‖ ≤ T := by
    have hh := h (fun m => if m = n then 1 else 0)
    rwa [quadratic_gcd_kernel_unit hn, quadratic_energy_unit hn, mul_one] at hh
  have hd : ‖quadraticDiagonalKernel N v E‖ ≤ T * quadraticSieveEnergy N v := by
    unfold quadraticDiagonalKernel
    calc
      _ ≤ ∑ n ∈ oddSquarefreeRange N, ‖(‖v n‖ ^ 2 : ℂ) * E n (n, n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ oddSquarefreeRange N, ‖v n‖ ^ 2 * T := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hp n hn) (sq_nonneg _)
      _ = _ := by
        simp only [quadraticSieveEnergy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
  have he := quadratic_gcd_kernel_diagonal N v E
  have he' : quadraticGcdRemainder N v (fun D z => if z.1 = z.2 then 0 else E D z) =
      quadraticGcdRemainder N v E - quadraticDiagonalKernel N v E := by rw [he]; ring
  rw [he']
  exact (norm_sub_le _ _).trans ((add_le_add (h v) hd).trans_eq (by ring))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdCoefficientBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_coefficient_reindex {N D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs N D,
      v z.1 * conj (w z.2) * F (quadraticPairKernel z.1 z.2)) =
    ∑ z ∈ quadraticGcdPairs (N / D) 1,
      quadraticDivisibilityCoeff D v z.1 * conj (quadraticDivisibilityCoeff D w z.2) * F (z.1 * z.2) := by
  rw [quadratic_gcd_pair_reindex (N := N) hD ho
    (fun s t => v s * conj (w t) * F (quadraticPairKernel s t))]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨_, hg⟩ := Finset.mem_filter.mp hz
  rw [quadraticPairKernel_mul_coprime hD.ne_zero hg]
  unfold quadraticDivisibilityCoeff
  by_cases hs : D.Coprime z.1
  · by_cases ht : D.Coprime z.2
    · rw [ite_eq_left ⟨hs, ht⟩, ite_eq_left hs, ite_eq_left ht]
    · rw [ite_eq_right (fun h => ht h.2), ite_eq_left hs, ite_eq_right ht]
      simp
  · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs]
    simp

theorem quadratic_gcd_coefficient_energy {N D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v : ℕ → ℂ) :
    quadraticSieveEnergy (N / D) (quadraticDivisibilityCoeff D v) ≤ quadraticSieveEnergy N v := by
  rw [quadraticSieveEnergy_divisibility D N hD ho]
  apply Finset.sum_le_sum
  intro n _
  dsimp only
  split_ifs
  · rfl
  · simp

theorem quadratic_gcd_coefficient_lower {R D : ℕ} (hD : 0 < D) (v : ℕ → ℂ)
    (hv : ∀ n < R, v n = 0) {n : ℕ} (hn : n < R / D) :
    quadraticDivisibilityCoeff D v n = 0 := by
  have hmul : D * n < R := by
    have h₁ := Nat.mul_lt_mul_of_pos_left hn hD
    have h₂ := Nat.mul_div_le R D
    nlinarith
  simp [quadraticDivisibilityCoeff, hv _ hmul]

theorem quadratic_gcd_coefficient_product (D : ℕ) (v w : ℕ → ℂ) (s t : ℕ) :
    quadraticDivisibilityCoeff D v s * conj (quadraticDivisibilityCoeff D w t) =
      if D.Coprime (s * t) then v (D * s) * conj (w (D * t)) else 0 := by
  unfold quadraticDivisibilityCoeff
  by_cases hs : D.Coprime s
  · by_cases ht : D.Coprime t
    · rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left (hs.mul_right ht)]
    · have hn : ¬ D.Coprime (s * t) := fun h => ht (Nat.coprime_mul_iff_right.mp h).2
      rw [ite_eq_left hs, ite_eq_right ht, ite_eq_right hn]
      simp
  · have hn : ¬ D.Coprime (s * t) := fun h => hs (Nat.coprime_mul_iff_right.mp h).1
    rw [ite_eq_right hs, ite_eq_right hn]
    simp

theorem quadratic_coprime_kernel_sum (N : ℕ) (v w : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs N 1, v z.1 * conj (w z.2) * F (z.1 * z.2)) =
      ∑ s ∈ oddSquarefreeRange N, ∑ t ∈ oddSquarefreeRange N,
        if s.Coprime t then v s * conj (w t) * F (s * t) else 0 := by
  unfold quadraticGcdPairs
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]

theorem quadratic_gcd_coprime_correction {N D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs N D,
      v z.1 * conj (w z.2) * F (quadraticPairKernel z.1 z.2)) =
      ∑ s ∈ oddSquarefreeRange (N / D), ∑ t ∈ oddSquarefreeRange (N / D),
        if s.Coprime t then
          quadraticDivisibilityCoeff D v s * conj (quadraticDivisibilityCoeff D w t) * F (s * t)
        else 0 := by
  rw [quadratic_gcd_coefficient_reindex hD ho, quadratic_coprime_kernel_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdRangeBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticRangeCoeff (L : ℕ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ L then v n else 0

theorem quadratic_gcd_pair_range_extension {L U : ℕ} (hLU : L ≤ U)
    (v w : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs U 1,
      quadraticRangeCoeff L v z.1 * conj (quadraticRangeCoeff L w z.2) * F (z.1 * z.2)) =
      ∑ z ∈ quadraticGcdPairs L 1, v z.1 * conj (w z.2) * F (z.1 * z.2) := by
  have hsub : quadraticGcdPairs L 1 ⊆ quadraticGcdPairs U 1 := by
    intro z hz
    obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨oddSquarefreeRange_mono hLU hs, oddSquarefreeRange_mono hLU ht⟩, hg⟩
  have hz (z : ℕ × ℕ) (hu : z ∈ quadraticGcdPairs U 1) (hl : z ∉ quadraticGcdPairs L 1) :
      quadraticRangeCoeff L v z.1 * conj (quadraticRangeCoeff L w z.2) * F (z.1 * z.2) = 0 := by
    obtain ⟨hu, hg⟩ := Finset.mem_filter.mp hu
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hu
    by_cases h₁ : z.1 ≤ L
    · have h₂ : ¬ z.2 ≤ L := by
        intro h₂
        apply hl
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hg⟩
        · obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h₁⟩, ho, hsf⟩
        · obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h₂⟩, ho, hsf⟩
      simp [quadraticRangeCoeff, h₂]
    · simp [quadraticRangeCoeff, h₁]
  rw [← Finset.sum_subset hsub hz]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs, ht⟩ := Finset.mem_product.mp hz
  have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  simp [quadraticRangeCoeff, h₁, h₂]

noncomputable def quadraticGcdBlockSize (R D : ℕ) : ℕ := ⌈(R : ℝ) / D⌉₊

noncomputable def quadraticGcdBlockCoeff (R D : ℕ) (v : ℕ → ℂ) : ℕ → ℂ :=
  quadraticRangeCoeff ((2 * R) / D) (quadraticDivisibilityCoeff D v)

theorem quadratic_gcd_block_range (R D : ℕ) :
    (2 * R) / D ≤ 2 * quadraticGcdBlockSize R D := by
  have h₁ : (((2 * R) / D : ℕ) : ℝ) ≤ (2 * (R : ℝ)) / D := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (m := 2 * R) (n := D) (α := ℝ))
  have h₂ : (R : ℝ) / D ≤ (quadraticGcdBlockSize R D : ℝ) := Nat.le_ceil _
  have hh : (((2 * R) / D : ℕ) : ℝ) ≤ 2 * (quadraticGcdBlockSize R D : ℝ) := by
    rw [mul_div_assoc] at h₁
    linarith
  exact_mod_cast hh

theorem quadratic_gcd_block_lower {R D : ℕ} (hD : 0 < D) (v : ℕ → ℂ)
    (hv : ∀ n < R, v n = 0) {n : ℕ} (hn : n < quadraticGcdBlockSize R D) :
    quadraticGcdBlockCoeff R D v n = 0 := by
  have hnr : (n : ℝ) < (R : ℝ) / D := (Nat.lt_ceil).mp hn
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hmul : D * n < R := by
    have hh := (lt_div_iff₀ hDR).mp hnr
    rw [mul_comm] at hh
    exact_mod_cast hh
  simp [quadraticGcdBlockCoeff, quadraticRangeCoeff, quadraticDivisibilityCoeff, hv _ hmul]

theorem quadratic_gcd_block_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) * F (quadraticPairKernel z.1 z.2)) =
      ∑ z ∈ quadraticGcdPairs (2 * quadraticGcdBlockSize R D) 1,
        quadraticGcdBlockCoeff R D v z.1 * conj (quadraticGcdBlockCoeff R D w z.2) * F (z.1 * z.2) := by
  rw [quadratic_gcd_coefficient_reindex hD ho]
  exact (quadratic_gcd_pair_range_extension (quadratic_gcd_block_range R D)
    (quadraticDivisibilityCoeff D v) (quadraticDivisibilityCoeff D w) F).symm

theorem quadratic_range_energy {L U : ℕ} (hLU : L ≤ U) (v : ℕ → ℂ) :
    quadraticSieveEnergy U (quadraticRangeCoeff L v) = quadraticSieveEnergy L v := by
  unfold quadraticSieveEnergy
  have he : (∑ n ∈ oddSquarefreeRange L, ‖quadraticRangeCoeff L v n‖ ^ 2) =
      ∑ n ∈ oddSquarefreeRange U, ‖quadraticRangeCoeff L v n‖ ^ 2 := by
    apply Finset.sum_subset (oddSquarefreeRange_mono hLU)
    intro n hn hnL
    have hnl : ¬ n ≤ L := by
      intro hh
      apply hnL
      obtain ⟨hr, ho, hsf⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hh⟩, ho, hsf⟩
    simp [quadraticRangeCoeff, hnl]
  rw [← he]
  apply Finset.sum_congr rfl
  intro n hn
  simp [quadraticRangeCoeff, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2]

theorem quadratic_gcd_block_energy {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v : ℕ → ℂ) :
    quadraticSieveEnergy (2 * quadraticGcdBlockSize R D) (quadraticGcdBlockCoeff R D v) ≤
      quadraticSieveEnergy (2 * R) v := by
  unfold quadraticGcdBlockCoeff
  rw [quadratic_range_energy (quadratic_gcd_block_range R D)]
  exact quadratic_gcd_coefficient_energy hD ho v

theorem quadraticGcdBlockSize_pos {R D : ℕ} (hR : 0 < R) (hD : 0 < D) :
    0 < quadraticGcdBlockSize R D := by
  apply Nat.ceil_pos.mpr
  exact div_pos (by exact_mod_cast hR) (by exact_mod_cast hD)

theorem quadraticGcdBlockSize_le {R D : ℕ} (hD : 0 < D) :
    quadraticGcdBlockSize R D ≤ R := by
  apply Nat.ceil_le.mpr
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hD)

theorem quadraticGcdBlockSize_comparable {R D : ℕ} (hD : 0 < D) (hDR : D ≤ R) :
    (R : ℝ) / D ≤ quadraticGcdBlockSize R D ∧
      (quadraticGcdBlockSize R D : ℝ) ≤ 2 * ((R : ℝ) / D) := by
  have hpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hbase : 1 ≤ (R : ℝ) / D := (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using (show (D : ℝ) ≤ R by exact_mod_cast hDR))
  constructor
  · exact Nat.le_ceil _
  · have hh := Nat.ceil_lt_add_one (show 0 ≤ (R : ℝ) / D by positivity)
    change (quadraticGcdBlockSize R D : ℝ) < (R : ℝ) / D + 1 at hh
    linarith

theorem quadratic_gcd_block_divisor_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R D : ℕ, Squarefree D → Odd D → ∀ v : ℕ → ℂ,
      quadraticDivisorMoment (2 * quadraticGcdBlockSize R D) (quadraticGcdBlockCoeff R D v) ≤
        C * (2 * (R : ℝ)) ^ ε * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_moment_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro R D hD ho v
  apply (hc _ _).trans
  have hsize : (2 * quadraticGcdBlockSize R D : ℝ) ≤ 2 * R := by
    exact_mod_cast Nat.mul_le_mul_left 2 (quadraticGcdBlockSize_le (Nat.pos_of_ne_zero hD.ne_zero))
  have hpow := Real.rpow_le_rpow (by positivity) hsize hε.le
  have henergy := quadratic_gcd_block_energy (R := R) hD ho v
  have hn : 0 ≤ quadraticSieveEnergy (2 * quadraticGcdBlockSize R D) (quadraticGcdBlockCoeff R D v) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) henergy hn (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdCorrectionReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_gauss_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (m : ℤ) (F : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) * F (quadraticPairKernel z.1 z.2))) =
      ∑ s ∈ oddSquarefreeRange (2 * quadraticGcdBlockSize R D),
        ∑ t ∈ oddSquarefreeRange (2 * quadraticGcdBlockSize R D),
          if s.Coprime t then
            (quadraticGcdBlockCoeff R D v s * conj (quadraticGcdBlockCoeff R D w t) *
              quadraticGaussMultiplier (s * t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) * F (s * t)
          else 0 := by
  rw [quadratic_gcd_block_reindex hD ho v w
    (fun q => quadraticGaussMultiplier q * (jacobiSym m q : ℂ) * F q)]
  rw [quadratic_coprime_kernel_sum (2 * quadraticGcdBlockSize R D)
    (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w)
    (fun q => quadraticGaussMultiplier q * (jacobiSym m q : ℂ) * F q)]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hc : s.Coprime t
  · rw [ite_eq_left hc, ite_eq_left hc,
      jacobiSym.mul_right' m (Finset.mem_filter.mp hs).2.2.ne_zero
        (Finset.mem_filter.mp ht).2.2.ne_zero, Int.cast_mul]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem quadratic_gcd_low_correction_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (m : ℤ) (V : ℝ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) *
          ((1 / (Real.sqrt (quadraticPairKernel z.1 z.2) : ℂ)) *
            ∑ d ∈ (quadraticPairKernel z.1 z.2).divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius d : ℂ)))) =
      ∑ d ∈ (Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2)).filter (fun d : ℕ => (d : ℝ) ≤ V),
        (ArithmeticFunction.moebius d : ℂ) *
          quadraticGaussDivisorBilinear (2 * quadraticGcdBlockSize R D) (2 * quadraticGcdBlockSize R D) d
            (quadraticSqrtNormalize (quadraticGcdBlockCoeff R D v))
            (quadraticSqrtNormalize (quadraticGcdBlockCoeff R D w)) m := by
  rw [quadratic_gcd_gauss_reindex hD ho v w m
    (fun q => (1 / (Real.sqrt q : ℂ)) *
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V), (ArithmeticFunction.moebius d : ℂ))]
  rw [← quadratic_low_correction_reindex]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem quadratic_gcd_high_correction_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (m : ℤ) (V : ℝ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        (quadraticGaussMultiplier (quadraticPairKernel z.1 z.2) *
          (jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (quadraticPairKernel z.1 z.2).divisors.filter (fun d : ℕ => V < (d : ℝ)),
            (ArithmeticFunction.moebius d : ℂ) / d)) =
      ∑ d ∈ (Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2)).filter (fun d : ℕ => V < (d : ℝ)),
        ((ArithmeticFunction.moebius d : ℂ) / d) *
          quadraticGaussDivisorBilinear (2 * quadraticGcdBlockSize R D) (2 * quadraticGcdBlockSize R D) d
            (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w) m := by
  rw [quadratic_gcd_gauss_reindex hD ho v w m
    (fun q => ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)), (ArithmeticFunction.moebius d : ℂ) / d)]
  exact quadratic_high_correction_reindex _ V _ _ m

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveInitial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem quadraticSieveBound_initial (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    QuadraticSieveBound M N (4 * ((M : ℝ) + (N : ℝ) ^ 2)) := by
  have h := (quadraticSieveBound_additive N M hN).transpose
    (by positivity : 0 ≤ (M : ℝ) + 1 + (N : ℝ) ^ 2)
  apply h.mono_constant
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [sq_nonneg (N : ℝ)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSieveGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def QuadraticSieveGrowth (ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
    QuadraticSieveBound M N
      (C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + (N : ℝ) ^ ξ))

theorem quadratic_sieve_growth_two : QuadraticSieveGrowth 2 := by
  intro ε hε
  refine ⟨4, by norm_num, ?_⟩
  intro M N hM hN
  apply (quadraticSieveBound_initial M N hM hN).mono_constant
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod := one_le_mul_of_one_le_of_one_le hMR hNR
  have hp : 1 ≤ ((M : ℝ) * N) ^ ε := Real.one_le_rpow hprod hε.le
  have hs : 0 ≤ (M : ℝ) + (N : ℝ) ^ 2 := by positivity
  rw [Real.rpow_two]
  nlinarith

theorem quadratic_growth_shortened_transpose {ξ : ℝ} (h : QuadraticSieveGrowth ξ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N d : ℕ, 1 ≤ B → 1 ≤ d → d ≤ N →
      QuadraticSieveBound B (N / d)
        (C * ((B : ℝ) * N) ^ ε * ((B : ℝ) ^ ξ + (N : ℝ) / d)) := by
  obtain ⟨C, hC, hc⟩ := h ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro B N d hB hd hdN
  have hdiv : 1 ≤ N / d := Nat.div_pos hdN hd
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hd.trans hdN
  have hfloor : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  have hfloorN : ((N / d : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N d
  have hfactor : 0 ≤ C * (((N / d : ℕ) : ℝ) * B) ^ ε * (((N / d : ℕ) : ℝ) + (B : ℝ) ^ ξ) := by positivity
  apply ((hc (N / d) B hdiv hB).transpose hfactor).mono_constant
  have hp : (((N / d : ℕ) : ℝ) * B) ^ ε ≤ ((B : ℝ) * N) ^ ε := by
    apply Real.rpow_le_rpow (by positivity) _ hε.le
    nlinarith [mul_le_mul_of_nonneg_right hfloorN hBR.le]
  calc
    _ = (2 * C) * (((N / d : ℕ) : ℝ) * B) ^ ε * ((B : ℝ) ^ ξ + ((N / d : ℕ) : ℝ)) := by ring
    _ ≤ _ := by gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallCorrectionReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadraticGcdBlockCoeff_coprime {R D n : ℕ} (v : ℕ → ℂ)
    (hn : Odd n) (h : ¬ (2 * D).Coprime n) : quadraticGcdBlockCoeff R D v n = 0 := by
  have hD : ¬ D.Coprime n := by
    intro hd
    exact h ((Nat.coprime_two_left.mpr hn).mul_left hd)
  simp [quadraticGcdBlockCoeff, quadraticRangeCoeff, quadraticDivisibilityCoeff, hD]

theorem quadratic_extra_weighted_reindex (N E : ℕ) (hE : 0 < E)
    (v w : ℕ → ℂ) (m : ℤ) (H : ℕ → ℂ)
    (hv : ∀ n ∈ oddSquarefreeRange (2 * N), ¬ E.Coprime n → v n = 0)
    (hw : ∀ n ∈ oddSquarefreeRange (2 * N), ¬ E.Coprime n → w n = 0) :
    (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then
        (v s * conj (w t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)) *
          ∑ d ∈ (E * (s * t)).divisors, H d else 0) =
      ∑ e ∈ E.divisors, ∑ d ∈ Finset.Icc 1 ((2 * N) ^ 2),
        H (e * d) * quadraticDivisorBilinear (2 * N) (2 * N) d v w m := by
  let A (s t : ℕ) : ℂ := v s * conj (w t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ)
  have hz (s : ℕ) (hs : s ∈ oddSquarefreeRange (2 * N))
      (t : ℕ) (ht : t ∈ oddSquarefreeRange (2 * N))
      (he : ¬ E.Coprime (s * t)) : A s t = 0 := by
    by_cases hes : E.Coprime s
    · have het : ¬ E.Coprime t := fun hh => he (hes.mul_right hh)
      simp [A, hw t ht het]
    · simp [A, hv s hs hes]
  have heq : (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then A s t * ∑ d ∈ (E * (s * t)).divisors, H d else 0) =
      ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
        if s.Coprime t then
          if E.Coprime (s * t) then ∑ d ∈ (E * (s * t)).divisors, A s t * H d else 0
        else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hc : s.Coprime t
    · rw [ite_eq_left hc, ite_eq_left hc]
      by_cases he : E.Coprime (s * t)
      · rw [ite_eq_left he, Finset.mul_sum]
      · rw [ite_eq_right he, hz s hs t ht he, zero_mul]
    · rw [ite_eq_right hc, ite_eq_right hc]
  change (∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
      if s.Coprime t then A s t * ∑ d ∈ (E * (s * t)).divisors, H d else 0) = _
  rw [heq, quadratic_extra_divisor_reindex N E hE (fun s t d => A s t * H d)]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  unfold quadraticDivisorBilinear
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hc : s.Coprime t ∧ d ∣ s * t
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases he : E.Coprime (s * t)
    · rw [ite_eq_left he]
      dsimp [A]
      ring
    · rw [ite_eq_right he]
      have hh := hz s hs t ht he
      dsimp [A] at hh
      rw [one_mul]
      rw [mul_assoc, mul_assoc] at hh
      calc
        0 = H (e * d) * 0 := by ring
        _ = _ := by rw [← hh]; ring
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

theorem quadratic_gcd_small_correction_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (m : ℤ) (H : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D,
      v z.1 * conj (w z.2) *
        ((jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) *
          ∑ d ∈ (2 * D * quadraticPairKernel z.1 z.2).divisors, H d)) =
      ∑ e ∈ (2 * D).divisors, ∑ d ∈ Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2),
        H (e * d) * quadraticDivisorBilinear (2 * quadraticGcdBlockSize R D)
          (2 * quadraticGcdBlockSize R D) d
            (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w) m := by
  have hDpos := Nat.pos_of_ne_zero hD.ne_zero
  rw [quadratic_gcd_block_reindex hD ho v w
    (fun q => (jacobiSym m q : ℂ) * ∑ d ∈ (2 * D * q).divisors, H d)]
  rw [quadratic_coprime_kernel_sum (2 * quadraticGcdBlockSize R D)
    (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w)
    (fun q => (jacobiSym m q : ℂ) * ∑ d ∈ (2 * D * q).divisors, H d)]
  rw [← quadratic_extra_weighted_reindex _ (2 * D) (by positivity : 0 < 2 * D)
    (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w) m H
    (fun n hn h => quadraticGcdBlockCoeff_coprime v (Finset.mem_filter.mp hn).2.1 h)
    (fun n hn h => quadraticGcdBlockCoeff_coprime w (Finset.mem_filter.mp hn).2.1 h)]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hc : s.Coprime t
  · rw [ite_eq_left hc, ite_eq_left hc,
      jacobiSym.mul_right' m (Finset.mem_filter.mp hs).2.2.ne_zero
        (Finset.mem_filter.mp ht).2.2.ne_zero, Int.cast_mul]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallFilteredReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

theorem quadratic_gcd_small_filtered_reindex {R D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v w : ℕ → ℂ) (m : ℤ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ) :
    (∑ z ∈ quadraticGcdPairs (2 * R) D, v z.1 * conj (w z.2) *
      ((jacobiSym m (quadraticPairKernel z.1 z.2) : ℂ) *
        ∑ d ∈ (2 * D * quadraticPairKernel z.1 z.2).divisors.filter P, f d)) =
      ∑ e ∈ (2 * D).divisors, ∑ d ∈ Finset.Icc 1 ((2 * quadraticGcdBlockSize R D) ^ 2),
        if P (e * d) then f (e * d) * quadraticDivisorBilinear
          (2 * quadraticGcdBlockSize R D) (2 * quadraticGcdBlockSize R D) d
            (quadraticGcdBlockCoeff R D v) (quadraticGcdBlockCoeff R D w) m else 0 := by
  simpa only [Finset.sum_filter, ite_mul, zero_mul] using
    quadratic_gcd_small_correction_reindex hD ho v w m (fun d => if P d then f d else 0)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticGcdTwistMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_gcd_twist_moment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R D : ℕ, Squarefree D → Odd D →
      ∀ u : ℤ, ∀ v : ℕ → ℂ,
        quadraticDivisorMoment (2 * quadraticGcdBlockSize R D)
          (quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v)) ≤
            C * (2 * (R : ℝ)) ^ ε * quadraticSieveEnergy (2 * R) v := by
  obtain ⟨C, hC, hc⟩ := quadratic_gcd_block_divisor_moment ε hε
  refine ⟨C, hC, ?_⟩
  intro R D hD ho u v
  exact (quadraticFrequencyTwist_moment u 1 _ _).trans (hc R D hD ho v)

theorem quadratic_gcd_twist_lower {R D : ℕ} (hD : 0 < D)
    (u : ℤ) (v : ℕ → ℂ) (hv : ∀ n < R, v n = 0) {n : ℕ}
    (hn : n < quadraticGcdBlockSize R D) :
    quadraticFrequencyTwist u 1 (quadraticGcdBlockCoeff R D v) n = 0 :=
  quadraticFrequencyTwist_zero u 1 _ (quadratic_gcd_block_lower hD v hv hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

def QuadraticRoughBound (M N K : ℕ) (T : ℝ) : Prop :=
  ∀ v : ℕ → ℂ, quadraticRoughEnergy M N K v ≤ T * quadraticSieveEnergy N v

theorem QuadraticRoughBound.mono_constant {M N K : ℕ} {T U : ℝ}
    (h : QuadraticRoughBound M N K T) (hTU : T ≤ U) : QuadraticRoughBound M N K U := by
  intro v
  exact (h v).trans (mul_le_mul_of_nonneg_right hTU (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem quadraticRoughEnergy_restrict {N R : ℕ} (hNR : N ≤ R)
    (M K : ℕ) (v : ℕ → ℂ) :
    quadraticRoughEnergy M R K (fun n => if n ∈ oddSquarefreeRange N then v n else 0) =
      quadraticRoughEnergy M N K v := by
  unfold quadraticRoughEnergy quadraticTransposeSum
  apply Finset.sum_congr rfl
  intro m _
  congr 2
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (oddSquarefreeRange_mono hNR)]

theorem QuadraticRoughBound.mono_second {M N R K : ℕ} {T : ℝ}
    (hNR : N ≤ R) (h : QuadraticRoughBound M R K T) : QuadraticRoughBound M N K T := by
  intro v
  have hh := h (fun n => if n ∈ oddSquarefreeRange N then v n else 0)
  rwa [quadraticRoughEnergy_restrict hNR, quadraticSieveEnergy_restrict hNR] at hh

theorem quadratic_rough_divisibility {M N K d : ℕ} (hd : Squarefree d) (ho : Odd d)
    (v : ℕ → ℂ) :
    quadraticRoughEnergy M N K (fun n => if d ∣ n then v n else 0) ≤
      quadraticRoughEnergy M (N / d) K (quadraticDivisibilityCoeff d v) := by
  unfold quadraticRoughEnergy
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (quadraticSieveBump_nonneg _)
  rw [quadraticTransposeSum_divisibility d N hd ho, norm_mul, mul_pow]
  have hn : ‖(jacobiSym (m : ℤ) d : ℂ)‖ ^ 2 ≤ 1 := by
    rcases jacobiSym.trichotomy (m : ℤ) d with h | h | h <;> simp [h]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (sq_nonneg _)

noncomputable def quadraticRoughGcdMoment (M N K D : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ m ∈ quadraticRoughKernelRange (3 * M) K,
    quadraticSieveWeight ((m : ℝ) / M) *
      (if (m : ℤ).gcd D = 1 then (1 : ℂ) else 0) * quadraticGcdKernelSum N D v m

theorem quadratic_gcd_kernel_remove {N D : ℕ} (hD : Squarefree D) (ho : Odd D)
    (v : ℕ → ℂ) (m : ℤ) :
    quadraticGcdKernelSum N D v m =
      quadraticGcdKernelSum (N / D) 1 (quadraticDivisibilityCoeff D v) m := by
  unfold quadraticGcdKernelSum
  rw [quadratic_gcd_coefficient_reindex hD ho v v (fun q => (jacobiSym m q : ℂ))]
  apply Finset.sum_congr rfl
  intro z hz
  have hg := (Finset.mem_filter.mp hz).2
  simp only [quadraticPairKernel, hg, Nat.div_one]


theorem quadratic_rough_gcd_moment_divisors {M N K D : ℕ}
    (hD : Squarefree D) (ho : Odd D) (v : ℕ → ℂ) :
    ‖quadraticRoughGcdMoment M N K D v‖ ≤
      ∑ d ∈ Finset.Icc 1 (N / D), quadraticRoughEnergy M (N / D) K
        (fun n => if d ∣ n then quadraticDivisibilityCoeff D v n else 0) := by
  unfold quadraticRoughGcdMoment
  simp_rw [quadratic_gcd_kernel_remove hD ho,
    quadratic_coprime_energy_expansion, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ quadraticRoughKernelRange (3 * M) K, ∑ d ∈ Finset.Icc 1 (N / D),
        quadraticSieveBump ((m : ℝ) / M) *
          ‖quadraticTransposeSum (N / D)
            (fun n => if d ∣ n then quadraticDivisibilityCoeff D v n else 0) m‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d _
      have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hw : ‖quadraticSieveWeight ((m : ℝ) / M)‖ = quadraticSieveBump ((m : ℝ) / M) := by
        rw [quadraticSieveWeight_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (quadraticSieveBump_nonneg _)]
      by_cases hc : (m : ℤ).gcd D = 1
      · simp only [ite_eq_left hc, norm_mul, mul_one, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hw]
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖quadraticTransposeSum (N / D)
            (fun n => if d ∣ n then quadraticDivisibilityCoeff D v n else 0) m‖))
          (quadraticSieveBump_nonneg ((m : ℝ) / M))
      · simp only [ite_eq_right hc, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (quadraticSieveBump_nonneg _) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_comm]; rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoughDyadic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDyadicCoeff (N j : ℕ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ quadraticDyadicDivisors N j then v n else 0

theorem quadraticDyadicCoeff_below (N j : ℕ) (v : ℕ → ℂ) {n : ℕ}
    (hn : n < 2 ^ j) : quadraticDyadicCoeff N j v n = 0 := by
  apply ite_eq_right
  exact fun h => (not_le_of_gt hn) (quadraticDyadicDivisors_bounds h).1

theorem quadraticDyadicDivisors_subset_double (N j : ℕ) :
    quadraticDyadicDivisors N j ⊆ oddSquarefreeRange (2 * 2 ^ j) := by
  intro n hn
  have hmem := (Finset.mem_filter.mp hn).1
  have hbound := (quadraticDyadicDivisors_bounds hn).2
  rw [pow_succ] at hbound
  obtain ⟨hi, ho, hs⟩ := Finset.mem_filter.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, by omega⟩, ho, hs⟩

theorem quadraticTransposeSum_dyadic {N j B : ℕ}
    (hB : quadraticDyadicDivisors N j ⊆ oddSquarefreeRange B)
    (v : ℕ → ℂ) (m : ℤ) :
    quadraticTransposeSum B (quadraticDyadicCoeff N j v) m =
      ∑ n ∈ quadraticDyadicDivisors N j, v n * (jacobiSym m n : ℂ) := by
  unfold quadraticTransposeSum quadraticDyadicCoeff
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]

theorem quadraticDyadicCoeff_energy {N j B : ℕ}
    (hB : quadraticDyadicDivisors N j ⊆ oddSquarefreeRange B) (v : ℕ → ℂ) :
    quadraticSieveEnergy B (quadraticDyadicCoeff N j v) =
      ∑ n ∈ quadraticDyadicDivisors N j, ‖v n‖ ^ 2 := by
  unfold quadraticSieveEnergy quadraticDyadicCoeff
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB]

theorem quadratic_dyadic_coeff_energy_sum (N : ℕ) (v : ℕ → ℂ) :
    (∑ j ∈ Finset.range (Nat.log 2 N + 1),
      quadraticSieveEnergy (2 * 2 ^ j) (quadraticDyadicCoeff N j v)) =
      quadraticSieveEnergy N v := by
  simp_rw [quadraticDyadicCoeff_energy (quadraticDyadicDivisors_subset_double N _)]
  exact quadratic_dyadic_divisors_sum N (fun n => ‖v n‖ ^ 2)

theorem quadratic_rough_energy_dyadic (M N K : ℕ) (v : ℕ → ℂ) :
    quadraticRoughEnergy M N K v ≤ (Nat.log 2 N + 1 : ℕ) *
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        quadraticRoughEnergy M (2 * 2 ^ j) K (quadraticDyadicCoeff N j v) := by
  have hsum (m : ℤ) : quadraticTransposeSum N v m =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        quadraticTransposeSum (2 * 2 ^ j) (quadraticDyadicCoeff N j v) m := by
    simp_rw [quadraticTransposeSum_dyadic (quadraticDyadicDivisors_subset_double N _)]
    exact (quadratic_dyadic_divisors_sum N _).symm
  unfold quadraticRoughEnergy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [hsum]
  have hn := norm_sum_le (Finset.range (Nat.log 2 N + 1))
    (fun j => quadraticTransposeSum (2 * 2 ^ j) (quadraticDyadicCoeff N j v) m)
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.range (Nat.log 2 N + 1))
    (f := fun j => ‖quadraticTransposeSum (2 * 2 ^ j) (quadraticDyadicCoeff N j v) m‖)
  simp only [Finset.card_range] at hc
  have hp := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc
  have hw := mul_le_mul_of_nonneg_left hp (quadraticSieveBump_nonneg ((m : ℝ) / M))
  simpa only [Finset.mul_sum, mul_left_comm, mul_assoc] using hw

theorem quadraticTransposeSum_trivial (N : ℕ) (v : ℕ → ℂ) (m : ℤ) :
    ‖quadraticTransposeSum N v m‖ ^ 2 ≤ (N : ℝ) * quadraticSieveEnergy N v := by
  have hn := norm_sum_le (oddSquarefreeRange N)
    (fun n => v n * (jacobiSym m n : ℂ))
  have hc := sq_sum_le_card_mul_sum_sq (s := oddSquarefreeRange N)
    (f := fun n => ‖v n * (jacobiSym m n : ℂ)‖)
  have hs : (∑ n ∈ oddSquarefreeRange N, ‖v n * (jacobiSym m n : ℂ)‖ ^ 2) ≤
      quadraticSieveEnergy N v := by
    apply Finset.sum_le_sum
    intro n _
    rcases jacobiSym.trichotomy m n with h | h | h <;> simp [h]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hc.trans
    (mul_le_mul (by exact_mod_cast oddSquarefreeRange_card_le N) hs
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))

theorem quadratic_rough_bound_trivial (M N K : ℕ) :
    QuadraticRoughBound M N K (3 * (M : ℝ) * N) := by
  intro v
  have hcard : (quadraticRoughKernelRange (3 * M) K).card ≤ 3 * M := by
    apply le_trans (Finset.card_filter_le _ _)
    apply le_trans (Finset.card_filter_le _ _)
    simp
  calc
    _ ≤ ∑ _m ∈ quadraticRoughKernelRange (3 * M) K,
        (N : ℝ) * quadraticSieveEnergy N v := by
      apply Finset.sum_le_sum
      intro m _
      exact (mul_le_mul (quadraticSieveBump_le_one _) (quadraticTransposeSum_trivial N v m)
        (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (quadraticRoughKernelRange (3 * M) K).card *
        ((N : ℝ) * quadraticSieveEnergy N v) := by simp
    _ ≤ (3 * (M : ℝ)) * ((N : ℝ) * quadraticSieveEnergy N v) := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact_mod_cast hcard
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRowNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticRowEnergy (S : Finset ℕ) (N : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ m ∈ S, ‖quadraticTransposeSum N v m‖ ^ 2

def QuadraticRowBound (S : Finset ℕ) (N : ℕ) (T : ℝ) : Prop :=
  ∀ v : ℕ → ℂ, quadraticRowEnergy S N v ≤ T * quadraticSieveEnergy N v

noncomputable def quadraticRowNorm (S : Finset ℕ) (N : ℕ) : ℝ :=
  sSup (Set.range fun v : ℕ → ℂ => quadraticRowEnergy S N v / quadraticSieveEnergy N v)

theorem quadraticRowEnergy_nonneg (S : Finset ℕ) (N : ℕ) (v : ℕ → ℂ) :
    0 ≤ quadraticRowEnergy S N v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quadraticRowEnergy_trivial (S : Finset ℕ) (N : ℕ) (v : ℕ → ℂ) :
    quadraticRowEnergy S N v ≤ (S.card : ℝ) * N * quadraticSieveEnergy N v := by
  calc
    _ ≤ ∑ _m ∈ S, (N : ℝ) * quadraticSieveEnergy N v :=
      Finset.sum_le_sum (fun _ _ => quadraticTransposeSum_trivial N v _)
    _ = _ := by simp [mul_assoc]

theorem quadraticRow_ratios_bounded (S : Finset ℕ) (N : ℕ) :
    BddAbove (Set.range fun v : ℕ → ℂ =>
      quadraticRowEnergy S N v / quadraticSieveEnergy N v) := by
  refine ⟨(S.card : ℝ) * N, ?_⟩
  rintro y ⟨v, rfl⟩
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : quadraticSieveEnergy N v = 0
  · simp only [hzero, div_zero]
    positivity
  · exact (div_le_iff₀ (lt_of_le_of_ne hE (Ne.symm hzero))).mpr (quadraticRowEnergy_trivial S N v)

theorem quadraticRowNorm_nonneg (S : Finset ℕ) (N : ℕ) : 0 ≤ quadraticRowNorm S N := by
  have hh := le_csSup (quadraticRow_ratios_bounded S N)
    (Set.mem_range_self (f := fun v : ℕ → ℂ =>
      quadraticRowEnergy S N v / quadraticSieveEnergy N v) (fun _ => 0))
  simpa only [quadraticRowNorm, quadraticRowEnergy, quadraticTransposeSum, zero_mul, Finset.sum_const_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] using hh

theorem quadraticRowNorm_bound (S : Finset ℕ) (N : ℕ) :
    QuadraticRowBound S N (quadraticRowNorm S N) := by
  intro v
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : quadraticSieveEnergy N v = 0
  · have ht := quadraticRowEnergy_trivial S N v
    simpa only [hzero, mul_zero] using ht
  · exact (div_le_iff₀ (lt_of_le_of_ne hE (Ne.symm hzero))).mp
      (le_csSup (quadraticRow_ratios_bounded S N) (Set.mem_range_self v))

theorem quadraticRowNorm_le {S : Finset ℕ} {N : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (h : QuadraticRowBound S N T) : quadraticRowNorm S N ≤ T := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨v, rfl⟩
  have hE : 0 ≤ quadraticSieveEnergy N v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : quadraticSieveEnergy N v = 0
  · simpa only [hzero, div_zero] using hT
  · exact (div_le_iff₀ (lt_of_le_of_ne hE (Ne.symm hzero))).mpr (h v)

theorem QuadraticRowBound.mono_constant {S : Finset ℕ} {N : ℕ} {T U : ℝ}
    (h : QuadraticRowBound S N T) (hTU : T ≤ U) : QuadraticRowBound S N U := by
  intro v
  exact (h v).trans (mul_le_mul_of_nonneg_right hTU (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Ostmann

end OAI

end
