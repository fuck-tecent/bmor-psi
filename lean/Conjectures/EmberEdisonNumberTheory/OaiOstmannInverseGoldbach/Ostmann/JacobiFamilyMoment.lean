import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PeriodicCharacterSum
import Mathlib.Analysis.Complex.Norm

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/OddJacobiMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem odd_jacobi_even_moment_bound (hB : PublishedBonamiBound)
    (P S : Finset ℕ) (hS : ∀ s ∈ S, Squarefree s)
    (hP : ∀ s ∈ S, s.primeFactors ⊆ P) (U M l : ℕ)
    (hU : ∀ s ∈ S, s ≤ U) (hl : 0 < l) (a : S → ℝ) :
    (∑ m ∈ Finset.range M, if Odd m then
        |∑ s : S, a s * realJacobi s.val m| ^ (2 * l) else 0) ≤
      (M : ℝ) *
        (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * |a s| ^ 2) ^ l +
      (8 * (U : ℝ) ^ (2 * l)) * (∑ s : S, |a s|) ^ (2 * l) := by
  classical
  let μ : ℕ → ℝ := fun m => if Odd m then 1 else 0
  have hμ : ∀ m ∈ Finset.range M, 0 ≤ μ m := by
    intro m hm
    dsimp [μ]
    split <;> norm_num
  have hE : 0 ≤ 8 * (U : ℝ) ^ (2 * l) := by positivity
  have hns (t : Fin (2 * l) → S) (ht : ¬IsSquare (∏ j, (t j).val)) :
      |∑ m ∈ Finset.range M, μ m * realJacobi (∏ j, (t j).val) m| ≤
        8 * (U : ℝ) ^ (2 * l) := by
    have hn : 0 < ∏ j, (t j).val := Finset.prod_pos (fun j _ =>
      Nat.pos_of_ne_zero (hS _ (t j).property).ne_zero)
    have hnU : ∏ j, (t j).val ≤ U ^ (2 * l) := by
      calc
        _ ≤ ∏ _j : Fin (2 * l), U := Finset.prod_le_prod (fun j _ => hU _ (t j).property)
        _ = _ := by simp
    have hh := nonsquare_jacobi_sum_range_bound (∏ j, (t j).val) M hn ht
    have heq : (∑ m ∈ Finset.range M, μ m * realJacobi (∏ j, (t j).val) m) =
        ∑ m ∈ Finset.range M, if Odd m then realJacobi (∏ j, (t j).val) m else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [μ]
      split <;> simp_all
    rw [heq]
    exact hh.trans (by exact_mod_cast Nat.mul_le_mul_left 8 hnU)
  have h := weighted_jacobi_even_moment_bound hB P S (Finset.range M) hS hP μ hμ a l hl
    (8 * (U : ℝ) ^ (2 * l)) hE hns
  have hmass : (∑ m ∈ Finset.range M, μ m) ≤ M := by
    calc
      _ ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        dsimp [μ]
        split <;> norm_num
      _ = M := by simp
  have hleft : (∑ m ∈ Finset.range M, μ m * |∑ s : S, a s * realJacobi s.val m| ^ (2 * l)) =
      ∑ m ∈ Finset.range M, if Odd m then |∑ s : S, a s * realJacobi s.val m| ^ (2 * l) else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [μ]
    split <;> simp_all
  rw [hleft] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right hmass (by positivity)) _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/ComplexJacobiMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem complex_odd_jacobi_even_moment_bound (hB : PublishedBonamiBound)
    (P S : Finset ℕ) (hS : ∀ s ∈ S, Squarefree s)
    (hP : ∀ s ∈ S, s.primeFactors ⊆ P) (U M l : ℕ)
    (hU : ∀ s ∈ S, s ≤ U) (hl : 0 < l) (b : S → ℂ) :
    (∑ m ∈ Finset.range M, if Odd m then
        ‖∑ s : S, b s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) else 0) ≤
      (2 : ℝ) ^ (2 * l) * ((M : ℝ) *
        (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b s‖ ^ 2) ^ l +
      (8 * (U : ℝ) ^ (2 * l)) * (∑ s : S, ‖b s‖) ^ (2 * l)) := by
  classical
  let B := (M : ℝ) *
    (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b s‖ ^ 2) ^ l +
    (8 * (U : ℝ) ^ (2 * l)) * (∑ s : S, ‖b s‖) ^ (2 * l)
  have hcomponent (a : S → ℝ) (ha : ∀ s, |a s| ≤ ‖b s‖) :
      (∑ m ∈ Finset.range M, if Odd m then
        |∑ s : S, a s * realJacobi s.val m| ^ (2 * l) else 0) ≤ B := by
    apply (odd_jacobi_even_moment_bound hB P S hS hP U M l hU hl a).trans
    have he : (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * |a s| ^ 2) ≤
        ∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b s‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (ha s) 2) (by positivity)
    have he0 : 0 ≤ ∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * |a s| ^ 2 := by
      positivity
    have hsum : (∑ s : S, |a s|) ≤ ∑ s : S, ‖b s‖ := Finset.sum_le_sum (fun s _ => ha s)
    dsimp [B]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 he l) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum (2 * l)) (by positivity))
  have hre := hcomponent (fun s => (b s).re) (fun s => Complex.abs_re_le_norm (b s))
  have him := hcomponent (fun s => (b s).im) (fun s => Complex.abs_im_le_norm (b s))
  have hpoint (m : ℕ) :
      ‖∑ s : S, b s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) ≤
        (2 : ℝ) ^ (2 * l - 1) *
          (|∑ s : S, (b s).re * realJacobi s.val m| ^ (2 * l) +
            |∑ s : S, (b s).im * realJacobi s.val m| ^ (2 * l)) := by
    let z := ∑ s : S, b s * (realJacobi s.val m : ℂ)
    have hz := (pow_le_pow_left₀ (norm_nonneg z) (Complex.norm_le_abs_re_add_abs_im z) (2 * l)).trans
      (add_pow_le (abs_nonneg z.re) (abs_nonneg z.im) (2 * l))
    simpa [z, Complex.mul_re, Complex.mul_im] using hz
  calc
    _ ≤ (2 : ℝ) ^ (2 * l - 1) *
        ((∑ m ∈ Finset.range M, if Odd m then
            |∑ s : S, (b s).re * realJacobi s.val m| ^ (2 * l) else 0) +
          ∑ m ∈ Finset.range M, if Odd m then
            |∑ s : S, (b s).im * realJacobi s.val m| ^ (2 * l) else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      split_ifs with h
      · exact hpoint m
      · simp
    _ ≤ (2 : ℝ) ^ (2 * l - 1) * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hre him) (by positivity)
    _ = (2 : ℝ) ^ (2 * l) * B := by
      calc
        _ = ((2 : ℝ) ^ (2 * l - 1) * 2) * B := by ring
        _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticSieve/JacobiFamilyMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem complex_odd_jacobi_chosen_moment_bound (hB : PublishedBonamiBound)
    {I : Type*} [Fintype I] (P S : Finset ℕ)
    (hS : ∀ s ∈ S, Squarefree s) (hP : ∀ s ∈ S, s.primeFactors ⊆ P)
    (U M l : ℕ) (hU : ∀ s ∈ S, s ≤ U) (hl : 0 < l)
    (b : I → S → ℂ) (pick : ℕ → I) (E A : ℝ)
    (henergy : ∀ i, (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E)
    (hmass : ∀ i, (∑ s : S, ‖b i s‖) ≤ A) :
    (∑ m ∈ Finset.range M, if Odd m then
        ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) else 0) ≤
      (Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * l) *
        ((M : ℝ) * E ^ l + (8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) := by
  classical
  have heach (i : I) :
      (∑ m ∈ Finset.range M, if Odd m then
        ‖∑ s : S, b i s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) else 0) ≤
      (2 : ℝ) ^ (2 * l) * ((M : ℝ) * E ^ l + (8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) := by
    apply (complex_odd_jacobi_even_moment_bound hB P S hS hP U M l hU hl (b i)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (henergy i) l
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (hmass i) (2 * l)
  calc
    _ ≤ ∑ i : I, ∑ m ∈ Finset.range M, if Odd m then
        ‖∑ s : S, b i s * (realJacobi s.val m : ℂ)‖ ^ (2 * l) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro m hm
      split_ifs with ho
      · exact Finset.single_le_sum
          (f := fun i : I => ‖∑ s : S, b i s * (realJacobi s.val m : ℂ)‖ ^ (2 * l))
          (fun i _ => by positivity) (Finset.mem_univ (pick m))
      · simp
    _ ≤ ∑ _i : I, (2 : ℝ) ^ (2 * l) *
        ((M : ℝ) * E ^ l + (8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) :=
      Finset.sum_le_sum (fun i _ => heach i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Ostmann

end OAI

end
