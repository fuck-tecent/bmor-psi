import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Fourier

/-!
# Fourier energy of weighted residue-class counts

The exponential weight is multiplicative under addition. Thus the product of
two Fourier sums has coefficient at N exactly the weight of N times the count
of ordered pairs with sum N. Subtract the prescribed center only on its own
residue class before applying Parseval.
-/

open Finset
open scoped BigOperators Classical
namespace TFI
noncomputable section

variable {K J q : ℕ} [NeZero J]

private def weightedChar (K : ℕ) (α : ZMod J) (x : ℕ) : ℂ :=
  (wt K x : ℂ) * ZMod.stdAddChar (α * (x : ZMod J))

private lemma weightedChar_add (K : ℕ) (α : ZMod J) (x y : ℕ) :
    weightedChar K α x * weightedChar K α y = weightedChar K α (x+y) := by
  have hw : wt K (x+y) = wt K x * wt K y := by
    rw [wt, wt, wt, Nat.cast_add, neg_add, add_div, Real.exp_add]
  rw [weightedChar, weightedChar, weightedChar, hw, Complex.ofReal_mul, Nat.cast_add,
    mul_add, AddChar.map_add_eq_mul, mul_mul_mul_comm]

private def residuePairs (K : ℕ) (a b : ZMod q) : Finset (ℕ × ℕ) :=
  ((P K q).filter fun x : ℕ => (x : ZMod q) = a) ×ˢ
    ((P K q).filter fun x : ℕ => (x : ZMod q) = b)

private lemma pairs_count (K N : ℕ) (a b : ZMod q) :
    (((residuePairs K a b).filter fun v => v.1 + v.2 = N).card : ℝ) = counts K N a b := by
  unfold counts
  congr 2
  ext v
  simp only [residuePairs, mem_filter, mem_product]
  tauto

private lemma pairs_in_range (K : ℕ) (a b : ZMod q) :
    ∀ z ∈ residuePairs K a b, z.1 + z.2 ∈ Icc 0 (2 * K^80) := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  have h2 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  rw [two_mul]
  exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.add_le_add h1 h2⟩

private lemma counts_off_residue (K N : ℕ) (a b : ZMod q)
    (hn : (N : ZMod q) ≠ a + b) : counts K N a b = 0 := by
  have he : ((P K q ×ˢ P K q).filter fun v =>
      v.1 + v.2 = N ∧ (v.1 : ZMod q) = a ∧ (v.2 : ZMod q) = b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hv).2
    exact hn (by rw [← h1, Nat.cast_add, h2, h3])
  rw [counts, he, card_empty, Nat.cast_zero]

private lemma Fa_mul (K : ℕ) (α : ZMod J) (a b : ZMod q) :
    Fa K α a * Fa K α b =
      ∑ N ∈ Icc 0 (2*K^80), (counts K N a b : ℂ) * weightedChar K α N := by
  let f (v : ℕ × ℕ) := weightedChar K α (v.1+v.2)
  calc
    _ = ∑ v ∈ residuePairs K a b, f v := by
      rw [Fa, Fa, sum_mul_sum, residuePairs, sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      exact weightedChar_add K α x y
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (pairs_in_range K a b) f]
      apply sum_congr rfl
      intro N _
      rw [← pairs_count K N a b, Complex.ofReal_natCast, ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro v hv
      exact congrArg (weightedChar K α) (mem_filter.mp hv).2

private def ctr (K : ℕ) (m : ℕ → ℝ) (α : ZMod J) (c : ZMod q) : ℂ :=
  ∑ N ∈ Icc 0 (2*K^80),
    if ((N : ℕ) : ZMod q) = c then (m N : ℂ) * weightedChar K α N else 0

private def diffCoeff (K : ℕ) (m : ℕ → ℝ) (a b : ZMod q) (N : ℕ) : ℂ :=
  if (N : ZMod q) = a+b then ((wt K N * (counts K N a b - m N) : ℝ) : ℂ) else 0

private theorem centered_mul (K : ℕ) (m : ℕ → ℝ) (α : ZMod J) (a b : ZMod q) :
    Fa K α a * Fa K α b - ctr K m α (a+b) =
      ∑ N ∈ Icc 0 (2*K^80), diffCoeff K m a b N * ZMod.stdAddChar (α * (N:ZMod J)) := by
  rw [Fa_mul, ctr, ← sum_sub_distrib]
  apply sum_congr rfl
  intro N _
  by_cases hN : (N : ZMod q) = a+b
  · simp only [hN, ite_true, diffCoeff, weightedChar, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · simp [diffCoeff, hN, counts_off_residue K N a b hN]


private lemma centered_parseval (hJ : 2*K^80 < J) (m : ℕ → ℝ)
    (a b : ZMod q) :
    (𝔼 α : ZMod J, if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then
      ‖Fa K α a * Fa K α b - ctr K m α (a+b)‖^2 else 0) =
      ∑ N ∈ Icc 0 (2*K^80), (wt K N)^2 *
        if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (N : ZMod q) = a+b then
          (counts K N a b - m N)^2 else 0 := by
  by_cases hab : a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
  · simp only [ite_eq_left hab, centered_mul]
    rw [avg_char_Icc hJ (diffCoeff K m a b)]
    apply sum_congr rfl
    intro N _
    by_cases hn : (N : ZMod q) = a+b
    · rw [diffCoeff, ite_eq_left hn, ite_eq_left ⟨hab.1, hab.2.1, hab.2.2, hn⟩,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    · simp [diffCoeff, hn]
  · have hbad (N : ℕ) : ¬(a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (N : ZMod q) = a+b) :=
      fun h => hab ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hab, hbad]

theorem upper_parseval {K q J : ℕ} [Fact q.Prime] [NeZero J] (hJ : 2*K^80 < J)
    (m : ℕ → ℝ) :
    ∃ h : ZMod J → ZMod q → ℂ,
      (𝔼 α : ZMod J, V (Fa K α) (h α)) =
        ∑ N ∈ Icc 0 (2*K^80), (wt K N)^2 * row (q:=q) K N (m N) := by
  refine ⟨ctr K m, ?_⟩
  simp only [V, row, expect_sum_comm, Finset.mul_sum]
  rw [sum_comm (s := Icc 0 (2*K^80))]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s := Icc 0 (2*K^80))]
  exact sum_congr rfl fun b _ => centered_parseval hJ m a b

end
end TFI
