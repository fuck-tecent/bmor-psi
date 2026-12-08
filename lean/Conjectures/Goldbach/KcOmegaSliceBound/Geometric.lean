import Mathlib

namespace KcOmegaSliceAux

open Finset
open scoped Classical
noncomputable section

theorem finite_product_geometric (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (t : ℝ) (ht : 1 < t) (B : ℕ) (htail : ∀ p, B < p → f p ≤ t) :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset ℕ, (∏ p ∈ S, f p) ≤ K * t ^ S.card := by
  let g : ℕ → ℝ := fun p => max 1 (f p)
  let K : ℝ := ∏ p ∈ range (B + 1), g p
  have hg : ∀ p, 1 ≤ g p := fun p => le_max_left _ _
  have hK : 1 ≤ K := Finset.one_le_prod₀ fun p _ => hg p
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro S
  let a : ℕ → ℝ := fun p => if p ≤ B then g p else 1
  have ha : ∀ p, 0 ≤ a p := by
    intro p
    dsimp [a]
    split_ifs <;> linarith [hg p]
  have hpoint : ∀ p, f p ≤ a p * t := by
    intro p
    by_cases hp : p ≤ B
    · have hfg : f p ≤ g p := le_max_right _ _
      have hh : 0 ≤ g p * (t - 1) := mul_nonneg (by linarith [hg p]) (by linarith)
      simpa only [a, hp, ite_true] using (show f p ≤ g p * t by nlinarith)
    · simpa only [a, hp, ite_false, one_mul] using htail p (by omega)
  have hsmall : (∏ p ∈ S, a p) ≤ K := by
    have he : (∏ p ∈ S, a p) = ∏ p ∈ S.filter (fun p => p ≤ B), g p := by
      simp only [a, Finset.prod_filter]
    rw [he]
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      have hpB := (mem_filter.mp hp).2
      exact mem_range.mpr (by omega : p < B + 1)
    · intro p _
      exact zero_le_one.trans (hg p)
    · intro p _ _
      exact hg p
  calc
    _ ≤ ∏ p ∈ S, a p * t := Finset.prod_le_prod₀ (fun p _ => hf p) (fun p _ => hpoint p)
    _ = (∏ p ∈ S, a p) * t ^ S.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))

theorem singular_le_geometric (t : ℝ) (ht : 1 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 0 < d →
      rho d ≤ K * t ^ ArithmeticFunction.cardFactors d := by
  let f : ℕ → ℝ := fun p => if 2 < p then 1 + 1 / ((p : ℝ) - 2) else 1
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split_ifs with hp
    · have hpR : (2 : ℝ) < p := by exact_mod_cast hp
      positivity
    · norm_num
  obtain ⟨B, hB⟩ := exists_nat_gt (2 + 1 / (t - 1))
  have htail : ∀ p, B < p → f p ≤ t := by
    intro p hp
    by_cases hp2 : 2 < p
    · have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hBp : (B : ℝ) < p := by exact_mod_cast hp
      have hrec : 1 / (t - 1) ≤ (p : ℝ) - 2 := by linarith
      have hmul : (1 : ℝ) ≤ ((p : ℝ) - 2) * (t - 1) :=
        (div_le_iff₀ (by linarith : (0 : ℝ) < t - 1)).mp hrec
      have hi : 1 / ((p : ℝ) - 2) ≤ t - 1 :=
        (div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (by nlinarith)
      simpa only [f, hp2, ite_true] using (show 1 + 1 / ((p : ℝ) - 2) ≤ t by linarith)
    · simpa only [f, hp2, ite_false] using ht.le
  obtain ⟨K, hK, hprod⟩ := finite_product_geometric f hf t ht B htail
  refine ⟨K, hK, ?_⟩
  intro d _hd
  have he : rho d = ∏ p ∈ d.primeFactors, f p := by
    simp only [rho, f, Finset.prod_filter]
  rw [he]
  have hcard : d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
    change d.primeFactorsList.toFinset.card ≤ d.primeFactorsList.length
    exact List.toFinset_card_le d.primeFactorsList
  exact (hprod d.primeFactors).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht.le hcard) hK.le)

theorem factorial_exponential_bound (u L : ℝ) (hu : 0 < u) (hL : 0 ≤ L)
    (i s : ℕ) (hs : 2 * s ≤ i) :
    L ^ (i - 2 * s) / (Nat.factorial (i - 2 * s) : ℝ) ≤
      Real.exp (u * L) * u ^ (-(i : ℝ)) * u ^ (2 * s) := by
  have hb := Real.pow_div_factorial_le_exp (u * L) (mul_nonneg hu.le hL) (i - 2 * s)
  rw [mul_pow] at hb
  have hpow : 0 < u ^ (i - 2 * s) := pow_pos hu _
  have hd : L ^ (i - 2 * s) / (Nat.factorial (i - 2 * s) : ℝ) ≤
      Real.exp (u * L) / u ^ (i - 2 * s) := by
    apply (le_div_iff₀ hpow).mpr
    convert hb using 1 <;> ring
  have hi : (i : ℝ) = ((i - 2 * s : ℕ) : ℝ) + ((2 * s : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hs).symm
  have he : u ^ (-(i : ℝ)) * u ^ (2 * s) = (u ^ (i - 2 * s))⁻¹ := by
    calc
      _ = u ^ (-(i : ℝ)) * u ^ ((2 * s : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = u ^ (-(i : ℝ) + ((2 * s : ℕ) : ℝ)) := (Real.rpow_add hu _ _).symm
      _ = u ^ (-((i - 2 * s : ℕ) : ℝ)) := by congr 1; linarith
      _ = _ := by rw [Real.rpow_neg hu.le, Real.rpow_natCast]
  calc
    _ ≤ Real.exp (u * L) / u ^ (i - 2 * s) := hd
    _ = _ := by rw [div_eq_mul_inv, ← he]; ring

end
end KcOmegaSliceAux
