import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MobiusDensity
import Mathlib.Data.Nat.Sqrt

open Finset
namespace Estermann
noncomputable section

private def cell (f a b : ℕ) : ℝ :=
  if a.gcd b ∣ f then 1 / (a.lcm b : ℝ) else 0

private theorem cell_nonneg (f a b : ℕ) : 0 ≤ cell f a b := by
  unfold cell
  split_ifs <;> positivity

private theorem extra_column {T b : ℕ} (hb : T < b) (f : ℕ) :
    ∑ a ∈ Icc 1 T, cell f a b ≤ 1 := by
  have hbp : 0 < b := by omega
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hbp
  calc
    _ ≤ ∑ a ∈ Icc 1 T, 1/(b:ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha0 := (mem_Icc.mp ha).1
      unfold cell
      split_ifs
      · have hp : 0 < a.lcm b := Nat.lcm_pos ha0 hbp
        have he := Nat.le_of_dvd hp (Nat.dvd_lcm_right a b)
        exact one_div_le_one_div_of_le hb' (by exact_mod_cast he)
      · positivity
    _ = (T:ℝ)/b := by simp [Nat.card_Icc, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hb').2 (by exact_mod_cast hb.le)

private theorem local_extra (f n : ℕ) :
    (∑ a ∈ Icc 1 n.sqrt, ∑ b ∈ Icc 1 (n+f).sqrt, cell f a b) - localDensity f n.sqrt =
      ∑ b ∈ Ioc n.sqrt (n+f).sqrt, ∑ a ∈ Icc 1 n.sqrt, cell f a b := by
  have hsplit : Icc 1 (n+f).sqrt = Icc 1 n.sqrt ∪ Ioc n.sqrt (n+f).sqrt := by
    ext b
    have hn := Nat.sqrt_le_sqrt (Nat.le_add_right n f)
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hdis : Disjoint (Icc 1 n.sqrt) (Ioc n.sqrt (n+f).sqrt) := by
    apply disjoint_left.mpr
    intro b h1 h2
    exact (mem_Ioc.mp h2).1.not_ge (mem_Icc.mp h1).2
  rw [hsplit]
  simp_rw [sum_union hdis]
  rw [sum_add_distrib,localDensity,densityPairs,Finset.product_eq_sprod,sum_product]
  change _ + _ - (∑ a ∈ Icc 1 n.sqrt, ∑ b ∈ Icc 1 n.sqrt, cell f a b) = _
  rw [add_sub_cancel_left, sum_comm]

private theorem sum_extra_le (f M : ℕ) :
    (∑ n ∈ Icc 1 M, ((Ioc n.sqrt (n+f).sqrt).card:ℝ)) ≤ (f:ℝ)*(M+f).sqrt := by
  let R := (M+f).sqrt
  calc
    _ = ∑ n ∈ Icc 1 M, ∑ b ∈ Icc 1 R,
        if n.sqrt < b ∧ b ≤ (n+f).sqrt then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter]
      have he : (Icc 1 R).filter (fun b => n.sqrt < b ∧ b ≤ (n+f).sqrt) =
          Ioc n.sqrt (n+f).sqrt := by
        have hle : (n+f).sqrt ≤ R := Nat.sqrt_le_sqrt (Nat.add_le_add_right (mem_Icc.mp hn).2 f)
        ext b
        simp only [mem_filter,mem_Icc,mem_Ioc]
        omega
      rw [he]
      simp
    _ ≤ ∑ _b ∈ Icc 1 R, (f:ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have hsub : (Icc 1 M).filter (fun n => n.sqrt < b ∧ b ≤ (n+f).sqrt) ⊆
          Ico (b^2-f) (b^2) := by
        intro n hn
        obtain ⟨_,hlt,hle⟩ := mem_filter.mp hn
        exact mem_Ico.mpr ⟨by have := Nat.le_sqrt'.mp hle; omega, Nat.sqrt_lt'.mp hlt⟩
      exact_mod_cast (card_le_card hsub).trans (show (Ico (b^2-f) (b^2)).card ≤ f by
        rw [Nat.card_Ico]; omega)
    _ = _ := by simp [Nat.card_Icc,R,mul_comm]

theorem model_symmetric_error (f M : ℕ) :
    |model f M - 4 * ∑ n ∈ Icc 1 M, localDensity f n.sqrt| ≤ 4*(f:ℝ)*(M+f).sqrt := by
  unfold model
  change |4 * (∑ n ∈ Icc 1 M, ∑ a ∈ Icc 1 n.sqrt, ∑ b ∈ Icc 1 (n+f).sqrt, cell f a b) - _| ≤ _
  rw [← mul_sub, ← sum_sub_distrib]
  simp_rw [local_extra]
  have hn : 0 ≤ ∑ n ∈ Icc 1 M, ∑ b ∈ Ioc n.sqrt (n+f).sqrt,
      ∑ a ∈ Icc 1 n.sqrt, cell f a b := by
    exact sum_nonneg fun n _ => sum_nonneg fun b _ => sum_nonneg fun a _ => cell_nonneg f a b
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hn), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (sum_le_sum fun n _ => ?_) (sum_extra_le f M)
  calc
    _ ≤ ∑ _b ∈ Ioc n.sqrt (n+f).sqrt, (1:ℝ) :=
      sum_le_sum fun _ hb => extra_column (mem_Ioc.mp hb).1 f
    _ = _ := by simp

end
end Estermann
