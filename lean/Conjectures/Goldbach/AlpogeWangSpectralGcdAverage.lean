import Mathlib
open Finset Real

namespace SpectralGcd
def hit (d n:ℕ) : ℝ := if d ∣ n then 1 else 0
lemma nonneg (d n:ℕ) : 0 ≤ hit d n := by unfold hit; split_ifs <;> norm_num
lemma count {F d:ℕ} (hF:0 < F) (hd:0 < d) :
    (∑ n ∈ Icc F (2*F),hit d n) ≤ 2*(F:ℝ)/d := by
  classical
  have sub : (Icc F (2*F)).filter (fun n => d ∣ n) ⊆
      (range (2*F).succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    intro n hn
    obtain ⟨hi,h⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h⟩
  have H := card_le_card sub
  rw [Nat.card_multiples'] at H
  simp only [hit,sum_boole]
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
  exact_mod_cast (Nat.mul_le_mul_right d H).trans (Nat.div_mul_le_self (2*F) d)

lemma major {n m:ℕ} (D:Finset ℕ) (h:n.gcd m ∈ D) :
    ((n.gcd m:ℕ):ℝ) ≤ ∑ d ∈ D, (d:ℝ)*hit d n*hit d m := by
  have H := single_le_sum (f:=fun d:ℕ => (d:ℝ)*hit d n*hit d m)
    (fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)) (nonneg _ _)) h
  simpa only [hit,if_pos (Nat.gcd_dvd_left n m),if_pos (Nat.gcd_dvd_right n m),mul_one] using H
end SpectralGcd

open SpectralGcd
theorem Conjectures.Goldbach.AlpogeWangSpectralGcdAverage : (by
  classical
  exact
    (∀ (F D : ℕ), 0 < F → 0 < D →
      (∑ n ∈ Finset.Icc F (2*F), Real.sqrt ((n.gcd D : ℕ) : ℝ)) ≤
        2*(F : ℝ)*(D.divisors.card : ℝ)) ∧
    (∀ F : ℕ, 0 < F →
      (∑ n ∈ Finset.Icc F (2*F), ∑ m ∈ Finset.Icc F (2*F), (n.gcd m : ℝ)) ≤
        4*(F : ℝ)^2*(1+Real.log (2*(F : ℝ))))) := by
  classical
  constructor
  · intro F D hF hD
    let S := Icc F (2*F)
    have each (n) : sqrt ((n.gcd D:ℕ):ℝ) ≤ ∑ d ∈ D.divisors, (d:ℝ)*hit d n := by
      have hg : 1 ≤ n.gcd D := Nat.gcd_pos_of_pos_right n hD
      have hgr : (1:ℝ) ≤ n.gcd D := by exact_mod_cast hg
      apply (sqrt_le_iff.mpr ⟨show (0:ℝ) ≤ n.gcd D by positivity,show ((n.gcd D:ℕ):ℝ) ≤ ((n.gcd D:ℕ):ℝ)^2 by nlinarith [sq_nonneg ((n.gcd D:ℝ)-1)]⟩).trans
      have he := single_le_sum (f:=fun d:ℕ => (d:ℝ)*hit d n)
        (fun d _ => mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n D,hD.ne'⟩)
      simpa only [hit,if_pos (Nat.gcd_dvd_left n D),mul_one] using he
    calc
      _ ≤ ∑ n ∈ S, ∑ d ∈ D.divisors,(d:ℝ)*hit d n := sum_le_sum fun n _ => each n
      _ = ∑ d ∈ D.divisors,(d:ℝ)*∑ n ∈ S,hit d n := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ _d ∈ D.divisors,2*(F:ℝ) := by
        apply sum_le_sum
        intro d hd
        have hd' := Nat.pos_of_mem_divisors hd
        rw [mul_comm]
        exact (le_div_iff₀ (by exact_mod_cast hd' : (0:ℝ)<d)).mp (count hF hd')
      _ = _ := by simp [mul_comm]
  · intro F hF
    let S := Icc F (2*F)
    let D := Icc 1 (2*F)
    let H (d:ℕ) := ∑ n ∈ S,hit d n
    have h0 (d) : 0 ≤ H d := sum_nonneg fun n _ => nonneg d n
    calc
      _ ≤ ∑ n ∈ S, ∑ m ∈ S, ∑ d ∈ D, (d:ℝ)*hit d n*hit d m := by
        apply sum_le_sum
        intro n hn
        apply sum_le_sum
        intro m hm
        have h1 := mem_Icc.mp hn
        exact major D (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left m (hF.trans_le h1.1),
          (Nat.gcd_le_left m (hF.trans_le h1.1)).trans h1.2⟩)
      _ = ∑ d ∈ D,(d:ℝ)*(H d)^2 := by
        calc
          _ = ∑ n ∈ S,∑ d ∈ D,(d:ℝ)*hit d n*H d := by
            apply sum_congr rfl
            intro n _
            rw [sum_comm]
            simp only [H,mul_sum]
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro d _
            rw [←sum_mul,←mul_sum]
            dsimp only [H]
            ring
      _ ≤ ∑ d ∈ D, 4*(F:ℝ)^2*(d:ℝ)⁻¹ := by
        apply sum_le_sum
        intro d hd
        have hd' := (mem_Icc.mp hd).1
        have hp : (0:ℝ)<d := by exact_mod_cast hd'
        have hh := pow_le_pow_left₀ (h0 d) (count hF hd') 2
        apply (mul_le_mul_of_nonneg_left hh hp.le).trans_eq
        field_simp
        <;> ring
      _ ≤ _ := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [D,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using harmonic_le_one_add_log (2*F)