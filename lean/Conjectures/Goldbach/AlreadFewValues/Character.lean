import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# 虚二次判别式的实特征
在奇数分母上使用雅可比符号，在偶数上补零。由模四倍参数的周期性和
负一剩余类上的反对称性得到部分和上界，随后对倒数加权。
-/
namespace Conjectures.Goldbach.ValueCount
open Finset ArithmeticFunction
noncomputable section

/-- 对应于 x²+D y² 的特征。 -/
def chi (D n : ℕ) : ℝ := if n % 2 = 1 then (jacobiSym (-(D:ℤ)) n:ℝ) else 0

/-- 偶分母处取零让完全乘法性也适用于零。 -/
theorem chi_mul (D a b : ℕ) : chi D (a*b) = chi D a * chi D b := by
  unfold chi
  rw [Nat.mul_mod]
  by_cases h : a % 2 = 1
  · by_cases k : b % 2 = 1
    · simp [h,k,jacobiSym.mul_right' _ (show a ≠ 0 by omega) (show b ≠ 0 by omega)]
    · simp [h,show b % 2 = 0 by omega]
  · simp [show a % 2 = 0 by omega]

/-- 每个值在零和正负一中。 -/
theorem chi_cases (D n : ℕ) : chi D n = 0 ∨ chi D n = 1 ∨ chi D n = -1 := by
  unfold chi
  split
  · rcases jacobiSym.trichotomy (-(D:ℤ)) n with h|h|h <;> simp [h]
  · simp

/-- 周期可以直接取为 4D。 -/
theorem chi_period (D n : ℕ) : chi D n = chi D (n % (4*D)) := by
  unfold chi
  rw [Nat.mod_mod_of_dvd n (show 2 ∣ 4*D from dvd_mul_of_dvd_left (by decide) D)]
  split
  · rename_i h
    simpa using congrArg (Int.cast : ℤ → ℝ) (jacobiSym.mod_right (-(D:ℤ)) (Nat.odd_iff.mpr h))
  · rfl

/-- 因为 4D 在模 4D−1 下为一，D 的符号为一，负号给出负一。 -/
theorem chi_neg (D : ℕ) (hd : 0 < D) : chi D (4*D-1) = -1 := by
  let n := 4*D-1
  have hn : n % 2 = 1 := by unfold n; omega
  have ho := Nat.odd_iff.mpr hn
  have eq : jacobiSym (4*(D:ℤ)) n = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by
      rw [show 4*(D:ℤ) = 1+n by unfold n; omega,Int.add_emod_right])]
    exact jacobiSym.one_left n
  rw [jacobiSym.mul_left,jacobiSym.at_four ho,one_mul] at eq
  have s : ZMod.χ₄ (n:ZMod 4) = -1 := by
    rw [ZMod.χ₄_nat_mod_four,show n % 4 = 3 by unfold n; omega]
    decide
  change chi D n = _
  simp [chi,hn,jacobiSym.neg _ ho,eq,s]

/-- 反射一个完整周期，首尾均为零。 -/
theorem chi_cancel (D : ℕ) (hd : 0 < D) : ∑ i ∈ range (4*D), chi D i = 0 := by
  let M := 4*D
  have hm : 0 < M := by unfold M; omega
  have neg (i : ℕ) (hi : i ≤ M) : chi D (M-i) = -chi D i := by
    have e : M-i + M*i = (M-1)*i + M := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left i hm
      omega
    have mod : (M-i) % M = ((M-1)*i) % M := by
      simpa [Nat.add_mul_mod_self_left] using congrArg (fun x => x % M) e
    calc
      _ = chi D ((M-i) % M) := chi_period _ _
      _ = chi D ((M-1)*i) := by rw [mod]; exact (chi_period _ _).symm
      _ = _ := by rw [chi_mul,chi_neg _ hd,neg_one_mul]
  have he : ∑ i ∈ range (M+1), chi D i = ∑ i ∈ range (M+1), -chi D i := by
    rw [← sum_range_reflect (chi D) (M+1)]
    exact sum_congr rfl (fun i hi => neg i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hz : chi D M = 0 := by simp [chi,M,Nat.mul_mod]
  rw [sum_neg_distrib,sum_range_succ,hz,add_zero] at he
  change ∑ i ∈ range M, chi D i = 0
  linarith

/-- 去掉整周期后余项不足 4D 个。 -/
theorem chi_bound (D : ℕ) (hd : 0 < D) (n : ℕ) : ∑ i ∈ range n, chi D i ≤ 4*D := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 4*D
    · calc
        _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => by
          rcases chi_cases D i with h|h|h <;> linarith
        _ ≤ _ := by simpa using (show (n:ℝ) ≤ 4*D by exact_mod_cast hn.le)
    · have he : chi D = fun i => chi D (4*D+i) := by
        funext i
        exact (chi_period _ _).trans (by
          simpa using (chi_period D (4*D+i)).symm)
      have hs := sum_range_add (chi D) (4*D) (n-4*D)
      rw [Nat.add_sub_of_le (by omega : 4*D ≤ n),chi_cancel _ hd,zero_add,← he] at hs
      exact hs.trans_le (ih _ (by omega))

/-- 分部求和。保留末项的差使下一次归纳只需未加权的上界。 -/
theorem chi_harmonic (D : ℕ) (hd : 0 < D) (N : ℕ) :
    ∑ i ∈ Icc 1 N, chi D i / i ≤ 4*D := by
  let M : ℝ := 4*D
  let f := fun n => ∑ i ∈ range (n+1), chi D i
  have le (n : ℕ) : f n ≤ M := chi_bound D hd _
  have main (n : ℕ) : ∑ i ∈ Icc 1 n, chi D i / i ≤ M - (M-f n)/(n+1) := by
    induction n with
    | zero => simp [f,chi]
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_succ]
      have he : f (n+1) = f n + chi D (n+1) := sum_range_succ _ _
      refine (add_le_add_left ih _).trans ?_
      rw [show M - (M-f n)/(n+1) + chi D (n+1)/(n+1) =
          M - (M-f (n+1))/(n+1) by rw [he]; ring]
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (le _)) (by positivity) (by linarith)
  exact (main N).trans (sub_le_self _ (div_nonneg (sub_nonneg.mpr (le _)) (by positivity)))

end
end Conjectures.Goldbach.ValueCount
