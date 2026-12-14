import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Incomplete
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Trace
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.VaughanTools

namespace Fkm2014
open Finset

lemma weight_prefix_bound {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : ℤ)
    (ha : a.natAbs.Coprime p) (m T : ℕ) (hT : T ≤ p) :
    ‖∑ n ∈ Ioc 0 T, weight p a (m*n)‖ ≤ 7*Real.sqrt (T:ℝ)*(p:ℝ)^(1/4:ℝ) := by
  by_cases hm : (m:ZMod p) = 0
  · have hz (n : ℕ) : weight p a (m*n) = 0 := by simp [weight, Nat.cast_mul, hm, qr]
    simp only [hz,sum_const_zero,norm_zero]
    positivity
  let c := (a:ZMod p)*(m:ZMod p)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (shift_nonzero a ha) (inv_ne_zero hm)
  have h := qrIncomplete hp3 0 c hc.symm 0 T hT
  have he (n : ℕ) : weight p a (m*n) = ((qr p (n:ZMod p)*qr p ((n:ZMod p)+c) : ℝ):ℂ) := by
    rw [Nat.mul_comm, weight_mul a n m hm]
  simpa only [he, zero_add, add_zero] using h

lemma weight_long_gram {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : ℤ)
    (ha : a.natAbs.Coprime p) (A B M N : ℕ) (hM : A+M<p) (hN : B+N<p)
    (α β : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ Ioc A (A+M), ∑ n ∈ Ioc B (B+N), α m*β n*weight p a (m*n)‖^2 ≤
      (M:ℝ)*((N:ℝ)*M + (N:ℝ)^2*(7*Real.sqrt (M:ℝ)*(p:ℝ)^(1/4:ℝ))) := by
  classical
  let S := Ioc A (A+M)
  let T := Ioc B (B+N)
  let f (m n : ℕ) := weight p a (m*n)
  let C := 7*Real.sqrt (M:ℝ)*(p:ℝ)^(1/4:ℝ)
  let K (i j : ℕ) := ‖∑ m ∈ S, f m i * (starRingEnd ℂ) (f m j)‖
  have cs : S.card = M := by simp [S,Nat.card_Ioc]
  have ct : T.card = N := by simp [T,Nat.card_Ioc]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have trivial (i j : ℕ) : K i j ≤ M := by
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _m ∈ S, (1:ℝ) := by
           apply sum_le_sum
           intro m _
           rw [norm_mul,Complex.norm_conj]
           simpa only [one_mul] using mul_le_mul (norm_weight a (m*i)) (norm_weight a (m*j)) (norm_nonneg _) zero_le_one
         _ = _ := by simp [cs]
  let v (i : ℕ) := (a:ZMod p)*(i:ZMod p)⁻¹
  have off (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hne : i ≠ j) : K i j ≤ C := by
    have hi' := (mem_Ioc.mp hi).2.trans_lt hN
    have hj' := (mem_Ioc.mp hj).2.trans_lt hN
    have hi0 := nat_ne_zero (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) hi'
    have hj0 := nat_ne_zero (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1) hj'
    have hv : v i ≠ v j := by
      intro h
      apply hne
      apply nat_inj_below hi' hj'
      exact inv_injective (mul_left_cancel₀ (shift_nonzero a ha) h)
    have he (m : ℕ) (hm : m ∈ S) : f m i * (starRingEnd ℂ) (f m j) =
        ((qr p ((m:ZMod p)+v i)*qr p ((m:ZMod p)+v j) : ℝ):ℂ) := by
      have hm0 := nat_ne_zero (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) ((mem_Ioc.mp hm).2.trans_lt hM)
      dsimp only [f]
      rw [weight_mul a m i hi0, weight_mul a m j hj0, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      dsimp only [v]
      linear_combination (qr p ((m:ZMod p)+(a:ZMod p)*(i:ZMod p)⁻¹) * qr p ((m:ZMod p)+(a:ZMod p)*(j:ZMod p)⁻¹)) * qr_square hm0
    rw [show K i j = ‖∑ m ∈ S, ((qr p ((m:ZMod p)+v i)*qr p ((m:ZMod p)+v j) : ℝ):ℂ)‖ from congrArg norm (sum_congr rfl he)]
    exact qrIncomplete hp3 (v i) (v j) hv A M (by omega)
  have row (i : ℕ) (hi : i ∈ T) : ∑ j ∈ T, K i j ≤ M + N*C := by
    calc _ ≤ ∑ j ∈ T, ((if j=i then (M:ℝ) else 0) + C) := by
           apply sum_le_sum
           intro j hj
           by_cases hij : j=i
           · rw [ite_eq_left hij]; exact (trivial i j).trans (le_add_of_nonneg_right hC)
           · rw [ite_eq_right hij,zero_add]; exact off i hi j hj (Ne.symm hij)
         _ = _ := by simp [sum_add_distrib,hi,ct]
  have h := FM.bounded_gram S T α β f hα hβ
  change _ ≤ (S.card:ℝ)*∑ i ∈ T, ∑ j ∈ T, K i j at h
  rw [cs] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  calc _ ≤ ∑ _i ∈ T, ((M:ℝ)+N*C) := sum_le_sum row
       _ = _ := by simp only [sum_const, nsmul_eq_mul,ct]; dsimp [C]; ring

end Fkm2014
