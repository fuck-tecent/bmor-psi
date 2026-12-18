import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseWeighted
import Conjectures.Goldbach.GrhProgressionError
import Main

namespace OriginSieve
open Filter Finset ChenCore SieveDirect
def primeInterval (L X : ℕ) := (Ioc L X).filter Nat.Prime

-- Adapted from Dyadic2kLitP3starUpperSieveGrh
theorem grh_primeInterval_card_mul_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L X : ℕ, 2 ≤ L → L ≤ X →
      ((primeInterval L X).card : ℝ) * Real.log L ≤
        (X : ℝ) - L + C * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2 * C, by positivity, ?_⟩
  intro L X hL hLX
  let ψ (m : ℕ) := ∑ n ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt n
  have hψ (m : ℕ) (hm : 2 ≤ m) : |ψ m - m| ≤ C * Real.sqrt m * Real.log (2 * (m : ℝ)) ^ 2 := by
    simpa [ψ, Nat.mod_one] using hbound 1 1 m (by decide) (by decide) hm
  have hsub : Finset.range (L + 1) ⊆ Finset.range (X + 1) :=
    Finset.range_mono (by omega)
  have hIoc : Finset.Ioc L X = Finset.range (X + 1) \ Finset.range (L + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    omega
  have hsum : ∑ n ∈ Finset.Ioc L X, ArithmeticFunction.vonMangoldt n = ψ X - ψ L := by
    rw [hIoc]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  have hmono : C * Real.sqrt L * Real.log (2 * (L : ℝ)) ^ 2 ≤
      C * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2 := by
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hLX' : (L : ℝ) ≤ X := by exact_mod_cast hLX
    have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 2 * L) (show 2 * (L : ℝ) ≤ 2 * X by
      linarith)
    have hlog₀ := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * L)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLX') hC.le)
      (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _) (by positivity)
  calc
    _ = ∑ _p ∈ primeInterval L X, Real.log L := by simp
    _ ≤ ∑ p ∈ primeInterval L X, ArithmeticFunction.vonMangoldt p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
      exact Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) (by
        exact_mod_cast (Finset.mem_Ioc.mp hpI).1.le)
    _ ≤ ∑ n ∈ Finset.Ioc L X, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ψ X - ψ L := hsum
    _ ≤ _ := by
      have hLψ := neg_le_of_abs_le ((hψ L hL).trans hmono)
      have hXψ := le_of_abs_le (hψ X (hL.trans hLX))
      linarith

def bot (N T d : ℕ) := (N-5*T/4-1)/d
def top (N T d : ℕ) := (N-T-1)/d
def lengthI (T : ℕ) := 5*T/4-T

lemma endpoint_facts {N T d : ℕ} (ht : 20 ≤ T) (hn : 2*T ≤ N) (hd : 1 ≤ d)
    (hs : 32*d ≤ N) :
    2 ≤ bot N T d ∧ bot N T d ≤ top N T d ∧ top N T d ≤ N ∧
    N ≤ 8*d*bot N T d ∧ d*top N T d ≤ N ∧
    d*top N T d ≤ lengthI T + d*bot N T d + d := by
  unfold bot top lengthI
  have ha := Nat.mod_add_div (N-5*T/4-1) d
  have hb := Nat.mod_lt (N-5*T/4-1) hd
  have hc := Nat.mul_div_le (N-T-1) d
  refine ⟨(Nat.le_div_iff_mul_le hd).mpr (by omega),Nat.div_le_div_right (by omega),
    (Nat.div_le_self _ _).trans (by omega),?_,by omega,by omega⟩
  rw [mul_assoc]
  omega

lemma d_small {N d : ℕ} (hN : 1 ≤ N) (hd : d^3 ≤ N^2) :
    (d : ℝ) ≤ (N:ℝ)^(2/3:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast hd

lemma sqrt_error {N d X : ℕ} (hN : 1 ≤ N) (hd : d^3 ≤ N^2) (hx : d*X ≤ N) :
    (d:ℝ)*Real.sqrt X ≤ (N:ℝ)^(5/6:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by positivity)]
  have h : (d:ℝ)*X ≤ N := by exact_mod_cast hx
  calc
    _ = (d:ℝ)*(d*X) := by ring
    _ ≤ (N:ℝ)^(2/3:ℝ)*N := mul_le_mul (d_small hN hd) h (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add_one (by positivity : (N:ℝ) ≠ 0)]; norm_num

lemma log_compare {N d L : ℕ} (hn : 1000000 ≤ Real.log N) (hd : 1 ≤ d) (hl : 2 ≤ L)
    (hs : d^3 ≤ N^2) (hx : N ≤ 8*d*L) (hp : 1 ≤ N) :
    Real.log N - Real.log d ≤ (10001/10000)*Real.log L := by
  have hn' : (0:ℝ) < N := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have hl' : (0:ℝ) < L := by positivity
  have hu := Real.log_le_log hn' (show (N:ℝ) ≤ 8*d*L by exact_mod_cast hx)
  rw [Real.log_mul (by positivity) hl'.ne',Real.log_mul (by norm_num) hd'.ne'] at hu
  have hv := Real.log_le_log (by positivity : (0:ℝ) < (d:ℝ)^3)
    (show (d:ℝ)^3 ≤ (N:ℝ)^2 by exact_mod_cast hs)
  rw [Real.log_pow,Real.log_pow] at hv
  norm_num at hv
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
end OriginSieve
