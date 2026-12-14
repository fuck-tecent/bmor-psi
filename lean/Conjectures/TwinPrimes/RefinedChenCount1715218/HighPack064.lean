import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack062
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack063
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartActualLoss

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate
namespace Chen1715.High.Actual

lemma tau_mul_le (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [← Nat.cast_mul, Nat.divisors_mul]
  exact Nat.cast_le.mpr card_mul_le

def badRow (w : ℝ) (e q m i N : ℕ) :=
  (Ioc N (2*N)).filter (fun j => spoiled w e q m i j)

lemma badRow_le {w : ℝ} {i m e q Q E N : ℕ} (hi : 0 < i) (hm : 0 < m)
    (hQ : 0 < Q) (hE : 0 < E) (hw : 0 < w) (hq : q ∈ outer Q e) (he : e ∈ aux E)
    (hqe : (q:ℝ)*e*w ≤ N) :
    ((badRow w e q m i N).card:ℝ) ≤ tau (m*i) * tau (m*i+2) * (6*N/(Q*E*w)) := by
  have hq' := (Zero.outer_mem hq).1
  have he' := hE.trans_le (Zero.aux_mem he).1
  have hcount : ((badRow w e q m i N).card:ℝ) ≤
      tau (i*(m*i+2)) * (((2*N:ℕ):ℝ)/(((q*e:ℕ):ℝ)*w)+1) := by
    apply rough_row_card (i := i) (by positivity) (by positivity) hw
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2,h⟩
  have ht := (tau_mul_le i (m*i+2)).trans (mul_le_mul_of_nonneg_right
    (tau_mono (Nat.mul_pos hm hi) (dvd_mul_left i m)) (tau_nn _))
  refine hcount.trans (mul_le_mul ht ?_ (by positivity) (mul_nonneg (tau_nn _) (tau_nn _)))
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  have h₁ : (Q:ℝ) ≤ 2*q := by exact_mod_cast (Zero.outer_mem hq).2.2
  have h₂ : (E:ℝ) ≤ e := Nat.cast_le.mpr (Zero.aux_mem he).1
  have h₃ : (Q:ℝ)*E*w ≤ (2*q:ℝ)*e*w := by gcongr
  calc
    _ ≤ 3*(N:ℝ)/(q*e*w) := by
      rw [← le_sub_iff_add_le', ← sub_div, ← sub_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hqe])
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg N)]

lemma row_le {H B Q N E m i e q : ℕ} {w : ℝ} (hi : 0 < i) (hm : 0 < m)
    (hQ : 0 < Q) (hE : 0 < E) (hw : 0 < w) (hq : q ∈ outer Q e) (he : e ∈ aux E)
    (hqe : (q:ℝ)*e*w ≤ N) :
    ∑ j ∈ Ioc N (2*N), losses H B w e q m i j ≤
      if q ∣ m*i+2 then tau (m*i) * tau (m*i+2) * (6*N/(Q*E*w)) *
        (tau (m*i+2)*size H B (m*i))^2 else 0 := by
  by_cases h : q ∣ m*i+2
  · simp only [losses,h,true_and,ite_true,← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (badRow_le hi hm hQ hE hw hq he hqe) (sq_nonneg _)
  · simp [losses,h]

lemma sum_losses_le {H B Q N E m i e : ℕ} {w : ℝ} (hi : 0 < i) (hm : 0 < m)
    (hQ : 0 < Q) (hE : 0 < E) (hw : 0 < w) (he : e ∈ aux E)
    (hqe : ∀ q ∈ outer Q e, (q:ℝ)*e*w ≤ N) :
    ∑ q ∈ outer Q e, ∑ j ∈ Ioc N (2*N), losses H B w e q m i j ≤
      (6*N/(Q*E*w) * log H ^ 8) * (tau (m*i)^9 * tau (m*i+2)^(2*B+4)) := by
  refine (sum_le_sum fun q hq => row_le hi hm hQ hE hw hq he (hqe q hq)).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hd : (((outer Q e).filter (fun q => q ∣ m*i+2)).card:ℝ) ≤ tau (m*i+2) := by
    refine Nat.cast_le.mpr (card_le_card ?_)
    exact fun q h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
  have ht := tau_nn (m*i)
  have hu := tau_nn (m*i+2)
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq ?_
  unfold size
  rw [pow_add, mul_comm 2 B, pow_mul]
  ring

end Chen1715.High.Actual
end

end PartActualLoss

section PartActualCollect

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate
namespace Chen1715.High.Actual

lemma norm_weighted {ι : Type} (I : Finset ι) (g f f' : ι → ℂ)
    (h : ∀ i ∈ I, ‖g i‖ ≤ 1) :
    ‖(∑ i ∈ I, g i * f i) - (∑ i ∈ I, g i * f' i)‖ ≤
      ∑ i ∈ I, ‖f i - f' i‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i hi)

lemma bump_norm (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma two_rows {H B Q N R S e q m K : ℕ} {u w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S B u β)
    (hf : w ≤ log H ^ K) (hb : w ≤ (H:ℝ)^u)
    (hN : 0 < N) (hq : q ∈ outer Q e) (hm : 0 < m) :
    ‖(∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      entry (bulkT R S) β F (fun _ _ _ _ _ => True) e q m i j) -
      ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry (bulkT R S) β F retained e q m i j‖ ≤
    2 * ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses H B w e q m i j := by
  simp only [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => entry_norm hF hβ hf hb hN hq hm hi hj)).trans_eq ?_
  simp only [sum_add_distrib]
  rw [two_mul (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses H B w e q m i j)]
  exact congrArg (fun x => (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses H B w e q m i j) + x) sum_comm

lemma one_modulus {H B Q M N R S E e K : ℕ} {u w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S B u β)
    (hf : w ≤ log H ^ K) (hb : w ≤ (H:ℝ)^u) (hw : 0 < w)
    (hN : 0 < N) (hQ : 0 < Q) (hE : 0 < E) (he : e ∈ aux E)
    (hqe : ∀ q ∈ outer Q e, (q:ℝ)*e*w ≤ N) :
    ‖smooth M Q e (count N (bulkT R S) β F e) (count N (bulkT R S) β F e) -
      weightedPairs N Q (bulkT R S) β F e (pairCount M)‖ ≤
    2 * ((6*N/(Q*E*w) * log H ^ 8) *
      ∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), tau (m*i)^9 * tau (m*i+2)^(2*B+4)) := by
  rw [exact_energy _ _ _ _ _ _ (hE.trans_le (Zero.aux_mem he).1),← kept_energy]
  unfold energy
  refine (norm_weighted _ _ _ _ (fun _ _ => bump_norm _)).trans ?_
  refine (sum_le_sum fun q hq => (norm_weighted _ _ _ _ (fun _ _ => bump_norm _)).trans
    (sum_le_sum fun m hm => two_rows hF hβ hf hb hN hq (mem_Icc.mp hm).1)).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i hi => sum_losses_le (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1)
    (mem_Icc.mp hm).1 hQ hE hw he hqe

end Chen1715.High.Actual
end

end PartActualCollect
