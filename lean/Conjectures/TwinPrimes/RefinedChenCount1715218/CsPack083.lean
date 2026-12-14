import Conjectures.TwinPrimes.RefinedChenCount1715218.CsPack081
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.BdPack054
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack082
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

noncomputable section
open Finset Filter Real TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.High

set_option maxHeartbeats 1000000 in
theorem row_average_sq {H M N E Q : ℕ} (hM : 0 < M) (hE : 0 < E) (hQ : 0 < Q)
    (hlog : 0 < log H) (hcard : (E:ℝ)/4 ≤ ((aux E).card:ℝ)*log H)
    (T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ) :
    ‖(∑ e ∈ aux E, rowColumn M N (sharpMods Q) T α β B F e)/(aux E).card‖^2 ≤
      (8*log H * (∑ q ∈ sharpMods Q, ‖α q‖^2)*(∑ m ∈ longRow M, |B m|^2)) *
        ∑ e ∈ aux E, smoothVariance M N Q T β F e := by
  let C : ℝ := (aux E).card
  let X := ∑ q ∈ sharpMods Q, ‖α q‖^2
  let Y := ∑ m ∈ longRow M, |B m|^2
  let V := ∑ e ∈ aux E, smoothVariance M N Q T β F e
  let f (e : ℕ) := rowColumn M N (sharpMods Q) T α β B F e
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := sum_nonneg fun _ _ => smoothVariance_nonneg _ _ _ _ _ _ _
  have hEr : (0:ℝ) < E := by exact_mod_cast hE
  have hC : 0 < C := by
    by_contra! hn
    have hbad := mul_nonpos_of_nonpos_of_nonneg hn hlog.le
    change (E:ℝ)/4 ≤ C*log H at hcard
    linarith
  have hr : (2*(E:ℝ))/C ≤ 8*log H := by
    apply (div_le_iff₀ hC).mpr
    change (E:ℝ)/4 ≤ C*log H at hcard
    linarith only [hcard]
  have hcs : ‖∑ e ∈ aux E, f e‖^2 ≤ C * ∑ e ∈ aux E, ‖f e‖^2 := by
    simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (norm_sum_mul_sq_le (aux E) (fun _ => (1:ℂ)) f)
  have hsum : (∑ e ∈ aux E, ‖f e‖^2) ≤ 2*(E:ℝ)*X*Y*V := by
    simp only [V,mul_sum]
    refine sum_le_sum fun e he => ?_
    have he' : e ∈ BD.auxModuli E := he
    obtain ⟨he₁,he₂⟩ := BD.auxModuli_mem he'
    have he₂' : (e:ℝ) ≤ 2*(E:ℝ) := by exact_mod_cast he₂
    refine (rowColumn_sq hM hQ (hE.trans_le he₁) T α β B F).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he₂' hX) hY)
      (smoothVariance_nonneg _ _ _ _ _ _ _)
  change ‖(∑ e ∈ aux E, f e)/((aux E).card:ℂ)‖^2 ≤ 8*log H*X*Y*V
  rw [norm_div,div_pow,Complex.norm_natCast]
  change ‖∑ e ∈ aux E, f e‖^2/C^2 ≤ _
  calc
    _ ≤ (C*(2*(E:ℝ)*X*Y*V))/C^2 :=
      div_le_div_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hsum hC.le)) (sq_nonneg _)
    _ = (2*(E:ℝ)/C)*X*Y*V := by field_simp [hC.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hX) hY) hV

private theorem dyadic_moment {H Y r J : ℕ} (hY : 0 < Y) (hYH : Y ≤ H)
    (hlog : 1 ≤ log H) (S : Finset ℕ) (hS : S ⊆ Icc 1 (2*Y)) (f : ℕ → ℝ)
    (hf : ∀ n ∈ S, 0 ≤ f n ∧ f n ≤ log H^r * (n.divisors.card:ℝ)^J) :
    (∑ n ∈ S, f n^2) ≤ 2*(Y:ℝ)*3^(2^(2*J):ℕ) * log H^(2*r+2^(2*J)) := by
  have hY' : (0:ℝ) < Y := by exact_mod_cast hY
  have hlogY := Real.log_le_log hY' (show (Y:ℝ) ≤ H by exact_mod_cast hYH)
  have h₂ : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hb : 1 + log ((2*Y:ℕ):ℝ) ≤ 3*log H := by
    push_cast
    rw [Real.log_mul (by norm_num) hY'.ne']
    linarith
  have hb₀ : 0 ≤ 1 + log ((2*Y:ℕ):ℝ) := by
    have h : (1:ℝ) ≤ ((2*Y:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*Y by omega)
    linarith [Real.log_nonneg h]
  calc
    _ ≤ ∑ n ∈ S, log H^(2*r)*(n.divisors.card:ℝ)^(2*J) := by
      apply sum_le_sum
      intro n hn
      convert pow_le_pow_left₀ (hf n hn).1 (hf n hn).2 2 using 1
      simp only [mul_pow,pow_mul, Nat.mul_comm 2]
    _ ≤ log H^(2*r)*(((2*Y:ℕ):ℝ)*(1+log ((2*Y:ℕ):ℝ))^(2^(2*J))) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
        (divisor_moment (2*J) (by omega))
    _ ≤ log H^(2*r)*(((2*Y:ℕ):ℝ)*(3*log H)^(2^(2*J))) := by gcongr
    _ = _ := by push_cast; rw [mul_pow,pow_add]; ring

set_option maxHeartbeats 1000000 in

 
theorem row_average_saving {H M N E Q J K : ℕ}
    (hM : 0 < M) (hMH : M ≤ H) (hE : 0 < E) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hMN : M*N ≤ H) (hcard : (E:ℝ)/4 ≤ ((aux E).card:ℝ)*log H)
    (hlog : (32:ℝ)*3^(2^(2*J)+2^14:ℕ) ≤ log H)
    (T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (hα : ∀ q ∈ sharpMods Q, ‖α q‖ ≤ (q.divisors.card:ℝ)^J)
    (hB : ∀ m ∈ longRow M, |B m| ≤ (log H*(m.divisors.card:ℝ))^7)
    (hV : (∑ e ∈ aux E, smoothVariance M N Q T β F e) ≤
      (M:ℝ)*N^2/(Q*log H^(2*K+16+2^(2*J)+2^14))) :
    ‖(∑ e ∈ aux E, rowColumn M N (sharpMods Q) T α β B F e)/(aux E).card‖ ≤
      (H:ℝ)/log H^K := by
  let U := 2^(2*J)
  let W := 2^14
  let L := log H
  have hL : 1 ≤ L := by
    have h : (1:ℝ) ≤ (3:ℝ)^(2^(2*J)+2^14:ℕ) := one_le_pow₀ (by norm_num)
    exact (one_le_mul_of_one_le_of_one_le (by norm_num) h).trans hlog
  have hLpos : 0 < L := by linarith
  have haq : (∑ q ∈ sharpMods Q, ‖α q‖^2) ≤ 2*(Q:ℝ)*3^U*L^U := by
    have hai := dyadic_moment (r := 0) hQ hQH hL (sharpMods Q)
      (fun q hq => mem_Icc.mpr ⟨hQ.trans_le (mem_Icc.mp (mem_filter.mp hq).1).1,
        (mem_Icc.mp (mem_filter.mp hq).1).2⟩)
      (fun q => ‖α q‖) (J := J) (fun q hq => ⟨norm_nonneg _, by simpa using hα q hq⟩)
    simpa only [mul_zero,zero_add,U,L] using hai
  have hbm : (∑ m ∈ longRow M, |B m|^2) ≤ 2*(M:ℝ)*3^W*L^(14+W) := by
    exact dyadic_moment (r := 7) (J := 7) hM hMH hL (longRow M)
      (fun m hm => mem_Icc.mpr ⟨Nat.succ_le_of_lt (hM.trans (mem_Ioc.mp (mem_filter.mp hm).1).1),
        (mem_Ioc.mp (mem_filter.mp hm).1).2⟩)
      (fun m => |B m|) (fun m hm => ⟨abs_nonneg _, by simpa only [mul_pow] using hB m hm⟩)
  have hv₀ : 0 ≤ ∑ e ∈ aux E, smoothVariance M N Q T β F e :=
    sum_nonneg fun _ _ => smoothVariance_nonneg _ _ _ _ _ _ _
  change _ ≤ (H:ℝ)/L^K
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity : (0:ℝ) ≤ (H:ℝ)/L^K)
  calc
    _ ≤ (8*L*(∑ q ∈ sharpMods Q, ‖α q‖^2)*(∑ m ∈ longRow M, |B m|^2)) *
        ∑ e ∈ aux E, smoothVariance M N Q T β F e :=
      row_average_sq hM hE hQ hLpos hcard T α β B F
    _ ≤ (8*L*(2*(Q:ℝ)*3^U*L^U)*(2*(M:ℝ)*3^W*L^(14+W))) *
      ((M:ℝ)*N^2/(Q*L^(2*K+16+U+W))) := by
      gcongr
    _ = (32*3^(U+W)) * ((M:ℝ)*N)^2/L^(2*K+1) := by
      simp only [pow_add,pow_mul]
      field_simp [hLpos.ne', show (Q:ℝ) ≠ 0 by exact_mod_cast hQ.ne']
      ring
    _ ≤ L * ((H:ℝ)^2/L^(2*K+1)) := by
      rw [mul_div_assoc]
      apply mul_le_mul
      · exact hlog
      · exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hMN) _) (by positivity)
      · positivity
      · exact hLpos.le
    _ = _ := by
      rw [div_pow, ← pow_mul, Nat.mul_comm K 2, pow_succ L (2*K)]
      field_simp [hLpos.ne']

 
theorem exactColumn_saving {H M N E Q J K : ℕ}
    (hM : 0 < M) (hMH : M ≤ H) (hE : 0 < E) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hMN : M*N ≤ H) (hcard : (E:ℝ)/4 ≤ ((aux E).card:ℝ)*log H)
    (hlog : (32:ℝ)*3^(2^(2*J)+2^14:ℕ) ≤ log H)
    (T : Finset ℕ) (α β : ℕ → ℂ) (B F : ℕ → ℝ)
    (hα : ∀ q ∈ sharpMods Q, ‖α q‖ ≤ (q.divisors.card:ℝ)^J)
    (hB : ∀ m ∈ longRow M, |B m| ≤ (log H*(m.divisors.card:ℝ))^7)
    (hV : (∑ e ∈ aux E, smoothVariance M N Q T β F e) ≤
      (M:ℝ)*N^2/(Q*log H^(2*(K+1)+16+2^(2*J)+2^14)))
    (hErr : ‖exactColumn M N (sharpMods Q) T α β B F -
      averageRow M N E (sharpMods Q) T α β B F‖ ≤ (H:ℝ)/log H^(K+1)) :
    ‖exactColumn M N (sharpMods Q) T α β B F‖ ≤ (H:ℝ)/log H^K := by
  have ha := row_average_saving hM hMH hE hQ hQH hMN hcard hlog T α β B F hα hB hV
  have hL : 2 ≤ log H := by
    have h : (1:ℝ) ≤ (3:ℝ)^(2^(2*J)+2^14:ℕ) := one_le_pow₀ (by norm_num)
    exact (show (2:ℝ) ≤ 32 from by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num) h).trans hlog)
  let C := exactColumn M N (sharpMods Q) T α β B F
  let U := averageRow M N E (sharpMods Q) T α β B F
  have hU : ‖U‖ ≤ (H:ℝ)/log H^(K+1) := ha
  calc
    ‖C‖ = ‖C-U+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖C-U‖+‖U‖ := norm_add_le _ _
    _ ≤ (H:ℝ)/log H^(K+1)+(H:ℝ)/log H^(K+1) := add_le_add hErr hU
    _ = (2:ℝ)/log H*((H:ℝ)/log H^K) := by
      rw [pow_succ]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hL)

end Chen1715.High
end
