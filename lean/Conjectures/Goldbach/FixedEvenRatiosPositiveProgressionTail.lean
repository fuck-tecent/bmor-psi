import Mathlib
open Finset

namespace PosTail
noncomputable section

def p (n : ℕ) : ℝ := 1 / (n:ℝ) ^ (1.002 : ℝ)
def w (n : ℕ) : ℝ := Real.log n / (n:ℝ) ^ (1.005 : ℝ)
def Q := ∑' n, p n

lemma sp : Summable p := Real.summable_one_div_nat_rpow.mpr (by norm_num)
lemma pp (n : ℕ) : 0 ≤ p n := by unfold p; positivity
lemma wp (n : ℕ) : 0 ≤ w n := by
  by_cases hn : n = 0
  · simp [w,hn]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)

lemma wb {m : ℕ} (hm : 0 < m) : w m ≤ 400 * p m := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := Real.log_le_rpow_div h.le (by norm_num : (0:ℝ)<0.003)
  unfold w p
  rw [show (1.005 : ℝ) = 0.003 + 1.002 by norm_num, Real.rpow_add h]
  field_simp
  apply ht.trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.003)]
  have hh := Real.rpow_pos_of_pos h (0.003:ℝ)
  norm_num at hh ⊢
  linarith

lemma wb' {d j m : ℕ} (hd : 0 < d) (hm : 0 < m) (hb : (j+1)*d ≤ 2*m) :
    w m ≤ 1600 * p (j+1) / d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hj : 0 < ((↑(j+1:ℕ)):ℝ) := by positivity
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (↑(j+1:ℕ):ℝ)*d)
    (by exact_mod_cast hb : (↑(j+1:ℕ):ℝ)*d ≤ 2*m) (by norm_num : (0:ℝ) ≤ 1.002)
  rw [Real.mul_rpow hj.le (by positivity), Real.mul_rpow (by norm_num) hm'.le] at h
  have h1 : (d:ℝ) ≤ (d:ℝ)^(1.002:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : (1:ℝ) ≤ 1.002)
  have h2 : (2:ℝ)^(1.002:ℝ) ≤ 4 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1.002:ℝ) ≤ 2) using 1
    norm_num
  have hc := (mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hj (1.002:ℝ)).le).trans
    (h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hm' _).le))
  apply (wb hm).trans
  unfold p
  have hd0 : 0 < (d:ℝ) := by positivity
  field_simp
  linarith

lemma conv (d j : ℕ) (hd : 1 ≤ d) :
    (∑ m ∈ Ico 1 ((j+1)*d), w m * w ((j+1)*d-m)) ≤
      1280000*Q / d * p (j+1) := by
  let r := (j+1)*d
  let S := Ico 1 r
  have hq : (∑ m ∈ S, p m) ≤ Q := sp.sum_le_tsum S (fun i _ => pp i)
  have hq' : (∑ m ∈ S, p (r-m)) = ∑ m ∈ S, p m := by
    apply sum_nbij' (fun m => r-m) (fun m => r-m)
    all_goals intro m h; simp [S] at h ⊢ <;> omega
  have hqp : 0 ≤ Q := tsum_nonneg pp
  calc
    _ ≤ ∑ m ∈ S, (p m + p (r-m)) * (640000*p (j+1)/d) := by
      refine sum_le_sum fun m hm => ?_
      change w m * w (r-m) ≤ _
      have h₁ := (mem_Ico.mp hm).1
      have h₂ : m < r := (mem_Ico.mp hm).2
      rcases le_total r (2*m) with h|h
      · apply (mul_le_mul (wb' hd h₁ h) (wb (by omega : 0 < r-m))
          (wp _) (by have := pp (j+1); positivity)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (pp m))
          (by have := pp (j+1); positivity : 0 ≤ 640000*p (j+1)/d))
        exact le_of_eq (by ring)
      · apply (mul_le_mul (wb h₁) (wb' hd (by omega : 0 < r-m)
          (by change r ≤ 2*(r-m); omega)) (wp _) (by have := pp m; positivity)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pp (r-m)))
          (by have := pp (j+1); positivity : 0 ≤ 640000*p (j+1)/d))
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, hq']
      apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hq hq)
        (by have := pp (j+1); positivity : 0 ≤ 640000*p (j+1)/d))
      exact le_of_eq (by ring)

end
end PosTail
open PosTail

theorem Conjectures.Goldbach.FixedEvenRatiosPositiveProgressionTail : (by
  classical
  exact ∃ K : ℝ, 0 < K ∧
    let w := fun n : ℕ => Real.log n / Real.rpow n 1.005
    let row := fun (d j : ℕ) =>
      ∑ m ∈ Finset.Ico 1 ((j+1)*d), w m * w ((j+1)*d-m)
    let P := fun d => (Nat.totient d : ℝ) * ∑' j, row d j
    (∀ d : ℕ, 1 ≤ d → Summable (row d) ∧ P d ≤ K) ∧
    (∀ (N : ℕ) (τ C : ℝ) (A : ℂ) (S : Finset (ℕ × ℕ)),
      8 ≤ N → 0 ≤ C → (∀ b ∈ S, 0 < b.2 ∧ b.2 ∣ b.1 ∧ b.1 ∣ N) →
      let L := Real.log N
      L/2 ≤ τ → τ ≤ L^2 →
      ‖A‖ ≤ C / N * Real.exp (2*τ/L) * Real.rpow ((N : ℝ) * Real.exp (-τ)) 1.01 *
        (∑ b ∈ S, P b.2) →
      ‖A‖ ≤ C * K * Real.exp 1 * S.card * Real.rpow N (-0.495))) := by
  let K := 1280000*Q*Q + 1
  have hq : 0 ≤ Q := tsum_nonneg pp
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro u row P
  have hb (d : ℕ) (hd : 1 ≤ d) : Summable (row d) ∧ P d ≤ K := by
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    have hs : Summable (fun i => p (i+1)) := (summable_nat_add_iff 1).mpr sp
    have hf := hs.mul_left (1280000*Q/d)
    have hl (j : ℕ) : 0 ≤ row d j := sum_nonneg fun m _ => mul_nonneg (wp _) (wp _)
    have h (j : ℕ) : row d j ≤ 1280000*Q/d*p (j+1) := conv d j hd
    have ht := Summable.of_nonneg_of_le hl h hf
    refine ⟨ht,?_⟩
    have hsum := ht.tsum_le_tsum h hf
    rw [tsum_mul_left] at hsum
    have hh : (∑' i, p (i+1)) ≤ Q := hs.tsum_le_tsum_of_inj
      (fun i => i+1) (by intro a b h; exact Nat.add_right_cancel h) (fun i _ => pp i) (fun i => le_rfl) sp
    have hd' : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    unfold P
    apply le_trans (mul_le_mul hd' (hsum.trans (mul_le_mul_of_nonneg_left hh
      (by positivity))) (tsum_nonneg hl) hp.le)
    unfold K
    field_simp
    nlinarith
  refine ⟨hb,?_⟩
  intro N τ C A S hN hC hS L hτ _ hA
  have hN' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn : (0:ℝ) < N := by linarith
  have hl : 2 ≤ L := by
    have hl' : Real.log 8 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at hl'
    norm_num at hl'
    linarith [Real.log_two_gt_d9]
  have he : Real.exp (2*τ/L)*Real.rpow ((N:ℝ)*Real.exp (-τ)) 1.01 ≤
      N * Real.exp 1 * Real.rpow N (-0.495) := by
    change Real.exp (2*τ/L) * ((N:ℝ)*Real.exp (-τ))^(1.01:ℝ) ≤
      N * Real.exp 1 * (N:ℝ)^(-0.495:ℝ)
    rw [Real.rpow_def_of_pos (by positivity : 0 < (N:ℝ)*Real.exp (-τ)),
      Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp,Real.rpow_def_of_pos hn,
      ← Real.exp_add]
    conv_rhs => lhs; lhs; rw [← Real.exp_log hn]
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    change 2*τ/L+(L + -τ)*1.01 ≤ L+1+L*(-0.495)
    have hp : 0 < L := by linarith
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 1.01*L-2 by linarith) (show 0 ≤ τ-L/2 by linarith)]
  have hsum : ∑ b ∈ S, P b.2 ≤ S.card*K := by
    simpa using sum_le_sum (s := S) (fun b h => (hb b.2 (hS b h).1).2)
  apply hA.trans
  rw [mul_assoc (C/N)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C/N)) hsum
    (by apply sum_nonneg; intro i hi; unfold P; apply mul_nonneg (by positivity); apply tsum_nonneg; intro j; exact sum_nonneg fun m _ => mul_nonneg (wp _) (wp _))
    (by have hh : 0 < Real.rpow N (-0.495) := Real.rpow_pos_of_pos hn _; positivity))
  exact le_of_eq (by field_simp)
