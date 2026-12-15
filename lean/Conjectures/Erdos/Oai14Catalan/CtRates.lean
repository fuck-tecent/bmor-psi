import Conjectures.Erdos.Oai14Catalan.CtMasks

/-
SPDX-License-Identifier: Apache-2.0
We use the four-direction bound and its validated base rate from
Conjectures.Erdos.Oai14Beal.CyclicPart01, as ported from
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic
The new estimates concern two complementary quartic fibers.
-/

noncomputable section

namespace CatalanFour

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape

def order (p : ℕ) : ℕ := if p = 5 then 5 else if p = 7 then 7 else 11
def slope (p : ℕ) : ℝ := if p = 5 then 0.567 else if p = 7 then 0.585 else 0.596
def width (g : Bool) (p : ℕ) : ℕ :=
  if p = 5 then (if g then 19 else 15)
  else if p = 7 then (if g then 11 else 9)
  else (if g then 6 else 5)

def limit (g : Bool) (p : ℕ) : ℕ := 2^width g p

private lemma amplify {m J L : ℝ} (lo : 4 ≤ m) (capped : J ≤ 5 / 6 * ((m - 1) / m))
    (pos : 0 ≤ L) (sqr : L ^ 2 * (15/16) ≤ ((m-1)/m)*(2*1-(m-1)/m))
    (cost : J ≤ L * (0.54638 + 16/13) - 16/13) : four.Valid m J := by
  refine ⟨by simpa [minM] using lo, by simpa [cap] using capped, ?_⟩
  have hh : L * √(15/16) ≤ √(((m-1)/m)*(2*1-(m-1)/m)) := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15/16)]
  have bound (b : Bool) :
      L * (four.unitGain 4 b + 16/13) ≤ four.unitGain m b + 16/13 := by
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ exp (-(four.s.weightLog b) / 2) * √(21/8) by positivity)
    simp only [unitGain, score, Fiber.q]
    rw [show ((4:ℝ)-1)/4*(2*1-(4-1)/4)=15/16 by norm_num]
    linear_combination (16/13) * hh'
  have h := mul_le_mul_of_nonneg_left valid_four.tame pos
  linarith only [h, cost, bound true, bound four.same]

lemma valid (p : ℕ) : four.Valid (order p : ℝ) (slope p) := by
  unfold order slope
  split
  · norm_num
    apply amplify (L := 101192/100000) <;> norm_num
  split
  · norm_num
    apply amplify (L := 10222/10000) <;> norm_num
  · norm_num
    apply amplify (L := 102851/100000) <;> norm_num

lemma range {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) : 5 ≤ order p ∧ order p ≤ p := by
  unfold order
  split
  · omega
  split
  · omega
  by_cases h : 11 ≤ p
  · omega
  have tab : ∀ i : Fin 11, 5 ≤ i.val → i.val.Prime → i.val=5 ∨ i.val=7 := by decide +kernel
  have pt : p=5 ∨ p=7 := tab ⟨p,by omega⟩ lo hp
  omega

lemma exp_two : four.expense 2 ≤ 2.020 + log 2 := by
  have base := expense_four
  unfold expense at *
  rw [Nat.cast_ofNat, log_mul (by rw [d_four];norm_num) (by norm_num)] 
  rw [Nat.cast_one,mul_one] at base
  have lg : 0 ≤ log 2 := by positivity
  rcases max_choice (0:ℝ) (log four.d + log 2 + budget four.q) with h|h <;>
    rw [h] <;> linarith [le_max_right (0:ℝ) (log four.d + budget four.q),
      le_max_left (0:ℝ) (log four.d + budget four.q)]

private lemma small_arch : log (√2 + 1) ≤ 0.9 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  have h := Real.add_one_le_exp (0.9/32)
  calc
    √2 + 1 ≤ 1.415 + 1 := by
      gcongr
      exact Real.sqrt_le_iff.mpr (by norm_num)
    _ ≤ (0.9/32 + 1)^32 := by norm_num
    _ ≤ exp (0.9/32)^32 := by gcongr
    _ = exp 0.9 := by rw [← Real.exp_nat_mul];norm_num

lemma arch {T : ℝ} {u v : ℂ} (t : 0 < T) (a : ‖u‖≤2*T) (b : ‖v‖≤ T) (n : v≠0) :
    four.arch u v ≤ max 9 (log T / 2 + 0.9) := by
  apply le_trans _ (le_max_right ..)
  rw [Fiber.arch,show 2/four.d = 1/2 by rw [d_four];norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have vn := norm_pos_iff.mpr n
  calc
    log (√‖u‖ + √‖v‖) ≤ log (√(2*T)+√T) := by gcongr
    _ = log T / 2 + log (√2+1) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2), ← add_one_mul,mul_comm,
        Real.log_mul (by positivity) (by positivity),Real.log_sqrt t.le]
    _ ≤ log T / 2 + 0.9 := by linarith [small_arch]

def toll (g : Bool) : ℝ := if g then 1 else 3/4

def estimate (g : Bool) (p : ℕ) (H : ℝ) : Prop :=
  slope p * H - toll g * log 2 ≤
    max 9 (H/2+0.9) + four.expense (if g then 2 else 1)

private lemma rate {p : ℕ} {H : ℝ} {g : Bool}
    (hp : p.Prime) (lo : 5 ≤ p) (e : estimate g p H) :
    H < (order p : ℝ)*width g p * log 2 := by
  have lg0 : 0.693 < log 2 := by linarith only [Real.log_two_gt_d9]
  have lg1 : log 2 < 0.694 := by linarith only [Real.log_two_lt_d9]
  unfold estimate slope toll at e
  unfold order width
  by_cases f : p=5
  · cases g <;> simp only [f,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at e ⊢
    all_goals rcases max_choice (9:ℝ) (H/2+0.9) with h|h <;> rw [h] at e <;>
      linarith only [e,lg0,lg1,expense_four,exp_two]
  by_cases s : p=7
  · cases g <;> simp only [f,s,show (7:ℕ)≠5 by decide,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at e ⊢
    all_goals rcases max_choice (9:ℝ) (H/2+0.9) with h|h <;> rw [h] at e <;>
      linarith only [e,lg0,lg1,expense_four,exp_two]
  cases g <;> simp only [f,s,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at e ⊢
  all_goals rcases max_choice (9:ℝ) (H/2+0.9) with h|h <;> rw [h] at e <;>
    linarith only [e,lg0,lg1,expense_four,exp_two]

lemma finite_size {p n : ℕ} {H : ℝ} {g : Bool}
    (hp : p.Prime) (lo : 5 ≤ p) (e : estimate g p H)
    (np : 0 < n) (nh : (p:ℝ)*log n ≤ H) : n < limit g p := by
  have he := rate hp lo e
  have le : (order p : ℝ) ≤ p := by exact_mod_cast (range hp lo).2
  have nn : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hi : H < (p:ℝ)*width g p * log 2 := he.trans_le (by gcongr)
  by_contra! bad
  unfold limit at bad
  have hl := Real.log_le_log (show (0:ℝ)<2^width g p by positivity)
    (show (2:ℝ)^width g p ≤ n by exact_mod_cast bad)
  rw [Real.log_pow] at hl
  rw [mul_assoc] at hi
  exact hi.not_ge ((mul_le_mul_of_nonneg_left hl nn.le).trans nh)

lemma finite_exp {p : ℕ} {H : ℝ} {g : Bool}
    (hp : p.Prime) (lo : 5 ≤ p) (e : estimate g p H)
    (ph : (p:ℝ)*log 2 ≤ H) : p<65 := by
  by_contra! big
  have b : (65:ℝ) ≤ p := by exact_mod_cast big
  have lg0 : 0.693 < log 2 := by linarith only [Real.log_two_gt_d9]
  have lg1 : log 2 < 0.694 := by linarith only [Real.log_two_lt_d9]
  have lower := mul_le_mul_of_nonneg_right b (by linarith only [lg0] : 0 ≤ log 2)
  unfold estimate slope toll at e
  cases g <;> simp only [show p≠5 by omega,show p≠7 by omega,ite_true,Bool.false_eq_true,ite_false] at e
  all_goals rcases max_choice (9:ℝ) (H/2+0.9) with h|h <;> rw [h] at e <;>
    linarith only [e,ph,lower,lg0,lg1,expense_four,exp_two]

end CatalanFour
end
