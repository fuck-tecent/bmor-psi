import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Rational

/- From the OpenAI logarithmic radical estimate to height bounds for the
   two Beal reductions. The four iterations suffice for every q up to 42. -/

namespace Sesame7.Height
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.ValuationEffective

def tower (n t : ℕ) := (fun u : ℕ => 2^u)^[n] t

private lemma dble (n : ℕ) : 2^n + 1 ≤ 2^(n+1) := by
  rw [pow_succ]
  have h : 0 < 2^n := by positivity
  omega

private lemma stretch (t B : ℕ) (h : t * 50 + 3 ≤ B) :
    2 * 2 ^ ((2 ^ ((2 ^ t) ^ 50)) ^ 3) ≤ 2 ^ (2 ^ (2 ^ B)) := by
  have z : 2^(t*50)*3 + 1 ≤ 2^B := calc
    _ ≤ 2^(t*50+3) := by
      rw [pow_add]
      have ht : 0 < 2^(t*50) := by positivity
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  have hz := (dble (2^(t*50)*3)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) z)
  rw [← pow_mul, ← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hz

private lemma cLog (e H C : ℕ) (he : 2*H ≤ e) (hc : 2^e ≤ C) :
    (H : ℝ) ≤ Real.log C := by
  have h : (2 : ℝ)*H ≤ e := by exact_mod_cast he
  have hc' : (2:ℝ)^e ≤ C := by exact_mod_cast hc
  apply le_trans _ (Real.log_le_log (by positivity) hc')
  rw [Real.log_pow]
  have ht : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg e)]

private lemma tower4Log (B C t : ℕ) (h : t * 50 + 3 ≤ B) (hc : tower 4 B ≤ C) :
    ((2 ^ ((2 ^ ((2 ^ t) ^ 50)) ^ 3) : ℕ) : ℝ) ≤ Real.log C :=
  cLog _ _ _ (stretch _ _ h) hc

private lemma threshold (q B C : ℕ) (hq : 3 ≤ q) (hu : q ≤ 42)
    (hb : 500000007 ≤ B) (hc : tower 4 B ≤ C) :
    (heightThreshold (1/(q : ℝ)) : ℝ) ≤ Real.log C := by
  apply tower4Log B C ⌈64000 / (1/(q : ℝ))⌉₊ _ hc
  have h : ⌈64000 / (1/(q : ℝ))⌉₊ ≤ 2688000 := by
    apply Nat.ceil_le.mpr
    have hq' : (q : ℝ) ≤ 42 := by exact_mod_cast hu
    rw [one_div, div_inv_eq_mul]
    norm_num
    linarith
  omega

lemma radical_bound (proof : LogRadicalBound) (q B : ℕ)
    (hq : 3 ≤ q) (hu : q ≤ 42) (hb : 500000007 ≤ B)
    (a b c : ℕ) (ha : 0 < a) (hb' : 0 < b)
    (hs : a + b = c) (hcop : a.Coprime b) (hi : tower 4 B ≤ c) :
    c^(q-1) < (∏ p ∈ (a*b*c).primeFactors, p)^q := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q:ℝ) := by linarith
  have h0 := proof (1/(q:ℝ)) (by positivity)
    (by rw [div_lt_div_iff₀ qp (by norm_num : (0:ℝ)<2)]; linarith)
    a b c ha hb' hs hcop (threshold q B c hq hu hb hi)
  let R := ∏ p ∈ (a*b*c).primeFactors, p
  change (1 - 1/(q:ℝ)) * Real.log c < Real.log R at h0
  have hr : 0 < R := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hp : 0 < c := by omega
  have ht : Real.log ((c:ℝ)^(q-1 : ℕ)) < Real.log ((R:ℝ)^q) := by
    rw [Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    convert mul_lt_mul_of_pos_left h0 qp using 1
    field_simp
  have h' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp ht
  exact_mod_cast h'

lemma tower_le (n a b : ℕ) (le : a ≤ b) : tower n a ≤ tower n b := by
  induction n with
  | zero => exact le
  | succ n ih =>
    unfold tower at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide) ih

private lemma tower_step (n a : ℕ) : tower n a ≤ tower (n+1) a := by
  unfold tower
  rw [Function.iterate_succ_apply']
  exact (Nat.lt_two_pow_self).le

lemma tower_six :
    tower 4 500000007 ≤ tower 6 (10^15*13) :=
  (tower_le 4 _ _ (by decide : 500000007 ≤ 10^15*13)).trans
    ((tower_step 4 _).trans (tower_step 5 _))

end Sesame7.Height
