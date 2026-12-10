import Mathlib

open Finset
namespace WangRamanujanTail

private theorem reciprocal (A B : ℕ) (ha : 0 < A) :
    ∑ m ∈ Ico A B, 1/(m:ℝ)^2 ≤ 2/(A:ℝ) := by
  by_cases hab : A ≤ B
  · have h : (∑ m ∈ Ico A B, 1/(m:ℝ)^2) ≤ 2/(A:ℝ)-2/(B:ℝ) := by
      induction B, hab using Nat.le_induction with
      | base => simp
      | succ B hab ih =>
        rw [sum_Ico_succ_top hab]
        have hp : (0:ℝ) < B := by exact_mod_cast ha.trans_le hab
        have h1 : (1:ℝ) ≤ B := by exact_mod_cast ha.trans_le hab
        have hstep : 1/(B:ℝ)^2 ≤ 2/(B:ℝ)-2/((B:ℝ)+1) := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact h.trans (sub_le_self _ (by positivity))
  · simp [Finset.Ico_eq_empty_of_le (by omega : B ≤ A),show 0 ≤ 2/(A:ℝ) by positivity]

theorem column (K M r : ℕ) (hK : 0 < K) (hr : 0 < r) :
    ∑ q ∈ (Ioc K M).filter (fun q => r ∣ q), (r:ℝ)/(q:ℝ)^2 ≤ 2/(K:ℝ) := by
  let S := Ico (K/r+1) (M/r+1)
  have hs : (Ioc K M).filter (fun q => r ∣ q) = S.image (fun m => m*r) := by
    ext q
    constructor
    · intro h
      obtain ⟨hi, hd⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨q/r,mem_Ico.mpr ⟨?_,?_⟩, Nat.div_mul_cancel hd⟩
      · exact (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.div_mul_cancel hd] using (mem_Ioc.mp hi).1)
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp hi).2)
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hl,hu⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hr).mp (by omega),
        (Nat.le_div_iff_mul_le hr).mp (by omega)⟩,dvd_mul_left r m⟩
  rw [hs,sum_image (fun m _ n _ e => Nat.eq_of_mul_eq_mul_right hr e)]
  calc
    _ = (1/(r:ℝ))*∑ m ∈ S, 1/(m:ℝ)^2 := by
      rw [mul_sum]; apply sum_congr rfl; intro m _; push_cast; field_simp
    _ ≤ (1/(r:ℝ))*(2/((K/r+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (reciprocal (K/r+1) (M/r+1) (Nat.succ_pos _)) (by positivity)
    _ ≤ 2/(K:ℝ) := by
      have hden : (K:ℝ) ≤ ((K/r+1:ℕ):ℝ)*r := by
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (K/r))).le
      have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
      have hk' : 0 < (K:ℝ) := by exact_mod_cast hK
      have hA : 0 < ((K/r+1:ℕ):ℝ) := by positivity
      calc
        _ = 2/(((K/r+1:ℕ):ℝ)*r) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hk' hden
end WangRamanujanTail

theorem Conjectures.Goldbach.AlpogeWangZeroModeRamanujanTail : (by
  classical
  exact
    ∀ (f K M : ℕ) (c : ℕ → ℂ), 0 < f → 0 < K →
      (∀ q ∈ Finset.Ioc K M, ‖c q‖ ≤
        ∑ r ∈ (Nat.gcd q f).divisors, (r : ℝ)) →
      (∑ q ∈ Finset.Ioc K M, ‖c q‖ / (q : ℝ)^2) ≤
        2 * (f.divisors.card : ℝ) / (K : ℝ)) := by
  classical
  intro f K M c hf hK hc
  have sets (q : ℕ) : (q.gcd f).divisors = f.divisors.filter (fun d => d ∣ q) := by
    ext d
    simp only [Nat.mem_divisors,mem_filter,hf.ne',Nat.gcd_ne_zero_right hf.ne',
      ne_eq,not_false_eq_true,and_true]
    exact ⟨fun h => ⟨h.trans (Nat.gcd_dvd_right ..),h.trans (Nat.gcd_dvd_left ..)⟩,
      fun h => Nat.dvd_gcd h.2 h.1⟩
  calc
    _ ≤ ∑ q ∈ Ioc K M, ∑ d ∈ f.divisors, if d ∣ q then (d:ℝ)/(q:ℝ)^2 else 0 := by
      apply sum_le_sum
      intro q hq
      have hp := div_le_div_of_nonneg_right (hc q hq) (sq_nonneg (q:ℝ))
      rw [← sum_filter]
      simpa only [sets,sum_div] using hp
    _ = ∑ d ∈ f.divisors, ∑ q ∈ Ioc K M, if d ∣ q then (d:ℝ)/(q:ℝ)^2 else 0 := sum_comm
    _ ≤ ∑ _d ∈ f.divisors, 2/(K:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [←sum_filter]
      exact WangRamanujanTail.column K M d hK (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp; ring
