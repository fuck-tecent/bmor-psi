import Conjectures.Goldbach.Ogp01Maass.SieveAverage

open Finset Filter
noncomputable section
namespace MaassReduction.Sift

def base (p : ℕ) : ℝ := 1/((p:ℝ)-1)

lemma base_bounds (p : ℕ) (hp : p.Prime) :
    0 ≤ base p ∧ base p ≤ 1 ∧ |base p - 1 / (p:ℝ)| ≤ 2 / (p:ℝ)^((1:ℝ)+1) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p - 1 := by linarith
  unfold base
  refine ⟨by positivity,(div_le_one hp1).mpr (by linarith),?_⟩
  rw [show (1:ℝ)+1 = 2 by norm_num, Real.rpow_two,abs_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hp1 (by linarith)))]
  field_simp
  linarith

lemma rho_bounds (n p : ℕ) (hp : p.Prime) :
    0 ≤ rho n p ∧ rho n p ≤ 1 := by
  by_cases h : p ∣ n
  · simp [rho,h]
  · rw [rho,ite_eq_right h]
    exact ⟨(base_bounds _ hp).1,(base_bounds _ hp).2.1⟩

lemma omit_factors {X : ℝ} (hx : 2 ≤ X) (hy : 1 ≤ Real.log (Real.log X))
    {P : Finset ℕ} (hs : P ⊆ pool X) (n : ℕ) (hn : n ∈ Icc 1 ⌊2*X⌋₊) :
    P.sum base - 8 ≤ P.sum (rho n) := by
  have hb : 0 < Real.log X := Real.log_pos (by linarith)
  have hw : Real.log X ≤ floorW X := by
    unfold floorW
    exact (Real.exp_log hb).symm.le.trans (Real.exp_le_exp.mpr (by nlinarith))
  let S := P.filter (· ∣ n)
  have hpos : 0 < n := (mem_Icc.mp hn).1
  have hc : S.card ≤ Nat.log 2 n :=
    tags_bound (fun _ hi => (pool_mem (hs hi)).1) (Subset.refl _) (mem_Icc.mpr ⟨hpos,le_rfl⟩)
  have hpow : (2:ℝ)^S.card ≤ X^2 := by
    refine le_trans ?_ (show (n:ℝ) ≤ X^2 by
      have he : (n:ℝ) ≤ 2*X := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
      nlinarith)
    exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hc).trans
      (Nat.pow_log_le_self 2 hpos.ne')
  have ht := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at ht
  have hm : S.sum base ≤ 8 := by
    refine (sum_le_card_nsmul _ _ (2/Real.log X) ?_).trans ?_
    · intro p hp
      have hh := pool_mem (hs (mem_filter.mp hp).1)
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hh.1.two_le
      exact (div_le_div_iff₀ (by linarith : (0:ℝ) < p-1) hb).mpr (by linarith [hh.2.1])
    · rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hb]
      nlinarith only [ht,Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) S.card]
  have heq : P.sum (rho n) = (P \ S).sum base := by
    rw [show P \ S = P.filter (fun p => ¬p ∣ n) by ext p; simp [S]; tauto]
    rw [sum_filter]
    exact sum_congr rfl fun p _ => by simp [rho,base]
  rw [heq,sum_sdiff_eq_sub (show S ⊆ P from filter_subset _ _)]
  exact sub_le_sub_left hm _

theorem density {N : ℕ} (hN : 0 < N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
    ∀ n ∈ Icc 1 ⌊2*X⌋₊,
      (1 - ε/2) * Real.log (Real.log X) ≤ (sievePrimes N X h).sum (rho n) ∧
      (sievePrimes N X h).sum (rho n) ≤ 2 * Real.log (Real.log X) := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (8/(ε/4)),sieve_density hN (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) < 2) (show 0 < ε/4 by positivity)
      (ρ := base) (fun p hp _ => base_bounds p hp)] with X hx hy hs hd h hh hhX n hn
  change 8/(ε/4) ≤ Real.log (Real.log X) at hs
  rw [div_le_iff₀ (by positivity)] at hs
  obtain ⟨hl,hu⟩ := hd h hh hhX
  constructor
  · refine le_trans ?_ (omit_factors (P := sievePrimes N X h) hx hy (filter_subset _ _) n hn)
    linarith only [hs,hl]
  · refine le_trans (sum_le_sum fun p hp => ?_) hu
    unfold rho
    split
    · exact (base_bounds p (pool_mem (mem_filter.mp hp).1).1).1
    · exact le_rfl

end MaassReduction.Sift
end
