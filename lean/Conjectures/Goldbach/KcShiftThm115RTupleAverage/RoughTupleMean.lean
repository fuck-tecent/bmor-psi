import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallSieveAverage

open Finset Filter

namespace KcShiftTuple

/-- Second equality of Lemma 15.2. The normalized small-sieve mean is within
O((log L)^r / L^κ) of the full singular series uniformly in the tuple. -/
theorem rough_mean_series (r : ℕ) {N : ℤ} (hN : N ≠ 0) (c b κ : ℝ) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ a : Fin r → ℕ, Function.Injective a → (∀ i, (a i).Coprime N.natAbs) →
      (∀ i, 0 < a i ∧ a i ≤ ⌈c*(Real.log Q)^b⌉₊) →
      let L := Real.log Q
      |roughTupleMean N a Q (L^κ) - ∏' p, tupleFactor N a p| ≤ C / L^κ * (Real.log L)^r := by
  obtain ⟨A,hA,hBr⟩ := rough_mean_prefix r hκ hκ
  obtain ⟨B,hB,hE⟩ := uniform_euler_truncation r hN c b κ hc hb hκ
  obtain ⟨D,hD,hU⟩ := small_normalizer_bound
  let K := (D*κ)^r
  refine ⟨A+B*K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hBr,Real.tendsto_log_atTop.eventually hE,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 2)] with Q hpr he hl hll hw
  intro a hi hcop ha L
  let w := L^κ
  let pref := ∏ p ∈ range (⌊w⌋₊+1), tupleFactor N a p
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hll' : 1 ≤ Real.log L := hll
  change 2 ≤ w at hw
  have hw0 : 0 < w := by linarith
  have ht := he a hi ha
  have hbr := hpr N a hcop
  change |roughTupleMean N a Q w - pref| ≤ A*L^(-κ) at hbr
  have hnorm := hU w hw
  have hzp : smallNormalizer w ≤ D*(κ*Real.log L) := by simpa only [w,Real.log_rpow hL] using hnorm.2
  have hpre : |pref| ≤ K*(Real.log L)^r := (prefix_bound r N a hw).trans
    ((pow_le_pow_left₀ hnorm.1.le hzp r).trans_eq (by dsimp [K]; ring))
  change |(∏' p, tupleFactor N a p)-pref| ≤ B/w*|pref| at ht
  have he' := ht.trans (mul_le_mul_of_nonneg_left hpre (div_nonneg hB.le hw0.le))
  rw [abs_sub_comm] at he'
  have hbr' : |roughTupleMean N a Q w - pref| ≤ A/w*(Real.log L)^r := by
    rw [Real.rpow_neg hL.le] at hbr
    exact hbr.trans ((by dsimp [w]; rw [div_eq_mul_inv] : A*(L^κ)⁻¹ ≤ A/w).trans
      (le_mul_of_one_le_right (div_nonneg hA.le hw0.le) (one_le_pow₀ hll')))
  calc _ ≤ |roughTupleMean N a Q w-pref| + |pref-(∏' p, tupleFactor N a p)| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add hbr' he').trans_eq (by change _ = (A+B*K)/w*(Real.log L)^r; ring)

end KcShiftTuple
