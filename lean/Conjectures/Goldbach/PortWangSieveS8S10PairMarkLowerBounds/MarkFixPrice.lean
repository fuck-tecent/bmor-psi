import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkPrice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkFixPrice,
Goldbach-Proofs. The two prime ranges can have different endpoints. -/

open WangSieve WangS4 Dyadic2k.RI Finset Filter
open Wang2.Pack (Weight)
open BB.Count (Price price_sum)
noncomputable section
namespace PM.Count

private theorem marks_small {a b : ℝ} (ha : 0.09 < a) (hab : a < b) (hb : b ≤ 0.232) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ marks N a b, phiWeight p) ≤ 2 := by
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < b := h₀.trans hab
  have hlog : Real.log (b/a) < 2 :=
    (Real.log_le_sub_one_of_pos (div_pos h₁ h₀)).trans_lt (by
      have := (div_lt_iff₀ h₀).mpr (show b < 3*a by linarith)
      linarith)
  exact (BB.Main.tendsto_marks h₀ hab.le (by linarith)).eventually_le_const hlog

private theorem pairs_small {c : Cell} (hc : c.Valid) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ pairMass c N ∧ pairMass c N ≤ 4 := by
  filter_upwards [marks_small hc.slo hc.sS (by linarith [hc.shi]),
    marks_small (hc.slo.trans_le hc.st) hc.tT hc.thi] with N hl hr
  have hn {a b : ℝ} (p : ℕ) (hp : p ∈ marks N a b) : 0 ≤ phiWeight p := by
    obtain ⟨_,hpr,ho,_⟩ := mem_marks.mp hp
    exact (phiWeight_bounds (hpr.odd_iff.mp ho)).1
  refine ⟨sum_nonneg fun p hp => sum_nonneg fun q hq =>
    mul_nonneg (hn p hp) (hn q (mem_filter.mp hq).1), ?_⟩
  calc
    pairMass c N ≤ ∑ p ∈ c.left N, ∑ q ∈ c.right N, phiWeight p * phiWeight q :=
      sum_le_sum fun p hp => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q hq _ => mul_nonneg (hn p hp) (hn q hq))
    _ = (∑ p ∈ c.left N, phiWeight p) * (∑ q ∈ c.right N, phiWeight q) := by
      rw [sum_mul_sum]
    _ ≤ (2:ℝ)*2 := mul_le_mul hl hr (sum_nonneg fun q hq => hn q hq) (by norm_num)
    _ = 4 := by norm_num

private theorem price_fix_eq {c : Cell} (hc : c.Valid) {k N : ℕ} {η : ℝ} {seed : Weight}
    (hN : 2 ≤ N) (hu : N ≤ 2^k) (hη : η ≤ 1/10^10) (hs : Seed η N seed) :
    Price k (fixFull c η N seed) = oddTotientMass (smallLevel N) seed *
      (pairMass c N * oddTotientMass ⌊(N:ℝ)^(0.085:ℝ)⌋₊ (repair η N)) := by
  have hp : ∀ p ∈ band η 0.025 N, Nat.Prime p ∧ Odd p := fun _ h => band_info h
  have hf : Supported ⌊(N:ℝ)^(0.085:ℝ)⌋₊ (repair η N) :=
    rosser_support hp le_rfl
  have hf' : HasPrimeSupport (band η 0.025 N) (repair η N) := fun _ h =>
    (rosserArithmeticWeight_support _ _ true hp h).2.2.2
  simp only [fixFull,price_sum,pairMass,sum_mul,mul_sum]
  refine sum_congr rfl fun p h => sum_congr rfl fun q hq => ?_
  rw [fixPair,price_factors hc hN hu h (mem_filter.mp hq).1 (mem_filter.mp hq).2
    (by linarith : η ≤ 0.025) (by norm_num) (by norm_num : (0.085:ℝ) ≤ 0.5) hs hf hf']
  ring

private lemma exp_bound {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 3 :=
  (Real.exp_le_exp.mpr hx).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private lemma seed_gap {η e : ℝ} {N : ℕ} {a b : Weight}
    (he : 0 < e) (he' : e ≤ 0.01) (hs : SeedPair η e N a b) :
    oddTotientMass (smallLevel N) b - oddTotientMass (smallLevel N) a ≤
      6 * e * rosserDensityProduct (primeSet η N) := by
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ht
  refine (sub_le_sub hs.massU hs.massL).trans ?_
  rw [← mul_sub, mul_comm (6*e)]
  apply mul_le_mul_of_nonneg_left _ (density_nonneg η N)
  linarith only [ht,mul_le_mul_of_nonneg_left (exp_bound (by linarith : e ≤ 1)) he.le]

private lemma repair_bound :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^(0.085:ℝ)⌋₊ (repair η N) ≤
        rosserDensityProduct (band η 0.025 N) * 3 := by
  have ht := band_upper_mass (by norm_num : (0:ℝ) < 0.025)
    (by norm_num : (0.025:ℝ)*3 < 0.085) (by norm_num : (0:ℝ) < 1)
  filter_upwards [ht] with N h η
  apply (h η).trans
  apply mul_le_mul_of_nonneg_left _ (density_band_nonneg η 0.025 N)
  unfold upperThree
  linarith only [exp_bound (Real.eulerMascheroniConstant_lt_two_thirds.trans_le
    (by norm_num)).le]

theorem price_fix {c : Cell} (hc : c.Valid) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Wang2.Pack.Weight}, η ≤ 1/10^10 → 0 < e → e ≤ 0.01 →
        SeedPair η e N a b →
        Price k (fixFull c η N b) - Price k (fixFull c η N a) ≤
          100 * e * rosserDensityProduct (primeSet 0.025 N) := by
  filter_upwards [eventually_on_block (pairs_small hc),eventually_on_block repair_bound] with
    k hp hr N hN hl hu η e a b hη he he' hs
  have hV := density_nonneg η N
  have hB := density_band_nonneg η 0.025 N
  have hU := mul_nonneg hB (by norm_num : (0:ℝ) ≤ 3)
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hr N hl η) (hp N hl).1).trans
      (mul_le_mul_of_nonneg_right (hp N hl).2 hU)) (sub_nonneg.mpr hs.massLU)
  rw [price_fix_eq hc hN hu hη hs.upper,price_fix_eq hc hN hu hη hs.lower,← sub_mul,
    ← density_split (by omega : 1 ≤ N) (by linarith : η ≤ 0.025)]
  refine h₁.trans ((mul_le_mul_of_nonneg_right (seed_gap he he' hs)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hU)).trans ?_)
  linarith only [mul_nonneg he.le (mul_nonneg hV hB)]

end PM.Count
end
