import Conjectures.Goldbach.KcOmegaNestedSieveBound.CountReduction
import Conjectures.Goldbach.KcOmegaMertensSums

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

def shortExponent : ℝ := 1 / 1000000

lemma tail_mass (b : ℤ) (r : ℕ) (hb : b ≠ 0) (hr : evenShiftFactor b ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (Y : ℝ) (K : ℕ) (W Wp : ℕ → Finset ℕ), Y ≤ 3 * x →
        (∑ d ∈ (countingRows r K b Y W Wp).filter
          (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ)), rho d / (d : ℝ)) ≤
        ε * harmonicScale b (r - evenShiftFactor b) x := by
  obtain ⟨A, hA, Z, hZ⟩ := KcOMS.main_mertens_sums r 1 (1 / 4) shortExponent 1 (by omega)
    (by norm_num) (by norm_num) (by norm_num [shortExponent]) (by norm_num [shortExponent]) le_rfl
  let m := r - evenShiftFactor b
  let F := (2 : ℝ) ^ evenShiftFactor b * (m.factorial : ℝ)
  let B := A * 2 ^ (m - 1)
  have hF : 0 < F := by unfold F; positivity
  have hB : 0 < B := by unfold B; positivity
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (max 3 (max (Z / 3) (b.natAbs : ℝ))),
    hll.eventually_ge_atTop (max 1 (max (Real.log 2) (B * F / ε)))] with x hx hl
  simp only [Function.comp_apply] at hl
  intro Y K W Wp hY
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxZ : Z ≤ 3 * x := by
    have := (le_max_left (Z / 3) (b.natAbs : ℝ)).trans ((le_max_right _ _).trans hx)
    linarith
  have hxb : (b.natAbs : ℝ) ≤ 3 * x := by
    have := (le_max_right (Z / 3) (b.natAbs : ℝ)).trans ((le_max_right _ _).trans hx)
    linarith
  have hlone : 1 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hl
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3 : Real.log (3 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx3]
  have hll3 : Real.log (Real.log (3 * x)) ≤ 2 * Real.log (Real.log x) := by
    calc
      Real.log (Real.log (3 * x)) ≤ Real.log (2 * Real.log x) :=
        Real.log_le_log (Real.log_pos (by nlinarith)) hlog3
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) hlog.ne']
        have := (le_max_left (Real.log 2) (B * F / ε)).trans ((le_max_right _ _).trans hl)
        linarith
  have hll3nonneg : 0 ≤ Real.log (Real.log (3 * x)) := by
    have ht := Real.log_le_log hlog (Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 3 * x))
    linarith
  have hvr : KcOMS.varpiDef b ≤ r := hr
  have hest := hZ (3 * x) hxZ b hb hxb ∅ ∅ (by simp) (by simp) (empty_subset _)
    (by simpa using Real.log_nonneg (hlone.trans (Real.log_le_log hlog
      (Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 3 * x))))) hvr
    0 le_rfl (by norm_num) (by simpa using Real.log_nonneg (hlone.trans (Real.log_le_log hlog
      (Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 3 * x)))))
  have htail : KcOMS.MrDef r b ((range (⌊3 * x⌋₊ + 1)).filter
      (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ))) ≤
      if m = 0 then 0 else A * Real.log (Real.log (3 * x)) ^ (m - 1) := hest.2.2.2.2
  have hsum :
      (∑ d ∈ (countingRows r K b Y W Wp).filter
        (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ)), rho d / (d : ℝ)) ≤
      KcOMS.MrDef r b ((range (⌊3 * x⌋₊ + 1)).filter
        (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ))) := by
    let g (d : ℕ) : ℝ :=
      if ArithmeticFunction.cardFactors d = r then KcOMS.rfunDef b d / (d : ℝ) else 0
    calc
      _ = ∑ d ∈ (countingRows r K b Y W Wp).filter
          (fun d : ℕ => (3 * x) ^ shortExponent < (d : ℝ)), g d := by
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨_, ⟨_, hc, he⟩, hr', _⟩ := mem_filter.mp (mem_filter.mp hd).1
        have hc' : d.Coprime b.natAbs ∧ Even (b * (d : ℤ)) := ⟨hc, he⟩
        unfold g KcOMS.rfunDef
        rw [if_pos hr', if_pos hc']
        rfl
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨hdrow, hdc⟩ := mem_filter.mp hd
          have hd' := mem_range.mp (mem_filter.mp hdrow).1
          exact mem_filter.mpr ⟨mem_range.mpr (hd'.trans_le
            (Nat.succ_le_succ (Nat.floor_mono hY))), hdc⟩
        · intro d _ _
          unfold g KcOMS.rfunDef
          split_ifs <;> try simp only [zero_div, le_refl]
          exact div_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (KcOMS.rhoFn_ge_one _))
            (Nat.cast_nonneg _)
  refine hsum.trans (htail.trans ?_)
  change (if m = 0 then 0 else A * Real.log (Real.log (3 * x)) ^ (m - 1)) ≤
    ε * harmonicScale b m x
  have hscale : harmonicScale b m x = Real.log (Real.log x) ^ m / F := by
    unfold harmonicScale F
    ring
  rw [hscale]
  by_cases hm : m = 0
  · rw [if_pos hm]
    positivity
  rw [if_neg hm]
  have hpow := pow_le_pow_left₀ hll3nonneg hll3 (m - 1)
  rw [mul_pow] at hpow
  have hA' := mul_le_mul_of_nonneg_left hpow hA.le
  have hlin : B * F ≤ ε * Real.log (Real.log x) := by
    have h := (le_max_right (Real.log 2) (B * F / ε)).trans ((le_max_right _ _).trans hl)
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp h
  calc
    A * Real.log (Real.log (3 * x)) ^ (m - 1) ≤ B * Real.log (Real.log x) ^ (m - 1) :=
      hA'.trans_eq (mul_assoc _ _ _).symm
    _ ≤ ε * (Real.log (Real.log x) ^ m / F) := by
      have hpow' : Real.log (Real.log x) ^ m =
          Real.log (Real.log x) ^ (m - 1) * Real.log (Real.log x) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [← mul_div_assoc, le_div_iff₀ hF, hpow']
      have hl' := mul_le_mul_of_nonneg_right hlin
        (pow_nonneg (show 0 ≤ Real.log (Real.log x) by linarith) (m - 1))
      linarith only [hl']

end
end KcNestedSieve
