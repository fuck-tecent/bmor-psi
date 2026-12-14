import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputSieve
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingTuples
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SieveScale
import Conjectures.Goldbach.KcOmegaNestedSieveBound.FiniteFactors

namespace KcNestedSieve

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology

noncomputable section

def inputSifted (b : ℤ) (d X : ℕ) : ℝ :=
  ∑ v ∈ (Icc 1 X).filter (rough (zUpper (X : ℝ))), inputWeight b d v

def inputSwitch (b : ℤ) (d X : ℕ) : ℝ :=
  ∑ v ∈ (Icc 1 X).filter (rough (zLower (X : ℝ))),
    inputWeight b d v * (((bandFactors (X : ℝ) v).card - 2 : ℕ) : ℝ)

lemma rough_upper_iff {X : ℝ} {n : ℕ} (h : zLower X ≤ zUpper X) :
    rough (zUpper X) n ↔ rough (zLower X) n ∧ (bandFactors X n).card = 0 := by
  constructor
  · intro hz
    refine ⟨fun p hp => h.trans (hz p hp), card_eq_zero.mpr ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpd, hband⟩ := mem_inter.mp hp
    exact not_lt_of_ge (hz p hpd) (mem_band_prime hband).2.2
  · rintro ⟨hl, hcard⟩ p hp
    by_contra! hu
    have hband : p ∈ band X := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu.le)),
        Nat.prime_of_mem_primeFactors hp, hl p hp, hu⟩
    exact notMem_empty p (card_eq_zero.mp hcard ▸ mem_inter.mpr ⟨hp, hband⟩)

lemma input_chen_bound (b : ℤ) (d X : ℕ) (h : zLower (X : ℝ) ≤ zUpper (X : ℝ)) :
    inputSifted b d X ≤ inputUpper b d X - inputLower b d X / 2 + inputSwitch b d X / 2 := by
  have hn (v : ℕ) :
      2 * (if rough (zUpper (X : ℝ)) v then inputWeight b d v else 0) +
        (if rough (zLower (X : ℝ)) v then
          inputWeight b d v * ((bandFactors (X : ℝ) v).card : ℝ) else 0) ≤
      2 * (if rough (zLower (X : ℝ)) v then inputWeight b d v else 0) +
        (if rough (zLower (X : ℝ)) v then
          inputWeight b d v * (((bandFactors (X : ℝ) v).card - 2 : ℕ) : ℝ) else 0) := by
    let k := (bandFactors (X : ℝ) v).card
    rw [rough_upper_iff h]
    by_cases hv : rough (zLower (X : ℝ)) v
    · have hc : ((if k = 0 then 2 else 0) : ℝ) + (k : ℝ) ≤ 2 + ((k - 2 : ℕ) : ℝ) := by
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ite_false, zero_add]
          have he := chen_count_exact k
          rw [if_neg hk, zero_add] at he
          exact_mod_cast he
      have hm := mul_le_mul_of_nonneg_left hc (inputWeight_nonneg b d v)
      simp only [hv, true_and, if_true]
      change 2 * (if k = 0 then inputWeight b d v else 0) + inputWeight b d v * (k : ℝ) ≤
        2 * inputWeight b d v + inputWeight b d v * (((k - 2 : ℕ) : ℝ))
      by_cases hk : k = 0 <;> simp only [hk, if_true, if_false] at hm ⊢ <;> linarith only [hm]
    · simp only [hv, false_and, if_false, mul_zero, add_zero, le_refl]
  have hs := sum_le_sum (s := Icc 1 X) (fun v _ => hn v)
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_filter] at hs
  change 2 * inputSifted b d X + inputLower b d X ≤
    2 * inputUpper b d X + inputSwitch b d X at hs
  linarith only [hs]

def largePairExponent : ℝ := 1 - 1 / 40000

lemma pairCount_from_sifted (b : ℤ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d →
      pairCount b 1 d (X : ℝ) ≤ (X : ℝ) ^ largePairExponent +
        inputSifted b d X / ((1 - 1 / 20000) * Real.log (X : ℝ)) := by
  have hcut : Tendsto (fun X : ℕ => (X : ℝ) ^ largePairExponent) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [largePairExponent])).comp tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcut.eventually_ge_atTop (2 * (b.natAbs : ℝ)),
    hLog.eventually_ge_atTop (40000 * Real.log 2), eventually_ge_atTop (2 : ℕ)] with X hcut hLog hX
  simp only [Function.comp_apply] at hLog
  intro d hd
  let L := Real.log (X : ℝ)
  let κ : ℝ := (1 - 1 / 20000) * L
  let C := (X : ℝ) ^ largePairExponent
  have hX₀ : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hL := Real.log_pos hX₀
  have hκ : 0 < κ := by unfold κ; exact mul_pos (by norm_num) hL
  have hz : zUpper (X : ℝ) ≤ C := by
    rw [zUpper_eq (Nat.cast_nonneg X)]
    exact Real.rpow_le_rpow_of_exponent_le hX₀.le (by norm_num [theta, largePairExponent])
  let P := (range (X + 1)).filter fun q : ℕ => q.Prime ∧ (shiftedInput b d q).Prime
  let small := P.filter fun q : ℕ => (q : ℝ) < C
  let large := P.filter fun q : ℕ => ¬ (q : ℝ) < C
  have hcount : pairCount b 1 d (X : ℝ) = (small.card : ℝ) + (large.card : ℝ) := by
    have h := card_filter_add_card_filter_not (s := P) (fun q : ℕ => (q : ℝ) < C)
    rw [← Nat.cast_add, h]
    simp only [pairCount, Nat.floor_natCast, one_mul, P, shiftedInput] <;> rfl
  have hsmall : (small.card : ℝ) ≤ C := by
    have hsub : small ⊆ Icc 1 ⌊C⌋₊ := fun q hq => mem_Icc.mpr
      ⟨(mem_filter.mp (mem_filter.mp hq).1).2.1.one_le,
        Nat.le_floor (mem_filter.mp hq).2.le⟩
    have hcard := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by unfold C; positivity))
  have hmem (q : ℕ) (hq : q ∈ large) :
      q ∈ (Icc 1 X).filter (rough (zUpper (X : ℝ))) ∧
        κ ≤ inputWeight b d q := by
    obtain ⟨hqP, hqC⟩ := mem_filter.mp hq
    obtain ⟨hqX, hqp, hbp⟩ := mem_filter.mp hqP
    have hq₀ : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.one_le, by have := mem_range.mp hqX; omega⟩, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      rw [(Nat.prime_dvd_prime_iff_eq hpr hqp).mp hpd]
      exact hz.trans (le_of_not_gt hqC)
    have hshift : 0 ≤ b + (d : ℤ) * (q : ℤ) := (shift_pos_of_prime hbp).le
    have hcast : (shiftedInput b d q : ℝ) = (b : ℝ) + (d : ℝ) * (q : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hshift)
    have hb : -(b.natAbs : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (show -(b.natAbs : ℤ) ≤ b by rcases Int.natAbs_eq b with h | h <;> omega)
    have hdq : (q : ℝ) ≤ (d : ℝ) * (q : ℝ) :=
      le_mul_of_one_le_left hq₀.le (by exact_mod_cast hd)
    have hhalf : (q : ℝ) / 2 ≤ (shiftedInput b d q : ℝ) := by
      have hn := le_of_not_gt hqC
      rw [hcast]
      linarith only [hcut, hb, hdq, hn]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ) / 2) hhalf
    rw [Real.log_div hq₀.ne' (by norm_num)] at hlog
    have hC := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) largePairExponent) (le_of_not_gt hqC)
    change Real.log ((X : ℝ) ^ largePairExponent) ≤ Real.log (q : ℝ) at hC
    rw [Real.log_rpow (by linarith : 0 < (X : ℝ))] at hC
    rw [inputWeight, vonMangoldt_apply_prime hbp]
    unfold κ L largePairExponent at *
    linarith only [hLog, hlog, hC]
  have hlarge : (large.card : ℝ) ≤ inputSifted b d X / κ := by
    apply (le_div_iff₀ hκ).mpr
    calc
      _ = ∑ _q ∈ large, κ := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ large, inputWeight b d q := sum_le_sum fun q hq => (hmem q hq).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun q hq => (hmem q hq).1)
        (fun q _ _ => inputWeight_nonneg b d q)
  rw [hcount]
  exact add_le_add hsmall hlarge

end
end KcNestedSieve
