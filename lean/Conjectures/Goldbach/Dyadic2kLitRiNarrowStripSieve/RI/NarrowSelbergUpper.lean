import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1

/-! Selberg upper weights for the switched narrow strip at level `T / q`. -/

open Filter
open OAI.Problem337.SelbergOptimal OAI.Problem337.SelbergError
open OAI.Problem337.PrimePairSieve
open Dyadic2k.P3star

namespace Dyadic2k.RI

noncomputable section

def narrowSelbergRadius (T q : ℕ) : ℕ := (T / q).sqrt

private def narrowSelbergSieve (R : ℕ) (hR : 2 ≤ R) : BoundingSieve :=
  shiftedPrimeSieve ∅ (oddPrimorial R) (oddPrimorial_squarefree hR) (oddPrimorial_not_two_dvd hR)

def narrowSelbergUpper (T q d : ℕ) : ℝ :=
  if hR : 2 ≤ narrowSelbergRadius T q then
    BoundingSieve.lambdaSquared (optimalWeight (narrowSelbergSieve _ hR) (narrowSelbergRadius T q)) d
  else 0

private theorem optimalWeight_dvd {s : BoundingSieve} {R a : ℕ}
    (ha : optimalWeight s R a ≠ 0) : a ∣ s.prodPrimes := by
  by_contra h
  exact ha (by simp [optimalWeight, h])

private theorem lambdaSquared_witness {w : ℕ → ℝ} {d : ℕ}
    (hd : BoundingSieve.lambdaSquared w d ≠ 0) :
    ∃ a ∈ d.divisors, ∃ b ∈ d.divisors, d = Nat.lcm a b ∧ w a ≠ 0 ∧ w b ≠ 0 := by
  classical
  by_contra! hh
  apply hd
  unfold BoundingSieve.lambdaSquared
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases he : d = Nat.lcm a b
  · rw [ite_eq_left he]
    by_cases h : w a = 0
    · rw [h, zero_mul]
    · have h' := hh a ha b hb he h
      rw [h', mul_zero]
  · rw [ite_eq_right he]

private theorem narrowSelbergUpper_nonzero {T q d : ℕ} (hd : narrowSelbergUpper T q d ≠ 0) :
    d ≠ 0 ∧ d ∣ oddPrimorial (narrowSelbergRadius T q) ∧ d ≤ T / q := by
  let R := narrowSelbergRadius T q
  have hR : 2 ≤ R := by
    by_contra h
    apply hd
    simp [narrowSelbergUpper, show ¬ 2 ≤ narrowSelbergRadius T q from h]
  let s := narrowSelbergSieve R hR
  have h : BoundingSieve.lambdaSquared (optimalWeight s R) d ≠ 0 := by
    rw [narrowSelbergUpper, dite_eq_left (show 2 ≤ narrowSelbergRadius T q from hR)] at hd
    exact hd
  obtain ⟨a, ha, b, hb, he, hwa, hwb⟩ := lambdaSquared_witness h
  have haR : a ≤ R := by by_contra! hn; exact hwa (optimalWeight_eq_zero_of_lt s hn)
  have hbR : b ≤ R := by by_contra! hn; exact hwb (optimalWeight_eq_zero_of_lt s hn)
  have hprod : 0 < a * b := Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
  refine ⟨(Nat.mem_divisors.mp ha).2, he ▸ Nat.lcm_dvd (optimalWeight_dvd hwa) (optimalWeight_dvd hwb), ?_⟩
  rw [he]
  exact ((Nat.le_of_dvd hprod (Nat.lcm_dvd_mul a b)).trans (Nat.mul_le_mul haR hbR)).trans
    (Nat.sqrt_le _)

theorem narrowSelbergUpper_supported (T q d : ℕ) :
    ¬ (Odd d ∧ d ≤ T / q) → narrowSelbergUpper T q d = 0 := by
  intro h
  by_contra hd
  obtain ⟨_, hdP, hdT⟩ := narrowSelbergUpper_nonzero hd
  have hR : 2 ≤ narrowSelbergRadius T q := by
    by_contra! hn
    simp [narrowSelbergUpper, Nat.not_le_of_lt hn] at hd
  exact h ⟨Nat.not_even_iff_odd.mp (fun he => oddPrimorial_not_two_dvd hR (he.two_dvd.trans hdP)), hdT⟩

theorem narrowSelbergUpper_coprime {T q d : ℕ} (hq : q.Prime)
    (hqR : narrowSelbergRadius T q < q) (hd : narrowSelbergUpper T q d ≠ 0) : q.Coprime d := by
  have hR : 2 ≤ narrowSelbergRadius T q := by
    by_contra! hn
    simp [narrowSelbergUpper, Nat.not_le_of_lt hn] at hd
  exact hq.coprime_iff_not_dvd.mpr (fun hqd => not_le_of_gt hqR
    (oddPrimorial_prime_le hR hq (hqd.trans (narrowSelbergUpper_nonzero hd).2.1)))

private theorem optimalWeight_abs_le_one (s : BoundingSieve) {R d : ℕ} (hR : 1 ≤ R) :
    |optimalWeight s R d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · rw [optimalWeight_formula s R d hd]
    convert abs_normalized_complement_le_one s hR hd using 1
    unfold complementNormalizer
    congr 1
    ring
  · simp [optimalWeight, hd]

theorem narrowSelbergUpper_abs_le (T q d : ℕ) :
    |narrowSelbergUpper T q d| ≤ (d.divisors.card : ℝ) ^ 2 := by
  classical
  by_cases hR : 2 ≤ narrowSelbergRadius T q
  · let R := narrowSelbergRadius T q
    let s := narrowSelbergSieve R hR
    let w := optimalWeight s R
    rw [narrowSelbergUpper, dite_eq_left hR]
    refine (abs_lambdaSquared_le w d).trans ?_
    unfold BoundingSieve.lambdaSquared
    calc
      _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        split_ifs
        · simpa only [one_mul] using mul_le_mul
            (optimalWeight_abs_le_one s (by omega : 1 ≤ R) (d := a))
            (optimalWeight_abs_le_one s (by omega : 1 ≤ R) (d := b)) (abs_nonneg _) zero_le_one
        · norm_num
      _ = _ := by simp [pow_two]
  · simp [narrowSelbergUpper, hR]

theorem narrowSelbergUpper_majorizes {T q z m : ℕ}
    (hR : 2 ≤ narrowSelbergRadius T q) (hz : narrowSelbergRadius T q < z) :
    roughIndicator z m ≤ divisorSum (narrowSelbergUpper T q) m := by
  classical
  by_cases hm : m = 0
  · simp [hm, roughIndicator, divisorSum]
  let R := narrowSelbergRadius T q
  let P := oddPrimorial R
  let s := narrowSelbergSieve R hR
  have hreindex : divisorSum (narrowSelbergUpper T q) m =
      divisorSum (narrowSelbergUpper T q) (Nat.gcd P m) := by
    rw [divisorSum, divisorSum, ← Nat.divisors_filter_dvd_of_dvd hm (Nat.gcd_dvd_right P m), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdP : d ∣ P
    · rw [ite_eq_left (Nat.dvd_gcd hdP (Nat.dvd_of_mem_divisors hd))]
    · have hzero : narrowSelbergUpper T q d = 0 := by
        by_contra h
        exact hdP (narrowSelbergUpper_nonzero h).2.1
      simp [hzero]
  have hrough : roughIndicator z m ≤ (if Nat.gcd P m = 1 then (1 : ℝ) else 0) := by
    unfold roughIndicator
    split_ifs with hr hg
    · rfl
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
      exact False.elim (not_le_of_gt (lt_of_le_of_lt
        (oddPrimorial_prime_le hR hp (hpd.trans (Nat.gcd_dvd_left P m))) hz)
        (hr.2 p hp (hpd.trans (Nat.gcd_dvd_right P m))))
    · norm_num
    · rfl
  refine hrough.trans ?_
  rw [hreindex, divisorSum]
  simp only [narrowSelbergUpper, dite_eq_left hR]
  exact BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s (by omega : 1 ≤ R)) _

theorem narrowSelbergUpper_totient_sum {T q D : ℕ} (hR : 2 ≤ narrowSelbergRadius T q)
    (hTD : T / q ≤ D / q) :
    (∑ d ∈ oddModuli (D / q), (1 / (d.totient : ℝ)) * narrowSelbergUpper T q d) =
      1 / selbergDenominator (narrowSelbergRadius T q) := by
  classical
  let R := narrowSelbergRadius T q
  let P := oddPrimorial R
  let s := narrowSelbergSieve R hR
  let f (d : ℕ) := (1 / (d.totient : ℝ)) * narrowSelbergUpper T q d
  have he : (∑ d ∈ oddModuli (D / q), f d) = ∑ d ∈ P.divisors, f d := by
    rw [← Finset.sum_inter_add_sum_sdiff (s := oddModuli (D / q)) (t := P.divisors),
      ← Finset.sum_inter_add_sum_sdiff (s := P.divisors) (t := oddModuli (D / q)), Finset.inter_comm]
    congr 1
    trans (0 : ℝ)
    · apply Finset.sum_eq_zero
      intro d hd
      simp only [f, mul_eq_zero]
      right
      by_contra! hw
      exact (Finset.mem_sdiff.mp hd).2 (Nat.mem_divisors.mpr
        ⟨(narrowSelbergUpper_nonzero hw).2.1, oddPrimorial_ne_zero hR⟩)
    · symm
      apply Finset.sum_eq_zero
      intro d hd
      simp only [f, mul_eq_zero]
      right
      by_contra! hw
      obtain ⟨hd₀, hdP, hdT⟩ := narrowSelbergUpper_nonzero hw
      have hOdd : Odd d := Nat.not_even_iff_odd.mp (fun he =>
        oddPrimorial_not_two_dvd hR (he.two_dvd.trans hdP))
      exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd₀, hdT.trans hTD⟩, hOdd⟩)
  change (∑ d ∈ oddModuli (D / q), f d) = _
  rw [he]
  have hnormalizer : normalizer s R = selbergDenominator R := by
    rw [selbergDenominator_eq_filter]
    exact shiftedPrimeSieve_oddPrimorial_normalizer ∅ hR
  rw [← hnormalizer, ← mainSum_optimalWeight s (by omega : 1 ≤ R)]
  unfold BoundingSieve.mainSum
  apply Finset.sum_congr rfl
  intro d _
  simp only [f, narrowSelbergUpper, dite_eq_left hR]
  exact mul_comm _ _

private theorem sqrt_floor_eq_floor_sqrt {X : ℝ} (hX : 0 ≤ X) :
    (⌊X⌋₊).sqrt = ⌊Real.sqrt X⌋₊ := by
  let n := ⌊X⌋₊
  let R := n.sqrt
  symm
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg X)).2
  have h₁ : (R : ℝ) ^ 2 ≤ n := by
    have h : R ^ 2 ≤ n := Nat.sqrt_le' n
    exact_mod_cast h
  have h₂ : (n : ℝ) + 1 ≤ ((R : ℝ) + 1) ^ 2 := by
    have h : n + 1 ≤ (R + 1) ^ 2 := Nat.lt_succ_sqrt' n
    exact_mod_cast h
  constructor
  · rw [← Real.sqrt_sq (Nat.cast_nonneg R)]
    exact Real.sqrt_le_sqrt (h₁.trans (Nat.floor_le hX))
  · have hr : 0 ≤ (R : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hr]
    exact Real.sqrt_lt_sqrt hX ((Nat.lt_floor_add_one X).trans_le h₂)

theorem narrowSelbergRadius_lowLevel (k q : ℕ) :
    narrowSelbergRadius (lowLevel k) q =
      ⌊Real.sqrt (((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ) / (q : ℝ))⌋₊ := by
  unfold narrowSelbergRadius lowLevel
  rw [← Nat.floor_div_natCast, sqrt_floor_eq_floor_sqrt (by positivity)]

private theorem log_div_log_natFloor_tendsto :
    Tendsto (fun x : ℝ => Real.log x / Real.log (⌊x⌋₊ : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp tendsto_nat_floor_atTop
  have hup : Tendsto (fun x : ℝ => 1 + Real.log 2 * (Real.log (⌊x⌋₊ : ℝ))⁻¹) atTop (nhds 1) := by
    have hinv : Tendsto (fun x : ℝ => (Real.log (⌊x⌋₊ : ℝ))⁻¹) atTop (nhds 0) :=
      hlog.inv_tendsto_atTop
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.mul hinv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [hlog.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 : ℝ)] with x hxlog hx
    have hz := zero_lt_one.trans_le hxlog
    rw [le_div_iff₀ hz, one_mul]
    exact Real.log_le_log (by
      have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
      exact_mod_cast (by omega : 0 < ⌊x⌋₊)) (Nat.floor_le (zero_le_one.trans hx))
  · filter_upwards [hlog.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 : ℝ)] with x hxlog hx
    have hz := zero_lt_one.trans_le hxlog
    have hn : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hx : (1 : ℝ) ≤ x)
    have hxb : x ≤ 2 * (⌊x⌋₊ : ℝ) := (Nat.lt_floor_add_one x).le.trans (by linarith)
    have hlogb := Real.log_le_log (zero_lt_one.trans_le hx) hxb
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hn).ne'] at hlogb
    calc
      _ ≤ (Real.log 2 + Real.log (⌊x⌋₊ : ℝ)) / Real.log (⌊x⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right hlogb hz.le
      _ = _ := by rw [add_div, div_self hz.ne', div_eq_mul_inv, add_comm]

private theorem selbergDenominator_square_log_tendsto :
    Tendsto (fun x : ℝ => Real.log (x ^ 2) / selbergDenominator ⌊x⌋₊) atTop
      (nhds (4 * twinConstant)) := by
  have hbase := selbergDenominator_reciprocal_tendsto.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (log_div_log_natFloor_tendsto.mul hbase)
  rw [show (2 : ℝ) * (1 * (2 * twinConstant)) = 4 * twinConstant by ring] at h
  refine h.congr' ?_
  have hlog : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp tendsto_nat_floor_atTop
  filter_upwards [hlog.eventually_ge_atTop (1 : ℝ)] with x hx
  change 2 * (Real.log x / Real.log (⌊x⌋₊ : ℝ) *
    (Real.log (⌊x⌋₊ : ℝ) / selbergDenominator ⌊x⌋₊)) = _
  rw [Real.log_pow, div_mul_div_cancel₀ (zero_lt_one.trans_le hx).ne']
  norm_num [mul_div_assoc]

/-- The normalized Selberg mass converges uniformly for primes in the frozen narrow strip. -/
theorem narrowSelbergUpper_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, inBand (cutoffMid k) (cutoffHi k) q →
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      let R := narrowSelbergRadius (lowLevel k) q
      2 ≤ R ∧ R < cutoffLo k ∧
        |Real.log (H ^ (499 / 1000 : ℝ) / (q : ℝ)) / selbergDenominator R - 4 * twinConstant| ≤ ε := by
  have hs := Metric.tendsto_nhds.mp selbergDenominator_square_log_tendsto ε hε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hs
  have hH : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have hscale := (tendsto_rpow_atTop (show (0 : ℝ) < (499 / 1000 - 1 / 3) / 2 by norm_num)).comp hH
  filter_upwards [hscale.eventually_ge_atTop (max X₀ 2), hH.eventually_ge_atTop (2 : ℝ)]
    with k hk hH₂ q hq
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  let Y := H ^ (499 / 1000 : ℝ) / (q : ℝ)
  let X := Real.sqrt Y
  have hH₁ : 1 < H := (by norm_num : (1 : ℝ) < 2).trans_le hH₂
  have hH₀ : 0 < H := zero_lt_one.trans hH₁
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.1.pos
  have hq₁ : (q : ℝ) < H ^ (1 / 3 : ℝ) := Nat.lt_ceil.mp hq.2.2
  have hq₂ : H ^ (1 / 3 - 1 / 500 : ℝ) ≤ (q : ℝ) := Nat.le_of_ceil_le hq.2.1
  have hY : 0 ≤ Y := div_nonneg (Real.rpow_nonneg hH₀.le _) hq₀.le
  have hX₁ : H ^ ((499 / 1000 - 1 / 3) / 2 : ℝ) ≤ X := by
    rw [show ((499 / 1000 - 1 / 3) / 2 : ℝ) = (499 / 1000 - 1 / 3) * (1 / 2) by ring,
      Real.rpow_mul hH₀.le, ← Real.sqrt_eq_rpow, Real.rpow_sub hH₀]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Real.rpow_nonneg hH₀.le _) hq₀ hq₁.le)
  have hX₂ : X < H ^ (63 / 500 : ℝ) := by
    calc
      X ≤ Real.sqrt (H ^ (499 / 1000 - (1 / 3 - 1 / 500) : ℝ)) := by
        apply Real.sqrt_le_sqrt
        rw [Real.rpow_sub hH₀]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hH₀.le _)
          (Real.rpow_pos_of_pos hH₀ _) hq₂
      _ = H ^ ((499 / 1000 - (1 / 3 - 1 / 500)) * (1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_mul hH₀.le]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hH₁ (by norm_num)
  change 2 ≤ narrowSelbergRadius (lowLevel k) q ∧ narrowSelbergRadius (lowLevel k) q < cutoffLo k ∧
      |Real.log Y / selbergDenominator (narrowSelbergRadius (lowLevel k) q) - 4 * twinConstant| ≤ ε
  rw [narrowSelbergRadius_lowLevel]
  change 2 ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ < cutoffLo k ∧ |Real.log Y / selbergDenominator ⌊X⌋₊ - 4 * twinConstant| ≤ ε
  have hb : max X₀ 2 ≤ X := hk.trans hX₁
  refine ⟨Nat.le_floor (by exact le_trans (le_max_right _ _) hb),
    Nat.floor_lt_ceil_of_lt_of_pos hX₂ (Real.rpow_pos_of_pos hH₀ _), ?_⟩
  have he := hX₀ X ((le_max_left _ _).trans hb)
  rw [Real.dist_eq, Real.sq_sqrt hY] at he
  exact he.le

theorem cutoffLo_le_cutoffMid (k : ℕ) : cutoffLo k ≤ cutoffMid k := by
  unfold cutoffLo cutoffMid
  apply Nat.ceil_le_ceil
  refine Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num)
  exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) : (1 : ℕ) ≤ 2 ^ k)

open Classical in
theorem narrowSelbergUpper_switch_totient_sum {T D a b : ℕ} (hTD : T ≤ D)
    (hrad : ∀ q : ℕ, inBand a b q → 2 ≤ narrowSelbergRadius T q ∧ narrowSelbergRadius T q < q) :
    (∑ r ∈ oddModuli D, (1 / (r.totient : ℝ)) * switchCoeff a b (narrowSelbergUpper T) r) =
      ∑ q ∈ (oddModuli D).filter (inBand a b),
        (1 / (q.totient : ℝ)) * (1 / selbergDenominator (narrowSelbergRadius T q)) := by
  classical
  rw [switchCoeff_totient_sum a b D (narrowSelbergUpper T) (fun q _ hq hd =>
    narrowSelbergUpper_coprime hq.1 (hrad q hq).2 hd)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [narrowSelbergUpper_totient_sum (hrad q (Finset.mem_filter.mp hq).2).1 (Nat.div_le_div_right hTD)]

open Classical in
theorem narrowSelbergUpper_eventually_switch_totient_sum :
    ∀ᶠ k : ℕ in atTop,
      let T := lowLevel k
      let D := sieveLevel k
      let a := cutoffMid k
      let b := cutoffHi k
      (∑ r ∈ oddModuli D, (1 / (r.totient : ℝ)) * switchCoeff a b (narrowSelbergUpper T) r) =
        ∑ q ∈ (oddModuli D).filter (inBand a b),
          (1 / (q.totient : ℝ)) * (1 / selbergDenominator (narrowSelbergRadius T q)) := by
  filter_upwards [narrowSelbergUpper_uniform (ε := 1) (by norm_num), eventually_ge_atTop 64] with k hk h64
  apply narrowSelbergUpper_switch_totient_sum (dyadic_level_data h64).2.2.2
  intro q hq
  obtain ⟨hr, hrz, _⟩ := hk q hq
  exact ⟨hr, hrz.trans_le ((cutoffLo_le_cutoffMid k).trans hq.2.1)⟩

end

end Dyadic2k.RI
