import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Mertens
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Reduction

open Finset Filter Real
namespace IwaniecShift

/-- Reciprocal mass of the smaller inert prime in the exceptional-pair sum.
The constant is uniform in the exponent. -/
theorem inert_prime_window {ε : ℝ} (he : 0 < ε) (he' : ε < 1/6) :
    ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ (Icc (cutoff ε N) ⌊Real.sqrt N⌋₊).filter
        (fun q => q.Prime ∧ q % 4 = 3), (1:ℝ)/q ≤ 3*ε := by
  obtain ⟨K,hK,h⟩ := mertens_log_mod_four (a := 3) (Or.inr rfl)
  let e : ℝ := 1/2-ε
  have hepos : 0 < e := by dsimp [e]; linarith
  have ht := (tendsto_rpow_atTop hepos).comp tendsto_natCast_atTop_atTop
  have htlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 4, htlog.eventually_ge_atTop ((Real.log 2 + 4*K)/ε),
    eventually_ge_atTop (2:ℕ)] with N hpow hlarge hN
  let z := cutoff ε N
  let Y := ⌊Real.sqrt N⌋₊
  let P (q : ℕ) := q.Prime ∧ q % 4 = 3
  let W := (Icc z Y).filter P
  change ∑ q ∈ W, (1:ℝ)/q ≤ 3*ε
  have hx : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have hl := Real.log_pos hx
  have hceil : (N:ℝ)^e ≤ z := Nat.le_ceil _
  change 4 ≤ (N:ℝ)^e at hpow
  have hzR : (4:ℝ) ≤ z := hpow.trans hceil
  have hz : 4 ≤ z := by exact_mod_cast hzR
  by_cases hzy : z ≤ Y
  · let S (b : ℕ) := (Icc 2 b).filter P
    have hunion : S (z-1) ∪ W = S Y := by
      ext q
      by_cases hq : P q <;> simp [S,W,hq,mem_Icc]
      omega
    have hdis : Disjoint (S (z-1)) W := by
      apply disjoint_left.mpr
      intro q hs hw
      have hs' := (mem_Icc.mp (mem_filter.mp hs).1).2
      have hw' := (mem_Icc.mp (mem_filter.mp hw).1).1
      omega
    have hadd := Finset.sum_union (f := fun p : ℕ => Real.log p / p) hdis
    rw [hunion] at hadd
    have hY := (abs_le.mp (h Y (by omega))).2
    have hz' := (abs_le.mp (h (z-1) (by omega))).1
    change _ ≤ K at hY
    have hmass : (∑ p ∈ W, Real.log p / p) ≤
        (Real.log Y - Real.log (z-1:ℕ))/2 + 2*K := by
      dsimp [S,P] at hadd; linarith only [hadd,hY,hz']
    have hYpos : (0:ℝ) < Y := by exact_mod_cast (show 0<Y by omega)
    have hYlog := Real.log_le_log hYpos (Nat.floor_le (Real.sqrt_nonneg N))
    rw [Real.log_sqrt (zero_le_one.trans hx.le)] at hYlog
    have ha : (0:ℝ) < (N:ℝ)^e / 2 := by positivity
    have hhalf : (N:ℝ)^e / 2 ≤ (z-1:ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
      linarith
    have hzlog := Real.log_le_log ha hhalf
    rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow (by linarith)] at hzlog
    have hzlog' := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) e) hceil
    rw [Real.log_rpow (by linarith)] at hzlog'
    have hm : Real.log z * (∑ q ∈ W, (1:ℝ)/q) ≤ ∑ q ∈ W, Real.log q / q := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro q hq
      have hqz := (mem_Icc.mp (mem_filter.mp hq).1).1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by exact_mod_cast hqz)) (by positivity)
    change (Real.log 2 + 4*K) / ε ≤ Real.log N at hlarge
    have hh := (div_le_iff₀ he).mp hlarge
    have hg : Real.log N / 3 ≤ Real.log z := by
      dsimp [e] at hzlog'; nlinarith only [hzlog',mul_nonneg (sub_nonneg.mpr he'.le) hl.le]
    have pos : 0 < Real.log z := by linarith
    apply (le_of_mul_le_mul_left (a := Real.log z) _ pos)
    apply (hm.trans hmass).trans
    dsimp [e] at hzlog
    nlinarith only [hh, hYlog, hzlog, mul_le_mul_of_nonneg_right hg he.le]
  · have hw : W = ∅ := by simp [W, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hzy)]
    simp [hw, he.le]

end IwaniecShift
