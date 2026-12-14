import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverScaleSum
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverPrimeDensity

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open scoped BigOperators Topology

namespace Goldbach.IsolatedLoggap



theorem cover_sieve_window_log_error :
    ∃ C > 0, ∀ B z : ℝ, 2 ≤ B → B ≤ z →
      |Real.log ((1 / sieveDensity (coverSievePrimes B z 1)) * (Real.log B / Real.log z))| ≤
        2 * C / Real.log B + 2 / (⌊B⌋₊ : ℝ) := by
  obtain ⟨C, hC, hmertens⟩ := mertensSecond
  refine ⟨C, hC, ?_⟩
  intro B z hB hBz
  let P := coverSievePrimes B z 1
  have hP : P = primesUpTo ⌊z⌋₊ \ primesUpTo ⌊B⌋₊ := by simp [P, coverSievePrimes]
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := by
    rw [hP, Finset.mem_sdiff] at hp
    exact (mem_primesUpTo.1 hp.1).1
  have hcut (p : ℕ) (hp : p ∈ P) : ⌊B⌋₊ < p := by
    rw [hP, Finset.mem_sdiff, mem_primesUpTo] at hp
    exact lt_of_not_ge fun h => hp.2 (mem_primesUpTo.2 ⟨hp.1.1, h⟩)
  have hsub : primesUpTo ⌊B⌋₊ ⊆ primesUpTo ⌊z⌋₊ := by
    intro p hp
    obtain ⟨hprime, hpB⟩ := mem_primesUpTo.1 hp
    exact mem_primesUpTo.2 ⟨hprime, hpB.trans (Nat.floor_le_floor hBz)⟩
  have hsum : (∑ p ∈ P, 1 / (p : ℝ)) = primeReciprocalSum ⌊z⌋₊ - primeReciprocalSum ⌊B⌋₊ := by
    rw [hP, primeReciprocalSum, primeReciprocalSum]
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogBz : Real.log B ≤ Real.log z := Real.log_le_log (by linarith) hBz
  have hmain : |(∑ p ∈ P, 1 / (p : ℝ)) - (Real.log (Real.log z) - Real.log (Real.log B))| ≤
      2 * C / Real.log B := by
    let E (u : ℝ) := primeReciprocalSum ⌊u⌋₊ - (Real.log (Real.log u) + mertensSecondConstant)
    have heq : (∑ p ∈ P, 1 / (p : ℝ)) - (Real.log (Real.log z) - Real.log (Real.log B)) =
        E z - E B := by rw [hsum]; dsimp only [E]; ring
    rw [heq]
    calc
      _ ≤ |E z| + |E B| := abs_sub _ _
      _ ≤ C / Real.log z + C / Real.log B := add_le_add (hmertens z (hB.trans hBz)) (hmertens B hB)
      _ ≤ C / Real.log B + C / Real.log B := by
        exact add_le_add (div_le_div_of_nonneg_left hC.le hlogB hlogBz) le_rfl
      _ = _ := by ring
  have hfloor : 0 < ⌊B⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ B)).2 (by norm_num; linarith)
  have htail : |Real.log (sieveDensity P) + ∑ p ∈ P, 1 / (p : ℝ)| ≤ 2 / (⌊B⌋₊ : ℝ) := by
    rw [sieveDensity, Real.log_prod (fun p hp => (primeFactor_pos (hprime p hp)).ne'),
      ← sum_add_distrib]
    calc
      _ ≤ ∑ p ∈ P, |Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        apply sum_le_sum
        intro p hp
        have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
        refine (abs_log_primeFactor_add_le (hprime p hp)).trans ?_
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith)) (by nlinarith)
      _ ≤ _ := by
        simp_rw [div_eq_mul_inv (2 : ℝ), ← one_div]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inverse_mul_pred_le hfloor hcut) (by norm_num)
  have hσ : 0 < sieveDensity P := prod_pos fun p hp => primeFactor_pos (hprime p hp)
  change |Real.log ((1 / sieveDensity P) * (Real.log B / Real.log z))| ≤ _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero hσ.ne',
    Real.log_div hlogB.ne' hlogz.ne', Real.log_one, zero_sub]
  rw [show -(Real.log (sieveDensity P)) + (Real.log (Real.log B) - Real.log (Real.log z)) =
    ((∑ p ∈ P, 1 / (p : ℝ)) - (Real.log (Real.log z) - Real.log (Real.log B))) -
      (Real.log (sieveDensity P) + ∑ p ∈ P, 1 / (p : ℝ)) by ring]
  exact (abs_sub _ _).trans (add_le_add hmain htail)



theorem eventually_cover_sieve_window_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ z : ℝ, B ≤ z →
      |(1 / sieveDensity (coverSievePrimes B z 1)) * (Real.log B / Real.log z) - 1| ≤ ε := by
  obtain ⟨C, _, hC⟩ := cover_sieve_window_log_error
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hsmall : Tendsto (fun B : ℝ => 2 * C / Real.log B + 2 / (⌊B⌋₊ : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using (Real.tendsto_log_atTop.const_div_atTop (2 * C)).add
      (hfloor.const_div_atTop (2 : ℝ))
  have hcont : ContinuousAt Real.exp (0 : ℝ) := Real.continuous_exp.continuousAt
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.1 hcont ε hε
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall.eventually_lt_const hη] with B hB hsmallB
  intro z hBz
  let P := coverSievePrimes B z 1
  let r := (1 / sieveDensity P) * (Real.log B / Real.log z)
  have hσ : 0 < sieveDensity P := by
    apply prod_pos
    intro p hp
    exact primeFactor_pos (mem_primesUpTo.1 (Finset.mem_sdiff.1 hp).1).1
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hclose : dist (Real.log r) 0 < η := by
    rw [Real.dist_eq, sub_zero]
    exact (hC B z hB hBz).trans_lt hsmallB
  have h := hnear hclose
  rw [Real.dist_eq, Real.exp_log hr, Real.exp_zero] at h
  exact h.le



theorem eventually_cover_sieve_ratio {M δ ε : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ H z : ℝ,
      (Real.log x) ^ δ ≤ H → H ^ M ≤ z → x / Real.log x ≤ z → z ≤ 2 * x * (Real.log x) ^ 2 →
      |(1 / sieveDensity (coverSievePrimes H z M)) * (M * Real.log H / Real.log x) - 1| ≤ ε := by
  let τ := min (1 : ℝ) (ε / 3)
  have hτ : 0 < τ := lt_min zero_lt_one (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_cover_sieve_window_ratio hτ)
  have hpower := (tendsto_rpow_atTop (mul_pos hδ hM)).comp Real.tendsto_log_atTop
  filter_upwards [hpower.eventually_ge_atTop (max T 2), eventually_cover_log_ratio hτ,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hsize hlog hlogx
  intro H z hH hz hlow hupp
  let B := H ^ M
  let a := (1 / sieveDensity (coverSievePrimes B z 1)) * (Real.log B / Real.log z)
  let b := Real.log z / Real.log x
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hlogx _).trans_le hH
  have hB : max T 2 ≤ B := by
    change max T 2 ≤ Real.log x ^ (δ * M) at hsize
    rw [Real.rpow_mul hlogx.le] at hsize
    exact hsize.trans (Real.rpow_le_rpow (Real.rpow_nonneg hlogx.le _) hH hM.le)
  have ha : |a - 1| ≤ τ := hT B ((le_max_left T 2).trans hB) z hz
  have hb : |b - 1| ≤ τ := hlog z hlow hupp
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith [(le_max_right T 2).trans (hB.trans hz)])
  have hb₀ : 0 ≤ b := (div_pos hlogz hlogx).le
  have hb₂ : b ≤ 2 := by linarith only [(abs_le.1 hb).2, min_le_left (1 : ℝ) (ε / 3)]
  have hP : coverSievePrimes B z 1 = coverSievePrimes H z M := by simp [coverSievePrimes, B]
  have hab : a * b = (1 / sieveDensity (coverSievePrimes H z M)) * (M * Real.log H / Real.log x) := by
    dsimp only [a, b]
    rw [hP, Real.log_rpow hHpos]
    field_simp [hlogz.ne']
  rw [← hab, show a * b - 1 = (a - 1) * b + (b - 1) by ring]
  calc
    _ ≤ |a - 1| * b + |b - 1| := by
      simpa only [abs_mul, abs_of_nonneg hb₀] using abs_add_le ((a - 1) * b) (b - 1)
    _ ≤ τ * 2 + τ := add_le_add (mul_le_mul ha hb₂ hb₀ hτ.le) hb
    _ ≤ ε := by linarith only [min_le_right (1 : ℝ) (ε / 3)]

end Goldbach.IsolatedLoggap
