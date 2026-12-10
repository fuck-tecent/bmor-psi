import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SmoothMain
import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Counting
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Deweight

namespace RivatSargos2001

open Finset Filter
open scoped Topology

noncomputable def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

theorem sum_primeLog_through (m : ℕ) :
    (∑ k ∈ range (m+1), primeLog k) = Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero, sum_filter]
  rfl

/-- Ordinary PNT with the strict upper endpoint used by the smooth main term. -/
theorem primeLog_prefix_density (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, |(∑ k ∈ range n, primeLog k) - n| ≤ ε*n := by
  have ht : Tendsto (fun n : ℕ => Chebyshev.theta n / n) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  obtain ⟨M,hM⟩ := exists_nat_ge (2 / ε)
  refine ⟨max K M + 2, ?_⟩
  intro n hn
  obtain _ | m := n
  · omega
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd := hK m (by omega)
  change dist (Chebyshev.theta m / (m : ℝ)) 1 < ε / 2 at hd
  rw [Real.dist_eq, div_sub_one hm.ne', abs_div, abs_of_pos hm] at hd
  have hb := (div_lt_iff₀ hm).mp hd
  have hM' : 2 / ε ≤ (m : ℝ) := hM.trans (by exact_mod_cast (show M ≤ m by omega))
  have hscale := (div_le_iff₀ hε).mp hM'
  rw [sum_primeLog_through, Nat.cast_succ, abs_le]
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  constructor <;> linarith

/-- The nonoscillatory prime sum has its required leading coefficient everywhere
in the Rivat–Sargos exponent range. -/
theorem smooth_prime_main {γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(∑ k ∈ range n, primeLog k * powerIncrement γ k) - (n : ℝ)^γ| ≤ ε*(n : ℝ)^γ :=
  smooth_main_of_prefix_density primeLog hg hg1 primeLog_prefix_density

end RivatSargos2001

namespace RivatSargos2001

open Finset Filter

def sampled (c : ℝ) (p : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ floorPower c n = p

noncomputable def sampledFlag (c : ℝ) (p : ℕ) : ℝ := by
  classical exact if sampled c p then 1 else 0

theorem primeValues_eq_fixed_filter {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    primeValues c x = deweightSet (fun p => p.Prime ∧ sampled c p) x := by
  classical
  ext p
  simp only [primeValues, deweightSet, mem_filter]
  constructor
  · rintro ⟨hp, hprime, n, hn, heq⟩
    exact ⟨hp, hprime, n, (mem_Icc.mp hn).1.trans_lt' (by decide : 0 < 2), heq⟩
  · rintro ⟨hp, hprime, n, hn, heq⟩
    have hn2 : 2 ≤ n := by
      by_contra! h
      have : n = 1 := by omega
      subst n
      have htwo := hprime.two_le
      simp [floorPower] at heq
      omega
    have hnp : n ≤ p := heq ▸ (floorPower_strictMono hc).id_le n
    exact ⟨hp, hprime, n, mem_Icc.mpr ⟨hn2, hnp.trans (mem_Icc.mp hp).2⟩, heq⟩

theorem subsetTheta_eq_sampled_sum (c x : ℝ) :
    subsetTheta (fun p => p.Prime ∧ sampled c p) x =
      ∑ p ∈ range (⌊x⌋₊ + 1), primeLog p * sampledFlag c p := by
  classical
  rw [subsetTheta, deweightSet, sum_filter]
  calc
    _ = ∑ p ∈ Icc 2 ⌊x⌋₊, primeLog p * sampledFlag c p := by
      apply sum_congr rfl
      intro p _
      by_cases h : p.Prime <;> by_cases hs : sampled c p <;> simp [primeLog, sampledFlag, h, hs]
    _ = _ := by
      apply sum_subset
      · intro p hp
        exact mem_range.mpr (by have := (mem_Icc.mp hp).2; omega)
      · intro p hp hnot
        have hp2 : p < 2 := by
          have := mem_range.mp hp
          by_contra! hlo
          exact hnot (mem_Icc.mpr ⟨hlo, by omega⟩)
        have hnp : ¬ p.Prime := fun h => (not_lt_of_ge h.two_le) hp2
        simp [primeLog, hnp]

/-- The sole remaining analytic quantity in the unweighted conclusion.
For γ=1/c the quantity in parentheses is the standard sawtooth increment. -/
noncomputable def primeDiscrepancy (c γ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, primeLog k * (sampledFlag c k - powerIncrement γ k)

theorem sampled_prefix_of_discrepancy {c γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (herr : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K, |primeDiscrepancy c γ n| ≤ η*(n : ℝ)^γ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K,
      |(∑ k ∈ range n, primeLog k * sampledFlag c k) - (n : ℝ)^γ| ≤ ε*(n : ℝ)^γ := by
  obtain ⟨K,hK⟩ := herr (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := smooth_prime_main hg hg1 (ε/2) (by positivity)
  refine ⟨max K M, fun n hn => ?_⟩
  have hid : (∑ k ∈ range n, primeLog k * sampledFlag c k) - (n : ℝ)^γ =
      primeDiscrepancy c γ n + ((∑ k ∈ range n, primeLog k * powerIncrement γ k) - (n : ℝ)^γ) := by
    simp only [primeDiscrepancy, mul_sub, sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le ..).trans (by linarith only [hK n (by omega), hM n (by omega)])

theorem sampled_theta_of_discrepancy {c γ : ℝ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    (herr : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K, |primeDiscrepancy c γ n| ≤ η*(n : ℝ)^γ)
    (ε : ℝ) (hε : 0 < ε) : ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |subsetTheta (fun p => p.Prime ∧ sampled c p) x - x^γ| ≤ ε*x^γ := by
  obtain ⟨K,hK⟩ := sampled_prefix_of_discrepancy hg hg1 herr (ε/4) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hg).eventually_ge_atTop (4/ε))
  refine ⟨max 4 (max (K : ℝ) T), le_max_left .., fun x hx => ?_⟩
  have hx4 : 4 ≤ x := (le_max_left ..).trans hx
  have hxK : (K : ℝ) ≤ x := (le_max_left ..).trans ((le_max_right ..).trans hx)
  have hxT : T ≤ x := (le_max_right ..).trans ((le_max_right ..).trans hx)
  have hx0 : 0 ≤ x := by linarith
  let n := ⌊x⌋₊ + 1
  have hn : K ≤ n := (Nat.le_floor hxK).trans (Nat.le_succ _)
  have hbase : x^γ ≤ (n : ℝ)^γ := Real.rpow_le_rpow hx0
    (by simpa [n] using (Nat.lt_floor_add_one x).le) hg.le
  have hwt := antitone_nat_of_succ_le (powerIncrement_decreasing hg.le hg1)
  have h1 := hwt (Nat.zero_le ⌊x⌋₊)
  have hfl := Real.rpow_le_rpow (Nat.cast_nonneg ⌊x⌋₊) (Nat.floor_le hx0) hg.le
  have hinc : (n : ℝ)^γ ≤ x^γ + 1 := by
    simp only [powerIncrement, Nat.zero_add, Nat.cast_one, Real.one_rpow,
      Nat.cast_zero, Real.zero_rpow hg.ne', sub_zero] at h1
    dsimp [n]
    linarith only [h1,hfl]
  have hxpow : 1 ≤ x^γ := Real.one_le_rpow (by linarith) hg.le
  have hscale := (div_le_iff₀ hε).mp (hT x hxT)
  have hb := hK n hn
  rw [subsetTheta_eq_sampled_sum]
  change |(∑ k ∈ range n, primeLog k * sampledFlag c k) - x^γ| ≤ _
  have herr' := abs_sub_le (∑ k ∈ range n, primeLog k * sampledFlag c k) ((n : ℝ)^γ) (x^γ)
  rw [abs_of_nonneg (sub_nonneg.mpr hbase)] at herr'
  nlinarith only [herr',hb,hinc,hscale,hxpow,mul_nonneg hε.le (sub_nonneg.mpr
    (show (n : ℝ)^γ ≤ 2*x^γ by linarith only [hinc,hxpow]))]

/-- The unweighted prime-value count with the exact frozen finite endpoints. -/
theorem count_of_discrepancy {c : ℝ} (hc : 1 < c)
    (herr : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K,
      |primeDiscrepancy c (1/c) n| ≤ η*(n : ℝ)^(1/c)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |((primeValues c x).card : ℝ) - x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x) := by
  have hg : 0 < 1/c := by positivity
  have hg1 : 1/c ≤ 1 := (div_le_one (by linarith)).mpr hc.le
  simpa only [primeValues_eq_fixed_filter hc.le] using
    deweight_power_main_term (fun p => p.Prime ∧ sampled c p) (1/c) hg
      (sampled_theta_of_discrepancy hg hg1 herr)

end RivatSargos2001
