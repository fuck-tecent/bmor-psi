import Mathlib

/- Adapted from goldbach-proofs 6241919f, GrhGoldbachExceptionDensity.lean,
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
As cited by Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang,
goldbach-19-8 a1e203b0, https://github.com/czynb666/goldbach-19-8
The exceptional hypothesis and interval have been changed for this statement. -/
namespace HxPowers
open Finset ArithmeticFunction Filter
open scoped Topology

noncomputable def mangoldtConvolution (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), vonMangoldt k * vonMangoldt (n-k)

private noncomputable def nonprimePart (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

private theorem nonprimePart_sum (n : ℕ) :
    ∑ k ∈ range (n+1), nonprimePart k = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_filter]
  have hset : range (n+1) = insert 0 (Ioc 0 n) := by
    ext k; simp
  rw [hset,sum_insert (by simp)]
  simp only [nonprimePart,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
  apply sum_congr rfl
  intro k hk
  by_cases h : k.Prime <;> simp [h]

/-- In the absence of a prime representation every nonzero Mangoldt summand
has a proper prime power at one of its endpoints. -/
theorem exceptional_mangoldt_bound {n : ℕ} (hn : 4 ≤ n) (hbad : ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) :
    mangoldtConvolution n ≤
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := by
  have hn' : 1 ≤ n := by omega
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa using Real.log_nonneg (by exact_mod_cast hn')
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₀)
      (by exact_mod_cast hk))
  have hpoint (k : ℕ) (hk : k ∈ range (n+1)) :
      vonMangoldt k * vonMangoldt (n-k) ≤
        nonprimePart k * Real.log n + nonprimePart (n-k) * Real.log n := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hno : ¬(k.Prime ∧ (n-k).Prime) := by
      intro he
      exact hbad ⟨k, n-k, he.1, he.2, Nat.add_sub_of_le hkn⟩
    by_cases hp : k.Prime
    · have hq : ¬(n-k).Prime := fun h => hno ⟨hp,h⟩
      simp only [nonprimePart,hp,hq,ite_true,ite_false,zero_mul,zero_add]
      rw [mul_comm (vonMangoldt k)]
      exact mul_le_mul_of_nonneg_left (hlog k hkn) vonMangoldt_nonneg
    · have hz : 0 ≤ nonprimePart (n-k) := by unfold nonprimePart; split <;> simp [vonMangoldt_nonneg]
      have hl := Real.log_nonneg (by exact_mod_cast hn' : (1:ℝ) ≤ n)
      rw [nonprimePart,ite_eq_right hp]
      exact (mul_le_mul_of_nonneg_left (hlog (n-k) (Nat.sub_le ..)) vonMangoldt_nonneg).trans
        (le_add_of_nonneg_right (mul_nonneg hz hl))
  have href : (∑ k ∈ range (n+1), nonprimePart (n-k)) = ∑ k ∈ range (n+1), nonprimePart k := by
    simpa using sum_range_reflect nonprimePart (n+1)
  calc
    _ ≤ _ := sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,href,nonprimePart_sum]; ring

/-- The total Mangoldt convolution on exceptional integers is uniformly
sublinear, so every positive linear main term produces a linear error. -/
theorem exceptional_mangoldt_eventually (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → mangoldtConvolution n ≤ c * n := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).bound
    (div_pos hc (mul_pos (by norm_num : (0:ℝ)<2) hA))
  have hNat := tendsto_natCast_atTop_atTop.eventually hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp hNat
  refine ⟨max 1 N,fun n hn h4 he => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left 1 N) hn)
  have hn₀ := zero_le_one.trans hn'
  have hlog := hN n ((le_max_right _ _).trans hn)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn'),
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hpow := (hK n).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  calc
    _ ≤ _ := exceptional_mangoldt_bound h4 he
    _ ≤ 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog (Real.log_nonneg hn') (by positivity)
    _ = c*n := by
      rw [show 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) = c*(Real.sqrt n)^2 by field_simp,
        Real.sq_sqrt hn₀]

end HxPowers

theorem Conjectures.Goldbach.Hx1454Powers : (by
  classical
  exact
    let R := fun n : ℕ => ∑ k ∈ Finset.Ico 1 n, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n-k)
    let bad := fun n : ℕ => Even n ∧ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4 ≤ n → bad n → R n ≤ c*n) := by
  intro R bad c hc
  obtain ⟨N,hN⟩ := HxPowers.exceptional_mangoldt_eventually c hc
  refine ⟨N, ?_⟩
  intro n hn h4 hb
  refine le_trans ?_ (hN n hn h4 hb.2)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have := Finset.mem_Ico.mp hk
    exact Finset.mem_range.mpr (by omega)
  · exact fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg
