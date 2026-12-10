import Mathlib
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.PrimeAP

/-!
The weighted count with `p` in the middle range, as the sum over the primes for the
weight of the primes.

Plan. `V * L * Phi` is the image of the real double sum over the multipliers `a` and the
integers `v` of `link_t2`, and `Tmid` is the double sum of `link_t1`. For a prime `v` in the
middle range the two terms agree unless `(N - v) / a` is a prime dividing `N`, which forces
`(a + 1) * v = N` (at most one `v` for each `a`, weight at most `L ^ 2`). For the other `v` the
first term vanishes and the second is at most `Λ v * L`, and the von Mangoldt function over
the non-primes up to `N` is at most `4 * √N * L`. The number of multipliers is at most
`N ^ (1 / 100)`.
-/

namespace KcThm12

open Finset

/-- Real-valued indicator of the integers without prime factors up to `z`. -/
noncomputable def link_rz (z : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

/-- The weight `log q` on the primes `q ≤ N` not dividing `N`. -/
noncomputable def link_w (N q : ℕ) : ℝ :=
  if q.Prime ∧ ¬ (q ∣ N) ∧ q ≤ N then Real.log (q : ℝ) else 0

/-- The term of the weighted count for the multiplier `a` and the integer `v`. -/
noncomputable def link_t1 (η : ℝ) (N a v : ℕ) : ℝ :=
  if Nat.Prime v ∧ (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v) ∧ ((N - v) / a).Prime then
    Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) else 0

/-- The term of the sum over the prime powers for the multiplier `a` and the integer `v`. -/
noncomputable def link_t2 (η : ℝ) (N a v : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt v * link_rz (zz N) v *
    (if (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v) then link_w N ((N - v) / a) else 0)

/-- The real number whose image in the complex numbers is `V * L * Phi`. -/
noncomputable def link_S (ε η : ℝ) (N k : ℕ) : ℝ :=
  ∑ v ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt v * link_rz (zz N) v *
    (if u0 η N ≤ v ∧ v ≤ v0 η N then
      ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v), link_w N ((N - v) / a) else 0)

theorem link_Rz_eq (z : ℝ) (n : ℕ) : Rz z n = ((link_rz z n : ℝ) : ℂ) := by
  unfold Rz link_rz
  split_ifs <;> simp

theorem link_c1_eq (N q : ℕ) :
    c1 N q = ((link_w N q / Real.log (N : ℝ) : ℝ) : ℂ) := by
  unfold c1 link_w
  split_ifs <;> simp

theorem link_w_nonneg (N q : ℕ) : 0 ≤ link_w N q := by
  unfold link_w
  split_ifs with h
  · exact Real.log_natCast_nonneg q
  · exact le_rfl

theorem link_w_le (N q : ℕ) : link_w N q ≤ Real.log (N : ℝ) := by
  unfold link_w
  split_ifs with h
  · have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast h.1.pos
    exact Real.log_le_log hq (by exact_mod_cast h.2.2)
  · exact Real.log_natCast_nonneg N

theorem link_rz_nonneg (z : ℝ) (n : ℕ) : 0 ≤ link_rz z n := by
  unfold link_rz
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem link_rz_le_one (z : ℝ) (n : ℕ) : link_rz z n ≤ 1 := by
  unfold link_rz
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem link_rz_prime (z : ℝ) (p : ℕ) (hp : p.Prime) (hz : z < (p : ℝ)) :
    link_rz z p = 1 := by
  unfold link_rz
  rw [ite_eq_left]
  intro l hl
  rw [hp.primeFactors, Finset.mem_singleton] at hl
  rw [hl]
  exact hz

/-- The complex sum `V * L * Phi` is the image of a real sum. -/
theorem link_Phi_eq (ε η : ℝ) (N k : ℕ) (hV : 0 < Vn ε N k) (hL : 0 < Real.log (N : ℝ)) :
    ((Vn ε N k * Real.log (N : ℝ) : ℝ) : ℂ) * Phi N (Fc ε η N k (c1 N)) =
      ((link_S ε η N k : ℝ) : ℂ) := by
  have key : ∀ (x y A B S : ℂ), x ≠ 0 → y ≠ 0 →
      x * y * (A * B * (1 / x * (S / y))) = A * B * S := by
    intro x y A B S hx hy
    calc x * y * (A * B * (1 / x * (S / y))) = A * B * S * (x * x⁻¹) * (y * y⁻¹) := by ring
      _ = A * B * S := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ hy, mul_one, mul_one]
  have hVc : ((Vn ε N k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hLc : ((Real.log (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  unfold Phi link_S
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [link_Rz_eq]
  unfold Fc
  split_ifs with h
  · rw [Gf_eq]
    have hsum : ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v), c1 N ((N - v) / a) =
        (∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v),
          ((link_w N ((N - v) / a) : ℝ) : ℂ)) / ((Real.log (N : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [link_c1_eq, Complex.ofReal_div]
    rw [hsum]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]
    exact key _ _ _ _ _ hVc hLc
  · simp

theorem link_Tmid_eq (ε η : ℝ) (N k : ℕ) :
    Tmid ε η N k = ∑ a ∈ Aset ε N k, ∑ v ∈ Finset.Icc 1 N, link_t1 η N a v := by
  unfold Tmid link_t1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_filter]

theorem link_S_eq (ε η : ℝ) (N k : ℕ) :
    link_S ε η N k = ∑ a ∈ Aset ε N k, ∑ v ∈ Finset.Icc 1 N, link_t2 η N a v := by
  unfold link_S link_t2
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  by_cases h : u0 η N ≤ v ∧ v ≤ v0 η N
  · rw [ite_eq_left h, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h2 : a ∣ N - v
    · rw [ite_eq_left h2, ite_eq_left ⟨h, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h3 => h2 h3.2)]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [ite_eq_right (fun h3 => h h3.1)]

/-- Term by term comparison of the two double sums. -/
theorem link_term_bound (η : ℝ) (N a v : ℕ) (hvN : v ≤ N) (hz : zz N < (u0 η N : ℝ)) :
    |link_t1 η N a v - link_t2 η N a v| ≤
      (if (a + 1) * v = N then Real.log (N : ℝ) ^ 2 else 0) +
      (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v * Real.log (N : ℝ) else 0) := by
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hfirst : (0 : ℝ) ≤ (if (a + 1) * v = N then Real.log (N : ℝ) ^ 2 else 0) := by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  by_cases hp : v.Prime
  · rw [ite_eq_right (not_not.mpr hp), add_zero]
    have hΛ : ArithmeticFunction.vonMangoldt v = Real.log (v : ℝ) :=
      ArithmeticFunction.vonMangoldt_apply_prime hp
    have hlogv0 : 0 ≤ Real.log (v : ℝ) := Real.log_natCast_nonneg v
    have hlogvL : Real.log (v : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hvN)
    by_cases hr : (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v)
    · have hrz : link_rz (zz N) v = 1 := by
        apply link_rz_prime _ _ hp
        have hu : (u0 η N : ℝ) ≤ (v : ℝ) := by exact_mod_cast hr.1.1
        linarith
      have ht2 : link_t2 η N a v = Real.log (v : ℝ) * link_w N ((N - v) / a) := by
        unfold link_t2
        rw [ite_eq_left hr, hΛ, hrz, mul_one]
      by_cases hq : ((N - v) / a).Prime
      · have ht1 : link_t1 η N a v =
            Real.log (v : ℝ) * Real.log (((N - v) / a : ℕ) : ℝ) := by
          unfold link_t1
          rw [ite_eq_left ⟨hp, hr.1, hr.2, hq⟩]
        have hqN : (N - v) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
        by_cases hd : (N - v) / a ∣ N
        · have hw : link_w N ((N - v) / a) = 0 := by
            unfold link_w
            rw [ite_eq_right (fun h => h.2.1 hd)]
          have haq : a * ((N - v) / a) = N - v := Nat.mul_div_cancel' hr.2
          have hqv : (N - v) / a ∣ v := by
            have h1 : (N - v) / a ∣ N - v := Dvd.intro_left a haq
            have h2 : (N - v) / a ∣ N - (N - v) := Nat.dvd_sub hd h1
            rwa [Nat.sub_sub_self hvN] at h2
          have hqeq : (N - v) / a = v := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqv
          have hN : (a + 1) * v = N := by
            rw [hqeq] at haq
            rw [add_one_mul]
            omega
          rw [ite_eq_left hN, ht1, ht2, hw, mul_zero, sub_zero, hqeq,
            abs_of_nonneg (mul_nonneg hlogv0 hlogv0), sq]
          exact mul_le_mul hlogvL hlogvL hlogv0 hL0
        · have hw : link_w N ((N - v) / a) = Real.log (((N - v) / a : ℕ) : ℝ) := by
            unfold link_w
            rw [ite_eq_left ⟨hq, hd, hqN⟩]
          rw [ht1, ht2, hw, sub_self, abs_zero]
          exact hfirst
      · have ht1 : link_t1 η N a v = 0 := by
          unfold link_t1
          rw [ite_eq_right (fun h => hq h.2.2.2)]
        have hw : link_w N ((N - v) / a) = 0 := by
          unfold link_w
          rw [ite_eq_right (fun h => hq h.1)]
        rw [ht1, ht2, hw, mul_zero, sub_zero, abs_zero]
        exact hfirst
    · have ht1 : link_t1 η N a v = 0 := by
        unfold link_t1
        rw [ite_eq_right (fun h => hr ⟨h.2.1, h.2.2.1⟩)]
      have ht2 : link_t2 η N a v = 0 := by
        unfold link_t2
        rw [ite_eq_right hr, mul_zero]
      rw [ht1, ht2, sub_zero, abs_zero]
      exact hfirst
  · rw [ite_eq_left hp]
    have ht1 : link_t1 η N a v = 0 := by
      unfold link_t1
      rw [ite_eq_right (fun h => hp h.1)]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
    have hrz0 := link_rz_nonneg (zz N) v
    have hrz1 := link_rz_le_one (zz N) v
    have hb0 : 0 ≤ (if (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v) then
        link_w N ((N - v) / a) else 0) := by
      split_ifs
      · exact link_w_nonneg _ _
      · exact le_rfl
    have hb1 : (if (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v) then
        link_w N ((N - v) / a) else 0) ≤ Real.log (N : ℝ) := by
      split_ifs
      · exact link_w_le _ _
      · exact hL0
    have ht2a : 0 ≤ link_t2 η N a v := by
      unfold link_t2
      exact mul_nonneg (mul_nonneg hΛ0 hrz0) hb0
    have ht2b : link_t2 η N a v ≤ ArithmeticFunction.vonMangoldt v * Real.log (N : ℝ) := by
      unfold link_t2
      have h1 : ArithmeticFunction.vonMangoldt v * link_rz (zz N) v ≤
          ArithmeticFunction.vonMangoldt v := by
        calc ArithmeticFunction.vonMangoldt v * link_rz (zz N) v
            ≤ ArithmeticFunction.vonMangoldt v * 1 := mul_le_mul_of_nonneg_left hrz1 hΛ0
          _ = ArithmeticFunction.vonMangoldt v := mul_one _
      exact mul_le_mul h1 hb1 hb0 hΛ0
    rw [ht1, zero_sub, abs_neg, abs_of_nonneg ht2a]
    linarith

/-- The comparison for one multiplier. -/
theorem link_inner_bound (η : ℝ) (N a : ℕ) (hN : 2 ≤ N) (hz : zz N < (u0 η N : ℝ)) :
    |∑ v ∈ Finset.Icc 1 N, link_t1 η N a v - ∑ v ∈ Finset.Icc 1 N, link_t2 η N a v| ≤
      Real.log (N : ℝ) ^ 2 +
        4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun v hv =>
    link_term_bound η N a v (Finset.mem_Icc.mp hv).2 hz)) ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ v ∈ Finset.Icc 1 N, (if (a + 1) * v = N then Real.log (N : ℝ) ^ 2 else 0) ≤
      Real.log (N : ℝ) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.Icc 1 N).filter (fun v => (a + 1) * v = N)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a)
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    calc (((Finset.Icc 1 N).filter (fun v => (a + 1) * v = N)).card : ℝ) *
          Real.log (N : ℝ) ^ 2
        ≤ 1 * Real.log (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
      _ = Real.log (N : ℝ) ^ 2 := one_mul _
  have h2 : ∑ v ∈ Finset.Icc 1 N,
      (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v * Real.log (N : ℝ) else 0) ≤
      4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (vonMangoldt_nonprime_sum N hN)
      (Real.log_natCast_nonneg N)
  exact add_le_add h1 h2

/-- The comparison of the weighted count with the real sum. -/
theorem link_abs_bound (ε η : ℝ) (N k : ℕ) (hN : 2 ≤ N) (hz : zz N < (u0 η N : ℝ)) :
    |Tmid ε η N k - link_S ε η N k| ≤ ((Aset ε N k).card : ℝ) *
      (Real.log (N : ℝ) ^ 2 +
        4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ)) := by
  rw [link_Tmid_eq, link_S_eq, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine (Finset.sum_le_sum (fun a _ => link_inner_bound η N a hN hz)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- `K * (log N) ^ s ≤ (log N) ^ t` for large `N`, when `s < t`. -/
theorem link_eventually_const_rpow_le (K s t : ℝ) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ t := by
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (t - s)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, K ≤ Real.log (N : ℝ) ^ (t - s) :=
    (h1.comp h2).eventually (Filter.eventually_ge_atTop K)
  have h5 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h3.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hL⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hs : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos hL0 s
  calc K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ (t - s) * Real.log (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hK hs.le
    _ = Real.log (N : ℝ) ^ t := by
        rw [← Real.rpow_add hL0]; congr 1; ring

/-- The roughness level is below `η * N` for large `N`. -/
theorem link_eventually_zz_lt (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → zz N < η * (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := link_eventually_const_rpow_le 2 ((3 : ℝ) / 8) 1 (by norm_num)
  have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, -2 * Real.log η < Real.log (N : ℝ) :=
    h2.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h3
  refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have ha := hN₁ N hNN₁
  rw [Real.rpow_one] at ha
  have hb := hN₂ N hNN₂
  have hlt : Real.log (N : ℝ) ^ ((3 : ℝ) / 8) < Real.log η + Real.log (N : ℝ) := by linarith
  unfold zz
  calc Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8))
      < Real.exp (Real.log η + Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlt
    _ = η * (N : ℝ) := by rw [Real.exp_add, Real.exp_log hη, Real.exp_log hNpos]

/-- The final numerical inequality for large `N`. -/
theorem link_eventually_final :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.log (N : ℝ) ^ 2 +
        4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ)) ≤
          (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x‖ ≤ (1 / 3 : ℝ) * ‖x ^ ((9 : ℝ) / 200)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 200)).def (by norm_num)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 / 3 : ℝ) * ‖(N : ℝ) ^ ((9 : ℝ) / 200)‖ :=
    tendsto_natCast_atTop_atTop.eventually h1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  have hb := hN₁ N hNN₁
  have hp0 : 0 < (N : ℝ) ^ ((9 : ℝ) / 200) := Real.rpow_pos_of_pos hNpos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_pos hp0] at hb
  have hsq : (N : ℝ) ^ ((9 : ℝ) / 200) * (N : ℝ) ^ ((9 : ℝ) / 200) =
      (N : ℝ) ^ ((9 : ℝ) / 100) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hL2 : 5 * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((9 : ℝ) / 100) := by
    rw [← hsq]
    nlinarith
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hs1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1r (by norm_num)
  have hs100 : 0 < (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_pos_of_pos hNpos _
  have hprod : (N : ℝ) ^ ((1 : ℝ) / 100) *
      ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((9 : ℝ) / 100)) = (N : ℝ) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  rw [hsqrt, ← hprod]
  refine mul_le_mul_of_nonneg_left ?_ hs100.le
  have hLsq : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hLsq,
    mul_nonneg (le_trans zero_le_one hs1) (sub_nonneg.mpr hL2)]

theorem link (ε : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ε N k →
      ‖((Tmid ε η N k : ℝ) : ℂ) -
          ((Vn ε N k * Real.log (N : ℝ) : ℝ) : ℂ) * Phi N (Fc ε η N k (c1 N))‖ ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have _hη4 : η ≤ 1 / 4 := hη4
  obtain ⟨N₁, hN₁⟩ := link_eventually_zz_lt η hη
  obtain ⟨N₂, hN₂⟩ := link_eventually_final
  refine ⟨max N₁ (max N₂ 2), fun N hN _ hA => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hV : 0 < Vn ε N k := lt_of_lt_of_le (by positivity) hA.V_lo
  have hz : zz N < (u0 η N : ℝ) := lt_of_lt_of_le (hN₁ N hNN₁) (Nat.le_ceil _)
  rw [link_Phi_eq ε η N k hV hL, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (link_abs_bound ε η N k hN2 hz) ?_
  refine le_trans ?_ (hN₂ N hNN₂)
  refine mul_le_mul_of_nonneg_right hA.card_le ?_
  have h1 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have h3 : 0 ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hL.le) hL.le
  have h4 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  linarith

end KcThm12
