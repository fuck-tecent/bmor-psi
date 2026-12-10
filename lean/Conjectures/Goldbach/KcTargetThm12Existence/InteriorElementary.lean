import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPrimeAP

-- From InteriorLink.
section

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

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

namespace KcSieveInterior

open Finset KcSieveParameters

variable {ζ : ℝ}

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
noncomputable def link_t2 (ζ : ℝ) (η : ℝ) (N a v : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt v * link_rz (zz ζ N) v *
    (if (u0 η N ≤ v ∧ v ≤ v0 η N) ∧ a ∣ (N - v) then link_w N ((N - v) / a) else 0)

/-- The real number whose image in the complex numbers is `V * L * Phi`. -/
noncomputable def link_S (ζ : ℝ) (ε η : ℝ) (N k : ℕ) : ℝ :=
  ∑ v ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt v * link_rz (zz ζ N) v *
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
    ((Vn ε N k * Real.log (N : ℝ) : ℝ) : ℂ) * Phi ζ N (Fc ε η N k (c1 N)) =
      ((link_S ζ ε η N k : ℝ) : ℂ) := by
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
    link_S ζ ε η N k = ∑ a ∈ Aset ε N k, ∑ v ∈ Finset.Icc 1 N, link_t2 ζ η N a v := by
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
theorem link_term_bound (η : ℝ) (N a v : ℕ) (hvN : v ≤ N) (hz : zz ζ N < (u0 η N : ℝ)) :
    |link_t1 η N a v - link_t2 ζ η N a v| ≤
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
    · have hrz : link_rz (zz ζ N) v = 1 := by
        apply link_rz_prime _ _ hp
        have hu : (u0 η N : ℝ) ≤ (v : ℝ) := by exact_mod_cast hr.1.1
        linarith
      have ht2 : link_t2 ζ η N a v = Real.log (v : ℝ) * link_w N ((N - v) / a) := by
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
      have ht2 : link_t2 ζ η N a v = 0 := by
        unfold link_t2
        rw [ite_eq_right hr, mul_zero]
      rw [ht1, ht2, sub_zero, abs_zero]
      exact hfirst
  · rw [ite_eq_left hp]
    have ht1 : link_t1 η N a v = 0 := by
      unfold link_t1
      rw [ite_eq_right (fun h => hp h.1)]
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
    have hrz0 := link_rz_nonneg (zz ζ N) v
    have hrz1 := link_rz_le_one (zz ζ N) v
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
    have ht2a : 0 ≤ link_t2 ζ η N a v := by
      unfold link_t2
      exact mul_nonneg (mul_nonneg hΛ0 hrz0) hb0
    have ht2b : link_t2 ζ η N a v ≤ ArithmeticFunction.vonMangoldt v * Real.log (N : ℝ) := by
      unfold link_t2
      have h1 : ArithmeticFunction.vonMangoldt v * link_rz (zz ζ N) v ≤
          ArithmeticFunction.vonMangoldt v := by
        calc ArithmeticFunction.vonMangoldt v * link_rz (zz ζ N) v
            ≤ ArithmeticFunction.vonMangoldt v * 1 := mul_le_mul_of_nonneg_left hrz1 hΛ0
          _ = ArithmeticFunction.vonMangoldt v := mul_one _
      exact mul_le_mul h1 hb1 hb0 hΛ0
    rw [ht1, zero_sub, abs_neg, abs_of_nonneg ht2a]
    linarith

/-- The comparison for one multiplier. -/
theorem link_inner_bound (η : ℝ) (N a : ℕ) (hN : 2 ≤ N) (hz : zz ζ N < (u0 η N : ℝ)) :
    |∑ v ∈ Finset.Icc 1 N, link_t1 η N a v - ∑ v ∈ Finset.Icc 1 N, link_t2 ζ η N a v| ≤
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
theorem link_abs_bound (ε η : ℝ) (N k : ℕ) (hN : 2 ≤ N) (hz : zz ζ N < (u0 η N : ℝ)) :
    |Tmid ε η N k - link_S ζ ε η N k| ≤ ((Aset ε N k).card : ℝ) *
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
theorem link_eventually_zz_lt (hζ : ζ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → zz ζ N < η * (N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := link_eventually_const_rpow_le 2 ζ 1 hζ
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
  have hlt : Real.log (N : ℝ) ^ ζ < Real.log η + Real.log (N : ℝ) := by linarith
  unfold zz cutoff
  calc Real.exp (Real.log (N : ℝ) ^ ζ)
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

theorem link (hζ : ζ < 1) (ε : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k →
      ‖((Tmid ε η N k : ℝ) : ℂ) -
          ((Vn ε N k * Real.log (N : ℝ) : ℝ) : ℂ) * Phi ζ N (Fc ε η N k (c1 N))‖ ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have _hη4 : η ≤ 1 / 4 := hη4
  obtain ⟨N₁, hN₁⟩ := link_eventually_zz_lt hζ η hη
  obtain ⟨N₂, hN₂⟩ := link_eventually_final
  refine ⟨max N₁ (max N₂ 2), fun N hN _ hA => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hV : 0 < Vn ε N k := lt_of_lt_of_le (by positivity) hA.V_lo
  have hz : zz ζ N < (u0 η N : ℝ) := lt_of_lt_of_le (hN₁ N hNN₁) (Nat.le_ceil _)
  rw [link_Phi_eq ε η N k hV hL, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans (link_abs_bound ε η N k hN2 hz) ?_
  refine le_trans ?_ (hN₂ N hNN₂)
  refine mul_le_mul_of_nonneg_right hA.card_le ?_
  have h1 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have h3 : 0 ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hL.le) hL.le
  have h4 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  linarith

end KcSieveInterior

end

-- From InteriorPhi2.
section

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

/-!
The sum over the primes for the model weight, evaluated directly.
-/

namespace KcSieveInterior

open Finset KcSieveParameters

variable {ζ : ℝ}

/-! ### Real-valued forms of the weights -/

/-- The real-valued indicator of integers without prime factors up to `z`. -/
noncomputable def phi2_rz (z : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0

/-- The real-valued model weight. -/
noncomputable def phi2_c (N n : ℕ) : ℝ :=
  if Nat.Coprime n N ∧ 1 ≤ n ∧ n ≤ N then (1 : ℝ) else 0

/-- The number of multipliers `a` dividing `N - v` with cofactor prime to `N`. -/
noncomputable def phi2_W (ε : ℝ) (N k v : ℕ) : ℝ :=
  ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v), phi2_c N ((N - v) / a)

theorem phi2_Rz_eq (z : ℝ) (n : ℕ) : Rz z n = ((phi2_rz z n : ℝ) : ℂ) := by
  unfold Rz phi2_rz
  split_ifs <;> simp

theorem phi2_c2_eq (N n : ℕ) : c2 N n = ((phi2_c N n : ℝ) : ℂ) := by
  unfold c2 phi2_c
  split_ifs <;> simp

theorem phi2_rz_nonneg (z : ℝ) (n : ℕ) : 0 ≤ phi2_rz z n := by
  unfold phi2_rz
  split_ifs <;> norm_num

theorem phi2_rz_le_one (z : ℝ) (n : ℕ) : phi2_rz z n ≤ 1 := by
  unfold phi2_rz
  split_ifs <;> norm_num

theorem phi2_c_nonneg (N n : ℕ) : 0 ≤ phi2_c N n := by
  unfold phi2_c
  split_ifs <;> norm_num

theorem phi2_c_le_one (N n : ℕ) : phi2_c N n ≤ 1 := by
  unfold phi2_c
  split_ifs <;> norm_num

theorem phi2_W_nonneg (ε : ℝ) (N k v : ℕ) : 0 ≤ phi2_W ε N k v :=
  Finset.sum_nonneg (fun _ _ => phi2_c_nonneg N _)

theorem phi2_W_le (ε : ℝ) (N k v : ℕ) : phi2_W ε N k v ≤ ((Aset ε N k).card : ℝ) := by
  unfold phi2_W
  calc ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v), phi2_c N ((N - v) / a)
      ≤ ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ N - v), (1 : ℝ) :=
        Finset.sum_le_sum (fun a _ => phi2_c_le_one N _)
    _ = ((((Aset ε N k).filter (fun a => a ∣ N - v)).card : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((Aset ε N k).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The function to which the identity is applied is real-valued for the model weight. -/
theorem phi2_Fc_eq (ε η : ℝ) (N k v : ℕ) :
    Fc ε η N k (c2 N) v =
      (((if u0 η N ≤ v ∧ v ≤ v0 η N then (1 / Vn ε N k) * phi2_W ε N k v else 0 : ℝ)) : ℂ) := by
  unfold Fc
  split_ifs with h
  · rw [Gf_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    congr 1
    unfold phi2_W
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun a _ => phi2_c2_eq N _)
  · simp

/-- The sum to be evaluated is the cast of a real number. -/
theorem phi2_Phi_eq (ε η : ℝ) (N k : ℕ) :
    Phi ζ N (Fc ε η N k (c2 N)) =
      ((∑ v ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v *
        (if u0 η N ≤ v ∧ v ≤ v0 η N then (1 / Vn ε N k) * phi2_W ε N k v else 0) : ℝ) : ℂ) := by
  unfold Phi
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [phi2_Rz_eq, phi2_Fc_eq, Complex.ofReal_mul, Complex.ofReal_mul]

/-- Restriction of the sum to the middle range. -/
theorem phi2_sum_mid (ε η : ℝ) (N k : ℕ) (hu1 : 1 ≤ u0 η N) (hvN : v0 η N ≤ N) :
    ∑ v ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v *
        (if u0 η N ≤ v ∧ v ≤ v0 η N then (1 / Vn ε N k) * phi2_W ε N k v else 0) =
      (1 / Vn ε N k) * ∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
        ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v := by
  have hset : (Finset.Icc 1 N).filter (fun v => u0 η N ≤ v ∧ v ≤ v0 η N) =
      Finset.Icc (u0 η N) (v0 η N) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← hset, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs
  · ring
  · ring

/-! ### The arithmetic of a single term -/

/-- For a prime `p < N` not dividing `N`, every cofactor of `N - p` is counted by the model. -/
theorem phi2_c_quot {N p a : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) (hlt : p < N)
    (ha : a ∣ N - p) : phi2_c N ((N - p) / a) = 1 := by
  have hpos : 0 < N - p := Nat.sub_pos_of_lt hlt
  have hdvd : (N - p) / a ∣ N - p := Nat.div_dvd_of_dvd ha
  have hcop : Nat.Coprime ((N - p) / a) N := by
    have h1 : Nat.Coprime (N - p) N :=
      (Nat.coprime_self_sub_left hlt.le).mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
    exact Nat.Coprime.coprime_dvd_left hdvd h1
  have h1 : 1 ≤ (N - p) / a :=
    Nat.div_pos (Nat.le_of_dvd hpos ha) (Nat.pos_of_dvd_of_pos ha hpos)
  have h2 : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  unfold phi2_c
  exact ite_eq_left ⟨hcop, h1, h2⟩

theorem phi2_Y_nonneg (ε : ℝ) (N k v : ℕ) :
    0 ≤ ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) := by
  refine Finset.sum_nonneg (fun a _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg v
  · exact le_rfl

theorem phi2_Y_le (ε : ℝ) (N k v : ℕ) :
    ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) ≤
      ((Aset ε N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by
  have h : ∀ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) ≤
      ArithmeticFunction.vonMangoldt v := by
    intro a _
    split_ifs with h
    · rw [ArithmeticFunction.vonMangoldt_apply_prime h.1]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have h2 := Finset.sum_le_card_nsmul _ _ _ h
  rwa [nsmul_eq_mul] at h2

/-- The term of `v` agrees with the sum over the progressions, up to the weight of the
integers that are not primes prime to `N`. -/
theorem phi2_pointwise (ε η : ℝ) (N k : ℕ) (hz : zz ζ N < η * (N : ℝ)) (v : ℕ)
    (hu : u0 η N ≤ v) (hvN : v < N) :
    |ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v -
        ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      ((Aset ε N k).card : ℝ) *
        (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
  by_cases h : v.Prime ∧ ¬ v ∣ N
  · rw [ite_eq_left h, mul_zero]
    obtain ⟨hp, hd⟩ := h
    have hall : ∀ q ∈ v.primeFactors, zz ζ N < (q : ℝ) := by
      intro q hq
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      rw [hq]
      have h1 : η * (N : ℝ) ≤ ((u0 η N : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((u0 η N : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hu
      linarith
    have hrz : phi2_rz (zz ζ N) v = 1 := by
      unfold phi2_rz
      exact ite_eq_left hall
    have hW : phi2_W ε N k v =
        ∑ a ∈ Aset ε N k, (if v % a = N % a then (1 : ℝ) else 0) := by
      unfold phi2_W
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hiff : v % a = N % a ↔ a ∣ N - v := Nat.modEq_iff_dvd' hvN.le
      by_cases hd' : a ∣ N - v
      · rw [ite_eq_left hd', ite_eq_left (hiff.mpr hd'), phi2_c_quot hp hd hvN hd']
      · rw [ite_eq_right hd', ite_eq_right (fun h' => hd' (hiff.mp h'))]
    have hsum : ∑ a ∈ Aset ε N k, Real.log (v : ℝ) * (if v % a = N % a then (1 : ℝ) else 0) =
        ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hm : v % a = N % a
      · rw [ite_eq_left hm, ite_eq_left ⟨hp, hm⟩, mul_one]
      · rw [ite_eq_right hm, ite_eq_right (fun h' => hm h'.2), mul_zero]
    refine le_of_eq ?_
    rw [hrz, hW, ArithmeticFunction.vonMangoldt_apply_prime hp, mul_one, Finset.mul_sum, hsum,
      sub_self, abs_zero]
  · rw [ite_eq_right h]
    have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
    have hr0 := phi2_rz_nonneg (zz ζ N) v
    have hr1 := phi2_rz_le_one (zz ζ N) v
    have hW0 := phi2_W_nonneg ε N k v
    have hW1 := phi2_W_le ε N k v
    have hY0 := phi2_Y_nonneg ε N k v
    have hY1 := phi2_Y_le ε N k v
    have hX0 : 0 ≤ ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v :=
      mul_nonneg (mul_nonneg hΛ hr0) hW0
    have hX1 : ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v ≤
        ((Aset ε N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by
      calc ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v
          ≤ ArithmeticFunction.vonMangoldt v * 1 * ((Aset ε N k).card : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr1 hΛ) hW1 hW0 (by rw [mul_one]; exact hΛ)
        _ = ((Aset ε N k).card : ℝ) * ArithmeticFunction.vonMangoldt v := by ring
    rw [abs_le]
    constructor <;> linarith

/-- Exchange of the two sums. -/
theorem phi2_sum_Y (ε η : ℝ) (N k : ℕ) :
    ∑ v ∈ Finset.Icc (u0 η N) (v0 η N), ∑ a ∈ Aset ε N k,
        (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0) =
      ∑ a ∈ Aset ε N k, ∑ q ∈ (Finset.Icc (u0 η N) (v0 η N)).filter
        (fun q => q.Prime ∧ q % a = N % a), Real.log (q : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_filter]

/-- The integers that are not primes prime to `N` carry little of the von Mangoldt function. -/
theorem phi2_sum_e (N : ℕ) (hN : 2 ≤ N) :
    ∑ v ∈ Finset.Icc 1 N,
        (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) ≤
      4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) := by
  have h1 : ∀ v ∈ Finset.Icc 1 N,
      (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) ≤
        (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) := by
    intro v _
    have h0 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt v := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hp : v.Prime <;> by_cases hd : v ∣ N <;> simp [hp, hd, h0]
  have h2 : ∑ v ∈ Finset.Icc 1 N, (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) ≤
      4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [← Finset.sum_filter]
    exact vonMangoldt_nonprime_sum N hN
  have h3 : ∑ v ∈ Finset.Icc 1 N, (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) ≤
      Real.log (N : ℝ) := by
    rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact Nat.mem_divisors.mpr ⟨hv.2, by omega⟩
    · intro _ _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ v ∈ Finset.Icc 1 N,
        (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v)
      ≤ ∑ v ∈ Finset.Icc 1 N,
          ((if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
            (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0)) := Finset.sum_le_sum h1
    _ = ∑ v ∈ Finset.Icc 1 N, (if ¬ v.Prime then ArithmeticFunction.vonMangoldt v else 0) +
          ∑ v ∈ Finset.Icc 1 N, (if v ∣ N then ArithmeticFunction.vonMangoldt v else 0) :=
        Finset.sum_add_distrib
    _ ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) := add_le_add h2 h3

/-! ### The sum over the middle range -/

/-- The sum over the middle range, compared with the main term. -/
theorem phi2_core (ε η : ℝ) (N k : ℕ) (C : ℝ)
    (hAP : ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M → n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hN : 2 ≤ N) (hA : AGood ζ ε N k) (hz : zz ζ N < η * (N : ℝ))
    (hu1 : 1 ≤ u0 η N) (hvN : v0 η N < N) (huv : u0 η N ≤ v0 η N + 1) :
    |(∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
          ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v) -
        ((v0 η N + 1 - u0 η N : ℕ) : ℝ) * ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ)| ≤
      ((Aset ε N k).card : ℝ) * (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) +
        ((Aset ε N k).card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
  have h1 : |(∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
          ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v) -
        ∑ v ∈ Finset.Icc (u0 η N) (v0 η N), ∑ a ∈ Aset ε N k,
          (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| ≤
      ((Aset ε N k).card : ℝ) *
        (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
            (ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v -
              ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0))|
        ≤ ∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
            |ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v -
              ∑ a ∈ Aset ε N k, (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.Icc (u0 η N) (v0 η N), ((Aset ε N k).card : ℝ) *
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
          apply Finset.sum_le_sum
          intro v hv
          rw [Finset.mem_Icc] at hv
          exact phi2_pointwise ε η N k hz v hv.1 (lt_of_le_of_lt hv.2 hvN)
      _ = ((Aset ε N k).card : ℝ) * ∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
          rw [Finset.mul_sum]
      _ ≤ ((Aset ε N k).card : ℝ) * ∑ v ∈ Finset.Icc 1 N,
            (if v.Prime ∧ ¬ v ∣ N then 0 else ArithmeticFunction.vonMangoldt v) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hu1 hvN.le)
          intro v _ _
          split_ifs
          · exact le_rfl
          · exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ((Aset ε N k).card : ℝ) *
            (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (phi2_sum_e N hN) (Nat.cast_nonneg _)
  have h2 : |(∑ v ∈ Finset.Icc (u0 η N) (v0 η N), ∑ a ∈ Aset ε N k,
          (if v.Prime ∧ v % a = N % a then Real.log (v : ℝ) else 0)) -
        ((v0 η N + 1 - u0 η N : ℕ) : ℝ) * ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ)| ≤
      ((Aset ε N k).card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    rw [phi2_sum_Y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ Aset ε N k,
            ((∑ q ∈ (Finset.Icc (u0 η N) (v0 η N)).filter (fun q => q.Prime ∧ q % a = N % a),
                Real.log (q : ℝ)) -
              ((v0 η N + 1 - u0 η N : ℕ) : ℝ) * ((1 : ℝ) / (Nat.totient a : ℝ)))|
        ≤ ∑ a ∈ Aset ε N k,
            |(∑ q ∈ (Finset.Icc (u0 η N) (v0 η N)).filter (fun q => q.Prime ∧ q % a = N % a),
                Real.log (q : ℝ)) -
              ((v0 η N + 1 - u0 η N : ℕ) : ℝ) * ((1 : ℝ) / (Nat.totient a : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Aset ε N k, C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro a ha
          rw [mul_one_div]
          exact hAP a N (u0 η N) (v0 η N) N (Aset_pos ha) (hA.cop a ha).symm huv hvN.le
            (Aset_le ha) hN
      _ = ((Aset ε N k).card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans (abs_sub_le _ _ _) (add_le_add h1 h2)

/-! ### Facts for large `N` -/

theorem phi2_u0_pos (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 1 ≤ N) : 1 ≤ u0 η N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h : (0 : ℝ) < η * (N : ℝ) := mul_pos hη hNpos
  unfold u0
  exact Nat.ceil_pos.mpr h

theorem phi2_v0_lt (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (N : ℕ) (hN : 1 ≤ N) :
    v0 η N < N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : (1 - η) * (N : ℝ) < (N : ℝ) := by nlinarith
  have h0 : 0 ≤ (1 - η) * (N : ℝ) := mul_nonneg (by linarith) hNpos.le
  unfold v0
  exact (Nat.floor_lt h0).mpr h1

theorem phi2_u0_le_v0 (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (N : ℕ) (hN : 2 ≤ N) :
    u0 η N ≤ v0 η N + 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0 : 0 ≤ η * (N : ℝ) := mul_nonneg hη.le (by linarith)
  have h1 : ((u0 η N : ℕ) : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one h0
  have h2 : (1 - η) * (N : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : η * (N : ℝ) ≤ (N : ℝ) / 4 := by nlinarith
  have h4 : ((u0 η N : ℕ) : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := by nlinarith
  have h5 : u0 η N < v0 η N + 1 := by exact_mod_cast h4
  exact h5.le

/-- The final numerical inequality for large `N`. -/
theorem phi2_eventually_final (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have hK : (0 : ℝ) < |K| + 1 := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 9 / 100)).def
    (by positivity : (0 : ℝ) < 1 / (|K| + 1))
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h2.and h3)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlog, hN1⟩ := hN₀ N hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), Real.rpow_two] at hlog
  have h4 : (|K| + 1) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ ((9 : ℝ) / 100) := by
    calc (|K| + 1) * Real.log (N : ℝ) ^ 2
        ≤ (|K| + 1) * (1 / (|K| + 1) * (N : ℝ) ^ ((9 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hlog hK.le
      _ = (N : ℝ) ^ ((9 : ℝ) / 100) := by field_simp
  have h5 : (N : ℝ) ^ ((3 : ℝ) / 5) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 100)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hA : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hNpos.le _
  have hB : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hL2 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  have hP : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) :=
    mul_nonneg hA (mul_nonneg hB hL2)
  rw [h5]
  calc K * ((N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2))
      ≤ (|K| + 1) * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hP
    _ = (N : ℝ) ^ ((1 : ℝ) / 100) *
          (Real.sqrt (N : ℝ) * ((|K| + 1) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 100)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hB) hA

/-! ### The evaluation -/

theorem phi2_eval (hζ : ζ < 1) (C : ℝ) (hC : 0 < C) (hAP : ProgressionEstimate C)
    (ε : ℝ) (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → AGood ζ ε N k →
      ‖Phi ζ N (Fc ε η N k (c2 N)) -
          (((1 / Vn ε N k) * ((v0 η N + 1 - u0 η N : ℕ) : ℝ) *
            ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ) : ℝ) : ℂ)‖ ≤
        (N : ℝ) ^ ((3 : ℝ) / 5) := by
  obtain ⟨N₁, hN₁⟩ := link_eventually_zz_lt hζ η hη
  obtain ⟨N₂, hN₂⟩ := phi2_eventually_final ((2 : ℝ) ^ k * (C + 5))
  refine ⟨max 3 (max N₁ N₂), fun N hN _ hA => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hz := hN₁ N hNN₁
  have hfin := hN₂ N hNN₂
  have hu1 : 1 ≤ u0 η N := phi2_u0_pos η hη N (by omega)
  have hvN : v0 η N < N := phi2_v0_lt η hη hη4 N (by omega)
  have huv : u0 η N ≤ v0 η N + 1 := phi2_u0_le_v0 η hη hη4 N (by omega)
  have hcore := phi2_core ε η N k C hAP (by omega) hA hz hu1 hvN huv
  have hV0 : 0 < Vn ε N k := lt_of_lt_of_le (by positivity) hA.V_lo
  have hVinv : 1 / Vn ε N k ≤ (2 : ℝ) ^ k := by
    calc 1 / Vn ε N k ≤ 1 / (1 / 2 : ℝ) ^ k :=
          one_div_le_one_div_of_le (by positivity) hA.V_lo
      _ = (2 : ℝ) ^ k := by rw [one_div_pow, one_div_one_div]
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := le_trans Real.exp_one_lt_three.le hNr
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hcard := hA.card_le
  have hcard0 : (0 : ℝ) ≤ ((Aset ε N k).card : ℝ) := Nat.cast_nonneg _
  have hLL : Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
  have hbr : 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) +
      C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
        (C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2) := by
    have h1 : Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by nlinarith
    have h2 : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hLL (by linarith)
    nlinarith
  have hbr0 : 0 ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) +
      C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
  rw [phi2_Phi_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    phi2_sum_mid ε η N k hu1 hvN.le, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / Vn ε N k)]
  calc 1 / Vn ε N k * |(∑ v ∈ Finset.Icc (u0 η N) (v0 η N),
          ArithmeticFunction.vonMangoldt v * phi2_rz (zz ζ N) v * phi2_W ε N k v) -
        ((v0 η N + 1 - u0 η N : ℕ) : ℝ) * ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ)|
      ≤ (2 : ℝ) ^ k * (((Aset ε N k).card : ℝ) *
          (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ)) +
          ((Aset ε N k).card : ℝ) * (C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) :=
        mul_le_mul hVinv hcore (abs_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * (((Aset ε N k).card : ℝ) *
          (4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + Real.log (N : ℝ) +
            C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          ((C + 5) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcard hbr hbr0 (Real.rpow_nonneg (by linarith) _)) (by positivity)
    _ = (2 : ℝ) ^ k * (C + 5) * ((N : ℝ) ^ ((1 : ℝ) / 100) *
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2)) := by ring
    _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := hfin

end KcSieveInterior

end

-- From InteriorElementary.
section

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset

theorem eventually_pow_le (t : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ ((3 : ℝ) / 5) ≤ t * (N : ℝ) := by
  refine ⟨Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) + 1, fun N hN => ?_⟩
  have hN1 : (1 / t) ^ ((5 : ℝ) / 2) ≤ (N : ℝ) := by
    have h1 : (1 / t) ^ ((5 : ℝ) / 2) ≤ (Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil ((1 / t) ^ ((5 : ℝ) / 2)) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hN
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have ht' : (0 : ℝ) ≤ 1 / t := by positivity
  have h25 : 1 / t ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
    calc 1 / t = ((1 / t) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_mul ht']
          norm_num
      _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow (Real.rpow_nonneg ht' _) hN1 (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have h35 : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := Real.rpow_nonneg hNpos.le _
  calc (N : ℝ) ^ ((3 : ℝ) / 5) = t * ((N : ℝ) ^ ((3 : ℝ) / 5) * (1 / t)) := by field_simp
    _ ≤ t * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h25 h35) ht.le
    _ = t * (N : ℝ) := by rw [← hsplit]

/-- Elementary facts about the middle range for large `N`. -/
theorem basic_large (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 ≤ N ∧ 1 ≤ u0 η N ∧ v0 η N < N ∧ V0 N < ((u0 η N : ℕ) : ℝ) ∧
        |((v0 η N + 1 - u0 η N : ℕ) : ℝ) - (1 - 2 * η) * (N : ℝ)| ≤ 1 := by
  obtain ⟨N₁, hN₁⟩ := eventually_pow_le (η / 2) (by positivity)
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have h3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hηN : 0 < η * (N : ℝ) := mul_pos hη hNpos
  have hu_ge : η * (N : ℝ) ≤ ((u0 η N : ℕ) : ℝ) := Nat.le_ceil _
  have hu_lt : ((u0 η N : ℕ) : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one hηN.le
  have h1η : 0 ≤ (1 - η) * (N : ℝ) := mul_nonneg (by linarith) hNpos.le
  have hv_le : ((v0 η N : ℕ) : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le h1η
  have hv_gt : (1 - η) * (N : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu1 : 1 ≤ u0 η N := by
    have : (0 : ℝ) < ((u0 η N : ℕ) : ℝ) := lt_of_lt_of_le hηN hu_ge
    exact_mod_cast this
  have hvN : v0 η N < N := by
    have : ((v0 η N : ℕ) : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast this
  have huv : u0 η N ≤ v0 η N + 1 := by
    have : ((u0 η N : ℕ) : ℝ) < ((v0 η N : ℕ) : ℝ) + 1 := by nlinarith
    have h' : u0 η N < v0 η N + 1 := by exact_mod_cast this
    exact h'.le
  refine ⟨h3, hu1, hvN, ?_, ?_⟩
  · have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 : V0 N ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
      unfold V0
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : η / 2 * (N : ℝ) < η * (N : ℝ) := by nlinarith
    linarith
  · rw [Nat.cast_sub huv]
    push_cast
    rw [abs_le]
    constructor <;> nlinarith

theorem Fc_support (ε η : ℝ) (N k : ℕ) (hvN : v0 η N < N)
    (hV0u : V0 N < ((u0 η N : ℕ) : ℝ)) (c : ℕ → ℂ) (v : ℕ) (hv : Fc ε η N k c v ≠ 0) :
    V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ) := by
  unfold Fc at hv
  by_cases hcond : u0 η N ≤ v ∧ v ≤ v0 η N
  · constructor
    · have : ((u0 η N : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hcond.1
      linarith
    · have : v ≤ N := le_trans hcond.2 hvN.le
      exact_mod_cast this
  · rw [ite_eq_right hcond] at hv
    exact absurd rfl hv


end KcSieveInterior

end
