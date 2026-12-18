import Conjectures.TriangleLogSaving.Mbr15.Bump

namespace Conjectures.TriangleLogSaving.Mbr15Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Weighted mid-term series, Parseval L² bound, and resonant/anti-resonant estimates for Mbr15 -/

def S_rW (T r : ℕ) (w : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range T, w j * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
    E (((T : ℝ) + (j : ℝ)) * (3 * Real.log (T : ℝ) + Real.log u))

def midTermW (T m : ℕ) (w : ℕ → ℂ) : ℂ :=
  (1 / ((1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
    ∑ r ∈ Finset.range (m + 1), ((Nat.choose m r : ℕ) : ℂ) *
      ∫ u in (1 / 8 : ℝ)..(7 / 8),
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w u * S_rW T (m - r) w (1 - u)

lemma sum_K_mid_weighted_tendsto {T : ℕ} (hT : 100 ≤ T) (w : ℕ → ℂ) (hw : ∀ j < T, ‖w j‖ ≤ 1) :
    Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, midTermW T m w)
      Filter.atTop (nhds (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        w j * w k * K_mid T ((T : ℝ) + (j : ℝ)) ((T : ℝ) + (k : ℝ)))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
  have hD0_ne : D0 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [D0] at this
  have hgeom : ∀ (y v : ℝ), y ∈ Set.Ico (T : ℝ) (2 * T) → v ∈ Set.Ico (T : ℝ) (2 * T) → ∀ M : ℕ,
      (1 / ((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I)) -
        (1 / D0) * ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m =
      (1 / ((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I)) * (wFn T y + wFn T v) ^ M := by
    intro y v hy hv M
    have hDyv_ne : (1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have h1mz : 1 - (wFn T y + wFn T v) = ((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I) / D0 := by
      unfold wFn
      rw [eq_div_iff hD0_ne, sub_mul, add_mul, one_mul,
        div_mul_cancel₀ _ hD0_ne, div_mul_cancel₀ _ hD0_ne]
      dsimp only [D0]; push_cast; ring
    have hgs : (1 - (wFn T y + wFn T v)) * ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m =
        1 - (wFn T y + wFn T v) ^ M := by
      have := geom_sum_mul (wFn T y + wFn T v) M; linear_combination -this
    have hsum : (1 / D0) * ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m =
        (1 - (wFn T y + wFn T v) ^ M) / ((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I) := by
      rw [eq_div_iff hDyv_ne]
      calc
        (1 / D0) * (∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m) * ((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I)
          = (((1 : ℂ) + ((y + v : ℝ) : ℂ) * Complex.I) / D0) * ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m := by ring
        _ = (1 - (wFn T y + wFn T v)) * ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m := by rw [← h1mz]
        _ = 1 - (wFn T y + wFn T v) ^ M := hgs
    rw [hsum]; field_simp [hDyv_ne]; ring
  -- Expand midTermW T m w into a double sum over j, k in range T
  have hmid_exp : ∀ m : ℕ, midTermW T m w =
      ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        w j * w k * (((1 / D0) * (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ m) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
    intro m
    have hwt : ContinuousOn (fun u : ℝ => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ)) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ((continuous_χ.continuousOn).div ?_ ?_)
      · exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
      · intro u hu; exact (Real.sqrt_pos.mpr (mul_pos (by linarith only [hu.1]) (by linarith only [hu.2]))).ne'
    have hlog1 : ContinuousOn (fun u : ℝ => Real.log u) (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
      Real.continuousOn_log.comp continuousOn_id fun u hu => ne_of_gt (by linarith only [hu.1])
    have hlog2 : ContinuousOn (fun u : ℝ => Real.log (1 - u)) (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
      Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun u hu => ne_of_gt (by linarith only [hu.2])
    have hE_u : ∀ (c : ℝ), ContinuousOn (fun u => E (c * (3 * Real.log (T : ℝ) + Real.log u))) (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
      fun c => Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog1))))
    have hE_1u : ∀ (c : ℝ), ContinuousOn (fun u => E (c * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
      fun c => Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog2))))
    have hterm_r : ∀ r ∈ Finset.range (m + 1),
        (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w u * S_rW T (m - r) w (1 - u)) =
        ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
          w j * w k * ((wFn T ((T : ℝ) + j)) ^ r * (wFn T ((T : ℝ) + k)) ^ (m - r)) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      intro r _
      have hint_jk : ∀ j k : ℕ, IntervalIntegrable (fun u =>
            w j * w k * ((wFn T ((T : ℝ) + j)) ^ r * (wFn T ((T : ℝ) + k)) ^ (m - r)) *
              (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u))))) volume (1 / 8) (7 / 8) :=
        fun j k => (continuousOn_const.mul ((hwt.mul (hE_u _)).mul (hE_1u _))).intervalIntegrable_of_Icc (by norm_num)
      have hcongr : (∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w u * S_rW T (m - r) w (1 - u)) =
          ∫ u in (1 / 8 : ℝ)..(7 / 8), ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
            w j * w k * ((wFn T ((T : ℝ) + j)) ^ r * (wFn T ((T : ℝ) + k)) ^ (m - r)) *
              (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        unfold S_rW
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcongr, integral_finset_sum' (Finset.range T) (fun j _ =>
        intervalIntegrable_finset_sum' (Finset.range T) (fun k _ => hint_jk j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum' (Finset.range T) (fun k _ => hint_jk j k)]
      refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
    unfold midTermW
    rw [Finset.sum_congr rfl fun r hr => by rw [hterm_r r hr, Finset.mul_sum]]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbin : (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ m =
        ∑ r ∈ Finset.range (m + 1),
          ((Nat.choose m r : ℕ) : ℂ) * ((wFn T ((T : ℝ) + j)) ^ r * (wFn T ((T : ℝ) + k)) ^ (m - r)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbin, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hM_eq : ∀ M : ℕ,
      (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w j * w k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) -
      (∑ m ∈ Finset.range M, midTermW T m w) =
      ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        w j * w k * (((1 / ((1 : ℂ) + ((((T : ℝ) + j) + ((T : ℝ) + k) : ℝ) : ℂ) * Complex.I)) *
          (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
    intro M
    simp_rw [hmid_exp]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hswap : (∑ j ∈ Finset.range T, ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range T,
          w j * w k * (((1 / D0) * (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u))))) =
        ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
          w j * w k * (((1 / D0) * ∑ m ∈ Finset.range M, (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hj_mem : (T : ℝ) + (j : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
      ⟨by linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)],
       by have hlt : (j : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
          linarith only [hlt]⟩
    have hk_mem : (T : ℝ) + (k : ℝ) ∈ Set.Ico (T : ℝ) (2 * T) :=
      ⟨by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
       by have hlt : (k : ℝ) < (T : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
          linarith only [hlt]⟩
    unfold K_mid
    rw [← mul_sub, ← sub_mul, hgeom _ _ hj_mem hk_mem M]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrem_bd : ∀ M : ℕ,
      ‖(∑ m ∈ Finset.range M, midTermW T m w) -
        ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w j * w k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)‖ ≤
      ((T : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M) := by
    intro M
    rw [norm_sub_rev, hM_eq M]
    have hjk : ∀ j ∈ Finset.range T, ∀ k ∈ Finset.range T,
        ‖w j * w k * (((1 / ((1 : ℂ) + ((((T : ℝ) + j) + ((T : ℝ) + k) : ℝ) : ℂ) * Complex.I)) *
          (wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u))))‖ ≤
        4 * (1 / 3 : ℝ) ^ M := by
      intro j hj k hk
      have hj_lt : j < T := Finset.mem_range.mp hj
      have hk_lt : k < T := Finset.mem_range.mp hk
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_pow]
      have hwj : ‖w j‖ ≤ 1 := hw j hj_lt
      have hwk : ‖w k‖ ≤ 1 := hw k hk_lt
      have hden : (1 : ℝ) ≤ ‖(1 : ℂ) + ((((T : ℝ) + j) + ((T : ℝ) + k) : ℝ) : ℂ) * Complex.I‖ := by
        have h := norm_one_add_mul_I_ge (((T : ℝ) + j) + ((T : ℝ) + k))
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_of_nonneg (by linarith only [hT1, hj0, hk0])] at h
        linarith only [h, hT1, hj0, hk0]
      have hinv : 1 / ‖(1 : ℂ) + ((((T : ℝ) + j) + ((T : ℝ) + k) : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
        rw [div_le_one (by linarith only [hden])]; exact hden
      have hw_sum : ‖wFn T ((T : ℝ) + j) + wFn T ((T : ℝ) + k)‖ ≤ 1 / 3 := by
        have hjr : |(T : ℝ) + (j : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          have : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast hj_lt.le
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [abs_le]; constructor <;> linarith
        have hkr : |(T : ℝ) + (k : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          have : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk_lt.le
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          rw [abs_le]; constructor <;> linarith
        linarith only [norm_add_le (wFn T ((T : ℝ) + j)) (wFn T ((T : ℝ) + k)),
          norm_wFn_le hT hjr, norm_wFn_le hT hkr]
      have hint_bd : ‖∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (((T : ℝ) + j) * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (((T : ℝ) + k) * (3 * Real.log (T : ℝ) + Real.log (1 - u)))‖ ≤ 4 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) (fun u hu => by
          rw [Set.uIoc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at hu
          rw [norm_mul, norm_mul, norm_E, norm_E, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hpos : 0 < Real.sqrt (u * (1 - u)) :=
            Real.sqrt_pos.mpr (mul_pos (by linarith only [hu.1]) (by linarith only [hu.2]))
          have hge : 1 / 4 ≤ Real.sqrt (u * (1 - u)) := by
            rw [Real.le_sqrt (by norm_num) (by nlinarith only [hu.1, hu.2])]; nlinarith only [hu.1, hu.2]
          rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds u).1, div_le_iff₀ hpos]
          linarith only [(χ_bounds u).2, hge])).trans ?_
        norm_num
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hw_sum M
      have hm1 := mul_le_mul hwj hwk (norm_nonneg _) (by norm_num)
      rw [one_mul] at hm1
      have hm2 := mul_le_mul hinv hpow (by positivity) (by norm_num)
      rw [one_mul] at hm2
      have hm3 := mul_le_mul hm2 hint_bd (norm_nonneg _) (by positivity)
      have hm4 := mul_le_mul hm1 hm3 (by positivity) (by norm_num)
      linarith only [hm4, show 1 * ((1 / 3 : ℝ) ^ M * 4) = 4 * (1 / 3 : ℝ) ^ M by ring]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k hk => hjk j hj k hk)).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith only [show (T : ℝ) * ((T : ℝ) * (4 * (1 / 3 : ℝ) ^ M)) = ((T : ℝ) ^ 2 * 4) * (1 / 3 : ℝ) ^ M by ring]
  have hzero : Filter.Tendsto (fun M : ℕ => ((T : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    simpa using h1.const_mul ((T : ℝ) ^ 2 * 4)
  exact squeeze_zero (fun _ => norm_nonneg _) hrem_bd hzero

/-! ### Exact Parseval identity and change-of-variables L² bound -/

lemma integral_E_int_mul_pi (m : ℤ) (hm : m ≠ 0) :
    (∫ s in (-Real.pi)..Real.pi, E ((m : ℝ) * s)) = 0 := by
  have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hm_c : ((m : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hm_r) Complex.I_ne_zero
  have hderiv : ∀ s ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ => E ((m : ℝ) * x) / (Complex.I * ((m : ℝ) : ℂ))) (E ((m : ℝ) * s)) s := by
    intro s _
    unfold E
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (((m : ℝ) * x : ℝ) : ℂ)) (Complex.I * ((m : ℝ) : ℂ)) s := by
      have hid := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (m : ℂ)).const_mul Complex.I
      refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp only [Complex.ofRealCLM_apply]; push_cast; ring) |>.congr_deriv ?_
      simp
    have h2 := (h1.cexp).div_const (Complex.I * ((m : ℝ) : ℂ))
    refine h2.congr_deriv ?_
    have hm_c' : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm_r
    field_simp [Complex.I_ne_zero, hm_c']
  have hcont : Continuous (fun s : ℝ => E ((m : ℝ) * s)) := by unfold E; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hEq : E ((m : ℝ) * Real.pi) = E ((m : ℝ) * (-Real.pi)) := by
    have hdiff : E ((m : ℝ) * Real.pi) = E ((m : ℝ) * (-Real.pi)) * E ((m : ℝ) * (2 * Real.pi)) := by
      rw [← E_add]; congr 1; ring
    have h1 : E ((m : ℝ) * (2 * Real.pi)) = 1 := by
      unfold E
      have h : Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hdiff, h1, mul_one]
  rw [hEq, sub_self]

lemma parseval_trig_sum (T : ℕ) (c : ℕ → ℂ) :
    (∫ s in (-Real.pi)..Real.pi, ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * s)‖ ^ 2) =
      2 * Real.pi * ∑ j ∈ Finset.range T, ‖c j‖ ^ 2 := by
  have hexp : ∀ s : ℝ, ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * s)‖ ^ 2 =
      (∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        c j * starRingEnd ℂ (c k) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * s)).re := by
    intro s
    have hsq : ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * s)‖ ^ 2 =
        ((∑ j ∈ Finset.range T, c j * E ((j : ℝ) * s)) *
          starRingEnd ℂ (∑ k ∈ Finset.range T, c k * E ((k : ℝ) * s))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    have hconj : starRingEnd ℂ (E ((k : ℝ) * s)) = E (-((k : ℝ) * s)) := by
      unfold E; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [hconj]
    have hE : E ((j : ℝ) * s) * E (-((k : ℝ) * s)) = E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * s) := by
      rw [← E_add]; congr 1; push_cast; ring
    rw [← hE]; ring
  simp_rw [hexp]
  have hcont_jk : ∀ j k : ℕ, Continuous (fun s : ℝ => c j * starRingEnd ℂ (c k) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * s)) :=
    fun j k => continuous_const.mul (by unfold E; fun_prop)
  have hint_tot : IntervalIntegrable (fun s : ℝ => ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      c j * starRingEnd ℂ (c k) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * s)) volume (-Real.pi) Real.pi :=
    intervalIntegrable_finset_sum' (Finset.range T) fun j _ =>
      intervalIntegrable_finset_sum' (Finset.range T) fun k _ => (hcont_jk j k).intervalIntegrable _ _
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_tot
  change (∫ s in (-Real.pi)..Real.pi, Complex.reCLM _) = _
  rw [hre_comm]
  change (∫ s in (-Real.pi)..Real.pi, ∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
      c j * starRingEnd ℂ (c k) * E ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * s)).re = _
  rw [integral_finset_sum' (Finset.range T) fun j _ =>
    intervalIntegrable_finset_sum' (Finset.range T) fun k _ => (hcont_jk j k).intervalIntegrable _ _]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finset_sum' (Finset.range T) fun k _ => (hcont_jk j k).intervalIntegrable _ _, Complex.re_sum]
  rw [Finset.sum_eq_single j]
  · simp only [sub_self, Int.cast_zero, zero_mul, E_zero, mul_one,
      intervalIntegral.integral_const]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
  · intro k _ hkj
    rw [intervalIntegral.integral_const_mul, integral_E_int_mul_pi ((j : ℤ) - (k : ℤ)) (by omega),
        mul_zero, Complex.zero_re]
  · intro hnot; exact absurd hj hnot

lemma parseval_log_l2 (T : ℕ) (c : ℕ → ℂ) :
    (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * Real.log (1 + 2 * t))‖ ^ 2) ≤
      2 * Real.pi * ∑ j ∈ Finset.range T, ‖c j‖ ^ 2 := by
  set F : ℝ → ℝ := fun s => ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * s)‖ ^ 2
  set a : ℝ := -Real.log 4
  set b : ℝ := Real.log (7 / 4)
  have hF_cont : Continuous F := by
    dsimp only [F]
    refine ((continuous_finset_sum' (Finset.range T) fun j _ => continuous_const.mul (by unfold E; fun_prop)).norm).pow 2
  have hsub_eq : (∫ t in (-3 / 8 : ℝ)..(3 / 8), F (Real.log (1 + 2 * t))) =
      ∫ s in a..b, (Real.exp s / 2) * F s := by
    have hg : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => (Real.exp x - 1) / 2) (Real.exp s / 2) s := by
      intro s _
      exact (((Real.hasDerivAt_exp s).sub_const 1).div_const 2)
    have hg' : ContinuousOn (fun s : ℝ => Real.exp s / 2) (Set.uIcc a b) := by fun_prop
    have hf_cont : ContinuousOn (fun t : ℝ => F (Real.log (1 + 2 * t)))
        ((fun x : ℝ => (Real.exp x - 1) / 2) '' Set.uIcc a b) := by
      refine hF_cont.continuousOn.comp (Real.continuousOn_log.comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun t ht => ?_) (Set.mapsTo_univ _ _)
      rcases ht with ⟨s, _, rfl⟩
      have : 1 + 2 * ((Real.exp s - 1) / 2) = Real.exp s := by ring
      rw [this]; exact (Real.exp_pos s).ne'
    have hch := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
      (f := fun x => (Real.exp x - 1) / 2) (f' := fun x => Real.exp x / 2)
      (g := fun t => F (Real.log (1 + 2 * t))) hg hg' hf_cont
    have ha_val : (Real.exp a - 1) / 2 = -3 / 8 := by
      dsimp only [a]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hb_val : (Real.exp b - 1) / 2 = 3 / 8 := by
      dsimp only [b]; rw [Real.exp_log (by norm_num)]; norm_num
    rw [ha_val, hb_val] at hch
    rw [← hch]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [Function.comp_apply]
    have h1 : 1 + 2 * ((Real.exp s - 1) / 2) = Real.exp s := by ring
    rw [h1, Real.log_exp, mul_comm]
  have ha_le_b : a ≤ b := by
    dsimp only [a, b]
    have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (7 / 4) := Real.log_nonneg (by norm_num)
    linarith only [h1, h2]
  have hpi_a : -Real.pi ≤ a := by
    dsimp only [a]
    have h4 : Real.log 4 ≤ 3 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h3]
    linarith only [h4, Real.pi_gt_three]
  have hb_pi : b ≤ Real.pi := by
    dsimp only [b]
    have h7 : Real.log (7 / 4) ≤ 1 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 4)]
      linarith only [Real.add_one_le_exp (1 : ℝ)]
    linarith only [h7, Real.pi_gt_three]
  have h1 : (∫ s in a..b, (Real.exp s / 2) * F s) ≤ ∫ s in a..b, F s := by
    refine intervalIntegral.integral_mono_on ha_le_b
      (((Real.continuous_exp.div_const 2).mul hF_cont).intervalIntegrable a b)
      (hF_cont.intervalIntegrable a b) fun s hs => ?_
    have hexp : Real.exp s / 2 ≤ 1 := by
      have hle : Real.exp s ≤ Real.exp b := Real.exp_le_exp.mpr hs.2
      have hbv : Real.exp b = 7 / 4 := Real.exp_log (by norm_num)
      linarith only [hle, hbv]
    have hFnn : 0 ≤ F s := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_right hexp hFnn
    linarith only [hm]
  have h2 : (∫ s in a..b, F s) ≤ ∫ s in (-Real.pi)..Real.pi, F s := by
    have hi1 : IntervalIntegrable F volume (-Real.pi) a := hF_cont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable F volume a b := hF_cont.intervalIntegrable _ _
    have hi3 : IntervalIntegrable F volume b Real.pi := hF_cont.intervalIntegrable _ _
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ s in (-Real.pi)..a, F s := intervalIntegral.integral_nonneg hpi_a fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ ∫ s in b..Real.pi, F s := intervalIntegral.integral_nonneg hb_pi fun _ _ => sq_nonneg _
    linarith only [hsp, hsp2, hnn1, hnn3]
  calc
    (∫ t in (-3 / 8 : ℝ)..(3 / 8), F (Real.log (1 + 2 * t)))
      = ∫ s in a..b, (Real.exp s / 2) * F s := hsub_eq
    _ ≤ ∫ s in a..b, F s := h1
    _ ≤ ∫ s in (-Real.pi)..Real.pi, F s := h2
    _ = 2 * Real.pi * ∑ j ∈ Finset.range T, ‖c j‖ ^ 2 := parseval_trig_sum T c

/-! ### Support count and m >= 1 bound for the resonant weight w_neg -/

lemma psi_support_card_le {T : ℕ} (hT : (10 : ℝ) ^ 20 ≤ (T : ℝ)) :
    (((Finset.range T).filter fun j : ℕ => ψ ((j : ℝ) / (T : ℝ)) ≠ 0).card : ℝ) ≤ (3 / 10000 : ℝ) * (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  set lo : ℕ := ⌊(1 / 2 - 1 / 10000 : ℝ) * (T : ℝ)⌋₊
  set hi : ℕ := ⌈(1 / 2 + 1 / 10000 : ℝ) * (T : ℝ)⌉₊
  have hsub : ((Finset.range T).filter fun j : ℕ => ψ ((j : ℝ) / (T : ℝ)) ≠ 0) ⊆ Finset.Icc lo hi := by
    intro j hj
    have hne : ψ ((j : ℝ) / (T : ℝ)) ≠ 0 := (Finset.mem_filter.mp hj).2
    have habs : |(j : ℝ) / (T : ℝ) - 1 / 2| < 1 / 10000 := by
      by_contra hge
      push Not at hge
      exact hne (ψ_eq_zero_of_abs hge)
    have h1 := (abs_lt.mp habs).1
    have h2 := (abs_lt.mp habs).2
    have hj_lo : (1 / 2 - 1 / 10000 : ℝ) * (T : ℝ) ≤ (j : ℝ) := by
      rw [lt_sub_iff_add_lt] at h1
      have hm := mul_le_mul_of_nonneg_right h1.le hTpos.le
      rw [div_mul_cancel₀ _ hTpos.ne'] at hm
      linarith only [hm]
    have hj_hi : (j : ℝ) ≤ (1 / 2 + 1 / 10000 : ℝ) * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (show (j : ℝ) / (T : ℝ) ≤ 1 / 2 + 1 / 10000 by linarith only [h2]) hTpos.le
      rw [div_mul_cancel₀ _ hTpos.ne'] at hm
      exact hm
    rw [Finset.mem_Icc]
    exact ⟨Nat.floor_le_of_le hj_lo, (Nat.cast_le (α := ℝ)).mp (hj_hi.trans (Nat.le_ceil _))⟩
  have hcard : (((Finset.range T).filter fun j : ℕ => ψ ((j : ℝ) / (T : ℝ)) ≠ 0).card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    exact_mod_cast h1
  have hlo_ge : (1 / 2 - 1 / 10000 : ℝ) * (T : ℝ) - 1 < (lo : ℝ) := Nat.sub_one_lt_floor _
  have hhi_le : (hi : ℝ) < (1 / 2 + 1 / 10000 : ℝ) * (T : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo_le : lo ≤ hi + 1 := by
    have : (lo : ℝ) ≤ (hi : ℝ) + 1 := by
      dsimp only [lo, hi]
      linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 / 2 - 1 / 10000 : ℝ) * (T : ℝ)), Nat.le_ceil ((1 / 2 + 1 / 10000 : ℝ) * (T : ℝ)), hTpos]
    exact_mod_cast this
  rw [Nat.cast_sub hlo_le, Nat.cast_add, Nat.cast_one] at hcard
  have h3 : (3 : ℝ) ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
    linarith only [hT, (by norm_num : (3 : ℝ) ≤ (1 / 10000 : ℝ) * (10 : ℝ) ^ 20)]
  linarith only [hcard, hlo_ge, hhi_le, h3]

lemma resonant_mge1_bound {T : ℕ} (hT100 : 100 ≤ T) (hT_big : (10 : ℝ) ^ 20 ≤ (T : ℝ)) :
    let ω : ℝ := 3 * Real.log (T : ℝ) - Real.log 2
    let w_neg : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * E (-(ω * (j : ℝ)))
    ‖(∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T, w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) -
      midTermW T 0 w_neg‖ ≤ 2 / 10 ^ 7 := by
  intro ω w_neg
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 20)]
  have hw_bd : ∀ j < T, ‖w_neg j‖ ≤ 1 := by
    intro j _; dsimp only [w_neg]
    rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _)]
    exact ψ_le_one _
  have hSr_l2 : ∀ r : ℕ,
      (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_rW T r w_neg (1 / 2 + t)‖ ^ 2) ≤
        (2 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ (2 * r) := by
    intro r
    let c : ℕ → ℂ := fun j => (ψ ((j : ℝ) / (T : ℝ)) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r
    have hnorm_eq : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
        ‖S_rW T r w_neg (1 / 2 + t)‖ ^ 2 = ‖∑ j ∈ Finset.range T, c j * E ((j : ℝ) * Real.log (1 + 2 * t))‖ ^ 2 := by
      intro t ht
      have hlog : 3 * Real.log (T : ℝ) + Real.log (1 / 2 + t) = ω + Real.log (1 + 2 * t) := by
        have hpos : 0 < 1 + 2 * t := by linarith only [ht.1]
        rw [show (1 / 2 : ℝ) + t = (1 + 2 * t) / 2 by ring, Real.log_div hpos.ne' (by norm_num)]; dsimp only [ω]; ring
      have hfac : S_rW T r w_neg (1 / 2 + t) =
          E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * ∑ j ∈ Finset.range T, c j * E ((j : ℝ) * Real.log (1 + 2 * t)) := by
        unfold S_rW
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [w_neg, c]
        rw [hlog]
        have hE : E (-(ω * (j : ℝ))) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t))) =
            E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * E ((j : ℝ) * Real.log (1 + 2 * t)) := by
          rw [← E_add, ← E_add]; congr 1; ring
        calc
          ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * E (-(ω * (j : ℝ))) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
              E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t)))
            = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
                (E (-(ω * (j : ℝ))) * E (((T : ℝ) + (j : ℝ)) * (ω + Real.log (1 + 2 * t)))) := by ring
          _ = ((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r *
                (E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) * E ((j : ℝ) * Real.log (1 + 2 * t))) := by rw [hE]
          _ = E ((T : ℝ) * (ω + Real.log (1 + 2 * t))) *
                (((ψ ((j : ℝ) / (T : ℝ)) : ℝ) : ℂ) * (wFn T ((T : ℝ) + (j : ℝ))) ^ r * E ((j : ℝ) * Real.log (1 + 2 * t))) := by ring
      rw [hfac, norm_mul, norm_E, one_mul]
    rw [intervalIntegral.integral_congr fun t ht => hnorm_eq t (by rwa [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht)]
    refine (parseval_log_l2 T c).trans ?_
    have hsum_c : (∑ j ∈ Finset.range T, ‖c j‖ ^ 2) ≤ (3 / 10000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ (2 * r) := by
      have hfilt : (∑ j ∈ Finset.range T, ‖c j‖ ^ 2) =
          ∑ j ∈ (Finset.range T).filter (fun j : ℕ => ψ ((j : ℝ) / (T : ℝ)) ≠ 0), ‖c j‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hne
        · rfl
        · push Not at hne; dsimp only [c]; rw [hne, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow (by norm_num)]
      rw [hfilt]
      have hpt : ∀ j ∈ (Finset.range T).filter (fun j : ℕ => ψ ((j : ℝ) / (T : ℝ)) ≠ 0),
          ‖c j‖ ^ 2 ≤ (1 / 30000 : ℝ) ^ (2 * r) := by
        intro j hj
        have hne : ψ ((j : ℝ) / (T : ℝ)) ≠ 0 := (Finset.mem_filter.mp hj).2
        have habs : |(j : ℝ) / (T : ℝ) - 1 / 2| < 1 / 10000 := by
          by_contra hge; push Not at hge; exact hne (ψ_eq_zero_of_abs hge)
        have hrad : |(T : ℝ) + (j : ℝ) - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
          have hrew : (T : ℝ) + (j : ℝ) - (3 / 2 : ℝ) * (T : ℝ) = ((j : ℝ) / (T : ℝ) - 1 / 2) * (T : ℝ) := by
            field_simp [hTpos.ne']; ring
          rw [hrew, abs_mul, abs_of_pos hTpos]
          exact mul_le_mul_of_nonneg_right habs.le hTpos.le
        have hw1 : ‖wFn T ((T : ℝ) + (j : ℝ))‖ ≤ 1 / 30000 := by
          have h := norm_wFn_le hT100 hrad
          linarith only [h, show (1 / 10000 : ℝ) / 3 = 1 / 30000 by norm_num]
        dsimp only [c]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ_nonneg _), mul_pow, ← pow_mul, mul_comm r 2]
        have hψ2 : ψ ((j : ℝ) / (T : ℝ)) ^ 2 ≤ 1 := by
          have h := pow_le_pow_left₀ (ψ_nonneg ((j : ℝ) / (T : ℝ))) (ψ_le_one ((j : ℝ) / (T : ℝ))) 2
          linarith only [h]
        have hpw := pow_le_pow_left₀ (norm_nonneg _) hw1 (2 * r)
        have hm := mul_le_mul hψ2 hpw (by positivity) (by norm_num)
        linarith only [hm]
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (psi_support_card_le hT_big) (by positivity)
    have h2pi : 2 * Real.pi * ((3 / 10000 : ℝ) * (T : ℝ)) ≤ (2 / 1000 : ℝ) * (T : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith only [hpi, hTpos]
    have hm1 := mul_le_mul_of_nonneg_left hsum_c (by positivity : 0 ≤ 2 * Real.pi)
    have hm2 := mul_le_mul_of_nonneg_right h2pi (by positivity : 0 ≤ (1 / 30000 : ℝ) ^ (2 * r))
    linarith only [hm1, hm2,
      show 2 * Real.pi * ((3 / 10000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ (2 * r)) =
        (2 * Real.pi * ((3 / 10000 : ℝ) * (T : ℝ))) * (1 / 30000 : ℝ) ^ (2 * r) by ring]
  have hmid_bd : ∀ m : ℕ, 1 ≤ m → ‖midTermW T m w_neg‖ ≤ (8 / 3000 : ℝ) * (1 / 15000 : ℝ) ^ m := by
    intro m _
    unfold midTermW
    rw [norm_mul, norm_div, norm_one]
    have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ)); rwa [abs_of_pos (by positivity)] at h
    have hinv : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (3 * (T : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hsum_le :
        ‖∑ r ∈ Finset.range (m + 1), ((Nat.choose m r : ℕ) : ℂ) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_neg u * S_rW T (m - r) w_neg (1 - u)‖ ≤
          (8 / 1000 : ℝ) * (T : ℝ) * (1 / 15000 : ℝ) ^ m := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ‖((Nat.choose m r : ℕ) : ℂ) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_neg u * S_rW T (m - r) w_neg (1 - u)‖ ≤
            (Nat.choose m r : ℝ) * ((8 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ m) := by
        intro r hr
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsub :
            (∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_neg u * S_rW T (m - r) w_neg (1 - u)) =
            ∫ t in (-3 / 8 : ℝ)..(3 / 8),
              ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
                S_rW T r w_neg (1 / 2 + t) * S_rW T (m - r) w_neg (1 / 2 - t) := by
          have h := intervalIntegral.integral_comp_add_left
            (fun u => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_rW T r w_neg u * S_rW T (m - r) w_neg (1 - u))
            (1 / 2 : ℝ) (a := -3 / 8) (b := 3 / 8)
          rw [show (1 / 2 : ℝ) + -3 / 8 = 1 / 8 by norm_num,
              show (1 / 2 : ℝ) + 3 / 8 = 7 / 8 by norm_num] at h
          rw [← h]; refine intervalIntegral.integral_congr fun t _ => by rw [show 1 - (1 / 2 + t) = 1 / 2 - t by ring]
        rw [hsub]
        have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
          Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn fun t ht => ne_of_gt (by linarith only [ht.1])
        have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 / 2 - t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
          Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn fun t ht => ne_of_gt (by linarith only [ht.2])
        have hSp : ContinuousOn (fun t => ‖S_rW T r w_neg (1 / 2 + t)‖) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
          refine (continuousOn_finset_sum' (Finset.range T) fun j _ => continuousOn_const.mul ?_).norm
          unfold E; exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlogp))))
        have hSm : ContinuousOn (fun t => ‖S_rW T (m - r) w_neg (1 / 2 - t)‖) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
          refine (continuousOn_finset_sum' (Finset.range T) fun j _ => continuousOn_const.mul ?_).norm
          unfold E; exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlogm))))
        have hint_rhs : IntervalIntegrable (fun t => 4 * (‖S_rW T r w_neg (1 / 2 + t)‖ * ‖S_rW T (m - r) w_neg (1 / 2 - t)‖))
            volume (-3 / 8) (3 / 8) := ((hSp.mul hSm).const_mul 4).intervalIntegrable_of_Icc (by norm_num)
        refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)
          (Filter.Eventually.of_forall fun t ht => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
              Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))
            have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
              rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2])]; nlinarith only [ht.1, ht.2]
            have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
              rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
              linarith only [(χ_bounds (1 / 2 + t)).2, hge]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hwt (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          hint_rhs).trans ?_
        rw [intervalIntegral.integral_const_mul]
        have hcs := intervalIntegral_cauchy_schwarz (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8) hSp hSm
        have hneg_eq : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_rW T (m - r) w_neg (1 / 2 - t)‖ ^ 2) =
            ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_rW T (m - r) w_neg (1 / 2 + t)‖ ^ 2 := by
          have h := intervalIntegral.integral_comp_neg (fun t => ‖S_rW T (m - r) w_neg (1 / 2 + t)‖ ^ 2)
            (a := -3 / 8) (b := 3 / 8)
          rw [show -(-3 / 8 : ℝ) = 3 / 8 by norm_num, show -(3 / 8 : ℝ) = -3 / 8 by norm_num] at h
          rw [← h]; refine intervalIntegral.integral_congr fun t _ => by rw [show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring]
        rw [hneg_eq] at hcs
        have hnn2 : 0 ≤ ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_rW T (m - r) w_neg (1 / 2 + t)‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        have hprod := hcs.trans (mul_le_mul (hSr_l2 r) (hSr_l2 (m - r)) hnn2 (by positivity))
        have hpow_eq : (1 / 30000 : ℝ) ^ (2 * r) * (1 / 30000 : ℝ) ^ (2 * (m - r)) = ((1 / 30000 : ℝ) ^ m) ^ 2 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        have hsq : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_rW T r w_neg (1 / 2 + t)‖ * ‖S_rW T (m - r) w_neg (1 / 2 - t)‖) ^ 2 ≤
            ((2 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ m) ^ 2 := by
          refine hprod.trans (le_of_eq ?_)
          have : ((2 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ (2 * r)) *
              ((2 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ (2 * (m - r))) =
              ((2 / 1000 : ℝ) * (T : ℝ)) ^ 2 * ((1 / 30000 : ℝ) ^ (2 * r) * (1 / 30000 : ℝ) ^ (2 * (m - r))) := by ring
          rw [this, hpow_eq]; ring
        have hlin := le_of_sq_le_sq hsq (by positivity)
        have hm4 := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [hm4, show 4 * ((2 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ m) =
          (8 / 1000 : ℝ) * (T : ℝ) * (1 / 30000 : ℝ) ^ m by ring]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hbin : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
      rw [hbin]
      have hpow2 : (2 : ℝ) ^ m * (1 / 30000 : ℝ) ^ m = (1 / 15000 : ℝ) ^ m := by
        rw [← mul_pow]; congr 1; norm_num
      exact le_of_eq (by rw [← hpow2]; ring)
    have hm := mul_le_mul hinv hsum_le (norm_nonneg _) (by positivity)
    have heq : 1 / (3 * (T : ℝ)) * ((8 / 1000 : ℝ) * (T : ℝ) * (1 / 15000 : ℝ) ^ m) =
        (8 / 3000 : ℝ) * (1 / 15000 : ℝ) ^ m := by field_simp [hTpos.ne']; ring
    linarith only [hm, heq]
  have htend := sum_K_mid_weighted_tendsto hT100 w_neg hw_bd
  have htend_sub : Filter.Tendsto
      (fun M : ℕ => ‖(∑ m ∈ Finset.range (M + 1), midTermW T m w_neg) - midTermW T 0 w_neg‖)
      Filter.atTop (nhds ‖(∑ j ∈ Finset.range T, ∑ k ∈ Finset.range T,
        w_neg j * w_neg k * K_mid T ((T : ℝ) + j) ((T : ℝ) + k)) - midTermW T 0 w_neg‖) :=
    ((htend.comp (Filter.tendsto_add_atTop_nat 1)).sub_const (midTermW T 0 w_neg)).norm
  refine le_of_tendsto htend_sub (Filter.Eventually.of_forall fun M => ?_)
  have hsplit : (∑ m ∈ Finset.range (M + 1), midTermW T m w_neg) - midTermW T 0 w_neg =
      ∑ k ∈ Finset.range M, midTermW T (k + 1) w_neg := by
    rw [Finset.sum_range_succ', add_sub_cancel_right]
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hmid_bd (k + 1) (by omega)).trans ?_)
  have hrew : (∑ k ∈ Finset.range M, (8 / 3000 : ℝ) * (1 / 15000 : ℝ) ^ (k + 1)) =
      ((8 / 3000 : ℝ) * (1 / 15000 : ℝ)) * ∑ k ∈ Finset.range M, (1 / 15000 : ℝ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']; ring
  rw [hrew, geom_sum_eq (by norm_num : (1 / 15000 : ℝ) ≠ 1)]
  have h1 : ((1 / 15000 : ℝ) ^ M - 1) / (1 / 15000 - 1) ≤ 1 / (1 - 1 / 15000) := by
    have hpow_nn : (0 : ℝ) ≤ (1 / 15000 : ℝ) ^ M := by positivity
    rw [show ((1 / 15000 : ℝ) ^ M - 1) / (1 / 15000 - 1) = (1 - (1 / 15000 : ℝ) ^ M) / (1 - 1 / 15000) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hpow_nn]) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (8 / 3000 : ℝ) * (1 / 15000 : ℝ))
  linarith only [hm, (by norm_num : (8 / 3000 : ℝ) * (1 / 15000 : ℝ) * (1 / (1 - 1 / 15000)) ≤ 2 / 10 ^ 7)]

end

end Conjectures.TriangleLogSaving.Mbr15Proof
