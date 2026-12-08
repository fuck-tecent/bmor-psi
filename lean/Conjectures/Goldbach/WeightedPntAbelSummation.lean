import Mathlib

namespace GbD28WpntAbel

open Filter Topology Finset

theorem abel_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ range (N + 1), (m : ℝ) * g m =
      (N : ℝ) * ∑ m ∈ range (N + 1), g m - ∑ k ∈ range N, ∑ m ∈ range (k + 1), g m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun m => (m : ℝ) * g m) (N + 1), ih,
      Finset.sum_range_succ g (N + 1), Finset.sum_range_succ (fun k => ∑ m ∈ range (k + 1), g m) N]
    push_cast
    ring

theorem ioc_filter_sub (h : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ p ∈ (Ioc A B).filter Nat.Prime, h p =
      ∑ p ∈ (range (B + 1)).filter Nat.Prime, h p - ∑ p ∈ (range (A + 1)).filter Nat.Prime, h p := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc,
    Finset.sum_Ico_eq_sub _ (by omega)]

theorem sum_id_two (N : ℕ) : (∑ m ∈ range N, (m : ℝ)) * 2 = (N : ℝ) ^ 2 - N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem sum_id_ge (N : ℕ) : (N : ℝ) - 1 ≤ ∑ m ∈ range N, (m : ℝ) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ]
    have : 0 ≤ ∑ m ∈ range N, (m : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg i)
    push_cast
    linarith

theorem comp_floor (F : ℕ → ℝ) (L c : ℝ) (k : ℕ) (hc : 0 < c)
    (hF : Tendsto (fun N : ℕ => F N / (N : ℝ) ^ k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => F ⌊c * (n : ℝ)⌋₊ / (n : ℝ) ^ k) atTop (𝓝 (L * c ^ k)) := by
  have h1 : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h2 : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have h3 := (hF.comp h1).mul (h2.pow k)
  refine h3.congr' ?_
  filter_upwards [h1.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hB hn
  have hB' : (⌊c * (n : ℝ)⌋₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌊c * (n : ℝ)⌋₊ := by exact_mod_cast hB
    linarith
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Function.comp]
  rw [div_pow]
  field_simp


noncomputable def tt (m : ℕ) : ℝ := ∑ p ∈ (range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)

noncomputable def gg (N : ℕ) : ℝ := (N : ℝ) * tt N - ∑ k ∈ range N, tt k

theorem tt_lim
    (H : Tendsto (fun x : ℝ => (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)) / x)
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => tt N / (N : ℝ) ^ 1) atTop (𝓝 1) := by
  have h := H.comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards with N
  simp [tt, Nat.floor_natCast]

theorem gg_lim
    (H : Tendsto (fun x : ℝ => (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)) / x)
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => gg N / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have L1 := tt_lim H
  have hr : (fun m : ℕ => tt m - m) =o[atTop] (fun m : ℕ => (m : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 : Tendsto (fun m : ℕ => tt m / (m : ℝ) ^ 1 - 1) atTop (𝓝 (1 - 1)) := L1.sub_const 1
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm' : (m : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with m hm h
      exfalso
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  have hgrow : Tendsto (fun N : ℕ => ∑ m ∈ range N, (m : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono sum_id_ge ?_
    exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have hs := hr.sum_range (fun m => Nat.cast_nonneg m) hgrow
  have hO : (fun N : ℕ => ∑ m ∈ range N, (m : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with N
    have h0 : 0 ≤ ∑ m ∈ range N, (m : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg i)
    have h2 := sum_id_two N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h4 := (hs.trans_isBigO hO).tendsto_div_nhds_zero
  have h5 : Tendsto (fun N : ℕ => (∑ m ∈ range N, (m : ℝ)) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h6 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) - 1 / 2 * (1 / (N : ℝ))) atTop
        (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2))
    rw [mul_zero, sub_zero] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2 := sum_id_two N
    field_simp
    linarith
  have h7 := L1.sub (h5.add h4)
  have e : (1 : ℝ) - (1 / 2 + 0) = 1 / 2 := by norm_num
  rw [e] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [gg, Finset.sum_sub_distrib]
  field_simp
  ring


theorem plogp_eq (N : ℕ) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, (p : ℝ) * Real.log (p : ℝ) = gg N := by
  have h := abel_range (fun m => if m.Prime then Real.log (m : ℝ) else 0) N
  simp only [gg, tt, Finset.sum_filter]
  rw [← h]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mul_ite, mul_zero]

theorem part1
    (H : Tendsto (fun x : ℝ => (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ)) / x)
      atTop (𝓝 1))
    (u v α β : ℝ) (hu : 0 < u) (huv : u < v) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) ^ 2)) *
      ∑ p ∈ (Ioc ⌊u * (n : ℝ)⌋₊ ⌊v * (n : ℝ)⌋₊).filter Nat.Prime,
        (α * (p : ℝ) + β * (n : ℝ)) * Real.log (p : ℝ))
      atTop (𝓝 ((α / 2) * (v ^ 2 - u ^ 2) + β * (v - u))) := by
  have hv : 0 < v := hu.trans huv
  have GA := comp_floor gg (1 / 2) u 2 hu (gg_lim H)
  have GB := comp_floor gg (1 / 2) v 2 hv (gg_lim H)
  have TA := comp_floor tt 1 u 1 hu (tt_lim H)
  have TB := comp_floor tt 1 v 1 hv (tt_lim H)
  have hlim := ((GB.sub GA).const_mul α).add ((TB.sub TA).const_mul β)
  have e : α * (1 / 2 * v ^ 2 - 1 / 2 * u ^ 2) + β * (1 * v ^ 1 - 1 * u ^ 1) =
      (α / 2) * (v ^ 2 - u ^ 2) + β * (v - u) := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hAB : ⌊u * (n : ℝ)⌋₊ ≤ ⌊v * (n : ℝ)⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv.le (Nat.cast_nonneg n))
  have hsplit : ∀ p : ℕ, (α * (p : ℝ) + β * (n : ℝ)) * Real.log (p : ℝ) =
      α * ((p : ℝ) * Real.log (p : ℝ)) + β * (n : ℝ) * Real.log (p : ℝ) := fun p => by ring
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ioc_filter_sub _ _ _ hAB, ioc_filter_sub _ _ _ hAB, plogp_eq, plogp_eq]
  simp only [tt]
  field_simp

theorem part2 :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Icc 2 (Nat.log 2 n),
      ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (p : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_two, Real.sqrt_eq_rpow]
  have hC := (hlog.comp tendsto_natCast_atTop_atTop).const_mul (2 / Real.log 2)
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards with n
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hinner : ∀ k ∈ Icc 2 (Nat.log 2 n),
        ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (p : ℝ) ≤
          ((Nat.sqrt n : ℝ) + 1) * Real.log (n : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub : (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n) ⊆
          range (Nat.sqrt n + 1) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        have hp0 : 0 < p := hp.2.1.pos
        have h2 : p ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right hp0 hk.1) hp.2.2
        have := Nat.le_sqrt'.mpr h2
        omega
      calc ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (p : ℝ)
          ≤ ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (n : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
            have hpn : (p : ℝ) ≤ n := by exact_mod_cast (by omega : p ≤ n)
            exact Real.log_le_log hp0 hpn
        _ = (((range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n)).card : ℝ) *
              Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Nat.sqrt n : ℝ) + 1) * Real.log (n : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hlogn
            have := Finset.card_le_card hsub
            rw [Finset.card_range] at this
            exact_mod_cast this
    have hsum := Finset.sum_le_card_nsmul _ _ _ hinner
    rw [nsmul_eq_mul] at hsum
    have hcard : (((Icc 2 (Nat.log 2 n)).card : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [Nat.card_Icc, le_div_iff₀ hl2]
      have h1 : ((Nat.log 2 n + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
        exact_mod_cast (by omega : Nat.log 2 n + 1 - 2 ≤ Nat.log 2 n)
      have h2 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have hp : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        have := Real.log_le_log (by positivity) hp
        rwa [Real.log_pow] at this
      calc ((Nat.log 2 n + 1 - 2 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h1 hl2.le
        _ ≤ Real.log (n : ℝ) := h2
    have hsq : (Nat.sqrt n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := Real.nat_sqrt_le_real_sqrt (a := n)
      have h2 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      linarith
    have hS : ∑ k ∈ Icc 2 (Nat.log 2 n),
        ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (p : ℝ) ≤
          (Real.log (n : ℝ) / Real.log 2) * ((2 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ)) := by
      refine hsum.trans ?_
      apply mul_le_mul hcard (mul_le_mul_of_nonneg_right hsq hlogn) (by positivity)
      positivity
    have hsn : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (1 / (n : ℝ)) * ∑ k ∈ Icc 2 (Nat.log 2 n),
        ∑ p ∈ (range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n), Real.log (p : ℝ)
        ≤ (1 / (n : ℝ)) *
          ((Real.log (n : ℝ) / Real.log 2) * ((2 * Real.sqrt (n : ℝ)) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 / Real.log 2 * (Real.log (n : ℝ) ^ 2 / Real.sqrt (n : ℝ)) := by
          field_simp
          linear_combination (Real.log (n : ℝ) ^ 2) * hsn

end GbD28WpntAbel

theorem Conjectures.Goldbach.WeightedPntAbelSummation : (let θ : ℝ → ℝ := fun x => Finset.sum ((Finset.range (Nat.floor x + 1)).filter Nat.Prime) (fun p => Real.log (p : ℝ)); Filter.Tendsto (fun x : ℝ => θ x / x) Filter.atTop (nhds 1) → (∀ (u v α β : ℝ), 0 < u → u < v → Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) ^ 2)) * Finset.sum ((Finset.Ioc (Nat.floor (u * (n : ℝ))) (Nat.floor (v * (n : ℝ)))).filter Nat.Prime) (fun p => (α * (p : ℝ) + β * (n : ℝ)) * Real.log (p : ℝ))) Filter.atTop (nhds ((α / 2) * (v ^ 2 - u ^ 2) + β * (v - u)))) ∧ Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Finset.sum (Finset.Icc 2 (Nat.log 2 n)) (fun k => Finset.sum ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ p ^ k ≤ n)) (fun p => Real.log (p : ℝ)))) Filter.atTop (nhds 0)) := by
  intro θ H
  exact ⟨fun u v α β hu huv => GbD28WpntAbel.part1 H u v α β hu huv, GbD28WpntAbel.part2⟩
