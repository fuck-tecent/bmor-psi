import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.RelaxedGood

section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus.RemFreq
open Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_energy_ranges_rel :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4ScaleRel H N Q D R →
      2 * r4ZeroE H N ≤ N ∧ 4 * (Q * D) ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r4_zero_scales_rel, eventually_gt_atTop 0,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1 / 1000000 : ℝ) by norm_num)).eventually_ge_atTop 4)]
    with H hs hH hu P M N Q D R B A hp h
  change 4 ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) at hu
  have hn := hp.short
  have h₀ := (hs N Q D R (by omega) hp.exponent h).1
  have h₁ : Q * D * r4ZeroE H N * 4 ≤ N :=
    by exact_mod_cast (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₀
  have h₂ := Nat.le_mul_of_pos_left (r4ZeroE H N) (Nat.mul_pos h.qpos h.dpos)
  have h₃ := Nat.le_mul_of_pos_right (Q * D) (r4_zero_e_pos hH N)
  have h₄ := (Nat.le_mul_of_pos_left N (by have := hp.order; omega : 0 < M)).trans hp.upper
  constructor <;> omega

theorem r5_pp_bound_rel : R5BoundRel r5PPcost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r5_energy_ranges_rel, ht.eventually r4_zero_scales_rel,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2, ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J + a)
      (C := 1) (η := 1 / 1000000) (by norm_num) (by norm_num)),
    ht.eventually (r6_box_mn_large P)] with k h₁ h₂ h₃ h₄ h₅ hmn
  intro H M N B A hp Q D R hs ell hℓ
  have hL : 2 ≤ Real.log H := h₃
  have hL₀ : 0 < Real.log H := by linarith
  have hH : 0 < H := h₄
  obtain ⟨hEN, hqd⟩ := h₁ P M N Q D R B A hp hs
  have hrH := (h₂ N Q D R (by have := hp.short; omega) hp.exponent hs).2
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have htotal : r5PPcost H M N Q D R A ell ≤ (N : ℝ) ^ 2 / ((Q : ℝ) * D) * (Real.log H) ^ r5PPPow J := by
    let f (q d : ℕ) := ((q * d).divisors.card : ℝ) ^ (2 * J + 3) / ((Q : ℝ) * D) ^ 2
    let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
    let c := (Real.log H) ^ (2 + 2 * r4ZeroLoss J)
    have hc : 0 ≤ c := by unfold c; positivity
    have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
    have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
    refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
      (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
    · rw [r5PPcost, r5Sum, sum_mul]
      refine sum_le_sum fun q hq => ?_
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      rw [mul_sum (a := c), mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
        (filter_subset (fun e => (q * d).Coprime e) (r4Aux H N))
        (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
      exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hL hM hY hq hd (mem_filter.mp he).1
    · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hL)
        (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hL hEN) hc)
        (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
      unfold c r5PPPow
      rw [pow_add (Real.log H) ((1 + r4EnergyPow (J + 2)) + (2 + 2 * r4ZeroLoss J)) 530,
        pow_add (Real.log H) (1 + r4EnergyPow (J + 2)) (2 + 2 * r4ZeroLoss J)]
      ring
  have hMbig : (H : ℝ) ^ (1 / 1000000 : ℝ) ≤ M := by
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hNle : (N : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) := hp.half
    have hMN : (H : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) * M * N := by
      simpa only [r6BoxU] using hmn M N B A hp
    have hMlow : (H : ℝ) ^ (1 / 2 - 1 / 1000000 : ℝ) ≤ M := by
      have hpos : (0 : ℝ) < H := by exact_mod_cast hH
      have hdiv : (H : ℝ) ^ (1 / 2 - 1 / 1000000 : ℝ) * ((H : ℝ) ^ (1 / 1000000 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) = H := by
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
      have hmul : (H : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) * M * (H : ℝ) ^ (1 / 2 : ℝ) :=
        hMN.trans (mul_le_mul_of_nonneg_left hNle (by positivity))
      exact le_of_mul_le_mul_right (hdiv.le.trans (hmul.trans_eq (by ring)))
        (mul_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hpos _))
    exact (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)).trans hMlow
  have hlog : (Real.log H) ^ r5PPPow J * (Real.log H) ^ a ≤ M := by
    change 1 * (Real.log H) ^ (r5PPPow J + a) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) at h₅
    rw [one_mul, pow_add] at h₅
    exact h₅.trans hMbig
  refine htotal.trans ?_
  unfold r4V0
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hs.qpos
  have hD : (0 : ℝ) < D := by exact_mod_cast hs.dpos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (Q : ℝ) * D * (Real.log H) ^ a)]
  calc
    (N : ℝ) ^ 2 * (Real.log H) ^ r5PPPow J / ((Q : ℝ) * D) * ((Q : ℝ) * D * (Real.log H) ^ a)
      = ((Real.log H) ^ r5PPPow J * (Real.log H) ^ a) * (N : ℝ) ^ 2 := by field_simp
    _ ≤ (M : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlog (sq_nonneg _)

theorem r5_bad_scale_rel (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4ScaleRel H N Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_zero_scales_rel, eventually_ge_atTop 6, hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hs hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff, Real.rpow_def_of_pos h₀, Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2), mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  obtain ⟨hu, hr⟩ := hs N Q D R (by omega) hp.exponent h
  refine ⟨hH, hL, h.qpos, h.dpos, h.rpos, by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr, hw.1, ?_, ?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6 * H ≤ H ^ 2 by nlinarith))

theorem r5_bad_bound_rel : R5BoundRel r5BadCost := by
  have hS : R5BoundRel r5BadSCost := by
    intro J P a
    let b := P + 8 + r5BadSPow J
    have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [ht.eventually (r5_bad_scale_rel (b + (a + 1))), ht.eventually r4_two_mem,
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu h₂ hl H M N B A hp Q D R hs ell hℓ
    have h := hu P M N Q D R B A hp hs
    have hQ := h.hQ; have hD := h.hD
    have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
    have hL' : 384 ≤ Real.log H := hl
    refine (h.s_sum hp h₂ hℓ ((by norm_num : (6 : ℝ) ≤ 384).trans hL')).trans
      (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
    change 384 * ((M : ℝ) * N ^ 2 / ((Q : ℝ) * D)) * (Real.log H) ^ b * ((Real.log H) ^ (b + (a + 1)))⁻¹ =
      384 * ((M : ℝ) * N ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a + 1)))
    rw [pow_add (Real.log H) b (a + 1)]; field_simp
  have hZ : R5BoundRel r5BadZCost := by
    intro J P a
    let b := r5BadZPow J + r4EnergyPow J
    have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [ht.eventually (r5_bad_scale_rel (b + (a + 1))),
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
        (32 * r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
    have h := hu P M N Q D R B A hp hs
    have hQ := h.hQ; have hD := h.hD
    have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
    refine (h.z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
    unfold r4V0; rw [pow_add (Real.log H) b (a + 1)]; unfold b; field_simp; rfl
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hS J P (a + 1), hZ J P (a + 1), hlog.eventually_ge_atTop 2] with k h₁ h₂ hl
  intro H M N B A hp Q D R hs ell hℓ
  have hL : 2 ≤ Real.log H := hl
  refine (r5_bad_cost_split _ _ _ _ _ _ _ _).trans ?_
  have ht' := r5_pay (H := H) M N Q D a hL (by linarith)
  linarith only [h₁ M N B A hp Q D R hs ell hℓ, h₂ M N B A hp Q D R hs ell hℓ, ht']

theorem r5_mix_sizes_rel {H Q D R N : ℕ} (hh : 1 < (H : ℝ)) (hu : 8 ≤ r5U H)
    (hn : 0 < N) (hv : 333 / 1000 ≤ Real.log N / Real.log H)
    (hs : R4ScaleRel H N Q D R) :
    r5U H ^ 3330 ≤ (N : ℝ) ∧ (Q : ℝ) * R ≤ r5U H ^ 5600 ∧
    (D : ℝ) ≤ r5U H ∧ (N : ℝ) ≤ Q * r5U H ^ 605 := by
  have hH := zero_lt_one.trans hh
  let ν := r6Log H N
  have hn' : (H : ℝ) ^ ν = N := Real.rpow_logb hH hh.ne' (by positivity)
  have hd : (D : ℝ) ≤ r5U H := hs.dmax.trans (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num))
  have hr : (R : ℝ) * N ≤ r5U H ^ 5602 := by
    rw [r5_u_pow, ← hn']
    refine (mul_le_mul_of_nonneg_right hs.rmax (by positivity)).trans ?_
    rw [← Real.rpow_add hH]
    apply Real.rpow_le_rpow_of_exponent_le hh.le
    norm_num
    linarith
  have hl : r5U H ^ 4999 ≤ 8 * (Q : ℝ) * D * R := by
    rw [r5_u_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1 / 10000 : ℝ) * (4999 : ℕ) ≤ 49999 / 100000)).trans hs.lower.le
  refine ⟨?_, ?_, hd, r5_mix_q_lower hu hd hr hl⟩
  · rw [r5_u_pow, ← hn']
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num; exact hv)
  · exact hs.qrmax.trans_eq (by rw [r5_u_pow]; norm_num)

theorem r5_mix_scale_rel (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → R4ScaleRel H N Q D R →
    R5MixScale H M N Q D R (r5U H) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r5_u_large.eventually_ge_atTop 8, r5_u_large.eventually r5_mix_profile_large,
    r5_u_large.eventually r5_mix_tail_large, r5_tau_small, r5_bad_scale_rel 0, r5_energy_ranges_rel,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1 / 10000)
      (by norm_num) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 2) (η := 1 / 10000)
      (by norm_num) (by norm_num)),
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000000)).eventually_ge_atTop 2),
    r4_zero_scales_rel] with H hu hC hT hτ hb he hpw hlg hz h₁ M N Q D R B A hp hs
  have h := hb P M N Q D R B A hp hs
  have hh : 1 < (H : ℝ) := by exact_mod_cast (show 1 < H by have := h.hH; omega)
  obtain ⟨hl, hqr, hd, hq⟩ := r5_mix_sizes_rel hh hu h.hN hp.exponent.1 hs
  have hN : (N : ℝ) ≤ r5U H ^ 5000 := by rw [r5_u_pow]; norm_num; exact hp.half
  have hQ : 2 * Q ≤ N := by
    have hw := (h₁ N Q D R h.hN hp.exponent hs).1
    have hg := Nat.le_mul_of_pos_right Q hs.dpos
    have hf := Nat.le_mul_of_pos_right (Q * D) (r4_zero_e_pos (zero_lt_one.trans
      (show 1 < H by exact_mod_cast hh)) N)
    have hl' : Q * D * r4ZeroE H N * 2 ≤ N :=
      by exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hw
    omega
  have hx : (H : ℝ) ≤ r5U H * ((M : ℝ) * N) := calc
    _ ≤ 4 * (M : ℝ) * N * (Real.log H) ^ P := hp.lower
    _ = 4 * (Real.log H) ^ P * ((M : ℝ) * N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpw (by positivity)
  have hv : 1 + Real.log H ≤ r5U H := by
    change 2 * (Real.log H) ^ 1 ≤ r5U H at hlg
    rw [pow_one] at hlg
    linarith [h.hL]
  exact ⟨hu, r5_u_eq H, hx, hN, hl, hq, hQ, hqr, hd, h, (he P M N Q D R B A hp hs).1, hτ, hv, hC, hT⟩

theorem r5_mixed_bound_rel : R5BoundRel r5MixedCost := by
  intro J P a
  have hpart := r5_mix_partial_of_num r5_mix_tail_num r5_mix_freq_num
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually (r5_mix_scale_rel P), ht.eventually (r5_bad_scale_rel 0),
    ht.eventually r5_energy_ranges_rel,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J + a)
      (C := 1) (η := 1 / 10000) (by norm_num) (by norm_num))]
    with k hms hb hr hl H M N B A hp Q D R hs ell hℓ
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos; have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  have hU : 0 < r5U H := by unfold r5U; positivity
  have hmix : ∀ d ∈ r4Ds H D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
      ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖r5MixFull H M Q d e A x y‖ ≤ (M : ℝ) / ((Q : ℝ) * (D : ℝ) ^ 2 * r5U H) := by
    intro d hd e he x hx y hy
    by_cases ha : A x.1 = 0
    · simp only [r5MixFull, r5MixPartial, ite_eq_left ha, sum_const_zero, norm_zero]; positivity
    · simp only [r5MixFull, r5MixPartial, ite_eq_right ha]
      exact hpart k P M N Q D R B A (r5U H) hp (hms M N Q D R B A hp hs) d hd e he x hx y hy ha
  change 1 * (Real.log H) ^ (r5MixPow J + a) ≤ (H : ℝ) ^ (1 / 10000 : ℝ) at hl
  rw [one_mul, pow_add] at hl
  refine (r5_mix_total hp hℓ h₀ hEN (by positivity) hmix).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0; field_simp

theorem r5_bound_rel : R5BoundRel r5Remainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [r5_good_bound_rel J P (a + 1), r5_bad_bound_rel J P (a + 1),
    r5_mixed_bound_rel J P (a + 1), r5_pp_bound_rel J P (a + 1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl H M N B A hw Q D R hs ell he
  have hl' : 5 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [r5_expansion]
  linarith only [h₁ M N B A hw Q D R hs ell he, h₂ M N B A hw Q D R hs ell he,
    h₃ M N B A hw Q D R hs ell he, h₄ M N B A hw Q D R hs ell he, ht']

theorem r5_replacement_rel (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4ScaleRel H N Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [r5_loss_le J (a + r5EnergyPow J), r4_zero_scales_rel, r5_energy_ranges_rel,
    eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hloss hzero henr hH hL P M N Q D R B A ell hp hs hℓ
  have hL' : 2 ≤ Real.log H := hL
  have hN := hp.short
  have hM : 2 * M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := (hzero N Q D R (by omega) hp.exponent hs).2
  have hctrl : r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card : ℝ) ^ J /
        ((w.2.2.1 * w.2.2.2).totient : ℝ) * r5RowMass N A w.1.1 w.1.2) ^ 2) *
      ((Real.log H) ^ (a + r5EnergyPow J))⁻¹ := by
    rw [r5VarianceError, sum_mul]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨_, hmd⟩ := mem_product.mp hw
    obtain ⟨hm, hqd⟩ := mem_product.mp hmd
    obtain ⟨hq, hd⟩ := mem_product.mp hqd
    have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
    have h := hloss _ _ _ _ _ _ hℓ hd hs.rpos hR hl (mem_filter.mp hm).2.pos
      ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
    refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
    rw [div_pow, mul_pow]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
    ring
  obtain ⟨he, hqd⟩ := henr P M N Q D R B A hp hs
  have hm : ((r4MS M).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  have houter : (∑ w ∈ r4Outer H M N Q D,
      ((w.2.2.2.divisors.card : ℝ) ^ J / ((w.2.2.1 * w.2.2.2).totient : ℝ) *
        r5RowMass N A w.1.1 w.1.2) ^ 2) ≤ (M : ℝ) * N ^ 2 / ((Q : ℝ) * D) * (Real.log H) ^ r5EnergyPow J := by
    rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card : ℝ) ^ J / ((q * d).totient : ℝ))
      (r5RowMass N A)]
    refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hL')
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (r5_aux_row_energy hp hH hL' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
    have hpow : r5EnergyPow J = (2 + 2 * (2 ^ (2 * (J + 1) + 1) - 1)) + 530 := by unfold r5EnergyPow; omega
    rw [hpow, pow_add (Real.log H) _ 530]; ring
  refine hctrl.trans ((mul_le_mul_of_nonneg_right houter (by positivity)).trans ?_)
  have hL₀ : 0 < Real.log H := by linarith
  have hq := hs.qpos; have hd := hs.dpos
  rw [r4V0, pow_add]
  exact le_of_eq (by field_simp)

theorem r4_outer_bound_rel (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4ScaleRel H N Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M : ℝ) * Q * D * (Real.log H) ^ r4CostPow J := by
  filter_upwards [r4_aux_cost, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (abl_eventually_logPower_mul_le_rpow 0 (C := 2) (by norm_num)
        (η := 11 / 25) (by norm_num))] with H haux hl hh h₂ P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hqH : 2 * Q ≤ H := by
    have hu : (Q : ℝ) ≤ (H : ℝ) ^ (14 / 25 : ℝ) :=
      hs.qmax.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le)
        (by unfold r6Log; linarith [hp.exponent.2]))
    rw [pow_zero, mul_one] at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul h₂ hu (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), show (11 / 25 : ℝ) + 14 / 25 = 1 by norm_num, Real.rpow_one])
  have hm := hp.short.trans hp.order
  have hM : 2 * M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2 * M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow; rw [pow_add, pow_add]; ring

theorem r4_moduli_mem_rel :
    ∀ᶠ H : ℕ in atTop, ∀ (N Q D R : ℕ), R4ScaleRel H N Q D R →
      ∀ t ∈ r4Moduli H Q D R, ablTripleModulus t ∈ Ioc 0 H := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 0 (C := 8) (by norm_num)
      (η := 439999 / 1000000) (by norm_num))] with H hH h₈ N Q D R h t ht
  rw [pow_zero, mul_one] at h₈
  obtain ⟨ha, hb⟩ := mem_product.mp ht
  obtain ⟨hd, hr⟩ := mem_product.mp hb
  have ht' (m L : ℕ) (hm : m ∈ r4Band L) : 0 < m ∧ (m : ℝ) ≤ 2 * L :=
    ⟨(mem_filter.mp hm).2.1.pos, by exact_mod_cast (mem_Ico.mp (mem_filter.mp hm).1).2.le⟩
  obtain ⟨ha₀, ha'⟩ := ht' _ _ ha
  obtain ⟨hd₀, hd'⟩ := ht' _ _ (mem_filter.mp hd).1
  obtain ⟨hr₀, hr'⟩ := ht' _ _ (mem_filter.mp hr).1
  refine mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha₀ hd₀) hr₀, ?_⟩
  have hx : 0 < (H : ℝ) := by positivity
  have hd₁ : (D : ℝ) ≤ (H : ℝ) ^ (1 / 1000000 : ℝ) := h.dmax
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [ablTripleModulus, Nat.cast_mul]
  calc
    _ ≤ (2 * (Q : ℝ)) * (2 * (D : ℝ)) * (2 * (R : ℝ)) := by gcongr
    _ = 8 * ((Q : ℝ) * R) * D := by ring
    _ ≤ (H : ℝ) ^ (439999 / 1000000 : ℝ) * (H : ℝ) ^ (14 / 25 : ℝ) * (H : ℝ) ^ (1 / 1000000 : ℝ) := by
      have := h.qrmax; gcongr
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx,
        show (439999 / 1000000 : ℝ) + 14 / 25 + 1 / 1000000 = 1 by norm_num, Real.rpow_one]

theorem r4_replacement_rel (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → R4ScaleRel H N Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖r4Average H M N Q D R B A γ ell - r4Form H Q D R γ ell (r4Rect H M N B A)‖ ≤
        ((H : ℝ) / (Real.log H) ^ a) / 2 := by
  classical
  have h := r4_average (δ := 4 / 1000000) (B := 1) (C := 1) (ε := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J + J + J) 11 11 a
  filter_upwards [r4_moduli_mem_rel, tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0]
    with H hm ha hh P M N Q D R B A γ ell hp hs hg he
  rw [r4_form_rows hp, r4_average_eq hp]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399 / 10000
  · simp [r4Aux, hu]; positivity
  · have hT := hm N Q D R hs
    have he' := ha H H (r4E H) hh le_rfl (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support H M N) (fun _ => r4Moduli H Q D R)
      (fun _ h => r4_support_mem h) (fun _ _ => hT) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he h₁ h₂ (hT t h₂))
    rw [r4Aux, ite_eq_right hu]
    rw [show (H : ℝ) / (Real.log H) ^ a / 2 = (1 / 2 : ℝ) * H / (Real.log H) ^ a by ring]
    exact he'

theorem r4_w_rel (J P a : ℕ) :
    let a' := r4CostPow J + 2 * a + 2
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
        R4BDHAt H N 8 (2 * J + 2) (r4ZeroBudget J (a' + 2)) (1 / 1000000) (fun n => (A n : ℂ)) →
        ∀ Q D R : ℕ, R4ScaleRel H N Q D R →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell →
        ‖r4Form H Q D R γ ell (r4Rect H M N B A)‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  intro a'
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [r5_bound_rel J P (a' + 2), ht.eventually (r5_replacement_rel J (a' + 2)),
    ht.eventually r4_zero_scales_rel, ht.eventually (r4_outer_bound_rel J),
    ht.eventually (r4_replacement_rel J a),
    hlog.eventually_ge_atTop (max 4 (2 * r5Integral + 1))]
    with k hb hv hzs hout hrep hl H M N B A hp hbdh Q D R hs γ ell hγ hℓ
  have hL : 4 ≤ Real.log H := (le_max_left _ _).trans hl
  have hL₂ : 2 ≤ Real.log H := by linarith
  have hLC : 2 * r5Integral + 1 ≤ Real.log H := (le_max_right _ _).trans hl
  have hL₀ : 0 < Real.log H := by linarith
  have hI := r5_integral_nonneg
  have hres : r4Variance H M N Q D R A ell ≤
      (2 * r5Integral) * M * r4ZeroSum H N Q D R ell (fun n => (A n : ℂ)) + r4V0 H M N Q D (a' + 1) := by
    have hu := hb M N B A hp Q D R hs ell hℓ
    unfold r5Remainder at hu
    have hm := r5_smooth H M N Q D R A ell
    have hve := hv P M N Q D R B A ell hp hs hℓ
    have hz := mul_le_mul_of_nonneg_left (r4_zero_main_le H N Q D R ell (fun n => (A n : ℂ)))
      (show 0 ≤ r5Integral * M by positivity)
    have ht' := r5_pay M N Q D (a' + 1) hL hL₀
    refine (r5_split _ _ _ _ _ _ _ _).trans ?_
    linarith only [hu, hm, hve, hz, ht']
  have hzero : r4ZeroSum H N Q D R ell (fun n => (A n : ℂ)) ≤
      (N : ℝ) ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a' + 2)) := by
    obtain ⟨hy, hr⟩ := hzs N Q D R (by have := hp.short; omega) hp.exponent hs
    exact r4_zero_sum_finite hL₂ hs.qpos hs.dpos hℓ hs.rpos hr hy hbdh
  have hvar : r4Variance H M N Q D R A ell ≤ (M : ℝ) * N ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ a') := by
    refine hres.trans ?_
    have hQ : (0 : ℝ) < Q := by exact_mod_cast hs.qpos
    have hD : (0 : ℝ) < D := by exact_mod_cast hs.dpos
    have h₀ : 0 ≤ r4V0 H M N Q D (a' + 1) := by unfold r4V0; positivity
    have hpay : (2 * r5Integral) * M * ((N : ℝ) ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a' + 2))) +
        r4V0 H M N Q D (a' + 1) ≤ r4V0 H M N Q D a' := by
      have h1 : (2 * r5Integral) * M * ((N : ℝ) ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a' + 2))) +
          r4V0 H M N Q D (a' + 1) ≤
          (2 * r5Integral) * M * ((N : ℝ) ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a' + 1))) +
          r4V0 H M N Q D (a' + 1) :=
        (add_le_add_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) (by positivity)))
          (by positivity)) _)
      refine h1.trans ?_
      have h2 : (2 * r5Integral) * M * ((N : ℝ) ^ 2 / ((Q : ℝ) * D * (Real.log H) ^ (a' + 1))) +
          r4V0 H M N Q D (a' + 1) = ((2 * r5Integral + 1) / Real.log H) * r4V0 H M N Q D a' := by
        simp only [r4V0, pow_succ, div_eq_mul_inv, mul_inv]; ring
      rw [h2]
      exact mul_le_of_le_one_left (by unfold r4V0; positivity) ((div_le_one hL₀).mpr hLC)
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hzero (show 0 ≤ (2 * r5Integral) * M by positivity)) _).trans hpay
  have havg : ‖r4Average H M N Q D R B A γ ell‖ ≤ ((H : ℝ) / (Real.log H) ^ a) / 2 := by
    have hq := hs.qpos; have hd := hs.dpos
    apply le_of_sq_le_sq _ (by positivity)
    refine (r4_cauchy _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hout P M N Q D R B A γ hp hs hγ) hvar
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hL₂ (r4CostPow J) a
  have h₂ := hrep P M N Q D R B A γ ell hp hs hγ hℓ
  have ht' := norm_sub_le (r4Average H M N Q D R B A γ ell)
    (r4Average H M N Q D R B A γ ell - r4Form H Q D R γ ell (r4Rect H M N B A))
  rw [sub_sub_cancel] at ht'
  exact ht'.trans ((add_le_add havg h₂).trans_eq (add_halves _))

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
end
