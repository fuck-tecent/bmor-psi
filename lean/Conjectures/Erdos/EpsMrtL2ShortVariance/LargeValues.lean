import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

private theorem ceiling_moment {X : ℝ} (hX : 0 < X) (hL : 2 ≤ Real.log X)
    {M : ℕ} (hMX : (M : ℝ) ≤ X)
    (hM : Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤ (M : ℝ)) :
    let r := ⌈Real.log X / Real.log (M : ℝ)⌉₊
    X ≤ (M : ℝ) ^ r ∧ Real.log ((M : ℝ) ^ r) ≤ 2 * Real.log X ∧
      (r : ℝ) ≤ 2 * (Real.log X) ^ (1 / 10 : ℝ) := by
  dsimp only
  let L := Real.log X
  let r := ⌈L / Real.log (M : ℝ)⌉₊
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have hM0 : (0 : ℝ) < M := (Real.exp_pos _).trans_le hM
  have hlog : L ^ (9 / 10 : ℝ) ≤ Real.log (M : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM
  have hlog0 : 0 < Real.log (M : ℝ) := (Real.rpow_pos_of_pos hL0 _).trans_le hlog
  have hloghi : Real.log (M : ℝ) ≤ L := Real.log_le_log hM0 hMX
  have hrlo : L / Real.log (M : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < L / Real.log (M : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmul := (div_le_iff₀ hlog0).mp hrlo
  have hmul' := (lt_div_iff₀ hlog0).mp (show (r : ℝ) - 1 < L / Real.log (M : ℝ) by linarith)
  have hp : 0 < (M : ℝ) ^ r := pow_pos hM0 _
  refine ⟨(Real.log_le_log_iff hX hp).mp ?_, ?_, ?_⟩
  · rwa [Real.log_pow]
  · rw [Real.log_pow]
    linarith
  · have hpow : L ^ (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) = L := by
      rw [← Real.rpow_add hL0]
      norm_num
    have hh : L / Real.log (M : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
      apply (div_le_iff₀ hlog0).mpr
      exact hpow.symm.trans_le (mul_le_mul_of_nonneg_left hlog (by positivity))
    linarith [Real.one_le_rpow hL1 (by norm_num : 0 ≤ (1 / 10 : ℝ))]

theorem sparse_large_prime_values :
    ∀ᶠ X : ℝ in atTop,
      ∀ (M : ℕ), Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤ (M : ℝ) → (M : ℝ) ≤ X →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (M : ℝ) / 3 ≤ (p : ℝ) ∧ p ≤ M) →
      ∀ f : ℕ → ℂ, OneBounded f →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) →
      (∀ t ∈ S, ((Real.log X) ^ 10)⁻¹ ≤
        ‖mrtExponentialPolynomial P (fun p => f p / (p : ℂ))
          (fun p => -Real.log (p : ℝ)) t‖) →
      (S.card : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) := by
  have hsmall := (log_power_div_power_tendsto_zero 1 (by norm_num : 0 < (1 / 10 : ℝ))).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 63))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually hsmall]
    with X hX hL hsmall
  intro M hM hMX P hP f hf S hS hsep hlarge
  let L := Real.log X
  let r := ⌈L / Real.log (M : ℝ)⌉₊
  let V := (L ^ 10)⁻¹
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hM0 : (0 : ℝ) < M := (Real.exp_pos _).trans_le hM
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨hrange, hlog, hr⟩ := ceiling_moment (show 0 < X by linarith) hL hMX hM
  change X ≤ (M : ℝ) ^ r at hrange
  change Real.log ((M : ℝ) ^ r) ≤ 2 * L at hlog
  change (r : ℝ) ≤ 2 * L ^ (1 / 10 : ℝ) at hr
  have hm := prime_block_reciprocal_mass M (Nat.cast_pos.mp hM0) P hP f hf
  let W : ℝ := (9 * r) * L ^ 20
  have hmass : (r : ℝ) * (∑ p ∈ P, ‖f p / (p : ℂ)‖ ^ 2) ≤ (W / M) * V ^ 2 := by
    apply (mul_le_mul_of_nonneg_left hm hr0).trans_eq
    dsimp only [W, V]
    field_simp
  have hvalues := mrt_prime_large_values_geometric P (fun p => f p / (p : ℂ)) M r
    (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2) S
    (zero_le_one.trans hX) hV hmass hS hsep hlarge
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hW : W ≤ L ^ 26 := by
    have hLin : L ^ (1 / 10 : ℝ) ≤ L :=
      Real.rpow_le_self_of_one_le hL1 (by norm_num)
    have hfive : (18 : ℝ) ≤ L ^ 5 := by
      have hl2 : 2 ≤ L := hL
      exact (by norm_num : (18 : ℝ) ≤ 2 ^ 5).trans
        (pow_le_pow_left₀ (by norm_num) hl2 5)
    have hn : (r : ℝ) ≤ 2 * L := hr.trans (mul_le_mul_of_nonneg_left hLin (by norm_num))
    calc
      W ≤ (9 * (2 * L)) * L ^ 20 := by dsimp only [W]; gcongr
      _ = 18 * L ^ 21 := by ring
      _ ≤ L ^ 5 * L ^ 21 := mul_le_mul_of_nonneg_right hfive (by positivity)
      _ = _ := by ring
  have hMp : 0 < (M : ℝ) ^ r := pow_pos hM0 _
  have hlog0 : 0 ≤ Real.log ((M : ℝ) ^ r) := Real.log_nonneg (hX.trans hrange)
  have hwidth : X + 1 + (M : ℝ) ^ r ≤ 3 * (M : ℝ) ^ r := by linarith
  have hpoly : 2 + Real.log ((M : ℝ) ^ r) ^ 2 ≤ 6 * L ^ 2 := by
    have hl := pow_le_pow_left₀ hlog0 hlog 2
    nlinarith only [hl, hL, sq_nonneg (L - 1)]
  have hconst : 8 * Real.exp 1 * 3 * (6 * L ^ 2) ≤ L ^ 11 := by
    have h := Real.exp_one_lt_three.le
    have ht : (432 : ℝ) ≤ L ^ 9 := (by norm_num : (432 : ℝ) ≤ 2 ^ 9).trans
      (pow_le_pow_left₀ (by norm_num) hL 9)
    calc
      _ ≤ 432 * L ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 144 * L ^ 2 by positivity)
        nlinarith only [hh]
      _ ≤ L ^ 9 * L ^ 2 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring
  have hmain : (S.card : ℝ) ≤ L ^ 11 * (L ^ 26) ^ r := by
    apply hvalues.trans
    push_cast
    calc
      _ ≤ 8 * Real.exp 1 * (3 * (M : ℝ) ^ r) * (6 * L ^ 2) * (W / M) ^ r := by
        gcongr
      _ = (8 * Real.exp 1 * 3 * (6 * L ^ 2)) * W ^ r := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul hconst (pow_le_pow_left₀ hW0 hW _) (by positivity) (by positivity)
  have he : L ^ 11 * (L ^ 26) ^ r = Real.exp ((11 + 26 * (r : ℝ)) * Real.log L) := by
    rw [← pow_mul, ← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hL0]
    push_cast
    rw [mul_comm]
  rw [he] at hmain
  apply hmain.trans (Real.exp_le_exp.mpr ?_)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hLpow : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hcoef : 11 + 26 * (r : ℝ) ≤ 63 * L ^ (1 / 10 : ℝ) := by linarith
  have hpow : (L ^ (1 / 10 : ℝ)) ^ 2 = L ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hL0.le]
    norm_num
  change (Real.log L) ^ (1 : ℝ) / L ^ (1 / 10 : ℝ) ≤ 1 / 63 at hsmall
  rw [Real.rpow_one] at hsmall
  have hs := (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mp hsmall
  calc
    _ ≤ (63 * L ^ (1 / 10 : ℝ)) * Real.log L := mul_le_mul_of_nonneg_right hcoef hlogL
    _ ≤ (L ^ (1 / 10 : ℝ)) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 63 * L ^ (1 / 10 : ℝ) by positivity)
      nlinarith only [hh]
    _ = _ := hpow

end MrtShortVariance
