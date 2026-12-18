import Conjectures.Erdos.P269.Part16
noncomputable section
/- Inlined local module StrictAsymptoticBase. -/
section


/-! The strict ceiling model in dimension two. -/

namespace Erdos269Proof

open scoped BigOperators Classical

def StrictTwoTermExpansion (F : ℝ → ℕ) (r : ℕ) (A B σ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
    |(F t : ℝ) - (A * t ^ r + B * t ^ (r - 1))| ≤ K * (1 + t) ^ ((r : ℝ) - 1 - σ)

theorem strictCeiling_eq_fract {x : ℝ} (hx : 0 ≤ x) :
    (⌈x⌉₊ : ℝ) = x + Int.fract (-x) := by
  rw [natCast_ceil_eq_intCast_ceil hx, Int.fract, Int.floor_neg, Int.cast_neg]
  ring

theorem strictShiftedArgument_pos {t step : ℝ} (hstep : 0 < step) {i : ℕ}
    (hi : i ∈ Finset.range ⌈t / step⌉₊) : 0 < t - (i : ℝ) * step := by
  have hi' := Nat.lt_ceil.mp (Finset.mem_range.mp hi)
  linarith only [(lt_div_iff₀ hstep).mp hi']

theorem strictCeiling_length_bound {t step : ℝ} (hstep : 0 < step) (ht : 0 ≤ t) :
    1 + (⌈t / step⌉₊ : ℝ) ≤ (2 + step⁻¹) * (1 + t) := by
  have hN := (abs_le.mp (Nat.abs_sub_ceil_le (div_nonneg ht hstep.le))).1
  have hstep₀ : 0 ≤ step⁻¹ := inv_nonneg.mpr hstep.le
  rw [div_eq_mul_inv] at hN ⊢
  nlinarith only [hN, hstep₀, ht, mul_nonneg hstep₀ ht]

theorem strict_two_period_ceiling_asymptotic {step μ c : ℝ} {κ : ℕ}
    (hstep : 0 < step) (hμ : 0 < μ) (htype : RotationFiniteType (step / μ) κ c)
    (hκ : 0 < κ) :
    StrictTwoTermExpansion
      (fun t => ∑ i ∈ Finset.range ⌈t / step⌉₊, ⌈(t - (i : ℝ) * step) / μ⌉₊)
      2 (1 / (2 * step * μ)) ((step + μ) / (2 * step * μ)) (rotationPowerSaving κ) := by
  let σ := rotationPowerSaving κ
  let C := 4 / c ^ (1 / (κ : ℝ)) + 1
  let D := 2 + step⁻¹
  let E := step / μ + 1
  have hσ := rotationPowerSaving_bounds hκ
  have hσ₁ : 0 ≤ 1 - σ := by dsimp [σ]; linarith [hσ.2]
  have hC : 0 ≤ C := by
    have hc := htype.1
    dsimp [C]
    positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨C * D ^ (1 - σ) + E, by positivity, ?_⟩
  intro t ht
  let N := ⌈t / step⌉₊
  let δ : ℝ := N - t / step
  have hδ₀ : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil _)
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ, N]
    linarith only [(abs_le.mp (Nat.abs_sub_ceil_le (div_nonneg ht hstep.le))).1]
  have hsumid : (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    by_cases hN : 0 < N
    · exact sum_range_natCast_mul_two hN
    · have hzero : N = 0 := by omega
      simp [hzero]
  let F := ∑ i ∈ Finset.range N, Int.fract (-(t / μ) + (i : ℝ) * (step / μ))
  have hcount : (∑ i ∈ Finset.range N, (⌈(t - (i : ℝ) * step) / μ⌉₊ : ℝ)) =
      ((N : ℝ) * (t / μ) - (step / μ) * ((N : ℝ) * ((N : ℝ) - 1) / 2)) + F := by
    calc
      _ = ∑ i ∈ Finset.range N,
          ((t / μ - (step / μ) * i) + Int.fract (-(t / μ) + (i : ℝ) * (step / μ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have harg : 0 ≤ (t - (i : ℝ) * step) / μ := div_nonneg (strictShiftedArgument_pos hstep hi).le hμ.le
        rw [strictCeiling_eq_fract harg]
        congr 1
        · rw [sub_div, mul_div_assoc, mul_comm (i : ℝ)]
        · congr 1
          rw [sub_div, mul_div_assoc]
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (∑ i ∈ Finset.range N, (i : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 by linarith]
  have hexact : (N : ℝ) * (t / μ) - (step / μ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) + (N : ℝ) / 2 =
      (1 / (2 * step * μ)) * t ^ 2 + ((step + μ) / (2 * step * μ)) * t +
        ((step / μ) * (δ - δ ^ 2) / 2 + δ / 2) := by
    dsimp [δ]
    field_simp
    ring
  have hrest : |(step / μ) * (δ - δ ^ 2) / 2 + δ / 2| ≤ E := by
    have hsq₀ : 0 ≤ δ ^ 2 := sq_nonneg _
    have hsq₁ : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁)]
    have hm₀ : 0 ≤ step / μ := by positivity
    have h₀ := mul_nonneg hm₀ (sub_nonneg.mpr hsq₁)
    have h₁ := mul_le_mul_of_nonneg_left (by linarith only [hδ₁, hsq₀] : δ - δ ^ 2 ≤ 1) hm₀
    dsimp [E]
    exact abs_le.mpr ⟨by linarith only [h₀, hδ₀, hm₀], by linarith only [h₁, hδ₁, hm₀]⟩
  have hsc : (1 + (N : ℝ)) ^ (1 - σ) ≤ D ^ (1 - σ) * (1 + t) ^ (1 - σ) := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (strictCeiling_length_bound hstep ht) hσ₁
  have hrot : |F - (N : ℝ) / 2| ≤ C * (1 + (N : ℝ)) ^ (1 - σ) :=
    rotation_fract_sum_power htype hκ N (-(t / μ))
  have hT₁ : 1 ≤ (1 + t) ^ (1 - σ) := Real.one_le_rpow (by linarith) hσ₁
  change |((∑ i ∈ Finset.range N, ⌈(t - (i : ℝ) * step) / μ⌉₊ : ℕ) : ℝ) - _| ≤ _
  push_cast
  rw [hcount]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show (N : ℝ) * (t / μ) - (step / μ) * ((N : ℝ) * ((N : ℝ) - 1) / 2) + F -
      ((1 / (2 * step * μ)) * t ^ 2 + ((step + μ) / (2 * step * μ)) * t) =
      (F - (N : ℝ) / 2) + ((step / μ) * (δ - δ ^ 2) / 2 + δ / 2) by linarith only [hexact]]
  change _ ≤ _ * (1 + t) ^ (1 - σ)
  calc
    _ ≤ |F - (N : ℝ) / 2| + |(step / μ) * (δ - δ ^ 2) / 2 + δ / 2| := abs_add_le _ _
    _ ≤ C * (1 + (N : ℝ)) ^ (1 - σ) + E := add_le_add hrot hrest
    _ ≤ C * (D ^ (1 - σ) * (1 + t) ^ (1 - σ)) + E * (1 + t) ^ (1 - σ) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hsc hC) (le_mul_of_one_le_right hE hT₁)
    _ = _ := by ring

end Erdos269Proof

end

/- Inlined local module StrictAsymptoticPowerSum. -/
section







/-! Two terms of a strict, shifted power sum with an arbitrary positive step. -/

namespace Erdos269Proof

open scoped BigOperators

private noncomputable def bernoulliReal (n : ℕ) (z : ℝ) : ℝ :=
  Polynomial.aeval z (Polynomial.bernoulli n)

private theorem bernoulliReal_step (j : ℕ) (z : ℝ) :
    bernoulliReal (j + 1) (1 + z) =
      bernoulliReal (j + 1) z + ((j : ℝ) + 1) * z ^ j := by
  have h := congrArg (fun p : Polynomial ℚ => (Polynomial.aeval z p : ℝ))
    (Polynomial.bernoulli_comp_one_add_X (j + 1))
  simpa [bernoulliReal, Polynomial.aeval_comp, nsmul_eq_mul] using h

private noncomputable def powerSumPrimitive (j : ℕ) (z : ℝ) : ℝ :=
  bernoulliReal (j + 1) (1 + z) / ((j : ℝ) + 1)

private theorem powerSumPrimitive_difference (j : ℕ) (z : ℝ) :
    powerSumPrimitive j z - powerSumPrimitive j (z - 1) = z ^ j := by
  unfold powerSumPrimitive
  rw [show 1 + (z - 1) = z by ring, bernoulliReal_step]
  have hn : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem powerSumPrimitive_expansion {j : ℕ} (hj : 0 < j) (z : ℝ) :
    powerSumPrimitive j z = z ^ (j + 1) / ((j : ℝ) + 1) + z ^ j / 2 +
      (∑ i ∈ Finset.range j,
        ((bernoulli (j + 1 - i) : ℝ) * ((j + 1).choose i : ℝ)) * z ^ i) / ((j : ℝ) + 1) := by
  have h : bernoulliReal (j + 1) z = z ^ (j + 1) - ((j : ℝ) + 1) / 2 * z ^ j +
      ∑ i ∈ Finset.range j, ((bernoulli (j + 1 - i) : ℝ) * ((j + 1).choose i : ℝ)) * z ^ i := by
    unfold bernoulliReal
    rw [Polynomial.bernoulli_def]
    have hcast (a : ℚ) : algebraMap ℚ ℝ a = (a : ℝ) := rfl
    simp only [map_sum, Polynomial.aeval_monomial, hcast, Rat.cast_mul, Rat.cast_natCast]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, bernoulli_zero, Nat.choose_self, show j + 1 - j = 1 by omega,
      bernoulli_one, Nat.choose_succ_self_right, Nat.cast_succ]
    push_cast
    ring
  unfold powerSumPrimitive
  rw [bernoulliReal_step, h]
  have hn : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem powerSumPrimitive_abs {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
      |powerSumPrimitive j z - (z ^ (j + 1) / ((j : ℝ) + 1) + z ^ j / 2)| ≤
        C * (1 + |z|) ^ (j - 1) := by
  let c (i : ℕ) := (bernoulli (j + 1 - i) : ℝ) * ((j + 1).choose i : ℝ)
  let C := (∑ i ∈ Finset.range j, |c i|) / ((j : ℝ) + 1)
  have hn : 0 < (j : ℝ) + 1 := by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro z
  rw [powerSumPrimitive_expansion hj, add_sub_cancel_left, abs_div, abs_of_pos hn]
  dsimp [C]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    _ ≤ ∑ i ∈ Finset.range j, |c i * z ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range j, |c i| * (1 + |z|) ^ (j - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hi' := Finset.mem_range.mp hi
      exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |z| ≤ 1 + |z|) i).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg z]) (by omega : i ≤ j - 1))
    _ = _ := (Finset.sum_mul ..).symm

private theorem powerSumPrimitive_telescope (j N : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range N, (z - (i : ℝ)) ^ j) =
      powerSumPrimitive j z - powerSumPrimitive j (z - (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← powerSumPrimitive_difference]
    rw [Nat.cast_succ, show z - ((N : ℝ) + 1) = z - (N : ℝ) - 1 by ring]
    ring

theorem strict_shifted_power_sum {j : ℕ} (hj : 0 < j) {step : ℝ} (hstep : 0 < step) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(∑ i ∈ Finset.range ⌈t / step⌉₊, (t - (i : ℝ) * step) ^ j) -
        (t ^ (j + 1) / (((j : ℝ) + 1) * step) + t ^ j / 2)| ≤ C * (1 + t) ^ (j - 1) := by
  obtain ⟨C, hC, hCbound⟩ := powerSumPrimitive_abs hj
  let M := max 1 step⁻¹
  have hM₁ : (1 : ℝ) ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  let C' := C * M ^ (j - 1) + (2 + C * (2 : ℝ) ^ (j - 1))
  refine ⟨step ^ j * C', by dsimp [C']; positivity, ?_⟩
  intro t ht
  let z := t / step
  let N := ⌈z⌉₊
  let r := z - (N : ℝ)
  have hz : 0 ≤ z := div_nonneg ht hstep.le
  have hr₀ : r ≤ 0 := sub_nonpos.mpr (Nat.le_ceil _)
  have hr₁ : -1 ≤ r := by
    have h := (abs_le.mp (Nat.abs_sub_ceil_le hz)).1
    exact h
  have hra : |r| ≤ 1 := abs_le.mpr ⟨hr₁, hr₀.trans zero_le_one⟩
  have hterms : (∑ i ∈ Finset.range N, (t - (i : ℝ) * step) ^ j) =
      step ^ j * (∑ i ∈ Finset.range N, (z - (i : ℝ)) ^ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_pow, show step * (z - (i : ℝ)) = t - (i : ℝ) * step by dsimp [z]; field_simp]
  have hmain : t ^ (j + 1) / (((j : ℝ) + 1) * step) + t ^ j / 2 =
      step ^ j * (z ^ (j + 1) / ((j : ℝ) + 1) + z ^ j / 2) := by
    have hd : step * z = t := by dsimp [z]; field_simp
    conv_lhs => rw [← hd]
    simp only [mul_pow, pow_succ step]
    have hn : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hres : |powerSumPrimitive j r| ≤ 2 + C * (2 : ℝ) ^ (j - 1) := by
    let model := r ^ (j + 1) / ((j : ℝ) + 1) + r ^ j / 2
    have hnorm : |model| ≤ 2 := by
      have hpow (n : ℕ) : |r ^ n| ≤ 1 := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hra n).trans_eq (one_pow _)
      have hn : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact (abs_add_le _ _).trans (by
        rw [abs_div, abs_div, abs_of_nonneg (zero_le_one.trans hn), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have ha := div_le_one_of_le₀ ((hpow (j + 1)).trans hn) (zero_le_one.trans hn)
        have hb := div_le_one_of_le₀ ((hpow j).trans (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [ha, hb])
    have hrem := hCbound r
    calc
      |powerSumPrimitive j r| ≤ |powerSumPrimitive j r - model| + |model| := by
        simpa only [sub_add_cancel] using (abs_add_le (powerSumPrimitive j r - model) model)
      _ ≤ C * (1 + |r|) ^ (j - 1) + 2 := add_le_add hrem hnorm
      _ ≤ _ := by
        rw [add_comm (2 : ℝ)]
        have hb : (1 + |r|) ^ (j - 1) ≤ (2 : ℝ) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hra]) _
        exact add_le_add (mul_le_mul_of_nonneg_left hb hC) le_rfl
  have hzM : 1 + |z| ≤ M * (1 + t) := by
    rw [abs_of_nonneg hz]
    calc
      1 + z = 1 + step⁻¹ * t := by dsimp [z]; rw [div_eq_inv_mul]
      _ ≤ M + M * t := add_le_add hM₁ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |z|) hzM (j - 1)
  have ht₁ : 1 ≤ (1 + t) ^ (j - 1) := one_le_pow₀ (by linarith)
  change |(∑ i ∈ Finset.range N, (t - (i : ℝ) * step) ^ j) - _| ≤ _
  rw [hterms, hmain, powerSumPrimitive_telescope, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hstep.le _),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hstep.le _)
  calc
    _ ≤ |powerSumPrimitive j z - (z ^ (j + 1) / ((j : ℝ) + 1) + z ^ j / 2)| +
        |powerSumPrimitive j r| := by
          let model := z ^ (j + 1) / ((j : ℝ) + 1) + z ^ j / 2
          change |powerSumPrimitive j z - powerSumPrimitive j r - model| ≤ _
          rw [show powerSumPrimitive j z - powerSumPrimitive j r - model =
            (powerSumPrimitive j z - model) + -powerSumPrimitive j r by ring]
          simpa only [abs_neg] using abs_add_le (powerSumPrimitive j z - model) (-powerSumPrimitive j r)
    _ ≤ C * (1 + |z|) ^ (j - 1) + (2 + C * (2 : ℝ) ^ (j - 1)) := add_le_add (hCbound z) hres
    _ ≤ C * (M * (1 + t)) ^ (j - 1) + (2 + C * (2 : ℝ) ^ (j - 1)) * (1 + t) ^ (j - 1) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hpow hC) (le_mul_of_one_le_right (by positivity) ht₁)
    _ = _ := by rw [mul_pow]; dsimp [C']; ring

end Erdos269Proof

end

/- Inlined local module StrictAsymptoticInduction. -/
section



/-! A positive period adds one dimension to the strict two-term count. -/

namespace Erdos269Proof

open scoped BigOperators

theorem strictTwoTermExpansion_add_period {F : ℝ → ℕ} {r : ℕ} {A B σ step : ℝ}
    (hr : 2 ≤ r) (hσ : σ ≤ 1) (hstep : 0 < step)
    (hF : StrictTwoTermExpansion F r A B σ) :
    StrictTwoTermExpansion (fun t => ∑ i ∈ Finset.range ⌈t / step⌉₊, F (t - (i : ℝ) * step))
      (r + 1) (A / (((r : ℝ) + 1) * step)) (A / 2 + B / ((r : ℝ) * step)) σ := by
  obtain ⟨K, hK, hbound⟩ := hF
  obtain ⟨CA, hCA, hboundA⟩ := strict_shifted_power_sum (by omega : 0 < r) hstep
  obtain ⟨CB, hCB, hboundB⟩ := strict_shifted_power_sum (by omega : 0 < r - 1) hstep
  let D := 2 + step⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨K * D + |A| * CA + |B| * CB + |B| / 2, by positivity, ?_⟩
  intro t ht
  let N := ⌈t / step⌉₊
  let T := 1 + t
  let z (i : ℕ) := t - (i : ℝ) * step
  let S (j : ℕ) := ∑ i ∈ Finset.range N, z i ^ j
  let M₁ := t ^ (r + 1) / (((r : ℝ) + 1) * step) + t ^ r / 2
  let M₂ := t ^ r / ((r : ℝ) * step) + t ^ (r - 1) / 2
  let P (x : ℝ) := A * x ^ r + B * x ^ (r - 1)
  have hT₁ : 1 ≤ T := by dsimp [T]; linarith
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hexp : 0 ≤ (r : ℝ) - 1 - σ := by linarith only [hrR, hσ]
  have hNr : (N : ℝ) ≤ D * T := by linarith only [strictCeiling_length_bound hstep ht]
  have hpowerstep : T * T ^ ((r : ℝ) - 1 - σ) = T ^ ((r : ℝ) - σ) := by
    rw [show (r : ℝ) - σ = 1 + ((r : ℝ) - 1 - σ) by ring, Real.rpow_add hT₀, Real.rpow_one]
  have hsumbound : |∑ i ∈ Finset.range N, ((F (z i) : ℝ) - P (z i))| ≤
      K * D * T ^ ((r : ℝ) - σ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(F (z i) : ℝ) - P (z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, K * T ^ ((r : ℝ) - 1 - σ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hz := (strictShiftedArgument_pos hstep hi).le
        have hzi : 1 + z i ≤ T := by
          dsimp [T, z]
          linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hstep.le]
        exact (hbound (z i) hz).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hzi hexp) hK)
      _ = (N : ℝ) * (K * T ^ ((r : ℝ) - 1 - σ)) := by simp
      _ ≤ (D * T) * (K * T ^ ((r : ℝ) - 1 - σ)) := by gcongr
      _ = _ := by rw [← hpowerstep]; ring
  have hpow (j : ℕ) (hj : (j : ℝ) ≤ (r : ℝ) - σ) :
      T ^ j ≤ T ^ ((r : ℝ) - σ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT₁ hj
  have hpow₁ : T ^ (r - 1) ≤ T ^ ((r : ℝ) - σ) := by
    apply hpow
    push_cast [show 1 ≤ r by omega]
    linarith only [hσ]
  have hpow₂ : T ^ (r - 1 - 1) ≤ T ^ ((r : ℝ) - σ) :=
    (pow_le_pow_right₀ hT₁ (Nat.sub_le _ _)).trans hpow₁
  have hsumA : |A * (S r - M₁)| ≤ |A| * CA * T ^ ((r : ℝ) - σ) := by
    rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (hboundA t ht).trans (mul_le_mul_of_nonneg_left hpow₁ hCA)
  have hsumB : |B * (S (r - 1) - M₂)| ≤ |B| * CB * T ^ ((r : ℝ) - σ) := by
    have hb := hboundB t ht
    have hindex : (r - 1) + 1 = r := by omega
    have hcast : ((r - 1 : ℕ) : ℝ) + 1 = r := by
      rw [← Nat.cast_add_one, hindex]
    rw [hindex, hcast] at hb
    rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hb.trans (mul_le_mul_of_nonneg_left hpow₂ hCB)
  have hlower : |B * t ^ (r - 1) / 2| ≤ |B| / 2 * T ^ ((r : ℝ) - σ) := by
    have hp := (pow_le_pow_left₀ ht (by dsimp [T]; linarith : t ≤ T) (r - 1)).trans hpow₁
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ = |B| / 2 * t ^ (r - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hindex : (r + 1) - 1 = r := by omega
  have hcast : ((r + 1 : ℕ) : ℝ) - 1 - σ = (r : ℝ) - σ := by push_cast; ring
  change |((∑ i ∈ Finset.range N, F (z i) : ℕ) : ℝ) - _| ≤ _
  rw [hindex, hcast]
  push_cast
  have he : (∑ i ∈ Finset.range N, (F (z i) : ℝ)) -
        (A / (((r : ℝ) + 1) * step) * t ^ (r + 1) + (A / 2 + B / ((r : ℝ) * step)) * t ^ r) =
      (∑ i ∈ Finset.range N, ((F (z i) : ℝ) - P (z i))) + A * (S r - M₁) +
        B * (S (r - 1) - M₂) + B * t ^ (r - 1) / 2 := by
    simp only [P, S, M₁, M₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  calc
    _ ≤ |∑ i ∈ Finset.range N, ((F (z i) : ℝ) - P (z i))| + |A * (S r - M₁)| +
        |B * (S (r - 1) - M₂)| + |B * t ^ (r - 1) / 2| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      dsimp [T] at hsumbound hsumA hsumB hlower
      rw [add_mul, add_mul, add_mul]
      exact add_le_add (add_le_add (add_le_add hsumbound hsumA) hsumB) hlower

end Erdos269Proof

end

/- Inlined local module StrictCountSummation. -/
section


/-! Exact sum over the nonnegative powers of a selected prime. -/

namespace Erdos269Proof

open scoped Classical

theorem smoothLogCount_of_nonpos {P : Finset ℕ} {t : ℝ} (ht : t ≤ 0) :
    smoothLogCount P t = 0 := by
  unfold smoothLogCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨hsmooth, hlog⟩ := mem_smoothLogPoints.mp hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hsmooth.1
  exact (not_lt_of_ge (ht.trans (Real.log_nonneg hone))) hlog

theorem smoothLogCount_telescope {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (t : ℝ) (k : ℕ) :
    smoothLogCount P t =
      (∑ j ∈ Finset.range k, smoothLogCount (P.erase (p : ℕ))
        (t - (j : ℝ) * Real.log (p : ℕ))) +
      smoothLogCount P (t - (k : ℝ) * Real.log (p : ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit := strict_count_first_layer hP p (t - (k : ℝ) * Real.log (p : ℕ))
    rw [strictComplementCount_eq_smoothLogCount_erase hP] at hsplit
    have htime : t - (k : ℝ) * Real.log (p : ℕ) - Real.log (p : ℕ) =
        t - ((k + 1 : ℕ) : ℝ) * Real.log (p : ℕ) := by push_cast; ring
    rw [htime] at hsplit
    rw [Finset.sum_range_succ, ih, hsplit]
    ac_rfl

theorem smoothLogCount_sum_erase {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (t : ℝ) :
    smoothLogCount P t = ∑ j ∈ Finset.range ⌈t / Real.log (p : ℕ)⌉₊,
      smoothLogCount (P.erase (p : ℕ)) (t - (j : ℝ) * Real.log (p : ℕ)) := by
  have hlog : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast (hP p p.property).one_lt)
  have hcap : t ≤ (⌈t / Real.log (p : ℕ)⌉₊ : ℝ) * Real.log (p : ℕ) :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have htail := smoothLogCount_telescope hP p t ⌈t / Real.log (p : ℕ)⌉₊
  rw [smoothLogCount_of_nonpos (sub_nonpos.mpr hcap), add_zero] at htail
  exact htail

theorem smoothLogCount_empty (t : ℝ) :
    smoothLogCount ∅ t = if 0 < t then 1 else 0 := by
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, smoothLogCount]
    have hpoints : smoothLogPoints ∅ t = {1} := by
      ext n
      rw [mem_smoothLogPoints, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, _⟩
        rw [← smoothExponentValue_reconstruct hn]
        simp [smoothExponentValue]
      · rintro rfl
        exact ⟨smooth_one ((∅ : Finset ℕ) : Set ℕ),
          by simpa only [Nat.cast_one, Real.log_one] using ht⟩
    rw [hpoints, Finset.card_singleton]
  · rw [ite_eq_right ht, smoothLogCount_of_nonpos (le_of_not_gt ht)]

theorem smoothLogCount_singleton {p : ℕ} (hp : p.Prime) (t : ℝ) :
    smoothLogCount {p} t = ⌈t / Real.log p⌉₊ := by
  let q : (↑({p} : Finset ℕ) : Type) := ⟨p, Finset.mem_singleton_self p⟩
  have hprime : ∀ s ∈ ({p} : Finset ℕ), s.Prime := by
    intro s hs
    rwa [Finset.mem_singleton.mp hs]
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [smoothLogCount_sum_erase hprime q]
  change (∑ j ∈ Finset.range ⌈t / Real.log p⌉₊,
    smoothLogCount (({p} : Finset ℕ).erase p) (t - (j : ℝ) * Real.log p)) = _
  rw [Finset.erase_singleton]
  calc
    _ = ∑ _j ∈ Finset.range ⌈t / Real.log p⌉₊, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hfrac := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      have ht : 0 < t - (j : ℝ) * Real.log p := sub_pos.mpr ((lt_div_iff₀ hlog).mp hfrac)
      rw [smoothLogCount_empty, ite_eq_left ht]
    _ = _ := by simp

end Erdos269Proof

end

/- Inlined local module StrictAsymptoticSmooth. -/
section





/-! The uniform strict smooth count with its two explicit coefficients. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def strictSmoothLeading (P : Finset ℕ) : ℝ :=
  1 / ((P.card.factorial : ℝ) * ∏ p ∈ P, Real.log (p : ℝ))

noncomputable def strictSmoothSecond (P : Finset ℕ) : ℝ :=
  strictSmoothLeading P * (P.card : ℝ) * (∑ p ∈ P, Real.log (p : ℝ)) / 2

private theorem log_natPrime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

theorem strictSmoothLeading_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 < strictSmoothLeading P := by
  unfold strictSmoothLeading
  have hprod : 0 < ∏ p ∈ P, Real.log (p : ℝ) :=
    Finset.prod_pos (fun p hp => log_natPrime_pos (hP p hp))
  have hfact : 0 < (P.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos P.card
  positivity

private theorem strictSmoothLeading_erase {P : Finset ℕ} {p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ P) :
    strictSmoothLeading P =
      strictSmoothLeading (P.erase p) /
        ((((P.erase p).card : ℝ) + 1) * Real.log (p : ℝ)) := by
  have hcard := Finset.card_erase_add_one hp
  have hprod := Finset.prod_erase_mul P (fun q : ℕ => Real.log (q : ℝ)) hp
  have hlog := log_natPrime_pos (hP p hp)
  have hfact : 0 < ((P.erase p).card.factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (P.erase p).card
  have heraseprod : 0 < ∏ q ∈ P.erase p, Real.log (q : ℝ) :=
    Finset.prod_pos (fun q hq => log_natPrime_pos (hP q (Finset.mem_of_mem_erase hq)))
  unfold strictSmoothLeading
  rw [← hprod, ← hcard, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem strictSmoothSecond_erase {P : Finset ℕ} {p : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hp : p ∈ P) (hr : 0 < (P.erase p).card) :
    strictSmoothSecond P =
      strictSmoothLeading (P.erase p) / 2 +
        strictSmoothSecond (P.erase p) / (((P.erase p).card : ℝ) * Real.log (p : ℝ)) := by
  have hcard := Finset.card_erase_add_one hp
  have hsum := Finset.sum_erase_add P (fun q : ℕ => Real.log (q : ℝ)) hp
  have hlog := log_natPrime_pos (hP p hp)
  have hrR : 0 < ((P.erase p).card : ℝ) := by exact_mod_cast hr
  unfold strictSmoothSecond
  rw [strictSmoothLeading_erase hP hp, ← hsum, ← hcard, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem strict_smooth_count_pair_two_term {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {c : ℝ} {κ : ℕ}
    (htype : RotationFiniteType (Real.log p / Real.log q) κ c) (hκ : 0 < κ) :
    StrictTwoTermExpansion (smoothLogCount {p, q}) 2
      (strictSmoothLeading {p, q}) (strictSmoothSecond {p, q}) (rotationPowerSaving κ) := by
  let P : Finset ℕ := {p, q}
  have hP : ∀ k ∈ P, k.Prime := by
    intro k hk
    have hk' : k = p ∨ k = q := by simpa [P] using hk
    rcases hk' with (rfl | rfl)
    · exact hp
    · exact hq
  let p' : P := ⟨p, by simp [P]⟩
  have hnot : p ∉ ({q} : Finset ℕ) := by simpa using hpq
  have hcard : P.card = 2 := by simp [P, Finset.card_insert_of_notMem hnot]
  have herase : P.erase p = {q} := Finset.erase_insert hnot
  have hcount : smoothLogCount P = fun t =>
      ∑ i ∈ Finset.range ⌈t / Real.log p⌉₊, ⌈(t - (i : ℝ) * Real.log p) / Real.log q⌉₊ := by
    funext t
    have hh := smoothLogCount_sum_erase hP p' t
    change smoothLogCount P t = ∑ i ∈ Finset.range ⌈t / Real.log p⌉₊,
      smoothLogCount (P.erase p) (t - (i : ℝ) * Real.log p) at hh
    rw [herase] at hh
    simpa only [smoothLogCount_singleton hq] using hh
  have hlead : strictSmoothLeading P = 1 / (2 * Real.log p * Real.log q) := by
    unfold strictSmoothLeading
    rw [hcard]
    simp only [P, Finset.prod_insert hnot, Finset.prod_singleton]
    norm_num [Nat.factorial]
    ring
  have hsecond : strictSmoothSecond P = (Real.log p + Real.log q) / (2 * Real.log p * Real.log q) := by
    unfold strictSmoothSecond
    rw [hlead, hcard]
    simp only [P, Finset.sum_insert hnot, Finset.sum_singleton, Nat.cast_ofNat]
    ring
  change StrictTwoTermExpansion (smoothLogCount P) 2
    (strictSmoothLeading P) (strictSmoothSecond P) (rotationPowerSaving κ)
  rw [hcount, hlead, hsecond]
  exact strict_two_period_ceiling_asymptotic (log_natPrime_pos hp) (log_natPrime_pos hq) htype hκ

theorem strict_smooth_count_two_term {P : Finset ℕ} (hP : ∀ k ∈ P, k.Prime)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) {c : ℝ} {κ : ℕ}
    (htype : RotationFiniteType (Real.log p / Real.log q) κ c) (hκ : 0 < κ) :
    StrictTwoTermExpansion (smoothLogCount P) P.card
      (strictSmoothLeading P) (strictSmoothSecond P) (rotationPowerSaving κ) := by
  classical
  revert hP hp hq
  refine Finset.strongInductionOn P ?_
  intro P ih hP hp hq
  let Q : Finset ℕ := {p, q}
  have hQsub : Q ⊆ P := by
    intro k hk
    have hk' : k = p ∨ k = q := by simpa [Q] using hk
    rcases hk' with (rfl | rfl)
    · exact hp
    · exact hq
  have hnot : p ∉ ({q} : Finset ℕ) := by simpa using hpq
  have hcardQ : Q.card = 2 := by simp [Q, Finset.card_insert_of_notMem hnot]
  by_cases heq : Q = P
  · have hbase := strict_smooth_count_pair_two_term (hP p hp) (hP q hq) hpq htype hκ
    change StrictTwoTermExpansion (smoothLogCount Q) 2
      (strictSmoothLeading Q) (strictSmoothSecond Q) (rotationPowerSaving κ) at hbase
    rwa [← heq, hcardQ]
  · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQsub, heq⟩)
    obtain ⟨k, hk, hkQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let V := P.erase k
    have hkne : k ≠ p ∧ k ≠ q := by simpa [Q] using hkQ
    have hpV : p ∈ V := Finset.mem_erase.mpr ⟨hkne.1.symm, hp⟩
    have hqV : q ∈ V := Finset.mem_erase.mpr ⟨hkne.2.symm, hq⟩
    have hPV (j : ℕ) (hj : j ∈ V) : j.Prime := hP j (Finset.mem_of_mem_erase hj)
    have hcard := Finset.card_erase_add_one hk
    have hr : 2 ≤ V.card := by change Q.card < P.card at hlt; rw [hcardQ, ← hcard] at hlt; dsimp [V]; omega
    have hsmall := ih V (Finset.erase_ssubset hk) hPV hpV hqV
    have hσ := (rotationPowerSaving_bounds hκ).2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have hstep := strictTwoTermExpansion_add_period hr hσ (log_natPrime_pos (hP k hk)) hsmall
    rw [← hcard, strictSmoothSecond_erase hP hk (by omega : 0 < V.card),
      strictSmoothLeading_erase hP hk]
    have hfun : smoothLogCount P = fun t => ∑ i ∈ Finset.range ⌈t / Real.log k⌉₊,
        smoothLogCount V (t - (i : ℝ) * Real.log k) := funext (smoothLogCount_sum_erase hP ⟨k, hk⟩)
    rw [hfun]
    exact hstep

theorem strict_smooth_count_two_term_of_logSeparation {P : Finset ℕ}
    (hP : ∀ k ∈ P, k.Prime) (p q : P) (hpq : p ≠ q) {c κ : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) :
    StrictTwoTermExpansion (smoothLogCount P) P.card
      (strictSmoothLeading P) (strictSmoothSecond P)
      (rotationPowerSaving (max 1 ⌈κ⌉₊)) := by
  obtain ⟨d, hd⟩ := rotationFiniteType_of_primeLogSeparation
    (fun k : P => hP k k.property) hc hsep hpq
  exact strict_smooth_count_two_term hP p.property q.property
    (fun h => hpq (Subtype.ext h)) hd
    (zero_lt_one.trans_le (le_max_left _ _))

end Erdos269Proof

end

/- Inlined local module ForcingSampleTaylor. -/
section




/-! Linearizing each genuine strict count at its copied reference time. -/

namespace Erdos269Proof

theorem forcing_taylor_first_order_bound {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f))
    {t g K : ℝ} (hK : 0 ≤ K)
    (hsecond : ∀ x ∈ Set.Icc (min t (t + g)) (max t (t + g)), |deriv (deriv f) x| ≤ K) :
    |f (t + g) - (f t + deriv f t * g)| ≤ K * |g| ^ 2 := by
  let J := Set.Icc (min t (t + g)) (max t (t + g))
  have ht : t ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hg : t + g ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hconvex : Convex ℝ J := convex_Icc _ _
  have hnear (x : ℝ) (hx : x ∈ J) : |x - t| ≤ |g| := by
    change x ∈ Set.Icc (min t (t + g)) (max t (t + g)) at hx
    by_cases hz : 0 ≤ g
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
      rw [abs_of_nonneg hz, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hx
      rw [abs_of_nonpos (le_of_not_ge hz), abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let rest := fun x => f x - deriv f t * x
  have hrest : Differentiable ℝ rest := hf.sub (differentiable_id.const_mul _)
  have hdrest (x : ℝ) : deriv rest x = deriv f x - deriv f t := by
    have hlin : DifferentiableAt ℝ (fun y : ℝ => deriv f t * y) x :=
      (differentiable_id.const_mul _) x
    change deriv (f - (fun y : ℝ => deriv f t * y)) x = deriv f x - deriv f t
    rw [deriv_sub (hf x) hlin, deriv_const_mul_id]
  have hbnd (x : ℝ) (hx : x ∈ J) : ‖deriv rest x‖ ≤ K * |g| := by
    rw [hdrest, Real.norm_eq_abs]
    have hlocal := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
      (fun y _ => hdf y) (fun y hy => by simpa only [Real.norm_eq_abs] using hsecond y hy) hconvex ht hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlocal
    exact hlocal.trans (mul_le_mul_of_nonneg_left (hnear x hx) hK)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := rest)
    (fun x _ => hrest x) hbnd hconvex ht hg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  have he : rest (t + g) - rest t = f (t + g) - (f t + deriv f t * g) := by
    dsimp [rest]
    ring
  rw [he] at hmvt
  simpa only [pow_two, mul_assoc] using hmvt

theorem forcing_strict_count_affine_model_error (P : Finset ℕ) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f))
    {t g K E : ℝ} (hK : 0 ≤ K)
    (hsecond : ∀ x ∈ Set.Icc (min t (t + g)) (max t (t + g)), |deriv (deriv f) x| ≤ K)
    (hcount : |(smoothLogCount P (t + g) : ℝ) - f (t + g)| ≤ E) :
    |(smoothLogCount P (t + g) : ℝ) - (f t + deriv f t * g)| ≤ E + K * |g| ^ 2 := by
  rw [show (smoothLogCount P (t + g) : ℝ) - (f t + deriv f t * g) =
    ((smoothLogCount P (t + g) : ℝ) - f (t + g)) + (f (t + g) - (f t + deriv f t * g)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hcount
    (forcing_taylor_first_order_bound hf hdf hK hsecond))

end Erdos269Proof

end

/- Inlined local module ForcingSamplePrincipal. -/
section




/-! Exact derivatives of the principal two terms of the smooth-count expansion. -/

namespace Erdos269Proof

noncomputable def forcingPrincipal (P : Finset ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  (strictSmoothLeading P * (P.card.descFactorial k : ℝ)) * t ^ (P.card - k) +
    (strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ)) * t ^ (P.card - 1 - k)

theorem forcingPrincipal_zero (P : Finset ℕ) (t : ℝ) :
    forcingPrincipal P 0 t =
      strictSmoothLeading P * t ^ P.card + strictSmoothSecond P * t ^ (P.card - 1) := by
  simp [forcingPrincipal]

theorem forcingPrincipal_hasDerivAt (P : Finset ℕ) (k : ℕ) (t : ℝ) :
    HasDerivAt (forcingPrincipal P k) (forcingPrincipal P (k + 1) t) t := by
  have h₁ := (hasDerivAt_pow (P.card - k) t).const_mul
    (strictSmoothLeading P * (P.card.descFactorial k : ℝ))
  have h₂ := (hasDerivAt_pow (P.card - 1 - k) t).const_mul
    (strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ))
  convert h₁.add h₂ using 1
  · rfl
  · unfold forcingPrincipal
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, ← Nat.sub_sub]
    ring

theorem forcingPrincipal_deriv (P : Finset ℕ) (k : ℕ) :
    deriv (forcingPrincipal P k) = forcingPrincipal P (k + 1) := by
  funext t
  exact (forcingPrincipal_hasDerivAt P k t).deriv

theorem forcingPrincipal_differentiable (P : Finset ℕ) (k : ℕ) :
    Differentiable ℝ (forcingPrincipal P k) :=
  fun t => (forcingPrincipal_hasDerivAt P k t).differentiableAt

theorem forcingSmoothSecond_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    0 ≤ strictSmoothSecond P := by
  unfold strictSmoothSecond
  have hlead := strictSmoothLeading_pos hP
  have hsum : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast (hP p hp).pos)
  positivity

theorem forcingPrincipal_derivative_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    strictSmoothLeading P * (P.card.descFactorial k : ℝ) * t ^ (P.card - k) ≤
      forcingPrincipal P k t ∧
    forcingPrincipal P k t ≤
      (strictSmoothLeading P * (P.card.descFactorial k : ℝ) +
        strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ)) * t ^ (P.card - k) := by
  have hB : 0 ≤ strictSmoothSecond P * ((P.card - 1).descFactorial k : ℝ) :=
    mul_nonneg (forcingSmoothSecond_nonneg hP) (Nat.cast_nonneg _)
  have ht0 : 0 ≤ t := by linarith
  unfold forcingPrincipal
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hB (pow_nonneg ht0 _))
  · rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) hB)

theorem forcingPrincipal_third_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hr : 3 ≤ P.card) {t : ℝ} (ht : 1 ≤ t) :
    0 < forcingPrincipal P 3 t := by
  have hpos : 0 < (P.card.descFactorial 3 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hr)
  have ht0 : 0 < t := by linarith
  exact (mul_pos (mul_pos (strictSmoothLeading_pos hP) hpos) (pow_pos ht0 _)).trans_le
    (forcingPrincipal_derivative_bounds hP 3 ht).1

theorem forcingPrincipal_fourth_zero_of_rank_three {P : Finset ℕ} (hr : P.card = 3) (t : ℝ) :
    forcingPrincipal P 4 t = 0 := by
  simp [forcingPrincipal, hr]

end Erdos269Proof

end

/- Inlined local module ForcingSampleStability. -/
section


/-! The central order model is Lipschitz across event-order walls. -/

namespace Erdos269Proof

theorem forcingSubsetMinimum_close {I : Type*} (phase other : I → ℝ) (S : Finset I)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ i ∈ S, |phase i - other i| ≤ ε) :
    |forcingSubsetMinimum phase S - forcingSubsetMinimum other S| ≤ ε := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa [forcingSubsetMinimum] using hε
  have hphase : (S.image phase).Nonempty := hS.image _
  have hother : (S.image other).Nonempty := hS.image _
  obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (Finset.min'_mem _ hphase)
  obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp (Finset.min'_mem _ hother)
  have hi' := Finset.min'_le _ _ (Finset.mem_image_of_mem other hi)
  have hj' := Finset.min'_le _ _ (Finset.mem_image_of_mem phase hj)
  unfold forcingSubsetMinimum
  rw [dite_eq_left hphase, dite_eq_left hother, ← hei, ← hej, abs_le]
  rw [← hei] at hj'
  rw [← hej] at hi'
  constructor <;> linarith [(abs_le.mp (hclose i hi)).1, (abs_le.mp (hclose j hj)).2]

theorem forcingWeightedMinimum_close {I : Type*} (prime phase other : I → ℝ) (labels : Finset I)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ i ∈ labels, 1 ≤ prime i)
    (hclose : ∀ i ∈ labels, |phase i - other i| ≤ ε) :
    |forcingWeightedMinimum prime phase labels - forcingWeightedMinimum prime other labels| ≤
      (labels.prod prime) * ε := by
  unfold forcingWeightedMinimum
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hexpand : (labels.prod prime) = ∑ S ∈ labels.powerset, ∏ i ∈ S, (prime i - 1) := by
    simpa only [sub_add_cancel] using (Finset.prod_add_one (f := fun i => prime i - 1) labels)
  rw [hexpand, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  have hsub := Finset.mem_powerset.mp hS
  have hproduct : 0 ≤ ∏ i ∈ S, (prime i - 1) :=
    Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (hsub hi)))
  rw [abs_mul, abs_of_nonneg hproduct]
  exact mul_le_mul_of_nonneg_left
    (forcingSubsetMinimum_close phase other S hε (fun i hi => hclose i (hsub hi))) hproduct

theorem forcing_order_model_close {I : Type*} [DecidableEq I]
    (prime phase other : I → ℝ) (reference : List I)
    {ε : ℝ} (hε : 0 ≤ ε) (hp : ∀ i ∈ reference, 1 ≤ prime i)
    (hclose : ∀ i ∈ reference, |phase i - other i| ≤ ε) :
    |(forcingWeightedMinimum prime phase reference.toFinset -
        clockDigitSum (reference.map (fun i => (prime i, phase i)))) -
      (forcingWeightedMinimum prime other reference.toFinset -
        clockDigitSum (reference.map (fun i => (prime i, other i))))| ≤
      (reference.toFinset.prod prime + (reference.map prime).prod - 1) * ε := by
  have hmin := forcingWeightedMinimum_close prime phase other reference.toFinset hε
    (fun i hi => hp i (List.mem_toFinset.mp hi)) (fun i hi => hclose i (List.mem_toFinset.mp hi))
  have hlin := clockDigitSum_map_error reference prime phase other hp hclose
  rw [show
    (forcingWeightedMinimum prime phase reference.toFinset -
      clockDigitSum (reference.map (fun i => (prime i, phase i)))) -
    (forcingWeightedMinimum prime other reference.toFinset -
      clockDigitSum (reference.map (fun i => (prime i, other i)))) =
    (forcingWeightedMinimum prime phase reference.toFinset -
      forcingWeightedMinimum prime other reference.toFinset) -
    (clockDigitSum (reference.map (fun i => (prime i, phase i))) -
      clockDigitSum (reference.map (fun i => (prime i, other i)))) by ring]
  exact (abs_sub _ _).trans ((add_le_add hmin hlin).trans (by ring_nf; exact le_rfl))

theorem forcing_abs_signed_error {D : Type*} [Fintype D]
    (sign : D → ℤ) (actual model : D → ℝ)
    {ε : ℝ} (hclose : ∀ d, |actual d - model d| ≤ ε) :
    |(∑ d, (sign d : ℝ) * actual d) - ∑ d, (sign d : ℝ) * model d| ≤
      (∑ d, |(sign d : ℝ)|) * ε := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← mul_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hclose i) (abs_nonneg _)

end Erdos269Proof

end

/- Inlined local module ForcingSampleCentralModel. -/
section




/-! Relating the exact central clock word to the principal phase-dependent order correction. -/

namespace Erdos269Proof

noncomputable def forcingCentralPhaseModel {P : Finset ℕ} (order : List P)
    (phase : P × ℤ → ℝ) : ℝ :=
  let labels : List (P × ℤ) := order.map (fun q => (q, (0 : ℤ)))
  let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
  forcingWeightedMinimum prime phase labels.toFinset -
    clockDigitSum (labels.map fun a => (prime a, phase a))

theorem forcing_central_labels_perm {P : Finset ℕ} (center : P → ℤ) (t : ℝ)
    (order : List P) (hn : order.Nodup) (hall : ∀ p, p ∈ order) :
    (centralClockOffsets P center t).Perm (order.map fun q => (q, (0 : ℤ))) := by
  have hsorted : (centralClockOffsets P center t).Nodup := by
    unfold centralClockOffsets
    exact (clockSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have hmap : (order.map (fun q => (q, (0 : ℤ)))).Nodup :=
    hn.map (fun _ _ h => congrArg Prod.fst h)
  apply (List.perm_ext_iff_of_nodup hsorted hmap).mpr
  intro a
  rw [mem_centralClockOffsets, List.mem_map]
  constructor
  · intro h
    exact ⟨a.1, hall a.1, Prod.ext rfl h.symm⟩
  · rintro ⟨p, -, rfl⟩
    rfl

theorem forcing_central_labels_pairwise {P : Finset ℕ} (center : P → ℤ) (t : ℝ) :
    (centralClockOffsets P center t).Pairwise
      (fun a b => clockCopyOffset center t a ≤ clockCopyOffset center t b) := by
  classical
  let relation (a b : P × ℤ) := clockCopyOffset center t a ≤ clockCopyOffset center t b
  have : IsTrans (P × ℤ) relation := ⟨fun _ _ _ => le_trans⟩
  have : Std.Total relation := ⟨fun a b => le_total (clockCopyOffset center t a) _⟩
  unfold centralClockOffsets clockSort
  exact List.pairwise_mergeSort' relation _

theorem forcing_actual_central_principal_bound {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) {time : I → ℝ} {center : I → P → ℤ} {H : ℕ} {A middle ε : ℝ}
    (packet : NoncentralClockPacket P time center H A middle ε) (i : I)
    (order : List P) (hn : order.Nodup) (hall : ∀ p, p ∈ order)
    {E K : ℝ} (hK : 0 ≤ K)
    (hcenter : ∀ p, 0 ≤ center i p)
    (hphase : ∀ p, |clockCopyOffset (center i) (time i) (p, (0 : ℤ))| ≤ ε)
    (hcount : ∀ p, let u := time i + clockCopyOffset (center i) (time i) (p, 0)
      |(smoothLogCount P u : ℝ) - forcingPrincipal P 0 u| ≤ E)
    (hsecond : ∀ p, let u := time i + clockCopyOffset (center i) (time i) (p, 0)
      ∀ x ∈ Set.Icc (min (time i) u) (max (time i) u), |forcingPrincipal P 2 x| ≤ K) :
    |(clockDigitSum (clockWordAtCutoffs P (time i) (-middle) middle) -
        forcingActualReferenceDigits center order i) -
      forcingPrincipal P 1 (time i) *
        forcingCentralPhaseModel order (clockCopyOffset (center i) (time i))| ≤
      2 * ((∏ p : P, ((p : ℕ) : ℝ)) - 1) * (E + K * ε ^ 2) := by
  classical
  let actual := centralClockOffsets P (center i) (time i)
  let basis : List (P × ℤ) := order.map (fun q => (q, (0 : ℤ)))
  let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
  let phase := clockCopyOffset (center i) (time i)
  have hperm : actual.Perm basis := forcing_central_labels_perm _ _ order hn hall
  have hnActual : actual.Nodup := hperm.nodup_iff.mpr (hn.map (fun _ _ h => congrArg Prod.fst h))
  have hsort : actual.Pairwise (fun a b => phase a ≤ phase b) :=
    forcing_central_labels_pairwise _ _
  have hp (a : P × ℤ) (_ : a ∈ actual) : 1 ≤ prime a := by
    change (1 : ℝ) ≤ ((a.1 : ℕ) : ℝ)
    exact_mod_cast (hP a.1 a.1.property).one_lt.le
  have hlocal : ∀ a ∈ actual, |(smoothLogCount P (time i + phase a) : ℝ) -
      (forcingPrincipal P 0 (time i) + forcingPrincipal P 1 (time i) * phase a)| ≤ E + K * ε ^ 2 := by
    rintro ⟨p, z⟩ ha
    have hz : z = 0 := mem_centralClockOffsets.mp ha
    subst z
    have hh := forcing_strict_count_affine_model_error P (forcingPrincipal_differentiable P 0)
      (by rw [forcingPrincipal_deriv]; exact forcingPrincipal_differentiable P 1)
      (t := time i) (g := phase (p, 0)) hK (by simpa only [forcingPrincipal_deriv] using hsecond p)
      (hcount p)
    rw [forcingPrincipal_deriv] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hphase p) 2) hK))
  have hbound := strict_count_order_correction_approx P actual basis prime phase
    hperm hnActual hsort hp hlocal
  have hdigit (a : P × ℤ) (ha : a.2 = 0) :
      primeClockDigit P (clockCopyEvent (center i) a) =
        (prime a, (smoothLogCount P (time i + phase a) : ℝ)) := by
    unfold primeClockDigit
    rw [primeClockTime_clockCopyEvent (by rw [ha, add_zero]; exact hcenter a.1)]
    rfl
  have hmapActual : actual.map (fun a => primeClockDigit P (clockCopyEvent (center i) a)) =
      actual.map (fun a => (prime a, (smoothLogCount P (time i + phase a) : ℝ))) := by
    apply List.map_congr_left
    exact fun a ha => hdigit a (mem_centralClockOffsets.mp ha)
  have hmapBasis : basis.map (fun a => primeClockDigit P (clockCopyEvent (center i) a)) =
      basis.map (fun a => (prime a, (smoothLogCount P (time i + phase a) : ℝ))) := by
    apply List.map_congr_left
    exact fun a ha => hdigit a (mem_centralClockOffsets.mp (hperm.mem_iff.mpr ha))
  have hRef : forcingActualReferenceDigits center order i =
      clockDigitSum (basis.map (fun a => primeClockDigit P (clockCopyEvent (center i) a))) := by
    simp [forcingActualReferenceDigits, basis, List.map_map, Function.comp_def]
  have hproduct : (actual.map prime).prod = ∏ p : P, ((p : ℕ) : ℝ) :=
    centralClockOffsets_labels_prod _ _
  have hsets : basis.toFinset = actual.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact hperm.mem_iff.symm
  have hModel : forcingCentralPhaseModel order phase =
      forcingWeightedMinimum prime phase actual.toFinset -
        clockDigitSum (basis.map fun a => (prime a, phase a)) := by
    change (forcingWeightedMinimum prime phase basis.toFinset -
      clockDigitSum (basis.map fun a => (prime a, phase a))) = _
    rw [hsets]
  rw [packet.centerActual i, hmapActual, hRef, hmapBasis, hModel, ← hproduct]
  exact hbound

end Erdos269Proof

end

/- Inlined local module ForcingSampleAffinePhase. -/
section


/-! Affine clock charts give translated main phases and affine auxiliary phases. -/

namespace Erdos269Proof

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem clockDigitSum_chart_affine {J : Type*}
    (order : List J) (prime gap : J → ℝ) (chart : J → E →L[ℝ] ℝ) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ y : E,
      clockDigitSum (order.map (fun a => (prime a, gap a + chart a y))) =
        clockDigitSum (order.map (fun a => (prime a, gap a))) + ℓ y := by
  induction order with
  | nil => exact ⟨0, fun y => by simp [clockDigitSum]⟩
  | cons a tail ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    refine ⟨((prime a - 1) * (tail.map prime).prod) • chart a + ℓ, fun y => ?_⟩
    simp only [List.map_cons, clockDigitSum, List.map_map, Function.comp_def,
      hℓ, add_apply, smul_apply, smul_eq_mul]
    ring

theorem forcingCentralPhaseModel_close {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (order : List P) (phase other : P × ℤ → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ p, |phase (p, 0) - other (p, 0)| ≤ ε) :
    |forcingCentralPhaseModel order phase - forcingCentralPhaseModel order other| ≤
      (let labels := order.map (fun p => (p, (0 : ℤ)))
       let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
       labels.toFinset.prod prime + (labels.map prime).prod - 1) * ε := by
  unfold forcingCentralPhaseModel
  apply forcing_order_model_close _ _ _ _ hε
  · intro a _
    exact_mod_cast (hP a.1 a.1.property).one_lt.le
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    exact hclose p

theorem forcingCentralPhaseModel_chart_translate {P : Finset ℕ} (order : List P)
    (chart : P → E →L[ℝ] ℝ) (offset : E) (y : E) :
    forcingCentralPhaseModel order (fun a => chart a.1 offset + chart a.1 y) =
      forcingCentralPhaseModel order (fun a => chart a.1 (y + offset)) := by
  simp only [map_add, add_comm]

theorem forcingWeightedMinimum_clockLabels_eq {P : Finset ℕ} (order : List P)
    (hn : order.Nodup) (phase : P → ℝ) :
    forcingWeightedMinimum (fun a : P × ℤ => ((a.1 : ℕ) : ℝ)) (fun a => phase a.1)
      (order.map (fun p => (p, (0 : ℤ)))).toFinset =
      forcingWeightedMinimum (fun p : P => ((p : ℕ) : ℝ)) phase order.toFinset := by
  classical
  let rel (a b : P) := phase a ≤ phase b
  let sorted := order.mergeSort (fun a b => decide (rel a b))
  let label (p : P) : P × ℤ := (p, 0)
  have hl : Function.Injective label := fun _ _ h => congrArg Prod.fst h
  have hperm : sorted.Perm order := List.mergeSort_perm order _
  have hnSorted : sorted.Nodup := hperm.nodup_iff.mpr hn
  have : IsTrans P rel := ⟨fun _ _ _ => le_trans⟩
  have : Std.Total rel := ⟨fun a b => le_total (phase a) (phase b)⟩
  have hsorted : sorted.Pairwise rel := List.pairwise_mergeSort' rel order
  have hlSorted : (sorted.map label).Pairwise (fun a b => phase a.1 ≤ phase b.1) := by
    rw [List.pairwise_map]
    exact hsorted
  have hset : sorted.toFinset = order.toFinset := by
    ext p
    simp only [List.mem_toFinset]
    exact hperm.mem_iff
  have hlset : (sorted.map label).toFinset = (order.map label).toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact (hperm.map label).mem_iff
  change forcingWeightedMinimum (fun a : P × ℤ => ((a.1 : ℕ) : ℝ)) (fun a => phase a.1)
    (order.map label).toFinset = forcingWeightedMinimum (fun p : P => ((p : ℕ) : ℝ)) phase order.toFinset
  rw [← hset, ← hlset,
    ← chronological_clockDigitSum_eq_weightedMinimum _ _ _ hnSorted hsorted,
    ← chronological_clockDigitSum_eq_weightedMinimum _ _ _ (hnSorted.map hl) hlSorted,
    List.map_map] <;> rfl

theorem forcingCentralPhaseModel_chart_translate_add_affine {P : Finset ℕ}
    (order : List P) (hn : order.Nodup) (chart : P → E →L[ℝ] ℝ) (offset : E) :
    ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ, ∀ y,
      forcingCentralPhaseModel order (fun a => chart a.1 offset + chart a.1 y) =
        forcingWeightedMinimum (fun p : P => ((p : ℕ) : ℝ)) (fun p => chart p (y + offset))
          order.toFinset + (b + ℓ y) := by
  let labels := order.map (fun p => (p, (0 : ℤ)))
  let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
  obtain ⟨ℓ, hℓ⟩ := clockDigitSum_chart_affine labels prime
    (fun a => chart a.1 offset) (fun a => chart a.1)
  refine ⟨-clockDigitSum (labels.map (fun a => (prime a, chart a.1 offset))), -ℓ, fun y => ?_⟩
  change forcingWeightedMinimum prime (fun a => chart a.1 offset + chart a.1 y) labels.toFinset -
    clockDigitSum (labels.map (fun a => (prime a, chart a.1 offset + chart a.1 y))) = _
  rw [hℓ y]
  have he : (fun p : P => chart p (y + offset)) = (fun p => chart p offset + chart p y) := by
    funext p
    rw [map_add, add_comm]
  rw [he, ← forcingWeightedMinimum_clockLabels_eq order hn, neg_apply]
  ring

theorem forcingCentralPhaseModel_chart_close {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (order : List P)
    (gap : P → ℝ) (chart : P → E →L[ℝ] ℝ) (x y : E)
    {L : ℝ} (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L) :
    |forcingCentralPhaseModel order (fun a => gap a.1 + chart a.1 x) -
      forcingCentralPhaseModel order (fun a => gap a.1 + chart a.1 y)| ≤
      (let labels := order.map (fun p => (p, (0 : ℤ)))
       let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
       labels.toFinset.prod prime + (labels.map prime).prod - 1) * (L * dist x y) := by
  apply forcingCentralPhaseModel_close hP order _ _ (mul_nonneg hL dist_nonneg)
  intro p
  rw [show gap p + chart p x - (gap p + chart p y) = chart p x - chart p y by ring,
    ← map_sub, ← Real.norm_eq_abs, dist_eq_norm]
  exact ((chart p).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (hchart p) (norm_nonneg _))

theorem forcingCentralPhaseModel_chart_eqOn_affine {P : Finset ℕ}
    {S : Set E} (order : List P) (hn : order.Nodup)
    (gap : P → ℝ) (chart : P → E →L[ℝ] ℝ)
    (hstable : ∀ y ∈ S, ∀ p q, gap p ≤ gap q → gap p + chart p y ≤ gap q + chart q y) :
    ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ,
      EqOn (fun y => forcingCentralPhaseModel order (fun a => gap a.1 + chart a.1 y))
        (fun y => b + ℓ y) S := by
  classical
  let reference := order.map (fun p => (p, (0 : ℤ)))
  let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
  let rel (a b : P × ℤ) := gap a.1 ≤ gap b.1
  let sorted := reference.mergeSort (fun a b => decide (rel a b))
  have hperm : sorted.Perm reference := List.mergeSort_perm reference _
  have hnRef : reference.Nodup := hn.map (fun _ _ h => congrArg Prod.fst h)
  have hnSorted : sorted.Nodup := hperm.nodup_iff.mpr hnRef
  have : IsTrans (P × ℤ) rel := ⟨fun _ _ _ => le_trans⟩
  have : Std.Total rel := ⟨fun a b => le_total (gap a.1) (gap b.1)⟩
  have hsorted : sorted.Pairwise rel := List.pairwise_mergeSort' rel reference
  have hset : sorted.toFinset = reference.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact hperm.mem_iff
  obtain ⟨ℓs, hℓs⟩ := clockDigitSum_chart_affine sorted prime
    (fun a => gap a.1) (fun a => chart a.1)
  obtain ⟨ℓr, hℓr⟩ := clockDigitSum_chart_affine reference prime
    (fun a => gap a.1) (fun a => chart a.1)
  refine ⟨clockDigitSum (sorted.map (fun a => (prime a, gap a.1))) -
    clockDigitSum (reference.map (fun a => (prime a, gap a.1))), ℓs - ℓr, ?_⟩
  intro y hy
  let value (a : P × ℤ) := gap a.1 + chart a.1 y
  have horder : sorted.Pairwise (fun a b => value a ≤ value b) :=
    hsorted.imp (fun h => hstable y hy _ _ h)
  have he := chronological_clockDigitSum_eq_weightedMinimum prime value sorted hnSorted horder
  rw [hset] at he
  change forcingWeightedMinimum prime value reference.toFinset -
    clockDigitSum (reference.map (fun a => (prime a, value a))) = _
  rw [← he, hℓs y, hℓr y]
  simp only [sub_apply]
  ring

theorem forcingCentralPhaseModel_chart_affine_of_pair_gap {P : Finset ℕ} (order : List P)
    (hn : order.Nodup) (gap : P → ℝ) (chart : P → E →L[ℝ] ℝ)
    {w L : ℝ} (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L)
    (hgap : ∀ p q, p ≠ q → 2 * (L * w) ≤ |gap p - gap q|) :
    ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ,
      EqOn (fun y => forcingCentralPhaseModel order (fun a => gap a.1 + chart a.1 y))
        (fun y => b + ℓ y) (Metric.closedBall (0 : E) w) := by
  apply forcingCentralPhaseModel_chart_eqOn_affine order hn gap chart
  intro y hy p q hpq
  by_cases he : p = q
  · subst q
    rfl
  have hyw : ‖y‖ ≤ w := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hbound (a : P) : |chart a y| ≤ L * w := by
    rw [← Real.norm_eq_abs]
    exact (chart a).le_opNorm y |>.trans (mul_le_mul (hchart a) hyw (norm_nonneg _) hL)
  have hg := hgap p q he
  rw [abs_of_nonpos (sub_nonpos.mpr hpq)] at hg
  linarith [(abs_le.mp (hbound p)).2, (abs_le.mp (hbound q)).1]

end Erdos269Proof

end

/- Inlined local module ForcingClockPhaseGeometry. -/
section



/-! Physical phase comparisons for main, short, and long clock shifts. -/

namespace Erdos269Proof

noncomputable def forcingClockTime {P : Finset ℕ} (ref : P) : (P → ℤ) →+ ℝ where
  toFun e := (e ref : ℝ) * Real.log (ref : ℕ)
  map_zero' := by simp
  map_add' e f := by simp [Int.cast_add, add_mul]

noncomputable def forcingClockRelativePhase {P : Finset ℕ} (ref : P) : (P → ℤ) →+ (P → ℝ) where
  toFun e p := forcingClockTime p e - forcingClockTime ref e
  map_zero' := by ext p; simp
  map_add' e f := by ext p; simp only [map_add, Pi.add_apply]; ring

theorem forcingClockRelativePhase_apply {P : Finset ℕ} (ref : P) (e : P → ℤ) (p : P) :
    forcingClockRelativePhase ref e p =
      (e p : ℝ) * Real.log (p : ℕ) - (e ref : ℝ) * Real.log (ref : ℕ) := rfl

theorem forcingClockRelativePhase_pair_gap {P : Finset ℕ} {c κ B : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (hB : 1 ≤ B) (ref : P) (e : P → ℤ) (hcap : ∀ p, |(e p : ℝ)| ≤ B)
    {p q : P} (hpq : p ≠ q) (hnz : e p ≠ 0 ∨ e q ≠ 0) :
    c * B ^ (-κ) ≤ |forcingClockRelativePhase ref e p - forcingClockRelativePhase ref e q| := by
  rw [forcingClockRelativePhase_apply, forcingClockRelativePhase_apply, sub_sub_sub_cancel_right]
  exact forcing_clock_pair_gap hsep hB e hcap hpq hnz

theorem forcing_sum_clock_coordinates_le {P : Finset ℕ} {ι : Type*}
    (S : Finset ι) (clock : ι → P → ℤ) (H : ι → ℝ)
    (hcap : ∀ j ∈ S, ∀ p, |(clock j p : ℝ)| ≤ H j) (p : P) :
    |(((∑ j ∈ S, clock j) p : ℤ) : ℝ)| ≤ ∑ j ∈ S, H j := by
  rw [Finset.sum_apply, Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => hcap j hj p))

theorem forcing_sum_clock_spread_le {P : Finset ℕ} {ι : Type*}
    (ref : P) (S : Finset ι) (clock : ι → P → ℤ) (δ : ι → ℝ)
    (hspread : ∀ j ∈ S, ∀ p, |forcingClockRelativePhase ref (clock j) p| ≤ δ j) (p : P) :
    |forcingClockRelativePhase ref (∑ j ∈ S, clock j) p| ≤ ∑ j ∈ S, δ j := by
  rw [map_sum, Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => hspread j hj p))

theorem forcing_nonempty_backward_sum {P : Finset ℕ} {ι : Type*}
    {S : Finset ι} (hS : S.Nonempty) (clock : ι → P → ℤ)
    (hback : ∀ j ∈ S, ∀ p, clock j p < 0) (p : P) :
    (∑ j ∈ S, clock j) p < 0 := by
  rw [Finset.sum_apply]
  obtain ⟨a, ha⟩ := hS
  have h := Finset.sum_lt_sum (fun j hj => (hback j hj p).le)
    ⟨a, ha, hback a ha p⟩
  simpa using h

section Phase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem forcing_main_offset_outside_ball {P : Finset ℕ}
    (chart : P → E →L[ℝ] ℝ) (offset : E) (actual : P → ℝ)
    {L w ε gap : ℝ} (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L)
    (hnear : ∀ p, |chart p offset - actual p| ≤ ε) (hmargin : L * w + ε < gap)
    (hspread : ∃ p, gap ≤ |actual p|) :
    -offset ∉ Metric.closedBall (0 : E) w := by
  intro h
  obtain ⟨p, hp⟩ := hspread
  have ho : ‖offset‖ ≤ w := by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using h
  have hm : |chart p offset| ≤ L * w := by
    rw [← Real.norm_eq_abs]
    exact ((chart p).le_opNorm offset).trans (mul_le_mul (hchart p) ho (norm_nonneg _) hL)
  have ht := abs_sub (actual p - chart p offset) (-chart p offset)
  rw [sub_neg_eq_add, sub_add_cancel, abs_neg, abs_sub_comm (actual p) (chart p offset)] at ht
  linarith only [hm, hp, ht, hnear p, hmargin]

theorem forcing_auxiliary_model_affine {P : Finset ℕ}
    (order : List P) (hn : order.Nodup) (chart : P → E →L[ℝ] ℝ)
    (ref : P) (clock : P → ℤ) (extra : P → ℝ) {c κ B w L δ : ℝ}
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ) (hB : 1 ≤ B)
    (hclock : ∀ p, clock p < 0 ∧ |(clock p : ℝ)| ≤ B)
    (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L) (hextra : ∀ p, |extra p| ≤ δ)
    (hmargin : 2 * (L * w) + 2 * δ ≤ c * B ^ (-κ)) :
    ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ, Set.EqOn
      (fun y => forcingCentralPhaseModel order
        (fun a => (forcingClockRelativePhase ref clock a.1 + extra a.1) + chart a.1 y))
      (fun y => b + ℓ y) (Metric.closedBall (0 : E) w) := by
  let phase := forcingClockRelativePhase ref clock
  apply forcingCentralPhaseModel_chart_affine_of_pair_gap order hn
    (fun p => phase p + extra p) chart hL hchart
  intro p q hpq
  have hraw : c * B ^ (-κ) ≤ |phase p - phase q| :=
    forcingClockRelativePhase_pair_gap hsep hB ref clock (fun i => (hclock i).2) hpq
      (Or.inl (hclock p).1.ne)
  have he : |extra p - extra q| ≤ δ + δ := (abs_sub _ _).trans (add_le_add (hextra p) (hextra q))
  have ht := abs_sub (phase p + extra p - (phase q + extra q)) (extra p - extra q)
  rw [show phase p + extra p - (phase q + extra q) - (extra p - extra q) = phase p - phase q by ring] at ht
  linarith only [he, ht, hraw, hmargin]

theorem forcingCentralPhaseModel_zero {P : Finset ℕ} (order : List P) (hn : order.Nodup) :
    forcingCentralPhaseModel order (0 : P × ℤ → ℝ) = 0 := by
  let labels := order.map (fun p => (p, (0 : ℤ)))
  let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
  have hlabel : labels.Nodup := hn.map (fun _ _ h => congrArg Prod.fst h)
  change forcingWeightedMinimum prime 0 labels.toFinset -
    clockDigitSum (labels.map (fun a => (prime a, (0 : P × ℤ → ℝ) a))) = 0
  rw [← chronological_clockDigitSum_eq_weightedMinimum prime (0 : P × ℤ → ℝ) labels hlabel
    (List.pairwise_of_forall (fun _ _ => le_rfl))]
  exact sub_self _

theorem forcing_main_chart_sum_error {P : Finset ℕ} {I : Type*}
    (ref : P) (chart : P → E →L[ℝ] ℝ) (offset : I → E) (clock : I → P → ℤ)
    (T : Finset I) (budget : I → ℝ)
    (hbudget : ∀ i ∈ T, ∀ p, |chart p (offset i) - forcingClockRelativePhase ref (clock i) p| ≤ budget i)
    (p : P) :
    |chart p (∑ i ∈ T, offset i) - forcingClockRelativePhase ref (∑ i ∈ T, clock i) p| ≤
      ∑ i ∈ T, budget i := by
  rw [map_sum, map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => hbudget i hi p))

theorem forcingCentralPhaseModel_chart_controls {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (order : List P) (hn : order.Nodup)
    (gap : P → ℝ) (chart : P → E →L[ℝ] ℝ)
    {L K S : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hchart : ∀ p, ‖chart p‖ ≤ L) (hgap : ∀ p, |gap p| ≤ S)
    (horderCost : (let labels := order.map (fun p => (p, (0 : ℤ)))
      let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
      labels.toFinset.prod prime + (labels.map prime).prod - 1) ≤ K) :
    let f (y : E) := forcingCentralPhaseModel order (fun a => gap a.1 + chart a.1 y)
    Continuous f ∧ (∀ x y, |f x - f y| ≤ (K * L) * dist x y) ∧
      ∀ y, |f y| ≤ K * (S + L * ‖y‖) := by
  intro f
  have hclose (x y : E) : |f x - f y| ≤ (K * L) * dist x y := by
    rw [mul_assoc]
    exact (forcingCentralPhaseModel_chart_close hP order gap chart x y hL hchart).trans
      (mul_le_mul_of_nonneg_right horderCost (by positivity))
  let C : NNReal := ⟨K * L, by positivity⟩
  have hLip : LipschitzWith C f := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Real.dist_eq]
    change |f x - f y| ≤ (K * L) * dist x y
    exact hclose x y)
  refine ⟨hLip.continuous, hclose, fun y => ?_⟩
  have hbound (p : P) : |gap p + chart p y - (0 : ℝ)| ≤ S + L * ‖y‖ := by
    rw [sub_zero]
    apply (abs_add_le _ _).trans (add_le_add (hgap p) ?_)
    rw [← Real.norm_eq_abs]
    exact ((chart p).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hchart p) (norm_nonneg _))
  have h := forcingCentralPhaseModel_close hP order (fun a => gap a.1 + chart a.1 y) 0
    (ε := S + L * ‖y‖) (by positivity) hbound
  rw [forcingCentralPhaseModel_zero order hn, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right horderCost (by positivity))

end Phase

end Erdos269Proof

end

/- Inlined local module ForcingClockRosterGeometry. -/
section



/-! The actual signed packet has a unique unshifted main copy and affine auxiliary copies. -/

namespace Erdos269Proof

def forcingClockMainTags {M A : Type*} [Fintype M] [DecidableEq M] [DecidableEq A]
    (S : Finset (Option (M ⊕ A))) : Finset M :=
  Finset.univ.filter (fun m => some (.inl m) ∈ S)

def forcingClockLongTags {M A : Type*} [Fintype A] [DecidableEq M] [DecidableEq A]
    (S : Finset (Option (M ⊕ A))) : Finset A :=
  Finset.univ.filter (fun a => some (.inr a) ∈ S)

theorem forcing_clock_tag_sum {M A G : Type*} [Fintype M] [Fintype A]
    [DecidableEq M] [DecidableEq A] [AddCommMonoid G]
    (S : Finset (Option (M ⊕ A))) (f : Option (M ⊕ A) → G) :
    (∑ a ∈ S, f a) = (if none ∈ S then f none else 0) +
      (∑ m ∈ forcingClockMainTags S, f (some (.inl m))) +
      ∑ a ∈ forcingClockLongTags S, f (some (.inr a)) := by
  have hS : Finset.univ.filter (fun a => a ∈ S) = S := by ext a; simp
  calc
    _ = ∑ a, if a ∈ S then f a else 0 := by rw [← Finset.sum_filter, hS]
    _ = _ := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      rw [forcingClockMainTags, forcingClockLongTags, Finset.sum_filter, Finset.sum_filter, add_assoc]

def forcingClockRosterTags (long main : ℕ) : List (Option (Fin main ⊕ Fin long)) :=
  List.ofFn (fun a : Fin long => some (.inr a)) ++
    none :: List.ofFn (fun j : Fin main => some (.inl j))

theorem forcingClockRosterTags_nodup (long main : ℕ) :
    (forcingClockRosterTags long main).Nodup := by
  unfold forcingClockRosterTags
  apply List.nodup_append'.mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    exact fun _ _ e => Sum.inr.inj (Option.some.inj e)
  · rw [List.nodup_cons, List.nodup_ofFn]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      simp at hi
    · exact fun _ _ e => Sum.inl.inj (Option.some.inj e)
  · intro a ha hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rcases List.mem_cons.mp hb with h | h
    · simp at h
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      simp at hi

theorem forcingClockRosterTags_map {G : Type*} (long main : List G) (short : G) :
    (forcingClockRosterTags long.length main.length).map
      (fun | none => short | some (.inl j) => main.get j | some (.inr a) => long.get a) =
    long ++ short :: main := by
  simp [forcingClockRosterTags, List.map_ofFn, Function.comp_def]

abbrev forcingClockRosterValue {P : Finset ℕ} {M A : Type*}
    (mainClock : M → P → ℤ) (long : A → P → ℤ) (short : P → ℤ) : Option (M ⊕ A) → P → ℤ :=
  fun | none => short | some (.inl i) => mainClock i | some (.inr i) => long i

abbrev forcingClockRosterWord {P : Finset ℕ} {m n : ℕ}
    (mainClock : Fin m → P → ℤ) (long : Fin n → P → ℤ) (short : P → ℤ) : List (P → ℤ) :=
  (forcingClockRosterTags n m).map (forcingClockRosterValue mainClock long short)

abbrev ForcingClockRosterIndex {P : Finset ℕ} {m n : ℕ}
    (mainClock : Fin m → P → ℤ) (long : Fin n → P → ℤ) (short : P → ℤ) :=
  Fin (forcingPacketTerms (forcingClockRosterWord mainClock long short)).length

abbrev forcingClockRosterSelected {P : Finset ℕ} {m n : ℕ}
    (mainClock : Fin m → P → ℤ) (long : Fin n → P → ℤ) (short : P → ℤ)
    (i : ForcingClockRosterIndex mainClock long short) : Finset (Option (Fin m ⊕ Fin n)) :=
  (forcingClockCopyAt (forcingClockRosterValue mainClock long short) (forcingClockRosterTags n m) i).selected

noncomputable def forcingClockRosterTagPhase {P : Finset ℕ} {E M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ref : P) (chart : P → E →L[ℝ] ℝ)
    (main : M → E) (long : A → P → ℤ) (short : P → ℤ) :
    Option (M ⊕ A) → P → ℝ
  | none => forcingClockRelativePhase ref short
  | some (.inl m) => fun p => chart p (main m)
  | some (.inr a) => forcingClockRelativePhase ref (long a)

theorem forcing_clock_roster_local_geometry {P : Finset ℕ} {E M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype M] [Fintype A]
    [DecidableEq M] [DecidableEq A]
    (order : List P) (hn : order.Nodup) (ref : P)
    (chart : P → E →L[ℝ] ℝ) (main : M → E)
    (mainClock : M → P → ℤ) (long : A → P → ℤ) (short : P → ℤ)
    {word : List (Option (M ⊕ A))} (hword : word.Nodup)
    {L w low η δM δA B A₀ c κ : ℝ} (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L)
    (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    (hB : 1 ≤ B) (hA₀ : 1 ≤ A₀)
    (hmainSpread : ∀ U : Finset M, U.Nonempty → ∃ p,
      low ≤ |forcingClockRelativePhase ref (∑ m ∈ U, mainClock m) p|)
    (hmainApprox : ∀ (U : Finset M) p, |chart p (∑ m ∈ U, main m) -
      forcingClockRelativePhase ref (∑ m ∈ U, mainClock m) p| ≤ η)
    (hmainCap : ∀ (U : Finset M) p, |chart p (∑ m ∈ U, main m)| ≤ δM)
    (hlongNegative : ∀ a p, long a p < 0)
    (hlongCap : ∀ (U : Finset A) p, |((∑ a ∈ U, long a) p : ℝ)| ≤ B)
    (hlongSpread : ∀ (U : Finset A) p, |forcingClockRelativePhase ref (∑ a ∈ U, long a) p| ≤ δA)
    (hshort : ∀ p, short p < 0 ∧ |(short p : ℝ)| ≤ A₀)
    (hmainMargin : L * w + η < low)
    (hlongMargin : 2 * (L * w) + 2 * δM ≤ c * B ^ (-κ))
    (hshortMargin : 2 * (L * w) + 2 * (δM + δA) ≤ c * A₀ ^ (-κ)) :
    let value := forcingClockRosterValue mainClock long short
    let I := Fin (forcingPacketTerms (word.map value)).length
    let selected (i : I) := (forcingClockCopyAt value word i).selected
    let onlyMain : Finset I := Finset.univ.filter fun i =>
      none ∉ selected i ∧ forcingClockLongTags (selected i) = ∅
    let offset (i : I) := ∑ m ∈ forcingClockMainTags (selected i), main m
    let phase (i : I) (y : E) := forcingCentralPhaseModel order fun a =>
      (∑ j ∈ selected i, forcingClockRosterTagPhase ref chart main long short j a.1) + chart a.1 y
    let minimum (y : E) := forcingWeightedMinimum (fun p : P => ((p : ℕ) : ℝ))
      (fun p => chart p y) order.toFinset
    ∃ empty : I, empty ∈ onlyMain ∧ offset empty = 0 ∧
      forcingPacketShift (word.map value) empty = 0 ∧ |forcingPacketSign (word.map value) empty| = 1 ∧
      (∀ i ∈ onlyMain, ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ, Set.EqOn (phase i)
        (fun y => minimum (y + offset i) + (b + ℓ y)) (Metric.closedBall 0 w)) ∧
      (∀ i ∈ onlyMain, i ≠ empty → -offset i ∉ Metric.closedBall 0 w) ∧
      ∀ i ∉ onlyMain, ∃ b : ℝ, ∃ ℓ : E →L[ℝ] ℝ,
        Set.EqOn (phase i) (fun y => b + ℓ y) (Metric.closedBall 0 w) := by
  classical
  intro value I selected onlyMain offset phase minimum
  obtain ⟨empty, he⟩ := forcingClockCopyAt_empty value hword
  have hEmpty : selected empty = ∅ := (he empty).mpr rfl
  have hem : empty ∈ onlyMain := by
    simp [onlyMain, hEmpty, forcingClockLongTags]
  have ho : offset empty = 0 := by simp [offset, hEmpty, forcingClockMainTags]
  have hh := forcingClockCopyAt_spec value hword empty
  have hcopyShift : (forcingClockCopyAt value word empty).shift =
      forcingPacketShift (word.map value) empty :=
    congrArg Prod.snd (forcingClockCopyAt_forget value word empty)
  have hcopySign : (forcingClockCopyAt value word empty).sign =
      forcingPacketSign (word.map value) empty :=
    congrArg Prod.fst (forcingClockCopyAt_forget value word empty)
  have hshift : forcingPacketShift (word.map value) empty = 0 := by
    rw [← hcopyShift, hh.2.2]
    change (∑ a ∈ selected empty, value a) = 0
    rw [hEmpty, Finset.sum_empty]
  have hsign : |forcingPacketSign (word.map value) empty| = 1 := by
    rw [← hcopySign]
    exact hh.2.1
  have hdecomp (i : I) (p : P) :
      (∑ j ∈ selected i, forcingClockRosterTagPhase ref chart main long short j p) =
      (if none ∈ selected i then forcingClockRelativePhase ref short p else 0) +
        chart p (offset i) +
        forcingClockRelativePhase ref (∑ a ∈ forcingClockLongTags (selected i), long a) p := by
    dsimp only [offset]
    rw [forcing_clock_tag_sum, map_sum, map_sum, Finset.sum_apply]
    rfl
  refine ⟨empty, hem, ho, hshift, hsign, ?_, ?_, ?_⟩
  · intro i hi
    have hmain := (Finset.mem_filter.mp hi).2
    obtain ⟨b, ℓ, h⟩ := forcingCentralPhaseModel_chart_translate_add_affine order hn chart (offset i)
    refine ⟨b, ℓ, fun y _ => ?_⟩
    simpa only [phase, minimum, hdecomp, ite_eq_right hmain.1, hmain.2, Finset.sum_empty,
      map_zero, Pi.zero_apply, zero_add, add_zero] using h y
  · intro i hi hine
    have hmain := (Finset.mem_filter.mp hi).2
    have hnz : (selected i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hine ((he i).mp h))
    obtain ⟨j, hj⟩ := hnz
    have hM : (forcingClockMainTags (selected i)).Nonempty := by
      cases j with
      | none => exact (hmain.1 hj).elim
      | some j =>
        cases j with
        | inl m => exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        | inr a =>
          have ha : a ∈ forcingClockLongTags (selected i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          simp [hmain.2] at ha
    apply forcing_main_offset_outside_ball chart (offset i)
      (forcingClockRelativePhase ref (∑ m ∈ forcingClockMainTags (selected i), mainClock m))
      hL hchart (hmainApprox _) hmainMargin (hmainSpread _ hM)
  · intro i hi
    let U := forcingClockLongTags (selected i)
    let v := ∑ a ∈ U, long a
    by_cases hs : none ∈ selected i
    · let extra (p : P) := chart p (offset i) + forcingClockRelativePhase ref v p
      have hcap (p : P) : |extra p| ≤ δM + δA :=
        (abs_add_le _ _).trans (add_le_add (hmainCap _ p) (hlongSpread U p))
      obtain ⟨b, ℓ, h⟩ := forcing_auxiliary_model_affine order hn chart ref short extra hsep hA₀
        hshort hL hchart hcap hshortMargin
      refine ⟨b, ℓ, fun y hy => ?_⟩
      have hg (p : P) :
          (∑ j ∈ selected i, forcingClockRosterTagPhase ref chart main long short j p) =
            forcingClockRelativePhase ref short p + extra p := by
        rw [hdecomp, ite_eq_left hs]
        dsimp [extra, v, U]
        ring
      simpa only [phase, hg] using h hy
    · have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, h⟩)
      have hcap (p : P) : v p < 0 ∧ |(v p : ℝ)| ≤ B :=
        ⟨forcing_nonempty_backward_sum hU long (fun a _ p => hlongNegative a p) p, hlongCap U p⟩
      obtain ⟨b, ℓ, h⟩ := forcing_auxiliary_model_affine order hn chart ref v
        (fun p => chart p (offset i)) hsep hB hcap hL hchart (hmainCap _) hlongMargin
      refine ⟨b, ℓ, fun y hy => ?_⟩
      have hg (p : P) :
          (∑ j ∈ selected i, forcingClockRosterTagPhase ref chart main long short j p) =
            forcingClockRelativePhase ref v p + chart p (offset i) := by
        rw [hdecomp, ite_eq_right hs, zero_add, add_comm]
      simpa only [phase, hg] using h hy

end Erdos269Proof


end

/- Inlined local module ForcingClockSourceRoster. -/
section



/-! The physical long shifts are exactly the amplified recursive-source factors. -/

namespace Erdos269Proof

def sourceStageFactorScale (amp : ℕ → ℤ) (steps : ℕ) (μ : ℤ) (k : ℕ) : ℤ :=
  sourceStageInitialScale (fun j => amp (k + 1 + j)) (steps - (k + 1)) μ

theorem sourceStageScaledClocks_mem_factor {ι G : Type*} [AddCommGroup G]
    (slots : ℕ → Finset ι) (clock : ℕ → ι → G) (amp : ℕ → ℤ)
    {steps : ℕ} {μ : ℤ} {e : G} (he : e ∈ sourceStageScaledClocks slots clock amp steps μ) :
    ∃ k < steps, ∃ j ∈ slots k, e = sourceStageFactorScale amp steps μ k • clock k j := by
  induction steps generalizing μ with
  | zero => simp [sourceStageScaledClocks] at he
  | succ n ih =>
    simp only [sourceStageScaledClocks, List.mem_append, List.mem_map, Finset.mem_toList] at he
    rcases he with ⟨j, hj, rfl⟩ | he
    · refine ⟨n, Nat.lt_succ_self _, j, hj, ?_⟩
      simp [sourceStageFactorScale, sourceStageInitialScale]
    · obtain ⟨k, hk, j, hj, rfl⟩ := ih he
      refine ⟨k, hk.trans (Nat.lt_succ_self _), j, hj, ?_⟩
      have hlen : n + 1 - (k + 1) = n - (k + 1) + 1 := by omega
      have htop : k + 1 + (n - (k + 1)) = n := by omega
      simp only [sourceStageFactorScale, hlen, sourceStageInitialScale, htop]

theorem sourceStageInitialScale_pos (amp : ℕ → ℤ) {steps : ℕ} {μ : ℤ}
    (hamp : ∀ k < steps, 0 < amp k) (hμ : 0 < μ) :
    0 < sourceStageInitialScale amp steps μ := by
  induction steps generalizing μ with
  | zero => exact hμ
  | succ n ih =>
    exact ih (fun k hk => hamp k (hk.trans (Nat.lt_succ_self _)))
      (mul_pos (hamp n (Nat.lt_succ_self _)) hμ)

theorem sourceStageFactorScale_pos (amp : ℕ → ℤ) {steps : ℕ} {μ : ℤ}
    (hamp : ∀ k < steps, 0 < amp k) (hμ : 0 < μ) (k : ℕ) :
    0 < sourceStageFactorScale amp steps μ k :=
  sourceStageInitialScale_pos _ (fun _ hj => hamp _ (by omega)) hμ

theorem sourceStageScaledClocks_negative {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    {steps : ℕ} {μ : ℤ} (hamp : ∀ k < steps, 0 < amp k) (hμ : 0 < μ)
    (hnegative : ∀ k < steps, ∀ j ∈ slots k, ∀ p, clock k j p < 0)
    {e : P → ℤ} (he : e ∈ sourceStageScaledClocks slots clock amp steps μ) (p : P) : e p < 0 := by
  obtain ⟨k, hk, j, hj, rfl⟩ := sourceStageScaledClocks_mem_factor slots clock amp he
  change sourceStageFactorScale amp steps μ k * clock k j p < 0
  exact mul_neg_of_pos_of_neg (sourceStageFactorScale_pos amp hamp hμ k) (hnegative k hk j hj p)

theorem sourceStageScaledClocks_physical_bounds {P : Finset ℕ} {ι : Type*}
    (ref : P) (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    {steps : ℕ} {μ : ℤ} (hamp : ∀ k < steps, 0 < amp k) (hμ : 0 < μ)
    (height spread : ℕ → ℝ)
    (hheight : ∀ k < steps, ∀ j ∈ slots k, ∀ p, |(clock k j p : ℝ)| ≤ height k)
    (hspread : ∀ k < steps, ∀ j ∈ slots k, ∀ p,
      |forcingClockRelativePhase ref (clock k j) p| ≤ spread k)
    {e : P → ℤ} (he : e ∈ sourceStageScaledClocks slots clock amp steps μ) :
    ∃ k < steps, ∃ j ∈ slots k, e = sourceStageFactorScale amp steps μ k • clock k j ∧
      ∀ p, |(e p : ℝ)| ≤ (sourceStageFactorScale amp steps μ k : ℝ) * height k ∧
        |forcingClockRelativePhase ref e p| ≤ (sourceStageFactorScale amp steps μ k : ℝ) * spread k := by
  obtain ⟨k, hk, j, hj, rfl⟩ := sourceStageScaledClocks_mem_factor slots clock amp he
  have hpos : (0 : ℝ) < sourceStageFactorScale amp steps μ k :=
    by exact_mod_cast sourceStageFactorScale_pos amp hamp hμ k
  refine ⟨k, hk, j, hj, rfl, fun p => ⟨?_, ?_⟩⟩
  · change |(((sourceStageFactorScale amp steps μ k) * clock k j p : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hheight k hk j hj p) hpos.le
  · rw [map_zsmul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hspread k hk j hj p) hpos.le

noncomputable def forcingSourcePhysicalFactors {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (main : List (P → ℤ)) : List (P → ℤ) :=
  sourceStageScaledClocks slots clock amp steps μ ++
    short :: main.map (fun e => sourceStageInitialScale amp steps μ • e)

theorem forcingSourcePhysicalFactors_own {P : Finset ℕ} {ι : Type*} (p : P)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (main : List (P → ℤ)) :
    (forcingSourcePhysicalFactors slots clock amp steps μ short main).map (forcingOwnClock p) =
      sourceStageScaledClocks slots (fun k j => clock k j p) amp steps μ ++
        short p :: (main.map (forcingOwnClock p)).map (fun e => sourceStageInitialScale amp steps μ * e) := by
  simp only [forcingSourcePhysicalFactors, List.map_append, List.map_cons, sourceStageScaledClocks_map,
    List.map_map, Function.comp_def, zsmul_eq_mul] <;> rfl

theorem forcingSourcePhysicalFactors_tags {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (main : List (P → ℤ)) :
    let long := sourceStageScaledClocks slots clock amp steps μ
    let scaled := main.map (fun e => sourceStageInitialScale amp steps μ • e)
    (forcingClockRosterTags long.length scaled.length).map
      (fun | none => short | some (.inl j) => scaled.get j | some (.inr a) => long.get a) =
      forcingSourcePhysicalFactors slots clock amp steps μ short main := by
  intro long scaled
  change _ = long ++ short :: scaled
  simp [forcingClockRosterTags, List.map_ofFn, Function.comp_def]

theorem forcing_source_physical_digit_eq_recursive {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {ι X : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (base : X → P → ℤ) (x : X) (short : P → ℤ) (main : List (P → ℤ))
    (a : P × ℤ) (hshort : short a.1 < 0) :
    let word := forcingSourcePhysicalFactors slots clock amp steps μ short main
    (∀ d, 0 ≤ (base x + forcingPacketShift word d) a.1 + a.2) →
    let root := fun (y : X) h m => ownClockPacket
      ((main.map (forcingOwnClock a.1)).map (fun e => m * e))
      (forcingSmoothOwnCount (P.erase (a.1 : ℕ)) (a.1 : ℕ)) (base y a.1 + h)
    forcingCopySum (forcingPacketSign word) (fun d =>
      (primeClockDigit P (clockCopyEvent (base x + forcingPacketShift word d) a)).2) =
        (-(∑ j ∈ Finset.range (short a.1).natAbs,
          recursiveSourceWord slots (fun k j => clock k j a.1) amp root steps x
            (a.2 - (j : ℤ)) μ) : ℤ) := by
  intro word hlive root
  have he : short a.1 = -((short a.1).natAbs : ℤ) := by omega
  rw [forcing_actual_filtered_digit P word (base x) a hlive]
  dsimp only [word]
  rw [forcingSourcePhysicalFactors_own]
  nth_rw 1 [he]
  have hh := forcing_own_clock_digit_eq_recursive_source hP a.1 slots
    (fun k j => clock k j a.1) amp steps (short a.1).natAbs (base x a.1) a.2 μ
    (main.map (forcingOwnClock a.1))
  simp_rw [recursiveSourceWord_eq_ownClockPacket] at hh ⊢
  exact_mod_cast hh

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingMargins. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Fixed parameter choices before and after the finite source roster. -/

namespace Erdos269Proof

theorem choose_forcing_mesh_exponent (r : ℕ) {H ℓ C aCap : ℝ}
    (hH : 0 < H) (hℓ : 0 < ℓ) (hC : 10 < C) (haCap : 0 < aCap) :
    ∃ a : ℝ, 0 < a ∧ a ≤ aCap ∧ 100 * (10 * (r : ℝ) + 3) * a < 1 ∧
      (C + 8) * a ≤ H / 8 ∧ (C + 8) * a ≤ ℓ / 8 := by
  let e := min aCap (min (H / 8) (min (ℓ / 8) (1 / 2 : ℝ)))
  let M := 1 + (C + 8) + 100 * (10 * (r : ℝ) + 3)
  let a := e / M
  have he : 0 < e := lt_min haCap (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hM : 1 ≤ M := by
    dsimp only [M]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hprod {x : ℝ} (hx : x ≤ M) : x * a ≤ e := by
    dsimp only [a]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hM₀).mpr
    rw [mul_comm e M]
    exact mul_le_mul_of_nonneg_right hx he.le
  have ha := div_pos he hM₀
  have hcap : a ≤ aCap := (div_le_self he.le hM).trans (min_le_left _ _)
  have hroot : 100 * (10 * (r : ℝ) + 3) * a ≤ e := hprod (by dsimp only [M]; linarith)
  have hphase : (C + 8) * a ≤ e := hprod (by
    dsimp only [M]
    linarith [Nat.cast_nonneg (α := ℝ) r])
  have hhalf : e ≤ 1 / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨a, ha, hcap, by linarith, ?_, ?_⟩
  · exact hphase.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hphase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

theorem choose_forcing_population_exponents {r d : ℕ} (hd : d ≤ r)
    {a Cp pCap θ ω : ℝ} (ha : 0 < a) (hs : 100 * (10 * (r : ℝ) + 3) * a < 1)
    (hCp : 0 ≤ Cp) (hpCap : 0 < pCap) (hreserve : θ + ω ≤ a / 4) :
    ∃ p β ξ k : ℝ, 0 < p ∧ p ≤ pCap ∧ 4 * Cp * p < a ∧
      0 < β ∧ 0 < ξ ∧ Cp * p < k ∧ (d : ℝ) * β + ξ < p ∧
      θ + ω + β < a ∧ 2 * k < a ∧ 1 - (10 * (d : ℝ) + 3) * a - β > 0 := by
  let p := min pCap (a / (8 * (1 + Cp)))
  let β := p / (8 * ((r : ℝ) + 1))
  let ξ := p / 4
  let k := Cp * p + p
  have hC : 0 < 1 + Cp := by linarith
  have hp : 0 < p := lt_min hpCap (div_pos ha (mul_pos (by norm_num) hC))
  have hpp : p ≤ pCap := min_le_left _ _
  have hp₈ : p * (8 * (1 + Cp)) ≤ a :=
    (le_div_iff₀ (mul_pos (by norm_num) hC)).mp (min_le_right _ _)
  have hp₀ : p ≤ a / 8 := by nlinarith [mul_nonneg hp.le hCp]
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hrd : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hR : 0 < 8 * ((r : ℝ) + 1) := by positivity
  have hβ : 0 < β := div_pos hp hR
  have hβp : β * (8 * ((r : ℝ) + 1)) = p := div_mul_cancel₀ _ hR.ne'
  have hβle : β ≤ p := by
    calc
      β = β * 1 := (mul_one _).symm
      _ ≤ β * (8 * ((r : ℝ) + 1)) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
      _ = p := hβp
  have hdimβ : (d : ℝ) * β ≤ p / 8 := by
    have hscaled := mul_le_mul_of_nonneg_right hrd hβ.le
    nlinarith [hscaled, hβp, hβ]
  have hdime : (10 * (d : ℝ) + 3) * a ≤ (10 * (r : ℝ) + 3) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hasmall : a < 1 / 100 := by nlinarith [mul_nonneg hr ha.le]
  exact ⟨p, β, ξ, k, hp, hpp, by nlinarith [mul_nonneg hp.le hCp], hβ, div_pos hp (by norm_num),
    by dsimp only [k]; linarith, by dsimp only [ξ]; linarith, by linarith,
    by dsimp only [k]; nlinarith, by linarith⟩

theorem reserve_forcing_lower_spectral_height {a H τ ℓ C β L : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hC : 10 < C) (hβ : 0 < β) (hL : 0 ≤ L)
    (haH : (C + 8) * a ≤ H / 8) (haℓ : (C + 8) * a ≤ ℓ / 8) :
    ∃ xCap μCap : ℝ, 0 < xCap ∧ 0 < μCap ∧
      ∀ x μ : ℝ, 0 ≤ x → x ≤ xCap → 0 < μ → μ ≤ μCap →
        let g := x + μ
        g - τ - ℓ < 0 ∧
        g + τ * (C + 2) * a + μ < H ∧ g + 6 * τ * a + μ < ℓ ∧
        2 * g + τ * (C + 2) * a + 3 * μ < 2 * ℓ ∧
        g + τ * C * a < ℓ ∧ L * g < τ * β := by
  let e := min (H / 16) (min (ℓ / 16) (τ * β / (8 * (L + 1))))
  have hLpos : 0 < L + 1 := by linarith
  have hD : 0 < 8 * (L + 1) := mul_pos (by norm_num) hLpos
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (div_pos (mul_pos hτ hβ) hD))
  refine ⟨e, e, he, he, ?_⟩
  intro x μ hx hxe hμ hμe
  have heH : e ≤ H / 16 := min_le_left _ _
  have heℓ : e ≤ ℓ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have heβ : e * (8 * (L + 1)) ≤ τ * β :=
    (le_div_iff₀ hD).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hA (B : ℝ) (hB₀ : 0 ≤ B) (hB : B ≤ C + 8) : τ * B * a ≤ (C + 8) * a :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hB₀ hτ₁).trans hB) ha.le
  have hph := hA (C + 2) (by linarith) (by linarith)
  have htime := hA 6 (by norm_num) (by linarith)
  have hmodel := hA C (by linarith) (by linarith)
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hLe := mul_le_mul_of_nonneg_left (show x + μ ≤ 2 * e by linarith) hL
  nlinarith [mul_pos he (show 0 < 6 * L + 8 by linarith)]

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Choose a forcing budget for each possible upper height and spectral interval. -/

namespace Erdos269Proof

structure PrimeForcingBudget (r heightDegree : ℕ) (C Cp L aCap : ℝ) (pCap : ℝ → ℝ)
    (H τ ℓ : ℝ) where
  a : ℝ
  a_pos : 0 < a
  a_cap : a ≤ aCap
  dimension_margin : 100 * (10 * (r : ℝ) + 3) * a < 1
  p : ℝ
  p_pos : 0 < p
  p_cap : p ≤ pCap a
  β : ℝ
  β_pos : 0 < β
  ξ : ℝ
  ξ_pos : 0 < ξ
  profileExponent : ℝ
  profile_bound : Cp * p < profileExponent
  deletion_margin : (r : ℝ) * β + ξ < p
  aperture_margin : a / 8 + β < a
  energy_margin : 2 * profileExponent < a
  cell_margin : 0 < 1 - (10 * (r : ℝ) + 3) * a - β
  μ : ℝ
  μ_pos : 0 < μ
  lowerHeightCap : ℝ
  lowerHeightCap_pos : 0 < lowerHeightCap
  margins : ∀ h, 0 ≤ h → h ≤ lowerHeightCap →
    let g := h * heightDegree + μ
    g - τ - ℓ < 0 ∧
    g + τ * (C + 2) * a + μ < H ∧ g + 6 * τ * a + μ < ℓ ∧
    2 * g + τ * (C + 2) * a + 3 * μ < 2 * ℓ ∧
    g + τ * C * a < ℓ ∧ L * g < τ * β

theorem exists_prime_forcing_budget (r n : ℕ) {C Cp L aCap H τ ℓ : ℝ}
    (pCap : ℝ → ℝ) (hpCap : ∀ a > 0, 0 < pCap a)
    (hC : 10 < C) (hCp : 0 ≤ Cp) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (hH : 0 < H) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    Nonempty (PrimeForcingBudget r n C Cp L aCap pCap H τ ℓ) := by
  obtain ⟨a, ha, haCap', hdim, haH, haℓ⟩ :=
    choose_forcing_mesh_exponent r hH hℓ hC haCap
  obtain ⟨p, β, ξ, k, hp, hpCap', _, hβ, hξ, hk, hβξ, happ, henergy, hcell⟩ :=
    choose_forcing_population_exponents (d := r) (r := r) le_rfl ha hdim hCp (hpCap a ha)
      (θ := a / 16) (ω := a / 16) (by linarith)
  obtain ⟨xCap, μCap, hxCap, hμCap, hmargins⟩ :=
    reserve_forcing_lower_spectral_height ha hH hℓ hτ hτ₁ hC hβ hL haH haℓ
  let hCap := xCap / ((n : ℝ) + 1)
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  have hhCap : 0 < hCap := div_pos hxCap hnp
  refine ⟨⟨a, ha, haCap', hdim, p, hp, hpCap', β, hβ, ξ, hξ, k, hk, hβξ,
    by linarith, henergy, hcell, μCap, hμCap, hCap, hhCap, ?_⟩⟩
  intro h hh hle
  have hmul : h * ((n : ℝ) + 1) ≤ xCap := (le_div_iff₀ hnp).mp hle
  have hx : h * (n : ℝ) ≤ xCap := by linarith only [hmul, hh]
  exact hmargins (h * n) μCap (by positivity) hx hμCap le_rfl

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingMeshBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Use one fixed prime forcing budget with every sufficiently large dyadic frame. -/

namespace Erdos269Proof

open Filter

namespace PrimeForcingBudget

variable {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}

theorem time_exponent_margin (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ) :
    4 * budget.a < 1 := by
  have h := budget.dimension_margin
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) budget.a_pos.le]

theorem deletion_margin_at_rank (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {d : ℕ} (hd : d ≤ r) : (d : ℝ) * budget.β + budget.ξ < budget.p := by
  have hcast : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hsum : (d : ℝ) * budget.β + budget.ξ ≤ (r : ℝ) * budget.β + budget.ξ :=
    (add_le_add) (mul_le_mul_of_nonneg_right hcast budget.β_pos.le) le_rfl
  exact hsum.trans_lt budget.deletion_margin

theorem cell_margin_at_rank (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {d : ℕ} (hd : d ≤ r) : 0 < 1 - (10 * (d : ℝ) + 3) * budget.a - budget.β := by
  have hcast : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hn := mul_le_mul_of_nonneg_right
    (show 10 * (d : ℝ) + 3 ≤ 10 * (r : ℝ) + 3 by linarith) budget.a_pos.le
  linarith [budget.cell_margin]

theorem covolume_margin (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {h : ℝ} (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    {s : ℕ} (hs : s ≤ r) :
    let g := h * (heightDegree : ℝ) + budget.μ
    g + budget.μ * (s : ℝ) ≤ τ * budget.β := by
  let g := h * (heightDegree : ℝ) + budget.μ
  have hμg : budget.μ ≤ g := le_add_of_nonneg_left (mul_nonneg hh (Nat.cast_nonneg _))
  have hg : 0 ≤ g := budget.μ_pos.le.trans hμg
  have hsr : (s : ℝ) ≤ r := by exact_mod_cast hs
  have hreserved : L * g < τ * budget.β := (budget.margins h hh hcap).2.2.2.2.2
  calc
    g + budget.μ * (s : ℝ) ≤ g + g * (r : ℝ) :=
      (add_le_add) le_rfl (mul_le_mul hμg hsr (Nat.cast_nonneg _) hg)
    _ = ((r : ℝ) + 1) * g := by ring
    _ ≤ L * g := mul_le_mul_of_nonneg_right hL hg
    _ ≤ τ * budget.β := hreserved.le

theorem dyadic_mesh (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ} {n : ℕ}
    (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
      budget.μ (h * heightDegree + budget.μ) c)
    (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) /
      (spectralDyadic n ^ τ) ^ (2 * budget.a) ≤ 1 / 2) :
    frame.ForcingMesh budget.a C budget.β := by
  obtain ⟨_, hheight, htime, herr, _, _⟩ := budget.margins h hh hcap
  exact frame.forcing_mesh_at_dyadic hheight.le htime.le herr.le
    (budget.covolume_margin hh hcap hL frame.dimension_le) hsmall

theorem eventually_dyadic_mesh (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop,
      ∀ frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c, frame.ForcingMesh budget.a C budget.β := by
  filter_upwards [(spectralDyadic_rpow_tendsto hτ).eventually
    (eventually_forcing_spectral_mesh_small r budget.a_pos)] with n hsmall
  exact fun frame => budget.dyadic_mesh frame hh hcap hL hsmall

theorem frequently_dyadic_mesh (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hfreq : ∃ᶠ n : ℕ in atTop, Nonempty (PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
      budget.μ (h * heightDegree + budget.μ) c)) :
    ∃ᶠ n : ℕ in atTop, ∃ frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
      budget.μ (h * heightDegree + budget.μ) c, frame.ForcingMesh budget.a C budget.β := by
  have hmesh := budget.eventually_dyadic_mesh (v := v) (ref := ref) (c := c) hτ hh hcap hL
  refine (hfreq.and_eventually hmesh).mono ?_
  rintro n ⟨⟨frame⟩, hmesh⟩
  exact ⟨frame, hmesh frame⟩

end PrimeForcingBudget

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingPhaseGrid. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A finite cubical partition of a Euclidean phase ball. -/

namespace Erdos269Proof

theorem forcing_phase_grid {P : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    (center : P) {b ρ : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ b) :
    let d := Module.finrank ℝ P
    ∃ cells : Finset (Fin d → ℤ), ∃ color : P → Fin d → ℤ,
      (cells.card : ℝ) ≤ ((2 * (d : ℝ) + 5) * (b / ρ)) ^ d ∧
      (∀ x : P, ‖x - center‖ ≤ b → color x ∈ cells) ∧
      (∀ x y : P, color x = color y → ‖x - y‖ ≤ ρ) := by
  dsimp only
  classical
  let d := Module.finrank ℝ P
  let h := ρ / ((d : ℝ) + 1)
  have hd₀ : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hh : 0 < h := div_pos hρ (by linarith)
  have hb₀ : 0 < b := hρ.trans_le hb
  let n : ℤ := ⌈b / h⌉
  let interval := Finset.Icc (-n) n
  let cells := Fintype.piFinset (fun _ : Fin d => interval)
  let o := stdOrthonormalBasis ℝ P
  let coord (x : P) (i : Fin d) := o.repr (x - center) i / h
  let color (x : P) (i : Fin d) : ℤ := ⌊coord x i⌋
  have hn₀ : 0 ≤ n := Int.ceil_nonneg (div_nonneg hb₀.le hh.le)
  have hn : (n : ℝ) ≤ b / h + 1 := (Int.ceil_lt_add_one _).le
  have hcount : (interval.card : ℝ) ≤ (2 * (d : ℝ) + 5) * (b / ρ) := by
    have heq : (interval.card : ℝ) = 2 * (n : ℝ) + 1 := by
      dsimp only [interval]
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [heq]
    have hratio : 1 ≤ b / ρ := (one_le_div hρ).mpr hb
    have hdiv : b / h = (b / ρ) * ((d : ℝ) + 1) := by
      dsimp only [h]
      field_simp
    rw [hdiv] at hn
    nlinarith
  refine ⟨cells, color, ?_, ?_, ?_⟩
  · have heq : cells.card = interval.card ^ d := by
      simp [cells]
    rw [heq, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
  · intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hcoord : |o.repr (x - center) i| ≤ b := by
      rw [← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le (o.repr (x - center)) i).trans ?_
      simpa only [o.repr.norm_map] using hx
    have hdiv : |coord x i| ≤ b / h := by
      dsimp only [coord]
      rw [abs_div, abs_of_pos hh]
      exact div_le_div_of_nonneg_right hcoord hh.le
    have hn' : b / h ≤ (n : ℝ) := Int.le_ceil _
    apply Finset.mem_Icc.mpr
    refine ⟨Int.le_floor.mpr ?_, ?_⟩
    · rw [Int.cast_neg]
      exact (neg_le_neg hn').trans (abs_le.mp hdiv).1
    · have h' := (Int.floor_le (coord x i)).trans ((abs_le.mp hdiv).2.trans hn')
      change ⌊coord x i⌋ ≤ n
      exact Int.cast_le.mp h'
  · intro x y hxy
    have hφ (i : Fin d) : |coord x i - coord y i| ≤ 1 := by
      have hfloor : ⌊coord x i⌋ = ⌊coord y i⌋ := congrFun hxy i
      have hx₁ := Int.floor_le (coord x i)
      have hy₁ := Int.floor_le (coord y i)
      have hx₂ := Int.lt_floor_add_one (coord x i)
      have hy₂ := Int.lt_floor_add_one (coord y i)
      rw [hfloor] at hx₁ hx₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcoord (i : Fin d) : |o.repr (x - y) i| ≤ h := by
      have heq : x - y = (x - center) - (y - center) := by abel
      have heq' : o.repr (x - y) i / h = coord x i - coord y i := by
        rw [heq, map_sub, PiLp.sub_apply]
        dsimp only [coord]
        ring
      have h' := hφ i
      rw [← heq', abs_div, abs_of_pos hh, div_le_one₀ hh] at h'
      exact h'
    have hnorm := meshIntegerBasis_norm_le (o.repr (x - y)) hh.le hcoord
    rw [o.repr.norm_map] at hnorm
    refine hnorm.trans ?_
    dsimp only [h]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < (d : ℝ) + 1 by linarith)).mpr
    nlinarith

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingPhaseSample. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Pigeonhole the surviving phase sample at the required volume scale. -/

namespace Erdos269Proof

theorem forcing_phase_grid_population {G P : Type*} [DecidableEq G]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    (phase : G → P) (center : P) (A : Finset G)
    {T b ρ Γ c : ℝ} (hT : 0 < T) (hΓ : 0 < Γ) (hc : 0 < c)
    (hρ : 0 < ρ) (hb : ρ ≤ b)
    (hinside : ∀ x ∈ A, ‖phase x - center‖ ≤ b)
    (hA : c * (T * b ^ Module.finrank ℝ P / Γ) ≤ (A.card : ℝ)) :
    let d := Module.finrank ℝ P
    ∃ Q : Finset G, Q ⊆ A ∧
      c * (T * ρ ^ d / Γ) / (2 * (d : ℝ) + 5) ^ d ≤ (Q.card : ℝ) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ‖phase x - phase y‖ ≤ ρ := by
  dsimp only
  classical
  let d := Module.finrank ℝ P
  obtain ⟨cells, color, hcCount, hcMem, hcDist⟩ := forcing_phase_grid center hρ hb
  let group (label : Fin d → ℤ) := A.filter fun x => color (phase x) = label
  have hmap (x) (hx : x ∈ A) : color (phase x) ∈ cells := hcMem _ (hinside x hx)
  have hne : cells.Nonempty := ⟨color center, hcMem center (by simp [hρ.le.trans hb])⟩
  obtain ⟨label, hlabel, hmax⟩ := Finset.exists_max_image cells (fun l => (group l).card) hne
  let Q := group label
  have hcardA : A.card = ∑ l ∈ cells, (group l).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  let D : ℝ := 2 * (d : ℝ) + 5
  have hD : 0 < D := by dsimp [D]; positivity
  have hb₀ : 0 < b := hρ.trans_le hb
  let B := (D * (b / ρ)) ^ d
  have hB : 0 < B := pow_pos (mul_pos hD (div_pos hb₀ hρ)) _
  have hbound : (A.card : ℝ) ≤ B * (Q.card : ℝ) := by
    calc
      (A.card : ℝ) = ∑ l ∈ cells, ((group l).card : ℝ) := by rw [hcardA, Nat.cast_sum]
      _ ≤ ∑ _l ∈ cells, (Q.card : ℝ) := Finset.sum_le_sum (fun l hl => by exact_mod_cast hmax l hl)
      _ = (cells.card : ℝ) * (Q.card : ℝ) := by simp
      _ ≤ B * (Q.card : ℝ) := mul_le_mul_of_nonneg_right hcCount (Nat.cast_nonneg _)
  have hpop : c * (T * b ^ d / Γ) / B ≤ (Q.card : ℝ) := by
    apply (div_le_iff₀ hB).mpr
    rw [mul_comm (Q.card : ℝ) B]
    exact hA.trans hbound
  have hratio : c * (T * b ^ d / Γ) / B = c * (T * ρ ^ d / Γ) / D ^ d := by
    dsimp only [B]
    rw [mul_pow, div_pow]
    field_simp [hΓ.ne', hb₀.ne', hρ.ne', hD.ne']
  rw [hratio] at hpop
  refine ⟨Q, Finset.filter_subset _ _, hpop, ?_⟩
  intro x hx y hy
  exact hcDist _ _ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem forcing_profile_floor_population {A K : ℕ} (hK : 0 < K)
    {B c : ℝ} (hmass : 2 ≤ c * B / (K : ℝ)) (hA : c * B ≤ (A : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ K * n ≤ A ∧ (c / 2) * B / (K : ℝ) ≤ (n : ℝ) := by
  let M := c * B / (K : ℝ)
  let n := ⌊M⌋₊
  have hKn : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : M / 2 ≤ (n : ℝ) := forcing_floor_half_le hmass
  have hn : 0 < n := by
    have h : 0 < (n : ℝ) := by linarith
    exact_mod_cast h
  have hcount : (K : ℝ) * (n : ℝ) ≤ A := calc
    _ ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hKn.le
    _ = c * B := by dsimp only [M]; field_simp
    _ ≤ _ := hA
  refine ⟨n, hn, by exact_mod_cast hcount, ?_⟩
  change M / 2 ≤ (n : ℝ) at hlow
  convert hlow using 1
  dsimp [M]
  ring

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingCell. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Phase-cell and profile selection with translated sum and short-difference counts. -/

namespace Erdos269Proof

open scoped Pointwise

private theorem forcingCornerTuple_injective {G : Type*} {a b c d : G}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → G) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem forcing_phase_cell_parallelogram
    {G V Profile : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype Profile] [Nonempty Profile]
    (time : G →+ ℝ) (phase : G →+ V) (profile : G → Profile) (A : Finset G)
    {T b ρ Δ c m Cdouble Cshort t₀ : ℝ} (y₀ : V)
    (hT : 0 < T) (hΔ : 0 < Δ) (hc : 0 < c) (hρ : 0 < ρ) (hρb : ρ ≤ b)
    (hm : 0 ≤ m)
    (hA : c * (T * b ^ Module.finrank ℝ V / Δ) ≤ (A.card : ℝ))
    (htime : ∀ x ∈ A, |time x - t₀| ≤ T)
    (hphase : ∀ x ∈ A, ‖phase x - y₀‖ ≤ b)
    (hdoubled : ∀ y : V, ∃ doubled : Finset G,
      (∀ x, |time x - 2 * t₀| ≤ 2 * T → ‖phase x - (y + y)‖ ≤ 2 * ρ → x ∈ doubled) ∧
      (doubled.card : ℝ) ≤ Cdouble * (T * ρ ^ Module.finrank ℝ V / Δ))
    (hshort : ∃ short : Finset G,
      (∀ x, |time x| ≤ m → ‖phase x‖ ≤ 2 * ρ → x ∈ short) ∧
      (short.card : ℝ) ≤ Cshort * (T * ρ ^ Module.finrank ℝ V / Δ))
    (hmass : 2 ≤ (c / (2 * (Module.finrank ℝ V : ℝ) + 5) ^ Module.finrank ℝ V) *
      (T * ρ ^ Module.finrank ℝ V / Δ) / Fintype.card Profile)
    (henergy : ∀ double short n : ℕ,
      (double : ℝ) ≤ Cdouble * (T * ρ ^ Module.finrank ℝ V / Δ) →
      (short : ℝ) ≤ Cshort * (T * ρ ^ Module.finrank ℝ V / Δ) →
      ((c / (2 * (Module.finrank ℝ V : ℝ) + 5) ^ Module.finrank ℝ V) / 2) *
        (T * ρ ^ Module.finrank ℝ V / Δ) / Fintype.card Profile ≤ (n : ℝ) →
      double * (2 * (short + 1)) < n ^ 2) :
    ∃ x : Fin 4 → G, Function.Injective x ∧
      (∀ j, x j ∈ A) ∧ (∀ j k, ‖phase (x j) - phase (x k)‖ ≤ ρ) ∧
      (∀ j, profile (x j) = profile (x 0)) ∧
      x 0 + x 3 = x 1 + x 2 ∧ m < time (x 1) - time (x 0) ∧
      m < time (x 2) - time (x 0) := by
  classical
  let d := Module.finrank ℝ V
  let B := T * ρ ^ d / Δ
  let ccell := c / (2 * (d : ℝ) + 5) ^ d
  obtain ⟨Q, hQA, hpop, hdiam⟩ := forcing_phase_grid_population phase y₀ A hT hΔ hc hρ hρb hphase hA
  have hpop' : ccell * B ≤ (Q.card : ℝ) := by
    convert hpop using 1
    dsimp [ccell, B, d]
    ring
  obtain ⟨n, hn, hprofile, hlow⟩ := forcing_profile_floor_population
    (Fintype.card_pos (α := Profile)) hmass hpop'
  have hQpos : 0 < Q.card :=
    lt_of_lt_of_le (Nat.mul_pos (Fintype.card_pos (α := Profile)) hn) hprofile
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hQpos
  obtain ⟨doubled, hdoublemem, hdoublecard⟩ := hdoubled (phase q)
  obtain ⟨short, hshortmem, hshortcard⟩ := hshort
  have hcell : ∀ x ∈ Q, |time x - t₀| ≤ T ∧ ‖phase x - phase q‖ ≤ ρ :=
    fun x hx => ⟨htime x (hQA hx), hdiam x hx q hq⟩
  obtain ⟨hdouble, hsmall⟩ := forcing_cell_geometry_of_containing_boxes
    time phase Q doubled short hcell hdoublemem hshortmem
  have henergy' : (Q + Q).card * (2 * (short.card + 1)) < n ^ 2 :=
    (Nat.mul_le_mul_right _ hdouble).trans_lt (henergy doubled.card short.card n
      hdoublecard hshortcard hlow)
  obtain ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, heq, ht₁, ht₂,
      hx₀₁, hx₀₂, hx₀₃, hx₁₂, hx₁₃, hx₂₃, hp₁, hp₂, hp₃⟩ :=
    exists_same_profile_long_forcing_parallelogram time profile Q short hm hn hprofile hsmall henergy'
  let x : Fin 4 → G := ![x₀, x₁, x₂, x₃]
  have hx (j : Fin 4) : x j ∈ Q := by
    fin_cases j <;> simp [x, h₀, h₁, h₂, h₃]
  refine ⟨x, ?_, (fun j => hQA (hx j)), (fun j k => hdiam _ (hx j) _ (hx k)), ?_, ?_, ?_, ?_⟩
  · exact forcingCornerTuple_injective hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
  · intro j
    fin_cases j <;> simp [x, ← hp₁, ← hp₂, ← hp₃]
  · exact heq
  · exact ht₁
  · exact ht₂

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingRetained. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Retain the expected population in one of the complete time blocks after global exclusions. -/

namespace Erdos269Proof

def forcingFullBlock {n : ℕ} (T T₀ : ℝ) (i : Fin n) : Set ℝ :=
  Metric.closedBall (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) (T₀ / 2)

def ForcingBlockCurvature {V : Type*} [PseudoMetricSpace V]
    (curvature : ℝ → V → ℝ) (times : Set ℝ) (center : V) (b q : ℝ) : Prop :=
  (∀ t ∈ times, ∀ y ∈ Metric.closedBall center b, q ≤ curvature t y) ∨
  (∀ t ∈ times, ∀ y ∈ Metric.closedBall center b, curvature t y ≤ -q)

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem forcing_retain_complete_block
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T T₀ b : ℝ}
    (hT₀ : 0 < T₀) (hT : 4 * T₀ ≤ T) (hb : 0 < b)
    (center : Fin ⌊T / (2 * T₀)⌋₊ → t.toLinearMap.ker) (bad : Finset Γ)
    (mesh : ForcingTubeMesh Γ t u hu (T₀ / 4) b)
    (hbad : (bad.card : ℝ) ≤
      ((1 / 2 : ℝ) ^ Module.finrank ℝ E / 32) *
        (T * b ^ Module.finrank ℝ t.toLinearMap.ker / forcingTimePhaseCovolume Γ t u hu)) :
    ∃ i : Fin ⌊T / (2 * T₀)⌋₊, ∃ A : Finset Γ,
      ((1 / 2 : ℝ) ^ Module.finrank ℝ E / 8) *
        (T₀ * b ^ Module.finrank ℝ t.toLinearMap.ker / forcingTimePhaseCovolume Γ t u hu)
        ≤ (A.card : ℝ) ∧
      ∀ x ∈ A, x ∉ bad ∧ (x : E) ∈
        sourceChamberPhysicalTube t u hu (forcingBlockCenter t u (T / 2) T₀ center i) (T₀ / 4) b := by
  classical
  let d := Module.finrank ℝ t.toLinearMap.ker
  let s := Module.finrank ℝ E
  let Δ := forcingTimePhaseCovolume Γ t u hu
  let M := (1 / 2 : ℝ) ^ s * ((T₀ / 4) * b ^ d / Δ)
  let n := ⌊T / (2 * T₀)⌋₊
  have hpop (i : Fin n) := forcing_tube_mesh_population Γ t u hu mesh
    (forcingBlockCenter t u (T / 2) T₀ center i)
  choose sample hmem hlow _ using hpop
  have hdisjoint : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint sample := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have h := forcing_inner_block_tubes_disjoint t u hu (T / 2) (b := b) hT₀ center
    exact Set.disjoint_left.mp (h (Set.mem_univ i) (Set.mem_univ j) hij)
      ((hmem i x).mp hi) ((hmem j x).mp hj)
  have hΔ := forcing_time_phase_covolume_pos Γ t u hu
  have hM : 0 ≤ M := by dsimp [M, Δ]; positivity
  have hn := (forcing_full_block_count hT₀ hT).1
  have hn₀ : 0 < n := by
    have h : 0 < (n : ℝ) := (div_pos (by linarith) (by positivity)).trans_le hn
    exact_mod_cast h
  have hbad' : (bad.card : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) * (M / 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    apply hbad.trans
    calc
      _ = (T / (4 * T₀)) * (M / 2) := by
        dsimp only [M, Δ, d, s]
        field_simp [hT₀.ne', hΔ.ne']
        <;> ring
      _ ≤ (n : ℝ) * (M / 2) := mul_le_mul_of_nonneg_right hn (by positivity)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn₀⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := forcing_block_retains_population Finset.univ sample bad hne hdisjoint
    hM (fun i _ => hlow i) hbad'
  refine ⟨i, sample i \ bad, ?_, ?_⟩
  · convert hi using 1
    dsimp only [M, Δ, d, s]
    ring
  · intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    exact ⟨hx', (hmem i x).mp hx⟩

end

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingSelectionPowers. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The same exponent margins supply a positive profile fiber before the energy comparison. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_profile_mass {d : ℕ}
    {a γ k CΔ CK c : ℝ}
    (hc : 0 < c) (hCΔ : 0 < CΔ) (hCK : 0 < CK)
    (hmass : 1 - (10 * (d : ℝ) + 3) * a - γ > 0) (hprofile : 2 * k < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ Δ K : ℝ,
      0 < Δ → Δ ≤ CΔ * Y ^ γ → 1 ≤ K → K ≤ CK * Y ^ k →
      2 ≤ c * (Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Δ) / K := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_forcing_cell_mass (d := d) (a := a) (M := 2 / c) hCΔ hmass,
    eventually_forcing_profile_square (M := 1) hCK hprofile] with Y hY hmassY hprofileY
  intro Δ K hΔ hΔbound hKone hKbound
  let B := Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Δ
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := zero_lt_one.trans_le hKone
  have hmass' : 2 / c < B * Y ^ (-a) := hmassY Δ hΔ hΔbound
  have hprof : K ^ 2 * Y ^ (-a) < 1 := by
    simpa only [one_mul] using hprofileY K hK.le hKbound
  have hKsquare : K ≤ K ^ 2 := by nlinarith
  have hprod : K * Y ^ (-a) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hKsquare (Real.rpow_nonneg hY.le _)).trans hprof.le
  apply (le_div_iff₀ hK).mpr
  have hlarge : 2 < c * (B * Y ^ (-a)) := by
    exact (div_lt_iff₀ hc).mp hmass' |>.trans_eq (mul_comm _ _)
  have hlargeK := mul_lt_mul_of_pos_right hlarge hK
  have hsmall := mul_le_mul_of_nonneg_left hprod (mul_pos hc hB).le
  nlinarith

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingSelection. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Four lattice observations in one complete time block and one phase cell. -/

namespace Erdos269Proof

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

noncomputable def forcingRetainedCoefficient (s : ℕ) : ℝ := (1 / 2 : ℝ) ^ s / 8

noncomputable def forcingCellCoefficient (s d : ℕ) : ℝ :=
  forcingRetainedCoefficient s / (2 * (d : ℝ) + 5) ^ d

noncomputable def forcingSumCoefficient (s d : ℕ) : ℝ := (3 / 2 : ℝ) ^ s * 2 ^ (d + 1)

noncomputable def forcingShortCoefficient (s d : ℕ) : ℝ := (3 / 2 : ℝ) ^ s * 2 ^ d

structure ForcingSelectedCorners {Profile : Type*} {Γ : Submodule ℤ E}
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (bad : Finset Γ)
    (profile : Γ → Profile) (times : Set ℝ) (center : t.toLinearMap.ker)
    (curvature : ℝ → t.toLinearMap.ker → ℝ) (T T₀ t₀ b ρ m q : ℝ)
    (x : Fin 4 → Γ) : Prop where
  injective : Function.Injective x
  outside_bad : ∀ j, x j ∉ bad
  time_mem : ∀ j, t (x j : E) ∈ times
  window_mem : ∀ j, t (x j : E) ∈ Set.Icc (T / 2) T
  time_distance : ∀ j, |t (x j : E) - t₀| ≤ T₀ / 4
  phase_mem : ∀ j, sourceChamberPhaseCoordinate t u hu (x j : E) ∈ Metric.closedBall center b
  phase_diameter : ∀ j k, ‖sourceChamberPhaseCoordinate t u hu (x j : E) -
    sourceChamberPhaseCoordinate t u hu (x k : E)‖ ≤ ρ
  same_profile : ∀ j, profile (x j) = profile (x 0)
  parallelogram : x 0 + x 3 = x 1 + x 2
  first_edge : m < t (x 1 : E) - t (x 0 : E)
  second_edge : m < t (x 2 : E) - t (x 0 : E)
  signed_curvature : ForcingBlockCurvature curvature times center b q

theorem forcing_complete_block_parallelogram
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T T₀ b ρ m q : ℝ}
    (center : Fin ⌊T / (2 * T₀)⌋₊ → t.toLinearMap.ker) (bad : Finset Γ)
    (Profile : Fin ⌊T / (2 * T₀)⌋₊ → Type*)
    [∀ i, Fintype (Profile i)] [∀ i, Nonempty (Profile i)]
    (profile : ∀ i, Γ → Profile i) (curvature : ℝ → t.toLinearMap.ker → ℝ)
    (hT₀ : 0 < T₀) (hT : 4 * T₀ ≤ T) (hρ : 0 < ρ) (hρb : ρ ≤ b) (hm : 0 < m)
    (hretain : ForcingTubeMesh Γ t u hu (T₀ / 4) b)
    (hsum : ForcingTubeMesh Γ t u hu (2 * T₀) (2 * ρ))
    (hshort : ForcingTubeMesh Γ t u hu m (2 * ρ))
    (hcurvature : ∀ i, ForcingBlockCurvature curvature (forcingFullBlock T T₀ i) (center i) b q) :
    let s := Module.finrank ℝ E
    let d := Module.finrank ℝ t.toLinearMap.ker
    let Δ := forcingTimePhaseCovolume Γ t u hu
    let B := T₀ * ρ ^ d / Δ
    (bad.card : ℝ) ≤ ((1 / 2 : ℝ) ^ s / 32) * (T * b ^ d / Δ) →
    (∀ i, 2 ≤ forcingCellCoefficient s d * B / Fintype.card (Profile i)) →
    (∀ i, ∀ double short n : ℕ,
      (double : ℝ) ≤ forcingSumCoefficient s d * B →
      (short : ℝ) ≤ forcingShortCoefficient s d * (m * ρ ^ d / Δ) →
      (forcingCellCoefficient s d / 2) * B / Fintype.card (Profile i) ≤ (n : ℝ) →
      double * (2 * (short + 1)) < n ^ 2) →
    ∃ i, ∃ x : Fin 4 → Γ,
      ForcingSelectedCorners t u hu bad (profile i) (forcingFullBlock T T₀ i) (center i)
        curvature T T₀ (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) b ρ m q x := by
  classical
  dsimp only
  intro hbad hmass henergy
  let time : Γ →+ ℝ := t.toLinearMap.toAddMonoidHom.comp Γ.subtype.toAddMonoidHom
  let phase : Γ →+ t.toLinearMap.ker :=
    (sourceChamberPhaseCoordinate t u hu).toAddMonoidHom.comp Γ.subtype.toAddMonoidHom
  let s := Module.finrank ℝ E
  let d := Module.finrank ℝ t.toLinearMap.ker
  let Δ := forcingTimePhaseCovolume Γ t u hu
  let B := T₀ * ρ ^ d / Δ
  let c := forcingRetainedCoefficient s
  have hc : 0 < c := by dsimp [c, forcingRetainedCoefficient]; positivity
  have hΔ := forcing_time_phase_covolume_pos Γ t u hu
  obtain ⟨i, A, hA, hmem⟩ := forcing_retain_complete_block Γ t u hu hT₀ hT
    (hρ.trans_le hρb) center bad hretain hbad
  let t₀ := T / 2 + ((i.val : ℝ) + 1 / 2) * T₀
  have hbox (x : Γ) (hx : x ∈ A) : |time x - t₀| ≤ T₀ / 4 ∧ ‖phase x - center i‖ ≤ b :=
    (forcing_physical_tube_iff t u hu t₀ (center i) (T₀ / 4) b x).mp (hmem x hx).2
  have htime (x : Γ) (hx : x ∈ A) : |time x - t₀| ≤ T₀ :=
    (hbox x hx).1.trans (by linarith)
  have hshort_scale : (m / T₀) * B = m * ρ ^ d / Δ := by
    dsimp only [B]
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hT₀.ne']
  have hsum' (y : t.toLinearMap.ker) : ∃ points : Finset Γ,
      (∀ x : Γ, |time x - 2 * t₀| ≤ 2 * T₀ → ‖phase x - (y + y)‖ ≤ 2 * ρ → x ∈ points) ∧
      (points.card : ℝ) ≤ forcingSumCoefficient s d * B := by
    obtain ⟨points, hpoints, _, hupp⟩ := forcing_tube_mesh_population Γ t u hu hsum
      ((2 * t₀) • u + ((y + y : t.toLinearMap.ker) : E))
    refine ⟨points, fun x ht hp => (hpoints x).mpr
      ((forcing_physical_tube_iff t u hu (2 * t₀) (y + y) _ _ x).mpr ⟨ht, hp⟩), ?_⟩
    convert hupp using 1
    dsimp only [forcingSumCoefficient, B, s, d, Δ]
    rw [pow_succ, mul_pow]
    ring
  have hshort' : ∃ points : Finset Γ,
      (∀ x : Γ, |time x| ≤ m → ‖phase x‖ ≤ 2 * ρ → x ∈ points) ∧
      (points.card : ℝ) ≤ (forcingShortCoefficient s d * (m / T₀)) * B := by
    obtain ⟨points, hpoints, _, hupp⟩ := forcing_tube_mesh_population Γ t u hu hshort
      ((0 : ℝ) • u + ((0 : t.toLinearMap.ker) : E))
    refine ⟨points, ?_, ?_⟩
    · intro x ht hp
      apply (hpoints x).mpr
      apply (forcing_physical_tube_iff t u hu 0 0 m (2 * ρ) x).mpr
      rw [sub_zero, sub_zero]
      exact ⟨ht, hp⟩
    · rw [mul_assoc, hshort_scale]
      convert hupp using 1
      dsimp only [forcingShortCoefficient, s, d, Δ]
      rw [mul_pow]
      ring
  have henergy' (double short n : ℕ) (hd : (double : ℝ) ≤ forcingSumCoefficient s d * B)
      (hs : (short : ℝ) ≤ (forcingShortCoefficient s d * (m / T₀)) * B)
      (hn : (forcingCellCoefficient s d / 2) * B / Fintype.card (Profile i) ≤ (n : ℝ)) :
      double * (2 * (short + 1)) < n ^ 2 := by
    rw [mul_assoc, hshort_scale] at hs
    exact henergy i double short n hd hs hn
  obtain ⟨x, hinj, hx, hdiam, hprof, hpar, he₁, he₂⟩ := forcing_phase_cell_parallelogram
    time phase (profile i) A (center i) hT₀ hΔ hc hρ hρb hm.le hA htime
    (fun x hx => (hbox x hx).2) hsum' hshort' (hmass i) henergy'
  have hwindow (j : Fin 4) := forcing_inner_block_tubes_in_window t u hu (T := T) (b := b)
    (by linarith) hT₀ center i (x j : E) (hmem (x j) (hx j)).2
  refine ⟨i, x, ⟨hinj, fun j => (hmem _ (hx j)).1, ?_, fun j => (hwindow j).2.2,
    fun j => (hbox _ (hx j)).1, ?_, hdiam, hprof, hpar, he₁, he₂, hcurvature i⟩⟩
  · intro j
    change t (x j : E) ∈ Metric.closedBall t₀ (T₀ / 2)
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (hbox _ (hx j)).1.trans (by linarith)
  · intro j
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hbox _ (hx j)).2

end

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingWindow. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The final tube and all observation, sum and short-edge boxes fit one spectral mesh window. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_box_family_in_mesh_window
    {a C₀ θ ω β cT cW cB CW : ℝ}
    (ha : 0 < a) (ha' : 4 * a < 1) (hC₀ : 10 < C₀)
    (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hloss : θ + ω + β < a)
    (hct : 0 < cT) (hcw : 0 < cW) (hcb : 0 < cB) (hCW : 0 ≤ CW) :
    ∀ᶠ Y : ℝ in atTop, ∀ T w b : ℝ,
      cT * Y ^ (1 - θ) ≤ T →
      cW * Y ^ (-a - ω) ≤ w → w ≤ CW * Y ^ (-a + ω) →
      cB * w * Y ^ (-β) ≤ b → b ≤ w →
      let T₀ := Y ^ (1 - 2 * a)
      let ρ := Y ^ (-10 * a)
      4 * T₀ ≤ T ∧ ρ ≤ b ∧ ∀ L P : ℝ,
        (L = T / 4 ∨ L = T₀ / 4 ∨ L = T₀ ∨ L = 2 * T₀ ∨ L = Y ^ (1 - 3 * a)) →
        (P = w ∨ P = b ∨ P = ρ ∨ P = 2 * ρ) →
        Y ^ (1 - 4 * a) ≤ L ∧ Y ^ (-C₀ * a) ≤ P ∧ P ≤ L := by
  let cL := min (cT / 4) (1 / 4)
  let cP := min cW (min (cB * cW) 1)
  let U := max CW 2
  have hcL : 0 < cL := lt_min (div_pos hct (by norm_num)) (by norm_num)
  have hcP : 0 < cP := lt_min hcw (lt_min (mul_pos hcb hcw) zero_lt_one)
  have hlt : 1 - 2 * a < 1 - θ := by linarith
  have hphase : -10 * a < -a - ω - β := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_forcing_mesh_window (M := U) ha ha' hC₀ hcL hcP,
    eventually_mul_rpow_lt_mul 4 cT hct hlt,
    eventually_rpow_lt_const_mul (cB * cW) (mul_pos hcb hcw) hphase] with Y hY hmesh htime hball
  intro T w b hT hw hfw hb hbw
  dsimp only
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hρ₀ : 0 ≤ Y ^ (-10 * a) := Real.rpow_nonneg hY₀.le _
  have hT₀ : 0 ≤ Y ^ (1 - 2 * a) := Real.rpow_nonneg hY₀.le _
  have hbr : (cB * cW) * Y ^ (-a - ω - β) ≤ b := by
    rw [show -a - ω - β = (-a - ω) + -β by ring, Real.rpow_add hY₀]
    calc
      _ = cB * (cW * Y ^ (-a - ω)) * Y ^ (-β) := by ring
      _ ≤ cB * w * Y ^ (-β) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw hcb.le) (Real.rpow_nonneg hY₀.le _)
      _ ≤ b := hb
  have hρb : Y ^ (-10 * a) ≤ b := hball.le.trans hbr
  have hcL₁ : cL ≤ cT / 4 := min_le_left _ _
  have hcL₂ : cL ≤ 1 / 4 := min_le_right _ _
  have hshort₀ : 0 ≤ Y ^ (1 - 3 * a) := Real.rpow_nonneg hY₀.le _
  have hstep : Y ^ (1 - 3 * a) ≤ Y ^ (1 - 2 * a) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hfull : cL * Y ^ (1 - 3 * a) ≤ T / 4 := by
    have ht1 : cL * Y ^ (1 - 3 * a) ≤ (cT / 4) * Y ^ (1 - θ) :=
      mul_le_mul hcL₁ (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
        hshort₀ (div_nonneg hct.le (by norm_num))
    linarith
  have hinner : cL * Y ^ (1 - 3 * a) ≤ Y ^ (1 - 2 * a) / 4 := by
    have ht1 := mul_le_mul hcL₂ hstep hshort₀ (by norm_num : 0 ≤ (1 / 4 : ℝ))
    linarith
  refine ⟨htime.le.trans hT, hρb, ?_⟩
  intro L P hL hP
  apply hmesh L P
  · rcases hL with rfl | rfl | rfl | rfl | rfl
    · exact hfull
    · exact hinner
    · exact hinner.trans (by linarith)
    · exact hinner.trans (by linarith)
    · exact mul_le_of_le_one_left hshort₀ (hcL₂.trans (by norm_num))
  · have hcP₁ : cP ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hρp := mul_le_of_le_one_left hρ₀ hcP₁
    rcases hP with rfl | rfl | rfl | rfl
    · exact hρp.trans (hρb.trans hbw)
    · exact hρp.trans hρb
    · exact hρp
    · exact hρp.trans (by linarith)
  · have hwp : w ≤ U := calc
        _ ≤ CW * Y ^ (-a + ω) := hfw
        _ ≤ CW * 1 := mul_le_mul_of_nonneg_left
          (by rw [← Real.rpow_zero Y]; exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)) hCW
        _ ≤ U := by simp only [mul_one]; exact le_max_left _ _
    have hρp : Y ^ (-10 * a) ≤ 1 := by
      rw [← Real.rpow_zero Y]
      exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    rcases hP with rfl | rfl | rfl | rfl
    · exact hwp
    · exact hbw.trans hwp
    · exact hρb.trans (hbw.trans hwp)
    · exact (by linarith : 2 * Y ^ (-10 * a) ≤ 2).trans (le_max_right _ _)

end Erdos269Proof

end
