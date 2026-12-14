import Conjectures.Goldbach.Ogp12ErdosDistinct.Transfer

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology
noncomputable section

lemma logarithmic_power {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ j ≤ X ^ δ := by
  have h : Tendsto (fun X : ℝ => C * (Real.log X ^ j / X ^ δ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_natCast] using (tendsto_const_nhds (x := C)).mul
      (isLittleO_log_rpow_rpow_atTop (↑j) hδ).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp h).2 1 zero_lt_one] with X hx he
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at he
  exact he.le

lemma small_divisors {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 < n →
    (n : ℝ) ≤ X → tau n ≤ X ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hk' : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < 2 / δ).trans hk)
  let j := 2 ^ k
  filter_upwards [eventually_gt_atTop 1, log_large 1, logarithmic_power zero_lt_one (2 ^ j) j]
    with X hx hl he
  intro n hn hn'
  rw [Real.rpow_one] at he
  have h : (1 + Real.log X) ^ j ≤ X := by
    rw [← mul_pow] at he
    exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.log X ≤ 2 * Real.log X) j).trans he
  have hx' : 0 < X := by linarith
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  calc
    _ ≤ ∑ i ∈ Icc 1 ⌊X⌋₊, tau i ^ k := single_le_sum (fun i _ => by unfold tau; positivity)
      (mem_Icc.mpr ⟨hn, Nat.le_floor hn'⟩)
    _ ≤ X * (1 + Real.log X) ^ j := tau_moment hx.le k
    _ ≤ X ^ (2 : ℝ) := by rw [Real.rpow_two, sq]; exact mul_le_mul_of_nonneg_left h hx'.le
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hx'.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [(div_lt_iff₀ hδ).mp hk])

lemma log_dominate (a C : ℝ) {i j : ℕ} (hij : i < j) :
    ∀ᶠ X : ℝ in atTop, C * (a + Real.log X) ^ i ≤ Real.log X ^ j := by
  filter_upwards [log_large 1, log_large |a|, log_large (C * 2 ^ i)] with X hl ha hc
  have hl' : 0 < Real.log X := by linarith
  have ha' := abs_le.mp ha
  have he : 0 ≤ a + Real.log X := by linarith
  rcases le_or_gt C 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)
  calc
    _ ≤ C * (2 * Real.log X) ^ i := by gcongr; linarith
    _ = C * 2 ^ i * Real.log X ^ i := by rw [mul_pow, mul_assoc]
    _ ≤ Real.log X * Real.log X ^ i := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := (pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ hl hij)

set_option maxRecDepth 4096 in
lemma band_uniform (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
    diskSaving ((Real.log X ^ j) ^ 320) ((Real.log X ^ j) ^ 320 / A)
      (A ^ 2 / (Real.log X ^ j) ^ 1000) (frozenBand X A) := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (band_saving (2 * j * 320) (2 * j * 1000))
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop 1, log_large 4, ht.eventually (eventually_ge_atTop N)] with X hx hl hN
  intro A ha ha'
  have hs := hn (A ^ 2) (hN.trans ha') true (largeCut X) ⌊A ^ 2⌋₊ (Nat.floor_le (sq_nonneg _))
  have hl₁ := Real.log_le_log (by positivity) ha'
  rw [Real.log_rpow (by linarith : 0 < X)] at hl₁
  have hl₂ : 0 < Real.log (A ^ 2) := by linarith
  have hl₃ : Real.log X ≤ Real.log (A ^ 2) ^ 2 := by nlinarith
  have hl₄ (i : ℕ) : (Real.log X ^ j) ^ i ≤ Real.log (A ^ 2) ^ (2 * j * i) := by
    rw [pow_mul, pow_mul]; gcongr
  rw [Real.sqrt_sq ha.le] at hs
  intro u hu hu' a b x y hx hy
  exact (hs u hu (hu'.trans (hl₄ _)) a b x y (hx.trans (div_le_div_of_nonneg_right (hl₄ _) ha.le))
    (hy.trans (div_le_div_of_nonneg_right (hl₄ _) ha.le))).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hl₄ _))

def slack (θ : ℝ) := (1 / 8 - θ) / 1000

structure Ambient (X θ G F L : ℝ) : Prop where
  size : 1 ≤ X
  logs : 1 ≤ Real.log X
  fine : 2 ≤ G
  cutoff : G ^ 4 ≤ L
  large : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  scale : F = X ^ slack θ
  minor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  log : 66 * Real.log X ≤ L
  physical : physLoss X ≤ L * X
  major : ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 → diskSaving (L ^ 320) (L ^ 320 / A)
    (A ^ 2 / L ^ 1000) (frozenBand X A)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ambient {θ : ℝ} (hθ : θ < 1 / 8) {j : ℕ} (hj : 300 ≤ j) : ∀ᶠ X : ℝ in atTop,
    Ambient X θ (Real.log X ^ j) (X ^ slack θ) ((Real.log X ^ j) ^ 24) := by
  have hδ : 0 < slack θ := by unfold slack; linarith
  have hj' : 64 < j * 24 := by omega
  filter_upwards [eventually_gt_atTop 1, log_large 1000000, small_divisors hδ,
    logarithmic_power hδ 1 (j * 24 * 1000), log_dominate 1 1 (by omega : 16 < j * 24),
    log_dominate (1 + Real.log 10) 540 hj', band_uniform (j * 24)] with X hx hl hs he hq hp hb
  have hl' : 1 ≤ Real.log X := by linarith
  have hx' : 0 < X := by linarith
  have hj₁ : Real.log X ≤ Real.log X ^ j := le_self_pow₀ hl' (by omega)
  have hj₂ : Real.log X ^ j ≤ (Real.log X ^ j) ^ 24 := le_self_pow₀ (one_le_pow₀ hl') (by decide)
  rw [one_mul, pow_mul, pow_mul] at he
  rw [one_mul, pow_mul] at hq
  rw [pow_mul] at hp hb
  refine ⟨hx.le, hl', by linarith, pow_le_pow_right₀ (one_le_pow₀ hl') (by decide),
    hl.trans (hj₁.trans hj₂), he, rfl, hs, ?_, ?_, ?_, hb⟩
  · intro u hu hu'
    have hi : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx.le
    have h : tau u ^ 4 / u ≤ (1 + Real.log ⌊X⌋₊) ^ 16 :=
      le_trans (single_le_sum (f := fun n => tau n ^ 4 / n) (fun n _ => by positivity)
        (mem_Icc.mpr ⟨hu, Nat.le_floor hu'⟩)) (harmonic_majorant hi 4)
    apply (div_le_iff₀ (by positivity : 0 < (u : ℝ))).mp
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (⌊X⌋₊ : ℝ))
    exact h.trans ((pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log
      (by positivity) (Nat.floor_le hx'.le)) 1) 16).trans hq)
  · have he' : 66 * Real.log X ≤ Real.log X ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by linarith only [hl])
    exact he'.trans ((pow_le_pow_right₀ hl' (by omega : 2 ≤ j)).trans hj₂)
  · rw [physLoss, Real.log_mul (by norm_num) hx'.ne', ← add_assoc, mul_right_comm 540]
    exact mul_le_mul_of_nonneg_right hp hx'.le

variable {X θ G F L R A B : ℝ}

lemma Ambient.scales (e : Ambient X θ G F L) (hθ : θ < 1 / 8) (hr : 1 ≤ R) (hr' : R ≤ X ^ θ)
    (ha : 0 < A) (hb : 0 < B) (hsize : A ^ 2 * B ^ 2 = X) (hlo : X ^ (1 / 8 - θ) ≤ B ^ 2)
    (hhi : B ^ 2 ≤ X ^ (3 / 8 : ℝ)) : Scales X R A B F L ∧ X ^ (1 / 2 : ℝ) ≤ A ^ 2 := by
  have hx := e.size
  have hx' : 0 < X := by linarith
  have hB : B ≤ X ^ (3 / 16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rwa [← Real.rpow_mul_natCast hx'.le, show (3 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) = 3 / 8 by norm_num]
  have hA : X ^ (5 / 16 : ℝ) ≤ A := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) ha.le
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < B ^ 2)).mp
    rw [hsize, ← Real.rpow_mul_natCast hx'.le]
    refine (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ X ^ ((5 / 16 : ℝ) * (↑(2 : ℕ) : ℝ)))).trans_eq ?_
    rw [← Real.rpow_add hx', show (5 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) + 3 / 8 = 1 by norm_num, Real.rpow_one]
  have hAB : A * B = X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← hsize, ← mul_pow, Real.sqrt_sq (by positivity)]
  refine ⟨⟨e.large, e.big, ?_, hr, ?_, ?_, hsize, e.minor, e.quarter, by linarith [e.log, e.logs], e.physical⟩, ?_⟩
  · rw [e.scale]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hb.le
    rw [← pow_mul, ← Real.rpow_mul_natCast hx'.le]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)) hlo
  · rw [e.scale, ← Real.rpow_mul_natCast hx'.le]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) hB hb.le (by positivity)) ?_
    rw [← Real.rpow_add hx', ← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)).trans hA
  · rw [hAB, e.scale, ← Real.rpow_mul_natCast hx'.le]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 4) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hA 2)
    rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
