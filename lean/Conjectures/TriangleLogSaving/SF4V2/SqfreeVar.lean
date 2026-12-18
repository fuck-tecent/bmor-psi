import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SF2
import Conjectures.TriangleLogSaving.SF3.Part4
import Conjectures.TriangleLogSaving.SF4V2.Abel

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real MeasureTheory

noncomputable section

/-- Fine log-to-power bound: `(n : ℝ) + 1 ≤ 40000 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 20000 : ℝ)`. -/
lemma sf4_nat_log_rpow_le (n : ℕ) :
    (n : ℝ) + 1 ≤ 40000 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 20000 : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hexp
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hx : (n : ℝ) * Real.log 2 / 20000 + 1 ≤ Real.exp ((n : ℝ) * Real.log 2 / 20000) :=
    Real.add_one_le_exp _
  have hexp_eq : Real.exp ((n : ℝ) * Real.log 2 / 20000) = ((2 ^ n : ℕ) : ℝ) ^ (1 / 20000 : ℝ) := by
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) by rw [Real.rpow_natCast]; norm_cast]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  rw [hexp_eq] at hx
  have h1 : (n : ℝ) + 1 ≤ 40000 * ((n : ℝ) * Real.log 2 / 20000 + 1) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : 40000 * ((n : ℝ) * (1 / 2) / 20000) ≤ 40000 * ((n : ℝ) * Real.log 2 / 20000) := by gcongr
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hx (by norm_num))

lemma sf4_log2_nat_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ 40000 * (n : ℝ) ^ (1 / 20000 : ℝ) := by
  have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  calc (Nat.log 2 n : ℝ) + 1
      ≤ 40000 * ((2 ^ Nat.log 2 n : ℕ) : ℝ) ^ (1 / 20000 : ℝ) := sf4_nat_log_rpow_le _
    _ ≤ 40000 * (n : ℝ) ^ (1 / 20000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) (by norm_num)

lemma sf4_log2_ceil_le {x : ℝ} (hx : 1 ≤ x) :
    (Nat.log 2 ⌈x⌉₊ : ℝ) + 1 ≤ 80000 * x ^ (1 / 20000 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have h2pow : ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
    have h1 : ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    linarith [Nat.ceil_lt_add_one hx0]
  have h2r : (2 : ℝ) ^ (1 / 20000 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 20000 : ℝ) ≤ 1)
  calc (Nat.log 2 ⌈x⌉₊ : ℝ) + 1
      ≤ 40000 * ((2 ^ Nat.log 2 ⌈x⌉₊ : ℕ) : ℝ) ^ (1 / 20000 : ℝ) := sf4_nat_log_rpow_le _
    _ ≤ 40000 * (2 * x) ^ (1 / 20000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2pow (by norm_num)) (by norm_num)
    _ = 40000 * (2 : ℝ) ^ (1 / 20000 : ℝ) * x ^ (1 / 20000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx0]; ring
    _ ≤ 40000 * 2 * x ^ (1 / 20000 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2r (by norm_num)) (by positivity)
    _ = 80000 * x ^ (1 / 20000 : ℝ) := by ring

/-- Helper: measurability of the truncated Möbius periodic sum `S(R, ·, u)`. -/
lemma sf4_SF2_sum_measurable (R u : ℝ) :
    Measurable (fun y : ℝ => ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
      sf4Mu r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) := by
  refine Finset.measurable_sum _ (fun r _ => measurable_const.mul ?_)
  have hfl1 : Measurable (fun y : ℝ => (⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ)) :=
    (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))
  have hfl2 : Measurable (fun y : ℝ => (⌊y / (r : ℝ) ^ 2⌋ : ℝ)) :=
    (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_id.div_const _))
  exact (hfl1.sub hfl2).sub measurable_const

/-- Pointwise bound on `S(R, y, u)`. -/
lemma sf4_SF2_sum_abs_le (R u y : ℝ) :
    |∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
      sf4Mu r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)| ≤
      (⌊Real.sqrt R⌋₊ : ℝ) := by
  calc |∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, _|
      ≤ ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
          |sf4Mu r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        rw [abs_mul]
        have h1 : |sf4Mu r| ≤ 1 := sf4Mu_abs_le_one r
        have h2 : |(⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2| ≤ 1 := by
          have := sf3_D_abs u (r ^ 2) y
          unfold sf3_D at this
          simpa only [Nat.cast_pow] using this
        nlinarith [abs_nonneg (sf4Mu r), abs_nonneg ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)]
    _ = (⌊Real.sqrt R⌋₊ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have : ⌊Real.sqrt R⌋₊ + 1 - 1 = ⌊Real.sqrt R⌋₊ := by omega
        rw [this]

/-- Extended `SF2` variance bound valid for ALL `u ≥ 0` (including `0 ≤ u < 1` via `S(R, y, u) = S(R, y, u+1) - S(R, y+u, 1)`). -/
lemma sf4_SF2_all_u :
    ∃ C : ℝ, 0 < C ∧ ∀ R u x Δ : ℝ, 1 ≤ R → 0 ≤ u → 0 ≤ Δ →
      ∫ y in Set.Icc x (x + Δ),
        (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
          sf4Mu r * ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) ^ 2 ≤
        C * (Δ + R ^ 2) * (Real.sqrt u + 1) := by
  obtain ⟨C2, hC2, hSF2⟩ := Conjectures.TriangleLogSaving.SF2
  refine ⟨6 * C2, by positivity, ?_⟩
  intro R u x Δ hR hu hΔ
  let Sfn : ℝ → ℝ → ℝ := fun u' y =>
    ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
      sf4Mu r * ((⌊(y + u') / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u' / (r : ℝ) ^ 2)
  have hSF2_apply : ∀ u' x' : ℝ, 1 ≤ u' →
      (∫ y in Set.Icc x' (x' + Δ), (Sfn u' y) ^ 2) ≤ C2 * (Δ + R ^ 2) * Real.sqrt u' := by
    intro u' x' hu'
    have h1 := (hSF2 R R u' x' Δ hR le_rfl hu' hΔ).1
    exact h1
  have hS_int : ∀ u' x' : ℝ, IntegrableOn (fun y => (Sfn u' y) ^ 2) (Set.Icc x' (x' + Δ)) := by
    intro u' x'
    refine (integrableOn_const (C := (⌊Real.sqrt R⌋₊ : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      ((sf4_SF2_sum_measurable R u').pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := sf4_SF2_sum_abs_le R u' y
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at hsq
  by_cases hu1 : 1 ≤ u
  · have h1 := hSF2_apply u x hu1
    have hnn : 0 ≤ C2 * (Δ + R ^ 2) := by positivity
    calc (∫ y in Set.Icc x (x + Δ), (Sfn u y) ^ 2)
        ≤ C2 * (Δ + R ^ 2) * Real.sqrt u := h1
      _ ≤ 6 * C2 * (Δ + R ^ 2) * (Real.sqrt u + 1) := by
          nlinarith [Real.sqrt_nonneg u]
  · push Not at hu1
    -- Split `Sfn u y = Sfn (u + 1) y - Sfn 1 (y + u)`!
    have hsplit : ∀ y : ℝ, (Sfn u y) ^ 2 ≤ 2 * (Sfn (u + 1) y) ^ 2 + 2 * (Sfn 1 (y + u)) ^ 2 := by
      intro y
      have heq : Sfn u y = Sfn (u + 1) y - Sfn 1 (y + u) := by
        unfold Sfn
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hadd : y + (u + 1) = y + u + 1 := by ring
        rw [hadd]
        ring
      rw [heq]
      nlinarith [sq_nonneg (Sfn (u + 1) y + Sfn 1 (y + u))]
    have hshift_int : IntegrableOn (fun y => (Sfn 1 (y + u)) ^ 2) (Set.Icc x (x + Δ)) := by
      refine (integrableOn_const (C := (⌊Real.sqrt R⌋₊ : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (((sf4_SF2_sum_measurable R 1).comp (measurable_id.add_const u)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb := sf4_SF2_sum_abs_le R 1 (y + u)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs] at hsq
    have hshift_eq : (∫ y in Set.Icc x (x + Δ), (Sfn 1 (y + u)) ^ 2) =
        ∫ z in Set.Icc (x + u) ((x + u) + Δ), (Sfn 1 z) ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_add_right (fun z => (Sfn 1 z) ^ 2) u,
        show x + Δ + u = (x + u) + Δ by ring,
        intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hb1 := hSF2_apply (u + 1) x (by linarith)
    have hb2 := hSF2_apply 1 (x + u) le_rfl
    have hsqrt2 : Real.sqrt (u + 1) ≤ 2 := by
      calc Real.sqrt (u + 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsum_int : IntegrableOn (fun y => 2 * (Sfn (u + 1) y) ^ 2 + 2 * (Sfn 1 (y + u)) ^ 2)
        (Set.Icc x (x + Δ)) :=
      ((hS_int (u + 1) x).const_mul 2).add (hshift_int.const_mul 2)
    calc (∫ y in Set.Icc x (x + Δ), (Sfn u y) ^ 2)
        ≤ ∫ y in Set.Icc x (x + Δ), (2 * (Sfn (u + 1) y) ^ 2 + 2 * (Sfn 1 (y + u)) ^ 2) :=
          MeasureTheory.setIntegral_mono_on (hS_int u x) hsum_int
            measurableSet_Icc (fun y _ => hsplit y)
      _ = 2 * (∫ y in Set.Icc x (x + Δ), (Sfn (u + 1) y) ^ 2) +
          2 * (∫ y in Set.Icc x (x + Δ), (Sfn 1 (y + u)) ^ 2) := by
          rw [MeasureTheory.integral_add ((hS_int (u + 1) x).const_mul 2) (hshift_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (∫ y in Set.Icc x (x + Δ), (Sfn (u + 1) y) ^ 2) +
          2 * (∫ z in Set.Icc (x + u) ((x + u) + Δ), (Sfn 1 z) ^ 2) := by rw [hshift_eq]
      _ ≤ 2 * (C2 * (Δ + R ^ 2) * Real.sqrt (u + 1)) + 2 * (C2 * (Δ + R ^ 2) * Real.sqrt 1) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hb1 (by norm_num))
            (mul_le_mul_of_nonneg_left hb2 (by norm_num))
      _ ≤ 6 * C2 * (Δ + R ^ 2) * (Real.sqrt u + 1) := by
          rw [Real.sqrt_one]
          have hnn : 0 ≤ C2 * (Δ + R ^ 2) := by positivity
          nlinarith only [hsqrt2, hnn, Real.sqrt_nonneg u]

/-- Helper: `L²` bound on `sf3_mid_L2` term for `Z ≥ 2^4000`, `Z^(1/200) ≤ u ≤ Z^(41/100)`. -/
private lemma sf4_mid_part_le (C_d : ℝ) (hCd : 0 < C_d)
    (hmid : ∀ (L0 R0 u θ : ℝ) (A U K T0 T1 : ℕ),
      L0 ≤ R0 → 0 < R0 - L0 → 1 ≤ u → 1 ≤ A → A ≤ U → 1 ≤ K →
      0 < θ → θ ≤ 1 / (16 * u) → 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 →
      2 * u ≤ ((A : ℝ) / 2) ^ 2 → 1 ≤ T0 → T0 ≤ T1 → u ≤ (T1 : ℝ) ^ 2 →
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        24 * (R0 - L0) * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          ((300 : ℕ).factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * ((R0 - L0) * θ) ^ 2) ^ 300) +
        2 * (U : ℝ) ^ 2 * ((R0 - L0) + (U : ℝ) ^ 2) / (K : ℝ)) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ Z u : ℝ, (2 : ℝ) ^ (4000 : ℕ) ≤ Z →
      Z ^ (1 / 200 : ℝ) ≤ u → u ≤ Z ^ (41 / 100 : ℝ) →
      let A : ℕ := ⌈Real.sqrt (8 * u)⌉₊
      let U : ℕ := ⌊Z ^ (37 / 100 : ℝ)⌋₊
      1 ≤ A ∧ A ≤ U ∧
      (∫ x in Set.Icc (Z / 2) (2 * Z), (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) ≤
        C_m * Z * Real.sqrt u := by
  obtain ⟨F300, hF300_eq, hF300⟩ : ∃ F300 : ℝ, F300 = ((300 : ℕ).factorial : ℝ) ∧ 0 < F300 :=
    ⟨_, rfl, Nat.cast_pos.mpr (Nat.factorial_pos 300)⟩
  let C_log : ℝ := 80000
  let C_m : ℝ := 36 * (C_d + 2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) + 4 * F300) + 6
  refine ⟨C_m, by unfold C_m C_log; positivity, ?_⟩
  intro Z u hZ hu_lo hu_hi A U
  have hZ1 : 1 ≤ Z := le_trans (one_le_pow₀ (by norm_num)) hZ
  have hZpow : ∀ r : ℝ, 0 ≤ r → (2 : ℝ) ^ ((4000 : ℝ) * r) ≤ Z ^ r := fun r hr => by
    calc (2 : ℝ) ^ ((4000 : ℝ) * r) = ((2 : ℝ) ^ (4000 : ℕ)) ^ r := by
          rw [← Real.rpow_natCast (2 : ℝ) 4000, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Z ^ r := Real.rpow_le_rpow (by positivity) hZ hr
  clear hZ
  have hZ0 : 0 < Z := by linarith only [hZ1]
  have hu20 : (2 : ℝ) ^ (20 : ℕ) ≤ u := by
    calc (2 : ℝ) ^ (20 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (1 / 200)) := by
          rw [show (4000 : ℝ) * (1 / 200) = (20 : ℕ) by norm_num, Real.rpow_natCast]
      _ ≤ Z ^ (1 / 200 : ℝ) := hZpow _ (by norm_num)
      _ ≤ u := hu_lo
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu20
  have hu0 : 0 < u := by linarith only [hu1]
  have hZ165 : (12 : ℝ) ≤ Z ^ (33 / 200 : ℝ) :=
    le_trans (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)) <|
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 4 ≤ 660)) <|
    by
      calc (2 : ℝ) ^ (660 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (33 / 200)) := by
            rw [show (4000 : ℝ) * (33 / 200) = (660 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Z ^ (33 / 200 : ℝ) := hZpow _ (by norm_num)
  have hZ37 : (2 : ℝ) ≤ Z ^ (37 / 100 : ℝ) :=
    le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 1480 ≠ 0)) <|
    by
      calc (2 : ℝ) ^ (1480 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (37 / 100)) := by
            rw [show (4000 : ℝ) * (37 / 100) = (1480 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Z ^ (37 / 100 : ℝ) := hZpow _ (by norm_num)
  have hZ24 : (8 : ℝ) ≤ Z ^ (24 / 100 : ℝ) :=
    le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ)) <|
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 3 ≤ 960)) <|
    by
      calc (2 : ℝ) ^ (960 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (24 / 100)) := by
            rw [show (4000 : ℝ) * (24 / 100) = (960 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Z ^ (24 / 100 : ℝ) := hZpow _ (by norm_num)
  have hZ57 : (16 : ℝ) ≤ Z ^ (57 / 100 : ℝ) :=
    le_trans (by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)) <|
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 4 ≤ 2280)) <|
    by
      calc (2 : ℝ) ^ (2280 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (57 / 100)) := by
            rw [show (4000 : ℝ) * (57 / 100) = (2280 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Z ^ (57 / 100 : ℝ) := hZpow _ (by norm_num)
  -- Bounds on `A, U, θ, K, T0, T1`
  have hA_lo : Real.sqrt (8 * u) ≤ (A : ℝ) := Nat.le_ceil _
  have hA_hi : (A : ℝ) ≤ 6 * Real.sqrt u := by
    have h1 : (A : ℝ) < Real.sqrt (8 * u) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (8 * u) = Real.sqrt 8 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
    have h8 : Real.sqrt 8 ≤ 3 := by
      calc Real.sqrt 8 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsu : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    nlinarith only [h1, h2, h8, hsu, Real.sqrt_nonneg u]
  have hA1 : 1 ≤ A := Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (by positivity))
  have hA_u : 2 * u ≤ ((A : ℝ) / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA_lo 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith only [hsq, show ((A : ℝ) / 2) ^ 2 = (A : ℝ) ^ 2 / 4 by ring]
  have hU_hi : (U : ℝ) ≤ Z ^ (37 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hU_lo : Z ^ (37 / 100 : ℝ) / 2 ≤ (U : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Z ^ (37 / 100 : ℝ))
    linarith only [h1, hZ37]
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith only [hZ37])
  have hAU : A ≤ U := by
    have hsu : Real.sqrt u ≤ Z ^ (41 / 200 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc u ^ (1 / 2 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
        _ = Z ^ (41 / 200 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
    have hA_Z : (A : ℝ) ≤ (U : ℝ) := by
      calc (A : ℝ) ≤ 6 * Real.sqrt u := hA_hi
        _ ≤ 6 * Z ^ (41 / 200 : ℝ) := by gcongr
        _ ≤ (Z ^ (33 / 200 : ℝ) / 2) * Z ^ (41 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hZ165]) (by positivity)
        _ = Z ^ (37 / 100 : ℝ) / 2 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hZ0]; norm_num
        _ ≤ (U : ℝ) := hU_lo
    exact_mod_cast hA_Z
  let θ : ℝ := 1 / Z ^ (98 / 100 : ℝ)
  let K : ℕ := ⌈Z⌉₊
  let T0 : ℕ := ⌊u ^ (2 / 5 : ℝ)⌋₊
  let T1 : ℕ := ⌈u ^ (11 / 20 : ℝ)⌉₊
  have hθ0 : 0 < θ := by unfold θ; positivity
  have hK_lo : Z ≤ (K : ℝ) := Nat.le_ceil Z
  have hK_hi : (K : ℝ) ≤ 2 * Z := by linarith only [Nat.ceil_lt_add_one hZ0.le, hZ1]
  have hK1 : 1 ≤ K := Nat.one_le_ceil_iff.mpr hZ0
  have hu25 : (2 : ℝ) ≤ u ^ (2 / 5 : ℝ) := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (20 : ℕ)) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ u ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hu20 (by norm_num)
  have hT0_hi : (T0 : ℝ) ≤ u ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hT0_lo : u ^ (2 / 5 : ℝ) / 2 ≤ (T0 : ℝ) := by linarith only [Nat.lt_floor_add_one (u ^ (2 / 5 : ℝ)), hu25]
  have hT0_1 : 1 ≤ T0 := Nat.le_floor (by norm_num; linarith only [hu25])
  have hT1_lo : u ^ (11 / 20 : ℝ) ≤ (T1 : ℝ) := Nat.le_ceil _
  have hT1_hi : (T1 : ℝ) ≤ 2 * u ^ (11 / 20 : ℝ) := by
    have h1 : 1 ≤ u ^ (11 / 20 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ (11 / 20 : ℝ)), h1]
  have hT01 : T0 ≤ T1 := by
    have h1 : (T0 : ℝ) ≤ (T1 : ℝ) := hT0_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : (2 / 5 : ℝ) ≤ 11 / 20)).trans hT1_lo)
    exact_mod_cast h1
  have hT1_u : u ≤ (T1 : ℝ) ^ 2 := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ (11 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = (u ^ (11 / 20 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      _ ≤ (T1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT1_lo 2
  have hθ_u : θ ≤ 1 / (16 * u) := by
    unfold θ
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    calc 16 * u ≤ Z ^ (57 / 100 : ℝ) * Z ^ (41 / 100 : ℝ) :=
          mul_le_mul hZ57 hu_hi hu0.le (by positivity)
      _ = Z ^ (98 / 100 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
  have hθ_U : 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 := by
    unfold θ
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hU2 : (U : ℝ) ^ 2 ≤ Z ^ (74 / 100 : ℝ) := by
      calc (U : ℝ) ^ 2 ≤ (Z ^ (37 / 100 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
        _ = Z ^ (74 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; norm_num
    have h8 : 8 * (U : ℝ) ^ 2 ≤ Z ^ (98 / 100 : ℝ) := by
      calc 8 * (U : ℝ) ^ 2 ≤ Z ^ (24 / 100 : ℝ) * Z ^ (74 / 100 : ℝ) :=
            mul_le_mul hZ24 hU2 (sq_nonneg _) (by positivity)
        _ = Z ^ (98 / 100 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
    linarith only [h8]
  refine ⟨hA1, hAU, ?_⟩
  have hraw := hmid (Z / 2) (2 * Z) u θ A U K T0 T1 (by linarith only [hZ0]) (by linarith only [hZ0]) hu1 hA1 hAU hK1
    hθ0 hθ_u hθ_U hA_u hT0_1 hT01 hT1_u
  have hW : 2 * Z - Z / 2 = (3 / 2 : ℝ) * Z := by ring
  obtain ⟨D300, hD300_eq, hD300_pos⟩ : ∃ D300 : ℝ, D300 = (Real.pi * ((3 / 2 : ℝ) * Z * θ) ^ 2) ^ 300 ∧ 0 < D300 :=
    ⟨_, rfl, by positivity⟩
  rw [hW, ← hF300_eq, ← hD300_eq] at hraw
  -- Bound each of the 7 pieces inside `hraw`!
  have hlogU : (Nat.log 2 U : ℝ) + 1 ≤ C_log * Z ^ (1 / 20000 : ℝ) := by
    calc (Nat.log 2 U : ℝ) + 1 ≤ 40000 * (U : ℝ) ^ (1 / 20000 : ℝ) := sf4_log2_nat_le hU1
      _ ≤ 40000 * (Z ^ (37 / 100 : ℝ)) ^ (1 / 20000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hU_hi (by norm_num)) (by norm_num)
      _ = 40000 * Z ^ (37 / 2000000 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
      _ ≤ C_log * Z ^ (1 / 20000 : ℝ) := by
          unfold C_log
          exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)) (by positivity) (by norm_num)
  have hlogU_sq : ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤ C_log ^ 2 * Z ^ (1 / 10000 : ℝ) := by
    calc ((Nat.log 2 U : ℝ) + 1) ^ 2 ≤ (C_log * Z ^ (1 / 20000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogU 2
      _ = C_log ^ 2 * (Z ^ (1 / 20000 : ℝ)) ^ (2 : ℕ) := mul_pow _ _ 2
      _ = C_log ^ 2 * Z ^ (1 / 10000 : ℝ) := by
          rw [← Real.rpow_natCast (Z ^ (1 / 20000 : ℝ)) 2, ← Real.rpow_mul hZ0.le]; norm_num
  have hlogK : (Nat.log 2 K : ℝ) + 2 ≤ 2 * C_log * Z ^ (1 / 20000 : ℝ) := by
    have h1 : (Nat.log 2 K : ℝ) + 1 ≤ C_log * Z ^ (1 / 20000 : ℝ) := sf4_log2_ceil_le hZ1
    have h2 : (1 : ℝ) ≤ C_log * Z ^ (1 / 20000 : ℝ) := by
      have h3 : (1 : ℝ) ≤ Z ^ (1 / 20000 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
      unfold C_log; linarith only [h3]
    linarith only [h1, h2]
  have hU2_θ : (U : ℝ) ^ 2 * θ ≤ Z ^ (-(24 / 100 : ℝ)) := by
    unfold θ
    have hU2 : (U : ℝ) ^ 2 ≤ Z ^ (74 / 100 : ℝ) := by
      calc (U : ℝ) ^ 2 ≤ (Z ^ (37 / 100 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
        _ = Z ^ (74 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; norm_num
    rw [mul_one_div, div_le_iff₀ (by positivity), ← Real.rpow_add hZ0]
    simpa only [show -(24 / 100 : ℝ) + 98 / 100 = 74 / 100 by norm_num] using hU2
  -- Term 1: `C_d * u / A ≤ C_d * √u`
  have hm1 : C_d * u / (A : ℝ) ≤ C_d * Real.sqrt u := by
    have hA_su : Real.sqrt u ≤ (A : ℝ) := (Real.sqrt_le_sqrt (by linarith)).trans hA_lo
    rw [div_le_iff₀ (by positivity)]
    calc C_d * u = C_d * (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu0.le]
      _ = C_d * Real.sqrt u * Real.sqrt u := by ring
      _ ≤ C_d * Real.sqrt u * (A : ℝ) := mul_le_mul_of_nonneg_left hA_su (by positivity)
  -- Term 2: `Z^(1/10000) * u * U^2 * θ ≤ √u`
  have hm2 : Z ^ (1 / 10000 : ℝ) * (u * (U : ℝ) ^ 2 * θ) ≤ Real.sqrt u := by
    have hsu_Z : Real.sqrt u ≤ Z ^ (41 / 200 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc u ^ (1 / 2 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
        _ = Z ^ (41 / 200 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
    have hZneg : Z ^ (1 / 10000 : ℝ) * Z ^ (41 / 200 : ℝ) * Z ^ (-(24 / 100 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by norm_num)
    calc Z ^ (1 / 10000 : ℝ) * (u * (U : ℝ) ^ 2 * θ)
        = Real.sqrt u * (Z ^ (1 / 10000 : ℝ) * Real.sqrt u * ((U : ℝ) ^ 2 * θ)) := by
          rw [show Real.sqrt u * (Z ^ (1 / 10000 : ℝ) * Real.sqrt u * ((U : ℝ) ^ 2 * θ)) =
            Z ^ (1 / 10000 : ℝ) * ((Real.sqrt u * Real.sqrt u) * (U : ℝ) ^ 2 * θ) by ring,
            Real.mul_self_sqrt hu0.le]
      _ ≤ Real.sqrt u * (Z ^ (1 / 10000 : ℝ) * Z ^ (41 / 200 : ℝ) * Z ^ (-(24 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsu_Z (by positivity))
            hU2_θ (by positivity) (by positivity)) (Real.sqrt_nonneg u)
      _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left hZneg (Real.sqrt_nonneg u)
      _ = Real.sqrt u := mul_one _
  -- Term 3: `Z^(1/10000) * u * T1^2 * U^2 * θ / T0^3 ≤ 32 * √u`
  have hm3 : Z ^ (1 / 10000 : ℝ) * (u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3) ≤ 32 * Real.sqrt u := by
    have hT1sq : (T1 : ℝ) ^ 2 ≤ 4 * u ^ (11 / 10 : ℝ) := by
      calc (T1 : ℝ) ^ 2 ≤ (2 * u ^ (11 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT1_hi 2
        _ = 4 * (u ^ (11 / 20 : ℝ)) ^ (2 : ℕ) := by rw [mul_pow]; norm_num
        _ = 4 * u ^ (11 / 10 : ℝ) := by rw [← Real.rpow_natCast (u ^ (11 / 20 : ℝ)) 2, ← Real.rpow_mul hu0.le]; norm_num
    have hT0cu : u ^ (6 / 5 : ℝ) / 8 ≤ (T0 : ℝ) ^ 3 := by
      calc u ^ (6 / 5 : ℝ) / 8 = (u ^ (2 / 5 : ℝ) / 2) ^ (3 : ℕ) := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
        _ ≤ (T0 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hT0_lo 3
    have hu_ratio : u * (T1 : ℝ) ^ 2 / (T0 : ℝ) ^ 3 ≤ 32 * Real.sqrt u * u ^ (2 / 5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc u * (T1 : ℝ) ^ 2 ≤ u * (4 * u ^ (11 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hT1sq hu0.le
        _ = 4 * u ^ (21 / 10 : ℝ) := by
            rw [show u * (4 * u ^ (11 / 10 : ℝ)) = 4 * (u ^ (1 : ℝ) * u ^ (11 / 10 : ℝ)) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hu0]; norm_num
        _ = 32 * Real.sqrt u * u ^ (2 / 5 : ℝ) * (u ^ (6 / 5 : ℝ) / 8) := by
            rw [Real.sqrt_eq_rpow]
            have : u ^ (1 / 2 : ℝ) * u ^ (2 / 5 : ℝ) * u ^ (6 / 5 : ℝ) = u ^ (21 / 10 : ℝ) := by
              rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; norm_num
            linarith [show 32 * u ^ (1 / 2 : ℝ) * u ^ (2 / 5 : ℝ) * (u ^ (6 / 5 : ℝ) / 8) =
              4 * (u ^ (1 / 2 : ℝ) * u ^ (2 / 5 : ℝ) * u ^ (6 / 5 : ℝ)) by ring]
        _ ≤ 32 * Real.sqrt u * u ^ (2 / 5 : ℝ) * (T0 : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hT0cu (by positivity)
    have hu25_Z : u ^ (2 / 5 : ℝ) ≤ Z ^ (41 / 250 : ℝ) := by
      calc u ^ (2 / 5 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
        _ = Z ^ (41 / 250 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
    have hZneg : Z ^ (1 / 10000 : ℝ) * Z ^ (41 / 250 : ℝ) * Z ^ (-(24 / 100 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hZ1 (by norm_num)
    calc Z ^ (1 / 10000 : ℝ) * (u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3)
        = Z ^ (1 / 10000 : ℝ) * (u * (T1 : ℝ) ^ 2 / (T0 : ℝ) ^ 3) * ((U : ℝ) ^ 2 * θ) := by ring
      _ ≤ Z ^ (1 / 10000 : ℝ) * (32 * Real.sqrt u * u ^ (2 / 5 : ℝ)) * Z ^ (-(24 / 100 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_ratio (by positivity)) hU2_θ (by positivity) (by positivity)
      _ = 32 * Real.sqrt u * (Z ^ (1 / 10000 : ℝ) * u ^ (2 / 5 : ℝ) * Z ^ (-(24 / 100 : ℝ))) := by ring
      _ ≤ 32 * Real.sqrt u * (Z ^ (1 / 10000 : ℝ) * Z ^ (41 / 250 : ℝ) * Z ^ (-(24 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu25_Z (by positivity)) (by positivity)) (by positivity)
      _ ≤ 32 * Real.sqrt u * 1 := mul_le_mul_of_nonneg_left hZneg (by positivity)
      _ = 32 * Real.sqrt u := mul_one _
  -- Term 4: `Z^(1/10000) * (u / T1) ≤ √u`
  have hm4 : Z ^ (1 / 10000 : ℝ) * (u / (T1 : ℝ)) ≤ Real.sqrt u := by
    have hZ_u : Z ^ (1 / 10000 : ℝ) ≤ u ^ (1 / 20 : ℝ) := by
      calc Z ^ (1 / 10000 : ℝ) ≤ Z ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
        _ = (Z ^ (1 / 200 : ℝ)) ^ (1 / 20 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
        _ ≤ u ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hu_lo (by norm_num)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    calc Z ^ (1 / 10000 : ℝ) * u ≤ u ^ (1 / 20 : ℝ) * u := mul_le_mul_of_nonneg_right hZ_u hu0.le
      _ = Real.sqrt u * u ^ (11 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, show u ^ (1 / 20 : ℝ) * u = u ^ (1 / 20 : ℝ) * u ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hu0, ← Real.rpow_add hu0]; norm_num
      _ ≤ Real.sqrt u * (T1 : ℝ) := mul_le_mul_of_nonneg_left hT1_lo (Real.sqrt_nonneg u)
  -- Term 5: `Z^(1/10000) * T0 * Z^(1/20000) ≤ √u`
  have hm5 : Z ^ (1 / 10000 : ℝ) * ((T0 : ℝ) * Z ^ (1 / 20000 : ℝ)) ≤ Real.sqrt u := by
    have hZ_u : Z ^ (3 / 20000 : ℝ) ≤ u ^ (1 / 10 : ℝ) := by
      calc Z ^ (3 / 20000 : ℝ) ≤ Z ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
        _ = (Z ^ (1 / 200 : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
        _ ≤ u ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hu_lo (by norm_num)
    calc Z ^ (1 / 10000 : ℝ) * ((T0 : ℝ) * Z ^ (1 / 20000 : ℝ))
        = (Z ^ (1 / 10000 : ℝ) * Z ^ (1 / 20000 : ℝ)) * (T0 : ℝ) := by ring
      _ = Z ^ (3 / 20000 : ℝ) * (T0 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
      _ ≤ u ^ (1 / 10 : ℝ) * u ^ (2 / 5 : ℝ) := mul_le_mul hZ_u hT0_hi (Nat.cast_nonneg _) (by positivity)
      _ = Real.sqrt u := by rw [← Real.rpow_add hu0, Real.sqrt_eq_rpow]; norm_num
  -- Term 6: `F300 * U^2 * K^2 / D300 ≤ 4 * F300 * √u`
  have hm6 : F300 * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / D300 ≤ 4 * F300 * Real.sqrt u := by
    have hbase : Z ^ (1 / 25 : ℝ) ≤ Real.pi * ((3 / 2 : ℝ) * Z * θ) ^ 2 := by
      have hZθ : (3 / 2 : ℝ) * Z * θ = (3 / 2 : ℝ) * Z ^ (1 / 50 : ℝ) := by
        unfold θ
        rw [mul_one_div, show (3 / 2 : ℝ) * Z / Z ^ (98 / 100 : ℝ) =
          (3 / 2 : ℝ) * (Z ^ (1 : ℝ) / Z ^ (98 / 100 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hZ0]; norm_num
      rw [hZθ, mul_pow, ← Real.rpow_natCast (Z ^ (1 / 50 : ℝ)) 2, ← Real.rpow_mul hZ0.le]
      have hcoef : (1 : ℝ) ≤ Real.pi * (3 / 2 : ℝ) ^ 2 := by nlinarith only [Real.pi_gt_three]
      calc Z ^ (1 / 25 : ℝ) = 1 * Z ^ ((1 / 50 : ℝ) * (2 : ℕ)) := by norm_num
        _ ≤ Real.pi * (3 / 2 : ℝ) ^ 2 * Z ^ ((1 / 50 : ℝ) * (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = Real.pi * ((3 / 2 : ℝ) ^ 2 * Z ^ ((1 / 50 : ℝ) * (2 : ℕ))) := by ring
    have hden : Z ^ (12 : ℕ) ≤ D300 := by
      rw [hD300_eq]
      calc Z ^ (12 : ℕ) = (Z ^ (1 / 25 : ℝ)) ^ (300 : ℕ) := by
            rw [← Real.rpow_natCast (Z ^ (1 / 25 : ℝ)) 300, ← Real.rpow_mul hZ0.le, ← Real.rpow_natCast Z 12]; norm_num
        _ ≤ (Real.pi * ((3 / 2 : ℝ) * Z * θ) ^ 2) ^ 300 := pow_le_pow_left₀ (by positivity) hbase 300
    have hnum : (U : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ 4 * Z ^ (12 : ℕ) := by
      have hU2 : (U : ℝ) ^ 2 ≤ Z ^ (2 : ℕ) := by
        have hUZ : (U : ℝ) ≤ Z := hU_hi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (37 / 100 : ℝ) ≤ 1))
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hUZ 2
      have hK2 : (K : ℝ) ^ 2 ≤ 4 * Z ^ (2 : ℕ) := by
        calc (K : ℝ) ^ 2 ≤ (2 * Z) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_hi 2
          _ = 4 * Z ^ (2 : ℕ) := by ring
      calc (U : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ Z ^ (2 : ℕ) * (4 * Z ^ (2 : ℕ)) := mul_le_mul hU2 hK2 (sq_nonneg _) (by positivity)
        _ = 4 * Z ^ (4 : ℕ) := by ring
        _ ≤ 4 * Z ^ (12 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (by norm_num)) (by norm_num)
    have hsu1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    rw [div_le_iff₀ hD300_pos]
    calc F300 * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 = F300 * ((U : ℝ) ^ 2 * (K : ℝ) ^ 2) := by ring
      _ ≤ F300 * (4 * Z ^ (12 : ℕ)) := mul_le_mul_of_nonneg_left hnum hF300.le
      _ = 4 * F300 * Z ^ (12 : ℕ) := by ring
      _ ≤ 4 * F300 * D300 := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ 4 * F300 * Real.sqrt u * D300 :=
          mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsu1 (by positivity : 0 ≤ 4 * F300))
            hD300_pos.le
  -- Term 7: `2 * U^2 * ((3/2) * Z + U^2) / K ≤ 6 * Z * √u`
  have hm7 : 2 * (U : ℝ) ^ 2 * ((3 / 2 : ℝ) * Z + (U : ℝ) ^ 2) / (K : ℝ) ≤ 6 * Z * Real.sqrt u := by
    have hU2_Z : (U : ℝ) ^ 2 ≤ Z := by
      calc (U : ℝ) ^ 2 ≤ (Z ^ (37 / 100 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
        _ = Z ^ (74 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]; norm_num
        _ ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
        _ = Z := Real.rpow_one Z
    have hsu1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    rw [div_le_iff₀ (by positivity)]
    calc 2 * (U : ℝ) ^ 2 * ((3 / 2 : ℝ) * Z + (U : ℝ) ^ 2)
        ≤ 2 * Z * ((3 / 2 : ℝ) * Z + Z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hU2_Z (by norm_num)) (by linarith only [hU2_Z]) (by positivity) (by positivity)
      _ = 5 * Z * Z := by ring
      _ ≤ 6 * Z * (Real.sqrt u * (K : ℝ)) := by
          have hZK : Z ≤ Real.sqrt u * (K : ℝ) := by
            calc Z = 1 * Z := (one_mul Z).symm
              _ ≤ Real.sqrt u * (K : ℝ) := mul_le_mul hsu1 hK_lo hZ0.le (Real.sqrt_nonneg u)
          nlinarith only [hZK, hZ0]
      _ = 6 * Z * Real.sqrt u * (K : ℝ) := by ring
  -- Combine all 7 terms!
  have hlog_block : 2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
      (200000 * u * (U : ℝ) ^ 2 * θ +
       65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
       1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) ≤
      2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) * Real.sqrt u := by
    have h1 := mul_le_mul_of_nonneg_right hlogU_sq (show 0 ≤ 200000 * u * (U : ℝ) ^ 2 * θ +
      65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
      1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2) by positivity)
    have h5' : Z ^ (1 / 10000 : ℝ) * (1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) ≤
        1024 * (2 * C_log) * Real.sqrt u := by
      calc Z ^ (1 / 10000 : ℝ) * (1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2))
          ≤ Z ^ (1 / 10000 : ℝ) * (1024 * (T0 : ℝ) * (2 * C_log * Z ^ (1 / 20000 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogK (by positivity)) (by positivity)
        _ = 1024 * (2 * C_log) * (Z ^ (1 / 10000 : ℝ) * ((T0 : ℝ) * Z ^ (1 / 20000 : ℝ))) := by ring
        _ ≤ 1024 * (2 * C_log) * Real.sqrt u := mul_le_mul_of_nonneg_left hm5 (by unfold C_log; positivity)
    have hsum4 : Z ^ (1 / 10000 : ℝ) *
        (200000 * u * (U : ℝ) ^ 2 * θ +
         65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
         1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) ≤
        (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) * Real.sqrt u := by
      have ha : Z ^ (1 / 10000 : ℝ) * (200000 * u * (U : ℝ) ^ 2 * θ) ≤ 200000 * Real.sqrt u := by
        linarith only [mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 200000),
          show Z ^ (1 / 10000 : ℝ) * (200000 * u * (U : ℝ) ^ 2 * θ) =
            200000 * (Z ^ (1 / 10000 : ℝ) * (u * (U : ℝ) ^ 2 * θ)) by ring]
      have hb : Z ^ (1 / 10000 : ℝ) * (65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3) ≤
          65536 * 32 * Real.sqrt u := by
        linarith only [mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 65536),
          show Z ^ (1 / 10000 : ℝ) * (65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3) =
            65536 * (Z ^ (1 / 10000 : ℝ) * (u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3)) by ring]
      have hc : Z ^ (1 / 10000 : ℝ) * (1024 * u / (T1 : ℝ)) ≤ 1024 * Real.sqrt u := by
        linarith only [mul_le_mul_of_nonneg_left hm4 (by norm_num : (0 : ℝ) ≤ 1024),
          show Z ^ (1 / 10000 : ℝ) * (1024 * u / (T1 : ℝ)) =
            1024 * (Z ^ (1 / 10000 : ℝ) * (u / (T1 : ℝ))) by ring]
      linarith only [ha, hb, hc, h5',
        show Z ^ (1 / 10000 : ℝ) * (200000 * u * (U : ℝ) ^ 2 * θ +
          65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
          1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) =
          Z ^ (1 / 10000 : ℝ) * (200000 * u * (U : ℝ) ^ 2 * θ) +
          Z ^ (1 / 10000 : ℝ) * (65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3) +
          Z ^ (1 / 10000 : ℝ) * (1024 * u / (T1 : ℝ)) +
          Z ^ (1 / 10000 : ℝ) * (1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) by ring]
    let B4 : ℝ := 200000 * u * (U : ℝ) ^ 2 * θ +
      65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
      1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)
    calc 2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 * B4
        = 2 * (((Nat.log 2 U : ℝ) + 1) ^ 2 * B4) := by ring
      _ ≤ 2 * (C_log ^ 2 * Z ^ (1 / 10000 : ℝ) * B4) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * C_log ^ 2 * (Z ^ (1 / 10000 : ℝ) * B4) := by ring
      _ ≤ 2 * C_log ^ 2 * ((200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hsum4 (by unfold C_log; positivity)
      _ = 2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) * Real.sqrt u := by ring
  have hinner : C_d * u / (A : ℝ) +
      2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
        (200000 * u * (U : ℝ) ^ 2 * θ +
         65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
         1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
      F300 * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / D300 ≤
      (C_d + 2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) + 4 * F300) * Real.sqrt u := by
    linarith only [hm1, hlog_block, hm6]
  have hmain := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 24 * ((3 / 2 : ℝ) * Z) by positivity)
  have h24 : 24 * ((3 / 2 : ℝ) * Z) *
      ((C_d + 2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) + 4 * F300) * Real.sqrt u) =
      36 * (C_d + 2 * C_log ^ 2 * (200000 + 65536 * 32 + 1024 + 1024 * (2 * C_log)) + 4 * F300) * Z * Real.sqrt u := by ring
  unfold C_m
  linarith only [hraw, hmain, h24, hm7]

/-- Uniform squarefree short-interval variance in the main range `Z^(1/200) ≤ u ≤ Z^(41/100)`. -/
lemma sf4_sqfree_var_mid_u :
    ∃ C Z₀ : ℝ, 0 < C ∧ 10 ≤ Z₀ ∧ ∀ Z u : ℝ, Z₀ ≤ Z →
      Z ^ (1 / 200 : ℝ) ≤ u → u ≤ Z ^ (41 / 100 : ℝ) →
      ∫ x in Set.Icc (Z / 2) (2 * Z),
        ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 ≤
        C * Z * Real.sqrt u := by
  obtain ⟨C_d, hCd, hmid⟩ := sf3_mid_L2
  obtain ⟨C_m, hCm, hmid_bd⟩ := sf4_mid_part_le C_d hCd hmid
  obtain ⟨C_2, hC2, hSF2⟩ := Conjectures.TriangleLogSaving.SF2
  let C_log : ℝ := 80000
  let C_tot : ℝ := 4 * (3 * C_2 + C_m + (48 + 4 * 128 * 12 * C_log + 36 * 4 * C_log) + 6)
  refine ⟨C_tot, (2 : ℝ) ^ (4000 : ℕ), by unfold C_tot C_log; positivity,
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 4 ≤ 4000)), ?_⟩
  intro Z u hZ hu_lo hu_hi
  have hZ1 : 1 ≤ Z := le_trans (one_le_pow₀ (by norm_num)) hZ
  have hZ3 : (3 : ℝ) ≤ Z :=
    le_trans (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)) <|
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 4000)) hZ
  have hZpow : ∀ r : ℝ, 0 ≤ r → (2 : ℝ) ^ ((4000 : ℝ) * r) ≤ Z ^ r := fun r hr => by
    calc (2 : ℝ) ^ ((4000 : ℝ) * r) = ((2 : ℝ) ^ (4000 : ℕ)) ^ r := by
          rw [← Real.rpow_natCast (2 : ℝ) 4000, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Z ^ r := Real.rpow_le_rpow (by positivity) hZ hr
  let A : ℕ := ⌈Real.sqrt (8 * u)⌉₊
  let U : ℕ := ⌊Z ^ (37 / 100 : ℝ)⌋₊
  let M : ℕ := ⌈Real.sqrt (3 * Z)⌉₊
  obtain ⟨hA1, hAU, hmid_le⟩ := hmid_bd Z u hZ hu_lo hu_hi
  clear hZ
  have hZ0 : 0 < Z := by linarith only [hZ1]
  have hu20 : (2 : ℝ) ^ (20 : ℕ) ≤ u := by
    calc (2 : ℝ) ^ (20 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (1 / 200)) := by
          rw [show (4000 : ℝ) * (1 / 200) = (20 : ℕ) by norm_num, Real.rpow_natCast]
      _ ≤ Z ^ (1 / 200 : ℝ) := hZpow _ (by norm_num)
      _ ≤ u := hu_lo
  have hu1 : 1 ≤ u := le_trans (by norm_num) hu20
  have hu0 : 0 < u := by linarith only [hu1]
  have hU_hi : (U : ℝ) ≤ Z ^ (37 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hZ37 : (2 : ℝ) ≤ Z ^ (37 / 100 : ℝ) :=
    le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 1480 ≠ 0)) <|
    by
      calc (2 : ℝ) ^ (1480 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (37 / 100)) := by
            rw [show (4000 : ℝ) * (37 / 100) = (1480 : ℕ) by norm_num, Real.rpow_natCast]
        _ ≤ Z ^ (37 / 100 : ℝ) := hZpow _ (by norm_num)
  have hU_lo : Z ^ (37 / 100 : ℝ) / 2 ≤ (U : ℝ) := by
    linarith only [Nat.lt_floor_add_one (Z ^ (37 / 100 : ℝ)), hZ37]
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith only [hZ37])
  have hM_lo : Real.sqrt (3 * Z) ≤ (M : ℝ) := Nat.le_ceil _
  have hUM : U ≤ M := by
    have h1 : (U : ℝ) ≤ (M : ℝ) := by
      calc (U : ℝ) ≤ Z ^ (37 / 100 : ℝ) := hU_hi
        _ ≤ Z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
        _ = Real.sqrt Z := (Real.sqrt_eq_rpow Z).symm
        _ ≤ Real.sqrt (3 * Z) := Real.sqrt_le_sqrt (by linarith only [hZ0])
        _ ≤ (M : ℝ) := hM_lo
    exact_mod_cast h1
  have hu_Z2 : u ≤ Z / 2 := by
    have hZ59 : (2 : ℝ) ≤ Z ^ (59 / 100 : ℝ) :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2360 ≠ 0)) <|
      by
        calc (2 : ℝ) ^ (2360 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (59 / 100)) := by
              rw [show (4000 : ℝ) * (59 / 100) = (2360 : ℕ) by norm_num, Real.rpow_natCast]
          _ ≤ Z ^ (59 / 100 : ℝ) := hZpow _ (by norm_num)
    have h2u : 2 * u ≤ Z := by
      calc 2 * u ≤ Z ^ (59 / 100 : ℝ) * Z ^ (41 / 100 : ℝ) := mul_le_mul hZ59 hu_hi hu0.le (by positivity)
        _ = Z ^ (1 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
        _ = Z := Real.rpow_one Z
    linarith only [h2u]
  -- Define the 4 pieces on `[Z/2, 2Z]` using `sf3_D_decomp` with `R := (A : ℝ) ^ 2`!
  let R : ℝ := (A : ℝ) ^ 2
  have hR1 : 1 ≤ R := by
    have hA1r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    unfold R; nlinarith only [hA1r]
  have hR_fl : ⌊Real.sqrt R⌋₊ = A := by
    unfold R; rw [Real.sqrt_sq (Nat.cast_nonneg A), Nat.floor_natCast]
  let f1 : ℝ → ℝ := fun x => ∑ r ∈ Finset.Icc 1 A, sf3_mu r * sf3_D u (r ^ 2) x
  let f2 : ℝ → ℝ := fun x => ∑ r ∈ Finset.Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x
  let f3 : ℝ → ℝ := fun x => ∑ r ∈ Finset.Ioc U M,
    sf3_mu r * ((⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))
  let c4 : ℝ := u * (6 / Real.pi ^ 2 - ∑ r ∈ Finset.Icc 1 U, sf3_mu r / (r : ℝ) ^ 2)
  have hpt : ∀ x ∈ Set.Icc (Z / 2) (2 * Z),
      ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 ≤
        4 * (f1 x) ^ 2 + 4 * (f2 x) ^ 2 + 4 * (f3 x) ^ 2 + 4 * c4 ^ 2 := by
    intro x hx
    have hxM : x + u ≤ (M : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_lo 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith only [hsq, hx.2, hu_Z2, hZ0]
    have hd := sf3_D_decomp R x u A U M (by linarith only [hx.1, hZ0]) hu0.le hR_fl.symm hAU hUM hxM
    rw [hR_fl] at hd
    have hmu_eq : ∀ n, sf4Mu n = sf3_mu n := fun _ => rfl
    simp_rw [hmu_eq]
    have heq : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 =
        f1 x + f2 x + f3 x - c4 := by
      unfold f1 f2 f3 c4; linarith only [hd]
    rw [heq]
    nlinarith only [sq_nonneg (f1 x - f2 x), sq_nonneg (f1 x - f3 x), sq_nonneg (f1 x + c4),
      sq_nonneg (f2 x - f3 x), sq_nonneg (f2 x + c4), sq_nonneg (f3 x + c4)]
  -- Integrability of LHS and `f1^2, f2^2, f3^2` on `[Z/2, 2Z]`
  have hD_meas : ∀ p : ℕ, Measurable (sf3_D u p) := fun p => by
    unfold sf3_D
    exact (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
      ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp (measurable_id.div_const _)))).sub measurable_const
  have hf1_int : IntegrableOn (fun x => (f1 x) ^ 2) (Set.Icc (Z / 2) (2 * Z)) := by
    have hm : Measurable f1 := Finset.measurable_sum _ (fun r _ => measurable_const.mul (hD_meas (r ^ 2)))
    refine (integrableOn_const (C := (A : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : |f1 x| ≤ (A : ℝ) := by
      have := sf4_SF2_sum_abs_le R u x
      rw [hR_fl] at this
      refine (le_of_eq ?_).trans this
      congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
      unfold sf4Mu sf3_mu sf3_D; push_cast; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at hsq
  have hf2_int : IntegrableOn (fun x => (f2 x) ^ 2) (Set.Icc (Z / 2) (2 * Z)) := by
    have hm : Measurable f2 := Finset.measurable_sum _ (fun r _ => measurable_const.mul (hD_meas (r ^ 2)))
    refine (integrableOn_const (C := (U : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : |f2 x| ≤ (U : ℝ) := by
      unfold f2
      calc |∑ r ∈ Finset.Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x|
          ≤ ∑ r ∈ Finset.Ioc A U, |sf3_mu r * sf3_D u (r ^ 2) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Ioc A U, |sf3_mu r| * |sf3_D u (r ^ 2) x| := by simp_rw [abs_mul]
        _ ≤ ∑ _r ∈ Finset.Ioc A U, (1 : ℝ) := Finset.sum_le_sum (fun r _ =>
            (mul_le_mul (sf3_mu_abs r) (sf3_D_abs u (r ^ 2) x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
        _ = ((Finset.Ioc A U).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (U : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le U A
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at hsq
  have hf3_int : IntegrableOn (fun x => (f3 x) ^ 2) (Set.Icc (Z / 2) (2 * Z)) := by
    have hm : Measurable f3 := Finset.measurable_sum _ (fun r _ => measurable_const.mul
      (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
          (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
        ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
          (Int.measurable_floor.comp (measurable_id.div_const _)))))
    refine (integrableOn_const (C := ((M : ℝ) * (u + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : |f3 x| ≤ (M : ℝ) * (u + 1) := by
      unfold f3
      calc |∑ r ∈ Finset.Ioc U M,
              sf3_mu r * ((⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))|
          ≤ ∑ r ∈ Finset.Ioc U M,
              |sf3_mu r * ((⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Ioc U M, |sf3_mu r| * |(⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| := by
            simp_rw [abs_mul]
        _ ≤ ∑ _r ∈ Finset.Ioc U M, (u + 1) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hr1 : (1 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
              have h1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
              exact_mod_cast (one_le_pow₀ h1 : 1 ≤ r ^ 2)
            have hD := sf3_D_abs u (r ^ 2) x
            unfold sf3_D at hD
            have hsub : |(⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)| ≤ u + 1 := by
              have hu_div : u / ((r ^ 2 : ℕ) : ℝ) ≤ u := div_le_self hu0.le hr1
              have h1 := abs_le.mp hD
              have hdiv_nn : 0 ≤ u / ((r ^ 2 : ℕ) : ℝ) := div_nonneg hu0.le (by linarith only [hr1])
              exact abs_le.mpr ⟨by linarith only [h1.1, hdiv_nn, hu0], by linarith only [h1.2, hu_div]⟩
            exact (mul_le_mul (sf3_mu_abs r) hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = ((Finset.Ioc U M).card : ℝ) * (u + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (u + 1) := by
            rw [Nat.card_Ioc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M U) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at hsq
  have hlhs_int : IntegrableOn (fun x => ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2)
      (Set.Icc (Z / 2) (2 * Z)) := by
    have hm_lhs : Measurable (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) := by
      have hm1 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x + u⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          (Nat.measurable_floor.comp (measurable_id.add_const u))
      have hm2 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          Nat.measurable_floor
      have heq_fn : (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) =
          fun x => (∑ n ∈ Finset.Ioc 0 ⌊x + u⌋₊, (sf4Mu n) ^ 2) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) -
            6 * u / Real.pi ^ 2 := by
        ext x
        have hfl : ⌊x⌋₊ ≤ ⌊x + u⌋₊ := Nat.floor_mono (by linarith only [hu0])
        have hsum := Finset.sum_Ioc_consecutive (fun n => (sf4Mu n) ^ 2) (Nat.zero_le ⌊x⌋₊) hfl
        linarith only [hsum]
      rw [heq_fn]
      exact (hm1.sub hm2).sub measurable_const
    refine (((hf1_int.const_mul 4).add (hf2_int.const_mul 4)).add
      ((hf3_int.const_mul 4).add (integrableOn_const (C := 4 * c4 ^ 2) (hs := measure_Icc_lt_top.ne)))).mono'
      (hm_lhs.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    linarith only [hpt x hx]
  -- Bound the 4 integrals:
  -- (1) `f1`: via `SF2`
  have hI1 : (∫ x in Set.Icc (Z / 2) (2 * Z), (f1 x) ^ 2) ≤ 3 * C_2 * Z * Real.sqrt u := by
    have hsf := (hSF2 R R u (Z / 2) ((3 / 2 : ℝ) * Z) hR1 le_rfl hu1 (by positivity)).1
    have hR2_Z : R ^ 2 ≤ Z := by
      have hA_hi : (A : ℝ) ≤ 6 * Real.sqrt u := by
        have h1 : (A : ℝ) < Real.sqrt (8 * u) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        have h2 : Real.sqrt (8 * u) = Real.sqrt 8 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
        have h8 : Real.sqrt 8 ≤ 3 := by
          calc Real.sqrt 8 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsu : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
        nlinarith only [h1, h2, h8, hsu, Real.sqrt_nonneg u]
      have hZ18 : (1296 : ℝ) ≤ Z ^ (18 / 100 : ℝ) :=
        le_trans (by norm_num : (1296 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ)) <|
        le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 11 ≤ 720)) <|
        by
          calc (2 : ℝ) ^ (720 : ℕ) = (2 : ℝ) ^ ((4000 : ℝ) * (18 / 100)) := by
                rw [show (4000 : ℝ) * (18 / 100) = (720 : ℕ) by norm_num, Real.rpow_natCast]
            _ ≤ Z ^ (18 / 100 : ℝ) := hZpow _ (by norm_num)
      calc R ^ 2 = (A : ℝ) ^ 4 := by unfold R; ring
        _ ≤ (6 * Real.sqrt u) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA_hi 4
        _ = 1296 * u ^ 2 := by
            rw [mul_pow, show (Real.sqrt u) ^ 4 = ((Real.sqrt u) ^ 2) ^ 2 by ring, Real.sq_sqrt hu0.le]; norm_num
        _ ≤ Z ^ (18 / 100 : ℝ) * (Z ^ (41 / 100 : ℝ)) ^ 2 :=
            mul_le_mul hZ18 (pow_le_pow_left₀ hu0.le hu_hi 2) (sq_nonneg _) (by positivity)
        _ = Z ^ (1 : ℝ) := by
            rw [← Real.rpow_natCast (Z ^ (41 / 100 : ℝ)) 2, ← Real.rpow_mul hZ0.le, ← Real.rpow_add hZ0]; norm_num
        _ = Z := Real.rpow_one Z
    have heq : (∫ x in Set.Icc (Z / 2) (2 * Z), (f1 x) ^ 2) =
        ∫ y in Set.Icc (Z / 2) (Z / 2 + (3 / 2 : ℝ) * Z),
          (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, (ArithmeticFunction.moebius r : ℝ) *
            ((⌊(y + u) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊y / (r : ℝ) ^ 2⌋ : ℝ) - u / (r : ℝ) ^ 2)) ^ 2 := by
      rw [show Z / 2 + (3 / 2 : ℝ) * Z = 2 * Z by ring, hR_fl]
      congr 1; ext y; congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      unfold sf3_mu sf3_D; push_cast; ring
    rw [heq]
    calc _ ≤ C_2 * ((3 / 2 : ℝ) * Z + R ^ 2) * Real.sqrt u := hsf
      _ ≤ 3 * C_2 * Z * Real.sqrt u := by
          have hnn : 0 ≤ C_2 * Real.sqrt u := by positivity
          nlinarith only [hR2_Z, hnn, hZ0]
  -- (3) `f3`: via `sf3_tail_L2`
  have hI3 : (∫ x in Set.Icc (Z / 2) (2 * Z), (f3 x) ^ 2) ≤
      (48 + 4 * 128 * 12 * C_log + 36 * 4 * C_log) * Z * Real.sqrt u := by
    have htail := sf3_tail_L2 Z u U M (by linarith only [hZ3]) hu1 hu_Z2 hU1 hUM
    have hlogM : (Nat.log 2 M : ℝ) + 1 ≤ C_log * Z ^ (1 / 20000 : ℝ) := by
      have h3Z : 1 ≤ Real.sqrt (3 * Z) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hZ1])
      have h3Z_Z : Real.sqrt (3 * Z) ≤ Z := by
        have hsq : 3 * Z ≤ Z ^ 2 := by nlinarith only [hZ3, hZ0]
        calc Real.sqrt (3 * Z) ≤ Real.sqrt (Z ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Z := Real.sqrt_sq hZ0.le
      calc (Nat.log 2 M : ℝ) + 1 ≤ 80000 * (Real.sqrt (3 * Z)) ^ (1 / 20000 : ℝ) := sf4_log2_ceil_le h3Z
        _ ≤ C_log * Z ^ (1 / 20000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) h3Z_Z (by norm_num)) (by norm_num)
    have hU2_lo : Z ^ (74 / 100 : ℝ) / 4 ≤ (U : ℝ) ^ 2 := by
      calc Z ^ (74 / 100 : ℝ) / 4 = (Z ^ (37 / 100 : ℝ) / 2) ^ (2 : ℕ) := by
            rw [div_pow, ← Real.rpow_natCast (Z ^ (37 / 100 : ℝ)) 2, ← Real.rpow_mul hZ0.le]; norm_num
        _ ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hU_lo 2
    have h3Z_U2 : 3 * Z / (U : ℝ) ^ 2 ≤ 12 * Z ^ (26 / 100 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc 3 * Z = 12 * Z ^ (26 / 100 : ℝ) * (Z ^ (74 / 100 : ℝ) / 4) := by
            have hmul : Z ^ (26 / 100 : ℝ) * Z ^ (74 / 100 : ℝ) = Z := by
              rw [← Real.rpow_add hZ0]; norm_num
            linarith only [hmul, show 12 * Z ^ (26 / 100 : ℝ) * (Z ^ (74 / 100 : ℝ) / 4) =
              3 * (Z ^ (26 / 100 : ℝ) * Z ^ (74 / 100 : ℝ)) by ring]
        _ ≤ 12 * Z ^ (26 / 100 : ℝ) * (U : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hU2_lo (by positivity)
    -- Term t1: `24 * Z * u / U ≤ 48 * Z * √u`
    have ht1 : 24 * Z * u / (U : ℝ) ≤ 48 * Z * Real.sqrt u := by
      have hsu_Z : Real.sqrt u ≤ Z ^ (37 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc u ^ (1 / 2 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
          _ = Z ^ (41 / 200 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
          _ ≤ Z ^ (37 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      calc 24 * Z * u = 48 * Z * Real.sqrt u * (Real.sqrt u / 2) := by
            rw [show 48 * Z * Real.sqrt u * (Real.sqrt u / 2) = 24 * Z * (Real.sqrt u * Real.sqrt u) by ring,
              Real.mul_self_sqrt hu0.le]
        _ ≤ 48 * Z * Real.sqrt u * (Z ^ (37 / 100 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsu_Z]) (by positivity)
        _ ≤ 48 * Z * Real.sqrt u * (U : ℝ) := mul_le_mul_of_nonneg_left hU_lo (by positivity)
    -- Term t2: `u * (log M + 1) * (128 * u * (3 Z / U^2)) ≤ 4 * 128 * 12 * C_log * Z * √u`
    have ht2 : u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Z / (U : ℝ) ^ 2)) ≤
        4 * 128 * 12 * C_log * Z * Real.sqrt u := by
      have hu32 : u * Real.sqrt u ≤ Z ^ (123 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show u * u ^ (1 / 2 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hu0, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        calc u ^ (3 / 2 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
          _ = Z ^ (123 / 200 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
      have hZpow_le : Z ^ (1 / 20000 : ℝ) * Z ^ (123 / 200 : ℝ) * Z ^ (26 / 100 : ℝ) ≤ Z := by
        rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (1 / 20000 : ℝ) + 123 / 200 + 26 / 100 ≤ 1)
      have hu2_eq : u * u = (u * Real.sqrt u) * Real.sqrt u := by
        rw [mul_assoc, Real.mul_self_sqrt hu0.le]
      calc u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Z / (U : ℝ) ^ 2))
          ≤ u * (C_log * Z ^ (1 / 20000 : ℝ)) * (128 * u * (12 * Z ^ (26 / 100 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlogM hu0.le)
              (mul_le_mul_of_nonneg_left h3Z_U2 (by positivity)) (by positivity) (by positivity)
        _ = 128 * 12 * C_log * (Z ^ (1 / 20000 : ℝ) * (u * Real.sqrt u) * Z ^ (26 / 100 : ℝ)) * Real.sqrt u := by
            have h1 : u * (C_log * Z ^ (1 / 20000 : ℝ)) * (128 * u * (12 * Z ^ (26 / 100 : ℝ))) =
                128 * 12 * C_log * (Z ^ (1 / 20000 : ℝ) * (u * u) * Z ^ (26 / 100 : ℝ)) := by ring
            rw [h1, hu2_eq]; ring
        _ ≤ 128 * 12 * C_log * (Z ^ (1 / 20000 : ℝ) * Z ^ (123 / 200 : ℝ) * Z ^ (26 / 100 : ℝ)) * Real.sqrt u := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by unfold C_log; positivity)) (Real.sqrt_nonneg u)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu32 (by positivity)) (by positivity)
        _ ≤ 128 * 12 * C_log * Z * Real.sqrt u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow_le (by unfold C_log; positivity)) (Real.sqrt_nonneg u)
        _ ≤ 4 * 128 * 12 * C_log * Z * Real.sqrt u := by
            have hnn : 0 ≤ 128 * 12 * C_log * Z * Real.sqrt u := by unfold C_log; positivity
            linarith only [hnn]
    -- Term t3: `u * (log M + 1) * ((3 Z / U^2)^2 * √u) ≤ 36 * 4 * C_log * Z * √u`
    have ht3 : u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Z / (U : ℝ) ^ 2) ^ 2 * Real.sqrt u) ≤
        36 * 4 * C_log * Z * Real.sqrt u := by
      have hZpow_le : Z ^ (41 / 100 : ℝ) * Z ^ (1 / 20000 : ℝ) * (Z ^ (26 / 100 : ℝ)) ^ 2 ≤ Z := by
        rw [← Real.rpow_natCast (Z ^ (26 / 100 : ℝ)) 2, ← Real.rpow_mul hZ0.le, ← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1
          (by norm_num : (41 / 100 : ℝ) + 1 / 20000 + 26 / 100 * (2 : ℕ) ≤ 1)
      have hsq : (3 * Z / (U : ℝ) ^ 2) ^ 2 ≤ 144 * (Z ^ (26 / 100 : ℝ)) ^ 2 := by
        calc (3 * Z / (U : ℝ) ^ 2) ^ 2 ≤ (12 * Z ^ (26 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3Z_U2 2
          _ = 144 * (Z ^ (26 / 100 : ℝ)) ^ 2 := by ring
      calc u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Z / (U : ℝ) ^ 2) ^ 2 * Real.sqrt u)
          ≤ Z ^ (41 / 100 : ℝ) * (C_log * Z ^ (1 / 20000 : ℝ)) * (144 * (Z ^ (26 / 100 : ℝ)) ^ 2 * Real.sqrt u) :=
            mul_le_mul (mul_le_mul hu_hi hlogM (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg u)) (by positivity) (by positivity)
        _ = 144 * C_log * (Z ^ (41 / 100 : ℝ) * Z ^ (1 / 20000 : ℝ) * (Z ^ (26 / 100 : ℝ)) ^ 2) * Real.sqrt u := by ring
        _ ≤ 144 * C_log * Z * Real.sqrt u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZpow_le (by unfold C_log; positivity)) (Real.sqrt_nonneg u)
        _ = 36 * 4 * C_log * Z * Real.sqrt u := by ring
    linarith only [htail, ht1, ht2, ht3,
      show u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Z / (U : ℝ) ^ 2) + (3 * Z / (U : ℝ) ^ 2) ^ 2 * Real.sqrt u) =
        u * ((Nat.log 2 M : ℝ) + 1) * (128 * u * (3 * Z / (U : ℝ) ^ 2)) +
        u * ((Nat.log 2 M : ℝ) + 1) * ((3 * Z / (U : ℝ) ^ 2) ^ 2 * Real.sqrt u) by ring]
  -- (4) `c4`: via `sf3_zeta_two_tail`
  have hI4 : (∫ _x in Set.Icc (Z / 2) (2 * Z), c4 ^ 2) ≤ 6 * Z * Real.sqrt u := by
    have hvol : (MeasureTheory.volume (Set.Icc (Z / 2) (2 * Z))).toReal = (3 / 2 : ℝ) * Z := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hZ0])]; ring
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
    have hc4_abs : |c4| ≤ u / (U : ℝ) := by
      unfold c4
      rw [abs_mul, abs_of_pos hu0]
      exact (mul_le_mul_of_nonneg_left (sf3_zeta_two_tail hU1) hu0.le).trans_eq (by ring)
    have hc4_sq : c4 ^ 2 ≤ 4 * Real.sqrt u := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hc4_abs 2
      rw [sq_abs, div_pow] at hsq
      have hU2_lo : Z ^ (74 / 100 : ℝ) / 4 ≤ (U : ℝ) ^ 2 := by
        calc Z ^ (74 / 100 : ℝ) / 4 = (Z ^ (37 / 100 : ℝ) / 2) ^ (2 : ℕ) := by
              rw [div_pow, ← Real.rpow_natCast (Z ^ (37 / 100 : ℝ)) 2, ← Real.rpow_mul hZ0.le]; norm_num
          _ ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hU_lo 2
      have hu32 : u * Real.sqrt u ≤ Z ^ (74 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow, show u * u ^ (1 / 2 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hu0, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        calc u ^ (3 / 2 : ℝ) ≤ (Z ^ (41 / 100 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hu0.le hu_hi (by norm_num)
          _ = Z ^ (123 / 200 : ℝ) := by rw [← Real.rpow_mul hZ0.le]; norm_num
          _ ≤ Z ^ (74 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      refine hsq.trans ((div_le_iff₀ (by positivity)).mpr ?_)
      calc u ^ 2 = (u * Real.sqrt u) * Real.sqrt u := by rw [mul_assoc, Real.mul_self_sqrt hu0.le]; ring
        _ ≤ Z ^ (74 / 100 : ℝ) * Real.sqrt u := mul_le_mul_of_nonneg_right hu32 (Real.sqrt_nonneg u)
        _ = 4 * Real.sqrt u * (Z ^ (74 / 100 : ℝ) / 4) := by ring
        _ ≤ 4 * Real.sqrt u * (U : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hU2_lo (by positivity)
    calc (3 / 2 : ℝ) * Z * c4 ^ 2 ≤ (3 / 2 : ℝ) * Z * (4 * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hc4_sq (by positivity)
      _ = 6 * Z * Real.sqrt u := by ring
  -- Combine all 4 integrals!
  have h12_int : IntegrableOn (fun x => 4 * (f1 x) ^ 2 + 4 * (f2 x) ^ 2) (Set.Icc (Z / 2) (2 * Z)) :=
    (hf1_int.const_mul 4).add (hf2_int.const_mul 4)
  have h123_int : IntegrableOn (fun x => 4 * (f1 x) ^ 2 + 4 * (f2 x) ^ 2 + 4 * (f3 x) ^ 2) (Set.Icc (Z / 2) (2 * Z)) :=
    h12_int.add (hf3_int.const_mul 4)
  have hrhs_int : IntegrableOn (fun x => 4 * (f1 x) ^ 2 + 4 * (f2 x) ^ 2 + 4 * (f3 x) ^ 2 + 4 * c4 ^ 2)
      (Set.Icc (Z / 2) (2 * Z)) :=
    h123_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hI2 : (∫ x in Set.Icc (Z / 2) (2 * Z), (f2 x) ^ 2) ≤ C_m * Z * Real.sqrt u := hmid_le
  calc (∫ x in Set.Icc (Z / 2) (2 * Z),
          ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2)
      ≤ ∫ x in Set.Icc (Z / 2) (2 * Z),
          (4 * (f1 x) ^ 2 + 4 * (f2 x) ^ 2 + 4 * (f3 x) ^ 2 + 4 * c4 ^ 2) :=
        MeasureTheory.setIntegral_mono_on hlhs_int hrhs_int measurableSet_Icc hpt
    _ = 4 * (∫ x in Set.Icc (Z / 2) (2 * Z), (f1 x) ^ 2) +
        4 * (∫ x in Set.Icc (Z / 2) (2 * Z), (f2 x) ^ 2) +
        4 * (∫ x in Set.Icc (Z / 2) (2 * Z), (f3 x) ^ 2) +
        4 * (∫ _x in Set.Icc (Z / 2) (2 * Z), c4 ^ 2) := by
        rw [MeasureTheory.integral_add h123_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          MeasureTheory.integral_add h12_int (hf3_int.const_mul 4),
          MeasureTheory.integral_add (hf1_int.const_mul 4) (hf2_int.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ C_tot * Z * Real.sqrt u := by
        unfold C_tot
        linarith only [hI1, hI2, hI3, hI4]

/-- Unified squarefree variance for ALL `0 ≤ u ≤ Z^(41/100)` (no lower bound on `u`). -/
lemma sf4_sqfree_var_all_u :
    ∃ C Z₀ : ℝ, 0 < C ∧ 10 ≤ Z₀ ∧ ∀ Z u : ℝ, Z₀ ≤ Z → 0 ≤ u → u ≤ Z ^ (41 / 100 : ℝ) →
      ∫ x in Set.Icc (Z / 2) (2 * Z),
        ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 ≤
        C * Z * (Real.sqrt u + Z ^ (1 / 100 : ℝ)) := by
  obtain ⟨C1, Z₀, hC1, hZ₀, hmid⟩ := sf4_sqfree_var_mid_u
  refine ⟨max C1 15, Z₀, lt_of_lt_of_le hC1 (le_max_left _ _), hZ₀, ?_⟩
  intro Z u hZ hu0 hu_hi
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  by_cases hu_lo : Z ^ (1 / 200 : ℝ) ≤ u
  · have h1 := hmid Z u hZ hu_lo hu_hi
    have hle : C1 ≤ max C1 15 := le_max_left _ _
    have hnn : 0 ≤ Z * Real.sqrt u := by positivity
    have hnn2 : 0 ≤ max C1 15 * Z * Z ^ (1 / 100 : ℝ) := by positivity
    nlinarith
  · push Not at hu_lo
    -- Trivial pointwise bound: `|Q(x+u) - Q(x) - 6u/π^2| ≤ 2 * (u + 1) ≤ 3 * Z^(1/200)`!
    have hZ200 : (1 : ℝ) ≤ Z ^ (1 / 200 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
    have hpt : ∀ x ∈ Set.Icc (Z / 2) (2 * Z),
        ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 ≤
          9 * Z ^ (1 / 100 : ℝ) := by
      intro x hx
      have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊).card : ℝ) ≤ u + 1 := by
        rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
        linarith [Nat.floor_le (by linarith [hx.1] : 0 ≤ x + u), Nat.lt_floor_add_one x]
      have hQ_nn : 0 ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hQ_le : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2 ≤ u + 1 := by
        calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2
            ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum (fun n _ => by
                have := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
                rwa [sq_abs, one_pow] at this)
          _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ u + 1 := hcard
      have h6pi : 6 * u / Real.pi ^ 2 ≤ u := by
        have hpi2 : 6 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
        nlinarith
      have habs : |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2| ≤ 3 * Z ^ (1 / 200 : ℝ) := by
        rw [abs_le]
        constructor
        · linarith [show 0 ≤ 6 * u / Real.pi ^ 2 by positivity]
        · linarith [show 0 ≤ 6 * u / Real.pi ^ 2 by positivity]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (Z ^ (1 / 200 : ℝ)) 2, ← Real.rpow_mul hZ0.le] at hsq
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num,
        show (1 / 200 : ℝ) * (2 : ℕ) = 1 / 100 by norm_num] using hsq
    have hlhs_int : IntegrableOn (fun x => ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2)
        (Set.Icc (Z / 2) (2 * Z)) := by
      have hm1 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x + u⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          (Nat.measurable_floor.comp (measurable_id.add_const u))
      have hm2 : Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) :=
        (measurable_from_top : Measurable (fun k : ℕ => ∑ n ∈ Finset.Ioc 0 k, (sf4Mu n) ^ 2)).comp
          Nat.measurable_floor
      have heq_fn : (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) =
          fun x => (∑ n ∈ Finset.Ioc 0 ⌊x + u⌋₊, (sf4Mu n) ^ 2) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (sf4Mu n) ^ 2) -
            6 * u / Real.pi ^ 2 := by
        ext x
        have hfl : ⌊x⌋₊ ≤ ⌊x + u⌋₊ := Nat.floor_mono (by linarith only [hu0])
        have hsum := Finset.sum_Ioc_consecutive (fun n => (sf4Mu n) ^ 2) (Nat.zero_le ⌊x⌋₊) hfl
        linarith only [hsum]
      have hm_lhs : Measurable (fun x : ℝ => (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) := by
        rw [heq_fn]
        exact (hm1.sub hm2).sub measurable_const
      refine (integrableOn_const (C := 9 * Z ^ (1 / 100 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (hm_lhs.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x hx
    have hvol : (MeasureTheory.volume (Set.Icc (Z / 2) (2 * Z))).toReal = (3 / 2 : ℝ) * Z := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    calc (∫ x in Set.Icc (Z / 2) (2 * Z),
            ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2)
        ≤ ∫ _x in Set.Icc (Z / 2) (2 * Z), 9 * Z ^ (1 / 100 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hlhs_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hpt
      _ = (3 / 2 : ℝ) * Z * (9 * Z ^ (1 / 100 : ℝ)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ ≤ max C1 15 * Z * (Real.sqrt u + Z ^ (1 / 100 : ℝ)) := by
          have h15 : (15 : ℝ) ≤ max C1 15 := le_max_right _ _
          have hnn : 0 ≤ Z * Z ^ (1 / 100 : ℝ) := by positivity
          have hnn2 : 0 ≤ max C1 15 * Z * Real.sqrt u := by positivity
          nlinarith

/-- Shared step-decomposition lemma: for `u₀ * |w| ≤ X₀ / 6`, splits `A(x - u₀ w) - A(x)` into
    `k = ⌊u₀ |w| / v_step⌋₊` equal shifts of length `v_step` plus one remainder `r ∈ [0, v_step]`. -/
lemma sf4_centerSum_step_decomp {b : ℕ → ℝ} {α B X₀ u₀ v_step w : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, |b n| ≤ B) (hα : |α| ≤ B)
    (hX₀ : 0 < X₀) (hu₀ : 0 < u₀) (hv : 0 < v_step) (hw : u₀ * |w| ≤ X₀ / 6) :
    let k : ℕ := ⌊u₀ * |w| / v_step⌋₊
    let r : ℝ := u₀ * |w| - (k : ℝ) * v_step
    0 ≤ r ∧ r ≤ v_step ∧
    (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
      if x - u₀ * w < 0 then 0 else (sf4CenterSum b α (x - u₀ * w) - sf4CenterSum b α x) ^ 2) ≤
      2 * (k : ℝ) ^ 2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum b α (t + v_step) - sf4CenterSum b α t) ^ 2) +
      2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀),
        (sf4CenterSum b α (t + r) - sf4CenterSum b α t) ^ 2) := by
  intro k r
  have hr0 : 0 ≤ r := by
    unfold r k
    have := (Nat.floor_le (by positivity : 0 ≤ u₀ * |w| / v_step))
    have := (le_div_iff₀ hv).mp this
    linarith
  have hr_le : r ≤ v_step := by
    unfold r k
    have h1 : u₀ * |w| / v_step < (⌊u₀ * |w| / v_step⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hv).mp h1
    linarith
  refine ⟨hr0, hr_le, ?_⟩
  let A : ℝ → ℝ := sf4CenterSum b α
  let s : ℝ := u₀ * |w|
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs_eq : s = (k : ℝ) * v_step + r := by unfold s r; ring
  -- Helper: integrability of `t ↦ (A (t + shift) - A t)^2` on any compact `[a, c]` with `0 ≤ a`, `0 ≤ shift`
  have hint_shift : ∀ a c shift : ℝ, 0 ≤ a → a ≤ c → 0 ≤ shift →
      IntegrableOn (fun t => (A (t + shift) - A t) ^ 2) (Set.Icc a c) := by
    intro a c shift ha _ hsh
    have hm : Measurable (fun t => (A (t + shift) - A t) ^ 2) :=
      (((sf4CenterSum_measurable b α).comp (measurable_id.add_const shift)).sub
        (sf4CenterSum_measurable b α)).pow_const 2
    refine (integrableOn_const (C := (2 * B * (shift + 1)) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsub := sf4CenterSum_sub_abs_le hB hb hα (s := t) (t := t + shift) (by linarith [ht.1]) (by linarith [ht.1])
    have hdiff : |(t + shift) - t| = shift := by rw [add_sub_cancel_left, abs_of_nonneg hsh]
    rw [hdiff] at hsub
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rwa [sq_abs] at hsq
  -- Step 1: reduce LHS to `∫ z in [X₀/2, X₀], (A (z + s) - A z)^2` for BOTH signs of `w`!
  have hstep1 : (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
      if x - u₀ * w < 0 then 0 else (A (x - u₀ * w) - A x) ^ 2) ≤
      ∫ z in Set.Icc (X₀ / 2) X₀, (A (z + s) - A z) ^ 2 := by
    have hno_neg : ∀ x ∈ Set.Icc ((2 / 3 : ℝ) * X₀) X₀, ¬ (x - u₀ * w < 0) := by
      intro x hx
      have h1 : u₀ * w ≤ u₀ * |w| := mul_le_mul_of_nonneg_left (le_abs_self w) hu₀.le
      linarith [hx.1]
    have hcongr : (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
        if x - u₀ * w < 0 then 0 else (A (x - u₀ * w) - A x) ^ 2) =
        ∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀, (A (x - u₀ * w) - A x) ^ 2 :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ite_eq_right (hno_neg x hx))
    rw [hcongr]
    by_cases hw0 : w ≤ 0
    · have hsub : ∀ x : ℝ, x - u₀ * w = x + s := fun x => by
        unfold s; rw [abs_of_nonpos hw0]; ring
      simp_rw [hsub]
      exact MeasureTheory.setIntegral_mono_set (hint_shift (X₀ / 2) X₀ s (by linarith) (by linarith) hs0)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith) le_rfl))
    · push Not at hw0
      have hs_w : s = u₀ * w := by unfold s; rw [abs_of_pos hw0]
      have hswap : ∀ x : ℝ, (A (x - u₀ * w) - A x) ^ 2 = (A ((x - s) + s) - A (x - s)) ^ 2 := fun x => by
        rw [hs_w, sub_add_cancel]; ring
      simp_rw [hswap]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_right (fun z => (A (z + s) - A z) ^ 2) s,
        intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set (hint_shift (X₀ / 2) X₀ s (by linarith) (by linarith) hs0)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith) (by linarith)))
  -- Step 2: pointwise telescoping + Cauchy-Schwarz on `z ∈ [X₀/2, X₀]`!
  have hpt : ∀ z : ℝ, (A (z + s) - A z) ^ 2 ≤
      2 * (k : ℝ) * (∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) +
      2 * (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2 := by
    intro z
    have htele : A (z + (k : ℝ) * v_step) - A z =
        ∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) := by
      have := Finset.sum_range_sub (fun j : ℕ => A (z + (j : ℝ) * v_step)) k
      simpa only [Nat.cast_zero, zero_mul, add_zero] using this.symm
    have hsplit : A (z + s) - A z =
        (A (z + (k : ℝ) * v_step) - A z) + (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) := by
      rw [hs_eq, ← add_assoc]; ring
    have hcs : (∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step))) ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ))
        (fun j => A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step))
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h1
    rw [hsplit]
    have h2 : ((A (z + (k : ℝ) * v_step) - A z) +
        (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step))) ^ 2 ≤
        2 * (A (z + (k : ℝ) * v_step) - A z) ^ 2 +
        2 * (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2 := by
      nlinarith only [sq_nonneg ((A (z + (k : ℝ) * v_step) - A z) -
        (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)))]
    rw [htele] at h2 ⊢
    linarith only [h2, mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)]
  -- Step 3: integrate each shifted piece over `[X₀/2, X₀]` and shift into `[X₀/2, (3/2) X₀]`!
  have hshift_j : ∀ j ∈ Finset.range k,
      IntegrableOn (fun z => (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2)
        (Set.Icc (X₀ / 2) X₀) ∧
      (∫ z in Set.Icc (X₀ / 2) X₀, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) ≤
        ∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + v_step) - A t) ^ 2 := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hkv_le : (j : ℝ) * v_step ≤ X₀ / 6 := by
      have h1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_lt.le
      nlinarith [hs_eq]
    have hrew : (fun z => (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) =
        fun z => (A ((z + (j : ℝ) * v_step) + v_step) - A (z + (j : ℝ) * v_step)) ^ 2 := by
      ext z; push_cast; ring_nf
    rw [hrew]
    have hI_big := hint_shift (X₀ / 2) ((3 / 2 : ℝ) * X₀) v_step (by linarith) (by linarith) hv.le
    have hsub : Set.Icc (X₀ / 2 + (j : ℝ) * v_step) (X₀ + (j : ℝ) * v_step) ⊆ Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀) :=
      Set.Icc_subset_Icc (by linarith [show 0 ≤ (j : ℝ) * v_step by positivity]) (by linarith)
    have hI_sub : IntervalIntegrable (fun t => (A (t + v_step) - A t) ^ 2) volume
        (X₀ / 2 + (j : ℝ) * v_step) (X₀ + (j : ℝ) * v_step) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hI_big.mono_set hsub)
    have hcomp : IntegrableOn (fun z => (A ((z + (j : ℝ) * v_step) + v_step) - A (z + (j : ℝ) * v_step)) ^ 2)
        (Set.Icc (X₀ / 2) X₀) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (by simpa only [add_sub_cancel_right] using hI_sub.comp_add_right ((j : ℝ) * v_step))
    refine ⟨hcomp, ?_⟩
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun t => (A (t + v_step) - A t) ^ 2) ((j : ℝ) * v_step),
      intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set hI_big
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
  have hshift_r :
      IntegrableOn (fun z => (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2)
        (Set.Icc (X₀ / 2) X₀) ∧
      (∫ z in Set.Icc (X₀ / 2) X₀, (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2) ≤
        ∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + r) - A t) ^ 2 := by
    have hkv_le : (k : ℝ) * v_step ≤ X₀ / 6 := by linarith [hs_eq]
    have hI_big := hint_shift (X₀ / 2) ((3 / 2 : ℝ) * X₀) r (by linarith) (by linarith) hr0
    have hsub : Set.Icc (X₀ / 2 + (k : ℝ) * v_step) (X₀ + (k : ℝ) * v_step) ⊆ Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀) :=
      Set.Icc_subset_Icc (by linarith [show 0 ≤ (k : ℝ) * v_step by positivity]) (by linarith)
    have hI_sub : IntervalIntegrable (fun t => (A (t + r) - A t) ^ 2) volume
        (X₀ / 2 + (k : ℝ) * v_step) (X₀ + (k : ℝ) * v_step) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hI_big.mono_set hsub)
    have hcomp : IntegrableOn (fun z => (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2)
        (Set.Icc (X₀ / 2) X₀) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp
        (by simpa only [add_sub_cancel_right] using hI_sub.comp_add_right ((k : ℝ) * v_step))
    refine ⟨hcomp, ?_⟩
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun t => (A (t + r) - A t) ^ 2) ((k : ℝ) * v_step),
      intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set hI_big
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
  have hsum_int : IntegrableOn (fun z => ∑ j ∈ Finset.range k,
      (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) (Set.Icc (X₀ / 2) X₀) :=
    MeasureTheory.integrable_finsetSum (Finset.range k) (fun j hj => (hshift_j j hj).1)
  have hsum_rhs_int : IntegrableOn (fun z =>
      2 * (k : ℝ) * (∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) +
      2 * (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2) (Set.Icc (X₀ / 2) X₀) :=
    (hsum_int.const_mul _).add (hshift_r.1.const_mul 2)
  calc (∫ x in Set.Icc ((2 / 3 : ℝ) * X₀) X₀,
          if x - u₀ * w < 0 then 0 else (A (x - u₀ * w) - A x) ^ 2)
      ≤ ∫ z in Set.Icc (X₀ / 2) X₀, (A (z + s) - A z) ^ 2 := hstep1
    _ ≤ ∫ z in Set.Icc (X₀ / 2) X₀,
          (2 * (k : ℝ) * (∑ j ∈ Finset.range k, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) +
           2 * (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2) :=
        MeasureTheory.setIntegral_mono_on (hint_shift (X₀ / 2) X₀ s (by linarith) (by linarith) hs0)
          hsum_rhs_int measurableSet_Icc (fun z _ => hpt z)
    _ = 2 * (k : ℝ) * (∑ j ∈ Finset.range k,
          ∫ z in Set.Icc (X₀ / 2) X₀, (A (z + ((j + 1 : ℕ) : ℝ) * v_step) - A (z + (j : ℝ) * v_step)) ^ 2) +
        2 * (∫ z in Set.Icc (X₀ / 2) X₀, (A (z + (k : ℝ) * v_step + r) - A (z + (k : ℝ) * v_step)) ^ 2) := by
        rw [MeasureTheory.integral_add (hsum_int.const_mul _) (hshift_r.1.const_mul 2),
          integral_const_mul, integral_const_mul,
          MeasureTheory.integral_finsetSum (Finset.range k) (fun j hj => (hshift_j j hj).1)]
    _ ≤ 2 * (k : ℝ) * (∑ _j ∈ Finset.range k,
          ∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + v_step) - A t) ^ 2) +
        2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + r) - A t) ^ 2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => (hshift_j j hj).2)) (by positivity))
          (mul_le_mul_of_nonneg_left hshift_r.2 (by norm_num))
    _ = 2 * (k : ℝ) ^ 2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + v_step) - A t) ^ 2) +
        2 * (∫ t in Set.Icc (X₀ / 2) ((3 / 2 : ℝ) * X₀), (A (t + r) - A t) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end
end Conjectures.TriangleLogSaving.SF4V2
