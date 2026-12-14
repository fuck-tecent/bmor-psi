import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.PositiveTable
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ConstantValues

section

noncomputable section

open Set MeasureTheory AquilaSpline

namespace WideSpline29

private theorem recip_convex_integral {j : ℕ} (hj : 0 < j) :
    (∫ u in (0:ℝ)..1, 1 / ((j:ℝ) + u)) ≤ (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 := by
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / ((j:ℝ) + u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by change (j:ℝ) + u ≠ 0; linarith [hu.1, hj'])).continuousWithinAt
  have hlin : ContinuousOn (fun u : ℝ ↦ (1 - u) * (1 / (j:ℝ)) + u * (1 / ((j:ℝ) + 1))) (uIcc 0 1) := by
    fun_prop
  have hpt : ∀ u ∈ Icc (0:ℝ) 1, 1 / ((j:ℝ) + u) ≤ (1 - u) * (1 / (j:ℝ)) + u * (1 / ((j:ℝ) + 1)) := by
    intro u hu
    have h1 : 0 < (j:ℝ) + u := by linarith [hu.1, hj']
    have h2 : 0 < (j:ℝ) + 1 := by linarith
    have hmul : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    have hdiff : ((1 - u) * (1 / (j:ℝ)) + u * (1 / ((j:ℝ) + 1))) - 1 / ((j:ℝ) + u) =
        u * (1 - u) / ((j:ℝ) * ((j:ℝ) + 1) * ((j:ℝ) + u)) := by
      field_simp [hj'.ne', h1.ne', h2.ne']
      ring
    have hpos : 0 ≤ u * (1 - u) / ((j:ℝ) * ((j:ℝ) + 1) * ((j:ℝ) + u)) :=
      div_nonneg hmul (by positivity)
    linarith
  have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    hcont.intervalIntegrable hlin.intervalIntegrable hpt
  have heval : (∫ u in (0:ℝ)..1, ((1 - u) * (1 / (j:ℝ)) + u * (1 / ((j:ℝ) + 1)))) =
      (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 := by
    have ha : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * (1 / (j:ℝ))) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) * (1 / (j:ℝ))).intervalIntegrable 0 1
    have hb : IntervalIntegrable (fun u : ℝ ↦ u * (1 / ((j:ℝ) + 1))) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ u * (1 / ((j:ℝ) + 1))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    have h1 : (∫ u in (0:ℝ)..1, (1 - u)) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1:ℝ)) (g := fun u : ℝ ↦ u)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
      simp [integral_id]
      norm_num
    have h2 : (∫ u in (0:ℝ)..1, u) = 1 / 2 := by
      simp [integral_id]
    rw [h1, h2]
    ring
  linarith

private theorem cumulative_step_second_order {a : ℝ} (ha : 0 ≤ a) {H j : ℕ} (hH : 0 < H) (hj : H ≤ j) :
    positiveSample a H (j + 1) - positiveSample a H j ≤
      a * positiveSample a H (j - H) * (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 +
      (if 2 * H ≤ j then a ^ 2 * positiveSample a H (j + 1 - 2 * H) / (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) else 0) := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hjpos : 0 < j := hH.trans_le hj
  have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hjpos
  have ha1 : 1 ≤ gridPt H j := (le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hj)
  have hcont_c : Continuous (cumulative a) := cumulative_continuous a
  have hmono : Monotone (cumulative a) := cumulative_monotone ha
  have hderiv : ∀ t ∈ Ioo (gridPt H j) (gridPt H (j + 1)),
      HasDerivAt (cumulative a) (a * cumulative a (t - 1) / t) t :=
    fun t ht ↦ cumulative_deriv a (ha1.trans_lt ht.1)
  have hcont_d : ContinuousOn (fun t ↦ a * cumulative a (t - 1) / t) (Icc (gridPt H j) (gridPt H (j + 1))) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (ha1.trans ht.1)
    exact ((continuousAt_const.mul (hcont_c.continuousAt.comp (continuousAt_id.sub continuousAt_const))).div
      continuousAt_id ht0.ne').continuousWithinAt
  have hftc : positiveSample a H (j + 1) - positiveSample a H j =
      ∫ t in gridPt H j..gridPt H (j + 1), a * cumulative a (t - 1) / t := by
    have hle : gridPt H j ≤ gridPt H (j + 1) := gridPt_mono hH (Nat.le_succ j)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_c.continuousOn
      hderiv (hcont_d.intervalIntegrable_of_Icc hle)
    exact hft.symm
  rw [hftc]
  have hsub : (∫ t in gridPt H j..gridPt H (j + 1), a * cumulative a (t - 1) / t) =
      ∫ u in (0:ℝ)..1, a * cumulative a (gridPt H (j - H) + u / (H:ℝ)) / ((j:ℝ) + u) := by
    have h1 := intervalIntegral.integral_comp_mul_add (f := fun t ↦ a * cumulative a (t - 1) / t)
      (a := 0) (b := 1) (c := 1 / (H:ℝ)) (d := gridPt H j) (by positivity)
    rw [mul_zero, zero_add, mul_one, show 1 / (H:ℝ) + gridPt H j = gridPt H (j + 1) by
      unfold gridPt; push_cast; ring] at h1
    rw [show (1 / (H:ℝ))⁻¹ = (H:ℝ) by simp, smul_eq_mul] at h1
    have h2 : (∫ t in gridPt H j..gridPt H (j + 1), a * cumulative a (t - 1) / t) =
        ∫ u in (0:ℝ)..1, (1 / (H:ℝ)) * (a * cumulative a (1 / (H:ℝ) * u + gridPt H j - 1) / (1 / (H:ℝ) * u + gridPt H j)) := by
      rw [intervalIntegral.integral_const_mul, h1]
      field_simp [hp.ne']
    rw [h2]
    apply intervalIntegral.integral_congr
    intro u _
    have hshift : 1 / (H:ℝ) * u + gridPt H j - 1 = gridPt H (j - H) + u / (H:ℝ) := by
      unfold gridPt
      rw [Nat.cast_sub hj]
      field_simp [hp.ne']
      ring
    have hden : 1 / (H:ℝ) * u + gridPt H j = ((j:ℝ) + u) / (H:ℝ) := by
      unfold gridPt
      field_simp [hp.ne']
      ring
    dsimp only
    rw [hshift, hden]
    field_simp [hp.ne']
  rw [hsub]
  have hM : ∀ u ∈ Icc (0:ℝ) 1,
      cumulative a (gridPt H (j - H) + u / (H:ℝ)) ≤ positiveSample a H (j - H) +
        (if 2 * H ≤ j then a * positiveSample a H (j + 1 - 2 * H) / ((j:ℝ) - (H:ℝ)) * u else 0) := by
    intro u hu
    by_cases h2H : 2 * H ≤ j
    · rw [ite_eq_left h2H]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [positiveSample]
      have hlo : 1 ≤ gridPt H (j - H) := (le_div_iff₀ hp).mpr (by
        rw [one_mul]
        have : H ≤ j - H := by omega
        exact_mod_cast this)
      have hlt : gridPt H (j - H) < gridPt H (j - H) + u / (H:ℝ) := by linarith [div_pos hu0 hp]
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (cumulative a)
        (fun s ↦ a * cumulative a (s - 1) / s) hlt hcont_c.continuousOn
        (fun s hs ↦ cumulative_deriv a (hlo.trans_lt hs.1))
      have hsub_eq : (gridPt H (j - H) + u / (H:ℝ)) - gridPt H (j - H) = u / (H:ℝ) := by ring
      rw [hsub_eq] at hslope
      have hstep : cumulative a (gridPt H (j - H) + u / (H:ℝ)) - cumulative a (gridPt H (j - H)) =
          (a * cumulative a (z - 1) / z) * (u / (H:ℝ)) := by
        have hpos : u / (H:ℝ) ≠ 0 := (div_pos hu0 hp).ne'
        exact ((eq_div_iff hpos).mp hslope).symm
      have hz_hi : z - 1 ≤ gridPt H (j + 1 - 2 * H) := by
        have h1 : gridPt H (j - H) + u / (H:ℝ) ≤ gridPt H (j + 1 - H) := by
          unfold gridPt
          have hsub1 : (j + 1 - H : ℕ) = (j - H : ℕ) + 1 := by omega
          rw [hsub1]; push_cast
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith [hu.2]) hp.le
        have h2 : gridPt H (j + 1 - H) - 1 = gridPt H (j + 1 - 2 * H) := by
          unfold gridPt
          have hle2 : H ≤ j + 1 - H := by omega
          have hsub2 : (j + 1 - H) - H = j + 1 - 2 * H := by omega
          rw [← hsub2, Nat.cast_sub hle2]
          field_simp [hp.ne']
        linarith [hz.2]
      have hz_lo : ((j:ℝ) - (H:ℝ)) / (H:ℝ) ≤ z := by
        have : gridPt H (j - H) = ((j:ℝ) - (H:ℝ)) / (H:ℝ) := by
          unfold gridPt; rw [Nat.cast_sub hj]
        linarith [hz.1]
      have hjH : 0 < (j:ℝ) - (H:ℝ) := by
        have : H < j := by omega
        have : (H:ℝ) < (j:ℝ) := by exact_mod_cast this
        linarith
      have hcum_le : cumulative a (z - 1) ≤ positiveSample a H (j + 1 - 2 * H) := hmono hz_hi
      have hcum_nn : 0 ≤ cumulative a (z - 1) := zero_le_one.trans (cumulative_ge_one ha _)
      have hdiv_le : a * cumulative a (z - 1) / z ≤
          a * positiveSample a H (j + 1 - 2 * H) / (((j:ℝ) - (H:ℝ)) / (H:ℝ)) :=
        div_le_div₀ (mul_nonneg ha (hcum_nn.trans hcum_le))
          (mul_le_mul_of_nonneg_left hcum_le ha) (div_pos hjH hp) hz_lo
      have hmul_le := mul_le_mul_of_nonneg_right hdiv_le (div_nonneg hu.1 hp.le)
      have hsimp : a * positiveSample a H (j + 1 - 2 * H) / (((j:ℝ) - (H:ℝ)) / (H:ℝ)) * (u / (H:ℝ)) =
          a * positiveSample a H (j + 1 - 2 * H) / ((j:ℝ) - (H:ℝ)) * u := by
        field_simp [hp.ne', hjH.ne']
      rw [hsimp] at hmul_le
      unfold positiveSample at hmul_le ⊢
      linarith
    · rw [ite_eq_right h2H, add_zero]
      have hle1 : gridPt H (j - H) + u / (H:ℝ) ≤ 1 := by
        unfold gridPt
        rw [← add_div, div_le_one hp]
        have : j - H + 1 ≤ H := by omega
        have : ((j - H : ℕ):ℝ) + 1 ≤ (H:ℝ) := by exact_mod_cast this
        linarith [hu.2]
      have hle0 : gridPt H (j - H) ≤ 1 := by linarith [div_nonneg hu.1 hp.le]
      rw [cumulative_initial a hle1, positiveSample, cumulative_initial a hle0]
  let c2 : ℝ := if 2 * H ≤ j then a * positiveSample a H (j + 1 - 2 * H) / ((j:ℝ) - (H:ℝ)) else 0
  have hc2_nn : 0 ≤ c2 := by
    dsimp [c2]
    split_ifs with h2H
    · have hjH : 0 < (j:ℝ) - (H:ℝ) := by
        have : H < j := by omega
        have : (H:ℝ) < (j:ℝ) := by exact_mod_cast this
        linarith
      exact div_nonneg (mul_nonneg ha (zero_le_one.trans (cumulative_ge_one ha _))) hjH.le
    · exact le_rfl
  have hpt_int : ∀ u ∈ Icc (0:ℝ) 1,
      a * cumulative a (gridPt H (j - H) + u / (H:ℝ)) / ((j:ℝ) + u) ≤
        a * positiveSample a H (j - H) * (1 / ((j:ℝ) + u)) + (a * c2 / (j:ℝ)) * u := by
    intro u hu
    have hden : 0 < (j:ℝ) + u := by linarith [hu.1, hjr]
    have h1 := mul_le_mul_of_nonneg_left (hM u hu) ha
    have h2 : a * cumulative a (gridPt H (j - H) + u / (H:ℝ)) / ((j:ℝ) + u) ≤
        a * positiveSample a H (j - H) * (1 / ((j:ℝ) + u)) + a * c2 * u / ((j:ℝ) + u) := by
      have hdiv := div_le_div_of_nonneg_right h1 hden.le
      have halg : a * (positiveSample a H (j - H) +
          (if 2 * H ≤ j then a * positiveSample a H (j + 1 - 2 * H) / ((j:ℝ) - (H:ℝ)) * u else 0)) / ((j:ℝ) + u) =
          a * positiveSample a H (j - H) * (1 / ((j:ℝ) + u)) + a * c2 * u / ((j:ℝ) + u) := by
        dsimp [c2]
        split_ifs <;> ring
      linarith
    have h3 : a * c2 * u / ((j:ℝ) + u) ≤ (a * c2 / (j:ℝ)) * u := by
      rw [show (a * c2 / (j:ℝ)) * u = a * c2 * u / (j:ℝ) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg ha hc2_nn) hu.1) hjr (by linarith [hu.1])
    linarith
  have hi_lhs : IntervalIntegrable (fun u : ℝ ↦ a * cumulative a (gridPt H (j - H) + u / (H:ℝ)) / ((j:ℝ) + u)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact ((continuousAt_const.mul (hcont_c.continuousAt.comp (continuousAt_const.add (continuousAt_id.div_const _)))).div
      (continuousAt_const.add continuousAt_id) (ne_of_gt (by dsimp; linarith [hu.1, hjr]))).continuousWithinAt
  have hi_r1 : IntervalIntegrable (fun u : ℝ ↦ a * positiveSample a H (j - H) * (1 / ((j:ℝ) + u))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by change (j:ℝ) + u ≠ 0; linarith [hu.1, hjr]))).continuousWithinAt
  have hi_r2 : IntervalIntegrable (fun u : ℝ ↦ (a * c2 / (j:ℝ)) * u) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (a * c2 / (j:ℝ)) * u).intervalIntegrable 0 1
  have hint := intervalIntegral.integral_mono_on zero_le_one hi_lhs (hi_r1.add hi_r2) hpt_int
  rw [intervalIntegral.integral_add hi_r1 hi_r2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  have hu_int : (∫ u in (0:ℝ)..1, u) = 1 / 2 := by simp [integral_id]
  rw [hu_int] at hint
  have hrc := recip_convex_integral hjpos
  have hpos1 : 0 ≤ a * positiveSample a H (j - H) :=
    mul_nonneg ha (zero_le_one.trans (cumulative_ge_one ha _))
  have hterm1 := mul_le_mul_of_nonneg_left hrc hpos1
  have hterm2 : a * c2 / (j:ℝ) * (1 / 2) =
      (if 2 * H ≤ j then a ^ 2 * positiveSample a H (j + 1 - 2 * H) / (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) else 0) := by
    dsimp [c2]
    split_ifs with h2H
    · have hjH : (j:ℝ) - (H:ℝ) ≠ 0 := by
        have : H < j := by omega
        have : (H:ℝ) < (j:ℝ) := by exact_mod_cast this
        linarith
      field_simp [hjr.ne', hjH]
    · ring
  linarith

end WideSpline29

end

namespace WideSpline29

open AquilaSpline

def normScale : ℕ := 1000000000000

def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

def listGet : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGet xs n

private def normLoop (p q H : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, xs => xs
  | k + 1, j, xs =>
    let u1 := listGet xs H
    let t1 := ceilDivNat (p * u1 * (2 * j + 1)) (2 * q * j * (j + 1))
    let t2 :=
      if 2 * H ≤ j then
        let u2 := listGet xs (2 * H - 1)
        ceilDivNat (p * p * u2) (2 * q * q * j * (j - H))
      else 0
    let prev := listGet xs 0
    normLoop p q H k (j + 1) ((prev + t1 + t2) :: xs)

def normTop (p q H N : ℕ) : ℕ :=
  listGet (normLoop p q H (N - H) H (List.replicate (H + 1) normScale)) 0

private theorem listGet_replicate {n v i : ℕ} (hi : i < n) :
    listGet (List.replicate n v) i = v := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by omega)

private theorem ceilDivNat_le_real {a b : ℕ} (hb : 0 < b) :
    (a:ℝ) / (b:ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have h : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have h1 := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self ((a + b - 1) / b))
    rw [Nat.succ_mul] at h1
    omega
  have hr : (a:ℝ) ≤ (ceilDivNat a b : ℝ) * (b:ℝ) := by exact_mod_cast h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr hr

private theorem normLoop_bound {p q H : ℕ} (hp : 0 < p) (hq : 0 < q) (hH : 0 < H) :
    ∀ k j : ℕ, H ≤ j → ∀ xs : List ℕ,
      (∀ i ≤ j, positiveSample ((p:ℝ)/(q:ℝ)) H i ≤ (listGet xs (j - i) : ℝ) / (normScale : ℝ)) →
      ∀ i ≤ j + k, positiveSample ((p:ℝ)/(q:ℝ)) H i ≤ (listGet (normLoop p q H k j xs) (j + k - i) : ℝ) / (normScale : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro j _ xs hbase i hi
    simpa [normLoop] using hbase i hi
  | succ k ih =>
    intro j hjH xs hbase
    unfold normLoop
    have hjp : 0 < j := hH.trans_le hjH
    set u1 := listGet xs H
    set t1 := ceilDivNat (p * u1 * (2 * j + 1)) (2 * q * j * (j + 1))
    set t2 :=
      if 2 * H ≤ j then
        let u2 := listGet xs (2 * H - 1)
        ceilDivNat (p * p * u2) (2 * q * q * j * (j - H))
      else 0
    set prev := listGet xs 0
    set xs' := (prev + t1 + t2) :: xs
    have hstep_all : ∀ i ≤ j + 1,
        positiveSample ((p:ℝ)/(q:ℝ)) H i ≤ (listGet xs' (j + 1 - i) : ℝ) / (normScale : ℝ) := by
      intro i hi
      by_cases hij : i = j + 1
      · subst hij
        rw [Nat.sub_self]
        change positiveSample ((p:ℝ)/(q:ℝ)) H (j + 1) ≤ ((prev + t1 + t2 : ℕ) : ℝ) / (normScale : ℝ)
        have ha_nn : 0 ≤ (p:ℝ) / (q:ℝ) := by positivity
        have hstep := cumulative_step_second_order ha_nn hH hjH
        have hprev : positiveSample ((p:ℝ)/(q:ℝ)) H j ≤ (prev : ℝ) / (normScale : ℝ) := by
          simpa [prev] using hbase j le_rfl
        have hu1 : positiveSample ((p:ℝ)/(q:ℝ)) H (j - H) ≤ (u1 : ℝ) / (normScale : ℝ) := by
          have hsub : j - (j - H) = H := by omega
          simpa [u1, hsub] using hbase (j - H) (Nat.sub_le j H)
        have hSpos : (0:ℝ) < normScale := by norm_num [normScale]
        have hqpos : (0:ℝ) < q := Nat.cast_pos.mpr hq
        have hjr : (0:ℝ) < j := Nat.cast_pos.mpr hjp
        have hterm1 : (p:ℝ) / (q:ℝ) * positiveSample ((p:ℝ)/(q:ℝ)) H (j - H) * (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 ≤
            (t1 : ℝ) / (normScale : ℝ) := by
          have h1 : (p:ℝ) / (q:ℝ) * positiveSample ((p:ℝ)/(q:ℝ)) H (j - H) * (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 ≤
              (p:ℝ) / (q:ℝ) * ((u1 : ℝ) / (normScale : ℝ)) * (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 := by
            gcongr
          have hden1 : 0 < 2 * q * j * (j + 1) := by positivity
          have hceil1 := ceilDivNat_le_real (a := p * u1 * (2 * j + 1)) hden1
          have hrew : (p:ℝ) / (q:ℝ) * ((u1 : ℝ) / (normScale : ℝ)) * (1 / (j:ℝ) + 1 / ((j:ℝ) + 1)) / 2 =
              (((p * u1 * (2 * j + 1) : ℕ) : ℝ) / ((2 * q * j * (j + 1) : ℕ) : ℝ)) / (normScale : ℝ) := by
            push_cast
            field_simp [hqpos.ne', hjr.ne', hSpos.ne', (show (j:ℝ) + 1 ≠ 0 by linarith)]
            ring
          rw [hrew] at h1
          exact h1.trans (div_le_div_of_nonneg_right hceil1 hSpos.le)
        have hterm2 : (if 2 * H ≤ j then ((p:ℝ)/(q:ℝ)) ^ 2 * positiveSample ((p:ℝ)/(q:ℝ)) H (j + 1 - 2 * H) /
              (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) else 0) ≤ (t2 : ℝ) / (normScale : ℝ) := by
          by_cases h2H : 2 * H ≤ j
          · rw [ite_eq_left h2H]
            have ht2 : t2 = ceilDivNat (p * p * listGet xs (2 * H - 1)) (2 * q * q * j * (j - H)) := by
              simp [t2, h2H]
            rw [ht2]
            set u2 := listGet xs (2 * H - 1)
            have hu2 : positiveSample ((p:ℝ)/(q:ℝ)) H (j + 1 - 2 * H) ≤ (u2 : ℝ) / (normScale : ℝ) := by
              have hsub2 : j - (j + 1 - 2 * H) = 2 * H - 1 := by omega
              simpa [u2, hsub2] using hbase (j + 1 - 2 * H) (by omega)
            have hjH_nat : 0 < j - H := by omega
            have hjH_r : 0 < (j:ℝ) - (H:ℝ) := by
              have : H < j := by omega
              have : (H:ℝ) < (j:ℝ) := by exact_mod_cast this
              linarith
            have h1 : ((p:ℝ)/(q:ℝ)) ^ 2 * positiveSample ((p:ℝ)/(q:ℝ)) H (j + 1 - 2 * H) / (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) ≤
                ((p:ℝ)/(q:ℝ)) ^ 2 * ((u2 : ℝ) / (normScale : ℝ)) / (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) := by
              gcongr
            have hden2 : 0 < 2 * q * q * j * (j - H) := by positivity
            have hceil2 := ceilDivNat_le_real (a := p * p * u2) hden2
            have hrew2 : ((p:ℝ)/(q:ℝ)) ^ 2 * ((u2 : ℝ) / (normScale : ℝ)) / (2 * (j:ℝ) * ((j:ℝ) - (H:ℝ))) =
                (((p * p * u2 : ℕ) : ℝ) / ((2 * q * q * j * (j - H) : ℕ) : ℝ)) / (normScale : ℝ) := by
              push_cast
              rw [Nat.cast_sub hjH]
              field_simp [hqpos.ne', hjr.ne', hSpos.ne', hjH_r.ne']
            rw [hrew2] at h1
            exact h1.trans (div_le_div_of_nonneg_right hceil2 hSpos.le)
          · rw [ite_eq_right h2H]
            have ht2 : t2 = 0 := by simp [t2, h2H]
            rw [ht2]
            simp
        have hadd : ((prev + t1 + t2 : ℕ) : ℝ) / (normScale : ℝ) =
            (prev : ℝ) / (normScale : ℝ) + (t1 : ℝ) / (normScale : ℝ) + (t2 : ℝ) / (normScale : ℝ) := by
          push_cast; ring
        rw [hadd]
        linarith
      · have hij_le : i ≤ j := by omega
        have hsub : j + 1 - i = (j - i) + 1 := by omega
        rw [hsub]
        exact hbase i hij_le
    intro i hi
    have hres := ih (j + 1) (by omega) xs' hstep_all i (by omega)
    have hidx : j + 1 + k - i = j + (k + 1) - i := by omega
    rwa [hidx] at hres

theorem normTop_bound {p q H N : ℕ} (hp : 0 < p) (hq : 0 < q) (hH : 0 < H) (hHN : H ≤ N) :
    positiveSample ((p:ℝ)/(q:ℝ)) H N ≤ (normTop p q H N : ℝ) / (normScale : ℝ) := by
  unfold normTop
  have h := normLoop_bound hp hq hH (N - H) H le_rfl (List.replicate (H + 1) normScale) (by
    intro i hi
    rw [positiveSample_start _ hH hi, listGet_replicate (by omega)]
    norm_num [normScale]) N (by omega)
  have hsub : H + (N - H) - N = 0 := by omega
  rwa [hsub] at h

set_option maxRecDepth 65536 in
private theorem norm_3_4_check : normTop 3 4 16 1296 ≤ 19193545000000 := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem norm_4_3_check : normTop 4 3 16 2000 ≤ 246768060000000 := by
  decide +kernel

private theorem pow_81_three_quarters : (81:ℝ)^(3/4:ℝ) = 27 := by
  rw [show (81:ℝ) = (3:ℝ)^4 by norm_num, ← Real.rpow_natCast (3:ℝ) 4, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem pow_125_four_thirds : (125:ℝ)^(4/3:ℝ) = 625 := by
  rw [show (125:ℝ) = (5:ℝ)^3 by norm_num, ← Real.rpow_natCast (5:ℝ) 3, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem normalizer_three_quarters_tight : AquilaSpline.normalizer (3/4) ≤ (5296/10000 : ℝ) := by
  have hb := normTop_bound (p := 3) (q := 4) (H := 16) (N := 1296)
    (by decide) (by decide) (by decide) (by decide)
  have hc : (normTop 3 4 16 1296 : ℝ) ≤ 19193545000000 := by
    exact_mod_cast norm_3_4_check
  have hX : gridPt 16 1296 = 81 := by norm_num [gridPt]
  have hcum : cumulative (3/4) 81 ≤ (19193545000000 : ℝ) / (normScale : ℝ) := by
    have h1 : positiveSample ((3:ℕ)/(4:ℕ):ℝ) 16 1296 = cumulative (3/4) 81 := by
      unfold positiveSample; rw [hX]; norm_num
    rw [← h1]
    exact hb.trans (div_le_div_of_nonneg_right hc (by norm_num [normScale]))
  have hi := improved_normalizer (a := (3/4:ℝ)) (X := 81) (Y := 1000000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [ratio, pow_81_three_quarters] at hi
  norm_num [normScale] at hi hcum
  linarith

theorem normalizer_four_thirds_tight : AquilaSpline.normalizer (4/3) ≤ (5193/10000 : ℝ) := by
  have hb := normTop_bound (p := 4) (q := 3) (H := 16) (N := 2000)
    (by decide) (by decide) (by decide) (by decide)
  have hc : (normTop 4 3 16 2000 : ℝ) ≤ 246768060000000 := by
    exact_mod_cast norm_4_3_check
  have hX : gridPt 16 2000 = 125 := by norm_num [gridPt]
  have hcum : cumulative (4/3) 125 ≤ (246768060000000 : ℝ) / (normScale : ℝ) := by
    have h1 : positiveSample ((4:ℕ)/(3:ℕ):ℝ) 16 2000 = cumulative (4/3) 125 := by
      unfold positiveSample; rw [hX]; norm_num
    rw [← h1]
    exact hb.trans (div_le_div_of_nonneg_right hc (by norm_num [normScale]))
  have hi := improved_normalizer (a := (4/3:ℝ)) (X := 125) (Y := 1000000)
    (by norm_num) (by norm_num) (by norm_num)
  rw [ratio, pow_125_four_thirds] at hi
  norm_num [normScale] at hi hcum
  linarith

end WideSpline29
