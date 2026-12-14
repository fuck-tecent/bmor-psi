import Conjectures.Legendre.RichertWeightFloor.SieveWindow
import Conjectures.Legendre.RichertWeightFloor.SharpTransfer
import Conjectures.Legendre.RichertWeightFloor.Weight
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MertensSum

section BaseSetupPart

open Filter Finset IwaniecLaborde
open scoped Topology

namespace LegendreFloor

noncomputable section

def baseCutoff (n : ℕ) : ℕ := ⌈X n ^ (1 / 8 : ℝ)⌉₊
def baseLevel (n : ℕ) : ℕ := ⌈X n ^ (5 / 8 : ℝ)⌉₊
def baseA (n : ℕ) : ℕ := ⌊X n ^ (49 / 100 : ℝ)⌋₊
def baseB (n : ℕ) : ℕ := ⌊X n ^ (7 / 50 : ℝ)⌋₊

theorem baseX_atTop : Tendsto X atTop atTop := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hc

theorem baseL_atTop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp baseX_atTop

theorem baseCutoff_atTop : Tendsto baseCutoff atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp baseX_atTop
  filter_upwards [h.eventually_ge_atTop (N : ℝ)] with n hn
  simpa only [Nat.ceil_natCast, baseCutoff, Function.comp_apply] using Nat.ceil_mono hn

theorem baseLevel_atTop : Tendsto baseLevel atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp baseX_atTop
  filter_upwards [h.eventually_ge_atTop (N : ℝ)] with n hn
  simpa only [Nat.ceil_natCast, baseLevel, Function.comp_apply] using Nat.ceil_mono hn

private theorem baseCutoff_rpow {n : ℕ} : (X n ^ (1 / 8 : ℝ)) ^ (4 : ℕ) = n := by
  have hx : 0 ≤ X n := by unfold X; positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num
  unfold X
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
  norm_num

theorem baseCutoff_le_iff {n p : ℕ} : baseCutoff n ≤ p ↔ n ≤ p ^ 4 := by
  rw [baseCutoff, Nat.ceil_le, ← Nat.cast_le (α := ℝ), Nat.cast_pow, ← baseCutoff_rpow (n := n)]
  have hnonneg : 0 ≤ X n ^ (1 / 8 : ℝ) := Real.rpow_nonneg (sq_nonneg (n : ℝ)) _
  exact ⟨fun h => pow_le_pow_left₀ hnonneg h _, fun h =>
    le_of_not_gt fun hh => (not_lt_of_ge h) (pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by norm_num))⟩

theorem baseCutoff_mertensScale {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < L n ∧ 0 < Real.log (baseCutoff n : ℝ) ∧
      8 * (1 - e) / L n ≤ 1 / Real.log (baseCutoff n : ℝ) := by
  filter_upwards [baseX_atTop.eventually_gt_atTop 1, baseCutoff_atTop.eventually_ge_atTop 2,
    baseL_atTop.eventually_ge_atTop (8 * Real.log 2 / e)] with n hx hz hlarge
  have hx0 := zero_lt_one.trans hx
  have hL : 0 < L n := Real.log_pos hx
  have hz0 : (0 : ℝ) < baseCutoff n := by exact_mod_cast (show 0 < baseCutoff n by omega)
  have hlogz : 0 < Real.log (baseCutoff n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < baseCutoff n by omega))
  have hce : (baseCutoff n : ℝ) ≤ 2 * X n ^ (1 / 8 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le (1 / 8 : ℝ))
    have hge := Real.one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    change (baseCutoff n : ℝ) < X n ^ (1 / 8 : ℝ) + 1 at hlt
    linarith
  have hupper := Real.log_le_log hz0 hce
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at hupper
  change Real.log (baseCutoff n : ℝ) ≤ Real.log 2 + (1 / 8 : ℝ) * L n at hupper
  have hl := (div_le_iff₀ he).mp hlarge
  have hstep : 8 * Real.log (baseCutoff n : ℝ) ≤ (1 + e) * L n := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 1 - e)
  refine ⟨hL, hlogz, (div_le_div_iff₀ hL hlogz).mpr ?_⟩
  nlinarith only [hfinal, mul_nonneg (sq_nonneg e) hL.le]

/-- The sharp box sum at the cutoff counts the same integers as the fourth-power condition. -/
theorem siftSum_box_eq_count {n : ℕ} (hn : 2 ≤ n) :
    siftSum (box n) (edge n) 1 (baseCutoff n) = count n 1 := by
  classical
  have hset : (((Finset.Icc 1 (edge n)).filter
      (fun m => 1 ∣ m ∧ Nat.Coprime m (IwaniecLaborde.primorial (baseCutoff n)))).filter
        (fun m => m ∈ window n)) = roughWindow n := by
    ext m
    simp only [Finset.mem_filter, Nat.one_dvd, true_and, roughWindow]
    constructor
    · rintro ⟨⟨_, hcop⟩, hwin⟩
      have hm1 : m ≠ 1 := by
        have h := (Finset.mem_Ioc.mp hwin).1
        have hn2 : n ≤ n ^ 2 := by nlinarith
        omega
      rw [coprime_primorial_iff] at hcop
      exact ⟨hwin, baseCutoff_le_iff.mp (hcop m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd _))⟩
    · rintro ⟨hwin, hmin⟩
      have hm := Finset.mem_Ioc.mp hwin
      refine ⟨⟨Finset.mem_Icc.mpr ⟨by omega, hm.2⟩, ?_⟩, hwin⟩
      rw [coprime_primorial_iff]
      intro p hp hpdiv
      exact (baseCutoff_le_iff.mpr hmin).trans (Nat.minFac_le_of_dvd hp.two_le hpdiv)
  unfold siftSum count
  simp_rw [box_nat]
  rw [← Finset.sum_filter, hset]
  simp

theorem box_nonneg (n : ℕ) (t : ℝ) : 0 ≤ box n t := by unfold box; split_ifs <;> norm_num

/-- Fixed levels leave a positive gap between the Rosser budget and the sharp bilinear bounds. -/
theorem baseLevels_eventually {M : ℕ} (hM : 0 < M) :
    let β : ℝ := (1 / 1000 : ℝ) / M
    let b : ℝ := β / 2
    let R : ℕ := ⌈1 / b⌉₊
    ∀ᶠ n : ℕ in atTop,
      let x := X n
      let z₀ := ⌊x ^ β⌋₊
      let U := z₀ ^ M
      let z := baseCutoff n
      let D := baseLevel n
      let A := baseA n
      let B := baseB n
      let K := Nat.log 2 ⌊x⌋₊ + 1
      16 ≤ x ∧ 2 ≤ z₀ ∧ z₀ < z ∧ 2 ≤ D ∧ z ≤ D ∧ D ≤ 2 ^ K ∧
      1 ≤ A ∧ 1 ≤ B ∧ (A : ℝ) ≤ x ^ (49 / 100 : ℝ) ∧ (B : ℝ) ≤ x ^ (7 / 50 : ℝ) ∧
      2 * U ≤ A ∧ (2 * U) * (2 ^ (R + 2) * D) ≤ A * B ∧
      (∀ p : ℕ, z₀ < p → p < z → ((2 ^ K : ℕ) : ℝ) ^ b ≤ p ∧
        p ≤ 2 ^ K ∧ p ^ 2 ≤ D ∧ p < ⌈(D : ℝ) ^ (1 / 5 : ℝ)⌉₊) := by
  intro β b R
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβsmall : β ≤ 1 / 1000 := by dsimp [β]; exact div_le_self (by norm_num) hM1
  have hb : 0 < b := by dsimp [b]; positivity
  have ev (a c : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, c ≤ X n ^ a :=
    ((tendsto_rpow_atTop ha).comp baseX_atTop).eventually_ge_atTop c
  filter_upwards [baseX_atTop.eventually_ge_atTop (16 : ℝ),
    ev β 2 hβ, ev b ((2 : ℝ) ^ b) hb, ev (1 / 8 - β) 2 (by linarith),
    ev (49 / 100) 4 (by norm_num), ev (7 / 50) 4 (by norm_num),
    ev (489 / 1000) 4 (by norm_num), ev (4 / 1000) (16 * (2 : ℝ) ^ (R + 2)) (by norm_num)]
      with n hx16 hpowβ hpowb hpowGap hpowA hpowB hpowU hpowLev
  let x := X n
  let z₀ := ⌊x ^ β⌋₊
  let U := z₀ ^ M
  let z := baseCutoff n
  let D := baseLevel n
  let A := baseA n
  let B := baseB n
  let K := Nat.log 2 ⌊x⌋₊ + 1
  change 16 ≤ x ∧ _
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hzu : (z₀ : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
  have hz₀ : 2 ≤ z₀ := Nat.le_floor (by exact hpowβ)
  have hzlo : x ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hDlo : x ^ (5 / 8 : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hDhi : (D : ℝ) ≤ 2 * x ^ (5 / 8 : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le (5 / 8 : ℝ))
    have h1 := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 5 / 8)
    change (D : ℝ) < x ^ (5 / 8 : ℝ) + 1 at h
    linarith
  have hzlt : z₀ < z := by
    have he : x ^ (1 / 8 - β) * x ^ β = x ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hx0, sub_add_cancel]
    have hg := mul_le_mul_of_nonneg_right hpowGap (Real.rpow_nonneg hx0.le β)
    change 2 * x ^ β ≤ x ^ (1 / 8 - β) * x ^ β at hg
    rw [he] at hg
    exact_mod_cast (show (z₀ : ℝ) < (z : ℝ) by linarith [Real.rpow_pos_of_pos hx0 β])
  have hD2 : 2 ≤ D := by
    have hhalf : (4 : ℝ) ≤ x ^ (5 / 8 : ℝ) :=
      hpowA.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    exact_mod_cast (show (2 : ℝ) ≤ (D : ℝ) from (by norm_num : (2 : ℝ) ≤ 4).trans (hhalf.trans hDlo))
  have hzD : z ≤ D := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hfloorlt : ⌊x⌋₊ < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have h2K : ((2 ^ K : ℕ) : ℝ) ≤ 2 * x := by
    have hx16' : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by exact hx16)
    have h := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0))
    rw [← Nat.pow_succ'] at h
    exact (show ((2 ^ K : ℕ) : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) by exact_mod_cast h).trans
      (by linarith [Nat.floor_le hx0.le])
  have hDK : D ≤ 2 ^ K := by
    apply Nat.ceil_le.mpr
    exact (Real.rpow_le_self_of_one_le hx1 (by norm_num)).trans
      ((Nat.lt_floor_add_one x).le.trans (by exact_mod_cast (show ⌊x⌋₊ + 1 ≤ 2 ^ K by omega)))
  have hA1 : 1 ≤ A := Nat.le_floor (by exact le_trans (by norm_num) hpowA)
  have hB1 : 1 ≤ B := Nat.le_floor (by exact le_trans (by norm_num) hpowB)
  have hAle : (A : ℝ) ≤ x ^ (49 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hBle : (B : ℝ) ≤ x ^ (7 / 50 : ℝ) := Nat.floor_le (by positivity)
  have hAhalf : (1 / 2) * x ^ (49 / 100 : ℝ) ≤ (A : ℝ) := by
    have h := Nat.lt_floor_add_one (x ^ (49 / 100 : ℝ))
    change x ^ (49 / 100 : ℝ) < (A : ℝ) + 1 at h
    linarith
  have hBhalf : (1 / 2) * x ^ (7 / 50 : ℝ) ≤ (B : ℝ) := by
    have h := Nat.lt_floor_add_one (x ^ (7 / 50 : ℝ))
    change x ^ (7 / 50 : ℝ) < (B : ℝ) + 1 at h
    linarith
  have hUle : (U : ℝ) ≤ x ^ (1 / 1000 : ℝ) := by
    dsimp [U]
    rw [Nat.cast_pow]
    calc
      (z₀ : ℝ) ^ M ≤ (x ^ β) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) hzu _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        dsimp [β]
        field_simp
  have hUA : 2 * U ≤ A := by
    have he : x ^ (489 / 1000 : ℝ) * x ^ (1 / 1000 : ℝ) = x ^ (49 / 100 : ℝ) := by
      rw [← Real.rpow_add hx0]; congr 1; norm_num
    have h := mul_le_mul_of_nonneg_right hpowU (Real.rpow_nonneg hx0.le (1 / 1000 : ℝ))
    change 4 * x ^ (1 / 1000 : ℝ) ≤ x ^ (489 / 1000 : ℝ) * x ^ (1 / 1000 : ℝ) at h
    rw [he] at h
    exact_mod_cast (show 2 * (U : ℝ) ≤ (A : ℝ) by linarith)
  have hLev : (2 * U) * (2 ^ (R + 2) * D) ≤ A * B := by
    have h1 : (2 * (U : ℝ)) * ((2 : ℝ) ^ (R + 2) * (D : ℝ)) ≤
        4 * (2 : ℝ) ^ (R + 2) * x ^ (626 / 1000 : ℝ) := by
      have hm := mul_le_mul (show 2 * (U : ℝ) ≤ 2 * x ^ (1 / 1000 : ℝ) by linarith)
        (mul_le_mul_of_nonneg_left hDhi (by positivity : 0 ≤ (2 : ℝ) ^ (R + 2))) (by positivity) (by positivity)
      calc
        _ ≤ _ := hm
        _ = _ := by
          rw [show 2 * x ^ (1 / 1000 : ℝ) * ((2 : ℝ) ^ (R + 2) * (2 * x ^ (5 / 8 : ℝ))) =
            4 * (2 : ℝ) ^ (R + 2) * (x ^ (1 / 1000 : ℝ) * x ^ (5 / 8 : ℝ)) by ring,
            ← Real.rpow_add hx0]
          congr 2
          norm_num
    have h2 : 4 * (2 : ℝ) ^ (R + 2) * x ^ (626 / 1000 : ℝ) ≤ x ^ (63 / 100 : ℝ) / 4 := by
      have h := mul_le_mul_of_nonneg_right hpowLev (Real.rpow_nonneg hx0.le (626 / 1000 : ℝ))
      change 16 * (2 : ℝ) ^ (R + 2) * x ^ (626 / 1000 : ℝ) ≤
        x ^ (4 / 1000 : ℝ) * x ^ (626 / 1000 : ℝ) at h
      rw [← Real.rpow_add hx0, show (4 / 1000 : ℝ) + 626 / 1000 = 63 / 100 by norm_num] at h
      linarith
    have h3 : x ^ (63 / 100 : ℝ) / 4 ≤ (A : ℝ) * (B : ℝ) := by
      have hm := mul_le_mul hAhalf hBhalf (by positivity) (by positivity)
      calc
        _ = ((1 / 2) * x ^ (49 / 100 : ℝ)) * ((1 / 2) * x ^ (7 / 50 : ℝ)) := by
          rw [show ((1 / 2) * x ^ (49 / 100 : ℝ)) * ((1 / 2) * x ^ (7 / 50 : ℝ)) =
            (x ^ (49 / 100 : ℝ) * x ^ (7 / 50 : ℝ)) / 4 by ring, ← Real.rpow_add hx0]
          congr 2
          norm_num
        _ ≤ _ := hm
    exact_mod_cast h1.trans (h2.trans h3)
  refine ⟨hx16, hz₀, hzlt, hD2, hzD, hDK, hA1, hB1, hAle, hBle, hUA, hLev, ?_⟩
  intro p hp₀ hpz
  change z₀ < p at hp₀
  change p < z at hpz
  have h2Kb : ((2 ^ K : ℕ) : ℝ) ^ b ≤ x ^ β := by
    calc
      _ ≤ (2 * x) ^ b := Real.rpow_le_rpow (by positivity) h2K hb.le
      _ = (2 : ℝ) ^ b * x ^ b := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ x ^ b * x ^ b := mul_le_mul_of_nonneg_right hpowb (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; dsimp [b]; ring
  have hpLo : x ^ β ≤ (p : ℝ) := (Nat.lt_floor_add_one _).le.trans (by
    exact_mod_cast (show z₀ + 1 ≤ p by omega))
  have hpx : (p : ℝ) < x ^ (1 / 8 : ℝ) := Nat.lt_ceil.mp hpz
  have hpsq : ((p ^ 2 : ℕ) : ℝ) ≤ (D : ℝ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (x ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpx.le _
      _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ x ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ _ := hDlo
  have hcut : z ≤ ⌈(D : ℝ) ^ (1 / 5 : ℝ)⌉₊ := by
    apply Nat.ceil_mono
    have h := Real.rpow_le_rpow (by positivity) hDlo (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_mul hx0.le] at h
    norm_num at h
    exact h
  exact ⟨h2Kb.trans hpLo, hpz.le.trans (hzD.trans hDK), by exact_mod_cast hpsq, hpz.trans_le hcut⟩

end
end LegendreFloor

end BaseSetupPart

section PrimeLimitsPart

open Finset Filter
open scoped Topology
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

namespace LegendreFloor.Sieve
noncomputable section

private def below (n : ℕ) (a : ℝ) := ⌈X n ^ a⌉₊ - 1

private theorem below_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (below n a : ℝ) ∧
      (below n a : ℝ) ≤ X n ^ a ∧ X n ^ a ≤ 2 * (below n a : ℝ) := by
  filter_upwards [((tendsto_rpow_atTop ha).comp baseX_atTop).eventually_ge_atTop 3]
    with n hn
  change 3 ≤ X n ^ a at hn
  have hlo := Nat.le_ceil (X n ^ a)
  have hhi := Nat.ceil_lt_add_one (by linarith : 0 ≤ X n ^ a)
  have hnat : 1 ≤ ⌈X n ^ a⌉₊ := by exact_mod_cast (show (1 : ℝ) ≤ ⌈X n ^ a⌉₊ by linarith)
  rw [below, Nat.cast_sub hnat, Nat.cast_one]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem below_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (below n a : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  filter_upwards [below_bound ha,
    ((tendsto_rpow_atTop ha).comp baseX_atTop).eventually_ge_atTop (2 * R)]
    with n hn hR
  change 2 * R ≤ X n ^ a at hR
  linarith [hn.2.2]

private theorem div_approx {u v : ℕ → ℝ} {a C : ℝ} (hv : Tendsto v atTop atTop)
    (hu : ∀ᶠ n in atTop, |u n - a * v n| ≤ C) :
    Tendsto (fun n => u n / v n) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n => C / v n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hv.eventually_gt_atTop 0,hu,h0.eventually (gt_mem_nhds hε)]
    with n hn hh h
  rw [Real.dist_eq, show u n / v n - a = (u n - a * v n) / v n by field_simp,
    abs_div, abs_of_pos hn]
  exact (div_le_div_of_nonneg_right hh hn.le).trans_lt h

private theorem below_log_bound {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, |Real.log (below n a : ℝ) - a * L n| ≤ Real.log 2 := by
  filter_upwards [below_bound ha,baseX_atTop.eventually_gt_atTop 0] with n h hn
  have ht : 0 < (below n a : ℝ) := by linarith [h.1]
  have hl := Real.log_le_log ht h.2.1
  have hu := Real.log_le_log (Real.rpow_pos_of_pos hn _) h.2.2
  rw [Real.log_mul (by norm_num) ht.ne', Real.log_rpow hn] at hu
  rw [Real.log_rpow hn] at hl
  unfold L
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]⟩

private theorem below_log_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => Real.log (below n a : ℝ) / L n) atTop (𝓝 a) :=
  div_approx baseL_atTop (below_log_bound ha)

private theorem weighted_below {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (∑ p ∈ primesUpTo (below n a), Real.log p / p) / L n)
      atTop (𝓝 a) := by
  obtain ⟨C,_,hC⟩ := mertensFirst
  refine div_approx (C := C + Real.log 2) baseL_atTop ?_
  filter_upwards [below_bound ha,below_log_bound ha] with n h hn
  have hM := hC _ h.1
  rw [Nat.floor_natCast] at hM
  exact (abs_sub_le _ (Real.log (below n a : ℝ)) _).trans (add_le_add hM hn)

private theorem reciprocal_below {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => primeReciprocalSum (below n a) - Real.log (L n)) atTop
      (𝓝 (Real.log a + mertensSecondConstant)) := by
  obtain ⟨C,_,hC⟩ := mertensSecond
  have hv : Tendsto (fun n => Real.log (below n a : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (below_tendsto ha)
  have herr : Tendsto (fun n => primeReciprocalSum (below n a) -
      (Real.log (Real.log (below n a : ℝ)) + mertensSecondConstant)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C / Real.log (below n a : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hv
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [below_bound ha,h0.eventually (gt_mem_nhds hε)] with n h hn
    have hM := hC _ h.1
    rw [Nat.floor_natCast] at hM
    rw [Real.dist_eq, sub_zero]
    exact hM.trans_lt hn
  have hlog := (below_log_limit ha).log ha.ne'
  have h := (hlog.add_const mertensSecondConstant).add herr
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0,baseL_atTop.eventually_gt_atTop 0] with n hn hL
  rw [Real.log_div hn.ne' hL.ne']
  ring

private theorem band_split (n : ℕ) {a b : ℝ} (hn : 1 ≤ X n) (hab : a ≤ b)
    (f : ℕ → ℝ) :
    ∑ p ∈ band n a b, f p =
      (∑ p ∈ primesUpTo (below n b), f p) - ∑ p ∈ primesUpTo (below n a), f p := by
  have h : ⌈X n ^ a⌉₊ ≤ ⌈X n ^ b⌉₊ := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn hab)
  have hsub : primesUpTo (below n a) ⊆ primesUpTo (below n b) := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hp1,hp2.trans (Nat.sub_le_sub_right h 1)⟩
  have heq : band n a b = primesUpTo (below n b) \ primesUpTo (below n a) := by
    ext p
    rw [band, Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    unfold below
    by_cases hp : p.Prime
    · have hp0 := hp.two_le
      simp only [hp, and_true, true_and]
      omega
    · simp [hp]
  rw [heq]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

theorem tendsto_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => ∑ p ∈ band n a b, 1 / (p : ℝ))
      atTop (𝓝 (Real.log b - Real.log a)) := by
  have h := (reciprocal_below (ha.trans_le hab)).sub (reciprocal_below ha)
  rw [add_sub_add_right_eq_sub] at h
  refine h.congr' ?_
  filter_upwards [baseX_atTop.eventually_ge_atTop 1] with n hn
  rw [sub_sub_sub_cancel_right,band_split n hn hab]
  rfl

theorem tendsto_mark_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => ∑ p ∈ band n a b, mark n p / (p : ℝ))
      atTop (𝓝 (Real.log b - Real.log a - 2 * (b - a))) := by
  have hw := (weighted_below (ha.trans_le hab)).sub (weighted_below ha)
  refine ((tendsto_band ha hab).sub (hw.const_mul 2)).congr' ?_
  filter_upwards [baseX_atTop.eventually_ge_atTop 1] with n hn
  rw [← sub_div, ← band_split n hn hab, log_square, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ => by unfold mark; ring)

end
end LegendreFloor.Sieve

end PrimeLimitsPart

section PrimeBoxPart

open Finset Filter IwaniecLaborde
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

variable {n d : ℕ} {a b c : ℝ} {w : ℕ → ℝ}

theorem mem_band_iff (hn : 2 ≤ n) :
    d ∈ band n a b ↔ d.Prime ∧ a ≤ size n d ∧ size n d < b := by
  rw [band, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_comm]
  refine and_congr_right fun hp => ?_
  rw [x_size hn hp.ne_zero, Real.rpow_le_rpow_left_iff (x_gt hn),
    Real.rpow_lt_rpow_left_iff (x_gt hn)]

theorem mem_band_of_markBox (hd : markBox (band n a b) w d ≠ 0) :
    d ∈ band n a b := by
  by_contra h
  exact hd (by rw [markBox_band, ite_eq_right h])

theorem located_markBox (hn : 2 ≤ n) :
    Located n (a,b) (markBox (band n a b) w) := by
  intro d hd
  obtain ⟨_,hl,hu⟩ := (mem_band_iff hn).mp (mem_band_of_markBox hd)
  exact ⟨hl,hu.le⟩

theorem short_markBox (hn : 2 ≤ n) (hb : b ≤ 1) :
    Short n (markBox (band n a b) w) :=
  short_of_size hn (fun d hd => ((located_markBox hn d hd).2).trans hb)

theorem clear_markBox :
    Clear ⌈X n ^ a⌉₊ (markBox (band n a b) w) := by
  intro d hd
  obtain ⟨h, hp⟩ := mem_filter.mp (mem_band_of_markBox hd)
  refine coprime_primorial_iff.mpr fun p hpr hpd => ?_
  rcases (Nat.dvd_prime hp).mp hpd with h1 | rfl
  · exact (hpr.ne_one h1).elim
  · exact (mem_Ico.mp h).1

theorem positive_markBox (hw : ∀ p ∈ band n a b, 0 ≤ w p) :
    Positive (markBox (band n a b) w) := by
  intro d
  rw [markBox_band]
  split
  · exact hw _ ‹_›
  · exact le_rfl

theorem unit_markBox (hw : ∀ p ∈ band n a b, |w p| ≤ 1) :
    UnitCoeff (markBox (band n a b) w) := by
  intro d
  rw [markBox_band]
  split
  · exact hw _ ‹_›
  · simp

theorem mark_of_size (n d : ℕ) : mark n d = 1 - 2 * size n d := by
  change 1 - Real.log d / Real.log n = 1 - 2 * (Real.log d / L n)
  rw [log_square, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem mark_interval (hn : 2 ≤ n) (hb : b ≤ 1/2) (hd : d ∈ band n a b) :
    0 ≤ mark n d ∧ mark n d ≤ 1 := by
  rw [mark_of_size]
  have hh := (mem_band_iff hn).mp hd
  constructor <;> linarith [size_nonneg hn d]

theorem positive_marker (hn : 2 ≤ n) (hb : b ≤ 1/2) :
    Positive (markBox (band n a b) (mark n)) :=
  positive_markBox (fun _ hd => (mark_interval hn hb hd).1)

theorem unit_marker (hn : 2 ≤ n) (hb : b ≤ 1/2) :
    UnitCoeff (markBox (band n a b) (mark n)) :=
  unit_markBox (fun _ hd => by
    obtain ⟨hl,hu⟩ := mark_interval hn hb hd
    rwa [abs_of_nonneg hl])

theorem positive_plain (n : ℕ) (a b : ℝ) :
    Positive (markBox (band n a b) (fun _ => 1)) := positive_markBox (fun _ _ => zero_le_one)

theorem unit_plain (n : ℕ) (a b : ℝ) :
    UnitCoeff (markBox (band n a b) (fun _ => 1)) := unit_markBox (fun _ _ => by simp)

theorem mass_markBox (hn : 2 ≤ n) (hb : b ≤ 1) :
    mass n (markBox (band n a b) w) = ∑ d ∈ band n a b, w d / (d : ℝ) := by
  have he : (Ioc 0 (edge n)).filter (fun d => d ∈ band n a b) = band n a b := by
    ext d
    rw [mem_filter, and_iff_right_of_imp]
    intro hd
    obtain ⟨hp,_,hu⟩ := (mem_band_iff hn).mp hd
    have hle : (d : ℝ) ≤ X n := by
      calc
        _ = X n ^ size n d := x_size hn hp.ne_zero
        _ ≤ X n ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (x_gt hn).le (hu.le.trans hb)
        _ = _ := Real.rpow_one _
    have hd' : d ≤ n ^ 2 := by unfold X at hle; exact_mod_cast hle
    exact mem_Ioc.mpr ⟨hp.pos, hd'.trans (Nat.le_add_right _ _)⟩
  unfold mass natDivMass
  simp_rw [markBox_band, ite_div, zero_div]
  rw [← Finset.sum_filter, he]

theorem tendsto_mass_plain (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun n => mass n (markBox (band n a b) (fun _ => 1))) atTop
      (𝓝 (Real.log b - Real.log a)) := by
  refine (tendsto_band ha hab).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (mass_markBox hn hb).symm

theorem tendsto_mass_marker (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun n => mass n (markBox (band n a b) (mark n))) atTop
      (𝓝 (Real.log b - Real.log a - 2 * (b-a))) := by
  refine (tendsto_mark_band ha hab).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (mass_markBox hn hb).symm

theorem markBox_split (hn : 2 ≤ n) (hab : a ≤ b) (hbc : b ≤ c) (w : ℕ → ℝ) :
    markBox (band n a c) w = markBox (band n a b) w + markBox (band n b c) w := by
  ext d
  simp only [add_apply, markBox_band,mem_band_iff hn]
  by_cases hp : d.Prime
  · simp only [hp,true_and]
    rcases lt_or_ge (size n d) b with h | h
    · simp [h, h.not_ge, h.trans_le hbc]
    · simp [h, h.not_gt, hab.trans h]
  · simp [hp]

end
end LegendreFloor.Sieve

end PrimeBoxPart

section PrimeIntegralPart

open Finset Filter
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

def markedTotal (n : ℕ) (x : ℝ) : ℝ :=
  L n * sift n (baseCutoff n) (markBox (band n (1/8) x) (mark n)) / (2 * n)

theorem marked_increment {n : ℕ} (hn : 2 ≤ n) {u v : ℝ} (hu : 1/8 ≤ u) (huv : u ≤ v) :
    markedTotal n v - markedTotal n u =
      L n * sift n (baseCutoff n) (markBox (band n u v) (mark n)) / (2 * n) := by
  unfold markedTotal
  rw [markBox_split hn hu huv, sift_add]
  ring

private theorem marker_mass_slope {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, Real.log v - Real.log u - 2 * (v-u) = (1-2*t)/t * (v-u) := by
  have hc : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (hu.trans_le hx.1)
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope Real.log (fun x => x⁻¹) huv hc
    (fun x hx => Real.hasDerivAt_log (hu.trans hx.1).ne')
  have ht0 := hu.trans ht.1
  have he := (eq_div_iff (sub_pos.mpr huv).ne').mp h
  refine ⟨t,ht,?_⟩
  rw [← he]
  field_simp

private theorem marker_mass_pos {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2) :
    0 < Real.log v - Real.log u - 2 * (v-u) := by
  obtain ⟨t,ht,h⟩ := marker_mass_slope hu huv
  rw [h]
  exact mul_pos (div_pos (by linarith [ht.2]) (hu.trans ht.1)) (sub_pos.mpr huv)

private def markedFamily (u v : ℝ) : Family Unit := fun n _ => markBox (band n u v) (mark n)

private theorem regular_marked {u v x δ : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1/2)
    (hux : u ≤ x) (hxv : x ≤ v) (hδ : v-u < δ) :
    Regular (fun _ : Unit => x) δ (markedFamily u v) := by
  have hpos := marker_mass_pos hu huv hv
  have ht := tendsto_mass_marker hu huv.le (by linarith : v ≤ 1)
  refine ⟨_, half_pos hpos, ?_⟩
  filter_upwards [eventually_ge_atTop 2, ht.eventually (le_mem_nhds (half_lt_self hpos))]
    with n hn hm
  refine ⟨fun i => ⟨positive_marker hn hv, unit_marker hn hv, ?_⟩,?_⟩
  · intro d hd
    have h := located_markBox (a := u) (b := v) (w := mark n) hn d hd
    simp only [ballBox,Between] at h ⊢
    constructor <;> linarith
  · rw [Fintype.prod_unique]
    exact hm

private theorem marker_mass_price {x B ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ η r : ℝ, 0 < η ∧ 0 < r ∧
      ∀ u v : ℝ, 0 < u → u ≤ x → x ≤ v → u < v → v-u < r →
        (B + η) * (Real.log v - Real.log u - 2 * (v-u)) ≤
          (B * ((1-2*x)/x) + ε) * (v-u) := by
  let f : ℝ × ℝ → ℝ := fun p => (B+p.2) * ((1-2*p.1)/p.1)
  have hc : ContinuousAt f (x,0) := by
    unfold f
    fun_prop (disch := exact hx.ne')
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨r/2,r,half_pos hr,hr,?_⟩
  intro u v hu hux hxv huv hw
  obtain ⟨t,ht,he⟩ := marker_mass_slope hu huv
  have hdist : dist (t,r/2) (x,0) < r := by
    rw [Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith [ht.1,ht.2]
  have hh := h hdist
  simp only [Real.dist_eq, f, add_zero,abs_lt] at hh
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [hh.2]) (sub_pos.mpr huv).le

theorem marked_local {x B : ℝ} (hx : 0 < x)
    (hB : Bound (fun _ : Unit => x) (1/8) 1 B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, 1/8 ≤ u → u ≤ x → x ≤ v → v ≤ 1/2 → v-u < δ →
      ∀ᶠ n : ℕ in atTop, markedTotal n v - markedTotal n u ≤
        (B * ((1-2*x)/x) + ε) * (v-u) + ε * (v-u) := by
  obtain ⟨η,r,hη,hr,hprice⟩ := marker_mass_price (B := B) hx hε
  obtain ⟨ρ,hρ,hscore⟩ := hB η hη
  refine ⟨min ρ r,lt_min hρ hr,?_⟩
  intro u v hu hux hxv hv hw
  rcases (hux.trans hxv).eq_or_lt with rfl | huv
  · simp
  have hu0 : 0 < u := by linarith
  obtain ⟨hwρ,hwr⟩ := lt_min_iff.mp hw
  have hf := regular_marked hu0 huv hv hux hxv hwρ
  have hs := hscore _ hf (1/8) (by simpa using hρ)
  have hpos := marker_mass_pos hu0 huv hv
  have hmass := tendsto_mass_marker hu0 huv.le (by linarith : v ≤ 1)
  have hmain := hprice u v hu0 hux hxv huv hwr
  have htop := (hmass.const_mul (B + η)).eventually
    (ge_mem_nhds (hmain.trans_lt (lt_add_of_pos_right _ (mul_pos hε (sub_pos.mpr huv)))))
  filter_upwards [eventually_ge_atTop 2,hs,htop,hmass.eventually (lt_mem_nhds hpos)]
    with n hn hs' htop' hm
  rw [marked_increment hn hu huv.le]
  simp only [score,one_mul,Fintype.prod_unique,markedFamily] at hs'
  refine le_trans ?_ htop'
  change 0 < mass n (markBox (band n u v) (mark n)) at hm
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_le_iff₀ (by positivity)] at hs' ⊢
  exact hs'.trans_eq (by ring)

end
end LegendreFloor.Sieve

end PrimeIntegralPart

section PrimeMarkerPart

open Finset Dyadic2k.RI IwaniecLaborde

namespace LegendreFloor.Sieve

noncomputable section

private theorem marker_band_filter (n : ℕ) :
    band n (1/8) (1/2) = (primeBand n).filter (fun p => p < n) := by
  have hz : ⌈X n ^ (1/2 : ℝ)⌉₊ = n := by
    rw [← Real.sqrt_eq_rpow, X, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity), Nat.ceil_natCast]
  ext p
  simp only [band, primeBand, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, hz]
  change (baseCutoff n ≤ p ∧ p < n) ∧ p.Prime ↔
    ((2 ≤ p ∧ p ≤ n) ∧ p.Prime ∧ n ≤ p ^ 4) ∧ p < n
  rw [baseCutoff_le_iff]
  constructor
  · rintro ⟨⟨hpow, hpn⟩, hprime⟩
    exact ⟨⟨⟨hprime.two_le, hpn.le⟩, hprime, hpow⟩, hpn⟩
  · rintro ⟨⟨_, hprime, hpow⟩, hpn⟩
    exact ⟨⟨hpow, hpn⟩, hprime⟩

private theorem marker_clear (n : ℕ) :
    Clear (baseCutoff n) (markBox (band n (1/8) (1/2)) (mark n)) := by
  intro p hp
  have hmem : p ∈ band n (1/8) (1/2) := by
    by_contra h
    exact hp (by rw [markBox_band, ite_eq_right h])
  have hprime : p.Prime := (Finset.mem_filter.mp hmem).2
  have hlow : baseCutoff n ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
  refine coprime_primorial_iff.mpr fun q hq hd => ?_
  rcases (Nat.dvd_prime hprime).mp hd with h1 | rfl
  · exact (hq.ne_one h1).elim
  · exact hlow

theorem marker_rough_filter {n : ℕ} (hn : 3 ≤ n) :
    (window n).filter (fun m => Nat.Coprime m (IwaniecLaborde.primorial (baseCutoff n))) =
      roughWindow n := by
  ext m
  simp only [roughWindow, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨hm, hc⟩
    have hm1 : m ≠ 1 := by
      have h := (Finset.mem_Ioc.mp hm).1
      have hn2 : n ≤ n^2 := by nlinarith
      omega
    exact ⟨hm, baseCutoff_le_iff.mp
      (coprime_primorial_iff.mp hc m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m))⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, coprime_primorial_iff.mpr fun p hp hd =>
      (baseCutoff_le_iff.mpr h).trans (Nat.minFac_le_of_dvd hp.two_le hd)⟩

private theorem marker_divisor_sum {n m : ℕ} (hn : 3 ≤ n) (hm : m ≠ 0) :
    divisorSum (markBox (band n (1/8) (1/2)) (mark n)) m =
      ∑ p ∈ primeBand n, if p ∣ m then mark n p else 0 := by
  let s := band n (1/8) (1/2)
  have hset : (m.divisors.filter (fun p => p ∈ s)) = s.filter (fun p => p ∣ m) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_divisors, and_comm]
    tauto
  unfold divisorSum
  simp_rw [markBox_band]
  rw [← Finset.sum_filter, hset, Finset.sum_filter]
  dsimp only [s]
  rw [marker_band_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpn : p < n
  · rw [ite_eq_left hpn]
  · have heq : p = n := le_antisymm
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 (le_of_not_gt hpn)
    have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hmark : mark n n = 0 := by
      rw [mark, div_self (Real.log_pos hnR).ne', sub_self]
    simp [heq, hmark]

theorem marker_eq_sift {n : ℕ} (hn : 3 ≤ n) :
    (∑ p ∈ primeBand n, mark n p * count n p) =
      sift n ⌈X n ^ ((1:ℝ)/8)⌉₊ (markBox (band n (1/8) (1/2)) (mark n)) := by
  classical
  change _ = sift n (baseCutoff n) _
  rw [sift_of_clear (marker_clear n) n]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, marker_rough_filter hn]
  trans ∑ m ∈ roughWindow n, ∑ p ∈ primeBand n, if p ∣ m then mark n p else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    simp [count, mul_comm]
  · refine Finset.sum_congr rfl fun m hm => ?_
    exact (marker_divisor_sum hn (window_ne_zero (Finset.mem_filter.mp hm).1)).symm

end

end LegendreFloor.Sieve

end PrimeMarkerPart

section PrimeEndpointPart

open Finset Filter IwaniecLaborde Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

private theorem rough_card {n m : ℕ} (hn : 3 ≤ n) (hm : m ∈ roughWindow n) :
    (m.primeFactors.card : ℝ) ≤ 12 := by
  have hl : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsum : (m.primeFactors.card : ℝ) * (Real.log n / 4) ≤ 3 * Real.log n := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (product_log_bound hn hm _ (Finset.Subset.refl _))
    intro p hp
    obtain ⟨hpr,hpm,hm0⟩ := Nat.mem_primeFactors.mp hp
    have hf : (1:ℝ) ≤ m.factorization p := by
      exact_mod_cast (Nat.succ_le_of_lt (hpr.factorization_pos_of_dvd hm0 hpm))
    have hle := (Finset.mem_filter.mp hm).2.trans
      (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hpr.two_le hpm) 4)
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ (p:ℝ)^4 by exact_mod_cast hle)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    nlinarith
  apply le_of_mul_le_mul_right _ hl
  linarith only [hsum]

private theorem final_marked_sift {n : ℕ} (hn : 3 ≤ n) {u : ℝ} (hu : 1/8 ≤ u) (hu' : u ≤ 1/2) :
    sift n (baseCutoff n) (markBox (band n u (1/2)) (mark n)) ≤
      count n 1 * (24 * (1/2-u)) := by
  have hn2 : 2 ≤ n := by omega
  have hc : Clear (baseCutoff n) (markBox (band n u (1/2)) (mark n)) :=
    clear_markBox.mono (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (x_gt hn2).le hu))
  rw [sift_of_clear hc]
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter, marker_rough_filter hn,
    show count n 1 = ((roughWindow n).card : ℝ) by simp [count],
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun m hm => ?_)
  unfold divisorSum
  simp_rw [markBox_band]
  rw [← Finset.sum_filter]
  let S := m.divisors.filter (fun p => p ∈ band n u (1/2))
  have hs : S ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hd,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hb).2, Nat.mem_divisors.mp hd⟩
  have hcard := (show (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) by
    exact_mod_cast Finset.card_le_card hs).trans (rough_card hn hm)
  calc
    _ ≤ ∑ _p ∈ S, (1-2*u) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mark_of_size]
      have hlow := ((mem_band_iff hn2).mp (mem_filter.mp hp).2).2.1
      linarith
    _ = (S.card : ℝ) * (1-2*u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 12 * (1-2*u) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = _ := by ring

theorem marked_endpoint (hrough : ∀ᶠ n : ℕ in atTop, L n * count n 1 ≤ 20 * (2*n:ℝ))
    {u : ℝ} (hu : 1/8 ≤ u) (hu' : u ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, markedTotal n (1/2) - markedTotal n u ≤ 480 * (1/2-u) := by
  filter_upwards [hrough,eventually_ge_atTop 3,baseL_atTop.eventually_ge_atTop 0]
    with n hrough hn hL
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [marked_increment (by omega) hu hu',div_le_iff₀ (by positivity)]
  calc
    _ ≤ L n * (count n 1 * (24 * (1/2-u))) :=
      mul_le_mul_of_nonneg_left (final_marked_sift hn hu hu') hL
    _ ≤ 20 * (2*n:ℝ) * (24 * (1/2-u)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrough (by linarith)
    _ = _ := by ring

end
end LegendreFloor.Sieve

end PrimeEndpointPart
