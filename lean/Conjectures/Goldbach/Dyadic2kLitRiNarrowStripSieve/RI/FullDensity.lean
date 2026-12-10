import Conjectures.Goldbach.ReflectedLowerTailDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SmallPrimeSieve
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.TwinLower

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open scoped Topology

open Dyadic2k.P3star (twinDefect twinFactor twinConstant twinFactor_multipliable)
open GoldbachReflectedMertens (oddPrimeProduct all_prime_mertens scaled_limit)

def goldbachEulerProduct (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesUpTo z, (1 - 1 / ((p : ℝ) - 1))

theorem goldbachEulerProduct_factorization (z : ℕ) :
    goldbachEulerProduct z = oddPrimeProduct z * ∏ p ∈ range (z + 1), twinFactor p := by
  classical
  have hset : ((range (z + 1)).filter Nat.Prime).erase 2 = oddPrimesUpTo z := by
    ext p
    simp only [oddPrimesUpTo, mem_erase, mem_filter, mem_range]
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2, Nat.odd_iff.mpr (h.2.2.eq_two_or_odd.resolve_left h.1)⟩
    · intro h
      refine ⟨?_, h.1, h.2.1⟩
      intro he
      exact (by decide : ¬ Odd (2 : ℕ)) (he ▸ h.2.2)
  have htw : (∏ p ∈ oddPrimesUpTo z, twinFactor p) = ∏ p ∈ range (z + 1), twinFactor p := by
    apply prod_subset (filter_subset _ _)
    intro p hp hnot
    have hno : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hpr, hgt⟩
      exact hnot (mem_filter.mpr ⟨hp, hpr, Nat.odd_iff.mpr (hpr.eq_two_or_odd.resolve_left (by omega))⟩)
    simp [twinFactor, twinDefect, hno]
  rw [oddPrimeProduct, hset, ← htw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  obtain ⟨_, hpr, hodd⟩ := mem_filter.mp hp
  have hp2 : 2 < p := by
    obtain ⟨m, hm⟩ := hodd
    have h := hpr.two_le
    omega
  have hr : (2 : ℝ) < p := by exact_mod_cast hp2
  rw [twinFactor, twinDefect, ite_eq_left ⟨hpr, hp2⟩]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  ring

theorem goldbachEulerProduct_log_tendsto :
    Tendsto (fun z : ℕ => Real.log (z : ℝ) * goldbachEulerProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant)) := by
  have hOdd := (scaled_limit all_prime_mertens (K := 1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hOdd' : Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    change Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct ⌊1 * (z : ℝ)⌋₊) atTop _ at hOdd
    simpa only [one_mul, Nat.floor_natCast] using hOdd
  have hRange : Tendsto (fun z : ℕ => range (z + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p, mem_range.mpr (by omega)⟩)
  have hTw : Tendsto (fun z : ℕ => ∏ p ∈ range (z + 1), twinFactor p) atTop (𝓝 twinConstant) :=
    twinFactor_multipliable.hasProd.comp hRange
  simpa only [goldbachEulerProduct_factorization, ← mul_assoc] using hOdd'.mul hTw

theorem goldbachEulerProduct_normalize {z : ℕ → ℕ} {l : ℝ} (hz : Tendsto z atTop atTop)
    (hlog : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ) / Real.log (z k : ℝ)) atTop (𝓝 l)) :
    Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ) * goldbachEulerProduct (z k)) atTop
      (𝓝 (l * (2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant))) := by
  have h := hlog.mul (goldbachEulerProduct_log_tendsto.comp hz)
  refine h.congr' ?_
  filter_upwards [hz.eventually_ge_atTop (2 : ℕ)] with k hk
  have hg : Real.log (z k : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < z k))).ne'
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, div_mul_cancel₀ _ hg]

private def ceilPowerMinusOne (s : ℝ) (k : ℕ) : ℕ := ⌈((2 ^ k : ℕ) : ℝ) ^ s⌉₊ - 1

private theorem ceilPowerMinusOne_bounds {s : ℝ} {k : ℕ} :
    (((2 ^ k : ℕ) : ℝ) ^ s) - 1 ≤ (ceilPowerMinusOne s k : ℝ) ∧
      (ceilPowerMinusOne s k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ s := by
  let h : ℝ := ((2 ^ k : ℕ) : ℝ) ^ s
  have hpos : 0 < h := by dsimp [h]; positivity
  have h1 : (1 : ℕ) ≤ ⌈h⌉₊ := Nat.lt_ceil.mpr (by simpa using hpos)
  have hcast : (ceilPowerMinusOne s k : ℝ) = (⌈h⌉₊ : ℝ) - 1 := by
    change ((⌈h⌉₊ - 1 : ℕ) : ℝ) = (⌈h⌉₊ : ℝ) - 1
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hlo := Nat.le_ceil h
  have hhi := Nat.ceil_lt_add_one hpos.le
  change h - 1 ≤ (ceilPowerMinusOne s k : ℝ) ∧ (ceilPowerMinusOne s k : ℝ) ≤ h
  rw [hcast]
  exact ⟨by linarith, by linarith⟩

private theorem ceilPowerMinusOne_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (ceilPowerMinusOne s) atTop atTop := by
  have hpow := (tendsto_rpow_atTop hs).comp dyadicCast_tendsto_atTop
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hpow.eventually_ge_atTop ((n : ℝ) + 1)] with k hk
  change (n : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) ^ s at hk
  have hh := (ceilPowerMinusOne_bounds (s := s) (k := k)).1
  exact_mod_cast (show (n : ℝ) ≤ ceilPowerMinusOne s k by linarith)

private theorem ceilPowerMinusOne_log_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => Real.log (ceilPowerMinusOne s k : ℝ) /
      Real.log ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 s) := by
  let H := fun k : ℕ => ((2 ^ k : ℕ) : ℝ)
  have htlog := Real.tendsto_log_atTop.comp dyadicCast_tendsto_atTop
  have hout : Tendsto (fun k : ℕ => Real.log 2 / Real.log (H k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htlog
  have hnear : Tendsto (fun k : ℕ => s - Real.log 2 / Real.log (H k)) atTop (𝓝 s) :=
    by simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hout
  have hpow := (tendsto_rpow_atTop hs).comp dyadicCast_tendsto_atTop
  have hevent : ∀ᶠ k : ℕ in atTop,
      s - Real.log 2 / Real.log (H k) ≤ Real.log (ceilPowerMinusOne s k : ℝ) / Real.log (H k) ∧
        Real.log (ceilPowerMinusOne s k : ℝ) / Real.log (H k) ≤ s := by
    filter_upwards [hpow.eventually_ge_atTop 2,
      dyadicCast_tendsto_atTop.eventually_gt_atTop (1 : ℝ)] with k hk hH
    change 2 ≤ H k ^ s at hk
    change 1 < H k at hH
    have hpos := zero_lt_one.trans hH
    have hlog := Real.log_pos hH
    have hlo := (ceilPowerMinusOne_bounds (s := s) (k := k)).1
    have hhi := (ceilPowerMinusOne_bounds (s := s) (k := k)).2
    have hzlo : H k ^ s / 2 ≤ (ceilPowerMinusOne s k : ℝ) := by
      change H k ^ s - 1 ≤ (ceilPowerMinusOne s k : ℝ) at hlo
      linarith
    have hzpos : (0 : ℝ) < (ceilPowerMinusOne s k : ℝ) :=
      (div_pos (Real.rpow_pos_of_pos hpos _) (by norm_num)).trans_le hzlo
    have hloglo := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hpos _) (by norm_num)) hzlo
    rw [Real.log_div (Real.rpow_pos_of_pos hpos _).ne' (by norm_num), Real.log_rpow hpos] at hloglo
    have hloghi := Real.log_le_log hzpos hhi
    rw [Real.log_rpow hpos] at hloghi
    constructor
    · apply (le_div_iff₀ hlog).mpr
      rwa [sub_mul, div_mul_cancel₀ _ hlog.ne']
    · exact (div_le_iff₀ hlog).mpr hloghi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hnear tendsto_const_nhds
    (hevent.mono (fun _ h => h.1)) (hevent.mono (fun _ h => h.2))

theorem goldbachEulerProduct_cutoffLo_tendsto :
    Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ) * goldbachEulerProduct (cutoffLo k - 1)) atTop
      (𝓝 ((2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant) / a)) := by
  have ha : 0 < a := by norm_num [a]
  have h := (ceilPowerMinusOne_log_ratio ha).inv₀ ha.ne'
  have h' : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ) /
      Real.log (ceilPowerMinusOne a k : ℝ)) atTop (𝓝 a⁻¹) := by
    simpa only [inv_div] using h
  change Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ) * goldbachEulerProduct (ceilPowerMinusOne a k))
    atTop _
  have hmain := goldbachEulerProduct_normalize (ceilPowerMinusOne_tendsto ha) h'
  simpa only [div_eq_mul_inv, mul_comm a⁻¹] using hmain

end
end Dyadic2k.RI
