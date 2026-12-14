import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack53
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack58
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack60

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 61 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/TraceSameMixed.lean (this project)
section
namespace BlueMod.Exc

open Filter Topology
open Erdos287.BesselTransform (LogTest)

theorem trace_same_mixed (R m j : ℕ) (Y : ℝ) (g : LogTest Y) (hR : 2 ≤ R) (hm : 0 < m) (hj : 0 < j)
    (hY : 1 ≤ Y) :
    Tendsto (fun U : ℕ => holoTerm R m 1 Y g j - maassTerm R m 1 Y g U j) atTop
      (𝓝 (sgnC 1 * geomOne R m 1 (Real.exp (-10) / Y) g.physical j)) := by
  have hR0 : 0 < R := by omega
  have hR1 : R ≠ 1 := by omega
  have : NeZero (R * 1) := ⟨by omega⟩
  have hY0 : 0 < Y := by linarith
  have ht := Erdos287.KuznetsovRadial.nAtive_sameSign_mixed_trace (frickeData R) (by omega : 1 < R)
    Nat.one_pos hm hj g hY
  have hd := dict_mixed R m j 1 (j : ℤ) hR0 (by exact_mod_cast hm.ne') (by exact_mod_cast hj.ne')
    (Or.inl rfl) (by ring) (div_pos (Real.exp_pos (-10)) hY0) g.physical
  have key : Erdos287.DoubleHeight.mixedPhysicalGeometricSum (n := (m : ℤ)) (m := ((j : ℕ) : ℤ)) hR0
      Nat.one_pos (by exact_mod_cast hm.ne') (by exact_mod_cast hj.ne')
      (div_pos (Real.exp_pos (-10)) hY0) g.physical =
      sgnC 1 * geomOne R m 1 (Real.exp (-10) / Y) g.physical j := by
    rw [hd]
    simp [sgnC]
  rw [← key]
  refine ht.congr fun U => ?_
  rw [holoTerm, dif_pos (show 0 < R ∧ (1 : ℤ) = 1 from ⟨hR0, rfl⟩), if_neg hR1, maassTerm,
    dif_pos (show 0 < R ∧ 0 < m ∧ 0 < j from ⟨hR0, hm, hj⟩), if_pos rfl, if_neg hR1]
  rfl

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/TraceSameOrd.lean (this project)
section
namespace BlueMod.Exc

open Filter Topology
open Erdos287.BesselTransform (LogTest)

theorem trace_same_ord (m j : ℕ) (Y : ℝ) (g : LogTest Y) (hm : 0 < m) (hj : 0 < j) (hY : 1 ≤ Y) :
    Tendsto (fun U : ℕ => holoTerm 1 m 1 Y g j - maassTerm 1 m 1 Y g U j) atTop
      (𝓝 (sgnC 1 * geomOne 1 m 1 (Real.exp (-10) / Y) g.physical j)) := by
  have hY0 : 0 < Y := by linarith
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hjz : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  have ht := Erdos287.KuznetsovRadial.nAtive_sameSign_ordinary_trace (N := 1) Nat.one_pos hm hj g hY
  have hd := dict_ord m j 1 (j : ℤ) hmz hjz (Or.inl rfl) (by ring)
    (div_pos (Real.exp_pos (-10)) hY0) g.physical
  have key : Erdos287.KuznetsovRadial.ordinaryPhysicalGeometricSum (n := (m : ℤ)) (m := (j : ℤ)) 1
      hmz hjz (div_pos (Real.exp_pos (-10)) hY0) g.physical =
      sgnC 1 * geomOne 1 m 1 (Real.exp (-10) / Y) g.physical j := by
    rw [hd]; simp [sgnC]
  rw [← key]
  refine ht.congr fun U => ?_
  have hh : holoTerm 1 m 1 Y g j = Erdos287.KuznetsovRadial.neumannHolomorphicSpectrum g 1 m j := by
    unfold holoTerm
    rw [dif_pos ⟨Nat.one_pos, rfl⟩, if_pos rfl]
    rfl
  have hM : maassTerm 1 m 1 Y g U j =
      Erdos287.KuznetsovRadial.sameSignOrdinaryMaassBandPairing Nat.one_pos (U : ℝ) g m j hm hj := by
    unfold maassTerm
    rw [dif_pos (show 0 < 1 ∧ 0 < m ∧ 0 < j from ⟨Nat.one_pos, hm, hj⟩), if_pos rfl, if_pos rfl]
    rfl
  rw [hh, hM]

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/Trace.lean (this project)
section
namespace BlueMod.Exc

open Filter Topology
open Erdos287.BesselTransform (LogTest)

lemma trace_column (R m : ℕ) (s : ℤ) (Y : ℝ) (g : LogTest Y) (j : ℕ) (hR : 0 < R) (hm : 0 < m)
    (hj : 0 < j) (hs : s = 1 ∨ s = -1) (hY : 1 ≤ Y) :
    Tendsto (fun U : ℕ => holoTerm R m s Y g j - maassTerm R m s Y g U j) atTop
      (𝓝 (sgnC s * geomOne R m s (Real.exp (-10) / Y) g.physical j)) := by
  rcases hs with rfl | rfl
  · rcases Nat.lt_or_ge R 2 with h | h
    · obtain rfl : R = 1 := by omega
      exact trace_same_ord m j Y g hm hj hY
    · exact trace_same_mixed R m j Y g h hm hj hY
  · rcases Nat.lt_or_ge R 2 with h | h
    · obtain rfl : R = 1 := by omega
      exact trace_opp_ord m j Y g hm hj hY
    · exact trace_opp_mixed R m j Y g h hm hj hY

theorem trace_assemble (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (l : ℝ) (φ : ℝ → ℂ) (c : ℂ)
    (h : ℕ → ℂ) (M : ℕ → ℕ → ℂ)
    (hcol : ∀ j ∈ Jd J, Tendsto (fun U : ℕ => h j - M U j) atTop (𝓝 (c * geomOne R m s l φ j))) :
    Tendsto (fun U : ℕ => ∑ j ∈ Jd J, β j * h j - ∑ j ∈ Jd J, β j * M U j) atTop
      (𝓝 (c * geomSumL R m s J l φ β)) := by
  have hsum := tendsto_finsetSum (Jd J) fun j hj => (hcol j hj).const_mul (β j)
  have hL : c * geomSumL R m s J l φ β = ∑ j ∈ Jd J, β j * (c * geomOne R m s l φ j) := by
    rw [geomSumL_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine hsum.congr fun U => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem b_trace : KuzTrace repoSpecData := by
  intro R m s J β Y g hpt
  obtain ⟨hR, hm, -, hs, hY⟩ := hpt
  exact trace_assemble R m s J β (Real.exp (-10) / Y) g.physical (sgnC s) (holoTerm R m s Y g)
    (fun U j => maassTerm R m s Y g U j) fun j hj =>
      trace_column R m s Y g j hR hm (by have := (Finset.mem_Ioc.mp hj).1; omega) hs hY

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/BridgeOpp.lean (this project)
section
namespace BlueMod.CRK

open Filter MeasureTheory
open scoped Topology
open Erdos287.KuznetsovRadial (bandLaplacian operatorCoordinate)


set_option maxHeartbeats 800000 in
lemma compactSpace_spectrum_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) : CompactSpace (spectrum ℝ M) := inferInstance

set_option maxHeartbeats 800000 in
noncomputable def crkFamily {a b : ℝ} (g : WinTest a b) : Exc.MultFamily :=
  fun hN U => @crkOppProfile _ _ (compactSpace_spectrum_real (bandLaplacian hN U))
    (operatorCoordinate (bandLaplacian hN U)) g.physical

set_option maxHeartbeats 800000 in
lemma sgnC_neg_one : Exc.sgnC (-1) = ((2 / Real.pi : ℝ) : ℂ) := by
  unfold Exc.sgnC
  rw [if_neg (by decide)]

set_option maxHeartbeats 800000 in
theorem crkOpp_column_ord {m j : ℕ} (hm : 0 < m) (hj : 0 < j) {a b : ℝ} (ha : 0 < a)
    (g : WinTest a b) :
    Tendsto (fun U : ℕ => Exc.oppTermF (crkFamily g) 1 m U j) atTop
      (𝓝 (((2 / Real.pi : ℝ) : ℂ) * Exc.geomOne 1 m (-1) a g.physical j)) := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hjz : -(j : ℤ) < 0 := by
    have : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
    omega
  have ht := crkOpp_ordinary_trace_win Nat.one_pos hmz hjz ha g
  rw [Exc.dict_ord m j (-1) (-(j : ℤ)) (ne_of_gt hmz) (ne_of_lt hjz) (Or.inr rfl) (by ring) ha
    g.physical] at ht
  refine ht.congr (fun U => ?_)
  have h : 0 < 1 ∧ 0 < m ∧ 0 < j := ⟨Nat.one_pos, hm, hj⟩
  unfold Exc.oppTermF
  rw [dif_pos h, if_pos rfl]
  rfl

set_option maxHeartbeats 800000 in
theorem crkOpp_column_mixed {R m j : ℕ} (hR : 1 < R) (hm : 0 < m) (hj : 0 < j) {a b : ℝ}
    (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun U : ℕ => Exc.oppTermF (crkFamily g) R m U j) atTop
      (𝓝 (((2 / Real.pi : ℝ) : ℂ) * Exc.geomOne R m (-1) a g.physical j)) := by
  have hR0 : 0 < R := by omega
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hjz : -(j : ℤ) < 0 := by
    have : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
    omega
  have ht := crkOpp_mixed_trace_win (Exc.frickeData R) hR Nat.one_pos hmz hjz ha g
  rw [Exc.dict_mixed R m j (-1) (-(j : ℤ)) hR0 (ne_of_gt hmz) (ne_of_lt hjz) (Or.inr rfl) (by ring)
    ha g.physical] at ht
  refine ht.congr (fun U => ?_)
  have h : 0 < R ∧ 0 < m ∧ 0 < j := ⟨hR0, hm, hj⟩
  unfold Exc.oppTermF
  rw [dif_pos h, if_neg (by omega)]
  rfl

set_option maxHeartbeats 800000 in
theorem crkOpp_column {R m j : ℕ} (hR : 0 < R) (hm : 0 < m) (hj : 0 < j) {a b : ℝ}
    (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun U : ℕ => Exc.oppTermF (crkFamily g) R m U j) atTop
      (𝓝 (((2 / Real.pi : ℝ) : ℂ) * Exc.geomOne R m (-1) a g.physical j)) := by
  rcases Nat.lt_or_ge 1 R with h1 | h1
  · exact crkOpp_column_mixed h1 hm hj ha g
  · obtain rfl : R = 1 := by omega
    exact crkOpp_column_ord hm hj ha g

set_option maxHeartbeats 800000 in
theorem crk_trace_opp (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b)
    (hR : 0 < R) (hm : 0 < m) (ha : 0 < a) :
    Tendsto (fun U : ℕ => ∑ j ∈ Jd J, β j * (0 : ℂ) -
        ∑ j ∈ Jd J, β j * (-Exc.oppTermF (crkFamily g) R m U j)) atTop
      (𝓝 (Exc.sgnC (-1) * Exc.geomSumL R m (-1) J a g.physical β)) := by
  apply Exc.trace_assemble R m (-1) J β a g.physical (Exc.sgnC (-1)) (fun _ => 0)
    (fun U j => -Exc.oppTermF (crkFamily g) R m U j)
  intro j hj
  have hj0 : 0 < j := by have := (Finset.mem_Ioc.mp hj).1; omega
  rw [sgnC_neg_one]
  refine (crkOpp_column hR hm hj0 ha g).congr (fun U => ?_)
  ring

end BlueMod.CRK
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceExceptional.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
lemma sameSignVolterraKTransform_neg_order {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ν : ℂ) :
    sameSignVolterraKTransform g hY (-ν) = sameSignVolterraKTransform g hY ν := by
  unfold sameSignVolterraKTransform
  simp only [BesselTransform.K_neg_order]

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_exceptional_pos {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    sameSignVolterraKTransform g hY (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  have ht : (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
  have ho : 2 * Complex.I * ((r : ℂ) * Complex.I) = -(((2 * r : ℝ) : ℂ)) := by
    push_cast
    linear_combination (2 * (r : ℂ)) * Complex.I_sq
  have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) ∈ BesselConnection.orderStrip := by
    rw [ho]
    change -(1 / 2 : ℝ) < (-(((2 * r : ℝ) : ℂ))).re ∧ (-(((2 * r : ℝ) : ℂ))).re < 1 / 2
    simp only [Complex.neg_re, Complex.ofReal_re]
    constructor <;> linarith
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * ((r : ℂ) * Complex.I))) ≠ 0 := by
    have hp : 0 < Real.sin (2 * Real.pi * r) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (by nlinarith [Real.pi_pos])
    rw [ho, show (Real.pi : ℂ) * -(((2 * r : ℝ) : ℂ)) =
      ((-(2 * Real.pi * r) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.ne')
  have hh := sameSignVolterraKTransform_eq_nAtiveDI g hY ht hν hs
  rw [ho, sameSignVolterraKTransform_neg_order] at hh
  have hd : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = (((Real.pi * r : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
  simpa only [hd] using hh

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_exceptional {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (7 : ℝ) / 64) :
    sameSignVolterraKTransform g hY (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · have hz : r = 0 := h.symm
    subst r
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Real.cosh_zero, Real.cos_zero,
      Complex.ofReal_one] using sameSignVolterraKTransform_eq_regular g hY 0
  · exact sameSignVolterraKTransform_eq_exceptional_pos g _ h (by linarith)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceFullStrip.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_nAtiveDI_fullStrip {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {t : ℂ} (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ nAtiveSourceOrderStrip) :
    sameSignVolterraKTransform g hY (2 * Complex.I * t) =
      -sameSignTransform g.physical t / (2 * Complex.cosh ((Real.pi : ℂ) * t)) := by
  rw [sameSignVolterraKTransform_eq_orderSource g hY hν]
  have hd := sameSignTransform_eq_neg_complexOrderSource_fullStrip g hY ht hν
  have he : complexOrderSource g (2 * Complex.I * t) = -sameSignTransform g.physical t := by
    linear_combination hd
  rw [he, show (Real.pi : ℂ) * (2 * Complex.I * t) / 2 = ((Real.pi : ℂ) * t) * Complex.I by ring,
    Complex.cos_mul_I]
  ring

set_option maxHeartbeats 800000 in
theorem sameSignVolterraKTransform_eq_exceptional_full {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 2) :
    sameSignVolterraKTransform g hY (((2 * r : ℝ) : ℂ)) =
      -sameSignTransform g.physical ((r : ℂ) * Complex.I) / (2 * (Real.cos (Real.pi * r) : ℂ)) := by
  rcases eq_or_lt_of_le hr with h | h
  · have hz : r = 0 := h.symm
    subst r
    simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Real.cosh_zero, Real.cos_zero,
      Complex.ofReal_one] using sameSignVolterraKTransform_eq_regular g hY 0
  · have ht : (r : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') Complex.I_ne_zero
    have ho : 2 * Complex.I * ((r : ℂ) * Complex.I) = -(((2 * r : ℝ) : ℂ)) := by
      push_cast
      linear_combination (2 * (r : ℂ)) * Complex.I_sq
    have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) ∈ nAtiveSourceOrderStrip := by
      rw [ho]
      change |(-(((2 * r : ℝ) : ℂ))).re| < 1
      rw [Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
      linarith
    have hh := sameSignVolterraKTransform_eq_nAtiveDI_fullStrip g hY ht hν
    rw [ho, sameSignVolterraKTransform_neg_order] at hh
    have hd : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
      rw [show (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = (((Real.pi * r : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.cosh_mul_I, ← Complex.ofReal_cos]
    simpa only [hd] using hh

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignPositiveMultiplier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.SpectralResolution Erdos287.BesselTransform
  Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
def sameSignPositiveMultiplier {Y Y' : ℝ} (g : WinTest Y Y') (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then
    sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
  else
    sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

set_option maxHeartbeats 800000 in
theorem sameSignSource_eq_neg_positiveMultiplier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {e : ℝ} (he : 0 < e) :
    2 * sameSignVolterraKTransform g hY (2 * spectralOrder e) =
      -sameSignPositiveMultiplier g e := by
  by_cases h : 1 / 4 ≤ e
  · rw [sameSignPositiveMultiplier, if_pos h, spectralOrder_of_ge h]
    have ho : 2 * ((Real.sqrt (e - 1 / 4) : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sqrt (e - 1 / 4) : ℂ) := by ring
    rw [ho, sameSignVolterraKTransform_eq_regular g hY]
    ring

  · have hle : e ≤ 1 / 4 := (lt_of_not_ge h).le
    have hs : Real.sqrt (1 / 4 - e) < 1 / 2 := by
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr hle), Real.sqrt_nonneg (1 / 4 - e)]
    rw [sameSignPositiveMultiplier, if_neg h, spectralOrder_of_le hle]
    have ho : 2 * (Real.sqrt (1 / 4 - e) : ℂ) =
        (((2 * Real.sqrt (1 / 4 - e) : ℝ) : ℂ)) := by push_cast; rfl
    rw [ho, sameSignVolterraKTransform_eq_exceptional_full g hY (Real.sqrt_nonneg _) hs]
    ring

section Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
theorem sameSignSource_matrix_eq_negativeDI (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (u v : H)
    (hu : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM u, 0 < (t : ℝ))
    (hv : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM v, 0 < (t : ℝ)) :
    spectrumMatrixSpectralIntegral M hM
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ))) u v =
      spectrumMatrixSpectralIntegral M hM (fun t => -sameSignPositiveMultiplier g (t : ℝ)) u v := by
  apply spectrumMatrixSpectralIntegral_congr_ae_pair
  · filter_upwards [hu] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht
  · filter_upwards [hv] with t ht
    exact sameSignSource_eq_neg_positiveMultiplier g hY ht

end Matrix

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedMaassBand.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
def sameSignMixedMaassBandPairing {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y Y' : ℝ} (g : WinTest Y Y')
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (CuspTransport.unitary w hu
      (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
    (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne'))

set_option maxHeartbeats 800000 in
lemma sameSignMixedSourceMatrix_eq_neg {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w hu
        (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne')) =
      -sameSignMixedMaassBandPairing w hu hv U g n m hn hm := by
  let hN := Nat.mul_pos hu hv
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := bandRadialCoefficient_scalar_positive hN U (m : ℤ) hm0
  have h₂ := bandRadialCoefficient_scalar_positive hN U (n : ℤ) hn0
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U)
    _ (bandRadialCoefficient_projection hN U (m : ℤ) hm0)
  change scalarMeasure (bandLaplacian hN U) _
      (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)) =
    scalarMeasure (bandLaplacian hN U) _ (bandRadialCoefficient hN U (m : ℤ) hm0) at hmeasure
  have hpos : ∀ᵐ t : spectrum ℝ (bandLaplacian hN U)
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0)), 0 < (t : ℝ) := by
    rw [hmeasure]
    exact h₁
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) g hY
    (CuspTransport.unitary w hu (bandRadialCoefficient hN U (m : ℤ) hm0))
    (bandRadialCoefficient hN U (n : ℤ) hn0) hpos h₂
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedSourceTrace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
theorem nAtiveDI_mixed_sameSign_source_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    {Y Y' R : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_gt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ)))
          (cutoffVolterraSource g hY R))
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_gt hm)
        (Real.exp_pos (-2 * R)) (sameSignVolterraTransform (cutoffVolterraSource g hY R)))) := by
  let hu0 : 0 < u := by omega
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlU : Real.exp (-2 * R) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have hφ := cutoffVolterraSource_contDiff g hY hR0
  have hcut : ∀ P, cutoffVolterraSource g hY R P ≠ 0 →
      Real.exp (-2 * R) ≤ P ∧ P ≤ Real.exp (2 * R) :=
    fun P hP => cutoffVolterraSource_support g hY hR0 hP
  exact sameSignSource_mixed_singleton_di_tendsto_of_cutoff_trace w hu0 hv n m
    (ne_of_gt hn) (ne_of_gt hm) g hY hR
    (mixedSameSignCutoffGeometricSum hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      (Real.exp_pos (-2 * R)) (cutoffVolterraSource g hY R))
    (mixedPhysicalGeometricSum hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      (Real.exp_pos (-2 * R)) (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    (fun D hD => nAtiveDI_mixed_sameSign_cutoff_trace w hu hv hn hm hφ
      (Real.exp_pos (-2 * R)) hlU (zero_lt_one.trans_le hD) hcut)
    (mixedSameSignCutoffGeometricSum_tendsto hu0 hv (ne_of_gt hn) (ne_of_gt hm)
      hφ (Real.exp_pos (-2 * R)) hcut)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignSourceMatrixLimits.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixedDiBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y Y' R : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (hR : 1 ≤ R)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedDiBandPairing w hu hv U I J a b hn0 hm0 (cutoffVolterraSource g hY R) -
      mixedDiBandPairing w hu hv T I J a b hn0 hm0 (cutoffVolterraSource g hY R)‖ ^ 2 ≤
      ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hφ := (cutoffVolterraSource_contDiff g hY hR0).continuous
  have hcut : ∀ x, cutoffVolterraSource g hY R x ≠ 0 →
      Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
    fun x hx => cutoffVolterraSource_support g hY hR0 hx
  have h₁ := mixedCutoffBandPairing_tendsto w hu hv U I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  have h₂ := mixedCutoffBandPairing_tendsto w hu hv T I J a b hn0 hm0 hφ (Real.exp_pos _) hcut
  apply le_of_tendsto ((h₁.sub h₂).norm.pow 2)
  filter_upwards [eventually_ge_atTop 1] with D hD
  exact sameSignSource_mixedCutoffBandPairing_uniform_tail w hu hv hT hTU g hY hR hD
    I J a b hP hQ hn0 hm0 hnP hmQ

set_option maxHeartbeats 800000 in
def sameSignSourceMixedMatrixPairing (U : ℝ) {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
    (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0))
    (bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0)

set_option maxHeartbeats 800000 in
theorem sameSignSource_mixedMatrixPairing_tendsto_of_source_trace
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ R, 1 ≤ R → Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ)
      I J a b hn0 hm0 (cutoffVolterraSource g hY R)) atTop (𝓝 (G R)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => sameSignSourceMixedMatrixPairing w hu hv (j : ℝ) g hY I J a b hn0 hm0)
      atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let tail : ℕ → ℝ := fun j =>
    ((sameSignCutoffFifthBudget g hY / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 ∘ cutoffVolterraSource g hY)
    (fun j : ℕ => sameSignSourceMixedMatrixPairing w hu hv (j : ℝ) g hY I J a b hn0 hm0) G L tail 1
  · intro j
    exact sameSignSource_mixed_band_columns_tendsto w hu hv (by positivity : (0 : ℝ) ≤ j)
      g hY I J (fun n => conj (a n)) (fun m => conj (b m)) hn0 hm0
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := sameSignCutoffFifthBudget g hY)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [tail, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk R hR
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact sameSignSource_mixedDiBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hR I J a b hP hQ hn0 hm0 hnP hmQ

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedMatrixTrace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology ComplexConjugate


set_option maxHeartbeats 800000 in
theorem nAtive_sameSign_mixed_source_matrix_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Tendsto (fun j : ℕ => spectrumMatrixSpectralIntegral
      (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (by exact_mod_cast hm.ne')))
      (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (by exact_mod_cast hn.ne')))
      atTop (𝓝 (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
        (fun x => g.physical x - neumannProjection g x) q)) := by
  classical
  let hu0 : 0 < u := by omega
  let hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  let hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnI : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hn0
  have hmI : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    exact hm0
  have hnP : (0 : ℝ) < n := by exact_mod_cast hn
  have hmP : (0 : ℝ) < m := by exact_mod_cast hm
  have hboundn : ∀ k ∈ ({(n : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have hboundm : ∀ k ∈ ({(m : ℤ)} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    simp only [Int.natAbs_natCast]
    linarith
  have ht := sameSignSource_mixedMatrixPairing_tendsto_of_source_trace w hu0 hv g hY
    {(m : ℤ)} {(n : ℤ)} (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn
    (fun R : ℝ => mixedPhysicalGeometricSum hu0 hv hn0 hm0 (Real.exp_pos (-2 * R))
      (sameSignVolterraTransform (cutoffVolterraSource g hY R)))
    (∑' q : MixedModulus u v, mixedLinearGeometricTerm n m
      (fun x => g.physical x - neumannProjection g x) q)
    (fun R hR => by
      simpa only [mixedDiBandPairing, map_one,
        bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
        bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using
          nAtiveDI_mixed_sameSign_source_cutoff_trace w hu hv
            (by exact_mod_cast hn : (0 : ℤ) < n) (by exact_mod_cast hm : (0 : ℤ) < m) g hY hR)
    (mixed_source_geometry_tendsto hu0 hv hn hm g hY)
  simpa only [sameSignSourceMixedMatrixPairing, map_one,
    bandCoefficientVector_singleton _ _ (m : ℤ) hm0 hmI,
    bandCoefficientVector_singleton _ _ (n : ℤ) hn0 hnI] using ht

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignMixedTrace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.HolomorphicPoincare Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.BesselTransform
  Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
theorem nAtive_sameSign_mixed_trace {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 1 < u) (hv : 0 < v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Tendsto (fun j : ℕ => DoubleHeight.mixedNeumannHolomorphicSpectrum w (by omega : 0 < u) g n m -
      sameSignMixedMaassBandPairing w (by omega : 0 < u) hv (j : ℝ) g n m hn hm) atTop
      (𝓝 (mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) (by omega : 0 < u) hv
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') ha g.physical)) := by
  let hu0 : 0 < u := by omega
  have ht := (nAtive_sameSign_mixed_source_matrix_trace w hu hv hn hm g ha).const_add
    (DoubleHeight.mixedNeumannHolomorphicSpectrum w hu0 g n m)
  simp_rw [sameSignMixedSourceMatrix_eq_neg w hu0 hv _ g ha n m hn hm] at ht
  rw [mixed_neumann_complement_geometry_eq w hu hv g ha hn hm] at ht
  have hc (x y : ℂ) : x + (y - x) = y := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrdinaryTrace.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287 Erdos287.DoubleHeight Erdos287.MaassPoincare
  Erdos287.SpectralResolution Erdos287.SpectralProbe Erdos287.BesselTransform Erdos287.KuznetsovRadial
open BlueMod.CRK (WinTest)
open scoped Topology


set_option maxHeartbeats 800000 in
def sameSignOrdinaryMaassBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y Y' : ℝ} (g : WinTest Y Y')
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun t => sameSignPositiveMultiplier g (t : ℝ))
    (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))

set_option maxHeartbeats 800000 in
lemma sameSignOrdinarySourceMatrix_eq_neg {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (fun t => 2 * sameSignVolterraKTransform g hY (2 * spectralOrder (t : ℝ)))
      (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
      (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne')) =
      -sameSignOrdinaryMaassBandPairing hN U g n m hn hm := by
  have he := sameSignSource_matrix_eq_negativeDI (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) g hY
    (bandRadialCoefficient hN U (m : ℤ) (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U (n : ℤ) (by exact_mod_cast hn.ne'))
    (bandRadialCoefficient_scalar_positive hN U _ _) (bandRadialCoefficient_scalar_positive hN U _ _)
  exact he.trans (spectrumMatrixSpectralIntegral_neg (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) (fun t => sameSignPositiveMultiplier g (t : ℝ)) _ _)

set_option maxHeartbeats 800000 in
theorem nAtive_sameSign_ordinary_trace {N : ℕ} [NeZero N] (hN : 0 < N)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Tendsto (fun j : ℕ => neumannHolomorphicSpectrum g N n m -
      sameSignOrdinaryMaassBandPairing hN (j : ℝ) g n m hn hm) atTop
      (𝓝 (ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) N
        (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') ha g.physical)) := by
  have ht := (nAtive_sameSign_ordinary_source_matrix_trace hN hn hm g ha).const_add
    (neumannHolomorphicSpectrum g N n m)
  simp_rw [sameSignOrdinarySourceMatrix_eq_neg hN _ g ha n m hn hm] at ht
  rw [ordinary_neumann_complement_geometry_eq g ha hn hm] at ht
  have hc (x y : ℂ) : x + (y - x) = y := by ring
  rw [hc] at ht
  simpa only [sub_eq_add_neg] using ht

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseMaassMult.lean (this project)
section
namespace BlueMod.FI.InvMaass

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BlueMod.CRK (WinTest c4Const)
open Erdos287.BesselTransform (sameSignTransform sameSignKernel sameSignKernelSlabBudget
  sameSignKernelSlabBudget_nonneg norm_sameSignKernel_slab continuousAt_sameSignKernel_zero_pos
  continuousAt_sameSignKernel_nonzero_pos)


set_option maxHeartbeats 800000 in
lemma contKer {x : ℝ} (hx : 0 < x) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (1 / 4) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero_pos hx
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hsin : 0 < Real.sin (Real.pi * r.val) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hrpos)
        (mul_lt_of_lt_one_right Real.pi_pos (by linarith [r.property.2]))
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsin.ne') Complex.I_ne_zero
    exact (continuousAt_sameSignKernel_nonzero_pos hx
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hs).comp
        (f := fun s : Icc (0 : ℝ) (1 / 4) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

set_option maxHeartbeats 800000 in
theorem contExc {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) =>
      sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [BlueMod.SearsW.BesselTransform.sameSignTransform_eq_logIntegral]
  let C := c4Const a b + sameSignKernelSlabBudget a b
  have hc4 := BlueMod.SearsW.BesselTransform.c4Const_nonneg a b
  have hS := sameSignKernelSlabBudget_nonneg a b
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using
        BlueMod.SearsW.BesselTransform.aestronglyMeasurable_sameSignKernel_zero g
    · exact (BlueMod.SearsW.BesselTransform.integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · have hh := norm_sameSignKernel_slab ha ⟨hw.1, hw.2⟩ 0
        simp only [hr, Complex.ofReal_zero, zero_mul] at hh ⊢
        dsimp only [C]
        linarith
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := (BlueMod.CRK.norm_sameSignKernel_exc_le (Real.exp_pos u) hpos
          r.property.2).trans (BlueMod.CRK.jDerivBudget_le_window ha ⟨hw.1, hw.2⟩)
        dsimp only [C]
        linarith
  · exact g.integrable.norm.const_mul _
  · apply Eventually.of_forall
    intro u
    exact (contKer (Real.exp_pos u)).mul continuous_const

set_option maxHeartbeats 800000 in
def tb (f : ℝ → ℂ) (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then
    sameSignTransform f (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
  else
    sameSignTransform f ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

set_option maxHeartbeats 800000 in
def tb1 (f : ℝ → ℂ) (e : ℝ) : ℂ :=
  sameSignTransform f (Real.sqrt (e - 1 / 4) : ℂ) / (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)

set_option maxHeartbeats 800000 in
def tb2 (f : ℝ → ℂ) (e : ℝ) : ℂ :=
  sameSignTransform f ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
    (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

set_option maxHeartbeats 800000 in
lemma tb_eq (f : ℝ → ℂ) (e : ℝ) : tb f e = tb1 f e + tb2 f e - sameSignTransform f 0 := by
  unfold tb tb1 tb2
  split_ifs with h
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : 1 / 4 - e ≤ 0)]
    simp
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : e - 1 / 4 ≤ 0)]
    simp

set_option maxHeartbeats 800000 in
lemma cont_tb1 {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : Continuous (tb1 g.physical) := by
  unfold tb1
  have hs : Continuous (fun e : ℝ => Real.sqrt (e - 1 / 4)) :=
    Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  apply Continuous.div
  · exact (BlueMod.SearsW.BesselTransform.continuous_sameSignTransform_real g ha).comp hs
  · exact Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul hs))
  · intro e
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

set_option maxHeartbeats 800000 in
lemma sqrt_le_quarter {e : ℝ} (he : 3 / 16 ≤ e) : Real.sqrt (1 / 4 - e) ≤ 1 / 4 := by
  rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

set_option maxHeartbeats 800000 in
lemma cos_exc_pos {e : ℝ} (he : 3 / 16 ≤ e) : 0 < Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) := by
  have h1 := sqrt_le_quarter he
  have h0 := Real.sqrt_nonneg (1 / 4 - e)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

set_option maxHeartbeats 800000 in
lemma contOn_tb2 {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ContinuousOn (tb2 g.physical) (Ici (3 / 16)) := by
  unfold tb2
  have hnum : ContinuousOn (fun e : ℝ => sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I))
      (Ici (3 / 16)) := by
    rw [continuousOn_iff_continuous_restrict]
    have hm : Continuous (fun e : Ici (3 / 16 : ℝ) =>
        (⟨Real.sqrt (1 / 4 - e.val), Real.sqrt_nonneg _, sqrt_le_quarter e.property⟩ :
          Icc (0 : ℝ) (1 / 4))) :=
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)).subtype_mk _
    exact (contExc g ha).comp hm
  apply ContinuousOn.div hnum
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))))).continuousOn
  · intro e he
    exact Complex.ofReal_ne_zero.mpr (cos_exc_pos he).ne'

set_option maxHeartbeats 800000 in
theorem contOn_tb {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ContinuousOn (tb g.physical) (Ici (3 / 16)) := by
  have h : tb g.physical = fun e => tb1 g.physical e + tb2 g.physical e - sameSignTransform g.physical 0 :=
    funext (tb_eq g.physical)
  rw [h]
  exact ((cont_tb1 g ha).continuousOn.add (contOn_tb2 g ha)).sub continuousOn_const

set_option maxHeartbeats 800000 in
def Inu (f : ℝ → ℂ) (ν : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (Complex.besselJ ν (x : ℂ) - Complex.besselJ (-ν) (x : ℂ)) * (f x / (x : ℂ))

set_option maxHeartbeats 800000 in
lemma Inu_neg (f : ℝ → ℂ) (ν : ℂ) : Inu f (-ν) = -Inu f ν := by
  unfold Inu
  rw [← integral_neg]
  congr 1
  funext x
  rw [neg_neg]
  ring

set_option maxHeartbeats 800000 in
lemma multSame0_eq_Inu (f : ℝ → ℂ) (e : ℝ) :
    multSame0 f e = 2 * ((Complex.sin ((Real.pi : ℂ) * (2 * ((thpar e : ℂ) + (tpar e : ℂ) * Complex.I))))⁻¹ *
      Inu f (2 * ((thpar e : ℂ) + (tpar e : ℂ) * Complex.I))) := by
  unfold multSame0
  simp only []
  congr 1
  rw [Inu, ← integral_const_mul]
  congr 1
  funext x
  ring

set_option maxHeartbeats 800000 in
lemma sST_eq_Inu (f : ℝ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    sameSignTransform f t = (Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) *
      ((2 * Complex.I)⁻¹ * Inu f (2 * Complex.I * t)) := by
  rw [sameSignTransform, if_neg ht]
  congr 1
  rw [Inu, ← integral_const_mul]
  congr 1
  funext x
  rw [show -2 * Complex.I * t = -(2 * Complex.I * t) by ring]
  ring

set_option maxHeartbeats 800000 in
theorem multSame0_eq (f : ℝ → ℂ) {e : ℝ} (he : 3 / 16 ≤ e) (he' : e ≠ 1 / 4) :
    multSame0 f e = (2 / Real.pi : ℂ) * tb f e := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [multSame0_eq_Inu]
  unfold tb
  rcases lt_or_gt_of_ne he' with hlt | hgt
  ·
    rw [if_neg (by linarith)]
    set θ := Real.sqrt (1 / 4 - e) with hθ
    have hθpos : 0 < θ := Real.sqrt_pos.mpr (by linarith)
    have hθle : θ ≤ 1 / 4 := sqrt_le_quarter he
    have htp : tpar e = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
    have hth : thpar e = θ := rfl
    rw [htp, hth]
    have hne : (θ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hθpos.ne') Complex.I_ne_zero
    rw [sST_eq_Inu f hne, show 2 * Complex.I * ((θ : ℂ) * Complex.I) = -(2 * (θ : ℂ)) by
      rw [show 2 * Complex.I * ((θ : ℂ) * Complex.I) = 2 * (θ : ℂ) * (Complex.I * Complex.I) by ring,
        Complex.I_mul_I]; ring, Inu_neg,
      show (2 * ((θ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = 2 * (θ : ℂ) by push_cast; ring]
    have hsin : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθpos)
        (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
    have hcos := cos_exc_pos he
    rw [← hθ] at hcos
    have hS : Complex.sinh ((Real.pi : ℂ) * ((θ : ℂ) * Complex.I)) =
        (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    have hS2 : Complex.sin ((Real.pi : ℂ) * (2 * (θ : ℂ))) =
        2 * (Real.sin (Real.pi * θ) : ℂ) * (Real.cos (Real.pi * θ) : ℂ) := by
      rw [show (Real.pi : ℂ) * (2 * (θ : ℂ)) = 2 * ((Real.pi * θ : ℝ) : ℂ) by push_cast; ring,
        Complex.sin_two_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    rw [hS, hS2]
    have h1 : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
    have h2 : (Real.cos (Real.pi * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  ·
    rw [if_pos (by linarith)]
    set s := Real.sqrt (e - 1 / 4) with hs
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hth : thpar e = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
    have htp : tpar e = s := rfl
    rw [htp, hth]
    have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
    rw [sST_eq_Inu f hne,
      show (2 * (((0 : ℝ) : ℂ) + (s : ℂ) * Complex.I)) = 2 * Complex.I * (s : ℂ) by push_cast; ring]
    have hsh : 0 < Real.sinh (Real.pi * s) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hspos)
    have hS : Complex.sinh ((Real.pi : ℂ) * (s : ℂ)) = (Real.sinh (Real.pi * s) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    have hS2 : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (s : ℂ))) =
        2 * (Real.sinh (Real.pi * s) : ℂ) * (Real.cosh (Real.pi * s) : ℂ) * Complex.I := by
      rw [show (Real.pi : ℂ) * (2 * Complex.I * (s : ℂ)) = (2 * ((Real.pi * s : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.sin_mul_I, Complex.sinh_two_mul, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh]
    rw [hS, hS2]
    have h1 : (Real.sinh (Real.pi * s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh.ne'
    have h2 : (Real.cosh (Real.pi * s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    field_simp

set_option maxHeartbeats 800000 in
theorem multSame_eq {a b : ℝ} (g : WinTest a b) (ha : 0 < a) {r : ℝ} (hr : 3 / 16 ≤ r) :
    multSame g.physical r = (2 / Real.pi : ℂ) * tb g.physical r := by
  unfold multSame
  split_ifs with h
  · subst h
    apply Tendsto.limUnder_eq
    have hc : ContinuousAt (tb g.physical) (1 / 4) :=
      (contOn_tb g ha).continuousAt (Ici_mem_nhds (by norm_num))
    have ht := (hc.const_mul (2 / Real.pi : ℂ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1 / 4} : Set ℝ)ᶜ))
    apply ht.congr'
    have hev : ∀ᶠ e in 𝓝[{1 / 4}ᶜ] (1 / 4 : ℝ), 3 / 16 ≤ e ∧ e ≠ 1 / 4 := by
      have h1 : ∀ᶠ e in 𝓝[{1 / 4}ᶜ] (1 / 4 : ℝ), 3 / 16 ≤ e :=
        nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (3 / 16 : ℝ) < 1 / 4))
      exact h1.and self_mem_nhdsWithin
    filter_upwards [hev] with e he
    exact (multSame0_eq g.physical he.1 he.2).symm
  · exact multSame0_eq g.physical hr h

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
def Fm {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (M : H →L[ℂ] H) : C(spectrum ℝ M, ℂ) :=
  ⟨fun t => tb g.physical (max (t : ℝ) (3 / 16)),
    (contOn_tb g ha).comp_continuous (continuous_subtype_val.max continuous_const)
      (fun t => Set.mem_Ici.mpr (le_max_right _ _))⟩

set_option maxHeartbeats 800000 in
lemma Fm_apply {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (M : H →L[ℂ] H) (t : spectrum ℝ M) :
    Fm g ha M t = tb g.physical (max (t : ℝ) (3 / 16)) := rfl

set_option maxHeartbeats 800000 in
theorem src_pair (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (u v : H)
    (hu : ∀ᵐ t : spectrum ℝ M ∂Erdos287.SpectralResolution.scalarMeasure M hM u, 3 / 16 ≤ (t : ℝ))
    (hv : ∀ᵐ t : spectrum ℝ M ∂Erdos287.SpectralResolution.scalarMeasure M hM v, 3 / 16 ≤ (t : ℝ)) :
    Erdos287.SpectralResolution.spectrumMatrixSpectralIntegral M hM
      (fun t => 2 * BlueMod.SearsW.KuznetsovRadial.sameSignVolterraKTransform g ha
        (2 * Erdos287.KuznetsovRadial.spectralOrder (t : ℝ))) u v =
      -Inner.inner ℂ u (Erdos287.SpectralResolution.complexContinuousCalculus M hM (Fm g ha M) v) := by
  rw [BlueMod.SearsW.KuznetsovRadial.sameSignSource_matrix_eq_negativeDI M hM g ha u v
      (hu.mono fun t ht => by linarith) (hv.mono fun t ht => by linarith),
    Erdos287.KuznetsovRadial.spectrumMatrixSpectralIntegral_neg,
    Erdos287.SpectralResolution.complexContinuousCalculus_pairing_spectrum]
  congr 1
  apply Erdos287.KuznetsovRadial.spectrumMatrixSpectralIntegral_congr_ae_pair
  · filter_upwards [hu] with t ht
    rw [Fm_apply, max_eq_left ht]
    rfl
  · filter_upwards [hv] with t ht
    rw [Fm_apply, max_eq_left ht]
    rfl

end Spectral

end

end BlueMod.FI.InvMaass
end

