import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack20
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack43
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack45

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 47 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/TraceDict.lean (this project)
section
namespace BlueMod.Exc

namespace TraceDictAux

open Erdos287.MaassPoincare (MixedModulus Modulus mixedKloostermanSum mixedRealModulus kloostermanSum)
open Erdos287.DoubleHeight (mixedPhysicalArgument mixedPhysicalModuli mem_mixedPhysicalModuli_iff)
open Erdos287.KuznetsovRadial (ordinaryPhysicalArgument ordinaryPhysicalModuli
  mem_ordinaryPhysicalModuli_iff)

lemma S_star_self (N : ℕ) [NeZero N] (a b : ZMod N) : star (BlueMod.S N a b) = BlueMod.S N a b := by
  unfold BlueMod.S
  rw [star_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro u
  rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
  congr 1
  simp only [Equiv.neg_apply, inv_neg, Units.val_neg]
  ring

lemma S_level {N N' : ℕ} (e : N = N') [NeZero N] [NeZero N'] (a : ℕ) (b : ℤ) (R : ℕ) :
    BlueMod.S N (a : ZMod N) ((b : ZMod N) * (R : ZMod N)⁻¹) =
      BlueMod.S N' (a : ZMod N') ((b : ZMod N') * (R : ZMod N')⁻¹) := by
  subst e
  rfl

lemma kl_mixed_aux (N : ℕ) [NeZero N] (R m : ℕ) (n' : ℤ) (W : (ZMod N)ˣ)
    (hW : (R : ZMod N) * W = 1) :
    star (kloostermanSum N (m : ℤ) (n' * (((W : ZMod N).val : ℕ) : ℤ))) =
      BlueMod.S N (m : ZMod N) ((n' : ZMod N) * (R : ZMod N)⁻¹) := by
  have hk : kloostermanSum N (m : ℤ) (n' * (((W : ZMod N).val : ℕ) : ℤ)) =
      BlueMod.S N (m : ZMod N) ((n' : ZMod N) * (W : ZMod N)) := by
    unfold kloostermanSum BlueMod.S
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hk, S_star_self, ZMod.inv_eq_of_mul_eq_one N _ _ hW]

lemma kl_ord_aux (c : ℕ) [NeZero c] (m j : ℕ) (s : ℤ) :
    (starRingEnd ℂ) (Erdos287.Kloosterman.sum c (((m : ℕ) : ℤ) : ZMod c) ((s * (j : ℤ) : ℤ) : ZMod c)) =
      BlueMod.S c (m : ZMod c) ((s : ZMod c) * (j : ZMod c) * ((1 : ℕ) : ZMod c)⁻¹) := by
  have e1 : ((s * (j : ℤ) : ℤ) : ZMod c) = (s : ZMod c) * (j : ZMod c) * ((1 : ℕ) : ZMod c)⁻¹ := by
    rw [Nat.cast_one, ZMod.inv_one, mul_one, Int.cast_mul, Int.cast_natCast]
  have e2 : (((m : ℕ) : ℤ) : ZMod c) = (m : ZMod c) := Int.cast_natCast m
  rw [e1, e2, starRingEnd_apply]
  exact S_star_self c _ _

noncomputable def colTerm (R m : ℕ) (s : ℤ) (φ : ℝ → ℂ) (j c : ℕ) : ℂ :=
  if h : c ≠ 0 ∧ c.Coprime R then
    @BlueMod.S c ⟨h.1⟩ (m : ZMod c) ((s : ZMod c) * (j : ZMod c) * (R : ZMod c)⁻¹) *
      (((1 : ℝ) / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j c)
  else 0

lemma geomOne_eq (R m : ℕ) (s : ℤ) (l : ℝ) (φ : ℝ → ℂ) (j : ℕ) :
    geomOne R m s l φ j = ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) /
      (l * Real.sqrt R)⌋₊, colTerm R m s φ j (i + 1) := by
  unfold geomOne
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold colTerm
  by_cases hc : (i + 1).Coprime R
  · rw [if_pos hc, dif_pos ⟨Nat.succ_ne_zero i, hc⟩]
  · rw [if_neg hc, dif_neg (fun h => hc h.2)]

lemma sum_moduli_eq {α : Type*} (P : Finset α) (e : α ↪ ℕ) (F : α → ℂ) (f : ℕ → ℂ) (L : ℕ)
    (hF : ∀ q ∈ P, F q = f (e q)) (h0 : f 0 = 0) (hsub : ∀ q ∈ P, e q ≤ L)
    (hzero : ∀ c, c ≤ L → c ∉ P.map e → f c = 0) :
    ∑ q ∈ P, F q = ∑ i ∈ Finset.range L, f (i + 1) := by
  rw [Finset.sum_congr rfl hF, ← Finset.sum_map P e f]
  have h1 : P.map e ⊆ Finset.range (L + 1) := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hc
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub q hq))
  have h2 : ∀ c ∈ Finset.range (L + 1), c ∉ P.map e → f c = 0 := fun c hc hc' =>
    hzero c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)) hc'
  rw [Finset.sum_subset h1 h2, Finset.sum_range_succ', h0, add_zero]

lemma le_xarg_iff {R m j c : ℕ} {l : ℝ} (hR : 0 < R) (hl : 0 < l) (hc : 0 < c) :
    l ≤ xarg R m j c ↔ c ≤ ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (l * Real.sqrt R)⌋₊ := by
  have hs : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hX : 0 ≤ 4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (l * Real.sqrt R) :=
    div_nonneg (by positivity) (mul_pos hl hs).le
  rw [Nat.le_floor_iff hX, xarg, le_div_iff₀ (mul_pos hc' hs), le_div_iff₀ (mul_pos hl hs),
    show l * ((c : ℝ) * Real.sqrt R) = (c : ℝ) * (l * Real.sqrt R) by ring]

lemma natAbs_sj {s : ℤ} (hs : s = 1 ∨ s = -1) (j : ℕ) : (s * (j : ℤ)).natAbs = j := by
  rcases hs with rfl | rfl <;> simp

def mixedEmb (R : ℕ) : MixedModulus R 1 ↪ ℕ := ⟨fun q => q.val, fun _ _ h => Subtype.ext h⟩

def ordEmb : Modulus 1 ↪ ℕ := ⟨fun q => q.val, fun _ _ h => Subtype.ext h⟩

lemma marg_eq {R m j : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (q : MixedModulus R 1) :
    mixedPhysicalArgument (m : ℤ) (s * j) q = xarg R m j q.val := by
  unfold mixedPhysicalArgument mixedRealModulus xarg
  rw [natAbs_sj hs, Int.natAbs_natCast, one_mul, mul_comm (Real.sqrt (R : ℝ))]

lemma oarg_eq {m j : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1) (q : Modulus 1) :
    ordinaryPhysicalArgument (m : ℤ) (s * j) q = xarg 1 m j q.val := by
  unfold ordinaryPhysicalArgument xarg
  rw [natAbs_sj hs, Int.natAbs_natCast, Nat.cast_one, Real.sqrt_one, mul_one]

end TraceDictAux

theorem dict_mixed (R m j : ℕ) (s n' : ℤ) (hR : 0 < R) (hn : (m : ℤ) ≠ 0) (hn' : n' ≠ 0)
    (hs : s = 1 ∨ s = -1) (hsj : n' = s * j) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) :
    Erdos287.DoubleHeight.mixedPhysicalGeometricSum hR Nat.one_pos hn hn' hl φ = geomOne R m s l φ j := by
  open TraceDictAux Erdos287.MaassPoincare Erdos287.DoubleHeight in
  subst hsj
  rw [geomOne_eq]
  unfold mixedPhysicalGeometricSum
  apply sum_moduli_eq _ (mixedEmb R) _ _ _
  · intro q _
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    have hcop : q.val.Coprime R := by
      have h := Nat.isCoprime_iff_coprime.mp q.property.2
      rw [one_mul] at h
      exact h.symm
    have hW : ((R : ℕ) : ZMod (1 * q.val)) *
        (((ZMod.unitOfIsCoprime (R : ℤ) q.property.2)⁻¹ : (ZMod (1 * q.val))ˣ) : ZMod (1 * q.val)) = 1 := by
      have h := Units.mul_inv (ZMod.unitOfIsCoprime (R : ℤ) q.property.2)
      rwa [ZMod.coe_unitOfIsCoprime, Int.cast_natCast] at h
    have : NeZero q.val := ⟨hq0⟩
    have hk : star (mixedKloostermanSum q (s * j) (m : ℤ)) =
        BlueMod.S q.val (m : ZMod q.val) ((s : ZMod q.val) * (j : ZMod q.val) * (R : ZMod q.val)⁻¹) := by
      have h1 := kl_mixed_aux (1 * q.val) R m (s * j) _ hW
      rw [S_level (one_mul q.val) m (s * j) R] at h1
      rw [show (s : ZMod q.val) * (j : ZMod q.val) = ((s * (j : ℤ) : ℤ) : ZMod q.val) by push_cast; ring]
      exact h1
    have hw : (1 / mixedRealModulus q : ℝ) = 1 / ((q.val : ℝ) * Real.sqrt R) := by
      unfold mixedRealModulus
      rw [one_mul, mul_comm]
    show _ = colTerm R m s φ j q.val
    unfold colTerm
    rw [dif_pos ⟨hq0, hcop⟩, Complex.real_smul, ← mul_assoc, hk, hw, marg_eq hs]
  · unfold colTerm
    rw [dif_neg (fun h => h.1 rfl)]
  · intro q hq
    have h1 := (mem_mixedPhysicalModuli_iff _ _ _ _ _ q).mp hq
    rw [marg_eq hs] at h1
    have hqpos : 0 < q.val := by have := q.property.1; omega
    exact (le_xarg_iff hR hl hqpos).mp h1
  · intro c hc hc'
    unfold colTerm
    by_cases h : c ≠ 0 ∧ c.Coprime R
    · exfalso
      have hpos : 0 < 1 * c := by have := Nat.pos_of_ne_zero h.1; omega
      have hcop : IsCoprime (R : ℤ) ((1 * c : ℕ) : ℤ) := by
        rw [Nat.isCoprime_iff_coprime, one_mul]
        exact h.2.symm
      let q : MixedModulus R 1 := Subtype.mk c ⟨hpos, hcop⟩
      apply hc'
      refine Finset.mem_map.mpr ⟨q, ?_, rfl⟩
      rw [mem_mixedPhysicalModuli_iff, marg_eq hs]
      exact (le_xarg_iff hR hl (Nat.pos_of_ne_zero h.1)).mpr hc
    · rw [dif_neg h]

theorem dict_ord (m j : ℕ) (s n' : ℤ) (hn : (m : ℤ) ≠ 0) (hn' : n' ≠ 0)
    (hs : s = 1 ∨ s = -1) (hsj : n' = s * j) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) :
    Erdos287.KuznetsovRadial.ordinaryPhysicalGeometricSum 1 hn hn' hl φ = geomOne 1 m s l φ j := by
  open TraceDictAux Erdos287.MaassPoincare Erdos287.KuznetsovRadial in
  subst hsj
  rw [geomOne_eq]
  unfold ordinaryPhysicalGeometricSum
  apply sum_moduli_eq _ ordEmb _ _ _
  · intro q _
    have hq0 : q.val ≠ 0 := by have := q.property.1; omega
    show _ = colTerm 1 m s φ j q.val
    unfold colTerm
    rw [dif_pos ⟨hq0, Nat.coprime_one_right _⟩, Complex.real_smul, ← mul_assoc, kl_ord_aux,
      oarg_eq hs, Nat.cast_one (R := ℝ), Real.sqrt_one, mul_one]
  · unfold colTerm
    rw [dif_neg (fun h => h.1 rfl)]
  · intro q hq
    have h1 := (mem_ordinaryPhysicalModuli_iff _ _ _ q).mp hq
    rw [oarg_eq hs] at h1
    have hqpos : 0 < q.val := q.property.1
    exact (le_xarg_iff Nat.one_pos hl hqpos).mp h1
  · intro c hc hc'
    unfold colTerm
    by_cases h : c ≠ 0 ∧ c.Coprime 1
    · exfalso
      let q : Modulus 1 := Subtype.mk c ⟨Nat.pos_of_ne_zero h.1, one_dvd c⟩
      apply hc'
      refine Finset.mem_map.mpr ⟨q, ?_, rfl⟩
      rw [mem_ordinaryPhysicalModuli_iff, oarg_eq hs]
      exact (le_xarg_iff Nat.one_pos hl (Nat.pos_of_ne_zero h.1)).mpr hc
    · rw [dif_neg h]

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/TraceOppMixed.lean (this project)
section
namespace BlueMod.Exc

open Filter Topology
open Erdos287.BesselTransform (LogTest)

theorem trace_opp_mixed (R m j : ℕ) (Y : ℝ) (g : LogTest Y) (hR : 2 ≤ R) (hm : 0 < m) (hj : 0 < j)
    (hY : 1 ≤ Y) :
    Tendsto (fun U : ℕ => holoTerm R m (-1) Y g j - maassTerm R m (-1) Y g U j) atTop
      (𝓝 (sgnC (-1) * geomOne R m (-1) (Real.exp (-10) / Y) g.physical j)) := by
  have hR0 : 0 < R := by omega
  have hR1 : R ≠ 1 := by omega
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hjz : -(j : ℤ) < 0 := by
    have : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
    omega
  have hY0 : 0 < Y := by linarith
  have ht := Erdos287.DoubleHeight.nAtive_opposite_mixed_trace (frickeData R) (by omega : 1 < R)
    Nat.one_pos hmz hjz g hY0
  have hd := dict_mixed R m j (-1) (-(j : ℤ)) hR0 (ne_of_gt hmz) (ne_of_lt hjz) (Or.inr rfl)
    (by ring) (div_pos (Real.exp_pos (-10)) hY0) g.physical
  have key : (2 / Real.pi : ℝ) • Erdos287.DoubleHeight.mixedPhysicalGeometricSum hR0 Nat.one_pos
      (ne_of_gt hmz) (ne_of_lt hjz) (div_pos (Real.exp_pos (-10)) hY0) g.physical =
      sgnC (-1) * geomOne R m (-1) (Real.exp (-10) / Y) g.physical j := by
    rw [hd, Complex.real_smul]
    simp [sgnC]
  rw [← key]
  refine ht.congr fun U => ?_
  have h0 : holoTerm R m (-1) Y g j = 0 := by
    unfold holoTerm
    rw [dif_neg]
    rintro ⟨-, h⟩
    exact absurd h (by decide)
  rw [h0, maassTerm, dif_pos (show 0 < R ∧ 0 < m ∧ 0 < j from ⟨hR0, hm, hj⟩),
    if_neg (show ¬((-1 : ℤ) = 1) by decide), if_neg hR1, zero_sub, neg_neg]

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/TraceOppOrd.lean (this project)
section
namespace BlueMod.Exc

open Filter Topology
open Erdos287.BesselTransform (LogTest)

private lemma pk7dcbbc_two_pi_smul_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    (2 / Real.pi : ℝ) • Inner.inner ℂ u ((Real.pi / 2 : ℝ) • v) = Inner.inner ℂ u v := by
  have h : ((Real.pi / 2 : ℝ) • v) = ((Real.pi / 2 : ℝ) : ℂ) • v := (Complex.coe_smul _ _).symm
  rw [h, inner_smul_right, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp, Complex.ofReal_one, one_mul]

open MeasureTheory Set Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform in

private theorem pk7dcbbc_nAtive_opposite_ordinary_trace_one {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => Inner.inner ℂ
      (bandRadialCoefficient Nat.one_pos (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian Nat.one_pos (j : ℝ))
        (bandLaplacian_isSelfAdjoint Nat.one_pos (j : ℝ))
        (oppositeRegularProfile Nat.one_pos (j : ℝ) g)
        (bandRadialCoefficient Nat.one_pos (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((2 / Real.pi : ℝ) • ordinaryPhysicalGeometricSum 1 (ne_of_gt hn) (ne_of_lt hm)
        (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let l := Real.exp (-10) / Y
  let U := Real.exp 10 / Y
  have hl : 0 < l := div_pos (Real.exp_pos _) hY
  have hlU : l ≤ U := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hY.le
  have hcut : ∀ P, g.physical P ≠ 0 → l ≤ P ∧ P ≤ U := by
    intro P hP
    exact ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z := by
    intro z hz
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window_on_tsupport hz).1)
  have hdi := ordinary_singleton_di_tendsto_of_cutoff_trace Nat.one_pos n m (ne_of_gt hn) (ne_of_lt hm)
    g hY hl hlower
    (ordinaryCutoffGeometricSum 1 (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (ordinaryPhysicalGeometricSum 1 (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (fun D hD => nAtiveDI_ordinary_cutoff_trace Nat.one_pos hn hm (logTest_physical_contDiff g hY)
      hl hlU (lt_of_lt_of_le zero_lt_one hD) hcut)
    (ordinaryCutoffGeometricSum_tendsto 1 (ne_of_gt hn) (ne_of_lt hm)
      (logTest_physical_continuous g hY) hl hcut)
  refine (hdi.const_smul (2 / Real.pi : ℝ)).congr fun j => ?_
  rw [complexCFC_diTestProfile_eq_opposite _ _ g hY, ContinuousLinearMap.smul_apply]
  exact pk7dcbbc_two_pi_smul_inner _ _

theorem trace_opp_ord (m j : ℕ) (Y : ℝ) (g : LogTest Y) (hm : 0 < m) (hj : 0 < j) (hY : 1 ≤ Y) :
    Tendsto (fun U : ℕ => holoTerm 1 m (-1) Y g j - maassTerm 1 m (-1) Y g U j) atTop
      (𝓝 (sgnC (-1) * geomOne 1 m (-1) (Real.exp (-10) / Y) g.physical j)) := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hjz : -(j : ℤ) < 0 := by
    have : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
    omega
  have hY0 : 0 < Y := by linarith
  have ht := pk7dcbbc_nAtive_opposite_ordinary_trace_one hmz hjz g hY0
  have hd := dict_ord m j (-1) (-(j : ℤ)) (ne_of_gt hmz) (ne_of_lt hjz) (Or.inr rfl)
    (by ring) (div_pos (Real.exp_pos (-10)) hY0) g.physical
  have key : (2 / Real.pi : ℝ) • Erdos287.KuznetsovRadial.ordinaryPhysicalGeometricSum 1
      (ne_of_gt hmz) (ne_of_lt hjz) (div_pos (Real.exp_pos (-10)) hY0) g.physical =
      sgnC (-1) * geomOne 1 m (-1) (Real.exp (-10) / Y) g.physical j := by
    rw [hd, Complex.real_smul]
    simp [sgnC]
  rw [← key]
  refine ht.congr fun U => ?_
  have h0 : holoTerm 1 m (-1) Y g j = 0 := by
    unfold holoTerm
    rw [dif_neg]
    rintro ⟨-, h⟩
    exact absurd h (by decide)
  rw [h0, maassTerm, dif_pos (show 0 < 1 ∧ 0 < m ∧ 0 < j from ⟨Nat.one_pos, hm, hj⟩),
    if_neg (show ¬((-1 : ℤ) = 1) by decide), if_pos rfl, zero_sub, neg_neg]

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Defs.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Filter Topology
open scoped ContDiff
open BlueMod.Exc
open Erdos287.BesselTransform (LogTest derivativeBudget sameSignTransform oppositeSignTransform)

structure WinTest (a b : ℝ) where
  profile : ℝ → ℂ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile
  window : ∀ u ∈ Function.support profile, a ≤ Real.exp u ∧ Real.exp u ≤ b

namespace WinTest

variable {a b : ℝ}

noncomputable def physical (g : WinTest a b) (x : ℝ) : ℂ :=
  if 0 < x then g.profile (Real.log x) else 0

def mono (g : WinTest a b) {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : WinTest a' b' where
  profile := g.profile
  smooth := g.smooth
  compact := g.compact
  window u hu := ⟨ha.trans (g.window u hu).1, (g.window u hu).2.trans hb⟩

end WinTest

noncomputable def budget {a b : ℝ} (g : WinTest a b) : ℝ :=
  ∑ j ∈ Finset.range 7, ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖

lemma budget_nonneg {a b : ℝ} (g : WinTest a b) : 0 ≤ budget g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

lemma integral_norm_le_budget {a b : ℝ} (g : WinTest a b) :
    (∫ u : ℝ, ‖g.profile u‖) ≤ budget g := by
  have h := Finset.single_le_sum
    (s := Finset.range 7) (f := fun j : ℕ ↦ ∫ u : ℝ, ‖iteratedDeriv j g.profile u‖)
    (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num : 0 ∈ Finset.range 7)
  simpa [budget] using h

lemma WinTest.integrable {a b : ℝ} (g : WinTest a b) : Integrable g.profile :=
  g.smooth.continuous.integrable_of_hasCompactSupport g.compact

def ofLogTest {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : WinTest (Real.exp (-10) / Y) (1 / 100) where
  profile := g.profile
  smooth := g.smooth
  compact := g.compact
  window u hu := ⟨(div_le_iff₀ hY).mpr (by linarith [(g.window u hu).1, mul_comm Y (Real.exp u)]),
    (g.window u hu).2.2⟩

noncomputable def specParam (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then (Real.sqrt (e - 1 / 4) : ℂ) else (Real.sqrt (1 / 4 - e) : ℂ) * Complex.I

noncomputable def crkMult (s : ℤ) (φ : ℝ → ℂ) (e : ℝ) : ℂ :=
  (if s = 1 then sameSignTransform φ (specParam e) else oppositeSignTransform φ (specParam e)) /
    Complex.cosh ((Real.pi : ℂ) * specParam e)

noncomputable def xlo : ℝ := 1 / 10000

noncomputable def Xmax : ℝ := 100

lemma xlo_pos : 0 < xlo := by norm_num [xlo]
lemma xlo_le_Xmax : xlo ≤ Xmax := by norm_num [xlo, Xmax]

def TracePtW (R m : ℕ) (s : ℤ) (J : ℝ) : Prop :=
  0 < R ∧ 0 < m ∧ 1 / 2 ≤ J ∧ (s = 1 ∨ s = -1)

structure CRKData where
  base : SpecData
  maass : ℕ → ℕ → ℤ → ℝ → (ℕ → ℂ) → (a b : ℝ) → WinTest a b → ℕ → ℂ
  holo : ℕ → ℕ → ℤ → ℝ → (ℕ → ℂ) → (a b : ℝ) → WinTest a b → ℂ

def KuzTraceW (D : CRKData) : Prop :=
  ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (a b : ℝ) (g : WinTest a b), TracePtW R m s J → 0 < a →
    Tendsto (fun U : ℕ => D.holo R m s J β a b g - D.maass R m s J β a b g U) atTop
      (𝓝 (sgnC s * geomSumL R m s J a g.physical β))

def SpecCauchyW (D : CRKData) : Prop :=
  ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (a b : ℝ) (g : WinTest a b) (U : ℕ),
    TracePtW R m s J → 0 < a →
    ‖D.maass R m s J β a b g U‖ ≤
      Real.sqrt (∫ r, ‖crkMult s g.physical r‖ ∂D.base.μ R m U) *
        Real.sqrt (∫ r, ‖crkMult s g.physical r‖ ∂D.base.ν R s J β U)

def HoloBoundW (D : CRKData) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (g : WinTest a b) (B : ℝ),
      TracePtW R m s J → 0 ≤ B → (∀ w : ℕ, 1 ≤ w → D.base.pet R m w ≤ B) →
        ‖D.holo R m s J β a b g‖ ≤ K * budget g * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β

structure BaseOK (S : SpecData) : Prop where
  support : SpecSupport S
  excCoercive : ExcCoercive S
  regWindows : RegWindows S
  jSide : JSide S
  petDiag : PeterssonDiag S

structure CRKOK (D : CRKData) : Prop where
  trace : KuzTraceW D
  cauchy : SpecCauchyW D
  holo : HoloBoundW D

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/ExcKernelOpp.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter Topology
open Erdos287.BesselTransform (oppositeSignTransform oppositeSignKernel)

theorem oppositeSignTransform_eq_logIntegral_win {a b : ℝ} (g : WinTest a b) (t : ℂ) :
    oppositeSignTransform g.physical t =
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) * g.profile u := by
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (oppositeSignKernel t (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [WinTest.physical, ite_eq_left hxp, Real.exp_log hxp, oppositeSignKernel,
        Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero
        (fun u ↦ oppositeSignKernel t (Real.exp u) * g.profile u) using 1

noncomputable def kConst (a : ℝ) : ℝ :=
  ∫ t in Ici (0 : ℝ), Real.exp (1 / (2 * a)) * Real.exp (-(a / 8) * t ^ 2)

lemma kConst_nonneg (a : ℝ) : 0 ≤ kConst a :=
  setIntegral_nonneg measurableSet_Ici fun _ _ => by positivity

lemma realK_le_kConst {a x r : ℝ} (ha : 0 < a) (hax : a ≤ x) (hr : |r| ≤ 1 / 2) :
    Erdos287.SpectralKernel.K r x ≤ kConst a := by
  have hx0 : 0 < x := ha.trans_le hax
  have h1 : Erdos287.SpectralKernel.K r x ≤ Erdos287.SpectralKernel.K r a :=
    integral_mono (Erdos287.SpectralKernel.integrable_integrand r hx0)
      (Erdos287.SpectralKernel.integrable_integrand r ha)
      (fun t => Erdos287.SpectralKernel.integrand_antitone_argument r t hax)
  have hgi : IntegrableOn (fun t : ℝ => Real.exp (1 / (2 * a)) * Real.exp (-(a / 8) * t ^ 2)) (Ici 0) :=
    ((integrable_exp_neg_mul_sq (show 0 < a / 8 by positivity)).const_mul _).integrableOn
  have h2 : Erdos287.SpectralKernel.K r a ≤ kConst a := by
    unfold Erdos287.SpectralKernel.K kConst
    refine setIntegral_mono_on (Erdos287.SpectralKernel.integrable_integrand r ha) hgi measurableSet_Ici
      (fun t ht => ?_)
    refine (Erdos287.SpectralKernel.integrand_le_gaussian r ha ht).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hr2 : r ^ 2 ≤ 1 / 4 := by
      have := sq_abs r
      nlinarith [abs_nonneg r]
    rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith
  exact h1.trans h2

theorem oppTransform_exc_bound {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (g : WinTest a b) (θ : ℝ), 0 < θ → θ ≤ 1 / 4 →
      ‖oppositeSignTransform g.physical ((θ : ℂ) * Complex.I)‖ ≤ K * budget g := by
  set C : ℝ := 4 / Real.pi * kConst a with hC
  have hC0 : 0 ≤ C := by have := kConst_nonneg a; positivity
  refine ⟨C + 1, by linarith, ?_⟩
  intro g θ hθ hθ'
  have hord : 2 * Complex.I * ((θ : ℂ) * Complex.I) = ((-2 * θ : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hker : ∀ u ∈ Function.support g.profile,
      ‖oppositeSignKernel ((θ : ℂ) * Complex.I) (Real.exp u)‖ ≤ C := by
    intro u hu
    have hw := (g.window u hu).1
    have hx0 : 0 < Real.exp u := Real.exp_pos u
    rw [oppositeSignKernel, hord, norm_mul, norm_mul]
    have h4 : ‖(4 / Real.pi : ℂ)‖ = 4 / Real.pi := by
      rw [show (4 / Real.pi : ℂ) = ((4 / Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hcos : ‖Complex.cosh ((Real.pi : ℂ) * ((θ : ℂ) * Complex.I))‖ ≤ 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real,
        Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hK : ‖Erdos287.BesselTransform.K ((-2 * θ : ℝ) : ℂ) (Real.exp u)‖ ≤ kConst a := by
      refine (Erdos287.BesselTransform.norm_K_le_realK _ hx0).trans ?_
      rw [Complex.ofReal_re]
      exact realK_le_kConst ha hw (by rw [abs_le]; constructor <;> linarith)
    rw [h4, hC]
    calc 4 / Real.pi * ‖Complex.cosh ((Real.pi : ℂ) * ((θ : ℂ) * Complex.I))‖ *
          ‖Erdos287.BesselTransform.K ((-2 * θ : ℝ) : ℂ) (Real.exp u)‖
        ≤ 4 / Real.pi * 1 * kConst a :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity)) hK (norm_nonneg _) (by positivity)
      _ = 4 / Real.pi * kConst a := by ring
  rw [oppositeSignTransform_eq_logIntegral_win]
  have hb := budget_nonneg g
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hker u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * budget g := mul_le_mul_of_nonneg_left (integral_norm_le_budget g) hC0
    _ ≤ (C + 1) * budget g := mul_le_mul_of_nonneg_right (by linarith) hb

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/OppRegular.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Set Filter Topology
open Erdos287.BesselTransform (oppositeSignTransform oppositeSignKernel kTestIntegral kTestOperator kLog
  kCubicCoeff)

lemma WinTest.window_on_tsupport {a b : ℝ} (g : WinTest a b) {u : ℝ} (hu : u ∈ tsupport g.profile) :
    a ≤ Real.exp u ∧ Real.exp u ≤ b := by
  have h₁ : IsClosed {u : ℝ | a ≤ Real.exp u} := isClosed_le continuous_const Real.continuous_exp
  have h₂ : IsClosed {u : ℝ | Real.exp u ≤ b} := isClosed_le Real.continuous_exp continuous_const
  exact ⟨closure_minimal (fun s hs => (g.window s hs).1) h₁ hu,
    closure_minimal (fun s hs => (g.window s hs).2) h₂ hu⟩

lemma WinTest.tsupport_iteratedDeriv_subset {a b : ℝ} (g : WinTest a b) (j : ℕ) :
    tsupport (iteratedDeriv j g.profile) ⊆ tsupport g.profile := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

lemma WinTest.iteratedDeriv_compact {a b : ℝ} (g : WinTest a b) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j g.profile) := by
  induction j with
  | zero => exact g.compact
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma WinTest.iteratedDeriv_integrable {a b : ℝ} (g : WinTest a b) (j : ℕ) :
    Integrable (iteratedDeriv j g.profile) :=
  (ContDiff.continuous_iteratedDeriv j g.smooth (by simp)).integrable_of_hasCompactSupport
    (g.iteratedDeriv_compact j)

lemma oppositeSignTransform_eq_kTestIntegral_win {a b : ℝ} (g : WinTest a b) (t : ℝ) :
    oppositeSignTransform g.physical t =
      (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * kTestIntegral (2 * t) g.profile := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oppositeSignTransform_eq_logIntegral_win]
  simp_rw [oppositeSignKernel, hν, Erdos287.BesselTransform.K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma oppositeSignTransform_six_parts_win {a b t : ℝ} (g : WinTest a b) (ht : t ≠ 0) :
    oppositeSignTransform g.physical t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) *
        kTestOperator (kTestOperator (kTestOperator g.profile)) u := by
  have hy : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hp := Erdos287.BesselTransform.kTestIntegral_three_parts g.smooth g.compact hy
  rw [oppositeSignTransform_eq_kTestIntegral_win, hp]
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp_rw [oppositeSignKernel, hν, Erdos287.BesselTransform.K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma abs_kCubicCoeff_le_win {V : ℝ} (hV : 0 ≤ V) (j : Fin 7) :
    |kCubicCoeff V j| ≤ 100 * (1 + V) ^ 3 := by
  have h₂ : 0 ≤ V ^ 2 := sq_nonneg V
  have h₃ : 0 ≤ V ^ 3 := pow_nonneg hV _
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V, mul_nonneg hV h₂]

lemma norm_kTestOperator_cube_le_win {a b : ℝ} (g : WinTest a b) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖ ≤
      100 * (1 + b ^ 2) ^ 3 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
  rw [Erdos287.BesselTransform.kTestOperator_cube_coefficients g.smooth]
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) * iteratedDeriv (j : ℕ) g.profile u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, 100 * (1 + b ^ 2) ^ 3 * ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      by_cases hu : iteratedDeriv (j : ℕ) g.profile u = 0
      · simp [hu]
      · have hts := g.tsupport_iteratedDeriv_subset (j : ℕ) (subset_tsupport _ hu)
        have hw := g.window_on_tsupport hts
        have hV : Real.exp u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (Real.exp_pos u).le hw.2 2
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ((abs_kCubicCoeff_le_win (sq_nonneg _) j).trans ?_)
          (norm_nonneg _)
        gcongr
    _ = _ := by rw [Finset.mul_sum]

lemma integral_norm_kTestOperator_cube_le_win {a b : ℝ} (g : WinTest a b) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖) ≤
      100 * (1 + b ^ 2) ^ 3 * budget g := by
  have hsmooth := Erdos287.BesselTransform.kTestOperator_smooth
    (Erdos287.BesselTransform.kTestOperator_smooth (Erdos287.BesselTransform.kTestOperator_smooth g.smooth))
  have hcompact := Erdos287.BesselTransform.kTestOperator_compact
    (Erdos287.BesselTransform.kTestOperator_compact (Erdos287.BesselTransform.kTestOperator_compact g.compact))
  have hi : Integrable (kTestOperator (kTestOperator (kTestOperator g.profile))) volume :=
    hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hsum : Integrable (fun u : ℝ ↦
      100 * (1 + b ^ 2) ^ 3 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖) :=
    (integrable_finsetSum Finset.univ
      (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)).const_mul _
  calc
    _ ≤ ∫ u : ℝ, 100 * (1 + b ^ 2) ^ 3 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ :=
      integral_mono hi.norm hsum (norm_kTestOperator_cube_le_win g)
    _ = 100 * (1 + b ^ 2) ^ 3 * ∑ j : Fin 7, ∫ u : ℝ, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      rw [integral_const_mul, integral_finsetSum _
        (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)]
    _ = 100 * (1 + b ^ 2) ^ 3 * budget g := by
      congr 1

lemma norm_oppositeSignKernel_win {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (t : ℝ) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤ 32 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt a := by
  refine (Erdos287.BesselTransform.norm_oppositeSignKernel_global_argument (ha.trans_le hx) t).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hx)

noncomputable def oppK5 (a b : ℝ) : ℝ :=
  32 * (32 * Real.exp Real.pi / Real.sqrt a) * (100 * (1 + b ^ 2) ^ 3)

lemma oppK5_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : 0 < oppK5 a b := by unfold oppK5; positivity

theorem oppTransform_reg_bound5 {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (t : ℝ) (ht : 0 ≤ t) :
    ‖oppositeSignTransform g.physical (t : ℂ)‖ ≤ oppK5 a b * budget g / (1 + t) ^ 5 := by
  set E : ℝ := 32 * Real.exp Real.pi / Real.sqrt a with hE
  have hE0 : 0 < E := by positivity
  set Q : ℝ := 100 * (1 + b ^ 2) ^ 3 with hQ
  have hQ1 : 100 ≤ Q := by
    have : 1 ≤ (1 + b ^ 2) ^ 3 := one_le_pow₀ (by nlinarith [sq_nonneg b])
    linarith
  have hK : oppK5 a b = 32 * E * Q := rfl
  rw [hK]
  have hb := budget_nonneg g
  have hat : |t| = t := abs_of_nonneg ht
  have hp : 0 < (1 + t) ^ 5 := by positivity
  rw [le_div_iff₀ hp]
  rcases le_total t 1 with ht1 | ht1
  ·
    have hker : ∀ u ∈ Function.support g.profile, ‖oppositeSignKernel (t : ℂ) (Real.exp u)‖ ≤ 2 * E := by
      intro u hu
      refine (norm_oppositeSignKernel_win ha (g.window u hu).1 t).trans ?_
      rw [hat]
      have hs : Real.sqrt (1 + t) ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have he : 32 * Real.exp Real.pi * Real.sqrt (1 + t) / Real.sqrt a = Real.sqrt (1 + t) * E := by
        rw [hE]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hs hE0.le
    have hT : ‖oppositeSignTransform g.physical (t : ℂ)‖ ≤ 2 * E * budget g := by
      rw [oppositeSignTransform_eq_logIntegral_win]
      calc
        _ ≤ ∫ u : ℝ, 2 * E * ‖g.profile u‖ := by
          apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul _)
          apply Filter.Eventually.of_forall
          intro u
          by_cases hu : g.profile u = 0
          · simp [hu]
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hker u hu) (norm_nonneg _)
        _ = 2 * E * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
        _ ≤ 2 * E * budget g := mul_le_mul_of_nonneg_left (integral_norm_le_budget g) (by positivity)
    have h16 : (1 + t) ^ 5 ≤ 32 := by
      calc (1 + t) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        _ = 32 := by norm_num
    calc ‖oppositeSignTransform g.physical (t : ℂ)‖ * (1 + t) ^ 5 ≤ (2 * E * budget g) * 32 :=
          mul_le_mul hT h16 hp.le (by positivity)
      _ ≤ 32 * E * Q * budget g := by
          nlinarith [mul_nonneg (mul_nonneg hE0.le hb) (by linarith : (0 : ℝ) ≤ Q - 2)]
  ·
    have ht0 : t ≠ 0 := by linarith
    set F := kTestOperator (kTestOperator (kTestOperator g.profile)) with hF
    have hsmooth := Erdos287.BesselTransform.kTestOperator_smooth
      (Erdos287.BesselTransform.kTestOperator_smooth (Erdos287.BesselTransform.kTestOperator_smooth g.smooth))
    have hcompact := Erdos287.BesselTransform.kTestOperator_compact
      (Erdos287.BesselTransform.kTestOperator_compact (Erdos287.BesselTransform.kTestOperator_compact g.compact))
    have hiF : Integrable F volume := hsmooth.continuous.integrable_of_hasCompactSupport hcompact
    have hsupport : tsupport F ⊆ tsupport g.profile :=
      (Erdos287.BesselTransform.tsupport_kTestOperator_subset (kTestOperator (kTestOperator g.profile))).trans
        ((Erdos287.BesselTransform.tsupport_kTestOperator_subset (kTestOperator g.profile)).trans
          (Erdos287.BesselTransform.tsupport_kTestOperator_subset g.profile))
    set C : ℝ := E * Real.sqrt (1 + t) with hC
    have hC0 : 0 ≤ C := by positivity
    have hint : ‖∫ u : ℝ, oppositeSignKernel t (Real.exp u) * F u‖ ≤ C * (Q * budget g) := by
      calc
        _ ≤ ∫ u : ℝ, C * ‖F u‖ := by
          apply norm_integral_le_of_norm_le (hiF.norm.const_mul C)
          apply Filter.Eventually.of_forall
          intro u
          by_cases hu : F u = 0
          · simp [hu]
          · have hw := g.window_on_tsupport (hsupport (subset_tsupport F hu))
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ((norm_oppositeSignKernel_win ha hw.1 t).trans
              (le_of_eq ?_)) (norm_nonneg _)
            rw [hC, hE, hat]; ring
        _ = C * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
        _ ≤ C * (Q * budget g) := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_le_win g) hC0
    rw [oppositeSignTransform_six_parts_win g ht0, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 2 * t)]
    have hs : Real.sqrt (1 + t) ≤ 1 + t := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hkey : (2 * t)⁻¹ ^ 6 * Real.sqrt (1 + t) * (1 + t) ^ 5 ≤ 1 := by
      have h2t : 1 + t ≤ 2 * t := by linarith
      have hpos : 0 < 2 * t := by linarith
      rw [inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity), mul_one]
      calc Real.sqrt (1 + t) * (1 + t) ^ 5 ≤ (1 + t) * (1 + t) ^ 5 :=
            mul_le_mul_of_nonneg_right hs (by positivity)
        _ = (1 + t) ^ 6 := by ring
        _ ≤ (2 * t) ^ 6 := pow_le_pow_left₀ (by linarith) h2t 6
    calc (2 * t)⁻¹ ^ 6 * ‖∫ u : ℝ, oppositeSignKernel t (Real.exp u) * F u‖ * (1 + t) ^ 5
        ≤ (2 * t)⁻¹ ^ 6 * (C * (Q * budget g)) * (1 + t) ^ 5 := by
          gcongr
      _ = ((2 * t)⁻¹ ^ 6 * Real.sqrt (1 + t) * (1 + t) ^ 5) * (E * Q * budget g) := by
          rw [hC]; ring
      _ ≤ 1 * (E * Q * budget g) := mul_le_mul_of_nonneg_right hkey (by positivity)
      _ ≤ 32 * E * Q * budget g := by nlinarith [mul_nonneg (mul_nonneg hE0.le (by linarith : (0:ℝ) ≤ Q)) hb]

theorem oppTransform_reg_bound {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (g : WinTest a b) (t : ℝ), 0 ≤ t →
      ‖oppositeSignTransform g.physical (t : ℂ)‖ ≤ K * budget g / (1 + t) ^ 4 := by
  refine ⟨oppK5 a b, oppK5_pos ha b, fun g t ht => (oppTransform_reg_bound5 ha g t ht).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg (oppK5_pos ha b).le (budget_nonneg g)) (by positivity)
    (pow_le_pow_right₀ h1 (by norm_num))

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/SameMult.lean (this project)
section
namespace BlueMod.CRK

open Erdos287.BesselTransform (sameSignTransform)


set_option maxHeartbeats 800000 in
lemma crkMult_one_eq (φ : ℝ → ℂ) (e : ℝ) :
    crkMult 1 φ e =
      if 1 / 4 ≤ e then
        sameSignTransform φ (Real.sqrt (e - 1 / 4) : ℂ) /
          (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
      else
        sameSignTransform φ ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
          (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ) := by
  unfold crkMult specParam
  rw [if_pos rfl]
  split_ifs with h
  · rw [Complex.ofReal_cosh, Complex.ofReal_mul]
  · rw [show (Real.pi : ℂ) * ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) =
        ((Real.pi * Real.sqrt (1 / 4 - e) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]

end BlueMod.CRK
end

-- Adapted from Erdos287/BesselTransform/KBasic.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open Erdos287.BesselTransform
open BlueMod.CRK

lemma oppositeSignTransform_eq_logIntegral {a b : ℝ} (g : WinTest a b) (t : ℂ) :
    oppositeSignTransform g.physical t =
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) * g.profile u :=
  BlueMod.CRK.oppositeSignTransform_eq_logIntegral_win g t

lemma oppositeSignKernel_neg (t : ℂ) (x : ℝ) : oppositeSignKernel (-t) x = oppositeSignKernel t x := by
  unfold oppositeSignKernel K kIntegrand
  simp only [mul_neg, neg_mul, Complex.cosh_neg]

lemma oppositeSignTransform_neg {a b : ℝ} (g : WinTest a b) (t : ℝ) :
    oppositeSignTransform g.physical ((-t : ℝ) : ℂ) = oppositeSignTransform g.physical (t : ℂ) := by
  rw [oppositeSignTransform_eq_logIntegral, oppositeSignTransform_eq_logIntegral, Complex.ofReal_neg]
  simp only [oppositeSignKernel_neg]

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/KOperatorBudget.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators ContDiff
open Erdos287.BesselTransform
open BlueMod.CRK

lemma norm_kTestOperator_cube_le {a b : ℝ} (g : WinTest a b) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖ ≤
      100 * (1 + b ^ 2) ^ 3 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ :=
  norm_kTestOperator_cube_le_win g u

theorem integral_norm_kTestOperator_cube_le {a b : ℝ} (g : WinTest a b) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖) ≤
      100 * (1 + b ^ 2) ^ 3 * budget g :=
  integral_norm_kTestOperator_cube_le_win g

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/KExceptional.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open Erdos287.BesselTransform
open BlueMod.CRK

lemma oppositeSignTransform_norm_le {a b : ℝ} (g : WinTest a b) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖oppositeSignKernel t (Real.exp u)‖ ≤ C) :
    ‖oppositeSignTransform g.physical t‖ ≤ C * budget g := by
  rw [oppositeSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * budget g := mul_le_mul_of_nonneg_left (integral_norm_le_budget g) hC

lemma norm_oppositeSignKernel_exceptional_win {a x r : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤ 4 / Real.pi * kConst a := by
  have hx0 : 0 < x := ha.trans_le hx
  have hord : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [oppositeSignKernel, hord, norm_mul, norm_mul]
  have h4 : ‖(4 / Real.pi : ℂ)‖ = 4 / Real.pi := by
    rw [show (4 / Real.pi : ℂ) = ((4 / Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcos : ‖Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ ≤ 1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real,
      Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hK : ‖K ((-2 * r : ℝ) : ℂ) x‖ ≤ kConst a := by
    refine (norm_K_le_realK _ hx0).trans ?_
    rw [Complex.ofReal_re]
    exact realK_le_kConst ha hx (by rw [abs_le]; constructor <;> linarith)
  rw [h4]
  calc 4 / Real.pi * ‖Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ *
        ‖K ((-2 * r : ℝ) : ℂ) x‖
      ≤ 4 / Real.pi * 1 * kConst a :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcos (by positivity)) hK (norm_nonneg _) (by positivity)
    _ = 4 / Real.pi * kConst a := by ring

theorem oppositeSignTransform_exceptional_upper {a b r : ℝ} (g : WinTest a b) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 7 / 64) :
    ‖oppositeSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      4 / Real.pi * kConst a * budget g := by
  have hC : 0 ≤ 4 / Real.pi * kConst a := by have := kConst_nonneg a; positivity
  refine oppositeSignTransform_norm_le g ((r : ℂ) * Complex.I) hC (fun u hu ↦ ?_)
  exact norm_oppositeSignKernel_exceptional_win ha (g.window u hu).1 hr.le (by linarith)

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/KSmallFrequency.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open Erdos287.BesselTransform
open BlueMod.CRK

def kWinConst (a b : ℝ) : ℝ :=
  32 * (32 * Real.exp Real.pi / Real.sqrt a) * (100 * (1 + b ^ 2) ^ 3)

lemma norm_oppositeSignKernel_smallFrequency_win {a x t : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (ht : |t| ≤ 1) :
    ‖oppositeSignKernel t x‖ ≤ 2 * (32 * Real.exp Real.pi / Real.sqrt a) := by
  refine (norm_oppositeSignKernel_win ha hx t).trans ?_
  have hs : Real.sqrt (1 + |t|) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg t])
  have hE : 0 ≤ 32 * Real.exp Real.pi / Real.sqrt a := by positivity
  calc 32 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt a
      = Real.sqrt (1 + |t|) * (32 * Real.exp Real.pi / Real.sqrt a) := by ring
    _ ≤ 2 * (32 * Real.exp Real.pi / Real.sqrt a) := mul_le_mul_of_nonneg_right hs hE

theorem oppositeSignTransform_smallFrequency_upper {a b t : ℝ} (g : WinTest a b) (ha : 0 < a)
    (ht : |t| ≤ 1) :
    ‖oppositeSignTransform g.physical t‖ ≤ kWinConst a b * budget g / (1 + |t|) ^ 4 := by
  set E : ℝ := 32 * Real.exp Real.pi / Real.sqrt a with hE
  have hE0 : 0 < E := by positivity
  have hB := budget_nonneg g
  have hT : ‖oppositeSignTransform g.physical t‖ ≤ 2 * E * budget g :=
    oppositeSignTransform_norm_le g t (by positivity)
      (fun u hu ↦ norm_oppositeSignKernel_smallFrequency_win ha (g.window u hu).1 ht)
  have hQ : (1 : ℝ) ≤ 100 * (1 + b ^ 2) ^ 3 := by
    have : 1 ≤ (1 + b ^ 2) ^ 3 := one_le_pow₀ (by nlinarith [sq_nonneg b])
    linarith
  have hK : kWinConst a b = 32 * E * (100 * (1 + b ^ 2) ^ 3) := rfl
  have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
    convert pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity) (show 1 + |t| ≤ 2 by linarith) 4 using 1
    norm_num
  rw [le_div_iff₀ (by positivity)]
  calc ‖oppositeSignTransform g.physical t‖ * (1 + |t|) ^ 4
      ≤ (2 * E * budget g) * 16 := mul_le_mul hT hden (by positivity) (by positivity)
    _ = 32 * E * 1 * budget g := by ring
    _ ≤ kWinConst a b * budget g := by
      rw [hK]
      apply mul_le_mul_of_nonneg_right _ hB
      exact mul_le_mul_of_nonneg_left hQ (by positivity)

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/BesselTransform/KLargeFrequency.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology
open Erdos287.BesselTransform
open BlueMod.CRK

lemma oppositeSignTransform_eq_kTestIntegral {a b : ℝ} (g : WinTest a b) (t : ℝ) :
    oppositeSignTransform g.physical t =
      (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * kTestIntegral (2 * t) g.profile :=
  oppositeSignTransform_eq_kTestIntegral_win g t

lemma oppositeSignTransform_six_parts {a b t : ℝ} (g : WinTest a b) (ht : t ≠ 0) :
    oppositeSignTransform g.physical t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) *
        kTestOperator (kTestOperator (kTestOperator g.profile)) u :=
  oppositeSignTransform_six_parts_win g ht

theorem oppositeSignTransform_real_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (g : WinTest a b) (t : ℝ),
      ‖oppositeSignTransform g.physical t‖ ≤ K * budget g / (1 + |t|) ^ 4 := by
  obtain ⟨K, hK, h⟩ := oppTransform_reg_bound ha hab
  refine ⟨K, hK, fun g t => ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact h g t ht
  · have h' := h g (-t) (by linarith)
    rw [oppositeSignTransform_neg] at h'
    rw [abs_of_nonpos ht]
    exact h'

theorem oppositeSignTransform_largeFrequency_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : WinTest a b) (t : ℝ), 1 ≤ |t| →
      ‖oppositeSignTransform g.physical t‖ ≤ K * budget g / (1 + |t|) ^ 4 := by
  obtain ⟨K, hK, h⟩ := oppositeSignTransform_real_upper ha hab
  exact ⟨K, hK, fun g t _ => h g t⟩

end
end BlueMod.SearsW.BesselTransform
end

-- Adapted from Erdos287/SpectralProbe/LogTestProfile.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.SpectralProbe

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform
open scoped Topology
open BlueMod.CRK

lemma logTest_physical_support {a b : ℝ} (g : WinTest a b) (_ha : 0 < a) {x : ℝ}
    (hx : g.physical x ≠ 0) : a ≤ x ∧ x ≤ b := by
  have hx0 : 0 < x := by
    by_contra hn
    exact hx (by simp only [WinTest.physical, hn, ↓reduceIte])
  have hn : g.profile (Real.log x) ≠ 0 := by simpa only [WinTest.physical, hx0, ↓reduceIte] using hx
  have hh := g.window (Real.log x) hn
  rwa [Real.exp_log hx0] at hh

lemma logTest_physical_continuous {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : Continuous g.physical := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with t ht
      exact ite_eq_left ht
    exact ((g.smooth.continuous.continuousAt).comp (Real.continuousAt_log hx.ne')).congr_of_eventuallyEq he
  · have hxl : x < a := lt_of_le_of_lt (not_lt.mp hx) ha
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxl] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g ha hn).1
    exact continuousAt_const.congr_of_eventuallyEq he

def diNativeTest {a b : ℝ} (g : WinTest a b) (s : ℝ) : ℂ := g.physical (2 * Real.pi * s)

lemma diNativeTest_continuous {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : Continuous (diNativeTest g) :=
  (logTest_physical_continuous g ha).comp (continuous_const.mul continuous_id)

lemma diNativeTest_support {a b : ℝ} (g : WinTest a b) (ha : 0 < a) {s : ℝ} (hs : diNativeTest g s ≠ 0) :
    a / (2 * Real.pi) ≤ s ∧ s ≤ b / (2 * Real.pi) := by
  have hh := logTest_physical_support g ha hs
  have hp : 0 < 2 * Real.pi := by positivity
  exact ⟨(div_le_iff₀ hp).mpr (by linarith [hh.1]), (le_div_iff₀ hp).mpr (by linarith [hh.2])⟩

end

end BlueMod.SearsW.SpectralProbe
end

-- Adapted from Erdos287/KuznetsovRadial/PhysicalSmooth.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselTransform BlueMod.SearsW.SpectralProbe
open scoped Topology ContDiff
open BlueMod.CRK

theorem logTest_physical_contDiff {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    ContDiff ℝ ∞ g.physical := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with t ht
      exact ite_eq_left ht
    exact (g.smooth.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq he
  · have hxl : x < a := lt_of_le_of_lt (not_lt.mp hx) ha
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hxl)] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g ha hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem logTest_physical_hasCompactSupport {a b : ℝ} (g : WinTest a b) (ha : 0 < a) :
    HasCompactSupport g.physical :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => ⟨(logTest_physical_support g ha hx).1, (logTest_physical_support g ha hx).2⟩)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignPhysicalDensity.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.SpectralProbe hiding logTest_physical_support
open BlueMod.SearsW.SpectralProbe
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
def physicalSourceDensity {Y Y' : ℝ} (g : WinTest Y Y') (x : ℝ) : ℂ := g.physical x / (x : ℂ)

set_option maxHeartbeats 800000 in
lemma physicalSourceDensity_support_positive {Y Y' : ℝ} (g : WinTest Y Y') {x : ℝ}
    (hx : physicalSourceDensity g x ≠ 0) : 0 < x := by
  by_contra hh
  exact hx (by simp only [physicalSourceDensity, WinTest.physical, ite_eq_right hh, zero_div])

set_option maxHeartbeats 800000 in
theorem physicalSourceDensity_contDiff {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalSourceDensity g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hl : 0 < Y := hY
    have he : physicalSourceDensity g =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hl)] with y hy
      have hg : g.physical y = 0 := by
        by_contra hh
        exact not_le_of_gt hy (logTest_physical_support g hY hh).1
      simp only [physicalSourceDensity, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hf := (logTest_physical_contDiff g hY).contDiffAt (x := x)
    have hd : ContDiffAt ℝ ∞ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr hx)) using 1
      <;> simp only [physicalSourceDensity, div_eq_mul_inv, Pi.inv_apply]

set_option maxHeartbeats 800000 in
theorem physicalSourceDensity_hasCompactSupport {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    HasCompactSupport (physicalSourceDensity g) := by
  apply HasCompactSupport.of_support_subset_isCompact (logTest_physical_hasCompactSupport g hY)
  intro x hx
  apply subset_tsupport
  intro hh
  exact hx (by simp only [physicalSourceDensity, hh, zero_div])

set_option maxHeartbeats 800000 in
lemma tsupport_physicalSourceDensity_nonneg {Y Y' : ℝ} (g : WinTest Y Y') {x : ℝ}
    (hx : x ∈ tsupport (physicalSourceDensity g)) : 0 ≤ x := by
  have hs : Function.support (physicalSourceDensity g) ⊆ Ici (0 : ℝ) :=
    fun y hy => (physicalSourceDensity_support_positive g hy).le
  exact closure_minimal hs isClosed_Ici hx

set_option maxHeartbeats 800000 in
def physicalSourceSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (physicalSourceDensity_hasCompactSupport g hY).toSchwartzMap (physicalSourceDensity_contDiff g hY)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignLaplaceParts.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff


set_option maxHeartbeats 800000 in
def physicalDensitySecondBudget {Y Y' : ℝ} (g : WinTest Y Y') : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv 2 (physicalSourceDensity g) x‖

set_option maxHeartbeats 800000 in
def physicalSourceLaplace {Y Y' : ℝ} (g : WinTest Y Y') (z : ℂ) : ℂ :=
  compactLaplaceMoment (physicalSourceDensity g) 0 z

set_option maxHeartbeats 800000 in
theorem physicalSourceLaplace_second_bound {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {z : ℂ} (hz : z.re ≤ 0) :
    ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ ≤ physicalDensitySecondBudget g := by
  have hh := compactLaplaceMoment_two (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) z
  have hn := congrArg norm hh
  rw [norm_mul, norm_pow] at hn
  rw [physicalSourceLaplace, ← hn]
  exact norm_compactLaplaceMoment_left (physicalSourceDensity_contDiff g hY)
    (physicalSourceDensity_hasCompactSupport g hY) (fun x hx => tsupport_physicalSourceDensity_nonneg g hx) 2 hz

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignDampedCosine.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
theorem physicalSourceLaplace_logIntegral {Y Y' : ℝ} (g : WinTest Y Y') (z : ℂ) :
    physicalSourceLaplace g z = ∫ u : ℝ, Complex.exp (z * (Real.exp u : ℂ)) * g.profile u := by
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero]
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (z * (x : ℂ)) * physicalSourceDensity g x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hx' : ¬0 < x := hx
      simp only [physicalSourceDensity, WinTest.physical, ite_eq_right hx', zero_div, mul_zero]
    _ = ∫ u : ℝ, Real.exp u •
        (Complex.exp (z * (Real.exp u : ℂ)) * physicalSourceDensity g (Real.exp u)) :=
      (integral_comp_exp _).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      simp only [physicalSourceDensity, WinTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp,
        Algebra.smul_def]
      change (Real.exp u : ℂ) * (Complex.exp (z * (Real.exp u : ℂ)) *
        (g.profile u / (Real.exp u : ℂ))) = _
      field_simp

set_option maxHeartbeats 800000 in
def physicalDampedCosine {Y Y' : ℝ} (g : WinTest Y Y') (ε q : ℝ) : ℂ :=
  (physicalSourceLaplace g (-((ε : ℂ) + Complex.I) * (q : ℂ)) +
    physicalSourceLaplace g (-((ε : ℂ) - Complex.I) * (q : ℂ))) / 2

set_option maxHeartbeats 800000 in
theorem physicalDampedCosine_logIntegral {Y Y' : ℝ} (g : WinTest Y Y') (ε q : ℝ) :
    physicalDampedCosine g ε q = ∫ u : ℝ,
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u := by
  have hi (z : ℂ) : Integrable (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
    have hc : Continuous (fun u : ℝ => Complex.exp (z * (Real.exp u : ℂ)) * g.profile u) := by
      have hg := g.smooth.continuous
      fun_prop
    exact hc.integrable_of_hasCompactSupport g.compact.mul_left
  rw [physicalDampedCosine, physicalSourceLaplace_logIntegral, physicalSourceLaplace_logIntegral,
    ← integral_add (hi _) (hi _)]
  simp only [div_eq_mul_inv]
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  have hh := dampedCosine_exp_pair ε (q * Real.exp u)
  simp only [Complex.ofReal_mul] at hh
  have hp : (-((ε : ℂ) + Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) + Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  have hm : (-((ε : ℂ) - Complex.I) * (q : ℂ)) * (Real.exp u : ℂ) =
      -((ε : ℂ) - Complex.I) * ((q : ℂ) * (Real.exp u : ℂ)) := by ring
  rw [hp, hm]
  simp only [Complex.ofReal_mul, show -ε * (q * Real.exp u) = -ε * q * Real.exp u by ring] at hh ⊢
  linear_combination g.profile u * hh

set_option maxHeartbeats 800000 in
lemma physicalSourceLaplace_damped_bound {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖physicalSourceLaplace g (-((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ))‖ ≤
      physicalDensitySecondBudget g / q ^ 2 := by
  let z : ℂ := -((ε : ℂ) + (σ : ℂ) * Complex.I) * (q : ℂ)
  have hz : z.re ≤ 0 := by
    dsimp [z]
    simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hq.le
  have hzi : z.im = -σ * q := by simp [z, Complex.mul_im]
  have hnorm : q ^ 2 ≤ ‖z‖ ^ 2 := by
    have hh := sq_le_sq₀ (abs_nonneg z.im) (norm_nonneg z) |>.mpr (Complex.abs_im_le_norm z)
    rw [sq_abs, hzi, mul_pow, neg_sq, hσ, one_mul] at hh
    exact hh
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  calc
    _ ≤ ‖z‖ ^ 2 * ‖physicalSourceLaplace g z‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ _ := physicalSourceLaplace_second_bound g hY hz

set_option maxHeartbeats 800000 in
theorem norm_physicalDampedCosine_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q) :
    ‖physicalDampedCosine g ε q‖ ≤ physicalDensitySecondBudget g / q ^ 2 := by
  have hp := physicalSourceLaplace_damped_bound g hY hε hq 1 (by norm_num)
  have hm := physicalSourceLaplace_damped_bound g hY hε hq (-1) (by norm_num)
  simp only [Complex.ofReal_one, one_mul] at hp
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hm
  rw [physicalDampedCosine, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hp hm)) (by norm_num)).trans_eq (by ring)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignOrderCosineLimit.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology


set_option maxHeartbeats 800000 in
lemma norm_dampedCosine_log_integrand_le {Y Y' : ℝ} (g : WinTest Y Y') {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (u : ℝ) :
    ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤
      ‖g.profile u‖ := by
  have he : Real.exp (-ε * (q * Real.exp u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (by positivity))
  have hc : ‖Complex.cos ((q * Real.exp u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hh := mul_le_mul he hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (g.profile u))

set_option maxHeartbeats 800000 in
lemma physicalDampedCosine_tendsto_zero {Y Y' : ℝ} (g : WinTest Y Y') {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun ε : ℝ => physicalDampedCosine g ε q) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalDampedCosine g 0 q)) := by
  have hm : ∀ ε : ℝ, AEStronglyMeasurable (fun u : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) := by
    intro ε
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ u : ℝ,
      ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤ ‖g.profile u‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (norm_dampedCosine_log_integrand_le g hε.le hq)
  have hl : ∀ᵐ u : ℝ, Tendsto (fun ε : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)
      (𝓝[>] 0) (𝓝 (((Real.exp (-(0 : ℝ) * (q * Real.exp u)) : ℂ) *
        Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)) := by
    apply Eventually.of_forall
    intro u
    have hc : Continuous (fun ε : ℝ => ((Real.exp (-ε * (q * Real.exp u)) : ℂ) *
      Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_neg.mul continuous_const))).mul continuous_const).mul continuous_const
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [physicalDampedCosine_logIntegral] using
    tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => ‖g.profile u‖)
      (Eventually.of_forall hm) hb g.integrable.norm hl

set_option maxHeartbeats 800000 in
lemma continuous_physicalDampedCosine_cosh {Y Y' : ℝ} (g : WinTest Y Y') {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · apply Eventually.of_forall
    intro w
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (Real.cosh_pos w).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
lemma norm_orderCosine_integrand_le {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (Real.cosh_pos v)) (norm_nonneg _)).trans
  calc
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / (Real.cosh v) ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem orderCosine_integral_tendsto_zero {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_cosh g hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_orderCosine_integrand_le g hY hν hε.le hv
  · exact Eventually.of_forall (fun v => (physicalDampedCosine_tendsto_zero g (Real.cosh_pos v).le).const_mul _)

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignRadialSource.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.SpectralProbe hiding logTest_physical_support
open BlueMod.SearsW.SpectralProbe
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology ContDiff FourierTransform


set_option maxHeartbeats 800000 in
def radialHankelSource {Y Y' : ℝ} (g : WinTest Y Y') (z : ℂ) : ℂ :=
  g.physical ‖z‖ / (‖z‖ : ℂ)

set_option maxHeartbeats 800000 in
theorem radialHankelSource_contDiff {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    ContDiff ℝ ∞ (radialHankelSource g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hl : 0 < Y := hY
    have he : radialHankelSource g =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hl] with w hw
      have hw' : ‖w‖ < Y := by simpa only [Metric.mem_ball, dist_zero_right] using hw
      have hg : g.physical ‖w‖ = 0 := by
        by_contra hh
        exact not_le_of_gt hw' (logTest_physical_support g hY hh).1
      simp only [radialHankelSource, hg, zero_div, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hf := (logTest_physical_contDiff g hY).contDiffAt.comp z hn
    have hd := Complex.ofRealCLM.contDiff.contDiffAt.comp z hn
    convert! hf.mul (hd.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))) using 1
      <;> simp only [Function.comp_apply, radialHankelSource, div_eq_mul_inv, Pi.inv_apply]

set_option maxHeartbeats 800000 in
theorem radialHankelSource_hasCompactSupport {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    HasCompactSupport (radialHankelSource g) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (Y'))
  intro z hz
  have hφ : g.physical ‖z‖ ≠ 0 := by
    intro hh
    exact hz (by simp only [radialHankelSource, hh, zero_div])
  simpa only [Metric.mem_closedBall, dist_zero_right] using (logTest_physical_support g hY hφ).2

set_option maxHeartbeats 800000 in
def radialHankelSchwartz {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  (radialHankelSource_hasCompactSupport g hY).toSchwartzMap (radialHankelSource_contDiff g hY)

set_option maxHeartbeats 800000 in
lemma radialHankelSchwartz_apply {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY z = g.physical ‖z‖ / (‖z‖ : ℂ) := rfl

set_option maxHeartbeats 800000 in
lemma radialHankelSchwartz_real {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {x : ℝ} (hx : 0 ≤ x) :
    radialHankelSchwartz g hY x = g.physical x / (x : ℂ) := by
  rw [radialHankelSchwartz_apply, Complex.norm_of_nonneg hx]

set_option maxHeartbeats 800000 in
lemma radialHankelSchwartz_norm {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (z : ℂ) :
    radialHankelSchwartz g hY (‖z‖ : ℝ) = radialHankelSchwartz g hY z := by
  rw [radialHankelSchwartz_real g hY (norm_nonneg z)]
  rfl

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignRadialFourier.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.SpectralProbe
open BlueMod.SearsW.SpectralProbe
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform ComplexConjugate


set_option maxHeartbeats 800000 in
def hankelSourceTransform {Y Y' : ℝ} (g : WinTest Y Y') (s : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi 0, nAtiveJNat 0 (s * r) * g.physical r

set_option maxHeartbeats 800000 in
def radialFourierPolarIntegrand {Y Y' : ℝ} (g : WinTest Y Y') (ξ : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ * p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I) * g.physical p.1

set_option maxHeartbeats 800000 in
lemma norm_radialFourierPolarIntegrand {Y Y' : ℝ} (g : WinTest Y Y') (ξ : ℝ) (p : ℝ × ℝ) :
    ‖radialFourierPolarIntegrand g ξ p‖ = ‖g.physical p.1‖ := by
  simp only [radialFourierPolarIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul]

set_option maxHeartbeats 800000 in
lemma integrable_radialFourierPolarIntegrand {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ξ : ℝ) :
    IntegrableOn (radialFourierPolarIntegrand g ξ)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (radialFourierPolarIntegrand g ξ) := by
    unfold radialFourierPolarIntegrand
    have hcont := (logTest_physical_contDiff g hY).continuous
    fun_prop
  apply (hg.norm.mul_prod hi).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [norm_radialFourierPolarIntegrand, mul_one, le_refl]

set_option maxHeartbeats 800000 in
lemma radialFourierPolarIntegrand_inner_integral {Y Y' : ℝ} (g : WinTest Y Y') (ξ r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, radialFourierPolarIntegrand g ξ (r, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * nAtiveJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) * g.physical r := by
  unfold radialFourierPolarIntegrand
  simp only [Prod.fst, Prod.snd]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he : (fun θ : ℝ => Complex.exp (((-2 * Real.pi * ξ * r * Real.cos θ : ℝ) : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((((-2 * Real.pi * ξ * r : ℝ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I) := by
    funext θ
    push_cast
    rfl
  rw [he, integral_exp_cos_eq_nAtiveJNat_zero]
  have hn : (((-2 * Real.pi * ξ * r : ℝ) : ℂ)) = -(((2 * Real.pi * ξ * r : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hn, nAtiveJNat_neg]
  simp only [pow_zero, one_mul]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
theorem radialHankelSchwartz_fourier_real {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ξ : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    radialFourierPolarIntegrand g ξ p
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hrC : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only
    rw [radialHankelSchwartz_apply, Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hinner : Inner.inner ℝ (Complex.polarCoord.symm p) (ξ : ℂ) = ξ * p.1 * Real.cos p.2 := by
      simp only [Complex.inner, Complex.polarCoord_symm_apply, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Complex.neg_re, Complex.I_re]
      ring
    rw [hinner]
    simp only [Algebra.smul_def, radialFourierPolarIntegrand, Algebra.algebraMap_self_apply]
    change (p.1 : ℂ) * (Complex.exp _ * (g.physical p.1 / (p.1 : ℂ))) = _
    field_simp
    <;> ring
  · have hi := integrable_radialFourierPolarIntegrand g hY ξ
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    simp_rw [radialFourierPolarIntegrand_inner_integral]
    rw [hankelSourceTransform, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

set_option maxHeartbeats 800000 in
theorem radialHankelSchwartz_fourier_norm {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) (‖ξ‖ : ℝ) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, norm_zero, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), hnorm]⟩
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  have he : (radialHankelSchwartz g hY : ℂ → ℂ) ∘ A = (radialHankelSchwartz g hY : ℂ → ℂ) := by
    funext z
    simp only [Function.comp_apply, radialHankelSchwartz_apply, A.norm_map]
  have hh := Real.fourier_comp_linearIsometry A (radialHankelSchwartz g hY : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [he, hA] at hh
  exact hh.symm

set_option maxHeartbeats 800000 in
theorem radialHankelSchwartz_fourier {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ‖ξ‖) := by
  rw [radialHankelSchwartz_fourier_norm, radialHankelSchwartz_fourier_real]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignShiftSchwartz.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform
open BlueMod.CRK (WinTest)
open Erdos287.KuznetsovRadial (radialBesselLift radialBesselLift_apply complexPositiveScaleEquiv
  positiveScaleEquiv realAxisSchwartz)


set_option maxHeartbeats 800000 in
def shiftedHankelFrequency {a b : ℝ} (g : WinTest a b) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (2 * Real.pi) (by positivity))
    (radialBesselLift (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (positiveScaleEquiv (1 / (2 * Real.pi)) (by positivity))
      (realAxisSchwartz (𝓕 (radialHankelSchwartz g ha)))))

set_option maxHeartbeats 800000 in
lemma shiftedHankelFrequency_apply {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (z : ℂ) :
    shiftedHankelFrequency g ha z = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * ‖z‖) ^ 2)) := by
  rw [shiftedHankelFrequency, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    radialBesselLift_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    realAxisSchwartz]
  change (𝓕 (radialHankelSchwartz g ha) : SchwartzMap ℂ ℂ)
    (((1 / (2 * Real.pi)) * Real.sqrt (1 + ‖(2 * Real.pi : ℝ) • z‖ ^ 2) : ℝ) : ℂ) = _
  rw [radialHankelSchwartz_fourier_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2
  field_simp [Real.pi_ne_zero]

set_option maxHeartbeats 800000 in
lemma shiftedHankelFrequency_real {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (r : ℝ) :
    shiftedHankelFrequency g ha r = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2)) := by
  rw [shiftedHankelFrequency_apply, Complex.norm_real, Real.norm_eq_abs]
  congr 3
  rw [mul_pow, mul_pow, sq_abs]
  ring

set_option maxHeartbeats 800000 in
lemma shiftedHankelFrequency_norm {a b : ℝ} (g : WinTest a b) (ha : 0 < a) (z : ℂ) :
    shiftedHankelFrequency g ha z = shiftedHankelFrequency g ha (‖z‖ : ℝ) := by
  simp only [shiftedHankelFrequency_apply, Complex.norm_of_nonneg (norm_nonneg z)]

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Adapted from Erdos287/KuznetsovRadial/SameSignHankelInversion.lean (erdos-287) ; modified: generalised test class
section
namespace BlueMod.SearsW.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open Erdos287.BesselTransform
open BlueMod.SearsW.BesselTransform
open Erdos287.SpectralProbe
open BlueMod.SearsW.SpectralProbe
open Erdos287.KuznetsovRadial BlueMod.CRK
open scoped Topology FourierTransform


set_option maxHeartbeats 800000 in
lemma integrable_hankelSourceTransform_kernel {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) (s : ℝ) :
    IntegrableOn (fun r : ℝ => nAtiveJNat 0 (s * r) * g.physical r) (Ioi 0) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hc : Continuous (fun r : ℝ => nAtiveJNat 0 (s * r) * g.physical r) := by
    have hcont := (logTest_physical_contDiff g hY).continuous
    exact ((continuous_nAtiveJNat 0).comp (continuous_const.mul Complex.continuous_ofReal)).mul hcont
  apply hg.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun r => by
    rw [norm_mul]
    have hJ := norm_nAtiveJNat_zero_real_le_one (s * r)
    simp only [Complex.ofReal_mul] at hJ
    exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)

set_option maxHeartbeats 800000 in
theorem continuous_hankelSourceTransform {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    Continuous (hankelSourceTransform g) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  unfold hankelSourceTransform
  apply continuousAt_of_dominated (bound := fun r : ℝ => ‖g.physical r‖)
  · exact Eventually.of_forall (fun t => (integrable_hankelSourceTransform_kernel g hY t).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    exact Eventually.of_forall (fun r => by
      rw [norm_mul]
      have hJ := norm_nAtiveJNat_zero_real_le_one (t * r)
      simp only [Complex.ofReal_mul] at hJ
      exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)
  · exact (((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).norm).integrableOn
  · exact Eventually.of_forall (fun r => by
      have hc : Continuous (fun t : ℝ => nAtiveJNat 0 (t * r) * g.physical r) := by exact ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
      exact hc.continuousAt)

set_option maxHeartbeats 800000 in
theorem integrable_hankelSourceTransform_weight {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (𝓕 (radialHankelSchwartz g hY))).integrableOn (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r)) := by
    funext r
    rw [radialHankelSchwartz_fourier_real]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

set_option maxHeartbeats 800000 in
theorem hankelSourceTransform_inverse {Y Y' : ℝ} (g : WinTest Y Y') (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x / (x : ℂ) = ∫ s : ℝ in Ioi 0,
      nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
  have hi := radialSchwartz_inverse_real (𝓕 (radialHankelSchwartz g hY))
    (radialHankelSchwartz_fourier_norm g hY) x
  rw [fourierInv_fourier_eq, radialHankelSchwartz_real g hY hx.le] at hi
  simp_rw [radialHankelSchwartz_fourier_real] at hi
  let G : ℝ → ℂ := fun s => nAtiveJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nAtiveJNat 0 ((2 * Real.pi * x * r : ℝ) : ℂ) *
          ((r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r))) := hi
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0, G (2 * Real.pi * r) := by
      refine congrArg (HMul.hMul _) ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by
        dsimp only [G]
        rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
        push_cast
        ring)
    _ = _ := by
      have hh := integral_comp_mul_left_Ioi' G 0 (by positivity : 0 < 2 * Real.pi)
      rw [mul_zero, Algebra.smul_def] at hh
      convert! hh using 1

end

end BlueMod.SearsW.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselSameEdge.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private def pk89ee02_edgeNu (r : ℝ) : ℂ := 2 * ((thpar r : ℂ) + (tpar r : ℂ) * Complex.I)

private def pk89ee02_edgeF (φ : ℝ → ℂ) (r x : ℝ) : ℂ :=
  (Complex.besselJ (pk89ee02_edgeNu r) (x : ℂ) - Complex.besselJ (-pk89ee02_edgeNu r) (x : ℂ)) /
    Complex.sin (Real.pi * pk89ee02_edgeNu r) / (x : ℂ) * φ x

private lemma pk89ee02_continuous_edgeNu : Continuous pk89ee02_edgeNu := by
  have h1 : Continuous fun r : ℝ => thpar r := (continuous_const.sub continuous_id).sqrt
  have h2 : Continuous fun r : ℝ => tpar r := (continuous_id.sub continuous_const).sqrt
  exact continuous_const.mul ((Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const))

private lemma pk89ee02_edgeNu_edge : pk89ee02_edgeNu (3 / 16) = 1 / 2 := by
  have h1 : thpar (3 / 16) = 1 / 4 := by
    unfold thpar
    rw [show (1 / 4 : ℝ) - 3 / 16 = (1 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : tpar (3 / 16) = 0 := by
    unfold tpar
    exact Real.sqrt_eq_zero'.mpr (by norm_num)
  rw [pk89ee02_edgeNu, h1, h2]
  push_cast
  ring

private lemma pk89ee02_edgeNu_of_le {r : ℝ} (hr : r ≤ 1 / 4) : pk89ee02_edgeNu r = ((2 * thpar r : ℝ) : ℂ) := by
  have h2 : tpar r = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
  rw [pk89ee02_edgeNu, h2]
  push_cast
  ring

private lemma pk89ee02_thpar_le_quarter {r : ℝ} (hr : 3 / 16 ≤ r) : thpar r ≤ 1 / 4 := by
  unfold thpar
  rw [Real.sqrt_le_left (by norm_num)]
  have : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
  linarith

open Erdos287.BesselSeries in

private lemma pk89ee02_norm_remainder_le_exp_two {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    ‖remainder w z‖ ≤ Real.exp (2 * ‖w‖) := by
  have hs := Real.summable_pow_div_factorial (2 * ‖w‖)
  have ht := hs.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hn : Summable (fun n : ℕ => ‖term w z (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_term_le_exponential hz w (n + 1)) ht
  have he : (∑' n : ℕ, (2 * ‖w‖) ^ n / (n.factorial : ℝ)) = Real.exp (2 * ‖w‖) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at htail
  rw [he] at htail
  calc ‖remainder w z‖ ≤ ∑' n : ℕ, ‖term w z (n + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (2 * ‖w‖) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      hn.tsum_le_tsum (fun n => norm_term_le_exponential hz w (n + 1)) ht
    _ ≤ Real.exp (2 * ‖w‖) := by linarith only [htail]

private lemma pk89ee02_exists_gamma_inv_bound : ∃ C : ℝ, ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
    ‖(Complex.Gamma ((s : ℂ) + 1))⁻¹‖ ≤ C := by
  have hc : Continuous fun s : ℝ => (Complex.Gamma ((s : ℂ) + 1))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp
      (Complex.continuous_ofReal.add continuous_const)
  exact isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn

private lemma pk89ee02_rpow_le_of_mem {a b x s : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b)
    (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    (x / 2) ^ s ≤ (b / 2) ^ (1 / 2 : ℝ) + (a / 2) ^ (-(1 / 2) : ℝ) := by
  have hx0 : 0 < x / 2 := by linarith [hx.1]
  have h1 : 0 ≤ (b / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hx.1, hx.2]) _
  have h2 : 0 ≤ (a / 2) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 1 (x / 2) with h | h
  · have e1 : (x / 2) ^ s ≤ (x / 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hs.2
    have e2 : (x / 2) ^ (1 / 2 : ℝ) ≤ (b / 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0.le (by linarith [hx.2]) (by norm_num)
    linarith
  · have e1 : (x / 2) ^ s ≤ (x / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 h.le hs.1
    have e2 : (x / 2) ^ (-(1 / 2) : ℝ) ≤ (a / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hx.1]) (by norm_num)
    linarith

private lemma pk89ee02_exists_besselJ_bound {a b : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ x ∈ Icc a b, ‖Complex.besselJ (s : ℂ) (x : ℂ)‖ ≤ C := by
  obtain ⟨CG, hCG⟩ := pk89ee02_exists_gamma_inv_bound
  refine ⟨max (((b / 2) ^ (1 / 2 : ℝ) + (a / 2) ^ (-(1 / 2) : ℝ)) * max CG 0 *
    (1 + Real.exp (2 * (b ^ 2 / 4)))) 0, le_max_right _ _, ?_⟩
  intro s hs x hx
  refine le_trans ?_ (le_max_left _ _)
  have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
  have hP0 : 0 ≤ (b / 2) ^ (1 / 2 : ℝ) + (a / 2) ^ (-(1 / 2) : ℝ) :=
    (add_nonneg) (Real.rpow_nonneg (by linarith [hx.2]) _) (Real.rpow_nonneg (by linarith) _)
  have hre : -(1 / 2 : ℝ) ≤ (s : ℂ).re := by rw [Complex.ofReal_re]; exact hs.1
  have hp : ‖((x : ℂ) / 2) ^ (s : ℂ)‖ = (x / 2) ^ s := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.ofReal_re]
  have hR : ‖1 + Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (s : ℂ)‖ ≤
      1 + Real.exp (2 * (b ^ 2 / 4)) := by
    have h1 := pk89ee02_norm_remainder_le_exp_two hre (-((x : ℂ) / 2) ^ 2)
    rw [norm_neg, Erdos287.BesselSeries.norm_square_argument hx0.le] at h1
    have h2 : Real.exp (2 * (x ^ 2 / 4)) ≤ Real.exp (2 * (b ^ 2 / 4)) := by
      apply Real.exp_le_exp.mpr
      have : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
      linarith
    calc _ ≤ ‖(1 : ℂ)‖ + ‖Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (s : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  have hG : ‖(Complex.Gamma ((s : ℂ) + 1))⁻¹‖ ≤ max CG 0 := (hCG s hs).trans (le_max_left _ _)
  rw [Erdos287.BesselSeries.besselJ_eq_prefactor_mul_remainder hre]
  calc ‖((x : ℂ) / 2) ^ (s : ℂ) / Complex.Gamma ((s : ℂ) + 1) *
        (1 + Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (s : ℂ))‖
      = (x / 2) ^ s * ‖(Complex.Gamma ((s : ℂ) + 1))⁻¹‖ *
        ‖1 + Erdos287.BesselSeries.remainder (-((x : ℂ) / 2) ^ 2) (s : ℂ)‖ := by
        rw [norm_mul, norm_div, norm_inv, hp]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul (pk89ee02_rpow_le_of_mem ha hx hs) hG (norm_nonneg _) hP0) hR
        (norm_nonneg _) (mul_nonneg hP0 (le_max_right _ _))

theorem multSame0_tendsto_edge {φ : ℝ → ℂ} (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    Filter.Tendsto (multSame0 φ) (nhdsWithin (3 / 16 : ℝ) (Set.Ioi (3 / 16)))
      (nhds (multSame0 φ (3 / 16))) := by
  have hzero : ∀ x, x ∉ Icc a b → φ x = 0 := fun x hx => by
    by_contra h
    exact hx (hs h)
  have hnu := pk89ee02_continuous_edgeNu
  have hsin_cont : Continuous fun r : ℝ => Complex.sin (Real.pi * pk89ee02_edgeNu r) :=
    Complex.continuous_sin.comp (continuous_const.mul hnu)
  have hsin_edge : Complex.sin (Real.pi * pk89ee02_edgeNu (3 / 16)) = 1 := by
    rw [pk89ee02_edgeNu_edge, show (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 by ring]
    exact Complex.sin_pi_div_two

  have hlim : ∀ x : ℝ, Tendsto (fun r => pk89ee02_edgeF φ r x) (𝓝[>] (3 / 16 : ℝ))
      (𝓝 (pk89ee02_edgeF φ (3 / 16) x)) := by
    intro x
    by_cases hx : x ∈ Icc a b
    · have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hJ := (Erdos287.KuznetsovRadial.differentiable_nAtiveJ_order_pos hx0).continuous
      have h1 : Continuous fun r => Complex.besselJ (pk89ee02_edgeNu r) (x : ℂ) := hJ.comp hnu
      have h2 : Continuous fun r => Complex.besselJ (-pk89ee02_edgeNu r) (x : ℂ) := hJ.comp hnu.neg
      have hne : (fun r : ℝ => Complex.sin (Real.pi * pk89ee02_edgeNu r)) (3 / 16) ≠ 0 := by
        simp only [hsin_edge]
        exact one_ne_zero
      have hc : ContinuousAt (fun r => pk89ee02_edgeF φ r x) (3 / 16) := by
        have := ((((h1.sub h2).continuousAt).div hsin_cont.continuousAt hne).div_const
          (x : ℂ)).mul_const (φ x)
        exact this
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · have h0 : ∀ r, pk89ee02_edgeF φ r x = 0 := fun r => by simp [pk89ee02_edgeF, hzero x hx]
      simp only [h0]
      exact tendsto_const_nhds

  have hmeas : ∀ r, AEStronglyMeasurable (pk89ee02_edgeF φ r) (volume.restrict (Ioi (0 : ℝ))) := by
    intro r
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hJ : ∀ ν : ℂ, ContinuousAt (fun y : ℝ => Complex.besselJ ν (y : ℂ)) x := fun ν =>
      (Complex.analyticAt_besselJ ν (Complex.ofReal_mem_slitPlane.mpr hx0)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have := ((((hJ (pk89ee02_edgeNu r)).sub (hJ (-pk89ee02_edgeNu r))).div_const
      (Complex.sin (Real.pi * pk89ee02_edgeNu r))).div Complex.continuous_ofReal.continuousAt hxne).mul
        hφ.continuousAt
    exact this.continuousWithinAt

  obtain ⟨C, hC0, hC⟩ := pk89ee02_exists_besselJ_bound (b := b) ha
  have hev_Ioo : ∀ᶠ r in 𝓝[>] (3 / 16 : ℝ), r ∈ Ioo (3 / 16 : ℝ) (1 / 4) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hev_sin : ∀ᶠ r in 𝓝[>] (3 / 16 : ℝ), (1 / 2 : ℝ) < ‖Complex.sin (Real.pi * pk89ee02_edgeNu r)‖ := by
    have h0 : Tendsto (fun r : ℝ => ‖Complex.sin (Real.pi * pk89ee02_edgeNu r)‖) (𝓝 (3 / 16 : ℝ))
        (𝓝 ‖Complex.sin (Real.pi * pk89ee02_edgeNu (3 / 16))‖) := (hsin_cont.tendsto _).norm
    rw [hsin_edge, norm_one] at h0
    exact (h0.eventually_const_lt (by norm_num)).filter_mono nhdsWithin_le_nhds
  have hbound : ∀ᶠ r in 𝓝[>] (3 / 16 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖pk89ee02_edgeF φ r x‖ ≤ 4 * C / a * ‖φ x‖ := by
    filter_upwards [hev_Ioo, hev_sin] with r hr hsr
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : x ∈ Icc a b
    · have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hnu_r : pk89ee02_edgeNu r = ((2 * thpar r : ℝ) : ℂ) := pk89ee02_edgeNu_of_le hr.2.le
      have hth0 : 0 ≤ thpar r := Real.sqrt_nonneg _
      have hth1 : thpar r ≤ 1 / 4 := pk89ee02_thpar_le_quarter hr.1.le
      have hs1 : 2 * thpar r ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, by linarith⟩
      have hs2 : -(2 * thpar r) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, by linarith⟩
      have hJ1 := hC _ hs1 x hx
      have hJ2 := hC _ hs2 x hx
      have hneg : -pk89ee02_edgeNu r = ((-(2 * thpar r) : ℝ) : ℂ) := by
        rw [hnu_r]
        push_cast
        ring
      have hdiff : ‖Complex.besselJ (pk89ee02_edgeNu r) (x : ℂ) - Complex.besselJ (-pk89ee02_edgeNu r) (x : ℂ)‖ ≤
          2 * C := by
        rw [hneg, hnu_r]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ C + C := add_le_add hJ1 hJ2
          _ = 2 * C := by ring
      have hxn : ‖(x : ℂ)‖ = x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      rw [pk89ee02_edgeF, norm_mul, norm_div, norm_div, hxn]
      have e1 := div_le_div₀ (by linarith) hdiff (by norm_num) hsr.le
      have e2 := div_le_div₀ (div_nonneg (by linarith) (by norm_num)) e1 ha hx.1
      calc _ ≤ 2 * C / (1 / 2) / a * ‖φ x‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
        _ = 4 * C / a * ‖φ x‖ := by ring
    · simp [pk89ee02_edgeF, hzero x hx]

  have hcs : HasCompactSupport φ := HasCompactSupport.intro isCompact_Icc hzero
  have hint : Integrable (fun x => 4 * C / a * ‖φ x‖) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hφ.integrable_of_hasCompactSupport hcs).norm.const_mul (4 * C / a)).restrict
  have hDCT := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := 𝓝[>] (3 / 16 : ℝ)) (F := pk89ee02_edgeF φ) (f := pk89ee02_edgeF φ (3 / 16))
    (fun x => 4 * C / a * ‖φ x‖) (Eventually.of_forall hmeas) hbound hint
    (Eventually.of_forall hlim)
  exact hDCT.const_mul (2 : ℂ)

end

end BlueMod.FI.Bessel
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/BesselSame.lean (this project)
section
namespace BlueMod.FI.Bessel

noncomputable section

open MeasureTheory Set Filter BlueMod.FI
open scoped Topology ContDiff

def nuS (r : ℝ) : ℂ := 2 * ((thpar r : ℂ) + (tpar r : ℂ) * Complex.I)

def repR (f : ℝ → ℂ) (ν : ℂ) : ℂ := ∫ v in Ici (0 : ℝ), Complex.cosh (ν * (v : ℂ)) * Fe f 0 v

lemma multSame0_eq_log (φ : ℝ → ℂ) (r : ℝ) :
    multSame0 φ r = 2 * ∫ u : ℝ, (Complex.besselJ (nuS r) (Real.exp u : ℂ) -
      Complex.besselJ (-nuS r) (Real.exp u : ℂ)) / Complex.sin ((Real.pi : ℂ) * nuS r) * gj φ 0 u := by
  have h := integral_comp_log_Ioi_zero
    (fun u : ℝ => (Complex.besselJ (nuS r) (Real.exp u : ℂ) -
      Complex.besselJ (-nuS r) (Real.exp u : ℂ)) / Complex.sin ((Real.pi : ℂ) * nuS r) * gj φ 0 u)
  rw [← h]
  simp only [multSame0]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  simp only [nuS, gj, euler_zero, Real.exp_log hx', Complex.real_smul]
  push_cast
  ring

lemma multSame0_eq_rep {φ : ℝ → ℂ} {r : ℝ} (hf : ContDiff ℝ ∞ (gj φ 0))
    (hc : HasCompactSupport (gj φ 0)) (hν : nuS r ∈ Erdos287.BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * nuS r) ≠ 0) :
    multSame0 φ r =
      -2 / ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * nuS r / 2)) * repR (gj φ 0) (nuS r) := by
  have hrep := integral_besselJ_diff_eq hf hc hν hs
  have hlog := multSame0_eq_log φ r
  unfold repR
  rw [hlog, ← hrep]
  generalize nuS r = ν at hs ⊢
  have hdouble : Complex.sin ((Real.pi : ℂ) * ν) =
      2 * Complex.sin ((Real.pi : ℂ) * ν / 2) * Complex.cos ((Real.pi : ℂ) * ν / 2) := by
    rw [← Complex.sin_two_mul]; congr 1; ring
  have hsin2 : Complex.sin ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro h; apply hs; rw [hdouble, h]; ring
  have hcos2 : Complex.cos ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
    intro h; apply hs; rw [hdouble, h]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : (∫ u : ℝ, (Complex.besselJ ν (Real.exp u : ℂ) - Complex.besselJ (-ν) (Real.exp u : ℂ)) /
      Complex.sin ((Real.pi : ℂ) * ν) * gj φ 0 u) =
      -(1 / Complex.sin ((Real.pi : ℂ) * ν)) * ∫ u : ℝ, (Complex.besselJ (-ν) (Real.exp u : ℂ) -
        Complex.besselJ ν (Real.exp u : ℂ)) * gj φ 0 u := by
    rw [← integral_const_mul]
    congr 1; funext u; ring
  rw [hint, hdouble]
  field_simp

lemma continuousAt_repR {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContinuousAt (repR f) 0 := by
  have hFe := continuous_Fe_of_nonneg hf.continuous hc (le_refl (0 : ℝ))
  have hmeas : ∀ ν : ℂ, AEStronglyMeasurable (fun v : ℝ => Complex.cosh (ν * (v : ℂ)) * Fe f 0 v)
      (volume.restrict (Ici (0 : ℝ))) := by
    intro ν
    have hc1 : Continuous fun v : ℝ => Complex.cosh (ν * (v : ℂ)) :=
      Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)
    exact (hc1.mul hFe).aestronglyMeasurable
  have hcont : ∀ v : ℝ, ContinuousAt (fun ν : ℂ => Complex.cosh (ν * (v : ℂ)) * Fe f 0 v) 0 := by
    intro v
    have hc1 : Continuous fun ν : ℂ => Complex.cosh (ν * (v : ℂ)) :=
      Complex.continuous_cosh.comp (continuous_id.mul continuous_const)
    exact (hc1.mul continuous_const).continuousAt
  have hbd : ∀ᶠ ν : ℂ in 𝓝 0, ∀ᵐ v : ℝ ∂(volume.restrict (Ici (0 : ℝ))),
      ‖Complex.cosh (ν * (v : ℂ)) * Fe f 0 v‖ ≤ 4 * A2 f * (1 + v ^ 2)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ν hν
    have h1 : ‖ν‖ < 1 := mem_ball_zero_iff.mp hν
    have h2 : |ν.re| ≤ 1 := (Complex.abs_re_le_norm ν).trans h1.le
    exact Eventually.of_forall (norm_coshFe_le hf hc h2 le_rfl)
  have hint : Integrable (fun v : ℝ => 4 * A2 f * (1 + v ^ 2)⁻¹) (volume.restrict (Ici (0 : ℝ))) :=
    (integrable_inv_one_add_sq.const_mul (4 * A2 f)).integrableOn
  have key := continuousAt_of_dominated (Eventually.of_forall hmeas) hbd hint
    (Eventually.of_forall hcont)
  exact key

lemma nuS_of_ge {r : ℝ} (hr : 1 / 4 ≤ r) : nuS r = ((2 * tpar r : ℝ) : ℂ) * Complex.I := by
  rw [nuS, thpar_eq_zero hr]; push_cast; ring

lemma nuS_of_le {r : ℝ} (hr : r ≤ 1 / 4) : nuS r = ((2 * thpar r : ℝ) : ℂ) := by
  rw [nuS, tpar_eq_zero hr]; push_cast; ring

lemma nuS_quarter : nuS (1 / 4) = 0 := by
  rw [nuS_of_le le_rfl, thpar_eq_zero le_rfl]; simp

lemma continuous_nuS : Continuous nuS := by
  have h1 : Continuous fun r : ℝ => Real.sqrt (1 / 4 - r) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have h2 : Continuous fun r : ℝ => Real.sqrt (r - 1 / 4) :=
    Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  unfold nuS thpar tpar
  exact continuous_const.mul ((Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const))

lemma thpar_bounds {r : ℝ} (h1 : 3 / 16 < r) (hr : r < 1 / 4) : 0 < thpar r ∧ thpar r < 1 / 4 := by
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [thpar, Real.sqrt_lt' (by norm_num)]
  norm_num
  linarith

lemma strip_of_gt {r : ℝ} (hr : 1 / 4 < r) :
    nuS r ∈ Erdos287.BesselConnection.orderStrip ∧ Complex.sin ((Real.pi : ℂ) * nuS r) ≠ 0 := by
  have ht : 0 < tpar r := Real.sqrt_pos.mpr (by linarith)
  rw [nuS_of_ge hr.le]
  refine ⟨?_, ?_⟩
  · show -(1 / 2 : ℝ) < (((2 * tpar r : ℝ) : ℂ) * Complex.I).re ∧
      (((2 * tpar r : ℝ) : ℂ) * Complex.I).re < 1 / 2
    rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    norm_num
  · have e : (Real.pi : ℂ) * (((2 * tpar r : ℝ) : ℂ) * Complex.I) =
        ((Real.pi * (2 * tpar r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr
      (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (by linarith))).ne'

lemma strip_of_lt {r : ℝ} (h1 : 3 / 16 < r) (hr : r < 1 / 4) :
    nuS r ∈ Erdos287.BesselConnection.orderStrip ∧ Complex.sin ((Real.pi : ℂ) * nuS r) ≠ 0 := by
  obtain ⟨hθ0, hθ1⟩ := thpar_bounds h1 hr
  rw [nuS_of_le hr.le]
  refine ⟨?_, ?_⟩
  · show -(1 / 2 : ℝ) < (((2 * thpar r : ℝ) : ℂ)).re ∧ (((2 * thpar r : ℝ) : ℂ)).re < 1 / 2
    rw [Complex.ofReal_re]
    constructor <;> linarith
  · rw [show (Real.pi : ℂ) * ((2 * thpar r : ℝ) : ℂ) = ((Real.pi * (2 * thpar r) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_sin]
    refine Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith)) ?_).ne'
    nlinarith [mul_pos Real.pi_pos (by linarith : (0 : ℝ) < 1 - 2 * thpar r)]

lemma cos_nuS_of_ge {r : ℝ} (hr : 1 / 4 ≤ r) :
    Complex.cos ((Real.pi : ℂ) * nuS r / 2) = (Real.cosh (Real.pi * tpar r) : ℂ) := by
  rw [nuS_of_ge hr, show (Real.pi : ℂ) * (((2 * tpar r : ℝ) : ℂ) * Complex.I) / 2 =
    ((Real.pi * tpar r : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cos_mul_I,
    Complex.ofReal_cosh]

lemma half_le_norm_cos_nuS {r : ℝ} (h1 : 3 / 16 < r) (hr : r < 1 / 4) :
    1 / 2 ≤ ‖Complex.cos ((Real.pi : ℂ) * nuS r / 2)‖ := by
  obtain ⟨hθ0, hθ1⟩ := thpar_bounds h1 hr
  rw [nuS_of_le hr.le, show (Real.pi : ℂ) * ((2 * thpar r : ℝ) : ℂ) / 2 =
    ((Real.pi * thpar r : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos, Complex.norm_real,
    Real.norm_eq_abs]
  have hpi := Real.pi_pos
  have hc : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi * thpar r) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hpi.le hθ0.le) (by linarith)
      (by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ 1 / 3 - thpar r)])
  rw [Real.cos_pi_div_three] at hc
  exact hc.trans (le_abs_self _)

lemma repR_of_ge (f : ℝ → ℂ) {r : ℝ} (hr : 1 / 4 ≤ r) :
    repR f (nuS r) = ∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe f 0 v := by
  unfold repR
  refine setIntegral_congr_fun measurableSet_Ici (fun v _ => ?_)
  show Complex.cosh (nuS r * (v : ℂ)) * Fe f 0 v = (Real.cos (2 * tpar r * v) : ℂ) * Fe f 0 v
  rw [nuS_of_ge hr, show ((2 * tpar r : ℝ) : ℂ) * Complex.I * (v : ℂ) =
    ((2 * tpar r * v : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cosh_mul_I,
    Complex.ofReal_cos]

lemma norm_neg_two : ‖(-2 : ℂ)‖ = 2 := by simp

lemma norm_multSame0_mid {φ : ℝ → ℂ} {r : ℝ} (hf : ContDiff ℝ ∞ (gj φ 0))
    (hc : HasCompactSupport (gj φ 0)) (h1 : 3 / 16 < r) (hr : r < 1 / 4) :
    ‖multSame0 φ r‖ ≤ 16 * A2 (gj φ 0) := by
  obtain ⟨hν, hs⟩ := strip_of_lt h1 hr
  obtain ⟨hθ0, hθ1⟩ := thpar_bounds h1 hr
  have hcos := half_le_norm_cos_nuS h1 hr
  have hR : ‖repR (gj φ 0) (nuS r)‖ ≤ 4 * Real.pi * A2 (gj φ 0) := by
    apply norm_integral_coshFe_le hf hc
    rw [nuS_of_le hr.le, Complex.ofReal_re, abs_le]
    constructor <;> linarith
  rw [multSame0_eq_rep hf hc hν hs, norm_mul, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_neg_two]
  have hpi := Real.pi_pos
  have hA := A2_nonneg (gj φ 0)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hA hpi.le) (sub_nonneg.mpr hcos)]

lemma norm_multSame0_eq_of_gt {φ : ℝ → ℂ} {r : ℝ} (hf : ContDiff ℝ ∞ (gj φ 0))
    (hc : HasCompactSupport (gj φ 0)) (hr : 1 / 4 < r) :
    ‖multSame0 φ r‖ = 2 / (Real.pi * Real.cosh (Real.pi * tpar r)) *
      ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ := by
  obtain ⟨hν, hs⟩ := strip_of_gt hr
  rw [multSame0_eq_rep hf hc hν hs, repR_of_ge _ hr.le, cos_nuS_of_ge hr.le, norm_mul, norm_div,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg (Real.cosh_pos _).le, norm_neg_two]

lemma eventually_strip_quarter :
    ∀ᶠ r in 𝓝[≠] (1 / 4 : ℝ), nuS r ∈ Erdos287.BesselConnection.orderStrip ∧
      Complex.sin ((Real.pi : ℂ) * nuS r) ≠ 0 := by
  have hI : Ioo (3 / 16 : ℝ) (5 / 16) ∈ 𝓝 (1 / 4 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with r hr hne
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with h | h
  · exact strip_of_lt hr.1 h
  · exact strip_of_gt h

lemma tendsto_multSame0_quarter {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ (gj φ 0))
    (hc : HasCompactSupport (gj φ 0)) :
    Tendsto (multSame0 φ) (𝓝[≠] (1 / 4 : ℝ)) (𝓝 (-2 / (Real.pi : ℂ) * repR (gj φ 0) 0)) := by
  have hnu : Tendsto nuS (𝓝 (1 / 4 : ℝ)) (𝓝 0) := by
    have := continuous_nuS.tendsto (1 / 4 : ℝ); rwa [nuS_quarter] at this
  have h1 : Tendsto (fun r => repR (gj φ 0) (nuS r)) (𝓝 (1 / 4 : ℝ)) (𝓝 (repR (gj φ 0) 0)) :=
    (continuousAt_repR hf hc).tendsto.comp hnu
  have hcc : Continuous fun r : ℝ => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * nuS r / 2) :=
    continuous_const.mul (Complex.continuous_cos.comp
      ((continuous_const.mul continuous_nuS).div_const 2))
  have h2 : Tendsto (fun r : ℝ => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * nuS r / 2))
      (𝓝 (1 / 4 : ℝ)) (𝓝 (Real.pi : ℂ)) := by
    have := hcc.tendsto (1 / 4 : ℝ)
    simp only [nuS_quarter, mul_zero, zero_div, Complex.cos_zero, mul_one] at this
    exact this
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 : Tendsto (fun _ : ℝ => (-2 : ℂ)) (𝓝 (1 / 4 : ℝ)) (𝓝 (-2)) := tendsto_const_nhds
  have h3 := (h0.div h2 hpi).mul h1
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_strip_quarter] with r hr
  exact (multSame0_eq_rep hf hc hr.1 hr.2).symm

section budget

variable {y0 c1 N : ℝ} {φ : ℝ → ℂ}

lemma A2_gj_le (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) (j : ℕ) (hj : j ≤ 4) :
    A2 (gj φ j) ≤ 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) := by
  have hN := testClass_N_nonneg hφ
  have d1 : deriv (gj φ j) = gj φ (j + 1) := deriv_gj hφ.1 j
  have d2 : deriv (gj φ (j + 1)) = gj φ (j + 1 + 1) := deriv_gj hφ.1 (j + 1)
  rw [← log_hi_sub_lo hy0 hc1]
  unfold A2
  rw [d1, d2]
  apply integral_le_of_supp (log_lo_le_hi hy0 hc1)
  · intro u hu
    simp [gj_eq_zero (by positivity : 0 < y0 / c1) hφ.2.1 _ u hu]
  · intro u hu
    obtain ⟨_, he, _⟩ := exp_facts hy0 hc1 hu
    rw [Real.norm_of_nonneg (by positivity)]
    have hb : ‖gj φ (j + 1 + 1) u - 3 * gj φ (j + 1) u + 2 * gj φ j u‖ ≤ N + 3 * N + 2 * N :=
      norm_add_le_of_le (norm_sub_le_of_le (hφ.2.2 (j + 1 + 1) (by omega) _)
        (norm_ofNat_mul_le 3 (hφ.2.2 (j + 1) (by omega) _)))
        (norm_ofNat_mul_le 2 (hφ.2.2 j (by omega) _))
    calc ‖gj φ (j + 1 + 1) u - 3 * gj φ (j + 1) u + 2 * gj φ j u‖ * Real.exp (-2 * u)
        ≤ (N + 3 * N + 2 * N) * (c1 ^ 2 / y0 ^ 2) :=
          mul_le_mul hb he (Real.exp_pos _).le (by linarith)
      _ = 6 * N * (c1 ^ 2 / y0 ^ 2) := by ring

lemma norm_multSame0_low (hy0 : 1 ≤ y0) (hc1 : 1 ≤ c1) (hφ : TestClass y0 c1 N φ) {r : ℝ}
    (h1 : 3 / 16 ≤ r) (hr : r < 1 / 4) : ‖multSame0 φ r‖ ≤ 16 * A2 (gj φ 0) := by
  have hf := contDiff_f hφ
  have hc := compact_f hy0 hc1 hφ
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]
    have hT := multSame0_tendsto_edge hφ.1.continuous (by positivity : 0 < y0 / c1) hφ.2.1
    apply le_of_tendsto hT.norm
    filter_upwards [Ioo_mem_nhdsGT (show (3 / 16 : ℝ) < 1 / 4 by norm_num)] with s hs
    exact norm_multSame0_mid hf hc hs.1 hs.2
  · exact norm_multSame0_mid hf hc h hr

end budget

end

end BlueMod.FI.Bessel

namespace BlueMod.FI

open Bessel MeasureTheory Set Filter

theorem fiBessel_same' (c1 : ℝ) (hc1 : 1 ≤ c1) : ∃ K : ℝ, 0 < K ∧
    ∀ (y0 N : ℝ) (φ : ℝ → ℂ), 1 ≤ y0 → TestClass y0 c1 N φ →
      ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame φ r‖ ≤ K * N / y0 * rho y0 r := by
  have hL : 0 ≤ Real.log c1 := Real.log_nonneg hc1
  refine ⟨192 * c1 ^ 2 * Real.log c1 + 1, by positivity, ?_⟩
  intro y0 N φ hy0 hφ r hr
  have hN := testClass_N_nonneg hφ
  have hy : 0 < y0 := by linarith
  have hf := contDiff_f hφ
  have hc := compact_f hy0 hc1 hφ
  have hpi := Real.pi_pos
  set K := 192 * c1 ^ 2 * Real.log c1 + 1 with hK
  set a := 6 * N * (c1 ^ 2 / y0 ^ 2) * (2 * Real.log c1) with ha
  have ha0 : 0 ≤ a := by positivity
  have hA0 : A2 (gj φ 0) ≤ a := A2_gj_le hy0 hc1 hφ 0 (by norm_num)
  have hM0 : 0 ≤ K * N / y0 := by positivity
  have h16 : 16 * a ≤ K * N / y0 := by
    have e : 16 * a = (192 * c1 ^ 2 * Real.log c1 * N / y0) / y0 := by
      rw [ha]; field_simp; ring
    have hB : 0 ≤ 192 * c1 ^ 2 * Real.log c1 * N / y0 := by positivity
    rw [e]
    calc (192 * c1 ^ 2 * Real.log c1 * N / y0) / y0 ≤ 192 * c1 ^ 2 * Real.log c1 * N / y0 :=
          div_le_self hB hy0
      _ ≤ K * N / y0 := by
          apply div_le_div_of_nonneg_right _ hy.le
          rw [hK]; nlinarith
  have f2 : Real.pi * (16 * a) ≤ Real.pi * (K * N / y0) := mul_le_mul_of_nonneg_left h16 hpi.le
  have f5 : 0 ≤ Real.pi * a := mul_nonneg hpi.le ha0
  have fA : Real.pi * A2 (gj φ 0) ≤ Real.pi * a := mul_le_mul_of_nonneg_left hA0 hpi.le
  rcases lt_or_ge r (1 / 4) with hr4 | hr4
  ·
    have hrho : rho y0 r = 1 := by
      unfold rho wdec
      rw [tpar_eq_zero hr4.le]
      simp [max_eq_left hy.le, hy.ne']
    have hm : multSame φ r = multSame0 φ r := by
      unfold multSame; split_ifs with h
      · exact absurd h hr4.ne
      · rfl
    rw [hrho, mul_one, hm]
    have := norm_multSame0_low hy0 hc1 hφ hr hr4
    linarith
  rcases eq_or_lt_of_le hr4 with hq | hq
  ·
    rw [← hq]
    have hrho : rho y0 (1 / 4) = 1 := by
      unfold rho wdec
      rw [tpar_eq_zero le_rfl]
      simp [max_eq_left hy.le, hy.ne']
    have hm : multSame φ (1 / 4) = -2 / (Real.pi : ℂ) * repR (gj φ 0) 0 := by
      unfold multSame; split_ifs with h
      · exact (tendsto_multSame0_quarter hf hc).limUnder_eq
      · exact absurd rfl h
    rw [hrho, mul_one, hm]
    have hR : ‖repR (gj φ 0) 0‖ ≤ 4 * Real.pi * A2 (gj φ 0) :=
      norm_integral_coshFe_le hf hc (by simp)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_neg_two,
      div_mul_eq_mul_div, div_le_iff₀ hpi]
    linarith
  ·
    have hm : multSame φ r = multSame0 φ r := by
      unfold multSame; split_ifs with h
      · exact absurd h hq.ne'
      · rfl
    rw [hm, norm_multSame0_eq_of_gt hf hc hq]
    have ht0 : 0 < tpar r := Real.sqrt_pos.mpr (by linarith)
    have hsize : ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ ≤
        4 * Real.pi * A2 (gj φ 0) := by
      rw [← repR_of_ge _ hr4]
      apply norm_integral_coshFe_le hf hc
      rw [nuS_of_ge hr4, Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero]
      norm_num
    have hdec := norm_integral_cos_Fe_le hf hc ht0
    have e1 : deriv (gj φ 0) = gj φ 1 := deriv_gj hφ.1 0
    have e2 : deriv (gj φ 1) = gj φ 2 := deriv_gj hφ.1 1
    have e3 : deriv (gj φ 2) = gj φ 3 := deriv_gj hφ.1 2
    rw [e1, e2, e3] at hdec
    have hS : 4 * A2 (gj φ 1) + 6 * A2 (gj φ 2) + 2 * A2 (gj φ 3) ≤ 12 * a := by
      have := A2_gj_le hy0 hc1 hφ 1 (by norm_num)
      have := A2_gj_le hy0 hc1 hφ 2 (by norm_num)
      have := A2_gj_le hy0 hc1 hφ 3 (by norm_num)
      linarith
    have hC := Real.cosh_pos (Real.pi * tpar r)
    have hdec2 : ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ *
        (16 * tpar r ^ 3) ≤ Real.pi * (4 * A2 (gj φ 1) + 6 * A2 (gj φ 2) + 2 * A2 (gj φ 3)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hdec
      exact hdec
    set Rn := ‖∫ v in Ici (0 : ℝ), (Real.cos (2 * tpar r * v) : ℂ) * Fe (gj φ 0) 0 v‖ with hRn
    have e1' : 2 / (Real.pi * Real.cosh (Real.pi * tpar r)) * Rn =
        (2 * Rn / Real.pi) / Real.cosh (Real.pi * tpar r) := by
      rw [div_mul_eq_mul_div, div_div]
    rw [e1']
    rcases le_or_gt (tpar r) y0 with hty | hty
    · have hw : rho y0 r = 1 / Real.cosh (Real.pi * tpar r) := by
        unfold rho wdec
        rw [max_eq_left hty, div_self hy.ne', one_pow, mul_one]
      rw [hw, mul_one_div]
      apply div_le_div_of_nonneg_right _ hC.le
      rw [div_le_iff₀ hpi]
      linarith
    · have hw : rho y0 r = 1 / Real.cosh (Real.pi * tpar r) * (y0 / tpar r) ^ 3 := by
        unfold rho wdec
        rw [max_eq_right hty.le]
      have e2' : K * N / y0 * (1 / Real.cosh (Real.pi * tpar r) * (y0 / tpar r) ^ 3) =
          ((K * N / y0 * y0 ^ 3) / tpar r ^ 3) / Real.cosh (Real.pi * tpar r) := by
        ring
      rw [hw, e2']
      apply div_le_div_of_nonneg_right _ hC.le
      rw [div_le_div_iff₀ hpi (by positivity)]
      have f1 : Real.pi * (4 * A2 (gj φ 1) + 6 * A2 (gj φ 2) + 2 * A2 (gj φ 3)) ≤
          Real.pi * (12 * a) := mul_le_mul_of_nonneg_left hS hpi.le
      have f3 : K * N / y0 ≤ K * N / y0 * y0 ^ 3 := le_mul_of_one_le_right hM0 (one_le_pow₀ hy0)
      have f4 : Real.pi * (K * N / y0) ≤ Real.pi * (K * N / y0 * y0 ^ 3) :=
        mul_le_mul_of_nonneg_left f3 hpi.le
      nlinarith

end BlueMod.FI
end

