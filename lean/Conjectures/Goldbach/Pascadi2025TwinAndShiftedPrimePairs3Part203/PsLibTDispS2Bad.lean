import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorSmoothDiag
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispSmoothPeriodic
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTEOneSmooth

section PsLibTETwoDIScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDI
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section
namespace TwinSwitch.ETwo

/-- The additive phase of an integer coefficient times a modular inverse. -/
noncomputable def phaseInv (a q : ℕ) (c : ℤ) : ℂ :=
  SwitchSqrt.eC ((c : ℝ) * (WeakChen17693.zmodInvNat q a : ℝ) / (q : ℝ))

end TwinSwitch.ETwo
end

section
open Finset
open scoped Classical

namespace TwinSwitch.ETwo

noncomputable section

/-- Physical double sum for the two smooth numerator and denominator variables.
The order of the inverse arguments is that of Li, (85), at auxiliary modulus 1. -/
def DIKernel (ψ : ℕ → ℝ) (N : ℝ) (u v : ℕ) (w : ℤ) : ℂ :=
  ∑ n₁ ∈ Icc 1 ⌈5*N⌉₊, ∑ n₂ ∈ Icc 1 ⌈5*N⌉₊,
    if Nat.Coprime (n₂*u) (n₁*v) then
      (ψ n₁ : ℂ) * (ψ n₂ : ℂ) * phaseInv (n₂*u) (n₁*v) w
    else 0

end

end TwinSwitch.ETwo

namespace TwinSwitch.ETwo
noncomputable section

def diWindow (U : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*U⌋₊).filter fun u => U ≤ (u:ℝ)

def diSign (negative : Bool) (k : ℕ) : ℤ := if negative then -(k : ℤ) else k

def diCost (N U V W : ℝ) : ℝ :=
  N * V * (U * V + W) * (N + N * U) +
  N ^ 3 * V * Real.sqrt ((U * V + W) * U) + N ^ 2 * W * U

/-- Square-norm bound for a physical block, with both smooth variables at
scale N. The same majorant is used in every block. -/
def SpectralAt (x N C : ℝ) (ψ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) ∧
  (∀ n : ℕ, N ≤ (n : ℝ) → (n : ℝ) ≤ 2*N → ψ n = 1) ∧
  ∀ (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ),
    1 ≤ V → 1 ≤ W → W ≤ U*V →
    x ^ (16/1000 : ℝ) ≤ U → U ≤ x → V ≤ x →
    ‖∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * DIKernel ψ N u v (diSign negative k)‖ ^ 2 ≤
      C * x ^ (1/10^12 : ℝ) * diCost N U V W *
       (∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
         ‖B u v (diSign negative k)‖ ^ 2)

def SpectralInput : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ N : ℝ, 1 < N → x ^ (3/10 : ℝ) ≤ N → N ≤ x →
    ∃ ψ : ℕ → ℝ, SpectralAt x N C ψ

end
end TwinSwitch.ETwo
end

end PsLibTETwoDIScope

section PsLibTETwoDefsScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDefs
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.ETwo
noncomputable section

def qWindow (Q : ℕ) : Finset ℕ :=
  (Icc 1 (3*Q)).filter fun q => Q ≤ 2*q ∧ Odd q

def freqs (H : ℕ) : Finset ℤ := (Icc (-(H:ℤ)) H).erase 0

def pairCond (q i j : ℕ) : Prop := i ≠ j ∧ Nat.Coprime i j ∧ i % q = j % q

def modCond (i j t u : ℕ) : Prop :=
  Nat.Coprime t u ∧ Odd t ∧ Odd u ∧ Nat.Coprime i t ∧ Nat.Coprime j u

def compDiv (q i j : ℕ) : ℤ := ((i : ℤ) - j) / (q : ℤ)

/-- The two elementary frequencies accompanying the modular inverse in Li (77).
The optional translation of the long cutoff is $M₀$. -/
def smoothPhase (M : ℕ) (M₀ : ℝ) (q i t u : ℕ) (h : ℤ) : ℂ :=
  bumpHat ((h:ℝ)*M / ((q:ℝ)*t*u)) *
    eC (-(h:ℝ)*M₀ / ((q:ℝ)*t*u)) *
    eC (2*(h:ℝ) / ((q:ℝ)*t*u*i))

def rawInner (lwt : ℕ → ℂ) (M H T : ℕ) (M₀ : ℝ) (q i j : ℕ) : ℂ :=
  ∑ t ∈ Icc T (4*T), ∑ u ∈ Icc T (4*T),
    if modCond i j t u then
      lwt t * conj (lwt u) / ((t:ℂ)*u) *
        ∑ h ∈ freqs H,
          (smoothPhase M M₀ q i t u h / (q:ℂ)) *
            phaseInv (j*t) (i*u) (2*h*compDiv q i j)
    else 0

/-- Li §4 and §11.2, with e = d = 1, residue 2 and distinct numerator primes.
Each modulus t is a product of two factors, so its window is [RS,4RS]. -/
def raw (α lwt : ℕ → ℂ) (M N Q R S H : ℕ) (M₀ : ℝ) : ℂ :=
  ∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
    if pairCond q i j then
      (bumpFun ((q:ℝ)/Q):ℂ) * α i * conj (α j) *
        rawInner lwt M H (R*S) M₀ q i j
    else 0

def splitWeight (R S : ℕ) (w : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ s ∈ Icc S (2*S), ∑ r ∈ Icc R (2*R), if t = r*s then w r s else 0

end
end TwinSwitch.ETwo
end

end PsLibTETwoDefsScope

section PsLibTSpectralScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.Spectral
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartSpectralCore

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff

namespace TwinSwitch.ETwo
noncomputable section

def spectralWeight (N : ℝ) (n : ℕ) : ℝ := phi order ((n : ℝ) / N)

theorem spectralWeight_bounds (N : ℝ) (n : ℕ) :
    0 ≤ spectralWeight N n ∧ spectralWeight N n ≤ 1 := phi_bounds _ _

theorem spectralWeight_full {N : ℝ} (hN : 0 < N) (n : ℕ)
    (hn : N ≤ n) (hn' : (n : ℝ) ≤ 2 * N) : spectralWeight N n = 1 := by
  apply phi_eq_one
  exact ⟨(le_div_iff₀ hN).mpr (by linarith), (div_le_iff₀ hN).mpr (by linarith)⟩

theorem integralReciprocal {q : ℕ} [NeZero q] (a : ℕ) (w : ℤ) :
    Kloosterman.reciprocalPhase q w (a : ZMod q) =
      if a.Coprime q then phaseInv a q w else 0 := by
  unfold Kloosterman.reciprocalPhase
  simp only [ZMod.isUnit_iff_coprime]
  split
  · unfold phaseInv WeakChen17693.zmodInvNat SwitchSqrt.eC
    rw [dite_eq_right (NeZero.ne q), ← DIPoisson.fourier_residue, fourier_coe_apply]
    push_cast
    congr 1
    ring
  · rfl

theorem spectralWeight_tsum {N : ℝ} (hN : 0 < N) (F : ℤ → ℂ) :
    (∑' n : ℤ, F n * schwartzPhi order ((n : ℝ) / N)) =
      ∑ k ∈ Icc 1 ⌈5 * N⌉₊, F k * spectralWeight N k := by
  let S := Icc 1 ⌈5 * N⌉₊
  rw [tsum_eq_sum (s := S.image Int.ofNat)]
  · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)]
    apply sum_congr rfl
    intro k hk
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, schwartzPhi_apply, spectralWeight]
  · intro n hn
    rw [schwartzPhi_apply]
    have hz : phi order ((n : ℝ) / N) = 0 := by
      by_cases h : n ≤ 0
      · apply phi_eq_zero_left
        exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hN.le).trans (by norm_num)
      · apply phi_eq_zero_right
        apply (le_div_iff₀ hN).mpr
        have hnk : ⌈5 * N⌉₊ < n.toNat := by
          by_contra! hk
          exact hn (mem_image.mpr ⟨n.toNat, mem_Icc.mpr ⟨by omega, hk⟩, Int.toNat_of_nonneg (by omega)⟩)
        have hn' : (⌈5 * N⌉₊ : ℤ) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hn')
    rw [hz, Complex.ofReal_zero, mul_zero]

theorem sumPNats {E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    (h : ∀ n ∈ s, 0 < n) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ s.subtype (0 < ·), F n) = ∑ n ∈ s, G n := by
  refine sum_bij (fun n _ => n.val) ?_ ?_ ?_ ?_
  · intro n hn
    exact (mem_subtype.mp hn)
  · intro n hn m hm eq
    exact Subtype.ext eq
  · intro n hn
    exact ⟨⟨n, h n hn⟩, mem_subtype.mpr hn, rfl⟩
  · intro n _
    exact hFG n

end
end TwinSwitch.ETwo

end PartSpectralCore

section PartSpectralKernel

open Finset
open scoped Classical
open Erdos287 Erdos287.DICutoff Erdos287.PairPrimeMoment

namespace TwinSwitch.ETwo
noncomputable section

lemma integralReciprocal_cell (c v : ℕ+) (u : ℕ) (w : ℤ) (k : ℕ) :
    typeISecondNativeKernel c v u w k =
      if (k*u).Coprime (c.val*v.val) then phaseInv (k*u) (c.val*v.val) w else 0 := by
  have eq : c.val * v.val = DIPoisson.cellModulus v c := Nat.mul_comm _ _
  rw [eq]
  unfold typeISecondNativeKernel
  rw [← integralReciprocal, Nat.cast_mul, Int.cast_natCast, mul_comm]

theorem spectral_cell {N : ℝ} (hN : 0 < N) (u v : ℕ+) (w : ℤ) :
    (∑ c ∈ typeISecondCompactPNats N, schwartzPhi order ((c : ℝ) / N) *
      ∑' k : ℤ, typeISecondNativeKernel c v u w k * schwartzPhi order ((k : ℝ) / N)) =
    DIKernel (spectralWeight N) N u v w := by
  unfold DIKernel typeISecondCompactPNats
  refine sumPNats _ (fun n hn => (mem_Icc.mp hn).1) _ _ ?_
  intro c
  rw [spectralWeight_tsum hN, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [integralReciprocal_cell, schwartzPhi_apply]
  change ((spectralWeight N c : ℂ) * _) = _
  split <;> ring

theorem sumDiWindow {E : Type*} [AddCommMonoid E] (U : ℝ) (F : ℕ+ → E) (G : ℕ → E)
    (hFG : ∀ n : ℕ+, F n = G n) :
    (∑ n ∈ typeISecondWindowPNats U, F n) = ∑ n ∈ diWindow U, G n :=
  sumPNats (DIMellin.frequencyWindow U) (fun _ hn => DIMellin.frequencyWindow_pos hn) F G hFG

theorem spectral_block {N : ℝ} (hN : 0 < N) (U V W : ℝ) (negative : Bool)
    (B : ℕ → ℕ → ℤ → ℂ) :
    sharedShortPhysicalBlock (schwartzPhi order) (schwartzPhi order) N N
      (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negative W)
      (typeISecondCompactPNats N) (fun u v w => B u v w) =
    ∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W,
      B u v (diSign negative k) * DIKernel (spectralWeight N) N u v (diSign negative k) := by
  unfold sharedShortPhysicalBlock
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  rw [sharedShortSignedWindow_sum]
  apply sum_congr rfl
  intro k _
  rw [spectral_cell hN]
  rfl

theorem spectral_mass (U V W : ℝ) (negative : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negative W) (fun u v w => B u v w) =
    ∑ u ∈ diWindow U, ∑ v ∈ diWindow V, ∑ k ∈ diWindow W, ‖B u v (diSign negative k)‖ ^ 2 := by
  unfold DITail.coefficientMass
  refine sumDiWindow U _ _ fun u => ?_
  refine sumDiWindow V _ _ fun v => ?_
  exact sharedShortSignedWindow_sum negative W (fun w => ‖B u v w‖ ^ 2)

end
end TwinSwitch.ETwo

end PartSpectralKernel

section PartSpectralScale

open Finset Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
namespace TwinSwitch.ETwo
noncomputable section

theorem scaled_power_eventually (K a : ℝ) (ha : spectralLoss < a) :
    ∀ᶠ x : ℝ in atTop, K * x ^ spectralLoss ≤ x ^ a := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop K)] with x hx h
  calc
    _ ≤ x ^ (a - spectralLoss) * x ^ spectralLoss :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

theorem scale_upper {x N U V W P : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hU : 1 ≤ U)
    (hV : 1 ≤ V) (hW : 1 ≤ W) (hP : 1 ≤ P) (hNx : N ≤ x) (hUx : U ≤ x) (hVx : V ≤ x) :
    sourceWindowY U V N P W ≤ x ^ 3 := by
  have hs : Real.sqrt U ≤ x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, hUx.trans (by nlinarith)⟩
  have hd : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hP hW))
  unfold sourceWindowY
  refine (div_le_self (by positivity) hd).trans ?_
  rw [pow_succ, sq]
  gcongr

theorem scale_lower {N U V W P L : ℝ} (hL : 1 ≤ L)
    (hN : 3200 * Real.exp 6 * L ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W) (hP : 1 ≤ P)
    (hW' : W ≤ U * V) (hP' : P ≤ 15 * L * V) :
    100 * Real.exp 6 ≤ sourceWindowY U V N P W := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hs : Real.sqrt (P * W) ≤ 4 * L * V * Real.sqrt U := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h15 : 15 * L ≤ 16 * L ^ 2 := by nlinarith
    calc
      P * W ≤ (15 * L * V) * (U * V) := by gcongr
      _ ≤ (16 * L ^ 2 * V) * (U * V) := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hU0]; ring
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * W))).mpr
  calc
    _ ≤ 100 * Real.exp 6 * (2 * 4 * (4 * L * V * Real.sqrt U)) := by
      gcongr
      exact Real.pi_lt_four.le
    _ = V * (3200 * Real.exp 6 * L) * Real.sqrt U := by ring
    _ ≤ V * N * Real.sqrt U := by gcongr

theorem window_bound {x N V : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (j : ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N N) + 1)) :
    secondHWindowScale j ≤ 15 * x ^ spectralLoss * V := by
  let Y := completionHeight spectralLoss x V N N
  have hY : 1 ≤ Y :=
    (by norm_num : (1:ℝ) ≤ 2).trans (completionHeight_ge_two hx (by norm_num [spectralLoss]))
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10 * x ^ spectralLoss * V := by
    dsimp [Y, completionHeight]
    rw [mul_div_cancel_right₀ V (by positivity : N ≠ 0), max_eq_right hV]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

theorem scale_inputs {x N U V W : ℝ} (hx : 1 ≤ x) (hN : 1 ≤ N) (hV : 1 ≤ V)
    (hW : 1 ≤ W) (hW' : W ≤ U * V)
    (hNx : N ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (hN' : 3200 * Real.exp 6 * x ^ spectralLoss ≤ N) (hU' : 15 * x ^ spectralLoss ≤ U)
    (j : ℕ) (hj : j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V N N) + 1)) :
    secondHWindowScale j ≤ U * V ∧
    100 * Real.exp 6 ≤ sourceWindowY U V N (secondHWindowScale j) W ∧
    sourceWindowY U V N (secondHWindowScale j) W ≤ x ^ 3 := by
  have hL : 1 ≤ x ^ spectralLoss := Real.one_le_rpow hx (by norm_num [spectralLoss])
  have hU : 1 ≤ U := by linarith only [hL,hU']
  have hP := secondHWindowScale_one_le j
  have hP' := window_bound hx hN hV j hj
  exact ⟨hP'.trans (mul_le_mul_of_nonneg_right hU' (zero_le_one.trans hV)),
    scale_lower hL hN' hU hV hW hP hW' hP', scale_upper hx hN hU hV hW hP hNx hUx hVx⟩

end
end TwinSwitch.ETwo

end PartSpectralScale

section PartSpectral

open Finset Filter
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
namespace TwinSwitch.ETwo
noncomputable section

theorem spectralCost_eq (N U V W : ℝ) : correctedKSq U V W N N = diCost N U V W := by
  unfold correctedKSq diCost
  ring

theorem spectralInput : SpectralInput := by
  refine ⟨max 1 Threshold.spectralConstant, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop ((ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ)),
    scaled_power_eventually (3200 * Real.exp 6) (3/10) (by norm_num [spectralLoss]),
    scaled_power_eventually 15 (16/1000) (by norm_num [spectralLoss])] with x hx4 hx0 hxN hxU
  have hx : 1 ≤ x := by linarith only [hx4]
  intro N hN hN' hNx
  have hN0 : 0 < N := zero_lt_one.trans hN
  refine ⟨spectralWeight N, spectralWeight_bounds N, spectralWeight_full hN0, ?_⟩
  intro U V W negative B hV hW hW' hU' hUx hVx
  have hU : 1 < U := by
    have ht := Real.one_le_rpow hx (by norm_num [spectralLoss] : 0 ≤ spectralLoss)
    linarith only [ht, hxU, hU']
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hx3 : x ≤ x ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 3)
  have hlev : 4 * (U * V) ≤ x ^ 3 := by
    rw [show x ^ 3 = x * (x * x) by ring]
    gcongr
  have hWx : W ≤ x ^ 3 :=
    hW'.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hlev)
  have hs := scale_inputs hx hN.le hV hW hW' hNx hUx hVx (hxN.trans hN') (hxU.trans hU')
  have hb := physical_classical_bound_M0 hx0 hU hV hW hW' hN.le (hNx.trans hx3)
    hN.le (hNx.trans hx3) (hUx.trans hx3) (hVx.trans hx3) hWx hlev negative B
    (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2)
  rw [spectral_block hN0, spectral_mass, spectralCost_eq] at hb
  refine hb.trans ?_
  have hcost : 0 ≤ diCost N U V W := by unfold diCost; positivity
  have hloss : 30 * IntervalMean.d + 10 * DITail.omega ≤ (1 / 10 ^ 12 : ℝ) := by
    norm_num [IntervalMean.d, DITail.omega]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hcost
  exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hx hloss)
    (by positivity) (zero_le_one.trans (le_max_left _ _))

end
end TwinSwitch.ETwo

end PartSpectral

end PsLibTSpectralScope

section PsLibTDispBulkDefsScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def bulkT (R S : ℕ) : Finset ℕ := (Icc (R*S) (4*(R*S))).filter Odd

def bulkSum (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
    ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then
      ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
        β t * conj (β u) * g q t u i j else 0
    else 0

def jointZero (M q t u : ℕ) : ℂ :=
  ((M:ℂ) / ((q:ℂ)*t*u)) * bumpHat 0

def zero3bulk (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  bulkSum I β Q R S (fun q t u _ _ => jointZero M q t u)

def jointNZ (M H q t u i j : ℕ) : ℂ :=
  ((t:ℂ)*u)⁻¹ * ∑ h ∈ freqs H,
    (smoothPhase M 0 q i t u h / (q:ℂ)) *
      phaseInv (j*t) (i*u) (2*h*compDiv q i j)

def shortMarker (I : Finset ℕ) (n : ℕ) : ℂ := if n ∈ I then 1 else 0

structure BulkRange (I : Finset ℕ) (N Q R S : ℕ) : Prop where
  hsub : I ⊆ Icc N (2*N)
  hprime : ∀ i ∈ I, i.Prime
  hq : 3*Q < N
  ht : 4*(R*S) < N
  ht0 : 1 ≤ R*S

lemma BulkRange.coprime_q {I : Finset ℕ} {N Q R S i q : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (hq : q ∈ qWindow Q) : i.Coprime q := by
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact (m.hprime i hi).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq₁ ((lt_of_le_of_lt hq₂ m.hq).trans_le (mem_Icc.mp (m.hsub hi)).1))

lemma BulkRange.coprime_t {I : Finset ℕ} {N Q R S i t : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (ht : t ∈ Icc (R*S) (4*(R*S))) :
    i.Coprime t := by
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  exact (m.hprime i hi).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (m.ht0.trans ht₁)
      ((lt_of_le_of_lt ht₂ m.ht).trans_le (mem_Icc.mp (m.hsub hi)).1))

lemma BulkRange.coprime_pair {I : Finset ℕ} {N Q R S i j : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : i.Coprime j :=
  (Nat.coprime_primes (m.hprime i hi) (m.hprime j hj)).mpr hne

lemma joint_poisson_split (M H q t u i j : ℕ) :
    ((M/((q*t*u:ℕ):ℝ) : ℝ) : ℂ) * ∑ h ∈ Icc (-(H:ℤ)) (H:ℤ),
      bumpHat ((h:ℝ)*M/((q*t*u:ℕ):ℝ)) * eC (-(h:ℝ)*0/((q*t*u:ℕ):ℝ)) *
      eC (2*(h:ℝ)/(((q*t*u:ℕ):ℝ)*i)) *
      eC (2*(h:ℝ)*compDiv q i j*WeakChen17693.zmodInvNat (i*u) (j*t)/((i:ℝ)*u)) =
      jointZero M q t u + M * jointNZ M H q t u i j := by
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) H := by simp
  rw [← add_sum_erase _ _ hzero, mul_add]
  unfold jointZero jointNZ freqs
  congr 1
  · simp [eC_zero]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    simp only [smoothPhase, phaseInv, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
      Nat.cast_mul, Int.cast_mul, Int.cast_ofNat]
    ring

end
end TwinSwitch.Disp

end PsLibTDispBulkDefsScope

section PsLibTDispS2DefsScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Defs
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def dispLow (I : Finset ℕ) (L d m : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    lowRow I L d m

def proj (I : Finset ℕ) (L q i : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    classPartial I (· ≤ L) (i : ZMod q)

lemma dispLow_eq (I : Finset ℕ) (L d m : ℕ) [NeZero d] :
    dispLow I L d m = lowRow I L d m := by
  rw [dispLow,dite_eq_right (NeZero.ne d)]

lemma proj_eq (I : Finset ℕ) (L q i : ℕ) [NeZero q] :
    proj I L q i = classPartial I (· ≤ L) (i : ZMod q) := by
  rw [proj,dite_eq_right (NeZero.ne q)]

def s2Coeff (I : Finset ℕ) (L q s i : ℕ) : ℂ :=
  ((q.totient : ℂ) / ((q*s).totient : ℂ)) * conj (proj I L q i)

def mixedTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ r ∈ T, β r * countRow I (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) *
      ((M : ℂ) / (q*r) * bumpHat 0 * ((q.totient : ℂ) / ((q*s).totient : ℂ)) *
        ∑ i ∈ I, conj (proj I L q i))

def fixedZero2 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) *
        ((M : ℂ) / (q*r*s) * bumpHat 0 * ∑ i ∈ I, conj (proj I L q i))
      else 0

end
end TwinSwitch.Disp

end PsLibTDispS2DefsScope

section PsLibTDispS1SumScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Sum
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispS1Characters

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

lemma sum_char_pair_on_units {q w : ℕ} [NeZero q] [NeZero w] (hqw : q ∣ w)
    (χ ψ : DirichletCharacter ℂ q) :
    (∑ a ∈ (range w).filter (fun a => Nat.Coprime a w),
        χ (a : ZMod q) * conj (ψ (a : ZMod q))) =
      if χ = ψ then (w.totient : ℂ) else 0 := by
  let χw := DirichletCharacter.changeLevel hqw χ
  let ψw := DirichletCharacter.changeLevel hqw ψ
  have heq : χw = ψw ↔ χ = ψ := by
    constructor
    · intro h
      apply DirichletCharacter.changeLevel_injective hqw
      exact h
    · rintro rfl
      rfl
  have hsum : (∑ a ∈ (range w).filter (fun a => Nat.Coprime a w),
        χ (a : ZMod q) * conj (ψ (a : ZMod q))) =
        ∑ b : ZMod w, χw b * conj (ψw b) := by
    rw [sum_filter]
    refine sum_bij (fun a _ => (a : ZMod w)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_univ _
    · intro a ha b hb h
      have ht := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using ht
    · intro b _
      exact ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro a _
      by_cases ha : Nat.Coprime a w
      · rw [ite_eq_left ha, show χw (a : ZMod w) = χ (a : ZMod q) from
          changeLevel_apply_nat hqw χ ha, show ψw (a : ZMod w) = ψ (a : ZMod q) from
          changeLevel_apply_nat hqw ψ ha]
      · rw [ite_eq_right ha, MulChar.map_nonunit χw (fun hu => ha ((ZMod.isUnit_iff_coprime _ _).mp hu)),
          zero_mul]
  rw [hsum, char_pair_orthogonal χw ψw]
  exact if_congr heq rfl rfl

lemma primitiveCharacter_mod_period {q f : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hcf : χ.conductor ∣ f) (n : ℕ) (hn : Nat.Coprime n q) :
    χ.primitiveCharacter ((n % f : ℕ) : ZMod χ.conductor) = χ (n : ZMod q) := by
  have hcast : ((n % f : ℕ) : ZMod χ.conductor) = (n : ZMod χ.conductor) := by
    calc
      _ = (((n % f) % χ.conductor : ℕ) : ZMod χ.conductor) :=
        (ZMod.natCast_mod _ _).symm
      _ = ((n % χ.conductor : ℕ) : ZMod χ.conductor) := by
        rw [Nat.mod_mod_of_dvd n hcf]
      _ = _ := ZMod.natCast_mod _ _
  rw [hcast]
  have h := changeLevel_apply_nat χ.conductor_dvd_level χ.primitiveCharacter hn
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  exact h.symm

/-- The two low-conductor characters in one term of the first dispersion sum
can be averaged over the units using only their primitive conductors. -/
theorem norm_bump_char_pair_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q w L M : ℕ) [NeZero q] [NeZero w], q ∣ w → 1 ≤ M →
        ∀ χ ψ : DirichletCharacter ℂ q,
          χ.conductor ≤ L → ψ.conductor ≤ L →
          ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w),
              bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q)))) -
            ((M : ℂ) / w) * bumpHat 0 * (if χ = ψ then (w.totient : ℂ) else 0)‖ ≤
            C * (L : ℝ) ^ 2 * w.divisors.card := by
  obtain ⟨C, hC, hs⟩ := norm_bump_coprime_periodic_mean
  refine ⟨C, hC, ?_⟩
  intro q w L M _ _ hqw hM χ ψ hχ hψ
  let f := Nat.lcm χ.conductor ψ.conductor
  have hf : 0 < f := Nat.lcm_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)
  have hfq : f ∣ q := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
  have hfw := hfq.trans hqw
  have hfL : f ≤ L ^ 2 := (Nat.lcm_le_mul (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    (Nat.pos_of_ne_zero ψ.conductor_ne_zero)).trans (by rw [pow_two]; exact Nat.mul_le_mul hχ hψ)
  let A (n : ℕ) := χ.primitiveCharacter (n : ZMod χ.conductor) *
    conj (ψ.primitiveCharacter (n : ZMod ψ.conductor))
  have hA : ∀ n < f, ‖A n‖ ≤ 1 := by
    intro n _
    unfold A
    rw [norm_mul, Complex.norm_conj]
    calc _ ≤ 1 * ‖ψ.primitiveCharacter (n : ZMod ψ.conductor)‖ :=
          mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _) (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using ψ.primitiveCharacter.norm_le_one (n : ZMod ψ.conductor)
  have hEval (m : ℕ) (hm : Nat.Coprime m w) :
      A (m % f) = χ (m : ZMod q) * conj (ψ (m : ZMod q)) := by
    have hmq := hm.of_dvd_right hqw
    unfold A
    rw [primitiveCharacter_mod_period χ (Nat.dvd_lcm_left _ _) m hmq,
        primitiveCharacter_mod_period ψ (Nat.dvd_lcm_right _ _) m hmq]
  have hm : coprimePeriodicMean w f A =
      (w : ℂ)⁻¹ * (if χ = ψ then (w.totient : ℂ) else 0) := by
    rw [coprimePeriodicMean_eq_units w f (NeZero.pos w) hf hfw]
    congr 1
    calc
      _ = ∑ m ∈ (range w).filter (fun m => Nat.Coprime m w),
          χ (m : ZMod q) * conj (ψ (m : ZMod q)) :=
        sum_congr rfl fun m hm => hEval m (mem_filter.mp hm).2
      _ = _ := sum_char_pair_on_units hqw χ ψ
  have hsum : (∑ m ∈ (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w),
      bumpC ((m : ℝ) / M) * A (m % f)) =
      ∑ m ∈ (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w),
        bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q))) := by
    apply sum_congr rfl
    intro m hm
    rw [hEval m (mem_filter.mp hm).2]
  have ht := hs w f (3*M) M 0 1 A (NeZero.pos w) hf hM le_rfl
    (by push_cast; ring_nf; exact le_rfl) zero_le_one hA
  simp only [sub_zero, mul_one] at ht
  rw [hm, hsum] at ht
  have he : (M : ℂ) * bumpHat 0 * ((w : ℂ)⁻¹ * (if χ = ψ then (w.totient : ℂ) else 0)) =
      ((M : ℂ) / w) * bumpHat 0 * (if χ = ψ then (w.totient : ℂ) else 0) := by
    rw [div_eq_mul_inv]
    ring
  rw [he] at ht
  exact ht.trans (by gcongr; exact_mod_cast hfL)

end

end TwinSwitch.Disp

end PartDispS1Characters

section PartDispS1Polynomial

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def shortCharacterPoly {q : ℕ} (D : Finset (DirichletCharacter ℂ q))
    (a : DirichletCharacter ℂ q → ℂ) (m : ℕ) : ℂ :=
  ∑ χ ∈ D, a χ * χ (m : ZMod q)

theorem norm_weighted_shortCharacterPoly_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q w L M : ℕ) [NeZero q] [NeZero w],
        q ∣ w → 1 ≤ M →
        ∀ (D : Finset (DirichletCharacter ℂ q)) (a : DirichletCharacter ℂ q → ℂ),
          (∀ χ ∈ D, χ.conductor ≤ L) →
          ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w),
              bumpC ((m : ℝ) / M) * (shortCharacterPoly D a m * conj (shortCharacterPoly D a m))) -
            ((M : ℂ) / w) * bumpHat 0 * w.totient * (∑ χ ∈ D, a χ * conj (a χ))‖ ≤
            C * (L : ℝ) ^ 2 * w.divisors.card * (∑ χ ∈ D, ‖a χ‖) ^ 2 := by
  obtain ⟨C, hC, hPair⟩ := norm_bump_char_pair_mean
  refine ⟨C, hC, ?_⟩
  intro q w L M _ _ hqw hM D a hD
  let S := (Icc 1 (3 * M)).filter (fun m => Nat.Coprime m w)
  let K (χ ψ : DirichletCharacter ℂ q) := a χ * conj (a ψ)
  let P (χ ψ : DirichletCharacter ℂ q) :=
    ∑ m ∈ S, bumpC ((m : ℝ) / M) * (χ (m : ZMod q) * conj (ψ (m : ZMod q)))
  let H := ((M : ℂ) / w) * bumpHat 0
  let Z (χ ψ : DirichletCharacter ℂ q) := H * (if χ = ψ then (w.totient : ℂ) else 0)
  have hAt (m : ℕ) :
      bumpC ((m : ℝ) / M) * (shortCharacterPoly D a m * conj (shortCharacterPoly D a m)) =
        ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * (bumpC ((m : ℝ) / M) *
          (χ (m : ZMod q) * conj (ψ (m : ZMod q)))) := by
    unfold shortCharacterPoly
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro ψ _
    unfold K
    ring
  have hMain : (∑ m ∈ S, bumpC ((m : ℝ) / M) *
      (shortCharacterPoly D a m * conj (shortCharacterPoly D a m))) =
        ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * P χ ψ := by
    rw [sum_congr rfl (fun m _ => hAt m), sum_comm]
    apply sum_congr rfl
    intro χ _
    rw [sum_comm]
    simp only [P, mul_sum]
  have hZero : H * w.totient * (∑ χ ∈ D, a χ * conj (a χ)) =
      ∑ χ ∈ D, ∑ ψ ∈ D, K χ ψ * Z χ ψ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ hχ
    rw [sum_eq_single_of_mem χ hχ]
    · simp [Z, K]
      ring
    · intro ψ _ hne
      simp [Z, Ne.symm hne]
  change ‖(∑ m ∈ S, _) - H * w.totient * _‖ ≤ _
  rw [hMain, hZero, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ χ ∈ D, ∑ ψ ∈ D, (‖a χ‖ * ‖a ψ‖) *
        (C * (L : ℝ) ^ 2 * w.divisors.card) := by
      apply sum_le_sum
      intro χ hχ
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun ψ hψ => ?_)
      rw [← mul_sub, norm_mul]
      dsimp only [K]
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hPair q w L M hqw hM χ ψ (hD χ hχ) (hD ψ hψ)) (by positivity)
    _ = _ := by
      have hinner (χ : DirichletCharacter ℂ q) :
          (∑ ψ ∈ D, (‖a χ‖ * ‖a ψ‖) * (C * (L : ℝ) ^ 2 * w.divisors.card)) =
          ‖a χ‖ * ((∑ ψ ∈ D, ‖a ψ‖) * (C * (L : ℝ) ^ 2 * w.divisors.card)) := by
        rw [sum_mul, mul_sum]
        apply sum_congr rfl
        intro ψ _
        ring
      rw [sum_congr rfl (fun χ _ => hinner χ), ← sum_mul]
      ring

lemma card_low_characters_le (q L : ℕ) [NeZero q] :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)).card ≤ L ^ 2 := by
  rw [Finset.card_eq_sum_ones, sum_by_conductor (d := q) (· ≤ L) (fun _ => (1 : ℕ))]
  calc
    _ ≤ ∑ f ∈ q.divisors.filter (fun f => f ≤ L), f := by
      apply sum_le_sum
      intro f hf
      have hf0 : f ≠ 0 := by
        by_contra h
        subst f
        exact NeZero.ne q (by simpa using Nat.dvd_of_mem_divisors (mem_filter.mp hf).1)
      let : NeZero f := ⟨hf0⟩
      simp only [sum_const, nsmul_eq_mul, mul_one]
      refine (card_filter_le _ _).trans ?_
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact Nat.totient_le _
    _ ≤ ∑ f ∈ Icc 1 L, f := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
      intro f hf
      have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv (NeZero.pos q), (mem_filter.mp hf).2⟩
    _ ≤ ∑ _f ∈ Icc 1 L, L := sum_le_sum fun f hf => (mem_Icc.mp hf).2
    _ = _ := by simp [Nat.card_Icc, pow_two]

end

end TwinSwitch.Disp

end PartDispS1Polynomial

section PartDispS1

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def s1Characters (q L : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)

def s1Coeff (I : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  χ ((2 : ZMod q)⁻¹) * ∑ n ∈ I, χ (n : ZMod q)

def s1Energy (I : Finset ℕ) (L q : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ b : ZMod q, classPartial I (· ≤ L) b * conj (classPartial I (· ≤ L) b)

lemma s1Energy_eq (I : Finset ℕ) (L q : ℕ) [NeZero q] :
    s1Energy I L q = ∑ b : ZMod q, classPartial I (· ≤ L) b * conj (classPartial I (· ≤ L) b) :=
  dite_eq_right (NeZero.ne q)

def s1Pair (I : Finset ℕ) (L q r s M : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 (3 * M), bumpC ((m : ℝ) / M) *
    (dispLow I L (q*r) m * conj (dispLow I L (q*s) m))

def s1PairMean (I : Finset ℕ) (L q r s M : ℕ) : ℂ :=
  let w := Nat.lcm (q*r) (q*s)
  (M : ℂ) * bumpHat 0 *
    ((q.totient : ℂ) * w.totient / ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) *
    s1Energy I L q

lemma dispLow_eq_s1Poly (I : Finset ℕ) (L q r m : ℕ) [NeZero q] [NeZero (q*r)]
    (hodd : Odd (q*r)) (hR : ∀ f ≤ L, f ∣ q*r → f ∣ q)
    (hI : ∀ n ∈ I, Nat.Coprime n (q*r)) (hm : Nat.Coprime m (q*r)) :
    dispLow I L (q*r) m =
      (((q*r).totient : ℂ)⁻¹) * shortCharacterPoly (s1Characters q L) (s1Coeff I) m := by
  rw [dispLow_eq, lowRow_changeLevel I (dvd_mul_right q r) hR hodd hI hm]
  unfold lowRow charRow
  calc
    _ = (q.totient : ℂ) / ((q * r).totient : ℂ) *
        ((1 : ℂ) / (q.totient : ℂ) * shortCharacterPoly (s1Characters q L) (s1Coeff I) m) := by
      congr 1
      congr 1
      unfold shortCharacterPoly
      refine sum_congr ?_ ?_
      · ext χ; simp [s1Characters]
      · intro χ _
        unfold s1Coeff
        ring
    _ = _ := by
      have hφq : (q.totient : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      field_simp [hφq]

lemma sum_s1Coeff_sq (I : Finset ℕ) (L q : ℕ) [NeZero q] (hq : Odd q) :
    (∑ χ ∈ s1Characters q L, s1Coeff I χ * conj (s1Coeff I χ)) =
      (q.totient : ℂ) * s1Energy I L q := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h2 : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)
  rw [s1Energy_eq, classPartial_pair]
  unfold s1Characters
  rw [sum_filter]
  simp only [mul_sum]
  apply sum_congr rfl
  intro χ _
  by_cases hχ : χ.conductor ≤ L
  · have hnorm : ‖χ ((2 : ZMod q)⁻¹)‖ = 1 := by
      rw [char_of_inv_unit χ h2, norm_inv]
      obtain ⟨u, hu⟩ := h2
      rw [← hu, χ.unit_norm_eq_one, inv_one]
    have hU : χ ((2 : ZMod q)⁻¹) * conj (χ ((2 : ZMod q)⁻¹)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    simp only [hχ, ite_true, s1Coeff, map_mul, div_eq_mul_inv, map_inv₀, map_natCast]
    rw [mul_mul_mul_comm, hU, one_mul]
    field_simp
  · simp [hχ]

lemma sum_norm_s1Coeff_le (I : Finset ℕ) (L q : ℕ) [NeZero q] :
    ∑ χ ∈ s1Characters q L, ‖s1Coeff I χ‖ ≤ (L : ℝ) ^ 2 * I.card := by
  calc
    _ ≤ ∑ _χ ∈ s1Characters q L, (I.card : ℝ) := by
      apply sum_le_sum
      intro χ _
      unfold s1Coeff
      rw [norm_mul]
      have h : ‖∑ n ∈ I, χ (n : ZMod q)‖ ≤ I.card := by
        calc
          _ ≤ ∑ n ∈ I, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ I, (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one (n : ZMod q))
          _ = (I.card : ℝ) := by simp
      exact (mul_le_mul (χ.norm_le_one _) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_low_characters_le q L

theorem norm_s1Pair_sub_mean :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Finset ℕ) (L q r s M : ℕ) [NeZero q] [NeZero (q*r)] [NeZero (q*s)],
        Odd q → Odd (q*r) → Odd (q*s) → 1 ≤ M →
        (∀ f ≤ L, f ∣ q*r → f ∣ q) → (∀ f ≤ L, f ∣ q*s → f ∣ q) →
        (∀ n ∈ I, Nat.Coprime n (q*r)) → (∀ n ∈ I, Nat.Coprime n (q*s)) →
        ‖s1Pair I L q r s M - s1PairMean I L q r s M‖ ≤
          let w := Nat.lcm (q*r) (q*s)
          C * (L : ℝ) ^ 2 * w.divisors.card * ((L : ℝ) ^ 2 * I.card) ^ 2 /
            (((q*r).totient : ℝ) * ((q*s).totient : ℝ)) := by
  obtain ⟨C, hC, hPoly⟩ := norm_weighted_shortCharacterPoly_mean
  refine ⟨C, hC, ?_⟩
  intro I L q r s M _ _ _ hq hqr hqs hM hR hS hIr hIs
  let w := Nat.lcm (q*r) (q*s)
  have hw : 0 < w := Nat.lcm_pos (NeZero.pos (q*r)) (NeZero.pos (q*s))
  let : NeZero w := ⟨hw.ne'⟩
  have hqw : q ∣ w := (dvd_mul_right q r).trans (Nat.dvd_lcm_left (q*r) (q*s))
  let P := shortCharacterPoly (s1Characters q L) (s1Coeff I)
  let U := (Icc 1 (3*M)).filter (fun m => Nat.Coprime m w)
  let a : ℂ := ((q*r).totient : ℂ)⁻¹ * ((q*s).totient : ℂ)⁻¹
  have ha : (s1Pair I L q r s M) = a *
      ∑ m ∈ U, bumpC ((m : ℝ)/M) * (P m * conj (P m)) := by
    unfold s1Pair
    rw [mul_sum]
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : Nat.Coprime m w
    · have hmR := hm.of_dvd_right (Nat.dvd_lcm_left (q*r) (q*s))
      have hmS := hm.of_dvd_right (Nat.dvd_lcm_right (q*r) (q*s))
      rw [ite_eq_left hm, dispLow_eq_s1Poly I L q r m hqr hR hIr hmR,
        dispLow_eq_s1Poly I L q s m hqs hS hIs hmS]
      simp only [map_mul, map_inv₀, map_natCast]
      unfold a P
      ring
    · have hfalse : ¬ (Nat.Coprime m (q*r) ∧ Nat.Coprime m (q*s)) := fun h =>
        hm ((h.1.mul_right h.2).of_dvd_right (Nat.lcm_dvd_mul _ _))
      rw [ite_eq_right hm]
      by_cases hmr : Nat.Coprime m (q*r)
      · have hms : ¬ Nat.Coprime m (q*s) := fun hh => hfalse ⟨hmr, hh⟩
        rw [dispLow_eq I L (q*s) m, lowRow_eq_zero_of_not_coprime I L m hms, map_zero, mul_zero, mul_zero]
      · rw [dispLow_eq I L (q*r) m, lowRow_eq_zero_of_not_coprime I L m hmr, zero_mul, mul_zero]
  have hm : s1PairMean I L q r s M =
      a * (((M : ℂ)/w) * bumpHat 0 * w.totient *
        ∑ χ ∈ s1Characters q L, s1Coeff I χ * conj (s1Coeff I χ)) := by
    rw [sum_s1Coeff_sq I L q hq]
    unfold s1PairMean a
    change (M : ℂ) * bumpHat 0 * ((q.totient : ℂ) * w.totient /
      ((w : ℂ) * ((q*r).totient : ℂ) * ((q*s).totient : ℂ))) * s1Energy I L q = _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ha, hm, ← mul_sub, norm_mul]
  have ht := hPoly q w L M hqw hM (s1Characters q L) (s1Coeff I)
    (fun χ hχ => (mem_filter.mp hχ).2)
  apply (mul_le_mul_of_nonneg_left ht (norm_nonneg a)).trans
  have hnorm : ‖a‖ = (((q*r).totient : ℝ) * ((q*s).totient : ℝ))⁻¹ := by
    unfold a
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast, mul_inv_rev]
    ring
  have hnon : 0 ≤ ∑ χ ∈ s1Characters q L, ‖s1Coeff I χ‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  rw [hnorm, div_eq_inv_mul]
  gcongr
  exact sum_norm_s1Coeff_le I L q

end

end TwinSwitch.Disp

end PartDispS1

section PartDispS1Sum

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def firstOne (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ) / M) *
      ((∑ r ∈ T, β r * dispLow I L (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroOneFull (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * s1PairMean I L q r s M

def fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) * ((M : ℂ) / (q*r*s) * bumpHat 0 * s1Energy I L q)
      else 0

lemma firstOne_eq_pairs (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) :
    firstOne I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * s1Pair I L q r s M := by
  unfold firstOne
  apply sum_congr rfl
  intro q _
  congr 1
  have hm (m : ℕ) : bumpC ((m : ℝ) / M) *
      ((∑ r ∈ T, β r * dispLow I L (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m)) =
      ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * (bumpC ((m : ℝ) / M) *
        (dispLow I L (q*r) m * conj (dispLow I L (q*s) m))) := by
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    ring
  rw [sum_congr rfl (fun m _ => hm m), sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp only [s1Pair, mul_sum]

lemma lcm_scaled_eq_mul_of_coprime {q r s : ℕ} (hq : 0 < q) (hrs : Nat.Coprime r s) :
    (q*r).lcm (q*s) = q*r*s := by
  apply Nat.eq_of_mul_eq_mul_left hq
  have h := Nat.gcd_mul_lcm (q*r) (q*s)
  rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one] at h
  exact h.trans (by ring)

lemma s1PairMean_of_coprime (I : Finset ℕ) (L q r s M : ℕ)
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s) :
    s1PairMean I L q r s M = (M : ℂ) / (q*r*s) * bumpHat 0 * s1Energy I L q := by
  unfold s1PairMean
  rw [lcm_scaled_eq_mul_of_coprime hq hrs]
  dsimp only
  have hφ : (q.totient : ℂ) * (q*r*s).totient = ((q*r).totient : ℂ) * (q*s).totient := by
    exact_mod_cast totient_shared_factor hq hrs
  rw [mul_assoc (↑(q*r*s) : ℂ), ← hφ]
  have hφq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hφw : ((q*r*s).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos hq hr) hs)).ne'
  push_cast
  field_simp [hφq, hφw]

theorem norm_firstOne_sub_zeroOneFull :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ),
        1 ≤ M → (∀ t ∈ T, 0 < t ∧ Odd t) →
        (∀ q ∈ ETwo.qWindow Q, ∀ t ∈ T, ∀ f ≤ L, f ∣ q*t → f ∣ q) →
        (∀ q ∈ ETwo.qWindow Q, ∀ t ∈ T, ∀ n ∈ I, Nat.Coprime n (q*t)) →
        ‖firstOne I T β Q M L - zeroOneFull I T β Q M L‖ ≤
          ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ‖β r‖ * ‖β s‖ *
            (C * (L : ℝ) ^ 2 * ((q*r).lcm (q*s)).divisors.card *
              ((L : ℝ) ^ 2 * I.card) ^ 2 /
              (((q*r).totient : ℝ) * ((q*s).totient : ℝ))) := by
  obtain ⟨C, hC, hPair⟩ := norm_s1Pair_sub_mean
  refine ⟨C, hC, ?_⟩
  intro I T β Q M L hM hT hperiod hI
  have heq : firstOne I T β Q M L - zeroOneFull I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) * (s1Pair I L q r s M - s1PairMean I L q r s M) := by
    rw [firstOne_eq_pairs, zeroOneFull, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [heq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  obtain ⟨hqb, _, hqo⟩ := mem_filter.mp hq
  have hq0 := (mem_Icc.mp hqb).1
  let : NeZero q := ⟨Nat.ne_of_gt hq0⟩
  rw [norm_mul]
  have hc : ‖bumpC ((q : ℝ) / Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  apply (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
  rw [one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  let : NeZero (q*r) := ⟨(Nat.mul_pos hq0 (hT r hr).1).ne'⟩
  let : NeZero (q*s) := ⟨(Nat.mul_pos hq0 (hT s hs).1).ne'⟩
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hPair I L q r s M hqo
    (hqo.mul (hT r hr).2) (hqo.mul (hT s hs).2) hM
    (hperiod q hq r hr) (hperiod q hq s hs) (hI q hq r hr) (hI q hq s hs)) (by positivity)

/-- The remaining zero-frequency difference is supported exactly on pairs
with a common factor. -/
lemma zeroOneFull_sub_fixedZero1 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ)
    (hT : ∀ t ∈ T, 0 < t) :
    zeroOneFull I T β Q M L - fixedZero1 I T β Q M L =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ) / Q) *
        ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then 0 else
          β r * conj (β s) * s1PairMean I L q r s M := by
  unfold zeroOneFull fixedZero1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have hq0 := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  by_cases hrs : Nat.Coprime r s
  · simp only [ite_eq_left hrs, s1PairMean_of_coprime I L q r s M hq0 (hT r hr) (hT s hs) hrs, sub_self]
  · simp only [ite_eq_right hrs, sub_zero]

end

end TwinSwitch.Disp

end PartDispS1Sum

end PsLibTDispS1SumScope

section PsLibTDispS2BadScope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Bad
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

section PartDispS2Project

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

lemma conj_primitiveCharacterMass (f i j : ℕ) :
    conj (primitiveCharacterMass f i j) = primitiveCharacterMass f i j := by
  classical
  by_cases hf : f = 0
  · simp [primitiveCharacterMass,hf]
  let : NeZero f := ⟨hf⟩
  let P := (univ : Finset (DirichletCharacter ℂ f)).filter DirichletCharacter.IsPrimitive
  have hm (χ : DirichletCharacter ℂ f) (hχ : χ ∈ P) : χ⁻¹ ∈ P :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hχ).2.inv⟩
  have he : primitiveCharacterMass f i j =
      ∑ χ ∈ P, conj (χ (i : ZMod f)) * χ (j : ZMod f) := by
    rw [primitiveCharacterMass,dite_eq_right hf]
  rw [he,map_sum]
  refine sum_bij (fun χ _ => χ⁻¹) hm ?_ ?_ ?_
  · exact fun _ _ _ _ h => inv_injective h
  · exact fun χ hχ => ⟨χ⁻¹,hm χ hχ,inv_inv _⟩
  · intro χ _
    rw [← MulChar.star_apply',← MulChar.star_apply',map_mul]
    rfl

/-- Primitive conductor expansion at a shifted row already lying in the
prescribed residue class. This retains the principal conductor. -/
lemma proj_expansion (I : Finset ℕ) (L q i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    proj I L q i = (1 / (q.totient : ℂ)) *
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, primitiveCharacterMass f i j := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let A := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor ≤ L)
  let F := fun χ : DirichletCharacter ℂ q =>
    ∑ j ∈ I, conj (χ (i : ZMod q)) * χ (j : ZMod q)
  have hex : proj I L q i = (1 / (q.totient : ℂ)) * ∑ χ ∈ A, F χ := by
    rw [proj_eq,classPartial]
    unfold A
    rw [sum_filter,mul_sum]
    refine sum_congr rfl ?_
    intro χ _
    unfold F
    rw [← mul_sum]
    split_ifs <;> ring
  have hfs : q.divisors.filter (· ≤ L) = (Icc 1 L).filter (fun f => f ∣ q) := by
    ext f
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hf,_⟩,hl⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hf hq,hl⟩,hf⟩
    · rintro ⟨⟨_,hl⟩,hf⟩
      exact ⟨⟨hf,hq.ne'⟩,hl⟩
  rw [hex]
  unfold A
  rw [sum_by_conductor (· ≤ L) F,hfs]
  congr 1
  refine sum_congr rfl ?_
  intro f hf
  have hfd := (mem_filter.mp hf).2
  have hf0 : f ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hf).1).1; omega
  let : NeZero f := ⟨hf0⟩
  unfold F
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j hj
  rw [primitiveCharacterMass,dite_eq_right hf0]
  refine sum_congr rfl ?_
  intro χ _
  simp only [induced,dite_eq_left hfd, changeLevel_apply_nat hfd χ hi,
    changeLevel_apply_nat hfd χ (hI j hj)]

lemma s2Coeff_expansion (I : Finset ℕ) (L q s i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    s2Coeff I L q s i = (1 / ((q*s).totient : ℂ)) *
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, primitiveCharacterMass f i j := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [s2Coeff, proj_expansion I L q i hq hi hI]
  simp only [map_mul,map_div₀,map_one,map_natCast,map_sum,conj_primitiveCharacterMass]
  rw [← mul_assoc]
  congr 1
  field_simp

lemma norm_s2Coeff_le (I : Finset ℕ) (L q s i : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    ‖s2Coeff I L q s i‖ ≤ ((I.card : ℝ) * L^2) / ((q*s).totient : ℝ) := by
  rw [s2Coeff_expansion I L q s i hq hi hI, norm_mul, norm_div, norm_one,
    Complex.norm_natCast, div_eq_mul_inv, one_mul, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let D := (Icc 1 L).filter fun f => f ∣ q
  have hc : D.card ≤ L :=
    (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  calc
    _ ≤ ∑ _f ∈ D, ∑ _j ∈ I, (L : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro f hf
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j _
      exact (norm_primitiveCharacterMass_le _ _ _).trans
        (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hf).1).2)
    _ = (D.card : ℝ) * ((I.card : ℝ) * L) := by simp [nsmul_eq_mul]
    _ ≤ (L : ℝ) * ((I.card : ℝ) * L) := by gcongr
    _ = _ := by ring

end
end TwinSwitch.Disp

end PartDispS2Project

section PartDispS2Rows

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

/-- The short primes dominate both modulus ranges. Every secondary prime
factor exceeds the conductor cutoff. -/
structure S2Good (I T : Finset ℕ) (Q R L W : ℕ) : Prop where
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hW : L < W
  short : ∀ i ∈ I, Nat.Prime i ∧ 3*Q < i ∧ 4*R < i
  secondary : ∀ s ∈ T, s ∈ Icc R (4*R) ∧ Odd s ∧ ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma mod_pos {q : ℕ} (hq : q ∈ ETwo.qWindow Q) : 0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

lemma sec_pos (g : S2Good I T Q R L W) {s : ℕ} (hs : s ∈ T) : 0 < s :=
  g.hR.trans (mem_Icc.mp (g.secondary s hs).1).1

lemma short_main (g : S2Good I T Q R L W) {q : ℕ} (hq : q ∈ ETwo.qWindow Q)
    (i : ℕ) (hi : i ∈ I) : Nat.Coprime i q := by
  apply (g.short i hi).1.coprime_iff_not_dvd.mpr
  intro hd
  exact (not_le.mpr (g.short i hi).2.1) ((Nat.le_of_dvd (mod_pos hq) hd).trans
    (mem_Icc.mp (mem_filter.mp hq).1).2)

lemma short_both (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ ETwo.qWindow Q)
    (hs : s ∈ T) (i : ℕ) (hi : i ∈ I) : Nat.Coprime i (q*s) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨g.short_main hq i hi, (g.short i hi).1.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  exact (not_le.mpr (g.short i hi).2.2) ((Nat.le_of_dvd (g.sec_pos hs) hd).trans
    (mem_Icc.mp (g.secondary s hs).1).2)

lemma conductor (g : S2Good I T Q R L W) {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T)
    (f : ℕ) (hf : f ≤ L) (hfd : f ∣ q*s) : f ∣ q := by
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfd (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  have hfs : Nat.Coprime f s := by
    by_contra h
    obtain ⟨p,hp,hpf,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpW := (g.secondary s hs).2.2 p hp hps
    exact (not_le.mpr g.hW) (hpW.trans ((Nat.le_of_dvd hf0 hpf).trans hf))
  exact hfs.dvd_of_dvd_mul_right hfd

lemma projected (g : S2Good I T Q R L W) {q r s i m : ℕ}
    (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I) (hmi : m*i ≡ 2 [MOD q*r]) :
    conj (dispLow I L (q*s) m) =
      if Nat.Coprime m s then s2Coeff I L q s i else 0 := by
  have hq0 := mod_pos hq
  let : NeZero q := ⟨hq0.ne'⟩
  let : NeZero (q*s) := ⟨(Nat.mul_pos hq0 (g.sec_pos hs)).ne'⟩
  have hodd := (mem_filter.mp hq).2.2
  have hmq : (m : ZMod q) * (i : ZMod q) = (2 : ZMod q) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmi.of_dvd (dvd_mul_right q r))
  have hut : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hodd)
  have hum : IsUnit (m : ZMod q) := isUnit_of_mul_isUnit_left (hmq.symm ▸ hut)
  have hmc : Nat.Coprime m q := (ZMod.isUnit_iff_coprime _ _).mp hum
  have he : (2 : ZMod q) * (m : ZMod q)⁻¹ = (i : ZMod q) := by
    rw [← hmq,mul_comm (m : ZMod q),mul_assoc,ZMod.mul_inv_of_unit _ hum,mul_one]
  rw [dispLow_eq]
  split_ifs with hm
  · have hc : Nat.Coprime m (q*s) := Nat.coprime_mul_iff_right.mpr ⟨hmc,hm⟩
    have hu : IsUnit (i : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (g.short_main hq i hi)
    rw [lowRow_changeLevel I (dvd_mul_right q s) (g.conductor hq hs)
      (hodd.mul (g.secondary s hs).2.1) (g.short_both hq hs) hc,
      lowRow_eq_lowClass_mul I L m hodd hmc, he, ← classPartial_eq_lowClass I L hu,
      s2Coeff,proj_eq,map_mul,map_div₀,map_natCast,map_natCast]
  · have hn : ¬ Nat.Coprime m (q*s) := fun h => hm (Nat.coprime_mul_iff_right.mp h).2
    rw [lowRow_eq_zero_of_not_coprime I L m hn,map_zero]

end S2Good

noncomputable section

def s2Functional (I T : Finset ℕ) (β : ℕ → ℂ) (Q L : ℕ)
    (V : ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) *
      ∑ i ∈ I, s2Coeff I L q s i * V q r s i

def s2Progression (M q r _s i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r]), bumpC ((m : ℝ)/M)

def s2Bad (M q r s i : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s), bumpC ((m : ℝ)/M)

lemma mixedTwo_eq {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M : ℕ) :
    mixedTwo I T β Q M L =
      s2Functional I T β Q L (fun q r s i => s2Progression M q r s i - s2Bad M q r s i) := by
  classical
  unfold mixedTwo s2Functional
  refine sum_congr rfl ?_
  intro q hq
  congr 1
  simp_rw [lin_comb_expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro r _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  simp only [countRow,card_eq_sum_indicators, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  simp only [s2Progression,s2Bad,sum_filter,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro m _
  by_cases hmi : m*i ≡ 2 [MOD q*r]
  · rw [g.projected hq hs hi hmi]
    change m*i % (q*r) = 2 % (q*r) at hmi
    by_cases hc : Nat.Coprime m s
    · rw [ite_eq_left hc]
      simp [hmi,hc,Nat.ModEq]
      ring
    · rw [ite_eq_right hc]
      simp [hmi,hc,Nat.ModEq]
  · change ¬ m*i % (q*r) = 2 % (q*r) at hmi
    simp [hmi,Nat.ModEq]

end
end TwinSwitch.Disp

end PartDispS2Rows

section PartDispS2Poisson

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def s2Zero (M q r _s _i : ℕ) : ℂ := (M : ℂ) / (q*r) * bumpHat 0

def s2Freq (M H q r _s i : ℕ) : ℂ :=
  (1 : ℂ) / (q*r) * ∑ h ∈ firstFrequencyIndices H,
    bumpHat ((h : ℝ)*M/((q : ℝ)*r)) * firstFrequencyPhase i r (2*h) q

def s2Tail (M H q r s i : ℕ) : ℂ :=
  s2Progression M q r s i - (s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i)

lemma s2_residue {q r i m : ℕ} (hd : 0 < q*r) (hi : Nat.Coprime i (q*r)) :
    m*i ≡ 2 [MOD q*r] ↔
      (m : ℤ) ≡ ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)] := by
  rw [Int.natCast_modEq_iff]
  have hmi : 2 * WeakChen17693.zmodInvNat (q*r) i * i ≡ 2 [MOD q*r] := by
    rw [mul_assoc, mul_comm _ i]
    simpa only [mul_one] using (inverse_mul_modEq hd hi).mul_left 2
  exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hi.symm.gcd_eq_one (h.trans hmi.symm),
    fun h => (h.mul_right i).trans hmi⟩

lemma s2_phase {q r i : ℕ} (hd : 0 < q*r) (h : ℤ) :
    eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
       ((q*r : ℕ) : ℝ)) = firstFrequencyPhase i r (2*h) q := by
  let : NeZero (q*r) := ⟨hd.ne'⟩
  rw [firstFrequencyPhase,dite_eq_right hd.ne',inversePhase,WeakChen17693.zmodInvNat_eq]
  congr 1
  push_cast
  ring

lemma s2_split_frequency {q r : ℕ} (hd : 0 < q*r) (M H i s : ℕ) :
    (((M : ℝ)/(q*r : ℕ) : ℝ) : ℂ) *
        (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
          eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
            ((q*r : ℕ) : ℝ))) =
      s2Zero M q r s i + (M : ℂ) * s2Freq M H q r s i := by
  let g := fun h : ℤ =>
    bumpHat ((h : ℝ)*M/((q*r : ℕ) : ℝ)) *
    eC ((h : ℝ) * ((((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) : ℝ) - 0) /
      ((q*r : ℕ) : ℝ))
  let J := Icc (-(H : ℤ)) (H : ℤ)
  have hJ : J.filter (· = 0) = {0} := by
    ext h
    simp only [J,mem_filter,mem_Icc,mem_singleton]
    omega
  have hsum : (∑ h ∈ J, g h) = bumpHat 0 +
      ∑ h ∈ firstFrequencyIndices H, bumpHat ((h : ℝ)*M/((q : ℝ)*r)) *
        firstFrequencyPhase i r (2*h) q := by
    rw [← sum_filter_add_sum_filter_not J (· = 0), hJ, sum_singleton]
    refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
    · simp [g,eC_zero]
    · refine sum_congr rfl ?_
      intro h _
      dsimp only [g]
      rw [s2_phase hd,Nat.cast_mul]
  rw [hsum,s2Zero,s2Freq]
  push_cast
  ring

lemma s2_tail_estimate (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q r s i M H : ℕ), 0 < q → 0 < r → Nat.Coprime i (q*r) → 0 < M →
    ‖s2Tail M H q r s i‖ ≤
      C * (((q : ℝ)*r)/M) * (((q : ℝ)*r)/(((H+1 : ℕ) : ℝ)*M)) ^ P := by
  obtain ⟨C,hC,hPoisson⟩ := finite_poisson_bump P
  refine ⟨C,hC,?_⟩
  intro q r s i M H hq hr hi hM
  have hd := Nat.mul_pos hq hr
  have h := hPoisson (q*r) (3*M) H ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ)
    0 M hd le_rfl (by positivity) (by push_cast; linarith)
  have he : (Icc 1 (3*M)).filter (fun m => m*i ≡ 2 [MOD q*r]) =
      (Icc 1 (3*M)).filter (fun m : ℕ => (m : ℤ) ≡
        ((2 * WeakChen17693.zmodInvNat (q*r) i : ℕ) : ℤ) [ZMOD ((q*r : ℕ) : ℤ)]) := by
    ext m
    simp only [mem_filter, s2_residue hd hi]
  rw [s2_split_frequency hd M H i s,← he] at h
  simpa only [s2Tail,s2Progression,sub_zero,Nat.cast_mul] using h

lemma s2_zero_functional (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) :
    s2Functional I T β Q L (s2Zero M) = zeroTwo I T β Q M L := by
  unfold s2Functional zeroTwo
  refine sum_congr rfl ?_
  intro q _
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  unfold s2Zero s2Coeff
  ring

end
end TwinSwitch.Disp

end PartDispS2Poisson

section PartDispS2Frequency

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

private lemma frequency_order (I T : Finset ℕ) (Q H L : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℂ)
    (hz : ∀ q, 2*q < Q → ∀ r s i f j h, A q r s i f j h = 0) :
    (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I,
      ∑ h ∈ firstFrequencyIndices H, A q r s i f j h) =
    ∑ f ∈ Icc 1 L, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T,
      ∑ h ∈ firstFrequencyIndices H,
      ∑ q ∈ (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q), A q r s i f j h := by
  let J := firstFrequencyIndices H
  let F := fun q : ℕ => (Icc 1 L).filter (fun f => f ∣ q)
  have h₁ (q : ℕ) :
      (∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) =
      ∑ f ∈ F q, ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, A q r s i f j h := by
    calc
      _ = ∑ f ∈ F q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ j ∈ I, ∑ h ∈ J,
          A q r s i f j h := by
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T ×ˢ I) (t := F q)
            (f := fun a f => ∑ j ∈ I, ∑ h ∈ J, A q a.1 a.2.1 a.2.2 f j h))
      _ = _ := by
        refine sum_congr rfl ?_
        intro f _
        simpa only [sum_product] using
          (sum_comm (s := T ×ˢ T) (t := I ×ˢ I)
            (f := fun a b => ∑ h ∈ J, A q a.1 a.2 b.1 f b.2 h))
  change (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I,
    ∑ f ∈ F q, ∑ j ∈ I, ∑ h ∈ J, A q r s i f j h) = _
  simp_rw [h₁]
  unfold F
  conv_lhs =>
    arg 2; ext q; rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro f _
  rw [← sum_filter]
  let Qf := (ETwo.qWindow Q).filter (fun q => f ∣ q)
  let Df := (Icc 1 (3*Q)).filter (fun q => Odd q ∧ f ∣ q)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r ∈ T, ∑ s ∈ T, ∑ h ∈ J, ∑ q ∈ Qf,
        A q r s i f j h := by
      simpa only [sum_product] using (sum_comm (s := Qf) (t := I ×ˢ I ×ˢ T ×ˢ T ×ˢ J)
        (f := fun q a => A q a.2.2.1 a.2.2.2.1 a.1 f a.2.1 a.2.2.2.2))
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun h _ => ?_
      have hsub : Qf ⊆ Df := by
        intro q hq
        obtain ⟨hq,hf⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2,hf⟩
      apply sum_subset hsub
      intro q hq hq'
      apply hz
      by_contra! hn
      obtain ⟨hqq,hodd,hf⟩ := mem_filter.mp hq
      exact hq' (mem_filter.mpr ⟨mem_filter.mpr ⟨hqq,hn,hodd⟩,hf⟩)

def s2Summand (β : ℕ → ℂ) (Q M q r s i f j : ℕ) (h : ℤ) : ℂ :=
  primitiveCharacterMass f i j * (β r * conj (β s) / (r : ℂ)) *
    (firstFrequencyWeightRaw Q M r 0 h q / ((q : ℂ) * ((q*s).totient : ℂ)) *
      firstFrequencyPhase i r (2*h) q)

private lemma local_sum (I : Finset ℕ) (β : ℕ → ℂ) (Q M q r s i H L : ℕ)
    (hq : 0 < q) (hi : Nat.Coprime i q) (hI : ∀ j ∈ I, Nat.Coprime j q) :
    bumpC ((q : ℝ)/Q) * (β r * conj (β s) * (s2Coeff I L q s i * s2Freq M H q r s i)) =
      ∑ f ∈ (Icc 1 L).filter (fun f => f ∣ q), ∑ j ∈ I, ∑ h ∈ firstFrequencyIndices H,
        s2Summand β Q M q r s i f j h := by
  rw [s2Coeff_expansion I L q s i hq hi hI]
  simp only [mul_sum, sum_mul]
  simp only [s2Freq, mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  simp only [s2Summand,firstFrequencyWeightRaw,bumpC,mul_zero,zero_div,eC_zero,mul_one]
  ring

theorem s2_firstFrequency {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) (M H : ℕ) :
    s2Functional I T β Q L (s2Freq M H) = firstFrequency I T β Q M H L 0 := by
  have hz (q : ℕ) (hq : 2*q < Q) (r s i f j : ℕ) (h : ℤ) :
      s2Summand β Q M q r s i f j h = 0 := by
    have hQ := g.hQ
    have hle : (q : ℝ)/Q ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2*(q : ℝ) < Q := by exact_mod_cast hq
      linarith
    simp [s2Summand,firstFrequencyWeightRaw,bumpFun_eq_zero_of_le hle]
  refine Eq.trans ?_ ((frequency_order I T Q H L (s2Summand β Q M) hz).trans ?_)
  · unfold s2Functional
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => sum_congr rfl fun i hi => ?_
    exact local_sum I β Q M q r s i H L (S2Good.mod_pos hq) (g.short_main hq i hi) (g.short_main hq)
  · simp only [firstFrequency,mul_sum,s2Summand,mul_assoc]

/-- Exact mixed-term identity. The bad set records the second modulus
sharing a factor with the long variable. -/
theorem mixedTwo_identity {I T : Finset ℕ} {Q R L W : ℕ}
    (g : S2Good I T Q R L W) (β : ℕ → ℂ) (M H : ℕ) :
    mixedTwo I T β Q M L =
      zeroTwo I T β Q M L + (M : ℂ) * firstFrequency I T β Q M H L 0 +
        s2Functional I T β Q L (s2Tail M H) - s2Functional I T β Q L (s2Bad M) := by
  rw [mixedTwo_eq g,← s2_firstFrequency g,← s2_zero_functional]
  simp only [s2Functional,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  unfold s2Tail
  ring

end
end TwinSwitch.Disp

end PartDispS2Frequency

section PartDispS2Norm

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp
noncomputable section

def s2Norm (I T : Finset ℕ) (Q : ℕ) (V : ℕ → ℕ → ℕ → ℕ → ℂ) : ℝ :=
  ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ‖V q r s i‖

lemma s2_card_q (Q : ℕ) : ((ETwo.qWindow Q).card : ℝ) ≤ 3 * Q := by
  have h : (ETwo.qWindow Q).card ≤ 3 * Q := (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  exact_mod_cast h

namespace S2Good

variable {I T : Finset ℕ} {Q R L W : ℕ}

lemma card_T (g : S2Good I T Q R L W) : (T.card : ℝ) ≤ 4 * R := by
  have h : T ⊆ Icc 1 (4*R) := fun s hs =>
    mem_Icc.mpr ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩
  have hc : T.card ≤ 4 * R := (card_le_card h).trans (by simp [Nat.card_Icc])
  exact_mod_cast hc

lemma low_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) :
    (Q : ℝ)*R ≤ 2 * q * (s : ℝ) := by
  exact_mod_cast Nat.mul_le_mul (mem_filter.mp hq).2.1 (mem_Icc.mp (g.secondary s hs).1).1

lemma high_size (g : S2Good I T Q R L W)
    {q s : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) :
    (q : ℝ)*s ≤ 12 * Q * (R : ℝ) := by
  have h := Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hq).1).2 (mem_Icc.mp (g.secondary s hs).1).2
  exact_mod_cast h.trans_eq (by ring : 3*Q*(4*R) = 12*Q*R)

lemma coeff_bound (g : S2Good I T Q R L W)
    {Y : ℝ} {q s i : ℕ} (hq : q ∈ ETwo.qWindow Q) (hs : s ∈ T) (hi : i ∈ I)
    (hφ : (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y) :
    ‖s2Coeff I L q s i‖ ≤ 2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R) := by
  refine (norm_s2Coeff_le I L q s i (mod_pos hq) (g.short_main hq i hi) (g.short_main hq)).trans ?_
  have hQ := g.hQ
  have hR := g.hR
  have hφp : (0 : ℝ) < (q*s).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (mod_pos hq) (g.sec_pos hs))
  rw [div_le_div_iff₀ hφp (by positivity)]
  calc
    _ ≤ (I.card : ℝ)*L^2 * (2*q*s) :=
      mul_le_mul_of_nonneg_left (g.low_size hq hs) (by positivity)
    _ = 2 * I.card * (L : ℝ)^2 * ((q : ℝ)*s) := by ring
    _ ≤ 2 * I.card * (L : ℝ)^2 * (Y * (q*s).totient) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hφp).mp hφ) (by positivity)
    _ = _ := by ring

end S2Good

lemma s2_bump_norm (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC,Complex.norm_real,Real.norm_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

theorem s2Functional_bound {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    (β : ℕ → ℂ) {B Y : ℝ} (hB : 0 ≤ B) (_hY : 0 ≤ Y)
    (hβ : ∀ r ∈ T, ‖β r‖ ≤ B)
    (hφ : ∀ q ∈ ETwo.qWindow Q, ∀ s ∈ T, (q : ℝ)*s / ((q*s).totient : ℝ) ≤ Y)
    (V : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ‖s2Functional I T β Q L V‖ ≤
      B^2 * (2 * I.card * (L : ℝ)^2 * Y / ((Q : ℝ)*R)) * s2Norm I T Q V := by
  simp only [s2Functional,s2Norm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  simp only [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (by positivity) (s2_bump_norm _)).trans ?_
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (hβ r hr) (hβ s hs) (norm_nonneg _) hB)
    (g.coeff_bound hq hs hi (hφ q hq s hs)) (norm_nonneg _) (by positivity)) (norm_nonneg _)

def s2Remainder (P Q R M H : ℕ) : ℝ :=
  (12 * (Q : ℝ) * R/M) * (12 * (Q : ℝ) * R/(((H : ℝ)+1)*M)) ^ P

theorem s2TailBound (P : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I T : Finset ℕ} {Q R L W : ℕ}, S2Good I T Q R L W →
      ∀ (M H : ℕ), 1 ≤ M →
        s2Norm I T Q (s2Tail M H) ≤
          48 * (Q : ℝ) * R^2 * I.card * (C * s2Remainder P Q R M H) := by
  obtain ⟨C,hC,hest⟩ := s2_tail_estimate P
  refine ⟨C,hC,?_⟩
  intro I T Q R L W g M H hm
  let E := C * s2Remainder P Q R M H
  have he : 0 ≤ E := by unfold E s2Remainder; positivity
  calc
    _ ≤ ∑ _q ∈ ETwo.qWindow Q, ∑ _r ∈ T, ∑ _s ∈ T, ∑ _i ∈ I, E := by
      refine sum_le_sum fun q hq => sum_le_sum fun r hr =>
        sum_le_sum fun s _ => sum_le_sum fun i hi => ?_
      refine (hest _ _ _ _ _ _ (S2Good.mod_pos hq) (g.sec_pos hr)
        (g.short_both hq hr i hi) hm).trans ?_
      have hqr := g.high_size hq hr
      unfold E s2Remainder
      rw [← mul_assoc C,Nat.cast_add,Nat.cast_one]
      gcongr
    _ = ((ETwo.qWindow Q).card : ℝ) * (T.card * (T.card * (I.card * E))) := by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ 3 * (Q : ℝ) * (4 * R * (4 * R * (I.card * E))) := by
      have h₁ := s2_card_q Q
      have h₂ := g.card_T
      gcongr
    _ = _ := by unfold E; ring

end
end TwinSwitch.Disp

end PartDispS2Norm

section PartDispS2Rough

open Finset
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

/-- Count the exceptional secondary moduli sharing a prime with a fixed integer.
The roughness condition is only needed on the common factors. -/
lemma card_nonunits_rough (U : Finset ℕ) {n B W K : ℕ}
    (hn0 : 0 < n) (hW : 1 ≤ W) (hn : n.divisors.card ≤ K)
    (hU : ∀ s ∈ U, 1 ≤ s ∧ s ≤ B)
    (hrough : ∀ s ∈ U, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ s → W ≤ p) :
    (U.filter (fun s => ¬ Nat.Coprime n s)).card ≤ K * (B/W) := by
  let D := n.divisors.filter (fun p => W ≤ p)
  let A := fun p => (range B.succ).filter (fun s => s ≠ 0 ∧ p ∣ s)
  have hsub : U.filter (fun s => ¬ Nat.Coprime n s) ⊆ D.biUnion A := by
    intro s hs
    obtain ⟨hsU,hns⟩ := mem_filter.mp hs
    obtain ⟨p,hp,hpn,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hns
    have hs' := hU s hsU
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpn,hn0.ne'⟩,
      hrough s hsU p hp hpn hps⟩,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hps⟩⟩
  calc
    _ ≤ (D.biUnion A).card := card_le_card hsub
    _ ≤ ∑ p ∈ D, (A p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ D, B/W := by
      refine sum_le_sum ?_
      intro p hp
      rw [show (A p).card = B/p from Nat.card_multiples' B p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 hW
    _ = D.card * (B/W) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hn)

lemma card_nonunits_rough_real (U : Finset ℕ) {n B W K : ℕ}
    (hn0 : 0 < n) (hW : 1 ≤ W) (hn : n.divisors.card ≤ K)
    (hU : ∀ s ∈ U, 1 ≤ s ∧ s ≤ B)
    (hrough : ∀ s ∈ U, ∀ p : ℕ, p.Prime → p ∣ n → p ∣ s → W ≤ p) :
    ((U.filter (fun s => ¬ Nat.Coprime n s)).card : ℝ) ≤ (K : ℝ) * (B/W) := by
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_nonunits_rough U hn0 hW hn hU hrough)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)

lemma s2_totient_mul_le (q s : ℕ) (hq : 0 < q) :
    (q*s).totient ≤ q.totient * s := by
  rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
  refine le_trans ?_ (show (((range q).filter (fun a => Nat.Coprime q a)) ×ˢ range s).card ≤ _
    by rw [card_product,card_range])
  apply card_le_card_of_injOn (fun a => (a % q, a / q))
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    have hap : Nat.Coprime q a := ha₂.of_dvd_left (dvd_mul_right _ _)
    have ham : Nat.Coprime q (a % q) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact hap.gcd_eq_one
    have had : a/q < s := (Nat.div_lt_iff_lt_mul hq).mpr
      ((mem_range.mp ha₁).trans_eq (mul_comm q s))
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hq),ham⟩,mem_range.mpr had⟩
  · intro a _ b _ he
    obtain ⟨hm,hd⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div a q).symm.trans (by rw [hm,hd,Nat.mod_add_div])

lemma s2_totient_gap {s W K : ℕ} (hs : 0 < s) (hW : 1 ≤ W)
    (hk : s.divisors.card ≤ K)
    (hr : ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p) :
    (s : ℝ) - s.totient ≤ (K : ℝ)*(s/W) := by
  have hb := card_nonunits_rough_real (Ico 1 (1+s)) (B := s) hs hW hk
    (fun i hi => ⟨(mem_Ico.mp hi).1, by have := (mem_Ico.mp hi).2; omega⟩)
    (fun _ _ p hp hd _ => hr p hp hd)
  have he := card_filter_add_card_filter_not (s := Ico 1 (1+s)) (fun a => Nat.Coprime s a)
  rw [Nat.filter_coprime_Ico_eq_totient,Nat.card_Ico] at he
  have hc : s.totient + ((Ico 1 (1+s)).filter (fun i => ¬ Nat.Coprime s i)).card = s :=
    he.trans (by omega)
  have hcr : (s.totient : ℝ) + ((Ico 1 (1+s)).filter (fun i => ¬ Nat.Coprime s i)).card =
      (s : ℝ) := by exact_mod_cast hc
  linarith

noncomputable def s2Scale (q r s : ℕ) : ℂ :=
  if Nat.Coprime r s then ((q*s).totient : ℂ) / ((q.totient : ℂ) * s) else 0

lemma norm_s2Scale_err {q r s W K : ℕ} (hq : 0 < q) (hs : 0 < s) (hW : 1 ≤ W)
    (hk : s.divisors.card ≤ K) (hr : ∀ p : ℕ, p.Prime → p ∣ s → W ≤ p) :
    ‖1 - s2Scale q r s‖ ≤ (K : ℝ)/W + if ¬Nat.Coprime r s then 1 else 0 := by
  by_cases hc : Nat.Coprime r s
  · have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hhi : ((q*s).totient : ℝ) ≤ (q.totient : ℝ)*s := by exact_mod_cast s2_totient_mul_le q s hq
    have hlo : (q.totient : ℝ)*s.totient ≤ ((q*s).totient : ℝ) :=
      by exact_mod_cast Nat.totient_super_multiplicative q s
    have hr' := s2_totient_gap hs hW hk hr
    have hratio : ((q*s).totient : ℝ) / ((q.totient : ℝ)*s) ≤ 1 :=
      (div_le_one (by positivity)).mpr hhi
    rw [s2Scale,ite_eq_left hc,ite_eq_right (not_not.mpr hc),add_zero,
      show (1 : ℂ) - ((q*s).totient : ℂ)/((q.totient : ℂ)*s) =
        ((1 - ((q*s).totient : ℝ)/((q.totient : ℝ)*s) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hratio)]
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hlo
    calc
      _ = (q.totient : ℝ)*((s : ℝ) - (K : ℝ)*(s/W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr']) hφ.le
  · rw [s2Scale,ite_eq_right hc,ite_eq_left hc,sub_zero,norm_one]
    exact le_add_of_nonneg_left (by positivity)

end TwinSwitch.Disp

end PartDispS2Rough

section PartDispS2Bad

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

lemma S2Good.nonunit {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {K n : ℕ} (hn : 0 < n) (hK : n.divisors.card ≤ K) :
    ((T.filter (fun s => ¬Nat.Coprime n s)).card : ℝ) ≤ (K : ℝ)*(4*R/W) := by
  have h := card_nonunits_rough_real T (B := 4*R) hn (show 1 ≤ W by have := g.hW; omega) hK
    (fun s hs => ⟨g.sec_pos hs,(mem_Icc.mp (g.secondary s hs).1).2⟩)
    (fun s hs p hp _ hps => (g.secondary s hs).2.2 p hp hps)
  push_cast at h
  exact h

/-- For fixed i and m the two moduli q and r divide the same nonzero integer.
Roughness saves a factor W on the remaining modulus s. -/
lemma s2Bad_fixed {I T : Finset ℕ} {Q R L W : ℕ} (g : S2Good I T Q R L W)
    {m i K : ℕ} (hi : i ∈ I) (hm : 0 < m)
    (ht : (m*i-2).divisors.card ≤ K) (hu : m.divisors.card ≤ K) :
    (∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T,
      if m*i ≡ 2 [MOD q*r] ∧ ¬Nat.Coprime m s then (1 : ℝ) else 0) ≤
        (K : ℝ)^3 * (4*R/W) := by
  let V := ETwo.qWindow Q ×ˢ T ×ˢ T
  let A := V.filter (fun p => m*i ≡ 2 [MOD p.1*p.2.1] ∧ ¬ Nat.Coprime m p.2.2)
  let D := (m*i-2).divisors
  let S := T.filter fun s => ¬Nat.Coprime m s
  have hmi : 2 < m*i := by
    have := (g.short i hi).2.1
    have := g.hQ
    exact (show 2 < i by omega).trans_le (Nat.le_mul_of_pos_left _ hm)
  have hsub : A ⊆ D ×ˢ D ×ˢ S := by
    rintro ⟨q,r,s⟩ h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    have hd : q*r ∣ m*i-2 := (Nat.modEq_iff_dvd' hmi.le).mp h₂.symm
    have hpos : m*i-2 ≠ 0 := by omega
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hpos⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hpos⟩,
        mem_filter.mpr ⟨(mem_product.mp (mem_product.mp h₁).2).2,h₃⟩⟩⟩
  have hS : (S.card : ℝ) ≤ (K : ℝ)*(4*R/W) := g.nonunit hm hu
  have hD : (D.card : ℝ) ≤ K := Nat.cast_le.mpr ht
  calc
    _ = (A.card : ℝ) := by
      symm
      rw [show (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) by simp]
      unfold A V
      rw [sum_filter]
      simp only [sum_product]
    _ ≤ ((D ×ˢ D ×ˢ S).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (D.card : ℝ)*(D.card*(S.card : ℝ)) := by rw [card_product, card_product]; push_cast; rfl
    _ ≤ (K : ℝ)*(K*((K : ℝ)*(4*R/W))) := by gcongr
    _ = _ := by ring

theorem s2Bad_bound {I T : Finset ℕ} {Q R L W : ℕ}
    (g : S2Good I T Q R L W) (M N K : ℕ)
    (hI : ∀ i ∈ I, i ≤ N) (hK : ∀ n ≤ 3*M*N, n.divisors.card ≤ K) :
    s2Norm I T Q (s2Bad M) ≤ 12 * (M : ℝ) * R * I.card * (K : ℝ)^3 / W := by
  let A := fun (q r s i m : ℕ) =>
    if m*i ≡ 2 [MOD q*r] ∧ ¬ Nat.Coprime m s then (1 : ℝ) else 0
  let J := Icc 1 (3*M)
  calc
    _ ≤ ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, ∑ i ∈ I, ∑ m ∈ J, A q r s i m := by
      refine sum_le_sum fun q _ => sum_le_sum fun r _ => sum_le_sum fun s _ =>
        sum_le_sum fun i _ => ?_
      unfold s2Bad A
      rw [← sum_filter]
      exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => s2_bump_norm _)
    _ = ∑ i ∈ I, ∑ m ∈ J, ∑ q ∈ ETwo.qWindow Q, ∑ r ∈ T, ∑ s ∈ T, A q r s i m := by
      simpa only [sum_product] using (sum_comm (s := ETwo.qWindow Q ×ˢ T ×ˢ T)
        (t := I ×ˢ J) (f := fun p a => A p.1 p.2.1 p.2.2 a.1 a.2))
    _ ≤ ∑ _i ∈ I, ∑ _m ∈ J, (K : ℝ)^3 * (4*R/W) := by
      refine sum_le_sum fun i hi => sum_le_sum fun m hm => ?_
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      have hmi := Nat.mul_le_mul hm2 (hI i hi)
      exact s2Bad_fixed g hi hm1
        (hK _ ((Nat.sub_le _ _).trans hmi))
        (hK _ ((Nat.le_mul_of_pos_right _ (g.short i hi).1.pos).trans hmi))
    _ = _ := by
      simp only [J,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      push_cast
      ring

end TwinSwitch.Disp

end PartDispS2Bad

end PsLibTDispS2BadScope
