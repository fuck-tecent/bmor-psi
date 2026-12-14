import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDI
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound02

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
    rw [dif_neg (NeZero.ne q), ← DIPoisson.fourier_residue, fourier_coe_apply]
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
