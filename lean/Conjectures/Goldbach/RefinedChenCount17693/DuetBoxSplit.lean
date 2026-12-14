import Conjectures.Goldbach.RefinedChenCount17693.DuetBoxClosure
import Conjectures.Goldbach.RefinedChenCount17693.DuetBoxDefs
import Conjectures.Goldbach.RefinedChenCount17693.ChenPack

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from modules below under
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach

Modulus decomposition for the ordinary and exceptional switched sums.
Adapted from Goldbach-Proofs, Apache-2.0,
WeakChenLi2026S1SieveLower/Distribution/Split.lean (good_raw_split565)
and PortWangSieveS7ThirdBandSingleMarkUpper/Marked.lean (window_data).
The prescribed splitting point is the short-side exponent of each box.
-/
noncomputable section
namespace DuetBox
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open ChenMass.Pack (SwitchFrame raw_switch)
open WangS1.Split (block_half rough_cut block_cost liftSeed)

namespace Switch
open ChenBox.Switch (Tier z D Prepared d_pos)
variable {k L : ℕ} {T : Tier} {η : ℝ} {s : ArithmeticFunction ℝ}

theorem frame (B : Box k L) (hf : Fits B T) (hL : 2 ≤ L) (h : Prepared T η k L s) :
    SwitchFrame z T.d B.ν k (D T L) (band η z L) := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast B.upper
  have hle {x : ℝ} (hx : x ≤ 1) : (L:ℝ)^x ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 hx).trans_eq (Real.rpow_one _)
  refine ⟨by norm_num [z],(d_pos T).le,T.cap,fun ha hb => hf.2 ⟨ha,hb⟩,h.level₂,
    ?_,?_,fun _ hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^T.d)).trans
      (Real.rpow_le_rpow (by positivity) hm (d_pos T).le)
  · exact (Nat.floor_le_of_le (hle (show T.d ≤ 1 by linarith [T.cap]))).trans B.upper
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm
      (by norm_num [z]))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans (hle
    (by norm_num [z])))).trans B.upper

theorem high_for (high : ∀ J : ℕ, High J 21) (T : Tier) (η : ℝ) (hη : 0 < η) :
    HighFor T η := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη',eventually_ge_atTop ((R+2)*100000),
    eventually_on_block (eventually_ge_atTop (2:ℕ)),high J, eventually_gt_atTop 0]
    with k hc hr hk hd hh hk' L B hf s hs
  have hL := hd L B.lower
  have hp (p : ℕ) (hm : p ∈ band η z L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half hL B.lower hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  have hn := B.nu_bounds hk'
  refine hh L B _ (raw_switch (frame B hf hL hs) hn.1 hn.2 hk hη' (le_refl R)
    (fun p hm => (hp p hm).le) ?_ hJ hc s ?_ ?_)
  · intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero] using hs.seed.bounded n
  · intro n hn
    have he : n ≤ smallLevel L := by
      by_contra h
      have hz := hs.seed.support n (fun h' => h h'.2)
      exact hn (by simp [liftSeed,hz])
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast B.upper) (by norm_num)))

end Switch

theorem upper (hgrh : DirichletGRH) (high : ∀ J : ℕ, High J 21) :
    Upper WangSieve.sing :=
  Switch.both_tiers hgrh (Switch.high_for high)

end DuetBox
end
