import Conjectures.NoThreeInLine.Density1505AllLargeN.Prior
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cancellation

namespace Radial1505.Wavefront
open SweepApplication Filter
open scoped Topology

/-- The chosen mass per unit side is 1.505001888... . Reserving one
millionth for the scan loss still absorbs the last five rows and columns. -/
theorem all_sizes (cert : ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, ProfileCap.energy x y ≤ 328014/100000) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3 / 2 + 1 / 200 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := by
  have limit := loss_tends_zero
    (RiskMomentAssembly.retirement_from_angular cert) cancelled_times_limit
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (limit.eventually_lt_const (show (0:ℝ) < 1/1000000 by norm_num))
  refine ⟨6 * (K + 2000000), ?_⟩
  intro n hn
  let k := n / 6
  have hk0 : K + 2000000 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
    (by rw [Nat.mul_comm]; exact hn)
  have hKk : K ≤ k := le_trans (Nat.le_add_right K _) hk0
  have hk : 2000000 ≤ k := le_trans (Nat.le_add_left _ _) hk0
  have hkn : 6*k ≤ n := Nat.mul_div_le n 6
  have hnk : (n:ℝ) ≤ 6 * (k:ℝ) + 5 := by
    exact_mod_cast (show n ≤ 6*k+5 by dsimp [k]; omega)
  have hkR : (2000000:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (0:ℝ) < 6 * k := by linarith
  have hsmall := (div_lt_iff₀ hs).mp (hK k hKk)
  have hmean : (3 / 2 + 1 / 200 : ℝ) * n < (law k).mean := by
    unfold scale at hsmall
    linarith only [hnk,hkR,hsmall]
  obtain ⟨S, ⟨hb,hd⟩, hcount⟩ := (law k).witness hmean
  exact ⟨S, ⟨fun p hp => ⟨(hb p hp).1.trans_le hkn, (hb p hp).2.trans_le hkn⟩, hd⟩, hcount.le⟩

end Radial1505.Wavefront
