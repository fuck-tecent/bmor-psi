import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.NormF
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.PairA
namespace KcShift95.Transfer
open KcThm26 KcThm26.MinRed Classical
lemma state_unique {P : PrmW} {ζ : ℝ} {a b c d g : ℕ} {α β : ℕ → ℂ}
    (hk : 1 ≤ P.k)
    (hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j))
    (hlam : 0 < P.lam 1) (hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i : ℕ) + 1))
    (hz : ∀ i : Fin P.k, ∀ p ∈ markSet P.H P.k P.lam i, (p : ℝ) < Real.exp ((Lg P) ^ ζ))
    {u u' : (ℕ × ℕ) × ℕ} (hu : u ∈ S_fiber P g)
    (hf : KcShiftTII.fD (P.H : ℝ) ζ a b c d α β u ≠ 0)
    (hu' : u' ∈ S_fiber P g) (hpos : u'.1 = u.1) : u' = u := by
  obtain ⟨_, hdu, _, hpc⟩ := mem_stateSet_iff.mp hu
  obtain ⟨_, hdu', _, hpc'⟩ := mem_stateSet_iff.mp hu'
  have hm : u.1.1 / u.2 = 1 ∨ Real.exp ((Lg P) ^ ζ) < ((u.1.1 / u.2).minFac : ℝ) := by
    unfold KcShiftTII.fD at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2
    · exact absurd rfl hf
  have hd' : u'.2 ∣ u.1.1 := by rw [← hpos]; exact Nat.dvd_of_mem_divisors hdu'
  have he : u'.2 = u.2 := unique_c_in_fiber_of_rough hk hdisj hlam hle hz
    (Nat.dvd_of_mem_divisors hdu) hd' hpc hpc' hm
  exact Prod.ext hpos he

lemma active_coprime {P : PrmW} (hP : HypW P) {ζ : ℝ} {a b c d g : ℕ} {α β : ℕ → ℂ}
    (hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (markSet P.H P.k P.lam i) (markSet P.H P.k P.lam j))
    (hlam : 0 < P.lam 1) (hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i : ℕ) + 1))
    (hNz : (P.N.natAbs : ℝ) < Real.exp ((Lg P) ^ ζ))
    {u : (ℕ × ℕ) × ℕ} (hu : u ∈ S_fiber P g)
    (hf : KcShiftTII.fD (P.H : ℝ) ζ a b c d α β u ≠ 0) : Nat.Coprime u.1.1 P.N.natAbs := by
  obtain ⟨_, hdu, _, hpc⟩ := mem_stateSet_iff.mp hu
  have hpc' : (∃ S : Fin P.k → Finset ℕ,
      (∀ i, S i ∈ (markSet P.H P.k P.lam i).powersetCard (JJ P + 1)) ∧ u.2 = ∏ i, ∏ p ∈ S i, p) := hpc
  obtain ⟨hsq, _, _, hpf, _⟩ := prodCard_props hdisj hP.hk hlam hle hpc'
  have hm : u.1.1 / u.2 = 1 ∨ Real.exp ((Lg P) ^ ζ) < ((u.1.1 / u.2).minFac : ℝ) := by
    unfold KcShiftTII.fD at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2
    · exact absurd rfl hf
  have hc : Nat.Coprime u.2 P.N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpN
    obtain ⟨i, hi⟩ := hpf p hp hpu
    exact hP.hmarkCop i p hi (Int.natCast_dvd.mpr hpN)
  have hnpos : 0 < P.N.natAbs := Int.natAbs_pos.mpr hP.hNne
  have hcm : Nat.Coprime (u.1.1 / u.2) P.N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpN
    have hpN' : (p : ℝ) ≤ P.N.natAbs := by exact_mod_cast Nat.le_of_dvd hnpos hpN
    rcases hm with hm | hm
    · rw [hm] at hpm; exact hp.one_lt.ne' (Nat.dvd_one.mp hpm)
    · have hh : ((u.1.1 / u.2).minFac : ℝ) ≤ p := by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpm
      linarith
  rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)]
  exact hc.mul_left hcm
end KcShift95.Transfer
