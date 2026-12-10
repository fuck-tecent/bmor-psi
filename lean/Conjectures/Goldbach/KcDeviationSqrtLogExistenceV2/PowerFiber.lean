import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FrequencyFiber
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.NpsB

open Finset

namespace KcSqrtLogFiber

theorem power_difference_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (I : Finset ℕ), I ⊆ Finset.Icc 1 m → ∀ u : ℤ,
        ((univ.filter (fun z : (Fin s → ↥I) × (Fin s → ↥I) =>
          (∑ i, (((z.1 i : ℕ)^d : ℕ) : ℤ)) - ∑ i, (((z.2 i : ℕ)^d : ℕ) : ℤ) = u)).card : ℝ)
        ≤ C*((m:ℝ)+1)^(2*(s:ℝ)-d+ε) := by
  classical
  obtain ⟨s, hs, h⟩ := KcNPS.energyK d hd
  refine ⟨s, hs, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro m I hI u
  have hshift : ∀ r ∈ I, 2*r^d ≤ 2*m^d := fun r hr =>
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Finset.mem_Icc.mp (hI hr)).2 d)
  have hm := hbound (2*m^d) m I hI hshift
  rw [KcNPS.energy_reduce _ _ _ _ hshift, ← KcNPS.energy_moment d (by omega),
    show PrimePowerShift.moment I d (2*s) = ((PrimePowerMoment.solutions I d s).card : ℝ)
      from PrimePowerMoment.powerMoment_eq I d s (by omega)] at hm
  apply le_trans _ hm
  have hzero := shifted_card_le_zero (fun z : Fin s → ↥I => ∑ i, (((z i : ℕ)^d : ℕ) : ℤ)) u
  have eqset : (univ.filter (fun z : (Fin s → ↥I) × (Fin s → ↥I) =>
      (∑ i, (((z.1 i : ℕ)^d : ℕ) : ℤ)) - ∑ i, (((z.2 i : ℕ)^d : ℕ) : ℤ) = 0)) =
      PrimePowerMoment.solutions I d s := by
    ext z
    constructor
    · intro hz
      have h := sub_eq_zero.mp (Finset.mem_filter.mp hz).2
      unfold PrimePowerMoment.solutions
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold PrimePowerMoment.score
      exact_mod_cast h
    · intro hz
      unfold PrimePowerMoment.solutions at hz
      have h := (Finset.mem_filter.mp hz).2
      unfold PrimePowerMoment.score at h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, sub_eq_zero.mpr ?_⟩
      exact_mod_cast h
  rw [← eqset]
  exact_mod_cast hzero

end KcSqrtLogFiber
