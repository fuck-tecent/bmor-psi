import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P011
import Conjectures.QuantumProblems.SicAllDimensions.P085
import Conjectures.QuantumProblems.SicAllDimensions.P086

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
theorem principalGhostCandidate_idempotent (d : RankOneDimension) :
    principalGhostCandidate d ^ 2 = principalGhostCandidate d :=
  principalGhostCandidate_idempotent_of_realShift d (isPrincipalRealShift_one d)
theorem principalLiveUnitModulus_holds : principalLiveUnitModulus := by
  intro d
  obtain ⟨τ, hτ⟩ := exists_switchesSqrt
    (rankOneRealQuadraticFieldData d).discr_pos
    (not_isSquare_numberField_discr (rankOneField_finrank d))
  exact ⟨τ, fun p hp ↦ norm_map_principalNormGhostOverlap d hτ hp⟩
theorem exists_rankOneFiducial (d : ℕ) (hd : 0 < d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ P₀ : (Matrix (Fin d) (Fin d) ℂ), IsFiducial 1 P₀ := by
  let _ : NeZero d := ⟨by omega⟩
  by_cases hlarge : 3 < d
  · exact exists_rankOneFiducialAboveThree
      principalGhostCandidate_idempotent principalLiveUnitModulus_holds d hlarge
  · have hdle : d ≤ 3 := by omega
    interval_cases d
    · exact ⟨fiducialDimOne, fiducialDimOne_isFiducial⟩
    · exact ⟨fiducialDimTwo, fiducialDimTwo_isFiducial⟩
    · exact ⟨fiducialDimThree, fiducialDimThree_isFiducial⟩
end SIC
end
end

section
namespace SIC
theorem exists_SIC (d : ℕ) (hd : d ≥ 1) :
    ∃ P : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ,
      (∀ p, (P p).conjTranspose = P p ∧ (P p) ^ 2 = P p ∧ (P p).rank = 1) ∧
      (∀ p q, p ≠ q → (P p * P q).trace = 1 / ((d : ℂ) + 1)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_rankOneFiducial d (by omega)
  refine ⟨WHCovariantFamily P, ?_, ?_⟩
  · intro p
    have hp := hP.isRSIC.isRankRHProjector p
    exact ⟨hp.isHProjector.hermitian.eq, hp.isHProjector.idempotent, hp.rank_eq⟩
  · intro p q hpq
    by_cases hd1 : d = 1
    · subst d
      exact (hpq (Subsingleton.elim _ _)).elim
    · have htrace := rsic_trace_formula 1 (by omega) _ hP.isRSIC p q
      simp only [ite_eq_right hpq] at htrace
      push_cast at htrace
      rw [htrace]
      have hminus : (d : ℂ) - 1 ≠ 0 := by
        exact sub_ne_zero.mpr (by exact_mod_cast hd1)
      rw [show (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) by ring]
      simpa using mul_div_mul_left (1 : ℂ) ((d : ℂ) + 1) hminus
end SIC
end
