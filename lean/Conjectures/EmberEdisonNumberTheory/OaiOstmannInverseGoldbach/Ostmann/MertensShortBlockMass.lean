import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAbsoluteRightBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedShiftResidues
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/MultiplicativeSieveProof.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

 theorem primitive_multiplicative_large_sieve (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (J : ℤ) (c : Fin M → ℂ)
    (S : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hS : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ S q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ S q,
      ‖∑ n, c n * χ ((J + (n.val : ℤ) : ℤ) : ZMod q)‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2 := by
  classical
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ χ ∈ S q, ‖∑ n, c n * χ ((J + (n.val : ℤ) : ℤ) : ZMod q)‖ ^ 2) ≤
        ∑ h ∈ reducedNumerators q, ‖additiveSieveSum (fun n => star (c n)) J q h‖ ^ 2 := by
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    let : NeZero q := ⟨ne_of_gt hqpos⟩
    have h := primitive_character_energy_le (S q) (hS q hq) c
      (fun n => ((J + (n.val : ℤ) : ℤ) : ZMod q))
    rw [sum_reducedNumerators_eq_units]
    simpa only [additiveSieveSum, sieveAdditivePhase_eq_stdAddChar,
      ZMod.natCast_zmod_val] using h
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q,
        ‖additiveSieveSum (fun n => star (c n)) J q h‖ ^ 2 :=
      Finset.sum_le_sum hpoint
    _ ≤ _ := by
      simpa only [norm_star] using
        publishedAdditiveLargeSieve M Q hM hQ J (fun n => star (c n))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/MertensShortBlockMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mertens_log_block_upper {C : ℝ} (hM : MertensEstimate C)
    (S : Finset ℕ) (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t)
    (hS : ∀ p ∈ S, p.Prime ∧ s < Real.log p ∧ Real.log p ≤ t) :
    (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ t - s + Real.log 2 + 2 * C := by
  let D := Nat.primesLE ⌊Real.exp t⌋₊ \ Nat.primesLE ⌊Real.exp s⌋₊
  have hsub : S ⊆ D := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := hS p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    apply Finset.mem_sdiff.mpr
    constructor
    · apply Nat.mem_primesLE.mpr
      exact ⟨Nat.le_floor ((Real.log_le_iff_le_exp hp0).mp hhi), hprime⟩
    · intro hh
      have hle : (p : ℝ) ≤ Real.exp s :=
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hh)).trans (Nat.floor_le (Real.exp_nonneg _))
      exact (not_le_of_gt hlo) ((Real.log_le_iff_le_exp hp0).mpr hle)
  have hnest : Nat.primesLE ⌊Real.exp s⌋₊ ⊆ Nat.primesLE ⌊Real.exp t⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans
      (Nat.floor_mono (Real.exp_le_exp.mpr hst)), Nat.prime_of_mem_primesLE hp⟩
  have hupper := hM.upper _ (floor_exp_log_bounds t (hs.trans hst)).1
  have hlower := hM.lower _ (floor_exp_log_bounds s hs).1
  calc
    _ ≤ ∑ p ∈ D, Real.log (p : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ Nat.primesLE ⌊Real.exp t⌋₊, Real.log (p : ℝ) / p) -
        ∑ p ∈ Nat.primesLE ⌊Real.exp s⌋₊, Real.log (p : ℝ) / p :=
      Finset.sum_sdiff_eq_sub hnest
    _ ≤ _ := by linarith [(floor_exp_log_bounds t (hs.trans hst)).2.2,
      (floor_exp_log_bounds s hs).2.1]


theorem logBlock_family_mass_upper {C : ℝ} (hM : MertensEstimate C)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (lo hi : ℝ)
    (hlo : 5 ≤ lo) (hlohi : lo ≤ hi) :
    (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p) ≤
      (hi - lo + 8 + Real.log 2 + 2 * C) / (lo - 4) := by
  let Q := P.filter (fun p => logCellFamilyWeight (logBlockCenters lo hi) p ≠ 0)
  have hQ (p : ℕ) (hp : p ∈ Q) :
      p.Prime ∧ lo - 4 < Real.log p ∧ Real.log p ≤ hi + 4 := by
    obtain ⟨hpP, hn⟩ := Finset.mem_filter.mp hp
    have hr : lo - 3 ≤ Real.log p ∧ Real.log p ≤ hi + 3 := by
      constructor
      · by_contra! hh
        exact hn (logBlockCenters_weight_zero lo hi p (Or.inl hh))
      · by_contra! hh
        exact hn (logBlockCenters_weight_zero lo hi p (Or.inr hh))
    exact ⟨hP p hpP, by linarith [hr.1], by linarith [hr.2]⟩
  have he : (∑ p ∈ P, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p) =
      ∑ p ∈ Q, (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hz : logCellFamilyWeight (logBlockCenters lo hi) p = 0 := by
      simpa only [Q, Finset.mem_filter, hp, true_and, not_not] using hn
    rw [hz, mul_zero]
  have hw := mertens_log_block_upper hM Q (lo - 4) (hi + 4)
    (by linarith) (by linarith) hQ
  rw [he]
  apply (le_div_iff₀ (by linarith : 0 < lo - 4)).mpr
  calc
    _ = ∑ p ∈ Q, (lo - 4) * (p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p ∈ Q, Real.log (p : ℝ) / p := by
      apply Finset.sum_le_sum
      intro p hp
      have h1 := logCellFamilyWeight_le_one (logBlockCenters lo hi) p
      have h0 := logCellFamilyWeight_nonneg (logBlockCenters lo hi) p
      calc
        _ ≤ (lo - 4) * (p : ℝ)⁻¹ :=
          mul_le_of_le_one_right (mul_nonneg (by linarith) (by positivity)) h1
        _ ≤ Real.log (p : ℝ) / p := by
          simpa only [div_eq_mul_inv] using
            mul_le_mul_of_nonneg_right (hQ p hp).2.1.le (by positivity : 0 ≤ (p : ℝ)⁻¹)
    _ ≤ _ := by linarith


theorem logBlock_family_collision_weight (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (lo hi : ℝ) (hlo : 4 < lo) (p : P) :
    ((p : ℝ)⁻¹ * logCellFamilyWeight (logBlockCenters lo hi) p) * (p : ℝ) ≤
      Real.log (p : ℝ) / (lo - 4) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p p.property).ne_zero
  rw [mul_right_comm, inv_mul_cancel₀ hp0, one_mul]
  by_cases hz : logCellFamilyWeight (logBlockCenters lo hi) p = 0
  · rw [hz]
    exact div_nonneg (Real.log_natCast_nonneg _) (by linarith)
  · have hl : lo - 3 ≤ Real.log (p : ℝ) := by
      by_contra! hh
      exact hz (logBlockCenters_weight_zero lo hi p (Or.inl hh))
    exact (logCellFamilyWeight_le_one _ _).trans
      ((le_div_iff₀ (by linarith : 0 < lo - 4)).mpr (by linarith))

end Ostmann

end OAI

end
