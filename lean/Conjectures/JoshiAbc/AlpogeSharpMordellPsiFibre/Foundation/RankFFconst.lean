import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFDefs

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFconst at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

namespace FFconstAux

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma isIntegral_of_mem_all (h : K)
    (hh : ∀ R : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R) → h ∈ R) : IsIntegral k h := by
  have hmem : h ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap k K) ⊆ V.toSubring},
      V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hh V fun a => hV ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have h1 : IsIntegral (Subring.closure (Set.range (algebraMap k K))) h := hmem
  obtain ⟨p, hpm, hp⟩ := h1
  have hS : ∀ x : Subring.closure (Set.range (algebraMap k K)), (x : K) ∈ Set.range (algebraMap k K) := by
    intro x
    have hle : Subring.closure (Set.range (algebraMap k K)) ≤ (algebraMap k K).range :=
      Subring.closure_le.mpr (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    exact hle x.2
  have hlift : p.map (Subring.closure (Set.range (algebraMap k K))).subtype ∈ Polynomial.lifts (algebraMap k K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hS _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hpm.map _)
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hp

variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]

omit [IsScalarTower k (RatFunc k) K] in
lemma mem_M0N0 (h : K) (hh : h ∈ Mm k K 0 ⊓ Nm k K 0) :
    ∀ R : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R) → h ∈ R := by
  obtain ⟨hM, hN⟩ := Submodule.mem_inf.mp hh
  simp only [Mm, Nm, Submodule.mem_iInf] at hM hN
  intro R hR
  by_cases htop : R = ⊤
  · rw [htop]; exact ValuationSubring.mem_top _
  · have hP : IsPlace k K R := ⟨hR, htop⟩
    have key : h ∈ lineR k K R hP.1 (wR k K R ^ (0 : ℤ)) := by
      by_cases ht : tt k K ∈ R
      · exact hM R hP ht
      · exact hN R hP ht
    change (wR k K R ^ (0 : ℤ))⁻¹ * h ∈ R at key
    simpa using key

lemma M0N0_eq (hS : FFSetting k K) :
    Mm k K 0 ⊓ Nm k K 0 = LinearMap.range (Algebra.linearMap k K) := by
  apply le_antisymm
  · intro h hh
    obtain ⟨a, ha⟩ := hS.const h (isIntegral_of_mem_all h (mem_M0N0 h hh))
    exact ⟨a, ha⟩
  · rintro _ ⟨a, rfl⟩
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · simp only [Mm, Submodule.mem_iInf]
      intro R hP _
      change (wR k K R ^ (0 : ℤ))⁻¹ * _ ∈ R
      simpa using hP.1 a
    · simp only [Nm, Submodule.mem_iInf]
      intro R hP _
      change (wR k K R ^ (0 : ℤ))⁻¹ * _ ∈ R
      simpa using hP.1 a

end FFconstAux

open FFconstAux in
theorem FFconst {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] (hS : FFSetting k K) :
    Module.finrank k ↥(Mm k K 0 ⊓ Nm k K 0) = 1 := by
  rw [M0N0_eq hS, LinearMap.finrank_range_of_inj (algebraMap k K).injective, Module.finrank_self]

end

end PsiFibrePluriRank
