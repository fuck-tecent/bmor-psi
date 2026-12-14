import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteBinDistribution.JointDickman.FiniteBinDistributionDischarge

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/FiniteBinDistributionDischarge.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanFiniteBinDistribution :
    (by
  classical
  exact
    let bin := fun (x : ℝ) (J k : ℕ) =>
      (Finset.Ioc ⌊x ^ ((k : ℝ) / J)⌋₊ ⌊x ^ (((k : ℝ) + 1) / J)⌋₊).filter Nat.Prime
    ∀ J : ℕ, 2 ≤ J →
      ∃ ν : (Fin (J - 1) → Fin (J + 1)) → ℝ,
        (∀ r, 0 ≤ ν r) ∧ Finset.univ.sum ν = 1 ∧
        (∀ (A : ℝ), 0 < A → ∀ r,
          Filter.Tendsto (fun x : ℝ =>
            ((((Finset.Ioc 0 ⌊A * x⌋₊).filter (fun n =>
              ∀ i : Fin (J - 1),
                (r i).val = min ((bin x J (i.val + 1)).sum n.factorization) J)).card : ℝ) /
              (A * x))) Filter.atTop (nhds (ν r))) ∧
        (∀ k : ℕ, 0 < k → k < J →
          (Finset.univ.filter (fun r => ∀ i : Fin (J - 1), k ≤ i.val + 1 → r i = 0)).sum ν =
            OAI.Erdos970.NumberTheoryLean.Dickman.rho (1 / ((k : ℝ) / J)))) := by
  classical
  intro bin J hJ
  obtain ⟨ν, hnonneg, htotal, hlimit, hrho⟩ := OAI.JointDickman.finiteBinDistributionInput J hJ
  refine ⟨ν, hnonneg, htotal, ?_, ?_⟩
  · intro A hA r
    apply (hlimit A hA r).congr'
    refine Filter.Eventually.of_forall fun x => ?_
    unfold OAI.JointDickman.binStateDensity
    refine congrArg (fun s : Finset ℕ => (s.card : ℝ) / (A * x)) ?_
    apply Finset.filter_congr
    intro n _
    constructor
    · intro h i
      exact (congrArg Fin.val (congrFun h i)).symm
    · intro h
      funext i
      exact Fin.ext (h i).symm
  · intro k hk hkJ
    have hpos : 0 < (k : ℝ) / J :=
      div_pos (by exact_mod_cast hk) (by exact_mod_cast (show 0 < J by omega))
    simpa only [OAI.JointDickman.dickmanCDF, if_neg (not_le.mpr hpos)] using hrho k hk hkJ
