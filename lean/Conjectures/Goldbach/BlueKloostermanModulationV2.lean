import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsUnconditional
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 64 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/Top.lean (this project)
section
namespace BlueMod

open FI in

theorem leaf_fixed_index' : RegionBound RegST4 (1/2) :=
  chain_main (oppPost_of specModel kuzOpp_cs) (samePost_of_cs specModel fiInverse_cs)

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/AssemblyFull.lean (this project)
section
namespace BlueMod

theorem target_half_full : Target (1/2) := by
  unfold Target
  refine RegionBound.split RegW (RegionBound.mono (leaf_weil' _ (by norm_num)) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split RegLS
    (RegionBound.mono (leaf_largeSieve' _ (by norm_num)) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split RegTau
    (RegionBound.mono (leaf_tau' _ (by norm_num)) (fun _ _ _ _ _ h => h.2)) ?_
  refine RegionBound.split (fun R m H J _ => (m : ℝ) * J ≤ H ^ 2 * R)
    (RegionBound.mono leaf_spectral_main' ?_) (RegionBound.mono leaf_fixed_index' ?_)
  · rintro R m H J τ ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro R m H J τ ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, not_le.mp h4⟩

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/EntryFull.lean (this project)
section
theorem Conjectures.Goldbach.BlueKloostermanModulationV2 : (by
  classical
  exact
    let S : (q : ℕ) → [NeZero q] → ZMod q → ZMod q → ℂ := fun q _ a b =>
      ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a*(x : ZMod q) + b*(↑x⁻¹ : ZMod q))
    let Jd := fun J : ℝ => Finset.Ioc ⌊J⌋₊ ⌊2*J⌋₊
    let phase := fun t : ℝ => Complex.exp (2*(Real.pi : ℂ)*Complex.I*(t : ℂ))
    ∀ (ω : ℝ → ℂ), (∀ j : ℕ, ContDiff ℝ j ω) → Function.support ω ⊆ Set.Icc (1/2 : ℝ) (5/2) →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ),
          0 < R → 0 < m → 1 ≤ H → 1/2 ≤ J → (s = 1 ∨ s = -1) →
          let C : ℝ := H * Real.sqrt R
          let g : ℝ := Nat.gcd R m
          let M : ℝ := (m : ℝ)*J
          let T : ℝ := C / (Real.sqrt (max (m : ℝ) ((R : ℝ)^2/g))*Real.sqrt (max J (R : ℝ)))
          let A : ℝ := Real.sqrt (∑ j ∈ Jd J, ‖γ j‖^2)
          ‖∑ j ∈ Jd J, γ j *
            ∑ i ∈ Finset.range ⌈(5/2 : ℝ)*H⌉₊,
              if (i+1).Coprime R then
                ω ((i+1 : ℕ)/H) * phase (τ*((i+1 : ℕ)/H)) *
                  S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1))*(j : ZMod (i+1))*(R : ZMod (i+1))⁻¹)
              else 0‖ ≤
            K*(1+|τ|)^(7 : ℕ)*((R : ℝ)*m*J*C)^ε*(1+T)^(1/2 : ℝ) *
              (C^2*A/(C+Real.sqrt M))*Real.sqrt (1+M/C^2+Real.sqrt (g*m)/(R : ℝ)) *
                Real.sqrt (1+M/C^2+J/(R : ℝ))) := by
  intro S Jd phase ω hω hsupp ε hε
  obtain ⟨K, hK, h⟩ := BlueMod.target_half_full ω ⟨hω, hsupp⟩ ε hε
  refine ⟨K, hK, ?_⟩
  intro R m H J τ s γ hR hm hH hJ hs
  intro C g M T A
  have key := h R m H J τ s γ ⟨hR, hm, hH, hJ, hs⟩ trivial
  unfold BlueMod.LHS at key
  refine le_of_le_of_eq key ?_
  simp only [BlueMod.shape, mul_assoc]
  rfl
end

