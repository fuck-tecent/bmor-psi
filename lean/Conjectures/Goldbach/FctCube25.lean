import Conjectures.Goldbach.FctCube25.Combine
import Conjectures.Goldbach.FctCube25.PLocal

/-!
# The signature (2,3,25)

The three orientations reduce to the single signed equation a² + b³ = c²⁵.
We prove nonexistence for pairwise coprime bases of absolute value above one.

The classification in M. Jaswal, New exponents for the generalized Fermat
equation, Theorem C, motivates the target. This proof uses a different route.
It uses the rational map P in Kika Zen-U Hotta, Beal's conjecture, Pillai's
equation and the strong Fermat–Catalan conjecture, sections 8 and 13,
https://hexagonmath.org/pdf/2612.02415v1 . We specialize the cyclic spectral
inequality to two size regimes and derive a height bound of 2^734.
An Edwards reduction then gives 33 short integral forms. Eight modular
filters and exact integer comparisons check the full remaining box.

The spectral inequality and supporting results are those of OpenAI/math,
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean ,
through the verified Oai14Beal port. Adapted portions retain their Apache-2.0
notices. See also N. Freitas and M. Stoll, https://arxiv.org/abs/2506.10667 ,
for the fifth-power condition on Edwards forms.
-/

theorem CubeTwentyFive.impossible {x y z : ℕ} (h : CubeTwentyFive.Input x y z) : False :=
  CubeTwentyFive.complete (fun _ _ _ k => CubeTwentyFive.Price.local_pair k) h

theorem Conjectures.Goldbach.FctCube25 : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 25) := by
  dsimp only
  intro x y z hx hy hz hxy hxz hyz e
  exact (CubeTwentyFive.impossible (x := x) (y := y) (z := z)
    ⟨hx, hy, hz, hxy, hxz, hyz, e⟩).elim
