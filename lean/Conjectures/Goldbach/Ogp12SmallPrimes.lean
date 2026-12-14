import Conjectures.Goldbach.Ogp12SmallPrimes.Weights
import Conjectures.Goldbach.Ogp12SmallPrimes.Mertens
import Conjectures.Goldbach.Ogp12SmallPrimes.ClassBound
import Conjectures.Goldbach.Ogp12SmallPrimes.MajorArcs
import Conjectures.Goldbach.Ogp12SmallPrimes.UniformBounds

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

theorem estimate_family {θ E : ℝ} {S : ℕ → Prop} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hE : 0 ≤ E) (hd : Ellipse.DiskFamily S) (J C : ℝ) : Bound θ J C E S := by
  have hξ : 0 ≤ (θ + 1 / 8) / 2 := by linarith
  have hξ' : (θ + 1 / 8) / 2 < 1 / 8 := by linarith
  exact weighted hθ hθ' hE (endpoint hξ hξ'
    ⟨Ellipse.typeI_estimate hξ hξ' (by positivity), Ellipse.typeII_estimate hξ hξ' hd _⟩) J C

end Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Conjectures.Goldbach.Ogp12SmallPrimes_aux

theorem Conjectures.Goldbach.Ogp12SmallPrimes : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∀ E : ℝ, 0 ≤ E → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E →
    let a : ℕ := 1
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
      let w := (a : ℝ)*u^2+b*v^2
      if 3 ≤ w ∧ w ≤ y then 1/(Real.log u * Real.log w) else 0)/2
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => (((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (F z.1 z.2.natAbs))).card : ℝ)/2
    let Q := Finset.Icc 1 ⌊X^θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J) / Real.sqrt b) := by
  intro θ J C _ _ hθ hθ' E hE
  have hd := Uniform.disks_of_angular (Uniform.angular_of_inverse Uniform.inverse_family)
  obtain ⟨K, X₀, hk, he⟩ := estimate_family hθ hθ' hE hd J C
  exact ⟨K, X₀, hk, fun X hx b hb hbx => he X hx b hb hbx trivial⟩
