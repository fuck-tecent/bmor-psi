import Mathlib
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility
import Conjectures.Erdos.SmoothTriplesDilatedPatternPrefixCancellation
import Conjectures.Erdos.SmoothTriplesFiveBlockPatternSoundness
import Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer
import Conjectures.Erdos.SmoothTriplesWeightedPrefixContraction
import Conjectures.Erdos.SmoothTriplesResiduePairsStrictTripleBound.Bound


theorem Conjectures.Erdos.SmoothTriplesResiduePairsStrictTripleBound : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    (∀ W J₀ J₁ J₂ : ℤ, 0 < W →
      let m : ℤ := 1000000000
      let l : ℤ := 306852819
      let u : ℤ := 306852820
      let R : ℤ := m^2 * J₀ + max (l * m * J₁) (u * m * J₁) +
        max (l^2 * J₂) (u^2 * J₂)
      10000000 * R < 690171 * 144 * W * m^2 →
        ((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / (144 * (W : ℝ)) < 690171 / 10000000) ∧
    ((∀ r h : ℕ, r < 12 → h ≤ 10 →
      Filter.Tendsto (fun X : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          if n % 12 = r then x X n * x X (n + h) else 0 : ℤ) : ℝ) / X)
        Filter.atTop (nhds ((if h = 0 then s else s^2) / 12))) →
      ∀ᶠ X : ℝ in Filter.atTop, Q X < 690171 / 10000000)) := by
  classical
  intro s S x Q
  have cost := StrictTriple.first
  refine ⟨cost, ?_⟩
  intro pair
  obtain ⟨C,A,T,U,V,valid,bound⟩ :=
    Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility
  let W : ℤ := 10000000000
  let B : ℤ := 100000000000
  let J : Finset ℕ := {1, 2, 3, 4, 6}
  let J₀ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, C a r)
  let J₁ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, A a r 0)
  let J₂ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) *
    (∑ r ∈ Finset.range 12, ∑ i ∈ Finset.Icc 1 10, A a r i)
  let z := ((J₀:ℝ) + (J₁:ℝ)*s + (J₂:ℝ)*s^2)/(144*(W:ℝ))
  have pw : 0 < W := by decide
  have pb : 0 ≤ B := by decide
  have hz : z < 690171 / 10000000 := cost W J₀ J₁ J₂ pw bound
  have tr := Conjectures.Erdos.SmoothTriplesResiduePrefixAndTripleTransfer pair
  have main := (Conjectures.Erdos.SmoothTriplesWeightedPrefixContraction W U pw valid.1).2
    B C A pb tr
  have res : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop, Q X ≤ z + ε := by
    apply main
    filter_upwards [Filter.eventually_ge_atTop (9:ℝ)] with X hx
    have bits (i : ℕ) : x X i = 0 ∨ x X i = 1 := by
      dsimp [x]
      split <;> simp
    exact Conjectures.Erdos.SmoothTriplesFiveBlockPatternSoundness W B C A T U V pw pb
      valid X (by linarith) (x X) bits
      (Conjectures.Erdos.SmoothTriplesDilatedPatternPrefixCancellation.1 X hx)
  filter_upwards [res ((690171/10000000-z)/2) (by linarith)] with X hX
  linarith
