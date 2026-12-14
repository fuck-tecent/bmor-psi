import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BAActual
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCValue

open Filter Finset
open scoped Classical Topology
namespace Debit

noncomputable def count (x n k : ℕ) (H : ℝ → Prop) :=
  (((n.primeFactors.powersetCard k).filter
    (fun A : Finset ℕ => H (∑ l ∈ A, t x l))).card : ℝ)

noncomputable def W' (x n : ℕ) :=
  1 - count x n 1 (fun v => v ≤ β) +
    count x n 2 (fun v => ρ < v ∧ v ≤ β) - count x n 3 (fun v => v ≤ β)

lemma W_eq (x n : ℕ) : W' x n = W x n := by
  unfold W' W count singles pairs triples
  congr 4
  ext
  simp

theorem conditional (h : MarkerConst.Goal) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, miss x →
      score x ≤ -1060188/(10:ℝ)^9 + 36/(10:ℝ)^5 + ε := by
  have hl : 860192/(10:ℝ)^9 - ε/2 < MarkerConst.total := by
    unfold MarkerConst.Goal at h
    linarith
  filter_upwards [debit (half_pos he),Marker.model_constant.eventually (lt_mem_nhds hl)]
    with x hu hl' hm
  have hd := hu hm
  unfold K at hd
  linarith only [hl',hd]

end Debit

open Debit

theorem Debit.original_of_constant (h : MarkerConst.Goal) : (by
  classical
  exact
    let ν : ℝ := 1663/10000
    let ρ := (1-ν)/2
    let β : ℝ := 49999/100000
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let L := Real.log (x : ℝ)
      let t := fun v : ℝ => Real.log v / L
      let N := 2*x
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let I := Finset.Ioc (x/2) x
      let count := fun (n k : ℕ) (H : ℝ → Prop) =>
        (((n.primeFactors.powersetCard k).filter
          (fun A : Finset ℕ => H (∑ l ∈ A, t l))).card : ℝ)
      let W := fun n => 1 - count n 1 (fun v => v ≤ β) +
        count n 2 (fun v => ρ < v ∧ v ≤ β) - count n 3 (fun v => v ≤ β)
      (∀ p ∈ I, p.Prime → ¬ (N-p).Prime) →
      (∑ n ∈ I.filter (fun n => ∀ l : ℕ, l ∈ n.primeFactors → ν ≤ t l), (a n-b n)*W n) /
        ((x : ℝ)/(2*L)) ≤ -1060188/(10 : ℝ)^9 + 36/(10 : ℝ)^5 + ε) := by
  change ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀, miss x →
      (∑ n ∈ rough x, (PrimeSimplex.a x n - Boundary.b x n)*W' x n)/PrimeSimplex.Z x ≤
        -1060188/(10:ℝ)^9 + 36/(10:ℝ)^5 + ε
  simp_rw [W_eq]
  intro ε he
  obtain ⟨X,hX⟩ := eventually_atTop.mp (Debit.conditional h he)
  exact ⟨max 2 X,le_max_left _ _,fun x hx => hX x ((le_max_right _ _).trans hx)⟩
