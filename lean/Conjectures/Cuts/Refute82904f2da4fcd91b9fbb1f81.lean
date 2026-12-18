import Mathlib
import Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81.Bands

theorem Conjectures.Cuts.Refute82904f2da4fcd91b9fbb1f81 : ¬ (open scoped Classical in
∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let E := G.filter fun x => N < (n x).minFac^7 ∧ ¬(n x).Prime
let fc := fun (A : Finset ℕ) (k : ℕ) =>
 (∑ x ∈ A, Complex.exp (-2*Real.pi*Complex.I*k*x/H))/(A.card:ℂ)
let J := G.filter fun k => k ≠ 0 ∧ ‖fc D k‖ ≤ (9:ℝ)/10
0 < E.card ∧
 (∑ k ∈ J, (‖fc D k‖^2 - 1/(M:ℝ))*‖fc E k‖^2) ≤ 147/2500-c) := by
  classical
  intro h
  apply RefuteLa5.la5_false
  rcases h with ⟨c, hc, m₀, hm₀, hM⟩
  refine ⟨c, hc, m₀, hm₀, fun M hMm => ?_⟩
  obtain ⟨h1, h2⟩ := hM M hMm
  have hEeq : (RefuteLa5.G M).filter (fun x => RefuteLa5.Nval M < (RefuteLa5.nval M x).minFac ^ 7 ∧
      ¬ (RefuteLa5.nval M x).Prime) = RefuteLa5.Eset M := by
    ext x; simp [RefuteLa5.Eset]
  have hJeq : (RefuteLa5.G M).filter (fun k => k ≠ 0 ∧ ‖RefuteLa5.fc (RefuteLa5.H M) (RefuteLa5.Dset M) k‖ ≤ (9 : ℝ) / 10) =
      RefuteLa5.Jset M := by
    ext k; simp [RefuteLa5.Jset]
  refine ⟨?_, ?_⟩
  · convert h1 using 1
    exact congrArg Finset.card hEeq.symm
  · convert h2 using 1
    exact Finset.sum_congr hJeq.symm fun k _ => by
      congr 2 <;> exact hEeq.symm
