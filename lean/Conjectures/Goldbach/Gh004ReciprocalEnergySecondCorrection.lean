import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Limit

theorem Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection : (by
  classical
  exact
    let K := fun i j : ℕ => 1/((Nat.dist i j:ℝ)+1)
    let W := fun (n : ℕ) (w : ℕ → ℝ) =>
      (n:ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K i j*w i*w j
    let L := fun n : ℕ => W n (fun _ => 1/(n:ℝ))
    let E := fun n : ℕ => sInf {e : ℝ | ∃ w : ℕ → ℝ,
      (∀ i < n, 0 ≤ w i) ∧ (∑ i ∈ Finset.range n, w i) = 1 ∧ e = W n w}
    let Z := ∑' m : ℕ, 1/(((m:ℝ)+1)^3)
    Filter.Tendsto
      (fun n : ℕ => (L n)^2 * (L n-E n) - L n*(4-Real.pi^2/3))
      Filter.atTop (nhds (16-10*Z))) := by
  have h := GHE.finalLim
  have hv : GHE.V = 4-Real.pi^2/3 := by unfold GHE.V GHE.z; ring
  have ht : GHE.t = ∑' m : ℕ, 1/(((m:ℝ)+1)^3) := by
    unfold GHE.t GHE.u
    simp only [div_pow, one_pow]
  rw [hv,ht] at h
  exact h
