import Conjectures.Goldbach.KcOmegaNestedSieveBound.Assembly

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.KcOmegaNestedSieveBound : (by
  classical
  exact
    ∀ (j K : ℕ) (η δ0 C0 : ℝ) (b : ℤ) (σ : ℤ), 7 ≤ K → 1 ≤ j → 0 < η → η ≤ 1/2 → 0 < δ0 → δ0 ≤ 1/4 → 1 ≤ C0 → b ≠ 0 → (σ = 1 ∨ σ = -1) →
      ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        (Int.natAbs b : ℝ) ≤ x →
        ∀ (W Wp : ℕ → Finset ℕ) (ϑ : ℕ → ℝ),
          (∀ k ∈ Finset.Icc 7 K, W k ⊆ Wp k) →
          (∀ k ∈ Finset.Icc 7 (K-1), W k ⊆ W (k+1)) →
          (∀ k ∈ Finset.Icc 7 (K-1), Wp k ⊆ Wp (k+1)) →
          (∀ k ∈ Finset.Icc 7 K, ∀ p ∈ Wp k, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          (∀ k ∈ Finset.Icc 7 K, |∑ p ∈ W k, 1/(p:ℝ) - ϑ k * L2| ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, (∑ p ∈ (Wp k).filter (fun p => p ∉ W k), 1/(p:ℝ)) ≤ C0 * Real.log L2) →
          (∀ k ∈ Finset.Icc 7 K, 0 ≤ ϑ k) → (∀ k ∈ Finset.Icc 7 (K-1), ϑ k ≤ ϑ (k+1)) → ϑ K ≤ 1/2 →
          let varpi : ℕ := if Even b then 0 else 1
          let r : ℕ := j - 1
          let r' : ℕ := r - varpi
          varpi ≤ r →
          let Δ : ℕ → ℝ := fun k => if k = 7 then ϑ 7 else ϑ k - ϑ (k-1)
          let beta : ℝ := ∑ n ∈ Fintype.piFinset (fun _ : Finset.Icc 7 K => Finset.range (r'+1)), if (∃ k : Finset.Icc 7 K, (k:ℕ) ≤ ∑ i : Finset.Icc 7 K, if (i:ℕ) ≤ (k:ℕ) then n i else 0) then (Nat.factorial r' : ℝ) / ((∏ i : Finset.Icc 7 K, (Nat.factorial (n i) : ℝ)) * (Nat.factorial (r' - ∑ i : Finset.Icc 7 K, n i) : ℝ)) * (∏ i : Finset.Icc 7 K, (Δ (i:ℕ))^(n i)) * (1 - ϑ K)^(r' - ∑ i : Finset.Icc 7 K, n i) else 0
          let inG : ℕ → Prop := fun d => Squarefree d ∧ (∃ k ∈ Finset.Icc 7 K, (d.primeFactors.filter (fun p => p ∈ W k)).card ≥ k) ∧ (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp K → p' ∈ Wp K → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ))
          let C2 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
          let Sstar : ℝ := 2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          ∀ X1 : ℝ, η * x ≤ X1 → X1 ≤ 3 * x →
            let H : ℝ := (1 / (2:ℝ)^varpi) * Sstar * X1 * L2^r' / ((Nat.factorial r' : ℝ) * L^2)
            (∑ d ∈ Finset.range (Nat.floor X1 + 1), ∑ q ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d ∧ Nat.Prime q ∧ (∀ p ∈ d.primeFactors, p ≤ q) ∧ (d:ℝ) * (q:ℝ) ≤ X1 ∧ ArithmeticFunction.cardFactors d = r ∧ ¬ inG d ∧ Nat.Prime (Int.toNat (b + σ * (d:ℤ) * (q:ℤ))) then (1:ℝ) else 0) ≤ (4 * (1 - beta) + ε) * H) := by
  classical
  intro j K eta delta C b sigma hK hj heta heta' hdelta hdelta' hC hb hsigma eps heps
  obtain ⟨x₀, hx₀⟩ :=
    KcNestedSieve.nested_bound b sigma (j - 1) K eta C eps hb hsigma hK heta heta' hC heps
  refine ⟨x₀, ?_⟩
  intro x hx
  dsimp only
  intro hbx W Wp v hsub hmono hmonop hpr hmass hdiff hnonneg hmonov hlast hr Y hY hY'
  have hWindow : KcNestedSieve.WindowHyp b K x C W Wp v :=
    ⟨hsub, hmono, hmonop, hpr, hmass, hdiff, hnonneg, hmonov, hlast⟩
  let m := j - 1 - KcNestedSieve.evenShiftFactor b
  calc
    _ = KcNestedSieve.nestedCount (j - 1) K b sigma Y W Wp := by
      unfold KcNestedSieve.nestedCount
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
      exact ite_cond_congr (by rfl)
    _ ≤ (4 * (1 - KcNestedSieve.beta m K v) + eps) * KcNestedSieve.massScale b m x Y :=
      hx₀ x hx hbx W Wp v hWindow hr Y hY hY'
    _ = _ := by
      refine congrArg₂ (fun β H : ℝ => (4 * (1 - β) + eps) * H) ?_ ?_
      · unfold KcNestedSieve.beta KcNestedSieve.boxes
        refine Finset.sum_congr rfl fun n _ => ?_
        apply ite_congr <;> intros <;> rfl
      · rfl
