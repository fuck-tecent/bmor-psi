import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.CompleteNarrowStrip

theorem Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J K : ℕ), 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → let H : ℕ := 2 ^ k; let scale : ℝ := (H : ℝ) / Real.log (H : ℝ); let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊; let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊; let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊; let zm : ℕ := ⌈(H : ℝ) ^ (1 / 3 - 1 / 500 : ℝ)⌉₊; let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊; let rough := fun m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p; let band := fun a b m : ℕ => m.primeFactors.filter (fun q => a ≤ q ∧ q < b); let ind := fun P : Prop => @ite ℝ P (Classical.propDecidable P) 1 0; let divSum := fun (f : ℕ → ℝ) (n : ℕ) => n.divisors.sum f; let rawW := fun m : ℕ => divSum (lower k) m - (1 / 2 : ℝ) * (band z₀ zm m).sum (fun q => divSum (upper₁ k q) (m / q)) - (1 / 2 : ℝ) * (band zm z₁ m).sum (fun q => divSum (upper₂ k q) (m / q)); let weight := fun m : ℕ => @ite ℝ (Odd m) (Classical.propDecidable (Odd m)) (rawW m) 0; let coeff := fun r : ℕ => lower k r - (1 / 2 : ℝ) * (band z₀ zm r).sum (fun q => upper₁ k q (r / q)) - (1 / 2 : ℝ) * (band zm z₁ r).sum (fun q => upper₂ k q (r / q)); let progErr := fun r : ℕ => ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ); let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => coeff r * progErr r); ((∀ d : ℕ, ¬ (Odd d ∧ d ≤ D) → lower k d = 0) ∧ (∀ q d : ℕ, ¬ (Odd d ∧ d ≤ D / q) → upper₁ k q d = 0) ∧ (∀ q d : ℕ, ¬ (Odd d ∧ d ≤ T / q) → upper₂ k q d = 0) ∧ (∀ m : ℕ, Odd m → divSum (lower k) m ≤ ind (rough m)) ∧ (∀ m : ℕ, Odd m → ∀ q ∈ band z₀ zm m, ind (rough (m / q)) ≤ divSum (upper₁ k q) (m / q)) ∧ (∀ m : ℕ, Odd m → ∀ q ∈ band zm z₁ m, ind (rough (m / q)) ≤ divSum (upper₂ k q) (m / q))) ∧ ((∀ r : ℕ, T < r → r ≤ D → Odd r → |coeff r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧ (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 → ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ), Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧ (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧ (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧ (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧ ∀ r : ℕ, T < r → r ≤ D → Odd r → coeff r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) ∧ 198 / 100 * scale + highErr ≤ (Finset.Ico 1 H).sum (fun n => ArithmeticFunction.vonMangoldt n * weight (H - n))) := by
  intro hGRH
  obtain ⟨lower, upper₁, upper₂, J, K, hK, h⟩ := Dyadic2k.RI.narrowStripFrozen hGRH
  refine ⟨lower, upper₁, upper₂, J, K, hK, ?_⟩
  intro k hk
  obtain ⟨⟨hSupport, hPointwise⟩, hBilinear, hMass⟩ := h k hk
  obtain ⟨hLower, hUpper₁, hUpper₂⟩ := hSupport
  obtain ⟨hPointLower, hPointUpper₁, hPointUpper₂⟩ := hPointwise
  have hIte (P : Prop) (d e : Decidable P) : @ite ℝ P d = @ite ℝ P e := by
    rw [Subsingleton.elim d e]
  dsimp only
  refine ⟨⟨hLower, hUpper₁, hUpper₂, ?_, ?_, ?_⟩, hBilinear, ?_⟩
  · intro m hm
    have h := hPointLower m hm
    simp only [Dyadic2k.RI.roughIndicator, Dyadic2k.RI.divisorSum, Dyadic2k.RI.cutoffLo] at h
    convert h using 1 <;> congr! 4
    exact hIte _ _ _
  · intro m hm q hq
    have h := hPointUpper₁ m hm q hq
    simp only [Dyadic2k.RI.roughIndicator, Dyadic2k.RI.divisorSum, Dyadic2k.RI.cutoffLo] at h
    convert h using 1 <;> congr! 4
    exact hIte _ _ _
  · intro m hm q hq
    have h := hPointUpper₂ m hm q hq
    simp only [Dyadic2k.RI.roughIndicator, Dyadic2k.RI.divisorSum, Dyadic2k.RI.cutoffLo] at h
    convert h using 1 <;> congr! 4
    exact hIte _ _ _
  · simp only [Dyadic2k.RI.desiredMass, Dyadic2k.RI.highError, Dyadic2k.RI.highModuli,
    Dyadic2k.RI.progressionError, Dyadic2k.RI.progressionSum, Dyadic2k.RI.divisorSum,
    Dyadic2k.RI.lowLevel, Dyadic2k.RI.sieveLevel, Dyadic2k.RI.cutoffLo,
    Dyadic2k.RI.cutoffMid, Dyadic2k.RI.cutoffHi] at hMass
    convert hMass using 1
    · congr! 6
    · apply Finset.sum_congr rfl
      intro n _
      by_cases hn : Odd ((2 ^ k : ℕ) - n)
      · simp only [ite_eq_left hn]
        congr! 8
      · simp only [ite_eq_right hn]
