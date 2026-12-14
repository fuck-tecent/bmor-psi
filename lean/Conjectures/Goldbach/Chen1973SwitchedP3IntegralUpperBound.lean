import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Endgame

theorem Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound : (letI := Classical.propDecidable;
∃ (I₃ : ℝ), 0 < I₃ ∧
  (∀ M : ℕ, 1 ≤ M →
    (let h : ℝ := ((1 : ℝ) / 3 - (1 : ℝ) / 10) / (M : ℝ);
     let g : ℝ → ℝ := fun u => Real.log (2 - 3 * u) / (u * (1 - u));
     (h * ∑ j ∈ Finset.Icc 1 M, g ((1 : ℝ) / 10 + (j : ℝ) * h)) ≤ I₃ ∧
     I₃ ≤ (h * ∑ j ∈ Finset.range M, g ((1 : ℝ) / 10 + (j : ℝ) * h)))) ∧
  (∀ (ε : ℝ), 0 < ε →
    ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        (let X : ℝ := 2 * (N : ℝ);
         let z : ℕ := ⌈X ^ ((1 : ℝ) / 10)⌉₊;
         let y : ℕ := ⌈X ^ ((1 : ℝ) / 3)⌉₊;
         let S₃ := ((((Finset.Ico z y).filter Nat.Prime) ×ˢ
           (((Finset.Icc y (2 * N)).filter Nat.Prime) ×ˢ
            ((Finset.Icc y (2 * N)).filter Nat.Prime))).filter
           (fun t : ℕ × (ℕ × ℕ) =>
             let q₁ := t.1; let q₂ := t.2.1; let q₃ := t.2.2;
             q₂ ≤ q₃ ∧ q₁ * q₂ * q₃ + 2 ≤ 2 * N ∧
             Nat.Prime (2 * N - q₁ * q₂ * q₃))).card;
         let S_hl : ℝ := 2 *
           (∏ p ∈ (Finset.Icc 3 (2 * N)).filter Nat.Prime,
             (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
           (∏ p ∈ (Finset.Icc 3 (2 * N)).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ N)),
             (((p : ℝ) - 1) / ((p : ℝ) - 2)));
         (S₃ : ℝ) ≤ (4 * I₃ + ε) * S_hl * X / ((Real.log X) ^ 2)))) := by
  classical
  refine ⟨ChenP3.I3, ChenP3.I3_pos, ?_, ?_⟩
  · intro M hM
    exact ChenP3.I3_bounds M hM
  · intro ε he
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (ChenP3Final.bound ε he)
    refine ⟨max 16 T, le_max_left .., ?_⟩
    intro N hN
    have hb := hT N ((le_max_right ..).trans hN)
    simp only [ChenP3Count.sifted, ChenP3Count.mass, ChenP3Remainder.Z,
      ChenP3Remainder.Y, ChenP3Sieve.series, ChenP3Sieve.twin,
      ChenP3Sieve.correction, Nat.cast_mul, Nat.cast_ofNat] at hb
    dsimp only
    convert! hb using 1 <;> congr! 25
