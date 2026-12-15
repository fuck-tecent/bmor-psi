import Conjectures.Goldbach.PcSphericalMeanSquare.Conclusion
import Mathlib

theorem Conjectures.Goldbach.PcSphericalMeanSquare : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    ∃ δ_star : ℝ, 0 < δ_star ∧ δ_star < 1 ∧
    (∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ a_b c_b c_b' C_b : ℝ, ∃ h₀ : ℕ, 0 < a_b ∧ 0 < c_b ∧ 0 < c_b' ∧ 0 < C_b ∧ 2 ≤ h₀ ∧
        ∀ (h t : ℕ) (J : Finset (Fin h)) (σ : Fin h → ℤ) (ℓ r₀ : Fin h → ℕ) (eps : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (1 - δ_star) * (h : ℝ) ≤ (J.card : ℝ) →
          (∀ j : Fin h, σ j = 1 ∨ σ j = -1) → (∀ j : Fin h, r₀ j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          (eps = -1 ∨ eps = 1) → 1 ≤ t → t ≤ J.card →
          let s : ℕ := if K = 1 then min t (J.card - t) else t
          1 ≤ s → (K ≠ 1 → t ≤ J.card / 2) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let sphere := (Fintype.piFinset (fun _ : Fin h => Finset.range (K + 1))).filter
            (fun r => (∀ j : Fin h, j ∉ J → r j = r₀ j) ∧ (J.filter (fun j => r j ≠ r₀ j)).card = t)
          let X : ℕ := b ^ h
          let L : ℝ := Real.log (X : ℝ)
          let N_of : (Fin h → ℕ) → ℤ := fun r =>
            let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
            if eps = -1 then (X : ℤ) - 1 + T else -T
          let box_of : (Fin h → ℕ) → Finset (Fin h → ℕ) := fun r =>
            let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
            Fintype.piFinset (fun j : Fin h =>
              Finset.Icc (Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))) (Int.toNat (min ((b : ℤ) - 1) (a_dig j))))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let sing_of : (Fin h → ℕ) → ℝ := fun r =>
            let a_unit : ℤ := (b : ℤ) - 1 + σ j₀ * ((dstep * (ℓ j₀ + r j₀) : ℕ) : ℤ)
            let I₀ := Finset.Icc (Int.toNat (max 0 (a_unit - (b : ℤ) + 1))) (Int.toNat (min ((b : ℤ) - 1) a_unit))
            let N := N_of r
            let ρ : ℝ := ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) / (I₀.card : ℝ)
            if N ≠ 0 ∧ Even N ∧ 0 < ρ then
              ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 *
                ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b then
                  1 + ((if (p : ℤ) ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2 else 1) else 0
          let R_of : (Fin h → ℕ) → ℝ := fun r =>
            (((box_of r).filter (fun x => Nat.Prime (val x) ∧
              let yZ := N_of r + eps * (val x : ℤ); 2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card : ℝ)
          let W_of : (Fin h → ℕ) → ℝ := fun r =>
            ((box_of r).card : ℝ)⁻¹ * ∑ x ∈ box_of r, P (val x) *
              (let yZ := N_of r + eps * (val x : ℤ); if 0 ≤ yZ then P yZ.natAbs else 0)
          let J_of : (Fin h → ℕ) → ℝ := fun r =>
            ((box_of r).card : ℝ)⁻¹ * ∑ x ∈ (box_of r).filter (fun x => 2 ≤ val x ∧ 2 ≤ N_of r + eps * (val x : ℤ)),
              L ^ 2 / (Real.log (val x : ℝ) * Real.log ((N_of r + eps * (val x : ℤ) : ℤ) : ℝ))
          (∀ r ∈ sphere, N_of r ≠ 0 → 0 < sing_of r) →
          ((((sphere.card : ℝ)⁻¹) * ∑ r ∈ sphere,
            if N_of r = 0 then 0 else (W_of r - sing_of r) ^ 2 +
              (L ^ 2 * R_of r / ((box_of r).card : ℝ) - sing_of r * J_of r) ^ 2) ≤
            C_b * (Real.exp (-c_b * (s : ℝ)) + Real.exp (-c_b' * Real.sqrt L))) ∧
          (((sphere.filter (fun r => N_of r = 0 ∨ R_of r < a_b * sing_of r * ((box_of r).card : ℝ) / L ^ 2)).card : ℝ) /
            (sphere.card : ℝ) ≤ C_b * Real.exp (-c_b * (s : ℝ)))) ∧
    (∃ a₀ c₀ C₀ : ℝ, 0 < a₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (b K : ℕ), 4001 ≤ b → Nat.Prime b → b / 100 ≤ K → K ≤ b / 50 →
        ∃ h₀ : ℕ, 2 ≤ h₀ ∧ ∀ (h t : ℕ) (J : Finset (Fin h)) (σ : Fin h → ℤ) (ℓ r₀ : Fin h → ℕ) (eps : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (1 - δ_star) * (h : ℝ) ≤ (J.card : ℝ) →
          (∀ j : Fin h, σ j = 1 ∨ σ j = -1) → (∀ j : Fin h, r₀ j ≤ K) → (∀ j : Fin h, ℓ j + K ≤ b / 50) →
          (eps = -1 ∨ eps = 1) → 1 ≤ t → t ≤ J.card / 2 →
          let j₀ : Fin h := ⟨0, hpos⟩
          let sphere := (Fintype.piFinset (fun _ : Fin h => Finset.range (K + 1))).filter
            (fun r => (∀ j : Fin h, j ∉ J → r j = r₀ j) ∧ (J.filter (fun j => r j ≠ r₀ j)).card = t)
          let X : ℕ := b ^ h
          let L : ℝ := Real.log (X : ℝ)
          let N_of : (Fin h → ℕ) → ℤ := fun r =>
            let T : ℤ := ∑ j : Fin h, σ j * ((2 * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
            if eps = -1 then (X : ℤ) - 1 + T else -T
          let box_of : (Fin h → ℕ) → Finset (Fin h → ℕ) := fun r =>
            let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((2 * (ℓ j + r j) : ℕ) : ℤ)
            Fintype.piFinset (fun j : Fin h =>
              Finset.Icc (Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))) (Int.toNat (min ((b : ℤ) - 1) (a_dig j))))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let sing_of : (Fin h → ℕ) → ℝ := fun r =>
            let a_unit : ℤ := (b : ℤ) - 1 + σ j₀ * ((2 * (ℓ j₀ + r j₀) : ℕ) : ℤ)
            let I₀ := Finset.Icc (Int.toNat (max 0 (a_unit - (b : ℤ) + 1))) (Int.toNat (min ((b : ℤ) - 1) a_unit))
            let N := N_of r
            let ρ : ℝ := ((I₀.filter (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) / (I₀.card : ℝ)
            if N ≠ 0 ∧ Even N ∧ 0 < ρ then
              ρ * ((b : ℝ) / (Nat.totient b : ℝ)) ^ 2 *
                ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b then
                  1 + ((if (p : ℤ) ∣ N then (p : ℝ) else 0) - 1) / ((p : ℝ) - 1) ^ 2 else 1) else 0
          let R_of : (Fin h → ℕ) → ℝ := fun r =>
            (((box_of r).filter (fun x => Nat.Prime (val x) ∧
              let yZ := N_of r + eps * (val x : ℤ); 2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card : ℝ)
          (∀ r ∈ sphere, N_of r ≠ 0 → 0 < sing_of r) →
          ((sphere.filter (fun r => N_of r = 0 ∨ R_of r < a₀ * sing_of r * ((box_of r).card : ℝ) / L ^ 2)).card : ℝ) /
            (sphere.card : ℝ) ≤ C₀ * Real.exp (-c₀ * (t : ℝ)))) := by
  intro grh P
  obtain ⟨t,ht⟩ := SphMS.SpherePC.inputs grh
  exact ⟨SphMS.SpherePC.delta,by norm_num [SphMS.SpherePC.delta],
    by norm_num [SphMS.SpherePC.delta],SphMS.SpherePC.fixed_family t ht,
    SphMS.SpherePC.prime_family t ht⟩
