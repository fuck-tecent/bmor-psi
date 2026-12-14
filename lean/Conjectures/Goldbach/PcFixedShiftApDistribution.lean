import Conjectures.Goldbach.PcFixedShiftApDistribution.Regimes
import Conjectures.Goldbach.PcErhPrimeMobiusFourier
import Conjectures.Goldbach.PcSingleStepFourierMoments
import Mathlib

theorem Conjectures.Goldbach.PcFixedShiftApDistribution : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ C_b c_b : ℝ, ∃ h₀ : ℕ, 0 < C_b ∧ 0 < c_b ∧ 2 ≤ h₀ ∧
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (u₀ : ℕ) (a : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          I_lo j₀ ≤ u₀ → u₀ ≤ I_hi j₀ → Nat.Coprime u₀ b →
          let box_u := Fintype.piFinset (fun j : Fin h =>
            if j = j₀ then {u₀} else Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let X : ℕ := b ^ h
          let D_u : ℕ := box_u.card
          ∑ d ∈ (Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((33 / 125 : ℝ))))).filter
              (fun d => Nat.Coprime d (a.natAbs * b)),
            |∑ x ∈ box_u.filter (fun x => (d : ℤ) ∣ ((val x : ℤ) - a)), P (val x) -
              ((b : ℝ) / (Nat.totient b : ℝ)) * ((D_u : ℝ) / (Nat.totient d : ℝ))| ≤
            C_b * (D_u : ℝ) * Real.exp (-c_b * Real.sqrt (Real.log (X : ℝ)))) := by
  classical
  intro grh P b dstep K hb
  have hcase : PCDist.Cases b dstep K := hb
  obtain ⟨C,c,h₀,hC,hc,hh₀,h⟩ := PCDist.uniform grh (PCDist.base_large hcase)
  refine ⟨C,c,h₀,hC,hc,hh₀,?_⟩
  intro N σ ℓ r u a hh hp hs hr hl
  cases N with
  | zero => omega
  | succ H =>
    intro j₀ digit lo hi _ hu hcop B val X D
    have hdata (i : Fin (H+1)) :
        hi i < b ∧ PCDist.Allowed b (Finset.Icc (lo i) (hi i)).card :=
      PCDist.bounds (hs i) hcase (hr i) (hl i)
    exact h H lo hi u a hh (fun i => (hdata i).1) hu hcop (fun i => (hdata i).2)
