import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorInterface

/- Adapted from the corresponding KcTargetThm26BilinearV2 module at
ab23f51302aa74b43b4d5486768e6b49b2c6d06f. The first good-state cutoff is
the strengthened one in Karalis and Cleveland §17.1. -/

namespace KcThm26
open Finset Complex
def SharpMinBadStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C E : ℝ, 0 < C → 0 < E →
      ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
      ∀ B₀ : ℝ, 2 ≤ B₀ → 50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let z := Real.exp (L ^ ζ)
        let J := ⌊L ^ ι⌋₊
        let P := markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ x₁ x₂ y₁ y₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 2 * M₁ →
          M₂ ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * M₂ →
          x₂ * y₂ < N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
          let A_Y := AY N k lam Y
          let I_M := (Finset.Ioc x₁ x₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N)
          let I_N := Finset.Ioc y₁ y₂
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (N : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M₁) (16 * D * Y * M₁) ×ˢ Finset.Icc M₂ (2 * M₂)
          let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
            (N : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ)) = 1
          let S_fiber := fun (g : ℕ) =>
            (B_D.filter (inFiber g)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
          let r_fib := fun (g : ℕ) (v : ℕ × ℕ) =>
            (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (N : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
                (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
            let d := Nat.gcd u.2 u'.2
            let b := u.2 / d
            let a := u'.2 / d
            let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
            if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
              (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                H_min (detv / (d : ℤ)) a b
            else 0
          let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
            if goodState u.2 (r_fib g u.1) ∧ goodState u'.2 (r_fib g u'.1) then K_T u u' else 0
          let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
            if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then α (u.1.1 / u.2) * β u.1.2 else 0
          let pairT : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
          let pairA : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
          ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E
end KcThm26
