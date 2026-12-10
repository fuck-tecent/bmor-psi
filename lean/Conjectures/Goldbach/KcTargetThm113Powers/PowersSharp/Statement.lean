import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorInterface

/- Adapted from the corresponding KcTargetThm26BilinearV2 module at
ab23f51302aa74b43b4d5486768e6b49b2c6d06f. The first good-state cutoff is
the strengthened one in Karalis and Cleveland §17.1. -/

namespace KcThm26
open Finset Complex
def SharpMinTransferStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ E : ℝ, 0 < E →
      ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
      ∀ B₀ : ℝ, 2 ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let J := ⌊L ^ ι⌋₊
        let R := 2 ^ ⌊(ϱ * Real.log L / Real.log 2)⌋₊
        let P := markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ * M₂ < N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
          let A_Y := AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (N : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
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
          let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun g m =>
            Nat.rec
              (fun u u' => if u = u' then (1 : ℂ) else 0)
              (fun _ prev u u' => ∑ w ∈ S_fiber g, K_A g u w * prev w u')
              m
          let T_R : ℂ :=
            ∑ g ∈ Finset.range N, ∑ v ∈ B_D.filter (inFiber g), (κ_J : ℂ) *
              ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
                  A_pow g (2 * R) (v, c) (v, c')
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) (r_tilde : ℝ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let M_R := fun (s t₀ r_tilde : ℝ) =>
            let W_box :=
              ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
                (fun w =>
                  Int.gcd w.1 w.2 = 1 ∧
                  1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                  s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                  1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                  t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                    ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
            let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1 r_tilde))
            let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
              (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
              (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
              (∀ j : Fin (2 * R),
                let u := γ j.castSucc
                let u' := γ j.succ
                let d := Nat.gcd u.2 u'.2
                (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
                (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
              (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                  (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          let avgM : ℂ :=
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
                (fun s : ℝ =>
                  MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
                    (fun t₀ : ℝ =>
                      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
                        (fun r_tilde : ℝ => M_R s t₀ r_tilde)))
          ‖T_R / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ) - avgM‖ ≤
            C' * L ^ (-(2 * (R : ℝ)) * E)
end KcThm26
