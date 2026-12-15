import Conjectures.Goldbach.PcErhPrimeMobiusFourier
import Conjectures.Goldbach.PcPointwiseSieveP4
import Conjectures.Goldbach.PcSingleStepSpectralGap
import Conjectures.Goldbach.PcUniformShiftMoments
import Conjectures.Goldbach.PcSphericalMobiusParity.Average
import Mathlib

theorem Conjectures.Goldbach.PcSphericalMobiusParity : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e_fn : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    ∃ δ_star : ℝ, 0 < δ_star ∧ δ_star < 1 ∧
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ c_b c_b' C_b : ℝ, ∃ h₀ : ℕ, 0 < c_b ∧ 0 < c_b' ∧ 0 < C_b ∧ 2 ≤ h₀ ∧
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
          (∀ F G : ℕ → ℝ,
            (∀ x < X, |F x| ≤ 1 ∧ |G x| ≤ 1) →
            (∀ j ∈ Finset.range X,
              ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, (F x : ℂ) * e_fn ((j : ℝ) * (x : ℝ) / (X : ℝ))‖ ≤
                (X : ℝ) ^ (-(243 / 1000 : ℝ))) →
            (((sphere.card : ℝ)⁻¹) * ∑ r ∈ sphere,
              let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
              let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
              let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
              let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
              let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
              let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
              let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
              let D : ℝ := (box.card : ℝ)
              let B_op : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun U V =>
                D⁻¹ * ∑ x ∈ box, U (val x) * (let yZ := N + eps * (val x : ℤ); if 0 ≤ yZ then V yZ.natAbs else 0)
              B_op F G ^ 2 + B_op P F ^ 2 + B_op F P ^ 2) ≤ C_b * Real.exp (-c_b * (s : ℝ))) ∧
          ((∀ r ∈ sphere,
              let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
              let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
              let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
              let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
              let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
              N ≠ 0 → Even N ∧ 0 < ((Finset.Icc (I_lo j₀) (I_hi j₀)).filter
                (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card) →
            ∀ α : ℤ, (α = 1 ∨ α = -1) →
              (((sphere.card : ℝ)⁻¹) * ∑ r ∈ sphere,
                let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
                let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
                let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
                let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
                let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
                if N = 0 then 0 else
                  let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
                  let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
                  let D : ℝ := (box.card : ℝ)
                  let m₀ : ℕ := (Finset.Icc (I_lo j₀) (I_hi j₀)).card
                  let ρ : ℝ := (((Finset.Icc (I_lo j₀) (I_hi j₀)).filter
                    (fun u => Nat.Coprime u b ∧ Int.gcd (N + eps * (u : ℤ)) (b : ℤ) = 1)).card : ℝ) / (m₀ : ℝ)
                  let C_sf : ℝ := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) *
                    ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ N then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1)
                  let V_α : ℝ := D⁻¹ * ∑ x ∈ box.filter (fun x =>
                    let yZ := N + eps * (val x : ℤ)
                    0 < yZ ∧ Nat.Coprime yZ.natAbs b ∧ (ArithmeticFunction.moebius yZ.natAbs : ℤ) = α),
                    P (val x)
                  (V_α - C_sf / 2) ^ 2) ≤ C_b * (Real.exp (-c_b * (s : ℝ)) + Real.exp (-c_b' * Real.sqrt L)))) := by
  classical
  intro grh e_fn P
  refine ⟨1/100000,by norm_num,by norm_num,?_⟩
  intro b d K hb
  obtain ⟨E,c,H,hE,hc,hH,hr⟩ := SpherePC.ready grh hb
  obtain ⟨T,hf⟩ := SpherePC.mu_flat grh b (PCDist.base_large hb)
  obtain ⟨c',C,U,hc',_,hsq⟩ := SpherePC.square_estimate grh hb
  refine ⟨c,c',3*E+C^2,max H (max T U),hc,hc',by positivity,by omega,?_⟩
  intro h t J σ l o e hh hp hJ hσ ho hl he _ ht s hs hk j₀ sphere X L
  obtain ⟨htwo,v,hv,heq⟩ := SpherePC.recenter ho ht hk
  have ht' : 2*s ≤ J.card := htwo
  obtain ⟨h₁,h₂,h₃⟩ := SpherePC.probability hs ht'
  let a : SpherePC.Cfg h := ⟨b,d,K,J,l,v,(s:ℝ)/J.card,hb,hl,hv,h₁,h₂⟩
  have hgood : SpherePC.GoodRadius a s := ⟨SpherePC.dense hJ,hs,show s ≤ J.card by omega,h₃⟩
  have hready : SpherePC.Ready a.b a.d h E c := hr h (by omega)
  have hsph : sphere = SpherePC.shell a.K a.J a.o s := heq
  rw [hsph]
  constructor
  · intro F G hfg hF
    have hflat : SpherePC.Flat (a.b^h) F := ⟨fun x hx => (hfg x hx).1,hF⟩
    exact (SpherePC.correlation hready hgood hσ he hflat (G := G)
      (fun x hx => (hfg x hx).2)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C)) (Real.exp_pos _).le)
  · intro hg α ha
    exact SpherePC.parity_average hready hgood hσ he hp (hf h (by omega)) hE hc'
      hsq (by omega) hg ha
