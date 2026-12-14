import Mathlib

open Filter
open scoped Topology



theorem Conjectures.Goldbach.FixedEvenDangerousBlockSignedInversePhaseSaving : (by
  classical
  exact
    let dy := fun Y : ℝ => (Finset.Icc 1 ⌊2*Y⌋₊).filter (fun j : ℕ => Y < (j : ℝ))
    let signed := fun Y : ℝ => (Finset.Icc (-Int.floor Y) (Int.floor Y)).erase (0 : ℤ)
    let e := fun y : ℝ => Complex.exp (2*(Real.pi : ℂ)*Complex.I*(y : ℂ))
    let inv := fun m n : ℕ => Int.gcdA (m : ℤ) (n : ℤ)
    let S := fun (c : ℕ) (m k : ℤ) =>
      ∑ z ∈ (Finset.range c).filter (fun z => Nat.Coprime z c),
        e (((m*inv z c+k*(z : ℤ) : ℤ) : ℝ)/(c : ℝ))
    ∀ (Ψ₁ Ψ₂ : ℝ → ℝ) (U : ℕ → ℝ),
      ContDiff ℝ ⊤ Ψ₁ → ContDiff ℝ ⊤ Ψ₂ →
      (∀ y : ℝ, (y < 1/2 ∨ 5/2 < y) → Ψ₁ y = 0 ∧ Ψ₂ y = 0) →
      (∀ η : ℝ, 0 < η → ∃ x₁ : ℕ, ∀ x : ℕ, x₁ ≤ x →
        1 ≤ U x ∧ U x ≤ (x : ℝ)^η) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧
      ∀ x : ℕ, x₀ ≤ x →
      let N := 2*x
      let B := (x : ℝ)^(3/20 : ℝ)
      let P := (x : ℝ)^(1/3 : ℝ)
      let T := (x : ℝ)^(21/125 : ℝ)
      let F := 4*(x : ℝ)^(77/60000 : ℝ)
      let H := (x : ℝ)^(83/60000 : ℝ)*U x
      let V₀ := B*F*H*T
      let K₀ := B*T
      let Pm := fun Y : ℝ => (dy Y).filter (fun a => a.Prime ∧ Nat.Coprime a N)
      let Ψhat := fun ω : ℝ => ∫ y : ℝ, (Ψ₂ y : ℂ)*e (-ω*y)
      ∀ (V K : ℝ) (g₀ k₀ : ℤ) (ξ : ℕ → ℤ → ℕ → ℂ),
        1/2 ≤ V → V ≤ 8*V₀ → 1/2 ≤ K → K ≤ K₀*U x →
        g₀.natAbs = 1 → k₀.natAbs = 1 → (∀ b h i, ‖ξ b h i‖ ≤ 1) →
        let v := Real.log V / Real.log (x : ℝ)
        let kL := Real.log K / Real.log (x : ℝ)
        let E := 42/125 + kL + min (3081/20000 : ℝ) v - 2/3 +
          (7/32)*(Real.log (V₀*K₀)/Real.log (x : ℝ)-v-kL)
        (-(1/1000 : ℝ)) ≤ E →
        let A := fun b : ℕ =>
          ∑ s ∈ Pm T, ∑ i ∈ (Pm T).erase s,
          ∑ j ∈ ((Pm T).erase s).erase i,
          ∑ g ∈ signed (2*B), ∑ f ∈ signed F,
          ∑ h ∈ signed H, ∑ l ∈ signed H,
            let n := g*f*(h*(j : ℤ)-l*(i : ℤ))
            if V < ((g₀*n : ℤ) : ℝ) ∧ ((g₀*n : ℤ) : ℝ) ≤ 2*V then
              ξ b h i * star (ξ b l j) *
              ∑ k ∈ (signed (2*K)).filter (fun k =>
                  K < ((k₀*k : ℤ) : ℝ) ∧ ((k₀*k : ℤ) : ℝ) ≤ 2*K),
                e (((k*inv s b : ℤ) : ℝ)/(b : ℝ)) *
                ∑ c ∈ (Finset.Icc 1 ⌊(5/2 : ℝ)*b*s*P⌋₊).filter
                    (fun c => b*s ∣ c ∧ Nat.Coprime (i*j) c),
                  ((P/(c : ℝ)*Ψ₁ ((c : ℝ)/((b : ℝ)*s*P)) : ℝ) : ℂ) *
                  Ψhat ((k : ℝ)*P/(c : ℝ)) * S c ((N : ℤ)*n*inv (i*j) c) k
            else 0
        (∑ b ∈ Pm B, ‖A b‖) ≤ C * (x : ℝ)^(E/2-9/100+ε) * B*P^2*T^3) := by
  classical
  intro dy signed e inv S Ψ₁ Ψ₂ U hd _ hs _ ε _
  have hz : Ψ₁ =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
    exact (hs y (.inl hy)).1
  have hzero : Ψ₁ = 0 := hd.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hz
  refine ⟨1,zero_lt_one,2,le_rfl,?_⟩
  intro x hx N B P T F H V₀ K₀ Pm Ψhat V K g₀ k₀ ξ _ _ _ _ _ _ _ v kL E _ A
  have hx0 : 0 < (x : ℝ) := by positivity
  have ha (b : ℕ) : A b = 0 := by
    simp only [A,hzero,Pi.zero_apply,mul_zero,Complex.ofReal_zero,zero_mul,
      Finset.sum_const_zero,ite_self]
  simp only [ha,norm_zero,Finset.sum_const_zero]
  dsimp only [B,P,T]
  positivity
