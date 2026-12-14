import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Assembly
import Mathlib

theorem Conjectures.Goldbach.PcErhPrimeMobiusFourier : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    let ramanujan : ℕ → ℕ → ℂ := fun q x =>
      ∑ u ∈ (Finset.Icc 1 q).filter (fun u => Nat.Coprime u q), e ((u : ℝ) * (x : ℝ) / (q : ℝ))
    ∀ b : ℕ, 100 ≤ b → ∃ C_b C₀ : ℝ, ∃ h₀ : ℕ, 0 < C_b ∧ 0 < C₀ ∧ 2 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h →
        let X : ℕ := b ^ h
        let Q : ℕ := Nat.floor ((X : ℝ) ^ ((244 / 1000 : ℝ)))
        let Z : ℕ := b ^ Nat.ceil ((985 : ℝ) * (h : ℝ) / 1000)
        let LambdaQ : ℕ → ℂ := fun x =>
          ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℂ) * ramanujan q x
        let f : ℕ → ℂ := fun x => if Z ≤ x ∧ x < X then (P x : ℂ) - LambdaQ x else 0
        let muC : ℕ → ℂ := fun x => ((ArithmeticFunction.moebius x : ℤ) : ℂ)
        let lamC : ℕ → ℂ := fun x => if x = 0 then 0 else (-1 : ℂ) ^ (x.factorization.sum fun _ k => k)
        let muB : ℕ → ℂ := fun x => if Nat.Coprime x b then muC x else 0
        let lamB : ℕ → ℂ := fun x => if Nat.Coprime x b then lamC x else 0
        ∀ F : ℕ → ℂ, (F = f ∨ F = muC ∨ F = lamC ∨ F = muB ∨ F = lamB) →
          ∀ θ : ℝ, ‖((X : ℂ)⁻¹) * ∑ x ∈ Finset.range X, F x * e ((x : ℝ) * θ)‖ ≤
            C_b * (X : ℝ) ^ (-(244 / 1000 : ℝ)) * (Real.log (X : ℝ)) ^ C₀) := by
  classical
  intro grh e P ramanujan b hb
  obtain ⟨C,H,hC,hH,he⟩ := PCFourier.unnormalized grh b hb
  refine ⟨27*C,3,H,by positivity,by norm_num,hH,?_⟩
  intro h hh X Q Z LambdaQ f muC lamC muB lamB F hF θ
  have e_eq : e = KcOmegaVeryShortAsymptotic.Basic.ee := funext PCFourier.ee_spec
  have hm : LambdaQ = PCFourier.model Q := by
    funext n
    dsimp only [LambdaQ,ramanujan,PCFourier.model,PCFourier.units,PCFourier.coeff]
    rw [e_eq]
    push_cast
    rfl
  have hf : f = PCFourier.residual X Z := by
    funext n
    dsimp only [f]
    rw [hm]
    rfl
  have hl : lamC = PCFourier.intF ArithmeticFunction.liouville :=
    funext fun n => (PCFourier.liouville_eq n).symm
  have hlb : lamB = PCFourier.mask b (PCFourier.intF ArithmeticFunction.liouville) := by
    funext n
    dsimp only [lamB]
    rw [hl]
    rfl
  rw [hf,hl,hlb] at hF
  have hc : PCFourier.casesF X Z b F := hF
  rw [e_eq]
  exact PCFourier.normalize (pow_pos (by omega : 0 < b) h) (he h hh F hc θ)
