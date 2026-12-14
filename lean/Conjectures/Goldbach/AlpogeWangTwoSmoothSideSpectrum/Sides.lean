import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WangWeighted

/- Sides -/
section SourceSides

namespace WangBoxBudget

noncomputable section

open Filter

def fixedTarget (a b ρ y : ℝ) : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

def orderedTarget (a b ρ y : ℝ) : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            D₁ ≤ D₂ →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

def longSide (a b ρ y r : ℝ) : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            D₁ ≤ D₂ → (X:ℝ)^((1-a)/2+r) ≤ D₂ →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

def balanced (a b ρ y r : ℝ) : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            D₁ ≤ D₂ → D₂ ≤ (X:ℝ)^((1-a)/2+r) → (X:ℝ)^(a-3*r) ≤ Y →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

theorem swap_box (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
    (b₁ b₂ : Bool) :
    box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ =
    box c L U L₂ U₂ L₁ U₁ Lout Uout b₂ b₁ := by
  funext z
  unfold box
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [mul_right_comm n u v, mul_right_comm (n:ℤ) (u:ℤ) (v:ℤ), mul_right_comm (c n)]

theorem lower_short {X a r K Y D₁ D₂ : ℝ}
    (hx : 0 < X) (hK : 1 ≤ K) (hk : K ≤ X^r)
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hprod : X/K ≤ Y*D₁*D₂) (hs : D₁ ≤ D₂) (ht : D₂ ≤ X^((1-a)/2+r)) :
    X^(a-3*r) ≤ Y := by
  have hpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hy0 : 0 ≤ Y := by linarith
  have hd₁0 : 0 ≤ D₁ := by linarith
  have hd₂0 : 0 ≤ D₂ := by linarith
  have hbound : X ≤ Y * X^(1 - (a - 3*r)) := by
    calc
      _ ≤ Y*D₁*D₂*K := (div_le_iff₀ hpos).mp hprod
      _ ≤ Y*X^((1-a)/2+r)*X^((1-a)/2+r)*X^r := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (hs.trans ht) hy0) ht hd₂0
            (by positivity)) hk hpos.le (by positivity)
      _ = _ := by
        rw [mul_assoc Y _ _, mul_assoc Y _ _, ← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 2
        ring
  have heq : X^(a-3*r) * X^(1-(a-3*r)) = X := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx (1-(a-3*r)))).mp
    (heq.le.trans hbound)

theorem enlarge_bound {X η C B δ σ : ℝ}
    (hx : 1 ≤ X) (hc : 0 < C) (hcb : C ≤ B) (hδ : σ ≤ δ) :
    C / η^2 * X^(1-δ) ≤ B / η^2 * X^(1-σ) := by
  have hx0 : (0:ℝ) ≤ X := by linarith
  exact mul_le_mul (div_le_div_of_nonneg_right hcb (sq_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hδ 1))
    (Real.rpow_nonneg hx0 _) (by have := hc.trans_le hcb; positivity)

end

end WangBoxBudget

end SourceSides

/- Split -/
section SourceSplit

namespace WangBoxBudget

noncomputable section

open Filter

set_option maxHeartbeats 2000000 in
theorem fixed_iff_ordered (a b ρ y : ℝ) :
    fixedTarget a b ρ y ↔ orderedTarget a b ρ y := by
  constructor
  · intro h
    unfold orderedTarget
    intro T indices phase twistBound
    obtain ⟨δ, hδ, hh⟩ := h
    refine ⟨δ,hδ,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    refine ⟨C,hC,hX.mono ?_⟩
    intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo _
    exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo
  · intro h
    unfold fixedTarget
    intro T indices phase twistBound
    obtain ⟨δ, hδ, hh⟩ := h
    refine ⟨δ,hδ,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    refine ⟨C,hC,hX.mono ?_⟩
    intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo S F
    rcases le_total D₁ D₂ with h12 | h21
    · exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo h12
    · have hswap : Y*D₁*D₂ = Y*D₂*D₁ := mul_right_comm _ _ _
      rw [hswap] at hprod hprod'
      have hf : F = box c L U L₂ U₂ L₁ U₁ Lout Uout b₂ b₁ :=
        swap_box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
      rw [hf]
      exact HX A η Y D₂ D₁ k q β c L U L₂ U₂ L₁ U₁ Lout Uout b₂ b₁ hA hA' hs hη hη'
        hk hq hβ hchart hc hY hd₂ hd₁ hprod hprod' hyY hl hlu hu hl₂ hlu₂ hu₂ hl₁ hlu₁ hu₁
        hlo hluo huo h21

set_option maxHeartbeats 2000000 in
theorem fixed_iff_sides (a b ρ y : ℝ) {r : ℝ} (hr : 0 < r) :
    fixedTarget a b ρ y ↔ (longSide a b ρ y r ∧ balanced a b ρ y r) := by
  rw [fixed_iff_ordered]
  constructor
  · intro h
    obtain ⟨δ,hδ,hh⟩ := h
    constructor
    · unfold longSide
      intro T indices phase twistBound
      refine ⟨δ,hδ,?_⟩
      intro K₀ Kspan hK₀ hKspan D hD
      obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
      refine ⟨C,hC,hX.mono ?_⟩
      intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord _
      exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord
    · unfold balanced
      intro T indices phase twistBound
      refine ⟨δ,hδ,?_⟩
      intro K₀ Kspan hK₀ hKspan D hD
      obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
      refine ⟨C,hC,hX.mono ?_⟩
      intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord _ _
      exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord
  · rintro ⟨hlong,hbal⟩
    unfold orderedTarget
    intro T indices phase twistBound
    obtain ⟨δ,hδ,hd⟩ := hlong
    obtain ⟨σ,hσ,hb⟩ := hbal
    refine ⟨min δ σ, lt_min hδ hσ, ?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hd K₀ Kspan hK₀ hKspan D hD
    obtain ⟨B,hB,hX'⟩ := hb K₀ Kspan hK₀ hKspan D hD
    have hk : ∀ᶠ X : ℕ in atTop, K₀ ≤ (X:ℝ)^r :=
      tendsto_atTop.mp ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop) K₀
    refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [hX,hX',hk,eventually_ge_atTop (1:ℕ)] with X HX HX' hxK hx
    have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
    intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord
    rcases le_total ((X:ℝ)^((1-a)/2+r)) D₂ with hlarge | hsmall
    · refine le_trans ?_ (enlarge_bound hx1 hC (le_max_left C B) (min_le_left δ σ))
      exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord hlarge
    · have hlow := lower_short (zero_lt_one.trans_le hx1) hK₀ hxK hY hd₁ hd₂
        hprod hord hsmall
      refine le_trans ?_ (enlarge_bound hx1 hB (le_max_right C B) (min_le_right δ σ))
      exact HX' A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord hsmall hlow

set_option maxHeartbeats 1500000 in
theorem balanced_of_y_lt (a b ρ y r : ℝ) (hy : y < a - 3*r) :
    balanced a b ρ y r := by
  unfold balanced
  intro T indices phase twistBound
  refine ⟨1, one_pos, ?_⟩
  intro K₀ Kspan hK₀ hKspan D hD
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
          hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
          hlo hluo huo hord hsmall hlow
  have hx1 : (1:ℝ) < X := by exact_mod_cast hx
  exact ((Real.rpow_lt_rpow_of_exponent_lt hx1 hy).not_ge (hlow.trans hyY)).elim

theorem fixed_of_y_lt {a b ρ y : ℝ} (hρ : 0 < ρ) (hy : y < a)
    (hlong : ∀ r : ℝ, 0 < r → r ≤ ρ/2 → longSide a b ρ y r) :
    fixedTarget a b ρ y := by
  let r := min (ρ/2) ((a-y)/4)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr₁ : r ≤ ρ/2 := min_le_left _ _
  have hr₂ : r ≤ (a-y)/4 := min_le_right _ _
  exact (fixed_iff_sides a b ρ y hr).mpr
    ⟨hlong r hr hr₁, balanced_of_y_lt a b ρ y r (by linarith)⟩

theorem target_iff_fixed :
    Target ↔
    ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
      0 < ρ → ρ < min (a/2) (1/30) →
      0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
      fixedTarget a b ρ y := by
  rfl

theorem target_iff_sides :
    Target ↔
    ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
      0 < ρ → ρ < min (a/2) (1/30) →
      0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
      (longSide a b ρ y (ρ/2) ∧ balanced a b ρ y (ρ/2)) := by
  rw [target_iff_fixed]
  constructor
  · intro h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    exact (fixed_iff_sides a b ρ y (show 0 < ρ/2 by positivity)).mp
      (h a b ρ y ha ha' hb hb' hρ hρ' hy hy')
  · intro h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    exact (fixed_iff_sides a b ρ y (show 0 < ρ/2 by positivity)).mpr
      (h a b ρ y ha ha' hb hb' hρ hρ' hy hy')

end

end WangBoxBudget

end SourceSplit

/- CoreAux -/
section SourceCoreAux

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory

private theorem index_range {A L U : ℝ} {n : ℕ}
    (ha : 1 ≤ A) (hl : A ≤ L) (hlu : L ≤ U) (hu : U ≤ 2 * A)
    (hn : n ∈ indices L U) : A ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*A := by
  obtain ⟨hni,hnl⟩ := mem_filter.mp hn
  have hupos : 0 ≤ U := by linarith
  refine ⟨hl.trans hnl.le, ?_⟩
  exact (Nat.cast_le.mpr (mem_Icc.mp hni).2).trans ((Nat.floor_le hupos).trans hu)

theorem scales_of_nonempty {X : ℕ} {Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hl : Y ≤ L) (hlu : L ≤ U) (hu : U ≤ 2*Y)
    (hl₁ : D₁ ≤ L₁) (hlu₁ : L₁ ≤ U₁) (hu₁ : U₁ ≤ 2*D₁)
    (hl₂ : D₂ ≤ L₂) (hlu₂ : L₂ ≤ U₂) (hu₂ : U₂ ≤ 2*D₂)
    (hlo : (X:ℝ)/8 ≤ Lout) (huo : Uout ≤ 2*(X:ℝ))
    (hne : (window L U L₁ U₁ L₂ U₂ Lout Uout).Nonempty) :
    (X:ℝ)/64 ≤ Y*D₁*D₂ ∧ Y*D₁*D₂ ≤ 2*(X:ℝ) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hbox, hlo', hhi⟩ := mem_filter.mp hx
  obtain ⟨hn, huv⟩ := mem_product.mp hbox
  obtain ⟨hu', hv'⟩ := mem_product.mp huv
  obtain ⟨hn₁,hn₂⟩ := index_range hY hl hlu hu hn
  obtain ⟨hu₁',hu₂'⟩ := index_range hd₁ hl₁ hlu₁ hu₁ hu'
  obtain ⟨hv₁',hv₂'⟩ := index_range hd₂ hl₂ hlu₂ hu₂ hv'
  have hy : 0 ≤ Y := zero_le_one.trans hY
  have hd : 0 ≤ D₁ := zero_le_one.trans hd₁
  have he : 0 ≤ D₂ := zero_le_one.trans hd₂
  unfold out at hlo' hhi
  push_cast at hlo' hhi
  constructor
  · have hup : (x.1:ℝ) * (x.2.1:ℝ) * (x.2.2:ℝ) ≤ (2*Y)*(2*D₁)*(2*D₂) :=
      mul_le_mul (mul_le_mul hn₂ hu₂' (by positivity) (by positivity)) hv₂'
        (by positivity) (by positivity)
    linarith
  · have hdown : Y*D₁*D₂ ≤ (x.1:ℝ) * (x.2.1:ℝ) * (x.2.2:ℝ) :=
      mul_le_mul (mul_le_mul hn₁ hu₁' hd (by positivity)) hv₁' he (by positivity)
    exact hdown.trans (hhi.trans huo)

theorem zero_if_no_window (c : ℕ → ℂ) {L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    (b₁ b₂ : Bool) (S : Set UnitAddCircle)
    (h : ¬ (window L U L₁ U₁ L₂ U₂ Lout Uout).Nonempty) :
    (∫ z in S, ‖box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ z‖ ^ 2
      ∂AddCircle.haarAddCircle) = 0 := by
  rw [box_series, not_nonempty_iff_eq_empty.mp h]
  simp [series]

theorem uniform_margins {a y r t : ℝ}
    (ha : 1/30 < a) (ha' : a < 1/6) (hr : r ≤ a/4)
    (ht : t ≤ a/200) (hy : y < 1/4 + 9*a/50) :
    49*a/100 ≤ a-2*r-t ∧ y < 7/25 ∧
    1/4+a/16 ≤ (1+a)/2-y-r-t ∧ (1-a)/2+r ≤ 1/2-a/4 ∧
    20*t ≤ 49*a/100 ∧ 20*t ≤ 1/4+a/16 ∧ 1/2-a/4 ≤ 1/2-5*t := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem core_scales {X a y r t Y D₁ D₂ : ℝ} (hx : 0 < X)
    (ht : 64 ≤ X^t) (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hprod : X/64 ≤ Y*D₁*D₂) (hyY : Y ≤ X^y)
    (hs : D₁ ≤ D₂) (hb : D₂ ≤ X^((1-a)/2+r)) :
    X^(a-2*r-t) ≤ Y ∧ X^((1+a)/2-y-r-t) ≤ D₁ := by
  let p := (1-a)/2+r
  have hx' : X ≤ Y*D₁*D₂*X^t :=
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 64)).mp hprod).trans
      (mul_le_mul_of_nonneg_left ht
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))
  have hy0 : 0 ≤ Y := zero_le_one.trans hY
  have hd10 : 0 ≤ D₁ := zero_le_one.trans hd₁
  have hd20 : 0 ≤ D₂ := zero_le_one.trans hd₂
  have hp0 : 0 ≤ X^p := Real.rpow_nonneg hx.le _
  constructor
  · have hupper : X ≤ Y * X^(p+p+t) := by
      refine hx'.trans ?_
      rw [Real.rpow_add hx, Real.rpow_add hx, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (hs.trans hb) hy0) hb hd20
          (mul_nonneg hy0 hp0)) (Real.rpow_nonneg hx.le _)
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx (p+p+t))).mp
    rw [← Real.rpow_add hx, show a-2*r-t+(p+p+t) = 1 by unfold p; ring, Real.rpow_one]
    exact hupper
  · have hupper : X ≤ D₁ * X^(y+p+t) := by
      refine hx'.trans ?_
      rw [Real.rpow_add hx, Real.rpow_add hx, ← mul_assoc, ← mul_assoc, mul_comm Y D₁]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hyY hd10) hb hd20
          (mul_nonneg hd10 (Real.rpow_nonneg hx.le _))) (Real.rpow_nonneg hx.le _)
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx (y+p+t))).mp
    rw [← Real.rpow_add hx, show (1+a)/2-y-r-t+(y+p+t) = 1 by unfold p; ring, Real.rpow_one]
    exact hupper

end

end WangBoxBudget

end SourceCoreAux

/- Core -/
section SourceCore

namespace WangBoxBudget

noncomputable section

open Filter

def core (a b ρ y r t : ℝ) : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
        ∃ δ : ℝ, 0 < δ ∧ ∀ (Kspan : ℝ), 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/64 ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ 2*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            D₁ ≤ D₂ → D₂ ≤ (X:ℝ)^((1-a)/2+r) → (X:ℝ)^(a-3*r) ≤ Y →
            (X:ℝ)^(-t) < η →
            (X:ℝ)^(a-2*r-t) ≤ Y → (X:ℝ)^((1+a)/2-y-r-t) ≤ D₁ →
            (X:ℝ)^(49*a/100) ≤ Y → Y ≤ (X:ℝ)^(7/25 : ℝ) →
            (X:ℝ)^(1/4+a/16) ≤ D₁ → D₂ ≤ (X:ℝ)^(1/2-a/4) →
            (X:ℝ)^(20*t) ≤ Y → (X:ℝ)^(20*t) ≤ D₁ → D₂ ≤ (X:ℝ)^(1/2-5*t) →
            (window L U L₁ U₁ L₂ U₂ Lout Uout).Nonempty →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

set_option maxHeartbeats 3000000 in
theorem balanced_iff_core {a b ρ y r t : ℝ}
    (ha : 1/30 < a) (ha' : a < 1/6) (hr : r ≤ a/4)
    (ht : 0 < t) (ht' : t ≤ a/200) (hy : y < 1/4 + 9*a/50) :
    balanced a b ρ y r ↔ core a b ρ y r t := by
  constructor
  · intro h
    unfold core
    intro T indices phase twistBound
    obtain ⟨δ,hδ,hh⟩ := h
    refine ⟨δ,hδ,?_⟩
    intro Kspan hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh 64 Kspan (by norm_num) hKspan D hD
    refine ⟨C,hC,hX.mono ?_⟩
    intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
      hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo hord hsmall hlow _ _ _ _ _ _ _ _ _ _ _
    have hprod64 := hprod'.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) (Nat.cast_nonneg X))
    exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
      hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod64 hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo hord hsmall hlow
  · intro h
    unfold balanced
    intro T indices phase twistBound
    obtain ⟨δ,hδ,hh⟩ := h
    refine ⟨min δ t,lt_min hδ ht,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh Kspan hKspan D hD
    obtain ⟨B,hB,hsmall⟩ := small_threshold ht D hD
    have hk : ∀ᶠ X : ℕ in atTop, (64:ℝ) ≤ (X:ℝ)^t :=
      tendsto_atTop.mp ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop) 64
    refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hX,hk,eventually_ge_atTop (1:ℕ)] with X HX hxK hx
    have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx1
    intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
      hkm hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo hord hshort hlow S F
    rcases le_or_gt η ((X:ℝ)^(-t)) with hηsmall | hηlarge
    · refine le_trans ?_ (enlarge_bound hx1 hB (le_max_right C B) (min_le_right δ t))
      exact hsmall X hx η c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S hη hηsmall
        (hc.2 _ (by positivity : 0 < t/10)).1 huo
    refine le_trans ?_ (enlarge_bound hx1 hC (le_max_left C B) (min_le_left δ t))
    by_cases hne : (window L U L₁ U₁ L₂ U₂ Lout Uout).Nonempty
    · obtain ⟨hsc,hsc'⟩ := scales_of_nonempty hY hd₁ hd₂ hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
        hlo huo hne
      obtain ⟨hsy,hsd⟩ := core_scales hx0 hxK hY hd₁ hd₂ hsc hyY hord hshort
      obtain ⟨m₁,m₂,m₃,m₄,m₅,m₆,m₇⟩ := uniform_margins ha ha' hr ht' hy
      have lepow {u v : ℝ} (h : u ≤ v) := Real.rpow_le_rpow_of_exponent_le hx1 h
      have hsy' := (lepow m₁).trans hsy
      have hsd' := (lepow m₃).trans hsd
      have hsd₂ := hshort.trans (lepow m₄)
      exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
        hkm hq hβ hchart hc hY hd₁ hd₂ hsc hsc' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
        hlo hluo huo hord hshort hlow hηlarge hsy hsd hsy' (hyY.trans (lepow m₂.le))
        hsd' hsd₂ ((lepow m₅).trans hsy') ((lepow m₆).trans hsd') (hsd₂.trans (lepow m₇)) hne
    · exact (zero_if_no_window c b₁ b₂ S hne).le.trans (by positivity)

theorem fixed_iff_long_and_core {a b ρ y r t : ℝ}
    (ha : 1/30 < a) (ha' : a < 1/6) (hr : 0 < r) (hr' : r ≤ a/4)
    (ht : 0 < t) (ht' : t ≤ a/200) (hy : y < 1/4 + 9*a/50) :
    fixedTarget a b ρ y ↔ (longSide a b ρ y r ∧ core a b ρ y r t) := by
  rw [fixed_iff_sides a b ρ y hr, balanced_iff_core ha ha' hr' ht ht' hy]

theorem target_iff_long_and_core :
    Target ↔
    ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
      0 < ρ → ρ < min (a/2) (1/30) →
      0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
      (longSide a b ρ y (ρ/2) ∧ core a b ρ y (ρ/2) (a/200)) := by
  rw [target_iff_fixed]
  have h (a b ρ y : ℝ) (ha : 1/30 < a) (ha' : a < 1/6)
      (hρ : 0 < ρ) (hρ' : ρ < min (a/2) (1/30))
      (hy : y < 1/4 + min (3*(a+b)/38) (9*a/50)) :=
    fixed_iff_long_and_core (b:=b) (ρ:=ρ) (y:=y) ha ha' (show 0 < ρ/2 by positivity)
      (by linarith [(lt_min_iff.mp hρ').1]) (show 0 < a/200 by linarith)
      (le_refl _) (hy.trans_le (add_le_add le_rfl (min_le_right _ _)))
  constructor
  · intro H a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    exact (h a b ρ y ha ha' hρ hρ' hy').mp (H a b ρ y ha ha' hb hb' hρ hρ' hy hy')
  · intro H a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    exact (h a b ρ y ha ha' hρ hρ' hy').mpr (H a b ρ y ha ha' hb hb' hρ hρ' hy hy')

end

end WangBoxBudget

end SourceCore
