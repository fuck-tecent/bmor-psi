import Mathlib

/-!
Shared definitions and block interfaces for Conjectures.Goldbach.KcTargetThm16Interval
(Karalis-Cleveland, Zenodo v4, Theorem 1.6 / Theorem 1.20(iii), Sections 8, 10, 17, Appendix C).
-/

namespace KcThm16

open Finset Complex

/-- GRH in critical-strip form (discharged in entry file via Main.LFunction_eq_zero_re). -/
def GRHHyp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- RH half-plane form (discharged in entry file via New.zeta_zeros_on_line New.grh). -/
def RHHyp : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- The singular series S(N) matching the frozen theorem statement verbatim. -/
noncomputable def Sval (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

/-- The multiplier-adjusted Hardy-Littlewood constant S_a(N). -/
noncomputable def Sa (N a : ℕ) : ℝ :=
  Sval N * (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2))

section Defs

open Classical

/-- The mark sets P_i for a general log-scale sequence lam. -/
noncomputable def markSet (N k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

/-- Membership in the product set A of one mark from each P_i. -/
def InA (N k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i)).card = 1)

/-- Total mark mass V = prod V_i. -/
noncomputable def Vmass (N k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- Elements of A in [Y, 4Y]. -/
noncomputable def AY (N k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InA N k lam)

/-- Signed-cofactor bilinear sum S_Y(q) for integer q (Proposition 10.3(i)). -/
noncomputable def SYZ (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) (q : ℤ) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ m ∈ I₁,
    ∑ n ∈ I₂.filter (fun n : ℕ => (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q),
      ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n

/-- Full signed-cofactor square Q^pm_Y (Proposition 10.3(i)). -/
noncomputable def QpmY (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (N : ℤ), ‖SYZ N k lam η I₁ I₂ α β Y q‖ ^ 2

/-- The major arcs M of Section 3.3. -/
noncomputable def majorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}

/-- The major-arc kernel at the target, (3.5) and (3.7). -/
noncomputable def Hmaj (N : ℕ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (N : ℤ) ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (majorArcs (Real.log N) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- The major-arc contribution Q^maj_Y without V^-2. -/
noncomputable def QmajY (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      α m * star (α r) * β n * star (β s) *
      Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- Extended divisor sum G_c(u) with G_c(u) = 0 for u ≤ 0 (Section 10.2). -/
noncomputable def Gext (N k : ℕ) (lam : ℕ → ℝ) (c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u.toNat), c (u.toNat / a)
  else 0

/-- Mean-square prime sparsity parameter varsigma(c) (10.2). -/
noncomputable def varsigma (N : ℕ) (c : ℕ → ℂ) : ℝ :=
  sSup {x : ℝ | ∃ Q : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q : ℝ) ∧ Q ≤ N ∧
    x = Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)}

end Defs

/-- Smooth bump phi. -/
def IsBump (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1)

/-- Smooth cutoff psi_1. -/
def IsCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
    (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)

/-- Admissible family with mark exponent B_0. -/
def Family (N k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log (N : ℝ)) ≤ lam 1 ∧ lam k ≤ Real.log (N : ℝ) ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- Relaxed ranges for Proposition 10.3(i): no condition (c), product down to N L^(-gamma0 - 1). -/
def Ranges103 (N : ℕ) (δ γ₀ : ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  (N : ℝ) ^ δ ≤ (M₁ : ℝ) ∧ (N : ℝ) ^ δ ≤ (M₂ : ℝ) ∧
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧
    (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) ∧
    M₁ ≤ a ∧ a ≤ b ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 2 * M₂

/-- Both coefficients supported on z-rough coprime integers (zeta_beta = zeta). -/
def CoeffsRough (N : ℕ) (C ζ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  (∀ m, ‖α m‖ ≤ Real.log (N : ℝ) ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) ∧
    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N) → α m = 0) ∧
    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ (n = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (n.minFac : ℝ)) ∧
      Nat.Coprime n N) → β n = 0)

/-- Condition M(alpha; A_0, A_1). -/
def CondM (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log (N : ℝ) ^ A₀ →
    ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ A₁ → ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log (N : ℝ) ^ (-A₁)

/-- Hypothesis P(N; A_0, A_1; lam_1). -/
def HypP (N : ℕ) (A₀ A₁ lam₁ : ℝ) : Prop :=
  ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ Real.log (N : ℝ) ^ A₀ → ∀ [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
    ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ A₁ → ∀ P₀ : ℝ, Real.exp lam₁ / 2 ≤ P₀ →
      P₀ ≤ Real.exp (2 * lam₁) → ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
        ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
            χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
          P₀ * Real.log (N : ℝ) ^ (-A₁)

/-- Smooth step. -/
noncomputable def rho (y : ℝ) : ℝ := Real.smoothTransition (y - 1)

/-- Bump phi(y) = rho(y) - rho(y/2). -/
noncomputable def bump0 (y : ℝ) : ℝ := rho y - rho (y / 2)

/-- Cutoff psi_1(u) = smoothTransition((25 - u^2)/9). -/
noncomputable def cutoff0 (u : ℝ) : ℝ := Real.smoothTransition ((25 - u ^ 2) / 9)

/-- Upgraded Proposition 3.3 (major arcs for Ranges103 without condition (c)). -/
def Prop33SharpStmt : Prop :=
  ∀ (θ₂ ζ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
  ∀ (C E A₀ γ₀ : ℝ), 0 < C → 0 < E → 0 < A₀ → 1 ≤ γ₀ →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, CoeffsRough N C ζ a b c₂ d₂ α β → CondM N A₀ A₁ M₁ α → HypP N A₀ A₁ (lam 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Upgraded Proposition 3.4 (minor arcs for Q^pm_Y, Ranges103, CoeffsRough, condition (17.2)). -/
def Prop34SharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E γ₀ : ℝ), 0 < C → 0 < E → 0 < E + 4 * C - 2 * ζ → 1 ≤ γ₀ →
  ∀ k : ℕ, 1 ≤ k → 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) →
    (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ A₀ : ℝ, 0 < A₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧
  ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, CoeffsRough N C ζ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖((QpmY N k lam η (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Proposition 6.1 (equidistribution of completions), identical to KcThm26.FiberEquiStmt. -/
def FiberEquiStmt : Prop :=
  by
    classical
    exact ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ A B₀ : ℝ, (N : ℝ) ^ δ ≤ A → (N : ℝ) ^ δ ≤ B₀ → (N : ℝ) ≤ A * B₀ →
        ∀ S : ℕ, 1 ≤ S → Squarefree S → Nat.Coprime S N → (S : ℝ) ≤ (N : ℝ) ^ c₀ →
        ∀ ap bp : ℕ → ℤ, (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
        ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
          1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 →
          1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
          0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
          let pts := ((Finset.range N) ×ˢ ((Finset.Icc (Nat.ceil (A * a₁)) (Nat.floor (A * a₂))) ×ˢ
              (Finset.Icc (Nat.ceil (B₀ * b₁)) (Nat.floor (B₀ * b₂))))).filter
            (fun t : ℕ × ℕ × ℕ =>
              let g : ℕ := t.1
              let x : ℕ := t.2.1
              let y : ℕ := t.2.2
              ∃ z : ℤ, (y : ℤ) = (g : ℤ) * (x : ℤ) + (N : ℤ) * z ∧ Nat.Coprime x z.natAbs ∧
                ∃ x₀ ∈ Finset.range x, (x : ℤ) ∣ z * (x₀ : ℤ) - 1 ∧
                  c₁ * (x : ℝ) ≤ (x₀ : ℝ) ∧ (x₀ : ℝ) ≤ c₂ * (x : ℝ) ∧
                  ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * (x : ℤ) + bp p * (x₀ : ℤ))
          |(pts.card : ℝ) / (A * B₀) -
            (6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
              (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))| ≤
            C * (S : ℝ) ^ 5 * (N : ℝ) ^ (-c₀)

/-- Bad state removal with stronger test (G1#): 1 ≤ l ≤ Y^0.49, distInt > Y^-0.51, and M_1*M_2 ≤ N. -/
def MinBadSharpStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C E : ℝ, 0 < C → 0 < E →
      ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
      ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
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
          M₁ * M₂ ≤ N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
          let A_Y := AY N k lam Y
          let I_M := (Finset.Ioc x₁ x₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N)
          let I_N := (Finset.Ioc y₁ y₂).filter
            (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N)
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
          let goodStateSharp := fun (c : ℕ) (r : ℝ) =>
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
            if goodStateSharp u.2 (r_fib g u.1) ∧ goodStateSharp u'.2 (r_fib g u'.1) then K_T u u' else 0
          let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
            if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then α (u.1.1 / u.2) * β u.1.2 else 0
          let pairT : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_T u u' * f_D u'
          let pairA : ℂ :=
            ∑ g ∈ Finset.range N, (κ_J : ℂ) *
              ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
          ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ E

/-- Base-point transfer (Proposition 7.2) with (G1#) and M_1 * M_2 ≤ N. -/
def MinTransferSharpStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ E : ℝ, 0 < E →
      ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
      ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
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
          M₁ * M₂ ≤ N →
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
          let goodStateSharp := fun (c : ℕ) (r : ℝ) =>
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
            if goodStateSharp u.2 (r_fib g u.1) ∧ goodStateSharp u'.2 (r_fib g u'.1) then K_T u u' else 0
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
            let relStates := (W_box ×ˢ C_set).filter (fun sc => goodStateSharp sc.2 (r_rel sc.1 r_tilde))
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

/-- Sharp model bound (Proposition C.7) under (17.2): iota*k > 2*F and iota*k > F + varrho. -/
def MinContrSharpStmt : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ F : ℝ, 0 < F →
      ∀ k : ℕ, 1 ≤ k → 2 * F < ι * (k : ℝ) → F + ϱ < ι * (k : ℝ) →
      ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
      ∃ A₀ : ℝ, F + 2 ≤ A₀ ∧
      ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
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
          M₁ * M₂ ≤ N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
          let A_Y := AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodStateSharp := fun (c : ℕ) (r : ℝ) =>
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
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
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
          let relStates := (W_box ×ˢ C_set).filter (fun sc => goodStateSharp sc.2 (r_rel sc.1))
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
          let M_R : ℂ :=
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
          ‖M_R‖ ≤ C' * L ^ (-(2 * (R : ℝ)) * F)

end KcThm16
