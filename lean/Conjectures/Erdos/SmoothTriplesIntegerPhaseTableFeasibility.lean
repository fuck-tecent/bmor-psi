import Mathlib
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Cert
import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Budget


theorem Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility : (by
  classical
  exact
    let J : Finset ℕ := {1, 2, 3, 4, 6}
    let D : Finset ℕ := {2, 3}
    let W : ℤ := 10000000000
    let B : ℤ := 100000000000
    ∃ (C : ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℕ → ℤ)
      (T : ℕ → ℕ → ℕ → ℤ → ℤ) (U : ℕ → ℕ → ℤ) (V : ℕ → ℕ → ℕ → ℤ),
    let valid : Prop :=
      (∀ a ∈ J, ∀ d ∈ D, 0 ≤ U a d) ∧
      (∀ b ∈ J, ∀ r : ℕ, r < 12 → ∀ t : ℕ, t < 1024 → |V b r t| ≤ B) ∧
      (∀ b ∈ J, ∀ r : ℕ, r < 12 → ∀ t : ℕ, t < 2048 →
        let w : ℕ → ℤ := fun i => (((t / 2^i) % 2 : ℕ) : ℤ)
        let tri : ℕ → ℤ := fun d => w 0 * w d * w (2 * d)
        let key : ℕ → ℕ → ℤ := fun d f =>
          ∑ j ∈ Finset.range (10 / d + 1), (2 : ℤ)^j * w (f * j)
        let ca : ℤ := ∑ a ∈ J, if a ≤ b then
          C a r + (∑ i ∈ Finset.range 11, A a r i * w 0 * w i) else 0
        let flow : ℤ := ∑ a ∈ J, ∑ d ∈ D,
          let z : ℤ := if a * d ∈ J then
            (if a ≤ b ∧ r % d = 0 then T a d (r / d) (key d d) else 0) -
            (if a * d ≤ b then T a d (r % (12 / d)) (key d 1) else 0)
            else 0
          z + U a d * ((if a ≤ b ∧ r % d = 0 then
            ((a * d : ℕ) : ℤ) * tri d else 0) - tri 1)
        0 ≤ ca + flow - W * tri 1 +
          V b ((r + 1) % 12) (t % 1024) - V b r (t / 2))
    let J₀ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, C a r)
    let J₁ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, A a r 0)
    let J₂ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) *
      (∑ r ∈ Finset.range 12, ∑ i ∈ Finset.Icc 1 10, A a r i)
    let m : ℤ := 1000000000
    let l : ℤ := 306852819
    let u : ℤ := 306852820
    let R : ℤ := m^2 * J₀ + max (l * m * J₁) (u * m * J₁) +
      max (l^2 * J₂) (u^2 * J₂)
    valid ∧ 10000000 * R < 690171 * 144 * W * m^2) := by
  classical
  intro J D W B
  refine ⟨Phase.C, Phase.A, Phase.T, Phase.U, fun b r => Phase.V (Phase.v b r), ?_⟩
  intro valid J₀ J₁ J₂ m l u R
  refine ⟨⟨Phase.U_nonneg, ?_, ?_⟩,Phase.budget⟩
  · intro b hb r hr
    exact (Phase.table (Phase.cert b r hb hr)).1
  · intro b hb r hr
    exact (Phase.table (Phase.cert b r hb hr)).2
