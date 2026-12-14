import Conjectures.TuranHypergraphs.ComplementDuality

theorem Conjectures.TuranHypergraphs.CompoundParentConnector : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Wins : Fam := (Finset.univ : Block).powersetCard 5
    let Cover : Fam → Prop := fun C => C ⊆ All ∧ ∀ S ∈ Wins, ∃ e ∈ C, e ⊆ S
    let Cost : ℕ := 2*n.choose 3
    let CoverMinimum : Prop := IsLeast {m : ℕ | ∃ C, Cover C ∧ C.card = m} Cost
    let Erdos : Prop := ∀ m : ℕ, let a := m/3
      let b := (m+1)/3
      let c := (m+2)/3
      let sizes : Set ℕ := {s | ∃ E : Finset (Finset (Fin m)), (∀ e ∈ E, e.card=3) ∧ (∀ S : Finset (Fin m), S.card=4 → ¬ S.powersetCard 3 ⊆ E) ∧ E.card=s}
      IsGreatest sizes (a*b*c + a.choose 2 * b + b.choose 2 * c + c.choose 2 * a)
    let LeftGoal : Prop := ∀ F : Finset (Finset (Fin (3*n))), (∀ e ∈ F, e.card = 3) → (∀ S : Finset (Fin (3*n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → 2 * F.card ≤ n^2*(5*n-3)
    let RightGoal : Prop := ∀ F : Fam, (∀ e ∈ F, e.card = 3) → (∀ S : Block, S.card = 5 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ n^2*(n-1)
    (Erdos → CoverMinimum → LeftGoal ∧ RightGoal)) := by
  classical
  intro n V Block Fam All Wins Cover Cost CoverMinimum Erdos LeftGoal RightGoal hE hC
  constructor
  · intro F h3 h4
    have he := hE (3*n)
    dsimp only at he
    rw [show 3*n/3 = n by omega, show (3*n+1)/3 = n by omega,
      show (3*n+2)/3 = n by omega] at he
    have h : F.card ≤ n*n*n + n.choose 2 * n + n.choose 2 * n + n.choose 2 * n :=
      he.2 ⟨F, h3, h4, rfl⟩
    refine (Nat.mul_le_mul_left 2 h).trans (le_of_eq ?_)
    have two : n.choose 2 * 2 = n * (n-1) := by
      simpa using Nat.choose_succ_right_eq n 1
    calc
      _ = 2 * n^3 + 3 * (n.choose 2 * 2) * n := by ring
      _ = n^2 * (5*n-3) := by
        rw [two]
        cases n with
        | zero => decide
        | succ k =>
          rw [show 5*(k+1)-3 = 5*k+2 by omega, Nat.succ_sub_one]
          ring
  · intro F h3 h5
    apply (Conjectures.TuranHypergraphs.ComplementDuality n).mpr _ F ⟨h3, h5⟩
    intro C hCov
    exact hC.2 ⟨C, hCov, rfl⟩
