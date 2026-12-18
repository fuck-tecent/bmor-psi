import Conjectures.PaperProblems.KnuthCyclicEquality.PartTwo

theorem Conjectures.PaperProblems.KnuthCyclicEquality : (by
  classical
  exact
    ∀ n : ℕ, 3 ≤ n →
      let F := Fin n → Equiv.Perm (Fin n)
      let State := (Fin n → ℕ) × (Fin n → Option (Fin n))
      let mean := fun Q : F =>
        let count := fun P : F =>
          let step := fun s : State =>
            match (List.finRange n).find? (fun a => decide (s.1 a < n ∧ ∀ b, s.2 b ≠ some a)) with
            | none => s
            | some a =>
              if h : s.1 a < n then
                let b := (P a).symm ⟨s.1 a,h⟩
                let keep := match s.2 b with
                  | none => true
                  | some r => decide (Q b a < Q b r)
                (Function.update s.1 a (s.1 a+1), if keep then Function.update s.2 b (some a) else s.2)
              else s
          let out := step^[n*n] ((fun _ => 0), (fun _ => none))
          ∑ a : Fin n, out.1 a
        (∑ P : F, (count P : ℝ)) / Fintype.card F
      ∀ Q : F, ((∀ R : F, mean R ≤ mean Q) ↔
        ∃ a b : Equiv.Perm (Fin n), ∀ j k, Q (b j) (a (finCycle j k)) = k)) := by
  classical
  intro n hn
  dsimp only
  intro Q
  have h := AimeKnuthMaxEq.KnuthMax.cyclic_maximizers n hn Q
  simp_rw [AimeKnuthMaxEq.KnuthBridge.expectedProposals_eq_unfolded] at h
  exact h
