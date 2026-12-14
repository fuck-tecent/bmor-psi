import Conjectures.Goldbach.Olson1969DavenportConstantPGroup.ZeroSum

theorem Conjectures.Goldbach.Olson1969DavenportConstantPGroup : (letI := Classical.propDecidable;
∀ (p r : ℕ), Nat.Prime p → 1 ≤ r →
  ∀ (e : Fin r → ℕ), (∀ i : Fin r, 1 ≤ e i) →
    let L : ℕ := 1 + Finset.sum Finset.univ (fun i : Fin r => p ^ (e i) - 1)
    ∀ (a : Fin L → (Fin r → ℤ)),
      ∃ I : Finset (Fin L), I.Nonempty ∧
        ∀ i : Fin r, ((p ^ (e i) : ℕ) : ℤ) ∣ Finset.sum I (fun j : Fin L => a j i)) := by
  classical
  dsimp only
  intro p r hp _ e _ a
  letI : Fact p.Prime := ⟨hp⟩
  have bridge {L : ℕ} (hlen : L = ∑ i, (p ^ e i - 1) + 1)
      (u : Fin L → (Fin r → ℤ)) :
      ∃ I : Finset (Fin L), I.Nonempty ∧
        ∀ i : Fin r, ((p ^ e i : ℕ) : ℤ) ∣ ∑ j ∈ I, u j i := by
    subst L
    let v : Fin (∑ i, (p ^ e i - 1) + 1) → (i : Fin r) → ZMod (p ^ e i) :=
      fun j i => (u j i : ZMod (p ^ e i))
    obtain ⟨I, hI, hz⟩ :=
      Conjectures.Goldbach.Olson1969DavenportConstantPGroup.Transfer.exists_isZeroSet (a := e) v
    refine ⟨I, hI, fun i => ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [v, Finset.sum_apply] using congrFun hz i
  exact bridge (Nat.add_comm _ _) a
