import Conjectures.Erdos.P813.Group06

/- Erdős 813. The upper-bound construction adapts P. Liu's two-board
   argument for Erdős 567 (13 Dec 2026) to a different forbidden graph;
   https://github.com/peilinliu66-dev/number-theory-notes/blob/4806cba98f15e64781335a06422da12e14761411/Erdos-567-H5.md .
   We use a ternary Hamming seed and treat both true edges and diamond
   tips as links throughout the lifting and blocking estimates. For the
   lower bound see Bucić and Sudakov, Large independent sets from
   local considerations. The formalization is independent. -/

theorem Conjectures.Erdos.P813 : open Filter Asymptotics in
let EverySevenHasTriangle {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = 7 → ∃ t ⊆ S, G.IsNClique 3 t;
let h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = k};
∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 + c₁ : ℝ)) =O[atTop] (fun n ↦ (h n : ℝ)) ∧
        (fun n : ℕ ↦ (h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ)) := by
  obtain ⟨a,ha,L⟩ := PL567.Lower.bound
  obtain ⟨b,hb,U⟩ := PL567.upper813 (PL567.supply_of_seed813 Spin813.seed)
  exact ⟨a,ha,b,hb,L,U⟩
