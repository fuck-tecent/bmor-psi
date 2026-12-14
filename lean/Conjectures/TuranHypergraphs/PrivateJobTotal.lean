import Mathlib

theorem Conjectures.TuranHypergraphs.PrivateJobTotal : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Side : Block → Fam → Fam := fun A H => H.filter (fun h => h ⊆ A)
    let Jobs : Block → Block → Fam → Finset (Block × Block) := fun A B H => (Side A H ×ˢ B.powersetCard 2) ∪ (Side B H ×ˢ A.powersetCard 2)
    let SingletonJobs : Block → Block → Fam → Fam → Finset (Block × Block) := fun A B H X => (Jobs A B H).filter (fun j => (Inside X (j.1 ∪ j.2)).card = 1)
    let Own : Block → Block → Fam → Fam → Block → Finset (Block × Block) := fun A B H X x => (Jobs A B H).filter (fun j => Inside X (j.1 ∪ j.2) = {x})
    (∀ A B H X, (∑ x ∈ X, (Own A B H X x).card) = (SingletonJobs A B H X).card)) := by
  classical
  intro n
  dsimp only
  intro A B H X
  -- A family T ⊆ X is a singleton {x} for exactly one x ∈ X if #T = 1, and for none otherwise.
  have key : ∀ (T : Finset (Finset (Fin (2 * n)))), T ⊆ X →
      (∑ x ∈ X, if T = {x} then 1 else 0) = if T.card = 1 then 1 else 0 := by
    intro T hTX
    by_cases h1 : T.card = 1
    · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
      have hx₀X : x₀ ∈ X := hTX (by rw [hx₀]; exact Finset.mem_singleton_self x₀)
      rw [ite_eq_left h1]
      refine Eq.trans (Finset.sum_eq_single x₀ ?_ ?_) ?_
      · intro x _ hxne
        exact ite_eq_right fun heq => hxne (Finset.singleton_inj.mp (hx₀.symm.trans heq)).symm
      · intro h; exact absurd hx₀X h
      · rw [ite_eq_left hx₀]
    · rw [ite_eq_right h1]
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun heq => h1 ?_
      rw [heq, Finset.card_singleton]
  -- Abstract double count over an arbitrary family of jobs J.
  have main : ∀ (J : Finset (Finset (Fin (2 * n)) × Finset (Fin (2 * n)))),
      (∑ x ∈ X, ((J.filter (fun j => X.filter (fun y => y ⊆ j.1 ∪ j.2) = {x})).card))
        = ((J.filter (fun j => (X.filter (fun y => y ⊆ j.1 ∪ j.2)).card = 1)).card) := by
    intro J
    rw [Finset.sum_congr rfl (fun x (_ : x ∈ X) =>
            Finset.card_filter (fun j => X.filter (fun y => y ⊆ j.1 ∪ j.2) = {x}) J),
        Finset.card_filter (fun j => (X.filter (fun y => y ⊆ j.1 ∪ j.2)).card = 1) J,
        Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact key (X.filter (fun y => y ⊆ j.1 ∪ j.2)) (Finset.filter_subset _ X)
  exact main ((H.filter (fun h => h ⊆ A) ×ˢ B.powersetCard 2) ∪ (H.filter (fun h => h ⊆ B) ×ˢ A.powersetCard 2))
