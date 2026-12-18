import Conjectures.Cuts.Refute2df98673f895514fec792d42.Final

namespace GrahamDesk

private theorem path_iff {α : Type} {R : α → α → Prop} {a b : α} :
    Nonempty (PebblingNumberConjecture.PebblePath R a b) ↔ Relation.ReflTransGen R a b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl => exact .refl
    | step _ h ih => exact .tail ih h
  · intro h
    induction h with
    | refl => exact ⟨.refl a⟩
    | tail _ hstep ih => exact ih.elim (fun p => ⟨.step p hstep⟩)

private noncomputable def platformNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  let R := fun A B : V → ℕ => ∃ v w : V, 2 ≤ A v ∧ G.Adj v w ∧
    B = fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u
  sInf {n : ℕ | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ v,
    ∃ E, Relation.ReflTransGen R D E ∧ 1 ≤ E v}

theorem platformNumber_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : platformNumber G = PebblingNumberConjecture.PebblingNumber G := by
  unfold platformNumber PebblingNumberConjecture.PebblingNumber
  apply congrArg (sInf : Set ℕ → ℕ)
  ext n
  simp only [Set.mem_ofPred_eq, PebblingNumberConjecture.NumberOfPebbles,
    PebblingNumberConjecture.IsReachable, PebblingNumberConjecture.ExistsPebblePath,
    path_iff]
  rfl

end GrahamDesk

theorem Conjectures.Cuts.Refute2df98673f895514fec792d42 : ¬ (by
  classical
  exact
    let P := fun {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) =>
     let R := fun A B : V → ℕ => ∃ v w : V, 2 ≤ A v ∧ G.Adj v w ∧ B = fun u => if u=w then A u+1 else if u=v then A u-2 else A u
     sInf {n : ℕ | ∀ D : V → ℕ, (∑ v, D v) = n → ∀ v, ∃ E, Relation.ReflTransGen R D E ∧ 1 ≤ E v}
    ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W),
     G.Connected → H.Connected → P (SimpleGraph.boxProd G H) ≤ P G * P H) := by
  intro h
  apply PebblingLean.main_theorem.1
  intro V W _ _ _ _ G H hG hH
  have hh : GrahamDesk.platformNumber (SimpleGraph.boxProd G H) ≤
      GrahamDesk.platformNumber G * GrahamDesk.platformNumber H := h V W G H hG hH
  simpa only [GrahamDesk.platformNumber_eq] using hh
