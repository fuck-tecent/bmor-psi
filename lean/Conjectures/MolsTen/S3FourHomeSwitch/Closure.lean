import Conjectures.MolsTen.S3FourHomeSwitch.Layouts

namespace Switch

open Compact

theorem same_problem {p q : Shadow} (hp : Result p)
    (h0 : p 0 0 = q 0 0) (h1 : p 0 1 = q 0 1)
    (hm : ∀ a, p (main a) = q (main a)) (ho : ∀ a, p (other a) = q (other a)) :
    Result q := by
  intro s g h
  have gf : reducedGeometry p s := by
    simpa only [reducedGeometry,h0,h1] using g
  apply hp s gf
  intro S hc hs
  obtain ⟨F,hf,ha,hb⟩ := h S hc hs
  refine ⟨F,?_,ha,hb⟩
  intro a i hi
  simpa only [h0,h1,hm a,ho a] using hf a i hi

theorem push {p : Shadow} {l : List Shadow} (hp : Result p) (hl : ∀ q ∈ l, Result q) :
    ∀ q ∈ p :: l, Result q := List.forall_mem_cons.mpr ⟨hp,hl⟩

theorem done_all : ∀ q ∈ ([] : List Shadow), Result q := by simp

theorem close (all : ∀ q ∈ Layout.layouts, Result q) :
    ∀ (q : Shadow) (σ : R → R) (s : J → R → R), valid q → geometry q σ s →
      ∃ S : Finset R, S.card ≤ 4 ∧ (∀ h ∈ S, bigHome q h) ∧ ¬ liftOn q s S := by
  intro q σ s v g
  by_contra! bad
  apply all q ((Layout.valid_iff q).mp v) s (reduce_geometry v g)
  intro S card subset
  exact bad S card (fun h mem => (bigHome_iff v h).mpr (subset mem))

theorem into_statement (all : ∀ q ∈ Layout.layouts, Result q)
    (f g : J → A) (hf : f = main) (hg : g = other) : (by
  classical
  let R := Fin 10
  let A := Fin 3
  let J := Fin 2
  let Shadow := A → A → R → R
  let anchor : Fin 9 → R × R :=
    ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let z3Val : Fin 9 → A → A := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, by omega⟩]
  let marks : List (R × R × A × A) :=
    [(0, 2, 1, 1), (0, 8, 2, 1), (0, 9, 2, 2), (1, 4, 2, 2), (1, 6, 1, 0), (1, 9, 2, 0), (3, 1, 1, 0), (3, 6, 2, 1), (3, 8, 2, 0), (4, 5, 1, 1), (4, 7, 1, 0), (4, 8, 2, 2), (4, 9, 2, 1), (5, 1, 2, 0), (5, 7, 2, 1), (5, 9, 1, 1), (6, 1, 2, 2), (6, 4, 1, 1), (6, 9, 1, 0), (7, 3, 2, 2), (7, 4, 2, 1), (7, 5, 2, 0), (7, 7, 1, 1), (7, 8, 1, 0), (8, 2, 1, 0), (8, 5, 2, 1), (8, 7, 2, 2), (8, 8, 1, 1), (9, 2, 2, 1), (9, 3, 1, 1), (9, 4, 1, 0), (9, 6, 2, 2), (9, 7, 2, 0)]
  let valid : Shadow → Prop := fun q =>
    (∀ a v, Function.Bijective (q a v)) ∧
    (∀ a v w r, q a v r = q a w r → v = w) ∧
    (∀ i a, q a (z3Val i a) (anchor i).1 = (anchor i).2) ∧
    (∀ a b v w r, a ≠ b → q a v r = q b w r →
      ∃ i, anchor i = (r, q a v r)) ∧
    (∀ m ∈ marks, q m.2.2.1 m.2.2.2 m.1 = m.2.1)
  let main : J → A := f
  let other : J → A := g
  let bigHome : Shadow → R → Prop := fun q h =>
    ∀ a : J, ∀ v : A, q (main a) v h ≠ q 0 0 h
  let geometry : Shadow → (R → R) → (J → R → R) → Prop :=
    fun q σ s =>
      Function.Bijective σ ∧
      (∀ r, q 0 0 (σ r) = q 0 1 r) ∧
      (∀ a, Function.Bijective (s a)) ∧
      (∀ r, r ≠ σ r ∧ r ≠ s 0 r ∧ r ≠ s 1 r ∧
        σ r ≠ s 0 r ∧ σ r ≠ s 1 r ∧ s 0 r ≠ s 1 r) ∧
      (∀ a v r h, q (main a) v h = q 0 0 h →
        (s a r = h ↔ q (main a) v r = q 0 1 r))
  let liftOn : Shadow → (J → R → R) → Finset R → Prop :=
    fun q s S =>
      ∃ F : J → R → R → R,
        (∀ a h, h ∈ S →
          Function.Bijective (F a h) ∧
          (∀ r v, F a h r ≠ q (main a) v r) ∧
          (∀ r, F a h r = q 0 0 r ↔ r = h) ∧
          (∀ r, F a h r = q 0 1 r ↔ s a r = h) ∧
          (∀ v : A, ∃! r, F a h r = q (other a) v r)) ∧
        (∀ a h k, h ∈ S → k ∈ S → h ≠ k → ∀ r, F a h r ≠ F a k r) ∧
        (∀ h k, h ∈ S → k ∈ S → ∃! r, F 0 h r = F 1 k r)
  exact ∀ (q : Shadow) (σ : R → R) (s : J → R → R),
    valid q → geometry q σ s →
      ∃ S : Finset R, S.card ≤ 4 ∧ (∀ h ∈ S, bigHome q h) ∧ ¬ liftOn q s S) := by
  subst f
  subst g
  exact close all
end Switch
