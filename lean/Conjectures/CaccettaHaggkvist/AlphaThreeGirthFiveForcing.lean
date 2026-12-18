import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Conjectures.CaccettaHaggkvist.HompeOddSinkTower

theorem Conjectures.CaccettaHaggkvist.AlphaThreeGirthFiveForcing : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepLe : Rel → ℕ → Prop := fun A a =>
      ∀ S : Finset V, IndepSet A S → S.card ≤ a
    ∀ A r, Prem A r → IndepLe A 3 → Fintype.card V ≤ 4 * r →
      Cycle A 2 ∨ Cycle A 3 ∨ Cycle A 4 ∨ Cycle A 5) := by
  classical
  intro V _ _
  dsimp only
  intro A r prem ind hcard
  by_contra hno
  have noCyc : ∀ m, 2 ≤ m → m ≤ 5 → ¬ OddTower.Cycle A m := by
    intro m hm1 hm2 hc
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hno (Or.inl hc)
    · exact hno (Or.inr (Or.inl hc))
    · exact hno (Or.inr (Or.inr (Or.inl hc)))
    · exact hno (Or.inr (Or.inr (Or.inr hc)))
  obtain ⟨v, _, hv⟩ := Finset.univ.exists_min_image (fun x => (OddTower.out A x).card) Finset.univ_nonempty
  let d := (OddTower.out A v).card
  have hrd : r ≤ d := prem.2.2 v
  have hsetup : OddTower.Setup A 3 d v :=
    ⟨lt_of_lt_of_le prem.1 hrd, by decide, prem.2.1, fun x => hv x (Finset.mem_univ x),
      rfl, ind, OddTower.none prem.2.1 noCyc⟩
  have hvol := OddTower.volume (k := 1) hsetup (by decide)
  have hle : (OddTower.deleted A (2 * 1 + 1) v).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega
