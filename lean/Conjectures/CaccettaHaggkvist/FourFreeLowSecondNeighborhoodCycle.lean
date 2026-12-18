import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Conjectures.CaccettaHaggkvist.FourFreeSymmetricSphereBound
import Conjectures.CaccettaHaggkvist.IndependenceGirthAndSinkPath

namespace LowSecond
open Finset
open scoped Classical

private lemma min_cycle_from_walk {W : Type} {B : W → W → Prop}
    (free : ∀ x, ¬ B x x) (h : ∃ n, 0 < n ∧ ∃ x, SinkPaths.Walk B n x x) :
    ∃ m, 2 ≤ m ∧ SinkPaths.Cycle B m := by
  let m := Nat.find h
  obtain ⟨hm, x, f, hf0, hfm, hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change f m = x at hfm
  change ∀ i < m, B (f i) (f (i + 1)) at hw
  have opt : ∀ y n, 0 < n → n < m → ¬ SinkPaths.Walk B n y y := by
    intro y n hn hnm w
    have := Nat.find_min' h ⟨hn, y, w⟩
    omega
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h0 := hw 0 hm
    rw [show 0 + 1 = m by omega, hfm, hf0] at h0
    exact free x h0
  have hdiff : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j hij hjm heq
    exact opt (f i) (j - i) (by omega) (by omega) (SinkPaths.diff hw hij hjm.le heq)
  refine ⟨m, hm2, fun i => f i.val, ?_, ?_⟩
  · intro i j heq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact False.elim (hdiff _ _ hlt j.isLt heq)
    · exact he
    · exact False.elim (hdiff _ _ hgt i.isLt heq.symm)
  · intro i
    change B (f i.val) (f ((i.val + 1) % m))
    have hstep := hw i.val i.isLt
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      exact hstep
    · have heq : i.val + 1 = m := by omega
      rw [heq, hfm] at hstep
      rw [heq, Nat.mod_self, hf0]
      exact hstep

end LowSecond

theorem Conjectures.CaccettaHaggkvist.FourFreeLowSecondNeighborhoodCycle : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let OutTwo : Rel → V → Finset V := fun A v =>
      Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let FourFree : Rel → Prop := fun A =>
      (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ ¬ Cycle A 4
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepLe : Rel → ℕ → Prop := fun A a =>
      ∀ S : Finset V, IndepSet A S → S.card ≤ a
    let OutCycle567 : Rel → V → Prop := fun A v =>
      ∃ m, 5 ≤ m ∧ m ≤ 7 ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ∀ A r, FourFree A → Prem A r → IndepLe A 3 → Fintype.card V ≤ 4 * r →
      ∃ v0, (OutTwo A v0).card < r ∧ OutCycle567 A v0) := by
  classical
  intro V _ _
  dsimp only
  intro A r hff prem ind hcard
  have hsphere := (Conjectures.CaccettaHaggkvist.FourFreeSymmetricSphereBound V A hff).1
  dsimp only at hsphere
  have hv0_ex : ∃ v0 : V,
      (Finset.univ.filter (fun w => w ≠ v0 ∧ ¬ A v0 w ∧ ∃ u, A v0 u ∧ A u w)).card < r := by
    by_contra hall
    have hall' : ∀ v : V, r ≤ (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)).card :=
      fun v => not_lt.mp (fun hlt => hall ⟨v, hlt⟩)
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => prem.2.2 v)
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hall' v)
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h1 h2
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hmul : Fintype.card V * (4 * r + 1) ≤ Fintype.card V * Fintype.card V := by
      have : Fintype.card V * (4 * r + 1) = Fintype.card V + 2 * (Fintype.card V * r) + 2 * (Fintype.card V * r) := by
        ring
      omega
    have hle := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  obtain ⟨v0, hv0⟩ := hv0_ex
  refine ⟨v0, hv0, ?_⟩
  let W := {x : V // A v0 x}
  let B : W → W → Prop := fun x y => A x.val y.val
  have hcyc : ∃ n, 0 < n ∧ ∃ x : W, SinkPaths.Walk B n x x := by
    by_contra hacyc
    have hacyc' : ∀ x : W, ∀ n, 0 < n → ¬ SinkPaths.Walk B n x x :=
      fun x n hn hw => hacyc ⟨n, hn, x, hw⟩
    have houtne : (Finset.univ.filter (A v0)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 v0))
    obtain ⟨u0, hu0⟩ := houtne
    have hvu0 : A v0 u0 := (Finset.mem_filter.mp hu0).2
    obtain ⟨_, u, _, hsink⟩ := SinkPaths.sink hacyc' ⟨u0, hvu0⟩
    have hsub : Finset.univ.filter (A u.val) ⊆
        Finset.univ.filter (fun w => w ≠ v0 ∧ ¬ A v0 w ∧ ∃ t, A v0 t ∧ A t w) := by
      intro w hw
      have huw : A u.val w := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, u.val, u.property, huw⟩
      · intro hwv
        rw [hwv] at huw
        have hne : v0 ≠ u.val := fun he => prem.2.1 v0 (by have hp := u.property; rwa [← he] at hp)
        refine hff.2.1 ⟨![v0, u.val], ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i
          fin_cases i
          · simpa using u.property
          · simpa using huw
      · intro hvw
        exact hsink ⟨w, hvw⟩ huw
    have hc1 : r ≤ (Finset.univ.filter (A u.val)).card := prem.2.2 u.val
    have hc2 := Finset.card_le_card hsub
    omega
  have hindB : SinkPaths.IndepLe B 3 := by
    intro S hS
    let T := S.image (fun x : W => x.val)
    have hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ A x y := by
      intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hS a ha b hb (fun he => hne (congrArg Subtype.val he))
    have hc := ind T hT
    rwa [Finset.card_image_of_injective S Subtype.val_injective] at hc
  obtain ⟨m, hm2, hm7, f, hfinj, hfstep⟩ :=
    SinkPaths.smallCycle (fun x => prem.2.1 x.val) hindB
      (LowSecond.min_cycle_from_walk (fun x => prem.2.1 x.val) hcyc)
  let g : Fin m → V := fun i => (f i).val
  have hginj : Function.Injective g := fun i j heq => hfinj (Subtype.ext heq)
  have hgstep : ∀ i, A (g i) (g ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := hfstep
  have hm5 : 5 ≤ m := by
    by_contra hlt
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hff.2.1 ⟨g, hginj, hgstep⟩
    · exact hff.2.2.1 ⟨g, hginj, hgstep⟩
    · exact hff.2.2.2 ⟨g, hginj, hgstep⟩
  exact ⟨m, hm5, by omega, g, hginj, fun i => (f i).property, hgstep⟩
