import Mathlib
import Conjectures.CaccettaHaggkvist.StrictEncoding

theorem Conjectures.CaccettaHaggkvist.ShortCycleEndpoint : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (((∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    (∀ B, Avoid B → ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → ∃ i, 0 < z i ∧ Act B z i ≤ 0))) → ∀ A r, Prem A r → k = (Fintype.card V + r - 1) / r → Target A r)) := by
  classical
  intro k V _ _ Rel Out Cycle Prem Target weighted A r prem eq
  by_contra fail
  obtain ⟨_,W,inst,inh,B,avoid,z,positive,strict⟩ :=
    Conjectures.CaccettaHaggkvist.StrictEncoding k V A r prem eq fail
  let _ := inst
  let _ := inh
  have total : 0 < ∑ i, z i :=
    Finset.sum_pos (fun i _ => positive i) Finset.univ_nonempty
  obtain ⟨i,_,low⟩ := weighted W B avoid z (fun i => (positive i).le) total
  exact (strict i).not_ge low
