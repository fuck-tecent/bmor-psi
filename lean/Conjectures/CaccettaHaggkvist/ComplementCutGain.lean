import Mathlib

noncomputable section
namespace T346
open Finset
lemma proper {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (N : V → Finset V)
    (atom : ∀ z : V → ℚ, (∀ i, 0 ≤ z i) → 0 < ∑ i, z i →
      (∀ i, 0 < z i → 0 < (k : ℚ) * (∑ j ∈ N i, z j) - ∑ j, z j) → ∀ i, 0 < z i)
    (x : V → ℚ) (hx : ∀ i, 0 < x i)
    (S : Finset V) (ne : S.Nonempty) (p : V) (hp : p ∉ S) :
    ∃ i ∈ S, (k : ℚ) * (∑ j ∈ S ∩ N i, x j) ≤ ∑ j ∈ S, x j := by
  by_contra! bad
  let z := fun i => if i ∈ S then x i else 0
  have hz (i) : 0 ≤ z i := by
    unfold z
    split
    · exact (hx i).le
    · exact le_rfl
  have zz : ∑ i, z i = ∑ i ∈ S, x i := by
    unfold z
    rw [← sum_filter]
    simp
  have pos : 0 < ∑ i, z i := zz.symm ▸ sum_pos (fun i _ => hx i) ne
  have atp := atom z hz pos (by
    intro i hi
    have is : i ∈ S := by
      by_contra nh
      simp [z,nh] at hi
    have hit : ∑ j ∈ N i, z j = ∑ j ∈ S ∩ N i, x j := by
      have eq : (N i).filter (fun j => j ∈ S) = S ∩ N i := by
        ext j
        simp only [mem_filter, mem_inter, and_comm]
      unfold z
      rw [← sum_filter,eq]
    rw [zz,hit]
    exact sub_pos.mpr (bad i is)) p
  simp [z,hp] at atp

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Atomic A → Flat A x → Cuts A x)
) := by
  classical
  intro k V inst ne Rel Out Vec Mass Tot Hit Act Atomic Flat Cuts hk A x atom flat S hs ht
  let R := univ \ S
  have nr : R.Nonempty := by
    by_contra bad
    apply ht
    apply eq_univ_of_forall
    intro i
    by_contra n
    exact bad ⟨i,mem_sdiff.mpr ⟨mem_univ _,n⟩⟩
  obtain ⟨p,hp⟩ := hs
  have pr : p ∉ R := fun h => (mem_sdiff.mp h).2 hp
  obtain ⟨v,hv,low⟩ := proper k (Out A) atom x flat.1 R nr p pr
  refine ⟨v,(mem_sdiff.mp hv).2,?_⟩
  have eq : Out A v \ (S ∩ Out A v) = R ∩ Out A v := by
    ext i
    simp only [R, mem_sdiff, mem_inter, mem_univ]
    tauto
  have row : Mass x (R ∩ Out A v) + Mass x (S ∩ Out A v) = Hit A x v := by
    rw [← eq]
    exact sum_sdiff (show S ∩ Out A v ⊆ Out A v from inter_subset_right)
  have total : Mass x R + Mass x S = Tot x := sum_sdiff (subset_univ S)
  have e : (k : ℚ) * Hit A x v - Tot x = 1 := flat.2 v
  change (k : ℚ) * Mass x (R ∩ Out A v) ≤ Mass x R at low
  rw [← row, mul_add, ← total] at e
  linarith

end T346
end

theorem Conjectures.CaccettaHaggkvist.ComplementCutGain : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Atomic A → Flat A x → Cuts A x)
) := by
  classical
  exact T346.bound
