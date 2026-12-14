import Mathlib

noncomputable section
namespace T344
open Finset
lemma restrictSum {V : Type} [Fintype V] (S : Finset V) (f : V → ℚ)
    (h : ∀ i, i ∉ S → f i = 0) : (∑ i : ↥S, f i.val) = ∑ i, f i := by
  refine (sum_subtype S (fun i => Iff.rfl) f).symm.trans ?_
  exact sum_subset (subset_univ S) (fun i _ hn => h i hn)

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    (∀ A, Avoid A → ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → (∃ i, z i = 0) → let n := Fintype.card V
      (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
    letI := inst
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (Fintype.card V < n ∧ ∃ B, Bad B)))
) := by
  classical
  intro k V inst ne Rel Out Walk Avoid Vec Mass Tot Hit Act A ha z hn tot good zero n
  let S := univ.filter (fun i => 0 < z i)
  have off (i : V) (hi : i ∉ S) : z i = 0 := by
    exact le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))) (hn i)
  have eq := restrictSum S z off
  have sn : S.Nonempty := by
    by_contra h
    have hz : ∀ i, z i = 0 := fun i => off i (fun hi => h ⟨i,hi⟩)
    change 0 < ∑ i, z i at tot
    simp [hz] at tot
  have size : Fintype.card ↥S < n := by
    obtain ⟨j,hj⟩ := zero
    have out : j ∉ S := by
      intro h
      exact (ne_of_gt (mem_filter.mp h).2) hj
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem out
  have hit (u : V) : (∑ i ∈ univ.filter (fun i : ↥S => A u i.val), z i.val) = Hit A z u := by
    change _ = ∑ i ∈ univ.filter (A u), z i
    rw [sum_filter, sum_filter]
    refine restrictSum S (fun i => if A u i then z i else 0) ?_
    intro i hi
    simp [off i hi]
  let B : ↥S → ↥S → Prop := fun i j => A i.val j.val
  refine ⟨↥S,inferInstance,sn.to_subtype,?_⟩
  dsimp only
  refine ⟨size,B,?_,fun i => z i.val,?_,?_⟩
  · rintro v m hp le ⟨f,a,b,hf⟩
    exact ha v.val m hp le ⟨fun i => (f i).val,congrArg Subtype.val a,congrArg Subtype.val b,hf⟩
  · exact fun i => (mem_filter.mp i.property).2
  · intro i
    change 0 < (k : ℚ) * (∑ j ∈ univ.filter (fun j : ↥S => A i.val j.val), z j.val) - ∑ j : ↥S, z j.val
    rw [hit,eq]
    exact good _ (mem_filter.mp i.property).2

end T344
end

theorem Conjectures.CaccettaHaggkvist.SupportRestriction : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    (∀ A, Avoid A → ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → (∃ i, z i = 0) → let n := Fintype.card V
      (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
    letI := inst
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (Fintype.card V < n ∧ ∃ B, Bad B)))
) := by
  classical
  exact T344.bound
