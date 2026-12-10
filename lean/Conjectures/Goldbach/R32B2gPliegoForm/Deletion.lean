import Mathlib

/-!
The deletion step (P7, deterministic part): removing from `S` the largest element of every
configuration of `g + 1` representations of a common sum leaves a `B₂[g]` set.
-/

namespace PliegoDeletion

open Finset

/-- Unordered representations `m = a + b`, `a ≤ b`, with `a, b ∈ S` (the form of the statement). -/
def reps (m : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Icc 0 m ×ˢ Icc 0 m).filter (fun x => x.1 ≤ x.2 ∧ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 + x.2 = m)

/-- The elements of a family of pairs. -/
def elems (P : Finset (ℕ × ℕ)) : Finset ℕ := P.biUnion (fun q => {q.1, q.2})

/-- `y` is the largest element of some configuration of `g + 1` representations in `S`. -/
def IsTop (g : ℕ) (S : Finset ℕ) (y : ℕ) : Prop :=
  ∃ m ∈ range (2 * y + 1), ∃ P ∈ (reps m S).powersetCard (g + 1),
    (∀ q ∈ P, q.2 ≤ y) ∧ ∃ q ∈ P, q.2 = y

/-- The deleted elements. -/
noncomputable def del (g : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical exact S.filter (IsTop g S)

/-- The cleaned set. -/
noncomputable def clean (g : ℕ) (S : Finset ℕ) : Finset ℕ := S \ del g S

lemma reps_mono {m : ℕ} {S S' : Finset ℕ} (h : S ⊆ S') : reps m S ⊆ reps m S' := by
  intro x hx
  unfold reps at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1, h hx.2.2.1, h hx.2.2.2.1, hx.2.2.2.2⟩

lemma mem_reps {m : ℕ} {S : Finset ℕ} {x : ℕ × ℕ} :
    x ∈ reps m S ↔ x.1 ≤ x.2 ∧ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 + x.2 = m := by
  unfold reps
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩, h⟩

lemma clean_subset (g : ℕ) (S : Finset ℕ) : clean g S ⊆ S := Finset.sdiff_subset

/-- **The cleaned set is `B₂[g]`.** -/
theorem card_reps_clean_le (g : ℕ) (S : Finset ℕ) (m : ℕ) : (reps m (clean g S)).card ≤ g := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq (show g + 1 ≤ (reps m (clean g S)).card
    by omega)
  have hPne : P.Nonempty := by rw [← Finset.card_pos, hPc]; exact Nat.succ_pos g
  obtain ⟨q0, hq0, hmax⟩ := Finset.exists_max_image P (fun q => q.2) hPne
  have hq0' := mem_reps.mp (hPsub hq0)
  set y := q0.2
  have hyC : y ∈ clean g S := hq0'.2.2.1
  have hyS : y ∈ S := clean_subset g S hyC
  have htop : IsTop g S y := by
    refine ⟨m, Finset.mem_range.mpr (by omega), P, ?_, hmax, q0, hq0, rfl⟩
    rw [Finset.mem_powersetCard]
    exact ⟨hPsub.trans (reps_mono (clean_subset g S)), hPc⟩
  have hyD : y ∈ del g S := by
    unfold del
    exact Finset.mem_filter.mpr ⟨hyS, htop⟩
  unfold clean at hyC
  exact (Finset.mem_sdiff.mp hyC).2 hyD

/-- A deleted element is the top of a configuration whose elements lie in `S` below it. -/
theorem exists_config_of_mem_del {g : ℕ} {S : Finset ℕ} {y : ℕ} (hy : y ∈ del g S) :
    ∃ m ≤ 2 * y, ∃ P ∈ (reps m S).powersetCard (g + 1),
      y ∈ elems P ∧ elems P ⊆ S ∧ ∀ x ∈ elems P, x ≤ y := by
  classical
  unfold del at hy
  rw [Finset.mem_filter] at hy
  obtain ⟨m, hm, P, hP, hle, q, hq, hqy⟩ := hy.2
  refine ⟨m, by rw [Finset.mem_range] at hm; omega, P, hP, ?_, ?_, ?_⟩
  · unfold elems
    rw [Finset.mem_biUnion]
    exact ⟨q, hq, by rw [← hqy]; simp⟩
  · intro x hx
    unfold elems at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨q', hq', hx⟩ := hx
    have := mem_reps.mp ((Finset.mem_powersetCard.mp hP).1 hq')
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact this.2.1
    · exact this.2.2.1
  · intro x hx
    unfold elems at hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨q', hq', hx⟩ := hx
    have h1 := mem_reps.mp ((Finset.mem_powersetCard.mp hP).1 hq')
    have h2 := hle q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega

/-- A subset of `S` avoiding the deleted elements survives. -/
lemma subset_clean {g : ℕ} {S T : Finset ℕ} (hT : T ⊆ S) (hD : Disjoint T (del g S)) :
    T ⊆ clean g S := by
  intro x hx
  unfold clean
  exact Finset.mem_sdiff.mpr ⟨hT hx, Finset.disjoint_left.mp hD hx⟩

end PliegoDeletion
