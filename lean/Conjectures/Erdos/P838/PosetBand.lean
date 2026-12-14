import Conjectures.Erdos.P838.PosetOptimal
import Conjectures.Erdos.P838.PosetIntervals

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*} {s : Finset α} {R : α → α → Prop} {π a : α → ℝ}

def pushLaw (s : Finset α) (π : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ i ∈ s.filter (fun i => f i = b), π i

theorem IsLaw.project (hπ : IsLaw s π) (f : α → β) : IsLaw (s.image f) (pushLaw s π f) := by
  constructor
  · intro b hb
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hb
    exact Finset.sum_pos (fun j hj => hπ.pos j (Finset.mem_filter.mp hj).1)
      ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  · unfold pushLaw
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi), hπ.total]

theorem cost_pushLaw (f : α → β) (b : β → ℝ) :
    cost (s.image f) (pushLaw s π f) b = cost s π (b ∘ f) := by
  unfold cost pushLaw
  simp_rw [Finset.sum_mul]
  have he : ∀ j ∈ s.image f, (∑ i ∈ s.filter (fun i => f i = j), π i * -Real.log (b j)) =
      ∑ i ∈ s.filter (fun i => f i = j), π i * -Real.log ((b ∘ f) i) := by
    intro j _
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Function.comp_apply, (Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl he, Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi)]

theorem cost_minimal_project {S : β → β → Prop} {b : β → ℝ} {q : Finset β → ℝ}
    (f : α → β) (hπ : IsLaw s π) (ha : Feasible s R a)
    (h : OptimalLaw (s.image f) S (pushLaw s π f) b q)
    (hrel : ∀ i ∈ s, ∀ j ∈ s, S (f i) (f j) → R i j) :
    cost (s.image f) (pushLaw s π f) b ≤ cost s π a := by
  have rep_exists (j : β) (hj : j ∈ s.image f) :
      ∃ i ∈ s, f i = j ∧ ∀ k ∈ s, f k = j → a k ≤ a i := by
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hj
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (s.filter (fun i => f i = j)) a
      ⟨k, Finset.mem_filter.mpr ⟨hk, he⟩⟩
    exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2,
      fun k hk hkj => hm k (Finset.mem_filter.mpr ⟨hk, hkj⟩)⟩
  have hz : Nonempty α := ⟨hπ.nonempty.choose⟩
  let rep (j : β) : α := if hj : j ∈ s.image f then (rep_exists j hj).choose else Classical.choice hz
  have hrep (j : β) (hj : j ∈ s.image f) :
      rep j ∈ s ∧ f (rep j) = j ∧ ∀ k ∈ s, f k = j → a k ≤ a (rep j) := by
    rw [show rep j = (rep_exists j hj).choose from dite_eq_left hj]
    exact (rep_exists j hj).choose_spec
  have hfeas : Feasible (s.image f) S (a ∘ rep) := by
    refine ⟨fun j hj => ha.pos (rep j) (hrep j hj).1, ?_⟩
    intro C hC
    obtain ⟨hsub, hpair⟩ := mem_chains.mp hC
    have hinj : Set.InjOn rep (C : Set β) := by
      intro i hi j hj he
      simpa [(hrep i (hsub hi)).2.1, (hrep j (hsub hj)).2.1] using congrArg f he
    have hC' : C.image rep ∈ chains s R := by
      refine mem_chains.mpr ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (hrep j (hsub hj)).1
      · intro i hi j hj hne
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        have hk' := hrep k (hsub hk)
        have hl' := hrep l (hsub hl)
        rcases hpair hk hl (fun he => hne (congrArg rep he)) with hkl | hlk
        · exact Or.inl (hrel _ hk'.1 _ hl'.1 (by simpa [hk'.2.1, hl'.2.1] using hkl))
        · exact Or.inr (hrel _ hl'.1 _ hk'.1 (by simpa [hk'.2.1, hl'.2.1] using hlk))
    simpa only [Finset.sum_image hinj, Function.comp_apply] using ha.bound (C.image rep) hC'
  refine (h.minimal _ hfeas).trans ?_
  rw [cost_pushLaw]
  apply Finset.sum_le_sum
  intro i hi
  have hr := hrep (f i) (Finset.mem_image_of_mem f hi)
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (ha.pos i hi) (hr.2.2 i hi rfl))) (hπ.pos i hi).le

def comparableProb (s : Finset α) (R : α → α → Prop) (π : α → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if R i j ∨ R j i then π i * π j else 0

theorem neg_log_add_of_comparable (hR : StrictOn s R) (ha : Feasible s R a)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : R i j ∨ R j i) :
    2 * Real.log 2 ≤ -Real.log (a i) + -Real.log (a j) := by
  have hne : i ≠ j := by
    rintro rfl
    exact hij.elim (hR.1 i hi) (hR.1 i hi)
  have hC : ({i, j} : Finset α) ∈ chains s R := by
    refine mem_chains.mpr ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj), ?_⟩
    intro k hk l hl hkl
    change k ∈ ({i, j} : Finset α) at hk
    change l ∈ ({i, j} : Finset α) at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact (hkl rfl).elim
    · exact hij
    · exact hij.symm
    · exact (hkl rfl).elim
  have hs : a i + a j ≤ 1 := by simpa [Finset.sum_insert, hne] using ha.bound _ hC
  have hpi := ha.pos i hi
  have hpj := ha.pos j hj
  have hprod : a i * a j ≤ (2 : ℝ)⁻¹ * 2⁻¹ := by
    have h₁ := mul_le_mul hs hs (by linarith) (zero_le_one' ℝ)
    nlinarith [sq_nonneg (a i - a j)]
  have hlog := Real.log_le_log (mul_pos hpi hpj) hprod
  rw [Real.log_mul hpi.ne' hpj.ne', Real.log_mul (by norm_num) (by norm_num), Real.log_inv] at hlog
  linarith

theorem comparableProb_mul_log_two_le_cost (hπ : IsLaw s π) (hR : StrictOn s R)
    (ha : Feasible s R a) : comparableProb s R π * Real.log 2 ≤ cost s π a := by
  have hbound (i j : α) (hi : i ∈ s) (hj : j ∈ s) :
      (if R i j ∨ R j i then π i * π j else 0) * (2 * Real.log 2) ≤
        π i * π j * (-Real.log (a i) + -Real.log (a j)) := by
    have hπij := mul_nonneg (hπ.pos i hi).le (hπ.pos j hj).le
    by_cases h : R i j ∨ R j i
    · simpa only [ite_eq_left h] using mul_le_mul_of_nonneg_left
        (neg_log_add_of_comparable hR ha hi hj h) hπij
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg hπij (add_nonneg (neg_nonneg.mpr (Real.log_nonpos (ha.pos i hi).le (ha.le_one hi)))
        (neg_nonneg.mpr (Real.log_nonpos (ha.pos j hj).le (ha.le_one hj))))
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hbound i j hi hj
  simp_rw [← Finset.sum_mul] at hsum
  have hr (i j : α) : π i * π j * (-Real.log (a i) + -Real.log (a j)) =
      (π i * -Real.log (a i)) * π j + π i * (π j * -Real.log (a j)) := by ring
  have hs : (∑ i ∈ s, ∑ j ∈ s, π i * π j * (-Real.log (a i) + -Real.log (a j))) = 2 * cost s π a := by
    simp only [hr, Finset.sum_add_distrib, ← Finset.mul_sum, hπ.total, mul_one, cost]
    rw [← Finset.sum_mul, hπ.total, one_mul]
    ring
  rw [hs] at hsum
  unfold comparableProb
  nlinarith

end Erdos838.Poset
