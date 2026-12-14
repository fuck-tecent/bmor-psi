import Conjectures.Vizing.CorrelatedSamplingOnLimitedSets.Weights

open Finset
open scoped Classical

namespace LimitedRows

private theorem full_pair {V : Type} [DecidableEq V] {x y : V} (h : x ≠ y)
    {K : Finset V} (hc : K.card ≤ 2) (hx : x ∈ K) (hy : y ∈ K) : K = {x,y} := by
  symm
  exact Finset.eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy])
    (by simpa [h] using hc)

private theorem choose_marks {V : Type} [Nonempty V] [DecidableEq V]
    (S : Finset V) (K : V → Finset V) (hs : ∀ x ∈ S, x ∈ K x)
    (hK : ∀ x, (K x).card ≤ 2) :
    ∃ marks : V → Fin 3, (∀ i, marks i ≠ 0) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → K i = K j → marks i ≠ marks j) := by
  let head (A : Finset V) := if h : A.Nonempty then h.choose else Classical.arbitrary V
  let a (i : V) : Fin 3 := if i = head (K i) then 1 else 2
  refine ⟨a, fun i => by unfold a; split <;> decide, ?_⟩
  intro i hi j hj ne eq
  have hf := full_pair ne (hK i) (hs i hi) (eq.symm ▸ hs j hj)
  have hn : (K i).Nonempty := ⟨i, hs i hi⟩
  have hm : head (K i) ∈ K i := by simpa only [head, dite_eq_left hn] using hn.choose_spec
  have hp : head (K i) = i ∨ head (K i) = j := by
    exact mem_insert.mp (show head (K i) ∈ {i,j} by rw [← hf]; exact hm) |>.imp_right
      mem_singleton.mp
  unfold a
  rw [← eq]
  rcases hp with rfl' | rfl'
  · rw [rfl', ite_eq_left rfl, ite_eq_right ne.symm]
    decide
  · rw [rfl', ite_eq_right ne, ite_eq_left rfl]
    decide

private theorem complement {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∑ f, w f = 1)
    (p q : Ω → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ f, p f ↔ ¬ q f) :
    (∑ f, if p f then w f else 0) = 1 - ∑ f, if q f then w f else 0 := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← hw]
  refine sum_congr rfl fun f _ => ?_
  by_cases hq : q f <;> simp [h, hq]

set_option maxHeartbeats 750000 in
/-- Use the same coordinate for both endpoints of each induced edge.
A paired coordinate can exclude at most one endpoint. -/
theorem sample {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (N : V → Finset V) (hn : ∀ x, x ∈ N x)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (S : Finset V) (hK : ∀ x, (S ∩ N x).card ≤ 2)
    {θ : ℝ} (hθ : 1/2 ≤ θ) (h1 : θ ≤ 1) :
    ∃ (P : (Finset V → Fin 3) → Finset V) (w : (Finset V → Fin 3) → ℝ),
    (∀ f, 0 ≤ w f) ∧ (∑ f, w f) = 1 ∧
    (∀ i, (∑ f, if i ∈ P f then w f else 0) = if i ∈ S then θ else 0) ∧
    ∀ x, θ * (2-θ) * ((S ∩ N x).card : ℝ) +
        (if x ∈ S then min (θ^2) (2*(1-θ)^2) else 0) ≤
      2 * (∑ f, if x ∈ (P f).biUnion N then w f else 0) := by
  let K (x : V) := S ∩ N x
  have hs : ∀ x ∈ S, x ∈ K x := fun x hx => mem_inter.mpr ⟨hx, hn x⟩
  obtain ⟨a, ha, hdiff⟩ := choose_marks S K hs hK
  obtain ⟨w, hw0, hw, hm, hd⟩ := weights (Finset V) hθ h1
  let P (f : Finset V → Fin 3) := S.filter fun i => f (K i) ≠ a i
  refine ⟨P, w, hw0, hw, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, complement hw (fun f => i ∈ P f) (fun f => f (K i) = a i)
        (fun f => by simp [P, hi]), hm _ _ (ha i)]
      ring
    simp [P, hi]
  intro x
  change θ * (2-θ) * ((K x).card : ℝ) + _ ≤ _
  have hcov (f : Finset V → Fin 3) :
      x ∈ (P f).biUnion N ↔ ¬(∀ i ∈ K x, f (K i) = a i) := by
    rw [mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩ he
      exact (mem_filter.mp hi).2 (he i (mem_inter.mpr
        ⟨(mem_filter.mp hi).1, (hsym x i).mp hx⟩))
    · intro he
      push Not at he
      obtain ⟨i, hi, ne⟩ := he
      exact ⟨i, mem_filter.mpr ⟨(mem_inter.mp hi).1, ne⟩, (hsym i x).mp (mem_inter.mp hi).2⟩
  have heq : (∑ f, if x ∈ (P f).biUnion N then w f else 0) =
      1 - ∑ f, if ∀ i ∈ K x, f (K i) = a i then w f else 0 :=
    complement hw _ _ hcov
  rw [heq]
  have hlim : (K x).card ≤ 2 := hK x
  have hkey : ∀ i ∈ K x, x ∈ S → K i = K x := by
    intro i hi hx
    by_cases hxi : x = i
    · rw [hxi]
    have hx' : x ∈ K i := mem_inter.mpr ⟨hx, (hsym i x).mp (mem_inter.mp hi).2⟩
    exact (full_pair hxi (hK i) hx' (hs i (mem_inter.mp hi).1)).trans
      (full_pair hxi hlim (hs x hx) hi).symm
  have casesK : (K x).card = 0 ∨ (K x).card = 1 ∨ (K x).card = 2 := by omega
  rcases casesK with h | h | h
  · have h0 := card_eq_zero.mp h
    have hx : x ∉ S := fun hx => by simpa [h0] using hs x hx
    simp [h0, hx, hw]
  · obtain ⟨i, hi⟩ := card_eq_one.mp h
    simp only [hi, card_singleton, Nat.cast_one, mem_singleton, forall_eq, hm _ _ (ha _)]
    split
    · linarith [min_le_left (θ^2) (2*(1-θ)^2)]
    · nlinarith [sq_nonneg θ]
  · obtain ⟨i, j, ne, hij⟩ := card_eq_two.mp h
    have hi : i ∈ K x := by simp [hij]
    have hj : j ∈ K x := by simp [hij]
    rw [h]
    simp only [Nat.cast_ofNat, hij, forall_mem_insert, mem_singleton, forall_eq]
    by_cases he : K i = K j
    · have neq := hdiff i (mem_inter.mp hi).1 j (mem_inter.mp hj).1 ne he
      have hempty : (∑ f, if f (K i) = a i ∧ f (K j) = a j then w f else 0) = 0 := by
        refine sum_eq_zero fun f _ => ite_eq_right ?_
        exact fun h => neq (h.1.symm.trans ((congrArg f he).trans h.2))
      rw [hempty]
      split
      · linarith [min_le_right (θ^2) (2*(1-θ)^2)]
      · nlinarith [sq_nonneg (1-θ)]
    · have hx : x ∉ S := fun hx => he ((hkey i hi hx).trans (hkey j hj hx).symm)
      rw [ite_eq_right hx, hd _ _ he _ _ (ha i) (ha j)]
      linarith

end LimitedRows
