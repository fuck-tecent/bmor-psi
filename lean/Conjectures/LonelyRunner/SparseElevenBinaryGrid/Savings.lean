import Mathlib
open Finset
open scoped Classical
noncomputable section
namespace SGrid
abbrev Idx := Fin 11
variable {p : ℕ} [NeZero p]

-- This accounting adapts RankThree.saved_insert to arbitrary binary indicators.
def overlap (B : Idx → ZMod p → ℝ) (i : Idx) (J : Finset Idx) (l : ZMod p) : ℝ :=
  if B i l = 1 ∧ ∃ j ∈ J, B j l = 1 then 1 else 0

def rate (n : ℕ) : ℝ :=
  (n:ℝ) * (1/10 * (1/10) - 1/190*(1/10) - 1/190*(1/10))
   - (n.choose 2 : ℝ) * (31/4000)
def total (n : ℕ) := ∑ k ∈ range n, rate k

def cover (B : Idx → ZMod p → ℝ) (A : Finset Idx) (l : ZMod p) : ℝ :=
  if ∃ i ∈ A, B i l = 1 then 1 else 0

def saved (B : Idx → ZMod p → ℝ) (A : Finset Idx) : ℝ :=
  (∑ i ∈ A, ∑ l, B i l) - ∑ l, cover B A l

lemma saved_insert {B : Idx → ZMod p → ℝ} (bin : ∀ i l, B i l = 0 ∨ B i l = 1) {J A : Finset Idx}
    {i : Idx} (hi : i ∉ A) (hj : J ⊆ A) :
    (∑ l, overlap B i J l) + saved B A ≤ saved B (insert i A) := by
  have h (l : ZMod p) :
      overlap B i J l + cover B (insert i A) l ≤ B i l + cover B A l := by
    unfold overlap cover
    have he : (∃ j ∈ insert i A, B j l = 1) ↔
        B i l = 1 ∨ (∃ j ∈ A, B j l = 1) := by simp
    have hm : (∃ j ∈ J, B j l = 1) → ∃ j ∈ A, B j l = 1 := by
      rintro ⟨j,hj',hj''⟩
      exact ⟨j,hj hj',hj''⟩
    simp only [he]
    rcases bin i l with b|b
    · simp [b]
    · by_cases hc : ∃ j ∈ J, B j l = 1
      · simp [b,hc,hm hc]
      · simp [b,hc]; split <;> norm_num
  have hs := sum_le_sum (s := univ) (fun l _ => h l)
  rw [sum_add_distrib,sum_add_distrib] at hs
  unfold saved
  rw [sum_insert hi]
  linarith only [hs]

lemma fullSavings {B : Idx → ZMod p → ℝ} (bin : ∀ i l, B i l = 0 ∨ B i l = 1)
    {color : Idx → Fin 3} (hs : Function.Surjective color)
    (step : ∀ i (J : Finset Idx), i ∉ J → Set.InjOn color ↑(insert i J) →
      rate J.card * p ≤ ∑ l, overlap B i J l) :
    (401:ℝ)/4000*p ≤ saved B univ := by
  choose f hf using hs
  have hinj : Function.Injective f := Function.LeftInverse.injective hf
  let A := univ.image f
  have hc : A.card = 3 := by simp [A, card_image_of_injective _ hinj]
  have ha : Set.InjOn color ↑A := by
    intro i hi j hj eq
    obtain ⟨x,-,rfl⟩ := mem_image.mp hi
    obtain ⟨y,-,rfl⟩ := mem_image.mp hj
    rw [hf,hf] at eq
    exact congrArg f eq
  have initial (S : Finset Idx) (hS : Set.InjOn color ↑S) :
      total S.card * p ≤ saved B S := by
    induction S using Finset.induction_on with
    | empty => simp [total,saved,cover]
    | @insert i J hi ih =>
      have h := ih (hS.mono (by simp))
      rw [card_insert_of_notMem hi, total, sum_range_succ, add_mul, add_comm]
      exact (add_le_add (step i J hi hS) h).trans (saved_insert bin hi (Subset.refl J))
  have grow (T : Finset Idx) (ht : Disjoint T A) :
      total 3*p + (T.card:ℝ)*(rate 2*p) ≤ saved B (T ∪ A) := by
    induction T using Finset.induction_on with
    | empty => simpa [hc] using initial A ha
    | @insert i T hi ih =>
      rw [disjoint_insert_left] at ht
      let J := A.erase (f (color i))
      have hj : J ⊆ A := erase_subset _ _
      have h₀ : i ∉ T ∪ A := by simp [hi, ht.1]
      have hf' : f (color i) ∈ A := mem_image_of_mem _ (mem_univ _)
      have hc' : J.card = 2 := by unfold J; rw [card_erase_of_mem hf',hc]
      have hd (j : Idx) (h : j ∈ J) (e : color j = color i) : False :=
        (mem_erase.mp h).1 (ha (hj h) hf' (e.trans (hf _).symm))
      have hl : Set.InjOn color ↑(insert i J) := by
        intro x hx y hy e
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
        · rfl
        · exact (hd _ hy e.symm).elim
        · exact (hd _ hx e).elim
        · exact ha (hj hx) (hj hy) e
      have h₁ := step i J (fun h => ht.1 (hj h)) hl
      rw [hc'] at h₁
      have h₂ := saved_insert bin h₀ (show J ⊆ T ∪ A from hj.trans subset_union_right)
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, insert_union]
      linarith only [h₁,h₂,ih ht.2]
  have h := grow (univ \ A) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ A),card_sdiff_of_subset (subset_univ A),hc,
      card_univ, show Fintype.card Idx = 11 from rfl] at h
  norm_num [total, sum_range_succ, rate, Nat.choose] at h
  linarith only [h]
end SGrid
