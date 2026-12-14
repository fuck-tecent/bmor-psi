import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Interval
import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Defs

open Finset
namespace Sparse

private def cell (D : Finset ℕ) (f : ℕ → ℕ) (a : ZMod 5) (b : ZMod 7) :=
  (D.filter fun p => (f p : ZMod 5) = a ∧ (f p : ZMod 7) = b)

private lemma cells (D : Finset ℕ) (f : ℕ → ℕ) :
    ∑ a : ZMod 5, ∑ b : ZMod 7, ((cell D f a b).card : ℝ) = D.card := by
  have h : ∀ a : ZMod 5, (∑ b : ZMod 7, (cell D f a b).card) =
      (D.filter fun p => (f p : ZMod 5) = a).card := by
    intro a
    simpa only [cell, filter_filter, mem_univ, and_true, filter_true] using
      (sum_card_fiberwise_eq_card_filter (D.filter fun p => (f p : ZMod 5) = a)
        univ fun p => (f p : ZMod 7))
  have g : (∑ a : ZMod 5, ∑ b : ZMod 7, (cell D f a b).card) = D.card := by
    simp_rw [h]
    simpa using sum_card_fiberwise_eq_card_filter D univ (fun p => (f p : ZMod 5))
  exact_mod_cast g

private lemma smallClass (A : Finset ℕ) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ 2 * (A.filter fun p => p % 3=r).card ≤ A.card := by
  have h := card_filter_add_card_filter_not (s:=A) (fun p => p % 3=1)
  have h2 : (A.filter fun p => p % 3=2).card ≤ (A.filter fun p => ¬p % 3=1).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm, by omega⟩
  by_cases h1 : 2 * (A.filter fun p => p % 3=1).card ≤ A.card
  · exact ⟨1, Or.inl rfl, h1⟩
  exact ⟨2, Or.inr rfl, by omega⟩

private lemma countCell (B W D : Finset ℕ) (a : ZMod 5) (b : ZMod 7)
    (h : ∀ n ∈ W, n ∈ cell D id a b ∨
      ∃ x ∈ B, ∃ y ∈ B, x + y = n ∧ (n : ZMod 5) = a ∧ (n : ZMod 7) = b) :
    2 * W.card ≤ F B a b + 2 * (cell D id a b).card +
      (cell B (fun p => p+p) a b).card := by
  let T := (B.product B).filter (fun p => (↑(p.1+p.2 : ℕ) : ZMod 5) = a ∧
      (↑(p.1+p.2 : ℕ) : ZMod 7) = b)
  let L := T.filter (fun p => p.1 ≤ p.2)
  let R := T.filter (fun p => p.2 ≤ p.1)
  let f := fun p : ℕ × ℕ => p.1+p.2
  have hcov : W ⊆ cell D id a b ∪ ((L.image f) ∩ (R.image f)) := by
    intro n hn
    apply mem_union.mpr
    rcases h n hn with he|⟨x,hx,y,hy,eq,h5,h7⟩
    · exact Or.inl he
    have hxy : (x,y) ∈ T := mem_filter.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩, by change (↑(x+y : ℕ) : ZMod 5)=a ∧ (↑(x+y : ℕ) : ZMod 7)=b; rw [eq]; exact ⟨h5,h7⟩⟩
    have hyx : (y,x) ∈ T := mem_filter.mpr
      ⟨mem_product.mpr ⟨hy,hx⟩, by change (↑(y+x : ℕ) : ZMod 5)=a ∧ (↑(y+x : ℕ) : ZMod 7)=b; rw [add_comm,eq]; exact ⟨h5,h7⟩⟩
    right
    rcases le_total x y with hl|hr
    · exact mem_inter.mpr ⟨mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hxy,hl⟩,eq⟩,
        mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨hyx,hl⟩,(add_comm y x).trans eq⟩⟩
    · exact mem_inter.mpr ⟨mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨hyx,hr⟩,(add_comm y x).trans eq⟩,
        mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨hxy,hr⟩,eq⟩⟩
  have hc := (card_le_card hcov).trans (card_union_le _ _)
  have hL : (L.image f ∩ R.image f).card ≤ L.card :=
    (card_le_card (inter_subset_left)).trans card_image_le
  have hR : (L.image f ∩ R.image f).card ≤ R.card :=
    (card_le_card (inter_subset_right)).trans card_image_le
  have hu : (L ∪ R).card ≤ T.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hd : (L ∩ R).card ≤ (cell B (fun p => p+p) a b).card := by
    refine le_trans ?_ (card_image_le (f:=fun p : ℕ => (p,p)))
    apply card_le_card
    rintro ⟨x,y⟩ hxy
    obtain ⟨ht,h1⟩ := mem_filter.mp (mem_inter.mp hxy).1
    have h2 := (mem_filter.mp (mem_inter.mp hxy).2).2
    have he : x=y := le_antisymm h1 h2
    subst y
    exact mem_image.mpr ⟨x, mem_filter.mpr
      ⟨(mem_product.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩, rfl⟩
  have hsum := card_union_add_card_inter L R
  change _ ≤ T.card + _ + _
  omega

private lemma avoid {p : ℕ} (hp : p.Prime) (h : 16 < p) :
    p % 3 ≠ 0 ∧ (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0 := by
  have hm (k : ℕ) (h1 : 1 < k) (h2 : k ≤ 7) : ¬ k ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  refine ⟨fun ht => hm 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero ht), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hm 5 (by decide) (by decide)
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hm 7 (by decide) (by decide)

theorem sieve (X : ℕ) (hx : 16 ≤ X) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ X < p ∧ p ≤ 2*X) :
    let sums := (A.product A).image (fun pq => pq.1 + pq.2)
    let exceptions := (Finset.range (4*X+1)).filter (fun N =>
      Even N ∧ 5*X ≤ 2*N ∧ 2*N ≤ 7*X ∧ N ∉ sums)
    ∃ B : Finset ℕ, 2*B.card ≤ A.card ∧
      (∀ p ∈ B, (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0) ∧
      ∃ err : ZMod 5 → ZMod 7 → ℝ, (∀ a b, 0 ≤ err a b) ∧
      (∑ a, ∑ b, err a b) ≤ 2*(exceptions.card:ℝ)+B.card ∧
      ∀ a b, (X:ℝ)/105-2 ≤ F B a b + err a b := by
  intro sums exceptions
  obtain ⟨r,hr,hsmall⟩ := smallClass A
  let B := A.filter fun p => p % 3=r
  have hp (p : ℕ) (h : p ∈ A) := avoid (hA p h).1 (hx.trans_lt (hA p h).2.1)
  refine ⟨B,hsmall,fun p h => (hp p (mem_filter.mp h).1).2,
    fun a b => 2*((cell exceptions id a b).card:ℝ) +
      ((cell B (fun p => p+p) a b).card:ℝ), ?_, ?_, ?_⟩
  · intro a b
    positivity
  · simp only [sum_add_distrib, ← mul_sum, cells]
    exact le_rfl
  intro a b
  let W := (Finset.range (4*X+1)).filter (fun N =>
    Even N ∧ 5*X ≤ 2*N ∧ 2*N ≤ 7*X ∧ N % 3 = (2*r) % 3 ∧
    (N : ZMod 5) = a ∧ (N : ZMod 7) = b)
  have hw : X ≤ 210 * (W.card+1) := interval X r hx hr a b
  have hc : 2 * W.card ≤ F B a b + 2 * (cell exceptions id a b).card +
      (cell B (fun p => p+p) a b).card := by
    apply countCell
    intro n hn
    obtain ⟨hmem,he,hlo,hhi,hrn,h5,h7⟩ := mem_filter.mp hn
    by_cases hg : n ∈ sums
    · obtain ⟨⟨x,y⟩,hxy,heq⟩ := mem_image.mp hg
      obtain ⟨hxA,hyA⟩ := mem_product.mp hxy
      have h3x : x % 3 ≠ 0 := (hp x hxA).1
      have h3y : y % 3 ≠ 0 := (hp y hyA).1
      change x+y=n at heq
      have hc3 : x % 3=r ∧ y % 3=r := by omega
      exact Or.inr ⟨x,mem_filter.mpr ⟨hxA,hc3.1⟩,y,
        mem_filter.mpr ⟨hyA,hc3.2⟩,heq,h5,h7⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,he,hlo,hhi,hg⟩,h5,h7⟩)
  have hw' : (X:ℝ) ≤ 210 * ((W.card:ℝ)+1) := by exact_mod_cast hw
  have hc' : 2 * (W.card:ℝ) ≤ (F B a b:ℝ) + 2 * ((cell exceptions id a b).card:ℝ) +
      ((cell B (fun p => p+p) a b).card:ℝ) := by exact_mod_cast hc
  linarith only [hw',hc']

end Sparse

