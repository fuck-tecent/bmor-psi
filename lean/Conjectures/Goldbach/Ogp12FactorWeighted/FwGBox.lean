import Conjectures.Goldbach.Ogp12FactorWeighted.FwGCrt
import Conjectures.Goldbach.Ogp12FiWeighted.Determinants

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux

variable {q a : ℕ} {S : Finset Pt} {B : ℝ}

def Box (S : Finset Pt) (B : ℝ) : Prop :=
  ∀ w ∈ S, |(w.1 : ℝ)| ≤ B ∧ |(w.2 : ℝ)| ≤ B

def Circle (S : Finset Pt) (q a : ℕ) : Prop :=
  ∀ w ∈ S, norm w ≡ a [ZMOD (q : ℤ)]

def liftCost (q : ℕ) (B : ℝ) := 2 * B / (q : ℝ) + 1

def boxCost (q : ℕ) (B : ℝ) := tau q ^ 2 * liftCost q B ^ 2

lemma image_fibres {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → β) (C : ℝ)
    (h : ∀ v ∈ T.image f, ((T.filter fun z => f z = v).card : ℝ) ≤ C) :
    (T.card : ℝ) ≤ C * (T.image f).card := by
  rw [card_eq_sum_card_image f T, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma lift_bound (hq : 0 < q) (hb : 0 ≤ B) (f : Pt → ℤ)
    (hf : ∀ z ∈ S, |(f z : ℝ)| ≤ B)
    (he : ∀ z ∈ S, ∀ w ∈ S, f z ≡ f w [ZMOD (q : ℤ)]) :
    ((S.image f).card : ℝ) ≤ liftCost q B := by
  have hh := card_mod_spacing S f (by positivity : (0 : ℤ) < q) hb hf he
  push_cast at hh
  unfold liftCost
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma point_lifts (hq : 0 < q) (hb : 0 ≤ B) (h : Box S B)
    (he : ∀ z ∈ S, ∀ w ∈ S, red q z = red q w) :
    (S.card : ℝ) ≤ liftCost q B ^ 2 := by
  have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul
    (lift_bound hq hb _ (fun z hz => (h z hz).1)
      (fun z hz w hw => (red_iff.mp (he z hz w hw)).1))
    (lift_bound hq hb _ (fun z hz => (h z hz).2)
      (fun z hz w hw => (red_iff.mp (he z hz w hw)).2))
    (by positivity) (by unfold liftCost; positivity)

lemma box_bound (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a)
    (u : Pt) (b : ℤ) (hd : ∀ z ∈ S, 2 * dot u z ≡ b [ZMOD (q : ℤ)]) :
    (S.card : ℝ) ≤ boxCost q B * g q u := by
  have hr := red_bound hq hs ha u b S (fun z hz => ⟨hc z hz,hd z hz⟩)
  refine (image_fibres S (red q) (liftCost q B ^ 2) ?_).trans
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (sq_nonneg _)).trans_eq ?_)
  · intro v _
    exact point_lifts hq hb (fun z hz => h z (mem_filter.mp hz).1)
      (fun z hz w hw => (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  · unfold boxCost tau
    push_cast
    ring

lemma row_bound (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) (t : ℤ)
    (ht : ∀ z ∈ S, z.1 = t) : (S.card : ℝ) ≤ boxCost q B := by
  simpa [g] using box_bound hq hs ha hb h hc (1,0) (2 * t) (by
    intro z hz
    simp [dot, ht z hz])

lemma pair_bound (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) (v : Pt)
    (hv : ∀ z ∈ S, norm (v + z) ≡ a [ZMOD (q : ℤ)]) :
    (S.card : ℝ) ≤ boxCost q B * g q v := by
  refine box_bound hq hs ha hb h hc v (-norm v) ?_
  intro z hz
  have ho : 2 * dot v z = norm (v + z) - norm z - norm v := by
    simp only [dot,norm,Prod.fst_add,Prod.snd_add]
    ring
  rw [ho]
  simpa using ((hv z hz).sub (hc z hz)).sub (Int.ModEq.refl (n := (q : ℤ)) (norm v))

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
