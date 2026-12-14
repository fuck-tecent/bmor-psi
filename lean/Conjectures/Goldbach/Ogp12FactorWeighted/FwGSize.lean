import Conjectures.Goldbach.Ogp12FactorWeighted.FwGGcd

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux

variable {q a : ℕ} {S : Finset Pt} {B : ℝ}

def dif (z : Pt × Pt) := z.1-z.2

def diffs (S : Finset Pt) := S.offDiag.image dif

def count (S : Finset Pt) (v : Pt) : ℝ := (S.offDiag.filter (fun z => dif z = v)).card

lemma sum_count (S : Finset Pt) (f : Pt → ℝ) :
    ∑ v ∈ diffs S, f v * count S v = ∑ z ∈ S.offDiag, f (dif z) := by
  have hm : ∀ z ∈ S.offDiag, dif z ∈ diffs S := fun z hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to hm (fun z => f (dif z))]
  refine sum_congr rfl fun v _ => ?_
  unfold count
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz => congrArg f (mem_filter.mp hz).2.symm

lemma multiplicity (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) (v : Pt) :
    count S v ≤ boxCost q B * g q v := by
  let T := S.offDiag.filter (fun z => dif z = v)
  have hd {z : Pt × Pt} (hz : z ∈ T) : z.1 ∈ S ∧ z.2 ∈ S ∧ z.1-z.2 = v :=
    ⟨(mem_offDiag.mp (mem_filter.mp hz).1).1,(mem_offDiag.mp (mem_filter.mp hz).1).2.1,
      (mem_filter.mp hz).2⟩
  have hinj : Set.InjOn (Prod.snd : Pt × Pt → Pt) (↑T : Set (Pt × Pt)) := by
    intro w hw z hz he
    have H := (hd hw).2.2.trans (hd hz).2.2.symm
    rw [show w.2 = z.2 from he] at H
    exact Prod.ext (sub_left_inj.mp H) he
  have hsub : T.image Prod.snd ⊆ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hd hz).2.1
  change (T.card : ℝ) ≤ _
  rw [← card_image_of_injOn hinj]
  refine pair_bound hq hs ha hb (fun z hz => h z (hsub hz)) (fun z hz => hc z (hsub hz)) v ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [← (hd hz).2.2,sub_add_cancel]
  exact hc _ (hd hz).1

lemma total_gcd (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) :
    ∑ z ∈ S.offDiag, (g q (dif z) : ℝ) ≤ S.card * (tau q * (boxCost q B * (4 * B))) := by
  have hoff : S.offDiag = (S ×ˢ S).filter fun z => z.2 ≠ z.1 := by
    ext ⟨x,y⟩
    simp [and_assoc,ne_comm]
  rw [hoff, sum_filter, sum_product, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  simp only [dif]
  rw [← sum_filter, filter_ne']
  exact g_row hq hs ha hb h hc hx

lemma difference_size (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) (hS : 2 ≤ S.card) :
    (S.card : ℝ) ^ 3 ≤ (diffs S).card * (16 * B * tau q * boxCost q B ^ 2) := by
  let K := boxCost q B
  have hk := box_nonneg q B
  have hd : (∑ v ∈ diffs S, count S v ^ 2) ≤ K * (S.card * (tau q * (K * (4 * B)))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_gcd hq hs ha hb h hc) hk)
    rw [← sum_count S (fun v => (g q v : ℝ)), mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (multiplicity hq hs ha hb h hc v) (by unfold count; positivity)
  have hc' : (S.card : ℝ)^2 / 2 ≤ ∑ v ∈ diffs S, count S v := by
    have he := sum_count S (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,offDiag_card] at he
    rw [he,Nat.cast_sub (Nat.le_mul_of_pos_right _ (by omega)),Nat.cast_mul]
    have hn : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    nlinarith
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hh := (pow_le_pow_left₀ (by positivity) hc' 2).trans
    (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)))
  apply (mul_le_mul_iff_left₀ hpos).mp
  dsimp [K] at hh
  linarith only [hh]

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
