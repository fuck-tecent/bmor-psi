import Conjectures.Goldbach.Ogp12FactorWeighted.FwGBox

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

open Conjectures.Goldbach.Ogp12FiWeighted_aux

variable {q a : ℕ} {S : Finset Pt} {B : ℝ}

lemma g_dvd (q : ℕ) (u : Pt) : (g q u : ℤ) ∣ u.1 ∧ (g q u : ℤ) ∣ u.2 := by
  have hd : (g q u : ℤ) ∣ (u.1.gcd u.2 : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_left (u.1.gcd u.2) q)
  exact ⟨dvd_trans hd (Int.gcd_dvd_left _ _), dvd_trans hd (Int.gcd_dvd_right _ _)⟩

lemma g_bound (h : Box S B) {x y : Pt} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (q : ℕ) : (g q (x-y) : ℝ) ≤ 2 * B := by
  have H {m n : ℤ} (hm : |(m : ℝ)| ≤ B) (hn : |(n : ℝ)| ≤ B)
      (he : m ≠ n) (hd : (g q (x-y) : ℤ) ∣ m-n) : (g q (x-y) : ℝ) ≤ 2 * B := by
    have hh := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) ((dvd_abs _ _).mpr hd)
    refine le_trans (b := |(m : ℝ) - n|) ?_ ((abs_sub _ _).trans ((add_le_add hm hn).trans_eq
      (two_mul _).symm))
    exact_mod_cast hh
  by_cases he : x.1 = y.1
  · exact H (h x hx).2 (h y hy).2 (fun h' => hne (Prod.ext he h')) (g_dvd q (x-y)).2
  · exact H (h x hx).1 (h y hy).1 he (g_dvd q (x-y)).1

lemma box_nonneg (q : ℕ) (B : ℝ) : 0 ≤ boxCost q B := mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma g_level (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) {x : Pt} (hx : x ∈ S)
    (d : ℕ) (T : Finset Pt) (hT : T ⊆ S.erase x)
    (hd : ∀ y ∈ T, g q (x - y) = d) :
    (T.card : ℝ) * d ≤ boxCost q B * (4 * B) := by
  have hk := box_nonneg q B
  rcases T.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity
  have ht (y : Pt) (hy : y ∈ T) := mem_erase.mp (hT hy)
  have hup : (d : ℝ) ≤ 2 * B := (hd z hz) ▸ g_bound h hx (ht z hz).2 (ht z hz).1.symm q
  have hd' : 0 < d := (hd z hz) ▸ g_pos hq (x-z)
  have hf : (T.card : ℝ) ≤ boxCost q B * (T.image Prod.fst).card := by
    refine image_fibres T Prod.fst _ ?_
    intro b _
    refine row_bound hq hs ha hb (fun y hy => h y (ht y (mem_filter.mp hy).1).2)
      (fun y hy => hc y (ht y (mem_filter.mp hy).1).2) b (fun y hy => (mem_filter.mp hy).2)
  have hm (y : Pt) (hy : y ∈ T) : y.1 ≡ x.1 [ZMOD (d : ℤ)] := by
    rw [Int.modEq_iff_dvd,← hd y hy]
    exact (g_dvd _ _).1
  have hn := card_mod_spacing T Prod.fst (by positivity : 0 < (d : ℤ)) hb
    (fun y hy => (h y (ht y hy).2).1)
    (fun y hy w hw => (hm y hy).trans (hm w hw).symm)
  push_cast at hn
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg d)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hn,hup]) hk

lemma g_row (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (hb : 0 ≤ B) (h : Box S B) (hc : Circle S q a) {x : Pt} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, (g q (x-y) : ℝ) ≤ tau q * (boxCost q B * (4 * B)) := by
  have hm (y : Pt) (_hy : y ∈ S.erase x) : g q (x-y) ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm, tau, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  let T := (S.erase x).filter fun y => g q (x-y) = d
  have hd : ∀ y ∈ T, g q (x-y) = d := fun _ hy => (mem_filter.mp hy).2
  exact le_trans (sum_le_sum (fun y hy => (Nat.cast_le (α := ℝ)).mpr (hd y hy).le))
    (by rw [sum_const,nsmul_eq_mul]; exact g_level hq hs ha hb h hc hx d T (filter_subset _ _) hd)

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
