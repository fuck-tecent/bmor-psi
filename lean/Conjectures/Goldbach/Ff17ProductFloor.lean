import Mathlib

open Polynomial Finset
namespace Conjectures.Goldbach.Ff17ProductFloor_aux

lemma mon {p : Polynomial (ZMod 2)} (hp : Irreducible p) : p.Monic := by
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (leadingCoeff_ne_zero.mpr hp.ne_zero)

noncomputable def loss (d : ℕ) : ℝ := if 2 ≤ d then 16 / 9 / ((2 : ℝ)^d)^2 else 0

lemma pos (d : ℕ) : 0 ≤ loss d := by
  unfold loss
  split <;> positivity

lemma total (P : Finset (Polynomial (ZMod 2))) (hp : ∀ p ∈ P, Irreducible p) :
    ∑ p ∈ P, loss p.natDegree ≤ 8 / 9 := by
  classical
  let n := P.sup natDegree
  have hm : ∀ p ∈ P, p.natDegree ∈ range (2 + n) := by
    intro p h
    have : p.natDegree ≤ n := le_sup (f := natDegree) h
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ d ∈ range (2+n), (2:ℝ)^d * loss d := by
      refine sum_le_sum fun d _ => ?_
      let S := P.filter fun p => p.natDegree = d
      let e := (monicEquivDegreeLT (R := ZMod 2) d).trans (degreeLTEquiv (ZMod 2) d).toEquiv
      let f : S → (Fin d → ZMod 2) := fun p =>
        e ⟨p.val, mon (hp _ (mem_filter.mp p.property).1), (mem_filter.mp p.property).2⟩
      have hi : Function.Injective f := by
        intro a b h
        exact Subtype.ext (Subtype.mk.inj (e.injective h))
      have hc : S.card ≤ 2^d := by
        simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective f hi
      calc
        _ = ∑ _p ∈ S, loss d := sum_congr rfl fun p h => congrArg loss (mem_filter.mp h).2
        _ = (S.card : ℝ) * loss d := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pos d)
    _ = 4/9 * ∑ i ∈ range n, (1/2:ℝ)^i := by
      rw [sum_range_add, show ∑ d ∈ range 2, (2:ℝ)^d * loss d = 0 by
        norm_num [sum_range_succ, loss], zero_add, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [loss, ite_eq_left (by omega), pow_add, div_pow, one_pow]
      field_simp
      ring
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      norm_num
      linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

lemma lower (P : Finset (Polynomial (ZMod 2))) (f : Polynomial (ZMod 2) → ℝ)
    (hir : ∀ p ∈ P, Irreducible p)
    (hf : ∀ p ∈ P, 1 - loss p.natDegree ≤ f p) :
    1 - ∑ p ∈ P, loss p.natDegree ≤ ∏ p ∈ P, f p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hi : ∀ q ∈ S, Irreducible q := fun q hq => hir q (mem_insert_of_mem hq)
    have hs := ih hi (fun q hq => hf q (mem_insert_of_mem hq))
    have hp := hf p (mem_insert_self _ _)
    have ht : 0 ≤ ∑ q ∈ S, loss q.natDegree := sum_nonneg fun q _ => pos _
    have hb := total _ hir
    rw [sum_insert h] at hb
    rw [sum_insert h, prod_insert h]
    refine le_trans ?_ (mul_le_mul hp hs (by linarith [pos p.natDegree]) (by linarith))
    nlinarith [mul_nonneg (pos p.natDegree) ht]

end Conjectures.Goldbach.Ff17ProductFloor_aux

open Conjectures.Goldbach.Ff17ProductFloor_aux

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.Ff17ProductFloor : (by
  classical
  exact
    let w := fun (H p : Polynomial (ZMod 2)) =>
      let v := (2 : ℝ)^p.natDegree - 1
      if p ∣ H then 1/v else -1/v^2
    ∀ (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2)),
      (∀ p ∈ P, Irreducible p) → Polynomial.X * (Polynomial.X + 1) ∣ H →
      (1 : ℝ)/16 ≤ ∏ p ∈ P, (1 + w H p)) := by
  classical
  intro w P H hp hH
  refine le_trans ?_ (lower P (fun p => 1 + w H p) hp ?_)
  · linarith [total P hp]
  intro p h
  have hi := hp p h
  have hd := hi.natDegree_pos
  dsimp only [w]
  by_cases hdiv : p ∣ H
  · rw [ite_eq_left hdiv]
    have hx : (1:ℝ) < 2^p.natDegree := one_lt_pow₀ (by norm_num) hd.ne'
    linarith [pos p.natDegree, one_div_pos.mpr (sub_pos.mpr hx)]
  rw [ite_eq_right hdiv]
  have hg : 2 ≤ p.natDegree := by
    by_contra hn
    have he := (mon hi).eq_X_add_C (by omega)
    apply hdiv
    rw [he]
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (p.coeff 0) with h0|h1
    · rw [h0, map_zero, add_zero]
      exact dvd_trans (dvd_mul_right _ _) hH
    · rw [h1, map_one]
      exact dvd_trans (dvd_mul_left _ _) hH
  rw [loss, ite_eq_left hg]
  have hx : (4:ℝ) ≤ 2^p.natDegree :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hg)
  have hz : 0 < (2:ℝ)^p.natDegree - 1 := by linarith
  have hh : 1 / ((2:ℝ)^p.natDegree - 1)^2 ≤ 16 / 9 / ((2:ℝ)^p.natDegree)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((2:ℝ)^p.natDegree - 4)]
  rw [neg_div, ← sub_eq_add_neg]
  exact sub_le_sub_left hh _
