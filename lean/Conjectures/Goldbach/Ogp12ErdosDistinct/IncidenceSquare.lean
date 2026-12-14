import Conjectures.Goldbach.Ogp12ErdosDistinct.FourthMoment
import Conjectures.Goldbach.Ogp12ErdosDistinct.Incidence

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

lemma multiplicity_zero {Q : Finset ℕ} {c : ℕ → ℕ} (hc : ∀ q ∈ Q, (c q).Coprime q) :
    multiplicity Q c 0 ≤ 1 := by
  have he (q : ℕ) (hq : q ∈ Q) (hne : q ≠ 1) : hits c 0 q = 0 := by
    refine ite_eq_right fun h => hne ?_
    have hm : Nat.ModEq q 0 (c q) := h
    simpa only [Nat.gcd_zero_left] using hm.gcd_eq.trans (hc q hq)
  by_cases h : 1 ∈ Q
  · rw [multiplicity, sum_eq_single_of_mem 1 h he]; simp [hits, Nat.mod_one]
  · rw [multiplicity, sum_eq_zero fun q hq => he q hq (by rintro rfl; contradiction)]
    exact zero_le_one

lemma fourth_mixed {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, tau n ^ 3 * multiplicity Q c n ^ 2 ≤
      3 * Y * (1 + Real.log Y) ^ 64 := by
  have hl := Real.log_nonneg hy
  have hy' : 0 ≤ Y := by linarith
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (tau n ^ 6 + multiplicity Q c n ^ 4) := by
      refine sum_le_sum fun n _ => ?_
      nlinarith only [sq_nonneg (tau n ^ 3 - multiplicity Q c n ^ 2), sq_nonneg (tau n ^ 3),
        sq_nonneg (multiplicity Q c n ^ 2)]
    _ ≤ Y * (1 + Real.log Y) ^ 64 + 2 * Y * (1 + Real.log Y) ^ 16 := by
      rw [sum_add_distrib]
      exact add_le_add (tau_moment hy 6) (multiplicity_fourth hy hr hs c)
    _ ≤ Y * (1 + Real.log Y) ^ 64 + 2 * Y * (1 + Real.log Y) ^ 64 := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
        (by norm_num : 16 ≤ (64 : ℕ))) (by positivity)) _
    _ = _ := by ring

theorem incidence_square {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ)
    {S : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (hm : ∀ t ∈ S, pairNorm t ∈ Icc 1 ⌊Y⌋₊) :
    ∑ t ∈ S, multiplicity Q c (pairNorm t) ^ 2 ≤ 48 * Y * (1 + Real.log Y) ^ 64 := by
  rw [← sum_fiberwise_of_maps_to hm (fun t => multiplicity Q c (pairNorm t) ^ 2)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (fourth_mixed hy hr hs c)
    (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  let F := S.filter fun t => pairNorm t = n
  have he : ∑ t ∈ F, multiplicity Q c (pairNorm t) ^ 2 = ∑ _t ∈ F, multiplicity Q c n ^ 2 := by
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [he, sum_const, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold tau; exact_mod_cast pair_bound S (mem_Icc.mp hn).1

lemma rad_zero {z : ℤ × ℤ} (h : rad z = 0) : z = 0 := by
  have he : z.1 ^ 2 + z.2 ^ 2 = 0 := by rw [← rad_int, h, Nat.cast_zero]
  exact Prod.ext (by change z.1 = 0; nlinarith [sq_nonneg z.2])
    (by change z.2 = 0; nlinarith [sq_nonneg z.1])

theorem physical_majorant {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) {c : ℕ → ℕ} (hc : ∀ q ∈ Q, (c q).Coprime q)
    {W : Finset (ℤ × ℤ)} (hw : ∀ w ∈ W, 0 < rad w) {G : ℤ × ℤ → ℤ × ℤ → ℂ}
    (hg : ∀ w ∈ W, ∀ z, ‖G w z‖ ≤ multiplicity Q c (rad w * rad z))
    (hsupp : ∀ w ∈ W, ∀ z, G w z ≠ 0 → rad w * rad z ≤ ⌊Y⌋₊) :
    ∑ w ∈ W, ∑' z, ‖G w z‖ ^ 2 ≤ W.card + 48 * Y * (1 + Real.log Y) ^ 64 := by
  let S := (W ×ˢ disc Y).filter fun t => pairNorm t ∈ Icc 1 ⌊Y⌋₊
  have hm : ∀ t ∈ S, pairNorm t ∈ Icc 1 ⌊Y⌋₊ := fun _ ht => (mem_filter.mp ht).2
  refine le_trans ?_ (add_le_add_right (incidence_square hy hr hs c hm) (W.card : ℝ))
  unfold S
  rw [sum_filter, sum_product, ← mul_one (W.card : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun w hwm => ?_
  have hw' := hw w hwm
  have hf (z : ℤ × ℤ) (hz : z ∉ disc Y) : ‖G w z‖ ^ 2 = 0 := by
    have h : G w z = 0 := by
      by_contra hne
      exact hz (mem_disc.mpr ((Nat.le_mul_of_pos_left _ hw').trans (hsupp w hwm z hne)))
    simp [h]
  rw [tsum_eq_sum hf]
  have hzero : rad 0 = 0 := Int.natCast_inj.mp (by rw [rad_int]; simp)
  have hmem : (0 : ℤ × ℤ) ∈ disc Y := mem_disc.mpr (hzero.trans_le (Nat.zero_le _))
  rw [← add_sum_erase _ _ hmem]
  refine add_le_add ?_ ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (erase_subset 0 (disc Y)) (fun _ _ _ => by split <;> positivity)))
  · have h := hg w hwm 0
    rw [hzero, mul_zero] at h
    exact pow_le_one₀ (norm_nonneg _) (h.trans (multiplicity_zero hc))
  · intro z hz
    by_cases he : G w z = 0
    · rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)]; split <;> positivity
    have hp : 0 < rad z := Nat.pos_of_ne_zero (mt rad_zero (mem_erase.mp hz).1)
    have ht : pairNorm (w, z) ∈ Icc 1 ⌊Y⌋₊ := mem_Icc.mpr ⟨Nat.mul_pos hw' hp, hsupp w hwm z he⟩
    rw [ite_eq_left ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hg w hwm z) 2

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
