import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIFourier

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
noncomputable section

def sawRow (a b q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) : ℝ :=
  rowFunctional a b q c P fun n v => saw (shiftedCenter q p t n v)

def smoothRow (a b q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) : ℝ :=
  rowFunctional a b q c P fun n v => sawSmooth m (shiftedCenter q p t n v)

lemma rowFunctional_bound {a b q c Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {f : ℕ → ℕ → ℝ} (hf : ∀ n ∈ P, ∀ v ∈ conicSection a b q c n, |f n v| ≤ 1) :
    |rowFunctional a b q c P f| ≤ 2 * Y * tau q * L := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (conicSection_sum ha hb hab hq hy hc hp) hl))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf n hn v hv)).trans (hlog n hn)

lemma sawRow_trivial {a b q c Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    (p : ℕ × ℕ) (t : ℕ → ℝ) : |sawRow a b q c P p t| ≤ 2 * Y * tau q * L := by
  refine rowFunctional_bound ha hb hab hq hy hc hp hl hlog ?_
  intro n _ v _
  generalize shiftedCenter q p t n v = x
  rw [saw, abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

lemma sawRow_error {a b q c m Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    (p : ℕ × ℕ) (t : ℕ → ℝ) :
    |sawRow a b q c P p t - smoothRow a b q c m P p t| ≤ 150 *
      (|fejerPacket a b q c m P p t 0| + |fejerPacket a b q c m P p t (1 / (2 * m))| +
        2 * (2 * Y * tau q * L) / m) := by
  let R := rowFunctional a b q c P
  let x := shiftedCenter q p t
  let u := 1 / (2 * (m : ℝ))
  have he : R (fun n v => twoShiftFejer m (x n v)) = fejerPacket a b q c m P p t 0 +
      fejerPacket a b q c m P p t u + 2 * R (fun _ _ => 1) / m := by
    unfold R fejerPacket rowFunctional
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
    rw [twoShiftFejer, add_zero]
    unfold x u; ring
  have hπ : 9 * Real.pi ^ 2 ≤ 150 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  refine le_trans (b := 150 * R (fun n v => twoShiftFejer m (x n v))) ?_ ?_
  · unfold sawRow smoothRow R rowFunctional
    simp only [← sum_sub_distrib, mul_sum, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
    have hnn := Real.log_nonneg (Nat.one_le_cast.mpr (hp n hn).1.pos)
    rw [abs_mul, abs_of_nonneg hnn, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((saw_sub_sawSmooth_le hm _).trans
      (mul_le_mul_of_nonneg_right hπ (twoShiftFejer_nonneg _ _))) hnn
  · rw [he]
    have hh := rowFunctional_bound ha hb hab hq hy hc (fun n hn => (hp n hn).2.2) hl hlog
      (f := fun _ _ => 1) (by simp)
    have h1 : R (fun _ _ => 1) ≤ 2 * Y * tau q * L := (le_abs_self _).trans hh
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_abs_self _) (le_abs_self _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)))
      (by norm_num)

lemma sawRow_deviation {a b q c T m Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) :
    (∑ p ∈ S, |sawRow a b q c P p t - smoothRow a b q c m P p (fun _ => 0)|) ≤
      301 * seriesCost a b q T m Y L + 600 * S.card * Y * tau q * L / m := by
  have he (p : ℕ × ℕ) : smoothRow a b q c m P p t - smoothRow a b q c m P p (fun _ => 0) =
      smoothPacket a b q c m P p t := by
    simp only [smoothRow, smoothPacket, rowFunctional, mul_sub, sum_sub_distrib, shiftedCenter,
      rowShift, zero_div, add_zero]
  have h1 := smoothPacket_bound ha hb hab hq ht hs hm hy hc hp hl hlog htn
  have h2 := fejerPacket_bound ha hb hab hq ht hs hm hy hc hmy hp hl hlog htn
  refine (sum_le_sum fun p _ => (abs_sub_le _ (smoothRow a b q c m P p t) _).trans
    (add_le_add (sawRow_error ha hb hab hq hm hy hc hp hl hlog p t)
      (le_of_eq (congrArg abs (he p))))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h2 0)
    (h2 (1 / (2 * m)))) le_rfl) (by norm_num : (0 : ℝ) ≤ 150)) h1).trans_eq ?_
  ring

def rowError (a b q c : ℕ) (P : Finset ℕ) (t u : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  |sawRow a b q c P p t - sawRow a b q c P p u|

theorem rowError_block {a b q c T m Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError a b q c P t u p) ≤ 602 * seriesCost a b q T m Y L +
      1200 * S.card * Y * tau q * L / m := by
  have h1 := sawRow_deviation ha hb hab hq ht hs hm hy hc hmy hp hl hlog htn
  have h2 := sawRow_deviation ha hb hab hq ht hs hm hy hc hmy hp hl hlog hun
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [rowError, abs_sub_comm (sawRow a b q c P p u) (smoothRow _ _ _ _ _ _ _ _)]
  exact abs_sub_le _ _ _

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
