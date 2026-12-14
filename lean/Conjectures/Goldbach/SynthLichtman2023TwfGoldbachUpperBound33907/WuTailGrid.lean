import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailDecay

/- SPDX-License-Identifier: Apache-2.0
   Certified upper sums on uniform meshes. No monotonicity is needed of
   the ordinates supplied to the checker. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Tail

def point (m : ℕ) (a : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) / m

def Covers (m : ℕ) (a : ℝ) (f : ℝ → ℝ) (U : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ N → ∀ x : ℝ, a ≤ x → x ≤ point m a i → f x ≤ U i

structure Charges (m : ℕ) (a r : ℝ) (U V : ℕ → ℝ) (N : ℕ) : Prop where
  start : 0 ≤ V 0
  next : ∀ i : ℕ, i < N →
    V i + U (i + 1) / (m * (a - 1 + r) + i) ≤ V (i + 1)

variable {m i j N : ℕ} {a r b x : ℝ} {f : ℝ → ℝ} {U V : ℕ → ℝ}

theorem point_le (m : ℕ) (a : ℝ) (i : ℕ) : a ≤ point m a i :=
  le_add_of_nonneg_right (by positivity)

theorem point_mono (m : ℕ) (a : ℝ) (h : i ≤ j) : point m a i ≤ point m a j := by
  unfold point
  gcongr

theorem point_succ (m : ℕ) (a : ℝ) (i : ℕ) :
    point m a (i + 1) - point m a i = 1 / m := by
  unfold point
  push_cast
  ring

theorem point_shift (hm : 0 < m) (i : ℕ) :
    point m 2 (2 * m + i) = point m 3 i + 1 := by
  unfold point
  push_cast
  field_simp
  ring

theorem point_adjacent (m i : ℕ) : point m 3 i = point m 2 i + 1 := by
  unfold point
  ring

theorem cell_le (hm : 0 < m) (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f)
    (hc : Covers m a f U N) (hi : i < N) :
    (∫ x in point m a i..point m a (i + 1), f x / (x - 1 + r)) ≤
      U (i + 1) / (m * (a - 1 + r) + i) := by
  have hx := point_le m a i
  have hxy := point_mono m a (Nat.le_succ i)
  have hd := weight_pos ha hr hx
  calc
    _ ≤ ∫ _ in point m a i..point m a (i + 1), U (i + 1) / (point m a i - 1 + r) := by
      refine intervalIntegral.integral_mono_on hxy (weight_int ha hr hf.cont hx hxy)
        (continuous_const.intervalIntegrable _ _) ?_
      intro t ht
      have hat := hx.trans ht.1
      have hc' := hc (i + 1) hi t hat ht.2
      exact (div_le_div_of_nonneg_right hc' (weight_pos ha hr hat).le).trans
        (div_le_div_of_nonneg_left ((hf.nn t hat).trans hc') hd (by linarith [ht.1]))
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, point_succ]
      have hi' : (m : ℝ) * (a - 1 + r) + i = m * (point m a i - 1 + r) := by
        unfold point
        field_simp
        ring
      rw [hi']
      field_simp

theorem Charges.accumulate (q : Charges m a r U V N)
    (hm : 0 < m) (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f)
    (hc : Covers m a f U N) (hi : i ≤ N) :
    (∫ t in a..point m a i, f t / (t - 1 + r)) ≤ V i := by
  induction i with
  | zero =>
    simpa only [point, Nat.cast_zero, zero_div, add_zero, intervalIntegral.integral_same]
      using q.start
  | succ i ih =>
    have hi' : i ≤ N := by omega
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (weight_int ha hr hf.cont le_rfl (point_le m a i))
      (weight_int ha hr hf.cont (point_le m a i) (point_mono m a (Nat.le_succ i)))]
    exact (add_le_add (ih hi') (cell_le hm ha hr hf hc hi)).trans (q.next i hi)

theorem Charges.step_le (q : Charges m a r U V N)
    (hm : 0 < m) (ha : 2 ≤ a) (hr : 0 ≤ r) (hf : Regular a f)
    (hc : Covers m a f U N) (hi : i ≤ N)
    (hx : a ≤ x + 1) (hxi : x + 1 ≤ point m a i) :
    step a r f x ≤ V i := by
  have ht := step_mono ha hr hf hx (show x ≤ point m a i - 1 by linarith)
  unfold step at ht ⊢
  rw [sub_add_cancel] at ht
  exact ht.trans (q.accumulate hm ha hr hf hc hi)

theorem Charges.odd_step (q : Charges m 2 r U V (N + 2 * m))
    (hm : 0 < m) (hr : 0 ≤ r) (hf : Regular 2 f)
    (hc : Covers m 2 f U (N + 2 * m)) :
    Covers m 3 (step 2 r f) (fun i => V (2 * m + i)) N := by
  intro i hi x hx hxi
  refine q.step_le hm le_rfl hr hf hc (by omega) (by linarith) ?_
  rw [point_shift hm]
  linarith

theorem Charges.even_step (q : Charges m 3 r U V N)
    (hm : 0 < m) (hr : 0 ≤ r) (hf : Regular 3 f) (hc : Covers m 3 f U N) :
    Covers m 2 (step 3 r f) V N := by
  intro i hi x hx hxi
  refine q.step_le hm (by norm_num) hr hf hc hi (by linarith) ?_
  rw [point_adjacent]
  linarith

theorem sum_regular {ι : Type*} {s : Finset ι} {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Regular a (g i)) : Regular a (fun x => ∑ i ∈ s, g i x) := by
  refine ⟨continuousOn_finsetSum s fun i hi => (hg i hi).cont, ?_⟩
  exact fun t ht => Finset.sum_nonneg fun i hi => (hg i hi).nn t ht

theorem step_sum {ι : Type*} {s : Finset ι} {g : ι → ℝ → ℝ}
    (ha : 2 ≤ a) (hr : 0 ≤ r) (hg : ∀ i ∈ s, Regular a (g i)) (hx : a ≤ x + 1) :
    step a r (fun t => ∑ i ∈ s, g i t) x = ∑ i ∈ s, step a r (g i) x := by
  unfold step
  simp only [Finset.sum_div]
  exact intervalIntegral.integral_finsetSum
    (f := fun i t => g i t / (t - 1 + r)) fun i hi =>
      weight_int ha hr (hg i hi).cont le_rfl hx

def partialOdd (r : ℝ) (f : ℝ → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, odd r f i v

def billed (r : ℝ) (f : ℝ → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, odd r f (i + 1) v

theorem partialOdd_regular (hr : 0 ≤ r) (hf : Regular 2 f) (n : ℕ) :
    Regular 3 (partialOdd r f n) :=
  sum_regular fun i _ => odd_regular hr hf i

theorem billed_regular (hr : 0 ≤ r) (hf : Regular 2 f) (n : ℕ) :
    Regular 3 (billed r f n) :=
  sum_regular fun i _ => odd_regular hr hf (i + 1)

theorem partialOdd_succ (r : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    partialOdd r f (n + 1) x = step 2 r f x + billed r f n x := by
  unfold partialOdd billed
  rw [Finset.sum_range_succ', add_comm]
  rfl

theorem billed_pair (hr : 0 ≤ r) (hf : Regular 2 f) (n : ℕ) (hx : 3 ≤ x) :
    billed r f n x = step 2 r (step 3 r (partialOdd r f n)) x := by
  have he : ∀ i ∈ Finset.range n, Regular 2 (step 3 r (odd r f i)) :=
    fun i _ => step_regular (by norm_num) hr (odd_regular hr hf i) (by norm_num)
  unfold billed
  simp only [odd]
  rw [← step_sum le_rfl hr he (by linarith)]
  unfold step
  apply intervalIntegral.integral_congr
  intro w hw
  rw [uIcc_of_le (show (2 : ℝ) ≤ x + 1 by linarith)] at hw
  have hi : ∀ i ∈ Finset.range n, Regular 3 (odd r f i) := fun i _ => odd_regular hr hf i
  have h := step_sum (by norm_num) hr hi (show 3 ≤ w + 1 by linarith [hw.1])
  exact congrArg (fun y => y / (w - 1 + r)) h.symm

end WuChen.Tail
