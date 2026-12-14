import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailCost

/- SPDX-License-Identifier: Apache-2.0
   Individual layers for the two payments. The k-th pair of payments
   occurs on the nodes of lengths 2k+4 and 2k+5, respectively. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Tail

theorem upper_cap_transfer {D b x t v e : ℝ} (hD : 0 < D) (hv : 2 ≤ v) (he : 0 ≤ e)
    (hx : 0 < x) (hb : 0 < b) (ht : t ≤ x + min b x * e)
    (hcut : (D - t) / min b x ≤ v) : D / x ≤ upper D b (v + e) := by
  have h := (div_le_iff₀ (lt_min hb hx)).mp hcut
  have hv' : 0 ≤ v + e := by linarith
  have h₁ : D - x ≤ min b x * (v + e) := by nlinarith only [h,ht]
  refine div_le_div_of_nonneg_left hD.le (upper_den_pos hD b (by linarith : 2 ≤ v + e))
    (max_le ?_ ?_)
  · apply (div_le_iff₀ (show 0 < v + e + 1 by linarith)).mpr
    nlinarith only [h₁, mul_le_mul_of_nonneg_right (min_le_right b x) hv']
  · linarith only [h₁, mul_le_mul_of_nonneg_right (min_le_left b x) hv']

theorem rung_integral {D b c r v : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hcD : 2 * c ≤ D) (hr : 0 ≤ r) (hv : 2 ≤ v) :
    rung D c b r v =
      ∫ t in D / c..max (D / c) (upper D b v), 1 / (t - 1 + r) := by
  have hD : 0 < D := by linarith
  have ha : 0 < D / c - 1 + r := by linarith [(le_div_iff₀ hc).mpr hcD]
  have hu : 0 < upper D b v - 1 + r := by linarith [upper_gt_one hD hb hv]
  unfold rung
  rcases le_total (D / c) (upper D b v) with h|h
  · have hh : 1 ≤ (upper D b v - 1 + r) / (D / c - 1 + r) :=
      (one_le_div ha).mpr (by linarith)
    rw [max_eq_right h, max_eq_right (Real.log_nonneg hh)]
    exact ((intervalIntegral.integral_comp_sub_right (fun x : ℝ => 1 / (x + r)) 1).trans
      ((intervalIntegral.integral_comp_add_right (fun x : ℝ => 1 / x) r).trans
        (integral_one_div_of_pos ha hu))).symm
  · have hh : (upper D b v - 1 + r) / (D / c - 1 + r) ≤ 1 :=
      (div_le_one ha).mpr (by linarith)
    rw [max_eq_left h, max_eq_left (Real.log_nonpos (div_pos hu ha).le hh),
      intervalIntegral.integral_same]

def frontLayer (R k : ℕ) := kernel R (profile R) (2 * k + 5)

def backLayer (R k : ℕ) := step (point 200 3 13) R (frontLayer R k)

def dropLayer (k : ℕ) : ℝ :=
  4 / (58245 / 100000) * ∫ v in 3..point 200 3 13,
    frontLayer 0 k v / (v - 1) * (Real.log (v - 2) + 1 / 400)

def payLayerCell (g h : ℝ) (k i : ℕ) : ℝ :=
  4 / (58245 / 100000) * (∫ u in point 200 2 i..point 200 2 (i + 1),
    backLayer 0 k u / (u - 1) * (g + 1 / 400)) +
  4 * (∫ u in point 200 2 i..point 200 2 (i + 1), backLayer 1 k u / u * h)

def payLayer (G H : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 13 100, payLayerCell (G i) (H i) k i

theorem frontLayer_regular (R k : ℕ) : Regular 3 (frontLayer R k) := by
  rw [frontLayer, show 2 * k + 5 = 2 * (k + 1) + 3 by omega, kernel_odd]
  exact odd_regular (by positivity) (profile_regular R) _

theorem backLayer_regular (R k : ℕ) : Regular (point 200 2 13) (backLayer R k) := by
  have h := point_le 200 3 13
  exact step_regular (by linarith) (by positivity) ((frontLayer_regular R k).restrict h)
    (point_adjacent 200 13).le

theorem front_eq_kernel (R n : ℕ) (v : ℝ) :
    front R n v = ∑ k ∈ Finset.range n, frontLayer R k v := by
  unfold front billed
  exact Finset.sum_congr rfl fun k _ => by
    rw [frontLayer, show 2 * k + 5 = 2 * (k + 1) + 3 by omega, kernel_odd]

theorem back_eq_integrals (R n : ℕ) {u : ℝ} (hu : point 200 2 13 ≤ u) :
    back R n u = ∑ k ∈ Finset.range n, backLayer R k u := by
  have he : ∀ k ∈ Finset.range n, Regular (point 200 3 13) (frontLayer R k) :=
    fun k _ => (frontLayer_regular R k).restrict (point_le 200 3 13)
  have ha : (2 : ℝ) ≤ point 200 3 13 := by linarith [point_le 200 3 13]
  have hb : point 200 3 13 ≤ u + 1 := by rw [point_adjacent]; linarith
  rw [back, show front R n = (fun v => ∑ k ∈ Finset.range n, frontLayer R k v) from
    funext (front_eq_kernel R n)]
  exact step_sum ha (Nat.cast_nonneg (α := ℝ) R) he hb

theorem sum_integral_weighted {a u v : ℝ} {F Z B : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {n : ℕ}
    (hu : a ≤ u) (hv : u ≤ v) (hf : ∀ i, ContinuousOn (f i) (Ici a))
    (hF : ∀ x, a ≤ x → F x = ∑ i ∈ Finset.range n, f i x)
    (hz : ContinuousOn Z (Ici a)) (hz' : ∀ x, a ≤ x → Z x ≠ 0)
    (hb : ContinuousOn B (Ici a)) :
    (∫ x in u..v, F x / Z x * B x) =
      ∑ i ∈ Finset.range n, ∫ x in u..v, f i x / Z x * B x := by
  have hi : ∀ i ∈ Finset.range n, IntervalIntegrable (fun x => f i x / Z x * B x) volume u v :=
    fun i _ => ContinuousOn.intervalIntegrable_of_Icc hv
      ((((hf i).div hz hz').mul hb).mono fun _ hx => hu.trans hx.1)
  rw [← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hv] at hx
  dsimp only
  rw [hF x (hu.trans hx.1), Finset.sum_div, Finset.sum_mul]

theorem dropCost_eq (n : ℕ) :
    dropCost n = ∑ k ∈ Finset.range n, dropLayer k := by
  have hl : ContinuousOn (fun w : ℝ => Real.log (w - 2)) (Ici 3) :=
    (show ContinuousOn (fun w : ℝ => w - 2) (Ici 3) by fun_prop).log
      fun w hw => show w - 2 ≠ 0 by linarith [show 3 ≤ w from hw]
  have he := sum_integral_weighted (a := 3) (u := 3) (v := point 200 3 13)
      (Z := fun v => v - 1) (B := fun v => Real.log (v - 2) + 1 / 400) (n := n)
      (F := front 0 n) (f := frontLayer 0) le_rfl (point_le 200 3 13)
      (fun k => (frontLayer_regular 0 k).cont) (fun v _ => front_eq_kernel 0 n v)
      (by fun_prop) (fun x hx => show x - 1 ≠ 0 by linarith) (hl.add continuousOn_const)
  unfold dropCost dropLayer dropIntegrand
  rw [he, Finset.mul_sum]

theorem payCell_eq (g h : ℝ) (n : ℕ) {i : ℕ} (hi : 13 ≤ i) :
    payCell g h n i = ∑ k ∈ Finset.range n, payLayerCell g h k i := by
  have hu := point_mono 200 2 hi
  have hv := point_mono 200 2 (Nat.le_succ i)
  have h2 := point_le 200 2 13
  have he := sum_integral_weighted (Z := fun u => u - 1) (B := fun _ => g + 1 / 400) (n := n)
      (F := back 0 n) (f := backLayer 0) hu hv (fun k => (backLayer_regular 0 k).cont)
      (fun _ hx => back_eq_integrals 0 n hx)
      (by fun_prop) (fun x hx => show x - 1 ≠ 0 by linarith) continuousOn_const
  have hf := sum_integral_weighted (Z := fun u => u) (B := fun _ => h) (n := n)
      (F := back 1 n) (f := backLayer 1) hu hv (fun k => (backLayer_regular 1 k).cont)
      (fun _ hx => back_eq_integrals 1 n hx)
      (by fun_prop) (fun x hx => show x ≠ 0 by linarith) continuousOn_const
  unfold payCell payLayerCell
  rw [he, hf, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem payCost_eq (G H : ℕ → ℝ) (n : ℕ) :
    payCost G H n = ∑ k ∈ Finset.range n, payLayer G H k := by
  unfold payCost payLayer
  rw [Finset.sum_comm (s := Finset.range n)]
  exact Finset.sum_congr rfl fun i hi => payCell_eq _ _ _ (Finset.mem_Ico.mp hi).1

theorem dropLayer_nonneg (k : ℕ) : 0 ≤ dropLayer k := by
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (point_le 200 3 13) ?_)
  intro v hv
  have h := hv.1
  exact mul_nonneg (div_nonneg ((frontLayer_regular 0 k).nn v h) (by linarith))
    (add_nonneg (Real.log_nonneg (by linarith)) (by norm_num))

theorem payLayer_nonneg {G H : ℕ → ℝ}
    (hp : ∀ i, 13 ≤ i → i < 100 → Price (point 200 2 i) (G i) (H i)) (k : ℕ) :
    0 ≤ payLayer G H k := by
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  have p := hp i hl hu
  have hx := point_mono 200 2 hl
  have h2 := point_le 200 2 13
  have hxy := point_mono 200 2 (Nat.le_succ i)
  refine add_nonneg (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hxy ?_))
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hxy ?_))
  · intro u he
    have h := hx.trans he.1
    exact mul_nonneg (div_nonneg ((backLayer_regular 0 k).nn u h) (by linarith))
      (add_nonneg p.intercept (by norm_num))
  · intro u he
    have h := hx.trans he.1
    exact mul_nonneg (div_nonneg ((backLayer_regular 1 k).nn u h) (by linarith)) p.slope

theorem layer_cap {G H : ℕ → ℝ}
    (hp : ∀ i, 13 ≤ i → i < 100 → Price (point 200 2 i) (G i) (H i))
    (hb : ∀ n, dropCost n + payCost G H n ≤ 1038 / 100000) (l m : ℕ) :
    (∑ k ∈ Finset.range l, dropLayer k) + (∑ k ∈ Finset.range m, payLayer G H k) ≤
      1038 / 100000 := by
  have h := hb (max l m)
  rw [dropCost_eq, payCost_eq] at h
  exact le_trans (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left l m))
      (fun k _ _ => dropLayer_nonneg k))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right l m))
      (fun k _ _ => payLayer_nonneg hp k))) h

end WuChen.Tail
