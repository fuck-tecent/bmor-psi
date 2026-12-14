import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealGrid
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore

/-
Apache-2.0. Evaluation of the ideal signed terms on the fixed tree.
At the root the two marked ranges have different multipliers.
-/

noncomputable section
namespace WuChen.Ideal
open Filter Finset Mesh WuChen.Tree

private theorem split_cells (n : ℕ) :
    cells n h a = cells n h b ∪ cells n b a := by
  ext i
  rw [mem_union, mem_cells, mem_cells, mem_cells]
  have h₁ := hb
  have h₂ := ba
  grind

private theorem apart_cells (n : ℕ) :
    Disjoint (cells n h b) (cells n b a) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hi'
  exact (mem_cells.mp hi').2.2.1.not_ge (mem_cells.mp hi).2.2.2

private theorem single_left (n i : ℕ) : left n [i] = D - top n i := by
  simpa only [List.nil_append, left_nil] using left_snoc n i []

private theorem single_cut (n i : ℕ) : cut n [i] = min b (bot n i) := by
  simpa only [List.nil_append] using cut_snoc n i []

private theorem split_root (n : ℕ) :
    (∑ i ∈ next n [], (wt n i * rate n [] i) * minus (left n [i]) (cut n [i])) =
      (∑ i ∈ cells n h b, wt n i * minus (D - top n i) (bot n i)) +
      (1/2) * (∑ i ∈ cells n b a, wt n i * minus (D - top n i) b) := by
  rw [next_nil, split_cells, sum_union (apart_cells n), mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    have ht := (mem_cells.mp hi).2.2.2
    have hm := (bot_lt n i).le.trans ht
    rw [single_left, single_cut, min_eq_right hm]
    simp [rate, Pack.Grid.firstWeight, ht]
  · apply sum_congr rfl
    intro i hi
    have ht := (mem_cells.mp hi).2.2.1.not_ge
    rw [single_left, single_cut, min_eq_left (bot_ge (edge_b n) hi)]
    rw [rate, ite_eq_left rfl, Pack.Grid.firstWeight, ite_eq_right ht]
    ring

theorem root_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, plus D h +
      (∑ i ∈ next n [], (wt n i * rate n [] i) * minus (left n [i]) (cut n [i])) ≤
        657537/100000 + ε := by
  filter_upwards [plus_step_grid (half_pos hε), main_grid_bound (half_pos hε)]
    with n hp hm
  have he := hp D b (by norm_num [D,h]) (by norm_num [D]) hb.le (ba.le.trans a_one.le)
  rw [min_eq_left (by norm_num [D,b] : b ≤ D/3)] at he
  rw [split_root]
  linarith only [hm, (abs_le.mp he).2]


theorem minus_cell_gap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, ∀ i : ℕ, R ≤ 1 → h ≤ bot n i → 2*top n i ≤ R →
      |minus R (top n i) - minus R (bot n i)| ≤ ε := by
  let K : Set (ℝ × ℝ) := Set.Icc (0,h) (1,1) ∩ {p | 2*p.2 ≤ p.1}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hc : ContinuousOn (fun p : ℝ × ℝ => minus p.1 p.2) K :=
    minus_continuousOn (R := Prod.fst) (z := Prod.snd)
      (by fun_prop) (by fun_prop) (fun _ hp => h_pos.trans_le hp.1.1.2) (fun _ hp => hp.2)
  obtain ⟨δ, hd, hh⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  filter_upwards [step_zero.eventually_lt_const hd] with n hn R i hR hb' ht
  have hbt := bot_lt n i
  have hR' : 0 ≤ R := by linarith only [h_pos, hb', hbt, ht]
  have ht' : top n i ≤ 1 := by linarith only [ht, hR]
  have hx : (R,top n i) ∈ K := ⟨⟨⟨hR', hb'.trans hbt.le⟩, hR, ht'⟩, ht⟩
  have hby : 2 * bot n i ≤ R := by linarith only [hbt, ht]
  have hy : (R,bot n i) ∈ K := ⟨⟨⟨hR', hb'⟩, hR, hbt.le.trans ht'⟩, hby⟩
  rw [← Real.dist_eq]
  apply hh _ hx _ hy
  simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_le_iff]
  rw [abs_of_pos (sub_pos.mpr hbt), show top n i - bot n i = step n by unfold bot; ring]
  exact ⟨hd.le, hn.le⟩

end WuChen.Ideal

namespace WuChen.Tree
open Filter Finset Mesh WuChen.Ideal
open scoped Classical

def ideal : Read := fun _ pos R z => if pos then plus R z else minus R z

def credit (n : ℕ) (xs : List ℕ) : ℝ :=
  if xs = [] then 657537/100000 else
    if Even xs.length then plus (left n xs) (cut n xs) else minus (left n xs) (cut n xs)

variable {n i : ℕ} {xs : List ℕ}

theorem credit_snoc (n i : ℕ) (xs : List ℕ) :
    credit n (xs ++ [i]) =
      if Even xs.length then minus (left n (xs ++ [i])) (cut n (xs ++ [i]))
      else plus (left n (xs ++ [i])) (cut n (xs ++ [i])) := by
  rw [credit, ite_eq_right (by simp), List.length_append, List.length_singleton]
  by_cases he : Even xs.length <;> simp [Nat.even_add_one, he]

private theorem base_even (n : ℕ) (he : Even xs.length) :
    normal n ideal xs = plus (left n xs) h := by
  rw [normal, ite_eq_left he]
  change plus _ (min _ _) = _
  rcases le_total h (left n xs/3) with hlo|hhi
  · rw [min_eq_left hlo]
  rw [min_eq_right hhi, plus_third, plus_small (z := h) (R := left n xs) (by linarith only [hhi])]

private theorem base_odd (n : ℕ) (ho : ¬Even xs.length) :
    normal n ideal xs = minus (left n xs) h := by
  simp [normal, ho, ideal]

private theorem credit_sum (n : ℕ) (hx : xs ≠ []) :
    (∑ i ∈ next n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])) =
      ∑ i ∈ next n xs, wt n i *
        (if Even xs.length then minus (left n xs - top n i) (bot n i)
         else plus (left n xs - top n i) (bot n i)) := by
  apply sum_congr rfl
  intro i hi
  have hb' := (bot_lt n i).le.trans ((top_le_cut hi hx).trans (cut_le n xs))
  rw [credit_snoc, rate, ite_eq_right hx, mul_one, left_snoc, cut_snoc, min_eq_right hb']

private theorem empty_above {u : ℝ} (n : ℕ) (hu : u ≤ h) : cells n h u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨ht, hu'⟩ := (mem_cells.mp hi).2.2
  exact ht.not_ge (hu'.trans hu)

theorem normal_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ xs : List ℕ, State n xs →
      normal n ideal xs +
        (∑ i ∈ next n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])) ≤
      credit n xs + ε := by
  filter_upwards [root_step_grid hε, plus_step_grid hε, minus_step_grid hε]
    with n hr hp hm xs s
  by_cases hx : xs = []
  · subst xs
    rw [base_even n (xs := []) (by simp), left_nil]
    simpa [credit] using hr
  have h₁ := s.left_le.trans (show D ≤ 1 by norm_num [D])
  have h₂ := (cut_le n xs).trans (ba.le.trans a_one.le)
  rw [credit_sum n hx, credit, ite_eq_right hx, next, bound, ite_eq_right hx]
  by_cases he : Even xs.length
  · simp only [base_even n he, ite_eq_left he]
    rcases le_total (3*h) (left n xs) with hlo|hhi
    · have hs := hp _ _ hlo h₁ s.floor h₂
      exact sub_le_iff_le_add'.mp (abs_le.mp hs).2
    have hempty : min (cut n xs) (left n xs/3) ≤ h :=
      (min_le_right _ _).trans (by linarith only [hhi])
    rw [empty_above n hempty, sum_empty, add_zero, plus_small hhi,
      plus_small (R := left n xs) (z := cut n xs) (by linarith only [s.floor, hhi])]
    exact le_add_of_nonneg_right hε.le
  · simp only [base_odd n he, ite_eq_right he]
    have hs := hm _ _ (s.negative (Nat.not_even_iff_odd.mp he)) h₁ s.floor h₂
    exact sub_le_iff_le_add'.mp (abs_le.mp hs).2

end WuChen.Tree
end

/-
Apache-2.0. Local price comparison for the two stopping policies in WuPackPolicy.
The dropped term is evaluated at the upper end, while the actual residual node
uses the lower end of the same cell. The error below accounts for the gap.
-/

noncomputable section
namespace WuChen.Tree
open Filter Finset Mesh Pack WuChen.Ideal
open scoped Classical

variable {n i : ℕ} {xs : List ℕ}

private theorem drop_price {δ : ℝ} (s : State n xs) (hi : i ∈ next n xs)
    (hd : Drop (top n) D xs i)
    (hgap : ∀ R : ℝ, ∀ j : ℕ, R ≤ 1 → h ≤ bot n j → 2*top n j ≤ R →
      |minus R (top n j) - minus R (bot n j)| ≤ δ) :
    0 ≤ credit n (xs ++ [i]) + fee n xs i + δ := by
  have hx : xs ≠ [] := by
    intro he
    subst xs
    simp [Drop] at hd
  have hf := s.frame_snoc hi
  have hp := hf.last_pos
  have hb' := hd.ratio_bounds hf
  have hr : (left n xs / top n i - 1) * top n i = left n (xs ++ [i]) :=
    ratio_residual hf rfl
  change 3 ≤ left n xs / top n i ∧ left n xs / top n i ≤ 3065/1000 at hb'
  have hl : 2*top n i ≤ left n (xs ++ [i]) := by
    rw [left_snoc]
    linarith only [(le_div_iff₀ hp).mp hb'.1]
  have hu : left n (xs ++ [i]) ≤ 4*top n i := by
    rw [left_snoc]
    linarith only [hp, (div_le_iff₀ hp).mp hb'.2]
  have ht := hgap _ i ((s.next hi).left_le.trans (by norm_num [D])) (bot_ge (edge_h n) hi) hl
  have hsub : (left n (xs ++ [i]) - top n i) / top n i = left n xs / top n i - 2 := by
    apply (div_eq_iff hp.ne').mpr
    rw [← hr]
    ring
  rw [minus_first hp hl hu, hsub] at ht
  rw [credit_snoc, ite_eq_left hd.even, on_snoc hi hx, fee, ite_eq_left hd]
  linarith only [(abs_le.mp ht).2]

private theorem charge_price (s : State n xs) (hi : i ∈ next n xs)
    (hc : Charge (top n) xs i) :
    shifted n ideal xs i = credit n (xs ++ [i]) + fee n xs i := by
  have ho := Nat.not_even_iff_odd.mpr hc.odd
  have hx : xs ≠ [] := by intro hnil; simp [hnil] at ho
  have hf := s.frame_snoc hi
  have hr : left n xs / top n i < 5/2 := by
    rcases hc with h'|h' <;> exact ratio_lt h'.1 hf
  have hl : left n (xs ++ [i]) ≤ 3 * bot n i := by
    have hb' := bot_ge (edge_h n) hi
    unfold h at hb'
    have hg : top n i - bot n i = step n := by unfold bot; ring
    rw [left_snoc]
    linarith only [(div_lt_iff₀ hf.last_pos).mp hr, hb', hg, step_le n]
  rw [credit_snoc, ite_eq_right ho, on_snoc hi hx, plus_small hl, fee,
    ite_eq_right (paid_not_dropped hc), ite_eq_left hc]
  change plus (budget n xs i) (budget n xs i / 3) = _
  rw [plus_third]
  ring

private theorem child_price {δ : ℝ} (hδ : 0 ≤ δ) (s : State n xs) (hi : i ∈ next n xs)
    (hgap : ∀ R : ℝ, ∀ j : ℕ, R ≤ 1 → h ≤ bot n j → 2*top n j ≤ R →
      |minus R (top n j) - minus R (bot n j)| ≤ δ) :
    (if Charge (top n) xs i then shifted n ideal xs i else 0) +
      (if openStep n xs i then credit n (xs ++ [i]) else 0) ≤
    credit n (xs ++ [i]) + fee n xs i + δ := by
  by_cases hc : Charge (top n) xs i
  · have hx : ¬openStep n xs i := fun he => he.2 hc
    rw [ite_eq_left hc, ite_eq_right hx, add_zero, charge_price s hi hc]
    exact le_add_of_nonneg_right hδ
  rw [ite_eq_right hc, zero_add]
  by_cases hd : Drop (top n) D xs i
  · have hx : ¬openStep n xs i := fun he => he.1 hd
    rw [ite_eq_right hx]
    exact drop_price s hi hd hgap
  rw [ite_eq_left (show openStep n xs i from ⟨hd, hc⟩), fee, ite_eq_right hd, ite_eq_right hc, add_zero]
  exact le_add_of_nonneg_right hδ


theorem grid_rate_bound (n : ℕ) (xs : List ℕ) :
    ∑ i ∈ next n xs, wt n i * rate n xs i ≤ 1/h := by
  calc
    _ ≤ ∑ i ∈ next n xs, wt n i := by
      exact sum_le_sum fun i hi =>
        mul_le_of_le_one_right (wt_pos h_pos (edge_h _) hi).le (rate_le n i xs)
    _ ≤ ∑ i ∈ cells n h a, wt n i :=
      sum_le_sum_of_subset_of_nonneg (next_sub n xs)
        (fun _ hi _ => (wt_pos h_pos (edge_h _) hi).le)
    _ ≤ _ := grid_weight_cap (edge_h n) le_rfl (hb.le.trans ba.le) a_one.le

theorem priced_step_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ xs : List ℕ, State n xs →
      outgoing n (wt n) ideal xs +
        (∑ i ∈ live n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])) ≤
      credit n xs +
        (∑ i ∈ next n xs, (wt n i * rate n xs i) * fee n xs i) + ε := by
  let δ := ε/2*h
  have hδ := mul_pos (half_pos hε) h_pos
  filter_upwards [normal_step_grid (half_pos hε), minus_cell_gap hδ] with n hn hg xs s
  let w := fun i => wt n i * rate n xs i
  let c := fun i => credit n (xs ++ [i])
  let f := fun i => if Charge (top n) xs i then shifted n ideal xs i else 0
  let g := fun i => if openStep n xs i then c i else 0
  have h₁ : normal n ideal xs + (∑ i ∈ next n xs, w i * c i) ≤ credit n xs + ε/2 := hn xs s
  have h₂ : (∑ i ∈ next n xs, w i * g i) = ∑ i ∈ live n xs, w i * c i := by
    rw [live, sum_filter]
    apply sum_congr rfl
    intro i _
    unfold g
    split <;> simp
  have h₃ : (∑ i ∈ next n xs, w i * δ) ≤ ε/2 := by
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (grid_rate_bound n xs) hδ.le).trans_eq
    field_simp [h_pos.ne']
  have hs : (∑ i ∈ next n xs, w i * (f i + g i)) ≤
      ∑ i ∈ next n xs, w i * (c i + fee n xs i + δ) := by
    refine sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (child_price hδ.le s hi hg) ?_
    exact mul_nonneg (wt_pos h_pos (edge_h n) hi).le (rate_pos _ _ _).le
  simp only [mul_add, sum_add_distrib] at hs
  change normal n ideal xs + (∑ i ∈ next n xs, w i * f i) +
      (∑ i ∈ live n xs, w i * c i) ≤
    credit n xs + (∑ i ∈ next n xs, w i * fee n xs i) + ε
  rw [← h₂]
  linarith only [h₁, h₃, hs]

end WuChen.Tree
end

/-
Apache-2.0. Summing signed credits over the finite Wu tree.
The number of layers has a fixed upper bound independent of the mesh.
-/

noncomputable section
namespace WuChen.Tree
open Filter Finset Mesh WuChen.Ideal

private theorem layer_credit {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ xs : List ℕ, State n xs →
      outgoing n (wt n) ideal xs +
        (∑ i ∈ live n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])) ≤
      credit n xs + (∑ i ∈ next n xs, (wt n i * rate n xs i) * fee n xs i) + δ)
    (j : ℕ) :
    layer n (wt n) j (outgoing n (wt n) ideal) + layer n (wt n) (j+1) (credit n) ≤
      layer n (wt n) j (credit n) + debit n j + δ * (1/h)^j := by
  have hb' := layer_bound (wt_nn n)
    (grid_weight_cap (edge_h n) le_rfl (hb.le.trans ba.le) a_one.le) j
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' hδ.le))
  have he := layer_mono (j := j) (wt_nn n)
    (f := fun xs => outgoing n (wt n) ideal xs +
      (∑ i ∈ live n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])))
    (g := fun xs => credit n xs +
      (∑ i ∈ next n xs, (wt n i * rate n xs i) * fee n xs i) + δ * 1)
    (fun xs _ hxs => by simpa only [mul_one] using hs xs hxs.toState)
  rw [layer_add, layer_add, layer_add, layer_mul n (wt n) j δ (fun _ => 1)] at he
  exact he

private theorem running_credit {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ xs : List ℕ, State n xs →
      outgoing n (wt n) ideal xs +
        (∑ i ∈ live n xs, (wt n i * rate n xs i) * credit n (xs ++ [i])) ≤
      credit n xs + (∑ i ∈ next n xs, (wt n i * rate n xs i) * fee n xs i) + δ)
    (k : ℕ) :
    (∑ j ∈ range k, layer n (wt n) j (outgoing n (wt n) ideal)) +
       layer n (wt n) k (credit n) ≤
    657537/100000 + (∑ j ∈ range k, debit n j) + δ * ∑ j ∈ range k, (1/h)^j := by
  induction k with
  | zero => simp [layer, credit]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, mul_add]
    linarith only [ih, layer_credit hδ hs k]

private theorem terminal_credit {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : 0 < k)
    (hz : ∀ n, layer n (wt n) k (credit n) = 0) :
    ∀ᶠ n : ℕ in atTop, (∑ j ∈ range k, layer n (wt n) j (outgoing n (wt n) ideal)) ≤
      657537/100000 + (∑ j ∈ range k, debit n j) + ε := by
  let B := ∑ j ∈ range k, (1/h)^j
  have hB : 0 < B := sum_pos (s := range k) (f := fun j => (1/h)^j)
    (fun j _ => pow_pos (one_div_pos.mpr h_pos) j) ⟨0, mem_range.mpr hk⟩
  have hδ := div_pos hε hB
  filter_upwards [priced_step_grid hδ] with n hn
  have hc := running_credit hδ hn k
  rw [hz n, add_zero, div_mul_cancel₀ _ hB.ne'] at hc
  exact hc

theorem ideal_account {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, account n (wt n) ideal ≤
      657537/100000 + (∑ j ∈ range 729, debit n j) + ε := by
  unfold account
  exact terminal_credit hε 729 (by norm_num) (fun n => layer_end n (wt n) (credit n))

end WuChen.Tree
end
