import Conjectures.Cuts.Refuted0433ff96e50a765e89f3b86
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperOrderIntegration

namespace Conjectures.Goldbach.Ford.Order

open Finset Real MeasureTheory Erdos859Verification

noncomputable def peakWeight {k : ℕ} (v : ℕ) (x : Fin k → ℝ) : ℝ :=
  exp (-(log 2) * (topLevel (height v x) : ℝ))

theorem height_top_nonneg {k v : ℕ} (x : Fin k → ℝ) : 0 ≤ topLevel (height v x) := by
  apply le_trans _ (le_top _ 0)
  simp [height]

theorem peakWeight_nonneg {k v : ℕ} (x : Fin k → ℝ) : 0 ≤ peakWeight v x := (exp_pos _).le

theorem peakWeight_le_one {k v : ℕ} (x : Fin k → ℝ) : peakWeight v x ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by norm_num)))
    (by exact_mod_cast height_top_nonneg x)

theorem peakWeight_le_deficit {k v : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ Set.Icc (fun _ => 0) (fun _ => 1)) :
    peakWeight v x ≤ 2 * exp (log 2 * fordCubeDeficit v x) := by
  classical
  have htop : (0 : ℝ) ≤ topLevel (height v x) := by exact_mod_cast height_top_nonneg x
  have hb : -(topLevel (height v x) : ℝ) - 1 ≤ fordCubeDeficit v x := by
    apply (le_fordCubeDeficit_iff _ _ _).2
    refine ⟨by linarith, fun i => ?_⟩
    let t := (v:ℝ) * fordSortedTuple x i
    have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (hx.1 ((Tuple.sort x) i))
    have htv : t ≤ v := by
      calc t ≤ (v:ℝ)*1 := mul_le_mul_of_nonneg_left (hx.2 ((Tuple.sort x) i)) (Nat.cast_nonneg _)
           _ = _ := mul_one _
    let j : Fin (v+1) := ⟨⌈t⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr htv)⟩
    let S := univ.filter (fun a : Fin k => (v:ℝ)*x a ≤ j.val)
    have hs : (Iic i).map (Tuple.sort x).toEmbedding ⊆ S := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
      refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ (Nat.le_ceil t)⟩
      exact mul_le_mul_of_nonneg_left (Tuple.monotone_sort x (mem_Iic.mp ha)) (Nat.cast_nonneg _)
    have hh := card_le_card hs
    rw [card_map, Fin.card_Iic] at hh
    have h : (i.val:ℝ) + 1 ≤ S.card := by exact_mod_cast hh
    have hj := le_top (height v x) j
    change (S.card : ℤ) - (j.val:ℤ) ≤ _ at hj
    have hr : (S.card:ℝ) - j.val ≤ topLevel (height v x) := by exact_mod_cast hj
    have hc := (abs_le.mp (Nat.abs_sub_ceil_le ht)).1
    change -(topLevel (height v x):ℝ) - 1 ≤ t - (i.val + 1)
    change (S.card:ℝ) - (⌈t⌉₊:ℝ) ≤ topLevel (height v x) at hr
    linarith
  unfold peakWeight
  calc
    _ ≤ exp (log 2 + log 2 * fordCubeDeficit v x) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hb (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    _ = _ := by rw [exp_add, exp_log (by norm_num : (0:ℝ)<2)]

theorem measurable_peakWeight (k v : ℕ) : Measurable (@peakWeight k v) := by
  have hm := (measurable_of_countable (topLevel (v := v))).comp (measurable_height (k := k) v)
  unfold peakWeight
  exact (measurable_const.mul ((measurable_of_countable (fun a : ℤ => (a : ℝ))).comp hm)).exp

theorem topLevel_insert_ge {k v : ℕ} (i : Fin (k+1)) (t : ℝ) (y : Fin k → ℝ) :
    topLevel (height v y) ≤ topLevel (height v (i.insertNth t y)) := by
  let A := peak (height v y)
  calc
    _ = height v y A := (peak_spec _).symm
    _ ≤ height v (i.insertNth t y) A := by rw [height_insert]; split <;> omega
    _ ≤ _ := le_top _ A

theorem peakWeight_insert_le {k v : ℕ} (i : Fin (k+1)) (t : ℝ) (y : Fin k → ℝ) :
    peakWeight v (i.insertNth t y) ≤ peakWeight v y := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (log_nonneg (by norm_num)))
  exact_mod_cast topLevel_insert_ge (v := v) i t y

noncomputable def marked {k : ℕ} (v : ℕ) (i : Fin k) (x : Fin k → ℝ) : ℝ :=
  peakWeight v x * kernel v (peak (height v x)) (x i)

theorem envelope_le_peak {k : ℕ} (v : ℕ) (x : Fin k → ℝ) :
    fordSubsetEnvelope (fun i => log 2 * v * x i) ≤ peakWeight v x + ∑ i, marked v i x := by
  classical
  let j := peak (height v x)
  let S := univ.filter (fun i => (v:ℝ)*x i ≤ j.val)
  have hj := peak_spec (height v x)
  change (S.card : ℤ) - (j.val:ℤ) = topLevel (height v x) at hj
  have hcast : (S.card : ℝ) - (j.val:ℝ) = (topLevel (height v x):ℝ) := by exact_mod_cast hj
  have hpow : (2:ℝ)^S.card = exp (log 2 * (S.card:ℝ)) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have hinv : 1 / (2:ℝ)^S.card ≤ peakWeight v x := by
    rw [hpow, one_div, ← exp_neg]
    apply exp_le_exp.mpr
    rw [← hcast]
    nlinarith [mul_nonneg (log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val)]
  have heq (i : Fin k) (hi : i ∈ S) :
      exp (log 2*v*x i) / (2:ℝ)^S.card = marked v i x := by
    have hh := (mem_filter.mp hi).2
    change _ = exp (-(log 2) * (topLevel (height v x) : ℝ)) * kernel v j (x i)
    rw [hpow, ← exp_sub, ← hcast]
    unfold kernel
    simp only [hh, ↓reduceIte]
    rw [← exp_add]; congr 1; ring
  calc
    _ ≤ (1 + ∑ i ∈ S, exp (log 2*v*x i)) / (2:ℝ)^S.card := fordSubsetEnvelope_le _ S
    _ = 1 / (2:ℝ)^S.card + ∑ i ∈ S, exp (log 2*v*x i) / (2:ℝ)^S.card := by rw [add_div, Finset.sum_div]
    _ ≤ peakWeight v x + ∑ i ∈ S, marked v i x := add_le_add hinv (by exact (sum_congr rfl heq).le)
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (peakWeight_nonneg x) (kernel_nonneg ..))

theorem marked_nonneg {k v : ℕ} (i : Fin k) (x : Fin k → ℝ) : 0 ≤ marked v i x :=
  mul_nonneg (peakWeight_nonneg x) (kernel_nonneg ..)

theorem marked_le_one {k v : ℕ} (i : Fin k) (x : Fin k → ℝ) : marked v i x ≤ 1 := by
  calc
    _ ≤ 1 * kernel v (peak (height v x)) (x i) := mul_le_mul_of_nonneg_right (peakWeight_le_one x) (kernel_nonneg ..)
    _ ≤ 1 := by rw [one_mul]; exact kernel_le_one ..

theorem measurable_marked {k v : ℕ} (i : Fin k) : Measurable (marked v i) := by
  have hm := (measurable_of_countable (peak (v := v))).comp (measurable_height (k := k) v)
  apply (measurable_peakWeight k v).mul
  have hh : Measurable fun x : Fin k → ℝ => ((peak (height v x)).val:ℝ) :=
    (measurable_of_countable (fun j : Fin (v+1) => (j.val:ℝ))).comp hm
  unfold kernel
  apply Measurable.ite (measurableSet_le (measurable_const.mul (measurable_pi_apply i)) hh) <;> fun_prop

theorem peakWeight_integrable {k v : ℕ} : IntegrableOn (@peakWeight k v) (unitCube k) := by
  apply Measure.integrableOn_of_bounded isCompact_Icc.measure_ne_top (measurable_peakWeight k v).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (peakWeight_nonneg x)).symm ▸ peakWeight_le_one x

theorem marked_integrable {k v : ℕ} (i : Fin k) : IntegrableOn (marked v i) (unitCube k) := by
  apply Measure.integrableOn_of_bounded isCompact_Icc.measure_ne_top (measurable_marked i).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (marked_nonneg i x)).symm ▸ marked_le_one i x

end Conjectures.Goldbach.Ford.Order
