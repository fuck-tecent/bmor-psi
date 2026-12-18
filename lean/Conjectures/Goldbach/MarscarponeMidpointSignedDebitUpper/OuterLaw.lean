import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.OuterSum

namespace SignedDebit
open Finset Filter MidpointWindow MidpointRows
open scoped Classical Topology
noncomputable section

variable {B : ℝ}

def inertBands {a b : ℝ} (ha : k ≤ a) (hb : b ≤ yStar) : Bands (Case B) (seq B) a b where
  cells j := region j.N j.q
  pos j := position j.N
  wt j p := (1-signq j.q p)/p
  nonneg j p := div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (sign_bound _ _)))
    (Nat.cast_nonneg _)
  loc _ _ _ _ _ := by
    filter_upwards [tendN.eventually_gt_atTop 1] with j hj
    exact fun p hp => cell_loc hj (mem_filter.mp hp).1
  split _ _ _ _ hxy hyz _ := by
    filter_upwards [tendN.eventually_gt_atTop 1] with j hj
    exact clean_split hj hxy hyz _ _
  law _ _ hx hxy hy := inert_limit (ha.trans hx) hxy (hy.trans hb) ends

theorem mass_limit {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc x₀ (c/2)))
    (hg : ContinuousOn g (Set.Icc (c/2) yStar)) :
    Tendsto (fun j : Case B => mass j.N j.q f g) (seq B)
      (𝓝 ((∫ t in x₀..(c/2), f t/t) + ∫ t in (c/2)..yStar, g t/t)) := by
  have hx : 0 < x₀ := by norm_num [x₀]
  have h₁ : x₀ < k := by norm_num [x₀,k]
  have h₂ : k < c/2 := by norm_num [k,c]
  have h₃ : c/2 < yStar := by norm_num [c,yStar]
  have hf₁ := hf.mono (Set.Icc_subset_Icc le_rfl h₂.le)
  have hf₂ := hf.mono (Set.Icc_subset_Icc h₁.le le_rfl)
  have hi : IntervalIntegrable (fun t => f t/t) MeasureTheory.volume x₀ k := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h₁.le]
    exact hf₁.div continuousOn_id (fun t ht => (hx.trans_le ht.1).ne')
  have hj : IntervalIntegrable (fun t => f t/t) MeasureTheory.volume k (c/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h₂.le]
    exact hf₂.div continuousOn_id (fun t ht => ((hx.trans h₁).trans_le ht.1).ne')
  have hl₁ := (primeBands hx ends tendN (size_case (B := B))).limit hx h₁ hf₁
  have hl₂ := (inertBands (B := B) le_rfl h₃.le).limit (hx.trans h₁) h₂ hf₂
  have hl₃ := (inertBands (B := B) h₂.le le_rfl).limit ((hx.trans h₁).trans h₂) h₃ hg
  have ht := (hl₁.add hl₂).add hl₃
  rw [intervalIntegral.integral_add_adjacent_intervals hi hj] at ht
  apply ht.congr'
  filter_upwards [(tendsto_comap (f := @Case.N B)).eventually (eventually_ge_atTop 2)] with j hj
  exact (mass_parts (q := j.q) hj f g).symm

theorem outer_law (B : ℝ) : OuterLaw B := by
  intro f g hf hg δ hd
  have he := (mass_limit (B := B) hf hg).eventually_lt_const (lt_add_of_pos_right _ hd)
  filter_upwards [eventually_comap.mp he] with N hN
  intro q inst hq
  exact (hN ⟨N,q,inst,hq⟩ rfl).le

theorem debit_from_rows (hB : 0 < B) (hb : BaseBounds B) (hc : CreditBounds B) :
    DebitUpper B :=
  debit_from_bounds hB hb hc (outer_law B)

end
end SignedDebit
