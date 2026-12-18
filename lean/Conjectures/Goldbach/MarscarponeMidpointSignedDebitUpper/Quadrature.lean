import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Profile

namespace SignedDebit
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

theorem divide_interval {a b d : ℝ} (hab : a < b) (hd : 0 < d) (P : ℝ → ℝ → Prop)
    (small : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < d → P x y)
    (join : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z) :
    P a b := by
  have aux (n : ℕ) : ∀ y, a < y → y ≤ b → y-a < n*d → P a y := by
    induction n with
    | zero => intro y h _ h'; simp at h'; linarith
    | succ n ih =>
      intro y hy hyb h
      by_cases he : y-a < d
      · exact small a y le_rfl hy hyb he
      push_cast at h
      let m := (a + n*d + y - d)/2
      by_cases hn : y-a < n*d
      · exact ih y hy hyb hn
      have hm : a < m := by unfold m; linarith
      have hm' : m < y := by unfold m; linarith
      exact join a m y le_rfl hm hm' hyb (ih m hm (hm'.le.trans hyb) (by unfold m; linarith))
        (small m y hm.le hm' hyb (by unfold m; linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  exact aux n b hab le_rfl ((div_lt_iff₀ hd).mp hn)

structure Bands (ι : Type) (F : Filter ι) (a b : ℝ) where
  cells : ι → ℝ → ℝ → Finset ℕ
  pos : ι → ℕ → ℝ
  wt : ι → ℕ → ℝ
  nonneg : ∀ i p, 0 ≤ wt i p
  loc : ∀ x y, a ≤ x → x < y → y ≤ b →
    ∀ᶠ i in F, ∀ p ∈ cells i x y, pos i p ∈ Set.Icc x y
  split : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b →
    ∀ᶠ i in F, cells i x z = cells i x y ∪ cells i y z ∧
      Disjoint (cells i x y) (cells i y z)
  law : ∀ x y, a ≤ x → x < y → y ≤ b →
    Tendsto (fun i => ∑ p ∈ cells i x y, wt i p) F (𝓝 (Real.log (y/x)))

variable {ι : Type} {F : Filter ι} {a b : ℝ}

def Bands.eval (s : Bands ι F a b) (f : ℝ → ℝ) (i : ι) (x y : ℝ) : ℝ :=
  ∑ p ∈ s.cells i x y, f (s.pos i p) * s.wt i p

theorem Bands.upper (s : Bands ι F a b) (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in F, s.eval f i a b ≤ ∫ t in a..b, (f t + ε)/t := by
  obtain ⟨d,hd,hdis⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/4) (by positivity)
  have hint (x y : ℝ) (hx : a ≤ x) (hy : x < y) (hz : y ≤ b) :
      IntervalIntegrable (fun t => (f t + ε)/t) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hy.le]
    exact ((hf.mono (Set.Icc_subset_Icc hx hz)).add continuousOn_const).div
      continuousOn_id (fun t ht => ((ha.trans_le hx).trans_le ht.1).ne')
  refine divide_interval hab hd
    (fun x y => ∀ᶠ i in F, s.eval f i x y ≤ ∫ t in x..y, (f t + ε)/t) ?_ ?_
  · intro x y hx hy hz hxy
    have hx₀ := ha.trans_le hx
    have hlog := Real.log_pos ((one_lt_div hx₀).mpr hy)
    have hv (t : ℝ) (ht : t ∈ Set.Icc x y) : |f t - f x| < ε/4 := by
      have ht' : t ∈ Set.Icc a b := ⟨hx.trans ht.1,ht.2.trans hz⟩
      rw [← Real.dist_eq]
      exact hdis t ht' x ⟨hx,hy.le.trans hz⟩ (by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2])
    have hgap : (f x + ε/4) * Real.log (y/x) < (f x + ε/2) * Real.log (y/x) :=
      mul_lt_mul_of_pos_right (by linarith) hlog
    have hi : IntervalIntegrable (fun t => (f x+ε/2)*(1/t)) volume x y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hy.le]
      exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun t ht => (hx₀.trans_le ht.1).ne'))
    have hm := intervalIntegral.integral_mono_on hy.le hi (hint x y hx hy hz) (by
      intro t ht
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by linarith [(abs_lt.mp (hv t ht)).1])
        (hx₀.le.trans ht.1))
    rw [intervalIntegral.integral_const_mul, integral_one_div (by
      rw [Set.uIcc_of_le hy.le]; exact fun h => (not_le.mpr hx₀) h.1)] at hm
    filter_upwards [((s.law x y hx hy hz).const_mul (f x + ε/4)).eventually_lt_const hgap,
      s.loc x y hx hy hz] with i hi' hl
    apply le_trans _ (hi'.le.trans hm)
    rw [Finset.mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (by linarith [(abs_lt.mp (hv _ (hl p hp))).2]) (s.nonneg i p)
  · intro x y z hx hy hz hzb h₁ h₂
    filter_upwards [h₁,h₂,s.split x y z hx hy hz hzb] with i hi hj hs
    unfold Bands.eval at *
    rw [hs.1,sum_union hs.2,← intervalIntegral.integral_add_adjacent_intervals
      (hint x y hx hy (hz.le.trans hzb)) (hint y z (hx.trans hy.le) hz hzb)]
    exact add_le_add hi hj

theorem Bands.limit (s : Bands ι F a b) (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun i => s.eval f i a b) F (𝓝 (∫ t in a..b, f t/t)) := by
  have hlog := Real.log_pos ((one_lt_div ha).mpr hab)
  have aux (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc a b)) (v : ℝ)
      (hv : (∫ t in a..b, g t/t) < v) : ∀ᶠ i in F, s.eval g i a b < v := by
    let I := ∫ t in a..b, g t/t
    let ε := (v-I)/Real.log (b/a)/2
    have hd : 0 < v-I := sub_pos.mpr hv
    have he : 0 < ε := by unfold ε; positivity
    have h₁ : IntervalIntegrable (fun t => g t/t) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab.le]
      exact hg.div continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
    have h₂ : IntervalIntegrable (fun t => ε*(1/t)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab.le]
      exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun t ht => (ha.trans_le ht.1).ne'))
    filter_upwards [s.upper ha hab hg he] with i hi
    apply hi.trans_lt
    simp_rw [show ∀ t : ℝ, (g t+ε)/t = g t/t + ε*(1/t) by intro t; ring]
    rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
      integral_one_div (by rw [Set.uIcc_of_le hab.le]; exact fun h => (not_le.mpr ha) h.1)]
    have heq : ε * Real.log (b/a) = (v-I)/2 := by unfold ε; field_simp
    rw [heq]
    change I + _ < v
    linarith
  refine tendsto_order.mpr ⟨?_,aux f hf⟩
  intro v hv
  have h := aux (fun t => -f t) hf.neg (-v) (by
    simp only [neg_div,intervalIntegral.integral_neg,neg_lt_neg_iff,hv])
  filter_upwards [h] with i hi
  simpa only [Bands.eval,neg_mul,sum_neg_distrib,neg_lt_neg_iff] using hi

end
end SignedDebit
