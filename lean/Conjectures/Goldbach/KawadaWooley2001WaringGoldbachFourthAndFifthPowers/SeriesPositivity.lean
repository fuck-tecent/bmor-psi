import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.SingularSeries

namespace KawadaGauss.PowerCase
open Finset Filter
open scoped Topology ComplexOrder
noncomputable section

private theorem factor_im (t : PowerCase) {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (t.factor p n).im = 0 := by
  rw [t.factor_eq_count]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_im]

/-- The positive constant is uniform over all admissible target integers. -/
theorem singularSeries_uniform_lower (t : PowerCase) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, t.admissible n → c ≤ (t.singularSeries n).re := by
  classical
  obtain ⟨b,hb,hb_le⟩ := t.singularSeries_majorant
  have hnonneg q : 0 ≤ b q := (norm_nonneg _).trans (hb_le q 0)
  let d (p : Nat.Primes) := ∑ i ∈ range 5, b (p.val^(i+1))
  have hd : Summable d := by
    apply summable_sum
    intro i _
    exact hb.comp_injective ((Nat.pow_left_injective (by omega : i+1 ≠ 0)).comp Subtype.val_injective)
  have hd0 (p : Nat.Primes) : 0 ≤ d p := sum_nonneg fun _ _ => hnonneg _
  have hdev (p : Nat.Primes) (n : ℕ) : ‖t.factor p.val n - 1‖ ≤ d p := by
    have hcut : t.cutoff p.val ≤ 5 := by cases t <;> simp [cutoff] <;> split <;> decide
    have he : t.factor p.val n - 1 = ∑ j ∈ range (t.cutoff p.val), t.term (p.val^(j+1)) n := by
      simp [factor, sum_range_succ', term]
    rw [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hb_le _ n)).trans ?_)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hcut) (fun _ _ _ => hnonneg _)
  let small (p : Nat.Primes) := ((p.val^t.cutoff p.val : ℕ) : ℝ) /
    (((p.val^t.cutoff p.val).totient : ℕ) : ℝ)^t.arity
  have hsmall (p : Nat.Primes) : 0 < small p := by
    have hpos := pow_pos p.prop.pos (t.cutoff p.val)
    have htot := Nat.totient_pos.mpr hpos
    dsimp only [small]
    positivity
  let l (p : Nat.Primes) := if d p < 1/2 then 1-d p else small p
  have hl (p : Nat.Primes) : 0 < l p := by
    dsimp only [l]
    split_ifs <;> first | linarith | exact hsmall p
  have hl_le (p : Nat.Primes) {n : ℕ} (hn : t.admissible n) :
      l p ≤ ‖t.factor p.val n‖ := by
    dsimp only [l]
    split_ifs
    · have ht := norm_sub_norm_le (1 : ℂ) (t.factor p.val n)
      rw [norm_one,norm_sub_rev] at ht
      linarith [hdev p n]
    · have : Fact p.val.Prime := ⟨p.prop⟩
      exact (t.factor_re_lower hn).trans (Complex.re_le_norm _)
  have hldev : Summable fun p => ‖l p - 1‖ := hd.congr_cofinite (by
    filter_upwards [hd.tendsto_cofinite_zero.eventually_lt_const (show 0 < (1 / 2 : ℝ) by norm_num)]
      with p hp
    rw [show l p = 1 - d p from ite_eq_left hp, show 1 - d p - 1 = -d p by ring,
      norm_neg, Real.norm_of_nonneg (hd0 p)])
  have hmp : Multipliable l := by simpa using multipliable_one_add_of_summable hldev
  have hne : (∏' p, l p) ≠ 0 := by
    simpa using tprod_one_add_ne_zero_of_summable (f := fun p => l p - 1)
      (fun p => by simpa using (hl p).ne') hldev
  refine ⟨∏' p, l p, lt_of_le_of_ne (tprod_nonneg fun p => (hl p).le) hne.symm, fun n hn => ?_⟩
  have hprod := t.hasProd_factor n
  have hs : 0 ≤ t.singularSeries n := by
    apply ge_of_tendsto hprod
    exact .of_forall fun S => prod_nonneg fun p _ => by
      have : Fact p.val.Prime := ⟨p.prop⟩
      exact Complex.nonneg_iff.mpr
        ⟨(hsmall p).le.trans (t.factor_re_lower hn),
          (factor_im t n).symm⟩
  rw [Complex.re_eq_norm.mpr hs]
  exact le_of_tendsto_of_tendsto' hmp.hasProd hprod.norm
    (fun S => Finset.prod_le_prod₀ (fun p _ => (hl p).le) (fun p _ => hl_le p hn))

/-- The arithmetic factor on the truncated major arcs has a positive lower bound,
uniform in the upper denominator bound and the admissible target. -/
theorem truncated_series_uniform_lower (t : PowerCase) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in atTop, ∀ n : ℕ, t.admissible n →
      c ≤ (∑ q ∈ Icc 1 Q, t.term q n).re := by
  obtain ⟨c,hc,hpos⟩ := t.singularSeries_uniform_lower
  obtain ⟨b,hb,hle⟩ := t.singularSeries_majorant
  have hU : TendstoUniformly (fun i n => ∑ q ∈ range i, t.term q n) t.singularSeries atTop :=
    tendstoUniformly_tsum_nat hb hle
  have hQ : Tendsto (fun Q : ℕ => Q+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hQ.eventually (Metric.tendstoUniformly_iff.mp hU _ (half_pos hc))] with Q h n hn
  have he : ∑ q ∈ Icc 1 Q, t.term q n = ∑ q ∈ range (Q+1), t.term q n := by
    refine sum_subset (fun q hq => mem_range.mpr (by have := (mem_Icc.mp hq).2; omega)) ?_
    intro q hq hnot
    simp only [mem_Icc,not_and] at hnot
    have h0 : q=0 := by have := mem_range.mp hq; omega
    simp [h0,term,singularTerm]
  rw [he]
  have h' := h n
  rw [dist_eq_norm] at h'
  have hre := Complex.re_le_norm (t.singularSeries n - ∑ q ∈ range (Q+1), t.term q n)
  rw [Complex.sub_re] at hre
  linarith [hpos n hn]

end
end KawadaGauss.PowerCase
