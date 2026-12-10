import Mathlib

namespace SmallCondParityReflected

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

/-! ### Section 1: Euler product holomorphicity and uniform strip bounds -/

noncomputable def deltaFn (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

noncomputable def Afn (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2

noncomputable def Bfn (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

noncomputable def tailQ (q : ℕ) (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then Afn p z else 1

noncomputable def Efn (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, Bfn p z) * tailQ q z

noncomputable def Sfn (N : ℕ) (z : ℂ) : ℂ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), deltaFn q * (q : ℂ) ^ (-z) * Efn q z

lemma finset_prod_le_prod_of_nonneg {A : Finset ℕ} {a b : ℕ → ℝ}
    (ha : ∀ p ∈ A, 0 ≤ a p) (hab : ∀ p ∈ A, a p ≤ b p) :
    ∏ p ∈ A, a p ≤ ∏ p ∈ A, b p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hxa : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hxab : a x ≤ b x := hab x (Finset.mem_insert_self x s)
    have hs_nonneg : 0 ≤ ∏ p ∈ s, a p :=
      Finset.prod_nonneg (fun p hp => ha p (Finset.mem_insert_of_mem hp))
    have hs_le : ∏ p ∈ s, a p ≤ ∏ p ∈ s, b p :=
      ih (fun p hp => ha p (Finset.mem_insert_of_mem hp))
        (fun p hp => hab p (Finset.mem_insert_of_mem hp))
    exact mul_le_mul hxab hs_le hs_nonneg (le_trans hxa hxab)

lemma norm_finset_prod_sub_one_le
    {U : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℕ → ℝ}
    (hg_nonneg : ∀ p, 0 ≤ g p)
    (hbound : ∀ p, ∀ z ∈ U, ‖f p z - 1‖ ≤ g p)
    (A : Finset ℕ) {z : ℂ} (hz : z ∈ U) :
    ‖(∏ p ∈ A, f p z) - 1‖ ≤ (∏ p ∈ A, (1 + g p)) - 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    set P : ℂ := ∏ p ∈ A, f p z
    set Q : ℝ := ∏ p ∈ A, (1 + g p)
    have h1 : ‖f a z - 1‖ ≤ g a := hbound a z hz
    have h2 : ‖P - 1‖ ≤ Q - 1 := ih
    have hident : f a z * P - 1 = (f a z - 1) * (P - 1) + (f a z - 1) + (P - 1) := by ring
    rw [hident]
    have htri1 : ‖(f a z - 1) * (P - 1) + (f a z - 1) + (P - 1)‖ ≤
        ‖(f a z - 1) * (P - 1) + (f a z - 1)‖ + ‖P - 1‖ := norm_add_le _ _
    have htri2 : ‖(f a z - 1) * (P - 1) + (f a z - 1)‖ ≤
        ‖(f a z - 1) * (P - 1)‖ + ‖f a z - 1‖ := norm_add_le _ _
    have hmul : ‖(f a z - 1) * (P - 1)‖ ≤ g a * (Q - 1) := by
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (hg_nonneg a)
    linarith

lemma finset_prod_one_add_le_exp
    {g : ℕ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (A : Finset ℕ) :
    ∏ p ∈ A, (1 + g p) ≤ Real.exp (∑ p ∈ A, g p) := by
  rw [Real.exp_sum]
  exact finset_prod_le_prod_of_nonneg
    (fun p _ => by linarith [hg_nonneg p])
    (fun p _ => by linarith [Real.add_one_le_exp (g p)])

lemma norm_finset_prod_le_exp_tsum
    {U : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℕ → ℝ}
    (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_sum : Summable g)
    (hbound : ∀ p, ∀ z ∈ U, ‖f p z - 1‖ ≤ g p)
    (A : Finset ℕ) {z : ℂ} (hz : z ∈ U) :
    ‖∏ p ∈ A, f p z‖ ≤ Real.exp (∑' p, g p) := by
  rw [norm_prod]
  have h1 : ∏ p ∈ A, ‖f p z‖ ≤ ∏ p ∈ A, (1 + g p) := by
    refine finset_prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _) (fun p _ => ?_)
    have hfp : ‖f p z‖ ≤ ‖f p z - 1‖ + 1 := by
      have h := norm_add_le (f p z - 1) (1 : ℂ)
      simpa [sub_add_cancel] using h
    linarith [hbound p z hz]
  have h2 : ∏ p ∈ A, (1 + g p) ≤ Real.exp (∑ p ∈ A, g p) :=
    finset_prod_one_add_le_exp hg_nonneg A
  have h3 : Real.exp (∑ p ∈ A, g p) ≤ Real.exp (∑' p, g p) :=
    Real.exp_le_exp.mpr (hg_sum.sum_le_tsum A (fun p _ => hg_nonneg p))
  linarith

lemma norm_tprod_le_exp_tsum
    {U : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℕ → ℝ}
    (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_sum : Summable g)
    (hbound : ∀ p, ∀ z ∈ U, ‖f p z - 1‖ ≤ g p)
    {z : ℂ} (hz : z ∈ U) :
    ‖∏' p : ℕ, f p z‖ ≤ Real.exp (∑' p, g p) := by
  have hsum_z : Summable (fun p => ‖f p z - 1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound p z hz) hg_sum
  have hmul_z : Multipliable (fun p => f p z) := by
    have h := Complex.multipliable_one_add_of_summable hsum_z.of_norm
    simpa [add_sub_cancel] using h
  refine le_of_tendsto hmul_z.hasProd.norm ?_
  exact Eventually.of_forall fun A => by
    simpa [norm_prod] using norm_finset_prod_le_exp_tsum hg_nonneg hg_sum hbound A hz

lemma differentiableOn_tprod_of_bound
    {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℂ} {g : ℕ → ℝ}
    (hf_diff : ∀ p, DifferentiableOn ℂ (f p) U)
    (hg_nonneg : ∀ p, 0 ≤ g p)
    (hg_sum : Summable g)
    (hbound : ∀ p, ∀ z ∈ U, ‖f p z - 1‖ ≤ g p) :
    DifferentiableOn ℂ (fun z => ∏' p : ℕ, f p z) U := by
  let M : ℝ := Real.exp (∑' p, g p)
  have hM_nonneg : 0 ≤ M := (Real.exp_pos _).le
  let bound : ℕ → ℝ := fun N => M * (Real.exp ((∑' p, g p) - ∑ p ∈ Finset.range N, g p) - 1)
  have hpoint : ∀ N : ℕ, ∀ z ∈ U,
      ‖(∏' p : ℕ, f p z) - ∏ p ∈ Finset.range N, f p z‖ ≤ bound N := by
    intro N z hz
    have hsum_z : Summable (fun p => ‖f p z - 1‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound p z hz) hg_sum
    have hmul_z : Multipliable (fun p => f p z) := by
      have h := Complex.multipliable_one_add_of_summable hsum_z.of_norm
      simpa [add_sub_cancel] using h
    have htend : Filter.Tendsto
        (fun S : Finset ℕ => ‖(∏ p ∈ S, f p z) - ∏ p ∈ Finset.range N, f p z‖)
        Filter.atTop (nhds ‖(∏' p : ℕ, f p z) - ∏ p ∈ Finset.range N, f p z‖) :=
      (hmul_z.hasProd.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend ?_
    refine Filter.eventually_atTop.mpr ⟨Finset.range N, ?_⟩
    intro S hsub
    have hsplit : ∏ p ∈ S, f p z =
        (∏ p ∈ Finset.range N, f p z) * (∏ p ∈ S \ Finset.range N, f p z) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hdiff : (∏ p ∈ S, f p z) - ∏ p ∈ Finset.range N, f p z =
        (∏ p ∈ Finset.range N, f p z) * ((∏ p ∈ S \ Finset.range N, f p z) - 1) := by
      rw [hsplit]
      ring
    rw [hdiff, norm_mul]
    have hA : ‖∏ p ∈ Finset.range N, f p z‖ ≤ M :=
      norm_finset_prod_le_exp_tsum hg_nonneg hg_sum hbound (Finset.range N) hz
    have hsum_sdiff : ∑ p ∈ S \ Finset.range N, g p ≤ (∑' p, g p) - ∑ p ∈ Finset.range N, g p := by
      have hadd : ∑ p ∈ Finset.range N, g p + ∑ p ∈ S \ Finset.range N, g p = ∑ p ∈ S, g p := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      have hle : ∑ p ∈ S, g p ≤ ∑' p, g p :=
        hg_sum.sum_le_tsum S (fun p _ => hg_nonneg p)
      linarith
    have hB : ‖(∏ p ∈ S \ Finset.range N, f p z) - 1‖ ≤
        Real.exp ((∑' p, g p) - ∑ p ∈ Finset.range N, g p) - 1 := by
      have h1 := norm_finset_prod_sub_one_le hg_nonneg hbound (S \ Finset.range N) hz
      have h2 := finset_prod_one_add_le_exp hg_nonneg (S \ Finset.range N)
      have h3 : Real.exp (∑ p ∈ S \ Finset.range N, g p) ≤
          Real.exp ((∑' p, g p) - ∑ p ∈ Finset.range N, g p) :=
        Real.exp_le_exp.mpr hsum_sdiff
      linarith
    exact mul_le_mul hA hB (norm_nonneg _) hM_nonneg
  have hbound_zero : Filter.Tendsto bound Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N => (∑' p, g p) - ∑ p ∈ Finset.range N, g p)
        Filter.atTop (nhds ((∑' p, g p) - ∑' p, g p)) :=
      tendsto_const_nhds.sub hg_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    have h2 : Filter.Tendsto (fun N => Real.exp ((∑' p, g p) - ∑ p ∈ Finset.range N, g p) - 1)
        Filter.atTop (nhds (Real.exp 0 - 1)) :=
      (Real.continuous_exp.tendsto 0 |>.comp h1).sub tendsto_const_nhds
    rw [Real.exp_zero, sub_self] at h2
    simpa [bound] using tendsto_const_nhds.mul h2
  have hunif : TendstoUniformlyOn (fun N z => ∏ p ∈ Finset.range N, f p z)
      (fun z => ∏' p : ℕ, f p z) Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ N in Filter.atTop, bound N < ε :=
      hbound_zero.eventually (gt_mem_nhds hε)
    refine hev.mono ?_
    intro N hN z hz
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hpoint N z hz) hN
  have hfin : ∀ N : ℕ, DifferentiableOn ℂ (fun z => ∏ p ∈ Finset.range N, f p z) U := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have heq : (fun z => ∏ p ∈ Finset.range (N + 1), f p z) =
          (fun z => (∏ p ∈ Finset.range N, f p z) * f N z) := by
        funext z
        exact Finset.prod_range_succ (fun p => f p z) N
      rw [heq]
      exact ih.mul (hf_diff N)
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hfin) hU

noncomputable def eulerMajorant (p : ℕ) : ℝ :=
  (if p = 2 then 4 else 0) + 16 * (1 / (p : ℝ) ^ 2)

lemma eulerMajorant_nonneg (p : ℕ) : 0 ≤ eulerMajorant p := by
  unfold eulerMajorant
  split_ifs <;> positivity

lemma summable_eulerMajorant : Summable eulerMajorant := by
  have h1 : Summable (fun p : ℕ => if p = 2 then (4 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun p hp => by
      have hp2 : p ≠ 2 := by simpa using hp
      simp [hp2]
  have h2 : Summable (fun p : ℕ => (16 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 16
  exact h1.add h2

lemma norm_Afn_sub_one_le {p : ℕ} {z : ℂ} (hp : 2 < p) (hzre : 0 ≤ z.re) :
    ‖Afn p z - 1‖ ≤ (16 : ℝ) * (1 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
  have hnorm_cpow : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-z)
    simp only [Complex.ofReal_natCast, Complex.neg_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (by linarith)
  have hnum : ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have hcast : (p : ℂ) - 1 = Complex.ofReal ((p : ℝ) - 1) := by simp
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hsub : Afn p z - 1 = -(((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2) := by
    unfold Afn
    ring
  rw [hsub, norm_neg, norm_pow, norm_div, hden]
  have hq_le : ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) := by
    gcongr
  have hsq_le :
      (‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1)) ^ 2 ≤ (2 / ((p : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by linarith)) hq_le 2
  have hfin : (2 / ((p : ℝ) - 1)) ^ 2 ≤ (16 : ℝ) * (1 / (p : ℝ) ^ 2) := by
    rw [div_pow, mul_one_div,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1))
        (sq_pos_of_pos hp_pos)]
    nlinarith
  exact le_trans hsq_le hfin

lemma norm_Afn_two_sub_one_le {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖Afn 2 z - 1‖ ≤ 4 := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hnorm_cpow : ‖(2 : ℂ) ^ (-z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos h2_pos (-z)
    simp only [Complex.ofReal_ofNat, Complex.neg_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hnum : ‖(1 : ℂ) - (2 : ℂ) ^ (-z)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (2 : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hsub : Afn 2 z - 1 = -((1 - (2 : ℂ) ^ (-z)) ^ 2) := by
    unfold Afn
    norm_num
  rw [hsub, norm_neg, norm_pow]
  have hsq : ‖(1 : ℂ) - (2 : ℂ) ^ (-z)‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnum 2
  linarith

lemma norm_tailFactor_sub_one_le (q p : ℕ) {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖(if Nat.Prime p ∧ ¬ p ∣ q then Afn p z else 1) - 1‖ ≤ eulerMajorant p := by
  split_ifs with h
  · have hp2 : 2 ≤ p := h.1.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hgt
    · have h1 := norm_Afn_two_sub_one_le hzre
      unfold eulerMajorant
      simp only [↓reduceIte]
      have hpos : (0 : ℝ) ≤ 16 * (1 / (2 : ℝ) ^ 2) := by positivity
      linarith
    · have h1 := norm_Afn_sub_one_le hgt hzre
      unfold eulerMajorant
      have hne : p ≠ 2 := by omega
      simp only [hne, ↓reduceIte, zero_add]
      exact h1
  · simp [eulerMajorant_nonneg p]

lemma differentiable_Afn {p : ℕ} (hp : 2 ≤ p) : Differentiable ℂ (Afn p) := by
  intro z
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-w)) z :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  unfold Afn
  exact (differentiableAt_const (1 : ℂ)).sub
    ((((differentiableAt_const (1 : ℂ)).sub hcpow).div_const ((p : ℂ) - 1)).pow 2)

lemma differentiable_Bfn {p : ℕ} (hp : 2 ≤ p) : Differentiable ℂ (Bfn p) := by
  intro z
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 + w)) z :=
    ((differentiableAt_const (-1 : ℂ)).add differentiableAt_id).const_cpow (Or.inl hp0)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 - w)) z :=
    ((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hp0)
  unfold Bfn
  exact (((differentiableAt_const (1 : ℂ)).sub h1).mul
    ((differentiableAt_const (1 : ℂ)).sub h2)).div_const ((1 - 1 / (p : ℂ)) ^ 2)

lemma norm_Bfn_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖Bfn p z‖ ≤ 16 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have h1 : ‖(p : ℂ) ^ (-1 + z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-1 + z)
    simp only [Complex.ofReal_natCast, Complex.add_re, Complex.neg_re, Complex.one_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (by linarith)
  have h2 : ‖(p : ℂ) ^ (-1 - z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-1 - z)
    simp only [Complex.ofReal_natCast, Complex.sub_re, Complex.neg_re, Complex.one_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (by linarith)
  have hn1 : ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-1 + z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hn2 : ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-1 - z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - 1 / (p : ℂ)‖ := by
    have hcast : (1 : ℂ) - 1 / (p : ℂ) = (((1 : ℝ) - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have h1p : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
      linarith
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact h1p
  have hden_sq : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - 1 / (p : ℂ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden_ge 2
    linarith
  unfold Bfn
  rw [norm_div, norm_mul, norm_pow]
  have hnum_prod : ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ * ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ 4 := by
    nlinarith [norm_nonneg ((1 : ℂ) - (p : ℂ) ^ (-1 + z)), norm_nonneg ((1 : ℂ) - (p : ℂ) ^ (-1 - z))]
  calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ * ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ /
        ‖(1 : ℂ) - 1 / (p : ℂ)‖ ^ 2
      ≤ 4 / (1 / 4 : ℝ) := div_le_div₀ (by norm_num) hnum_prod (by norm_num) hden_sq
    _ = 16 := by norm_num

lemma differentiableOn_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {U : Set ℂ} {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z :=
      funext fun z => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableOn_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {U : Set ℂ} {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z => ∑ i ∈ s, f i z) U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableOn_tailQ (q : ℕ) :
    DifferentiableOn ℂ (tailQ q) {z : ℂ | 0 < z.re} := by
  refine differentiableOn_tprod_of_bound
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun p => ?_) eulerMajorant_nonneg summable_eulerMajorant
    (fun p z hz => norm_tailFactor_sub_one_le q p (le_of_lt hz))
  by_cases h : Nat.Prime p ∧ ¬ p ∣ q
  · simp only [h]
    exact (differentiable_Afn h.1.two_le).differentiableOn
  · simp only [h, ↓reduceIte]
    exact differentiableOn_const 1

lemma norm_tailQ_le (q : ℕ) {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖tailQ q z‖ ≤ Real.exp (∑' p, eulerMajorant p) :=
  norm_tprod_le_exp_tsum (U := {w : ℂ | 0 ≤ w.re}) eulerMajorant_nonneg summable_eulerMajorant
    (fun p _ hw => norm_tailFactor_sub_one_le q p hw) hzre

lemma differentiableOn_Efn (q : ℕ) :
    DifferentiableOn ℂ (Efn q) {z : ℂ | 0 < z.re} := by
  unfold Efn
  refine DifferentiableOn.mul ?_ (differentiableOn_tailQ q)
  refine differentiableOn_finset_prod fun p hp => ?_
  exact (differentiable_Bfn (Nat.prime_of_mem_primeFactors hp).two_le).differentiableOn

lemma norm_Efn_le (q : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖Efn q z‖ ≤ (16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p) := by
  unfold Efn
  rw [norm_mul, norm_prod]
  have hprod : ∏ p ∈ q.primeFactors, ‖Bfn p z‖ ≤ (16 : ℝ) ^ q.primeFactors.card := by
    calc ∏ p ∈ q.primeFactors, ‖Bfn p z‖
        ≤ ∏ _p ∈ q.primeFactors, (16 : ℝ) :=
          finset_prod_le_prod_of_nonneg (fun _ _ => norm_nonneg _)
            (fun p hp => norm_Bfn_le (Nat.prime_of_mem_primeFactors hp).two_le hz0 hz1)
      _ = (16 : ℝ) ^ q.primeFactors.card := by simp
  exact mul_le_mul hprod (norm_tailQ_le q hz0) (norm_nonneg _) (by positivity)

noncomputable def CS (N : ℕ) : ℝ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12),
    ‖deltaFn q‖ * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p))

lemma CS_nonneg (N : ℕ) : 0 ≤ CS N :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma differentiableOn_Sfn (N : ℕ) :
    DifferentiableOn ℂ (Sfn N) {z : ℂ | 0 < z.re} := by
  unfold Sfn
  refine differentiableOn_finset_sum fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcpow : DifferentiableOn ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) {z : ℂ | 0 < z.re} :=
    fun z _ => (differentiableAt_id.neg.const_cpow (Or.inl hq0)).differentiableWithinAt
  exact ((differentiableOn_const (deltaFn q)).mul hcpow).mul (differentiableOn_Efn q)

lemma norm_Sfn_le (N : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖Sfn N z‖ ≤ CS N := by
  unfold Sfn CS
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pow : ‖(q : ℂ) ^ (-z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-z)
    simp only [Complex.ofReal_natCast, Complex.neg_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
  rw [norm_mul, norm_mul]
  calc ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ * ‖Efn q z‖
      ≤ ‖deltaFn q‖ * 1 * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p)) := by
        have h1 : ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ ≤ ‖deltaFn q‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
        exact mul_le_mul h1 (norm_Efn_le q hz0 hz1) (norm_nonneg _) (by positivity)
    _ = ‖deltaFn q‖ * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p)) := by ring


lemma norm_Bfn_small_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : z.re = 1 / 96) :
    ‖Bfn p z‖ ≤ 10 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow1 : ‖(p : ℂ) ^ (-1 + z)‖ = (p : ℝ) ^ (-(95 / 96 : ℝ)) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-1 + z)
    simp only [Complex.ofReal_natCast, Complex.add_re, Complex.neg_re, Complex.one_re, hz] at h
    rw [h]; congr 1; norm_num
  have hpow2 : ‖(p : ℂ) ^ (-1 - z)‖ = (p : ℝ) ^ (-(97 / 96 : ℝ)) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-1 - z)
    simp only [Complex.ofReal_natCast, Complex.sub_re, Complex.neg_re, Complex.one_re, hz] at h
    rw [h]; congr 1; norm_num
  have hden_eq : ‖(1 : ℂ) - 1 / (p : ℂ)‖ = 1 - 1 / (p : ℝ) := by
    have hcast : (1 : ℂ) - 1 / (p : ℂ) = (((1 : ℝ) - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have h1p : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
      linarith
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h1le : (p : ℝ) ^ (-(95 / 96 : ℝ)) ≤ 2 / 3 := by
    have hmono : (p : ℝ) ^ (-(95 / 96 : ℝ)) ≤ (2 : ℝ) ^ (-(95 / 96 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge2 (by norm_num)
    refine hmono.trans ?_
    rw [Real.rpow_neg (by norm_num)]
    have h2 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (95 / 96 : ℝ) := by
      have h96 : ((3 / 2 : ℝ) ^ (96 : ℕ)) ≤ (2 : ℝ) ^ (95 : ℕ) := by norm_num
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (95 / 96 : ℝ) := by positivity
      have hr : ((2 : ℝ) ^ (95 / 96 : ℝ)) ^ (96 : ℕ) = (2 : ℝ) ^ (95 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 96 ≠ 0) hpos (by rw [hr]; exact h96)
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) h2
    rw [one_div] at hinv
    linarith
  have h2le : (p : ℝ) ^ (-(97 / 96 : ℝ)) ≤ 1 / 2 := by
    have hmono : (p : ℝ) ^ (-(97 / 96 : ℝ)) ≤ (2 : ℝ) ^ (-(97 / 96 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge2 (by norm_num)
    refine hmono.trans ?_
    have hexp : (2 : ℝ) ^ (-(97 / 96 : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2m1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg_one]; norm_num
    linarith
  have hn1 : ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ ≤ 5 / 3 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-1 + z)‖ := norm_sub_le _ _
      _ = 1 + (p : ℝ) ^ (-(95 / 96 : ℝ)) := by rw [norm_one, hpow1]
      _ ≤ 1 + 2 / 3 := by linarith
      _ = 5 / 3 := by norm_num
  have hn2 : ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ 3 / 2 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-1 - z)‖ := norm_sub_le _ _
      _ = 1 + (p : ℝ) ^ (-(97 / 96 : ℝ)) := by rw [norm_one, hpow2]
      _ ≤ 1 + 1 / 2 := by linarith
      _ = 3 / 2 := by norm_num
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
    linarith
  have hden_sq : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - 1 / (p : ℂ)‖ ^ 2 := by
    rw [hden_eq]
    nlinarith
  unfold Bfn
  rw [norm_div, norm_mul, norm_pow]
  have hnum : ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ * ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ ≤ 5 / 2 := by
    nlinarith [norm_nonneg ((1 : ℂ) - (p : ℂ) ^ (-1 + z)), norm_nonneg ((1 : ℂ) - (p : ℂ) ^ (-1 - z))]
  calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 + z)‖ * ‖(1 : ℂ) - (p : ℂ) ^ (-1 - z)‖ /
        ‖(1 : ℂ) - 1 / (p : ℂ)‖ ^ 2
      ≤ (5 / 2) / (1 / 4 : ℝ) := div_le_div₀ (by norm_num) hnum (by norm_num) hden_sq
    _ = 10 := by norm_num

lemma norm_Afn_le_general {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖Afn p z - 1‖ ≤ 4 / ((p : ℝ) - 1) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hnorm_cpow : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-z)
    simp only [Complex.ofReal_natCast, Complex.neg_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hnum : ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have hcast : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hsub : Afn p z - 1 = -(((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2) := by
    unfold Afn; ring
  rw [hsub, norm_neg, norm_pow, norm_div, hden]
  have hq_le : ‖(1 : ℂ) - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) :=
    div_le_div_of_nonneg_right hnum (by linarith)
  have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by linarith)) hq_le 2
  rw [div_pow, div_pow] at hsq
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h4] at hsq
  rw [div_pow]
  exact hsq

lemma sum_inv_sub_one_sq_le (s : Finset ℕ) :
    (∑ p ∈ s.filter (fun p => 5 ≤ p), 4 / ((p : ℝ) - 1) ^ 2) ≤ 4 / 3 := by
  have htele : ∀ n : ℕ, (∑ k ∈ Finset.Ico 4 (n + 4), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
      1 / 3 - 1 / ((n + 3 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih]
      push_cast
      ring
  let M : ℕ := s.sup id + 5
  have hsub : s.filter (fun p => 5 ≤ p) ⊆ Finset.Ico 5 (M + 4) := by
    intro p hp
    obtain ⟨hps, hp5⟩ := Finset.mem_filter.mp hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hps
    exact Finset.mem_Ico.mpr ⟨hp5, by omega⟩
  have h1 : (∑ p ∈ s.filter (fun p => 5 ≤ p), 4 / ((p : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ Finset.Ico 5 (M + 4), 4 / ((p : ℝ) - 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : (∑ p ∈ Finset.Ico 5 (M + 4), 4 / ((p : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ Finset.Ico 5 (M + 4), 4 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hp).1
    have hdiff : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
      field_simp [show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hdiff, mul_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have h3 : (∑ p ∈ Finset.Ico 5 (M + 4), (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) =
      ∑ k ∈ Finset.Ico 4 (M + 3), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_Ico] at hp ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro p hp
      have hp5 : 5 ≤ p := (Finset.mem_Ico.mp hp).1
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast]; ring
  rw [← Finset.mul_sum, h3] at h2
  have hM : M + 3 = (M - 1) + 4 := by omega
  rw [hM, htele (M - 1)] at h2
  have hpos : (0 : ℝ) ≤ 1 / (((M - 1) + 3 : ℕ) : ℝ) := by positivity
  linarith

lemma exp_four_thirds_le_four : Real.exp (4 / 3 : ℝ) ≤ 4 := by
  have he : Real.exp 1 ≤ 2.75 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    rw [abs_le] at h
    have hsum : (∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 65 / 24 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    rw [hsum] at h
    norm_num at h
    linarith
  have h4 : Real.exp 4 ≤ 64 := by
    have h : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have h1 : (Real.exp 1) ^ 4 ≤ (2.75 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) he 4
    linarith [show (2.75 : ℝ) ^ 4 ≤ 64 by norm_num]
  have h3 : (Real.exp (4 / 3 : ℝ)) ^ 3 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num : (0 : ℝ) ≤ 4) (by rw [h3]; linarith)

lemma norm_tailQ_small_le (q : ℕ) {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖tailQ q z‖ ≤ 40 := by
  let f : ℕ → ℂ := fun p => if Nat.Prime p ∧ ¬ p ∣ q then Afn p z else 1
  have hsum_z : Summable (fun p : ℕ => ‖f p - 1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_tailFactor_sub_one_le q p hzre) summable_eulerMajorant
  have hmul : Multipliable f := by
    have h := Complex.multipliable_one_add_of_summable hsum_z.of_norm
    simpa [add_sub_cancel] using h
  have htend : Tendsto (fun s : Finset ℕ => ‖∏ p ∈ s, f p‖) atTop (𝓝 ‖tailQ q z‖) :=
    Filter.Tendsto.norm hmul.hasProd
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_atTop.mpr ⟨({2, 3} : Finset ℕ), fun _ hs => hs⟩] with s hs
  rw [norm_prod]
  have h23 : ({2, 3} : Finset ℕ) ⊆ s := hs
  rw [← Finset.prod_sdiff h23]
  have h2_le : ‖f 2‖ ≤ 5 := by
    dsimp [f]; split_ifs
    · have h := norm_Afn_le_general (p := 2) (by norm_num) hzre
      have htri := norm_sub_norm_le (Afn 2 z) 1
      rw [norm_one] at htri
      norm_num at h
      linarith
    · simp
  have h3_le : ‖f 3‖ ≤ 2 := by
    dsimp [f]; split_ifs
    · have h := norm_Afn_le_general (p := 3) (by norm_num) hzre
      have htri := norm_sub_norm_le (Afn 3 z) 1
      rw [norm_one] at htri
      norm_num at h
      linarith
    · simp
  have hprod23 : (∏ p ∈ ({2, 3} : Finset ℕ), ‖f p‖) ≤ 10 := by
    rw [Finset.prod_pair (by norm_num)]
    nlinarith [norm_nonneg (f 2), norm_nonneg (f 3)]
  have hrest : (∏ p ∈ s \ {2, 3}, ‖f p‖) ≤ 4 := by
    have hterm : ∀ p ∈ s \ {2, 3}, ‖f p‖ ≤ Real.exp (if 5 ≤ p then 4 / ((p : ℝ) - 1) ^ 2 else 0) := by
      intro p hp
      obtain ⟨_, hnot23⟩ := Finset.mem_sdiff.mp hp
      have hp2 : p ≠ 2 := fun h => hnot23 (by simp [h])
      have hp3 : p ≠ 3 := fun h => hnot23 (by simp [h])
      dsimp [f]
      split_ifs with hcond h5
      · have h := norm_Afn_le_general hcond.1.two_le hzre
        have htri := norm_sub_norm_le (Afn p z) 1
        rw [norm_one] at htri
        have hle1 : ‖Afn p z‖ ≤ 4 / ((p : ℝ) - 1) ^ 2 + 1 := by linarith
        exact hle1.trans (Real.add_one_le_exp _)
      · exfalso
        have hp_ge2 := hcond.1.two_le
        have : p = 4 := by omega
        subst this
        exact absurd hcond.1 (by decide)
      · rw [norm_one]; exact Real.one_le_exp (by positivity)
      · rw [norm_one, Real.exp_zero]
    calc ∏ p ∈ s \ {2, 3}, ‖f p‖
        ≤ ∏ p ∈ s \ {2, 3}, Real.exp (if 5 ≤ p then 4 / ((p : ℝ) - 1) ^ 2 else 0) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hterm
      _ = Real.exp (∑ p ∈ s \ {2, 3}, if 5 ≤ p then 4 / ((p : ℝ) - 1) ^ 2 else 0) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (∑ p ∈ (s \ {2, 3}).filter (fun p => 5 ≤ p), 4 / ((p : ℝ) - 1) ^ 2) := by
          rw [Finset.sum_filter]
      _ ≤ Real.exp (4 / 3) := Real.exp_le_exp.mpr (sum_inv_sub_one_sq_le (s \ {2, 3}))
      _ ≤ 4 := exp_four_thirds_le_four
  have h23_nn : (0 : ℝ) ≤ ∏ p ∈ ({2, 3} : Finset ℕ), ‖f p‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hrest_nn : (0 : ℝ) ≤ ∏ p ∈ s \ {2, 3}, ‖f p‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith

lemma primeFactors_card_le_two {q : ℕ} (hq3 : 3 ≤ q) (hq12 : q ≤ 12) :
    q.primeFactors.card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ q.primeFactors.card := by omega
  have hprod_le : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  by_cases h2 : 2 ∈ q.primeFactors
  · have herase : (∏ p ∈ q.primeFactors, p) = 2 * ∏ p ∈ q.primeFactors.erase 2, p := by
      rw [← Finset.mul_prod_erase _ _ h2]
    have hge3p : ∀ p ∈ q.primeFactors.erase 2, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
      omega
    have hlow : 3 ^ (q.primeFactors.erase 2).card ≤ ∏ p ∈ q.primeFactors.erase 2, p := by
      calc 3 ^ (q.primeFactors.erase 2).card
          = ∏ _p ∈ q.primeFactors.erase 2, 3 := by simp
        _ ≤ ∏ p ∈ q.primeFactors.erase 2, p := Finset.prod_le_prod hge3p
    have hcard : 2 ≤ (q.primeFactors.erase 2).card := by
      rw [Finset.card_erase_of_mem h2]; omega
    have hpow : 3 ^ 2 ≤ 3 ^ (q.primeFactors.erase 2).card := Nat.pow_le_pow_right (by omega) hcard
    omega
  · have hge3p : ∀ p ∈ q.primeFactors, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hlow : 3 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
      calc 3 ^ q.primeFactors.card
          = ∏ _p ∈ q.primeFactors, 3 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod hge3p
    have hpow : 3 ^ 3 ≤ 3 ^ q.primeFactors.card := Nat.pow_le_pow_right (by omega) hge3
    omega

lemma norm_Efn_small_le {q : ℕ} (hq3 : 3 ≤ q) (hq12 : q ≤ 12) {z : ℂ} (hz : z.re = 1 / 96) :
    ‖Efn q z‖ ≤ 4000 := by
  unfold Efn
  rw [norm_mul, norm_prod]
  have hB : ∏ p ∈ q.primeFactors, ‖Bfn p z‖ ≤ 100 := by
    calc ∏ p ∈ q.primeFactors, ‖Bfn p z‖
        ≤ ∏ _p ∈ q.primeFactors, (10 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun p hp => norm_Bfn_small_le (Nat.prime_of_mem_primeFactors hp).two_le hz)
      _ = (10 : ℝ) ^ q.primeFactors.card := by simp
      _ ≤ (10 : ℝ) ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) (primeFactors_card_le_two hq3 hq12)
      _ = 100 := by norm_num
  have hT := norm_tailQ_small_le q (by linarith)
  nlinarith [Finset.prod_nonneg (s := q.primeFactors) (fun p _ => norm_nonneg (Bfn p z)), norm_nonneg (tailQ q z)]

lemma sum_norm_delta_small_le (N : ℕ) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), ‖deltaFn q‖) ≤ 20 := by
  have hsub : N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12) ⊆ Finset.Icc 3 12 := by
    intro q hq; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  have hm_le : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    intro n
    by_cases h : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
  have hle : ∀ q : ℕ, ‖deltaFn q‖ ≤ 2 := by
    intro q
    unfold deltaFn
    have hm1 := hm_le q
    have hm2 : ‖if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0‖ ≤ 1 := by
      split_ifs
      · exact hm_le (q / 2)
      · simp
    exact (norm_add_le _ _).trans (by linarith)
  calc (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), ‖deltaFn q‖)
      ≤ ∑ q ∈ Finset.Icc 3 12, ‖deltaFn q‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ _q ∈ Finset.Icc 3 12, (2 : ℝ) := Finset.sum_le_sum fun q _ => hle q
    _ = 20 := by norm_num

lemma norm_Sfn_small_at_96 (N : ℕ) {z : ℂ} (hz : z.re = 1 / 96) :
    ‖Sfn N z‖ ≤ 80000 := by
  unfold Sfn
  calc ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), deltaFn q * (q : ℂ) ^ (-z) * Efn q z‖
      ≤ ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), ‖deltaFn q * (q : ℂ) ^ (-z) * Efn q z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), ‖deltaFn q‖ * 4000 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨_, hq3, hq12⟩ := Finset.mem_filter.mp hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hq_pow : ‖(q : ℂ) ^ (-z)‖ ≤ 1 := by
          have h := Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-z)
          simp only [Complex.ofReal_natCast, Complex.neg_re, hz] at h
          rw [h]
          exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)
        rw [norm_mul, norm_mul]
        have h1 : ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ ≤ ‖deltaFn q‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
        have h2 := mul_le_mul h1 (norm_Efn_small_le hq3 hq12 hz) (norm_nonneg _) (by positivity)
        linarith
    _ = (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 12), ‖deltaFn q‖) * 4000 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 20 * 4000 := mul_le_mul_of_nonneg_right (sum_norm_delta_small_le N) (by norm_num)
    _ = 80000 := by norm_num

lemma reflected_scalar_bound (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (htot : (N : ℝ) / (N.totient : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 160 : ℝ))
    (I : ℝ) (hI_nn : 0 ≤ I) (hI_le : I ≤ 570000000) :
    ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 * I) / (N.totient : ℝ) ≤ 1 / 4096 := by
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφR : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hNbig : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpow : (1900000000000000000 : ℝ) ≤ (N : ℝ) ^ (59 / 60 : ℝ) := by
    have hmono : (4000000000000000000 : ℝ) ^ (59 / 60 : ℝ) ≤ (N : ℝ) ^ (59 / 60 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hNbig (by norm_num)
    refine le_trans ?_ hmono
    have h60 : (1900000000000000000 : ℝ) ^ (60 : ℕ) ≤ (4000000000000000000 : ℝ) ^ (59 : ℕ) := by norm_num
    have hr : ((4000000000000000000 : ℝ) ^ (59 / 60 : ℝ)) ^ (60 : ℕ) =
        (4000000000000000000 : ℝ) ^ (59 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 60 ≠ 0) (by positivity) (by rw [hr]; exact h60)
  have hratio : (N : ℝ) ^ (1 / 96 : ℝ) / (N.totient : ℝ) ≤ 8 / (1900000000000000000 : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 96 : ℝ) / (N.totient : ℝ) =
        (N : ℝ) ^ (-(95 / 96 : ℝ)) * ((N : ℝ) / (N.totient : ℝ)) := by
      rw [Real.rpow_neg hNR.le]
      have hmul : (N : ℝ) ^ (1 / 96 : ℝ) * (N : ℝ) ^ (95 / 96 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNR]; norm_num
      field_simp [hφR.ne', (Real.rpow_pos_of_pos hNR (95 / 96 : ℝ)).ne']
      linarith
    rw [h1]
    have h2 : (N : ℝ) ^ (-(95 / 96 : ℝ)) * ((N : ℝ) / (N.totient : ℝ)) ≤
        (N : ℝ) ^ (-(95 / 96 : ℝ)) * (8 * (N : ℝ) ^ (1 / 160 : ℝ)) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    have h3 : (N : ℝ) ^ (-(95 / 96 : ℝ)) * (8 * (N : ℝ) ^ (1 / 160 : ℝ)) =
        8 / (N : ℝ) ^ (59 / 60 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hNR]
      have hexp : -(95 / 96 : ℝ) + 1 / 160 = -(59 / 60 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hNR.le, ← div_eq_mul_inv]
    have h4 : 8 / (N : ℝ) ^ (59 / 60 : ℝ) ≤ 8 / (1900000000000000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNpow
    linarith
  have hre : ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 * I) / (N.totient : ℝ) =
      ((N : ℝ) ^ (1 / 96 : ℝ) / (N.totient : ℝ)) * (80000 * I) := by ring
  rw [hre]
  have hprod : ((N : ℝ) ^ (1 / 96 : ℝ) / (N.totient : ℝ)) * (80000 * I) ≤
      (8 / 1900000000000000000 : ℝ) * (80000 * 570000000) :=
    mul_le_mul hratio (by linarith) (by positivity) (by norm_num)
  linarith [show (8 / 1900000000000000000 : ℝ) * (80000 * 570000000) ≤ 1 / 4096 by norm_num]

end SmallCondParityReflected
