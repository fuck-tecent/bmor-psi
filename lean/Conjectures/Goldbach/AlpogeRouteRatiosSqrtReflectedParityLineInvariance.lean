import Mathlib

namespace AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

/-! ### Section 1: Euler product holomorphicity and uniform strip bounds -/

private noncomputable def deltaFn (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

private noncomputable def Afn (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2

private noncomputable def Bfn (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

private noncomputable def tailQ (q : ℕ) (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then Afn p z else 1

private noncomputable def Efn (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, Bfn p z) * tailQ q z

private noncomputable def Sfn (N : ℕ) (z : ℂ) : ℂ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), deltaFn q * (q : ℂ) ^ (-z) * Efn q z

private lemma finset_prod_le_prod_of_nonneg {A : Finset ℕ} {a b : ℕ → ℝ}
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

private lemma norm_finset_prod_sub_one_le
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

private lemma finset_prod_one_add_le_exp
    {g : ℕ → ℝ} (hg_nonneg : ∀ p, 0 ≤ g p) (A : Finset ℕ) :
    ∏ p ∈ A, (1 + g p) ≤ Real.exp (∑ p ∈ A, g p) := by
  rw [Real.exp_sum]
  exact finset_prod_le_prod_of_nonneg
    (fun p _ => by linarith [hg_nonneg p])
    (fun p _ => by linarith [Real.add_one_le_exp (g p)])

private lemma norm_finset_prod_le_exp_tsum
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

private lemma norm_tprod_le_exp_tsum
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

private lemma differentiableOn_tprod_of_bound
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

private noncomputable def eulerMajorant (p : ℕ) : ℝ :=
  (if p = 2 then 4 else 0) + 16 * (1 / (p : ℝ) ^ 2)

private lemma eulerMajorant_nonneg (p : ℕ) : 0 ≤ eulerMajorant p := by
  unfold eulerMajorant
  split_ifs <;> positivity

private lemma summable_eulerMajorant : Summable eulerMajorant := by
  have h1 : Summable (fun p : ℕ => if p = 2 then (4 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {2}) fun p hp => by
      have hp2 : p ≠ 2 := by simpa using hp
      simp [hp2]
  have h2 : Summable (fun p : ℕ => (16 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 16
  exact h1.add h2

private lemma norm_Afn_sub_one_le {p : ℕ} {z : ℂ} (hp : 2 < p) (hzre : 0 ≤ z.re) :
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

private lemma norm_Afn_two_sub_one_le {z : ℂ} (hzre : 0 ≤ z.re) :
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

private lemma norm_tailFactor_sub_one_le (q p : ℕ) {z : ℂ} (hzre : 0 ≤ z.re) :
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

private lemma differentiable_Afn {p : ℕ} (hp : 2 ≤ p) : Differentiable ℂ (Afn p) := by
  intro z
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-w)) z :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  unfold Afn
  exact (differentiableAt_const (1 : ℂ)).sub
    ((((differentiableAt_const (1 : ℂ)).sub hcpow).div_const ((p : ℂ) - 1)).pow 2)

private lemma differentiable_Bfn {p : ℕ} (hp : 2 ≤ p) : Differentiable ℂ (Bfn p) := by
  intro z
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 + w)) z :=
    ((differentiableAt_const (-1 : ℂ)).add differentiableAt_id).const_cpow (Or.inl hp0)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-1 - w)) z :=
    ((differentiableAt_const (-1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hp0)
  unfold Bfn
  exact (((differentiableAt_const (1 : ℂ)).sub h1).mul
    ((differentiableAt_const (1 : ℂ)).sub h2)).div_const ((1 - 1 / (p : ℂ)) ^ 2)

private lemma norm_Bfn_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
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

private lemma differentiableOn_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι}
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

private lemma differentiableOn_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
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

private lemma differentiableOn_tailQ (q : ℕ) :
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

private lemma norm_tailQ_le (q : ℕ) {z : ℂ} (hzre : 0 ≤ z.re) :
    ‖tailQ q z‖ ≤ Real.exp (∑' p, eulerMajorant p) :=
  norm_tprod_le_exp_tsum (U := {w : ℂ | 0 ≤ w.re}) eulerMajorant_nonneg summable_eulerMajorant
    (fun p _ hw => norm_tailFactor_sub_one_le q p hw) hzre

private lemma differentiableOn_Efn (q : ℕ) :
    DifferentiableOn ℂ (Efn q) {z : ℂ | 0 < z.re} := by
  unfold Efn
  refine DifferentiableOn.mul ?_ (differentiableOn_tailQ q)
  refine differentiableOn_finset_prod fun p hp => ?_
  exact (differentiable_Bfn (Nat.prime_of_mem_primeFactors hp).two_le).differentiableOn

private lemma norm_Efn_le (q : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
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

private noncomputable def CS (N : ℕ) : ℝ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
    ‖deltaFn q‖ * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p))

private lemma CS_nonneg (N : ℕ) : 0 ≤ CS N :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma differentiableOn_Sfn (N : ℕ) :
    DifferentiableOn ℂ (Sfn N) {z : ℂ | 0 < z.re} := by
  unfold Sfn
  refine differentiableOn_finset_sum fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcpow : DifferentiableOn ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) {z : ℂ | 0 < z.re} :=
    fun z _ => (differentiableAt_id.neg.const_cpow (Or.inl hq0)).differentiableWithinAt
  exact ((differentiableOn_const (deltaFn q)).mul hcpow).mul (differentiableOn_Efn q)

private lemma norm_Sfn_le (N : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖Sfn N z‖ ≤ CS N := by
  unfold Sfn CS
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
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

/-! ### Section 2: Beta-integral Gamma ratio bound and holomorphicity -/

private noncomputable def betaConst : ℝ :=
  ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ *
    ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖

private lemma betaConst_nonneg : 0 ≤ betaConst := by
  unfold betaConst
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)

private lemma norm_Gamma_add_half_div_le {w : ℂ} (hw0 : 1 / 2 ≤ w.re) (hw1 : w.re ≤ 1) :
    ‖Complex.Gamma (w + 1 / 2) / Complex.Gamma w‖ ≤ betaConst * (1 + |w.im|) := by
  have hw_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := Complex.ne_zero_of_re_pos hw_pos
  have hGh_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := w + 1 / 2) (t := (1 / 2 : ℂ))
    (by simp; linarith) (by norm_num)
  have hw1_eq : w + 1 / 2 + (1 / 2 : ℂ) = w + 1 := by ring
  rw [hw1_eq, Complex.Gamma_add_one w hw_ne] at hbeta
  have hratio : Complex.Gamma (w + 1 / 2) / Complex.Gamma w =
      w * (Complex.Gamma (1 / 2 : ℂ))⁻¹ * Complex.betaIntegral (w + 1 / 2) (1 / 2) := by
    rw [div_eq_iff hGw_ne]
    apply mul_right_cancel₀ hGh_ne
    calc Complex.Gamma (w + 1 / 2) * Complex.Gamma (1 / 2 : ℂ)
        = w * Complex.Gamma w * Complex.betaIntegral (w + 1 / 2) (1 / 2) := hbeta
      _ = w * (Complex.Gamma (1 / 2 : ℂ))⁻¹ * Complex.betaIntegral (w + 1 / 2) (1 / 2) *
            Complex.Gamma w * Complex.Gamma (1 / 2 : ℂ) := by
          field_simp [hGh_ne]
  have hbeta_le : ‖Complex.betaIntegral (w + 1 / 2) (1 / 2)‖ ≤
      ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    have hg0 : IntegrableOn
        (fun u : ℝ => ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖)
        (Ioo (0 : ℝ) 1) :=
      ((Complex.betaIntegral_convergent (u := (1 : ℂ)) (v := (1 / 2 : ℂ))
        (by norm_num) (by norm_num)).1.mono_set Ioo_subset_Ioc_self).norm
    refine norm_integral_le_of_norm_le hg0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have hre1 : (w + 1 / 2 - 1).re = w.re - 1 / 2 := by simp; ring
    have hre2 : ((1 : ℂ) - 1).re = 0 := by simp
    rw [hre1, hre2, Real.rpow_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_one hu.1.le hu.2.le (by linarith)) (norm_nonneg _)
  have hwnorm : ‖w‖ ≤ 1 + |w.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_pos] at h1
    linarith
  rw [hratio, norm_mul, norm_mul, norm_inv]
  calc ‖w‖ * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ * ‖Complex.betaIntegral (w + 1 / 2) (1 / 2)‖
      ≤ (1 + |w.im|) * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ *
          ∫ u in Ioo (0 : ℝ) 1,
            ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := by
        have h1 : ‖w‖ * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ ≤
            (1 + |w.im|) * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ :=
          mul_le_mul_of_nonneg_right hwnorm (inv_nonneg.mpr (norm_nonneg _))
        exact mul_le_mul h1 hbeta_le (norm_nonneg _) (by positivity)
    _ = betaConst * (1 + |w.im|) := by unfold betaConst; ring

private noncomputable def Rfn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    (Complex.Gamma s * Complex.Gamma t * (s + t))

private lemma norm_Rfn_le {s t : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht0 : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖Rfn s t‖ ≤ betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) := by
  have hR_eq : Rfn s t =
      (Complex.Gamma (s + 1 / 2) / Complex.Gamma s) *
        (Complex.Gamma (t + 1 / 2) / Complex.Gamma t) * (s + t)⁻¹ := by
    unfold Rfn
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hst_ge : (1 : ℝ) ≤ ‖s + t‖ := by
    have hre : (s + t).re = s.re + t.re := by simp
    have habs := Complex.abs_re_le_norm (s + t)
    rw [hre, abs_of_pos (by linarith)] at habs
    linarith
  have hst_inv : ‖(s + t)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hst_ge
  have hs_bd := norm_Gamma_add_half_div_le hs0 hs1
  have ht_bd := norm_Gamma_add_half_div_le ht0 ht1
  have hbc := betaConst_nonneg
  rw [hR_eq, norm_mul, norm_mul]
  calc ‖Complex.Gamma (s + 1 / 2) / Complex.Gamma s‖ *
        ‖Complex.Gamma (t + 1 / 2) / Complex.Gamma t‖ * ‖(s + t)⁻¹‖
      ≤ (betaConst * (1 + |s.im|)) * (betaConst * (1 + |t.im|)) * 1 := by
        have h1 := mul_le_mul hs_bd ht_bd (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 hst_inv (norm_nonneg _) (by positivity)
    _ = betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) := by ring

private lemma differentiableAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gamma w := by
  refine Complex.differentiableAt_Gamma w fun m hm => ?_
  have hre := congrArg Complex.re hm
  simp at hre
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ### Section 3: Euler-Maclaurin Level 1 and uniform Riemann zeta bounds -/

private noncomputable def B1 (t : ℝ) : ℝ := Int.fract t - 1 / 2

private lemma measurable_B1 : Measurable B1 :=
  measurable_fract.sub measurable_const

private lemma abs_B1_le (t : ℝ) : |B1 t| ≤ 1 / 2 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  rw [B1, abs_le]
  constructor <;> linarith

private lemma natFloor_cast_eq_sub_fract {t : ℝ} (ht : 0 ≤ t) :
    (⌊t⌋₊ : ℝ) = t - Int.fract t := by
  have hfl : ⌊t⌋ = (⌊t⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le ht, by exact_mod_cast Nat.lt_floor_add_one t⟩
  rw [Int.fract, hfl]
  push_cast
  ring

private noncomputable def tailB1 (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma integrableOn_tailB1 {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  have hp : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp zero_lt_one).const_mul (1 / 2 : ℝ)
  have hm := (integrableOn_Ioi_cpow_of_lt hp zero_lt_one).aestronglyMeasurable
  refine hi.mono
    ((Complex.continuous_ofReal.measurable.comp measurable_B1).aestronglyMeasurable.restrict.mul hm)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_B1_le t) (norm_nonneg _)

private lemma norm_tailB1_le {s : ℂ} (hs : 0 < s.re) :
    ‖tailB1 s‖ ≤ 1 / (2 * s.re) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
    (1 / 2 : ℝ)
  calc
    ‖tailB1 s‖ ≤ ∫ t in Ioi (1 : ℝ), (1 / 2 : ℝ) * t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      have he : (-(s + 1)).re = -s.re - 1 := by simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (abs_B1_le t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = 1 / (2 * s.re) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one]
      simp only [Real.one_rpow]
      have hs0 : s.re ≠ 0 := hs.ne'
      field_simp [hs0]
      ring

private lemma tailB1_eq_mellin (s : ℂ) :
    tailB1 s = mellin ((Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioi (1 : ℝ) :=
    Set.inter_eq_left.mpr (fun _ ht => Set.mem_Ioi.mpr (zero_lt_one.trans ht))
  rw [he]
  unfold tailB1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

private lemma tailB1_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ tailB1 s := by
  let B : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))
  have hm : Measurable B :=
    (Complex.continuous_ofReal.measurable.comp measurable_B1).indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ (1 / 2 : ℝ) := by
    intro t
    by_cases ht : 1 < t
    · simpa [B, ht, Complex.norm_real] using abs_B1_le t
    · simp [B, ht]
  have hloc : LocallyIntegrableOn B (Ioi (0 : ℝ)) :=
    ((locallyIntegrable_const (1 / 2 : ℝ)).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self (1 / 2 : ℝ))))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    simp [B, not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re - 1 < (-s).re)
  have he : tailB1 = fun z => mellin B (-z) := funext tailB1_eq_mellin
  rw [he]
  exact hd.comp s differentiableAt_id.neg

private lemma riemannZeta_eq_em1_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall fun n => ?_⟩
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hiB1 := integrableOn_tailB1 hs0
  have hiS := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have hiS1 := integrableOn_Ioi_cpow_of_lt
    (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one
  have hpw : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1)) - (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have hsum : (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) = (⌊t⌋₊ : ℂ) := by
      simp [Nat.card_Icc]
    have hfl : (⌊t⌋₊ : ℂ) = (t : ℂ) - (1 / 2 : ℂ) - (B1 t : ℂ) := by
      have hr : (⌊t⌋₊ : ℝ) = t - 1 / 2 - B1 t := by
        rw [natFloor_cast_eq_sub_fract (zero_lt_one.trans ht).le, B1]
        ring
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
      simpa using hc
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    rw [hsum, hfl, sub_mul, sub_mul, hpow]
  have hiS1' : IntegrableOn (fun t : ℝ => (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS1.const_mul (1 / 2 : ℂ)
  have hi12 : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS.sub hiS1'
  have hint : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
      (1 / 2 : ℂ) * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) - tailB1 s := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpw,
      integral_sub hi12 hiB1,
      integral_sub hiS hiS1', integral_const_mul]
    rfl
  have hv1 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s + 1 = -(s - 1) := by ring
    rw [he, neg_div_neg_eq]
  have hv2 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -(s + 1) + 1 = -s := by ring
    rw [he, neg_div_neg_eq]
  have hsne0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have hsne1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [Pi.one_apply]
  rw [hint, hv1, hv2]
  field_simp [hsne0, hsne1]
  ring

private lemma riemannZeta_eq_em1 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  let G : ℂ → ℂ := fun z => 1 + (z - 1) * (1 / 2 - z * tailB1 z)
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd ?_
      (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    have hd : DifferentiableAt ℂ G z :=
      (differentiableAt_const (1 : ℂ)).add
        ((differentiableAt_id.sub_const 1).mul
          ((differentiableAt_const (1 / 2 : ℂ)).sub
            (differentiableAt_id.mul (tailB1_differentiableAt hz))))
    exact hd.differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      riemannZeta_eq_em1_of_one_lt_re hz]
    dsimp [G]
    field_simp [hz1']
    ring
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) he hs
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at heq
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hn
  dsimp [G] at heq
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hn]
  linear_combination heq

private lemma norm_riemannZeta_div_le {δ₀ : ℝ} {z : ℂ}
    (hδ0 : 0 < δ₀) (hz0 : δ₀ ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖riemannZeta z / z‖ ≤ 8 / 7 + δ₀⁻¹ := by
  have hs : 0 < z.re := lt_of_lt_of_le hδ0 hz0
  have hz_ne0 : z ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hz_ne1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
  have hformula : riemannZeta z / z = 1 / (z - 1) - 1 / (2 * z) - tailB1 z := by
    rw [riemannZeta_eq_em1 hs hz_ne1]
    field_simp [hz_ne0, hz1']
    ring
  rw [hformula]
  have hzm1 : (7 / 8 : ℝ) ≤ ‖z - 1‖ := by
    have hre : (z - 1).re = z.re - 1 := by simp
    have habs : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    rw [hre, abs_of_neg (by linarith)] at habs
    linarith
  have hinv1 : ‖(1 : ℂ) / (z - 1)‖ ≤ 8 / 7 := by
    rw [norm_div, norm_one]
    have : 1 / ‖z - 1‖ ≤ 1 / (7 / 8 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hzm1
    linarith
  have hz_ge : δ₀ ≤ ‖z‖ := by
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [abs_of_pos hs] at habs
    linarith
  have hinv2 : ‖(1 : ℂ) / (2 * z)‖ ≤ 1 / (2 * δ₀) := by
    rw [norm_div, norm_one, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [h2]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htail : ‖tailB1 z‖ ≤ 1 / (2 * δ₀) :=
    (norm_tailB1_le hs).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc
    ‖1 / (z - 1) - 1 / (2 * z) - tailB1 z‖
        ≤ ‖1 / (z - 1) - 1 / (2 * z)‖ + ‖tailB1 z‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) / (z - 1)‖ + ‖(1 : ℂ) / (2 * z)‖) + ‖tailB1 z‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (8 / 7 + 1 / (2 * δ₀)) + 1 / (2 * δ₀) := by linarith
    _ = 8 / 7 + δ₀⁻¹ := by
        have hδne : δ₀ ≠ 0 := hδ0.ne'
        field_simp [hδne]
        ring

private lemma norm_riemannZeta_one_add_le {δ₀ : ℝ} {z : ℂ}
    (hδ0 : 0 < δ₀) (hz0 : δ₀ ≤ z.re) :
    ‖riemannZeta (1 + z)‖ ≤ 1 + δ₀⁻¹ := by
  set δ : ℝ := z.re
  have hδ : 0 < δ := lt_of_lt_of_le hδ0 hz0
  set s : ℂ := 1 + z
  have hsre : s.re = 1 + δ := by simp [s, δ]
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  let a : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = a n := by
    intro n
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hsre,
      one_div, ← Real.rpow_neg hpos.le]
  have hsumm_base : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsumm_a : Summable a := by
    have h1 := hsumm_base.comp_injective Nat.succ_injective
    refine h1.congr fun n => ?_
    dsimp [a]
    rw [Real.rpow_neg (by positivity)]
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simpa only [hnorm_term] using hsumm_a
  have htsum_le : ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, a n := by
    simpa only [hnorm_term] using norm_tsum_le_tsum_norm hsumm_norm
  refine htsum_le.trans ?_
  rw [hsumm_a.tsum_eq_zero_add]
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0]
  have hinv_le : δ⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ0 hz0
  suffices htail : (∑' n : ℕ, a (n + 1)) ≤ δ⁻¹ by linarith
  let b : ℕ → ℝ := fun n => a (n + 1)
  have hsumm_b : Summable b := hsumm_a.comp_injective Nat.succ_injective
  let p : ℝ := -(1 + δ)
  have hp_lt : p < -1 := by dsimp [p]; linarith
  have hp_le : p ≤ 0 := by dsimp [p]; linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ p) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one
  have hint_val : (∫ t in Ioi (1 : ℝ), t ^ p) = δ⁻¹ := by
    rw [integral_Ioi_rpow_of_lt hp_lt zero_lt_one]
    simp only [Real.one_rpow]
    have hp1 : p + 1 = -δ := by dsimp [p]; ring
    have hδne : δ ≠ 0 := hδ.ne'
    rw [hp1]
    field_simp [hδne]
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, b k) ≤ δ⁻¹ := by
    intro N
    let x : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)
    have hx_le : ∀ k : ℕ, x k ≤ x (k + 1) := by intro k; dsimp [x]; push_cast; linarith
    have hx_sub : ∀ k : ℕ, Ioc (x k) (x (k + 1)) ⊆ Ioi (1 : ℝ) := by
      intro k t ht
      have h1 : (1 : ℝ) ≤ x k := by dsimp [x]; exact_mod_cast Nat.succ_pos k
      exact lt_of_le_of_lt h1 ht.1
    have hterm : ∀ k : ℕ, b k ≤ ∫ t in (x k)..(x (k + 1)), t ^ p := by
      intro k
      have hconst : (∫ _t in (x k)..(x (k + 1)), b k) = b k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdiff : x (k + 1) - x k = 1 := by dsimp [x]; push_cast; ring
        rw [hdiff, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (hx_le k) intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le k)).mpr (hi.mono_set (hx_sub k))) ?_
      intro t ht
      have h1 : (1 : ℝ) ≤ x k := by dsimp [x]; exact_mod_cast Nat.succ_pos k
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (h1.trans ht.1)
      have hb_eq : b k = (x (k + 1)) ^ p := rfl
      rw [hb_eq]
      exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hp_le
    calc
      ∑ k ∈ Finset.range N, b k
          ≤ ∑ k ∈ Finset.range N, ∫ t in (x k)..(x (k + 1)), t ^ p :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = ∫ t in (x 0)..(x N), t ^ p := by
            apply intervalIntegral.sum_integral_adjacent_intervals
            intro k _
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le k)).mpr
              (hi.mono_set (hx_sub k))
      _ = ∫ t in Ioc (1 : ℝ) (x N), t ^ p := by
            have h0N : (1 : ℝ) ≤ x N := by dsimp [x]; exact_mod_cast Nat.succ_pos N
            have hx0 : x 0 = 1 := by simp [x]
            rw [hx0, intervalIntegral.integral_of_le h0N]
      _ ≤ ∫ t in Ioi (1 : ℝ), t ^ p := by
            refine setIntegral_mono_set hi
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
                Real.rpow_nonneg (zero_lt_one.trans ht).le p)
              (Eventually.of_forall fun t ht => ht.1)
      _ = δ⁻¹ := hint_val
  exact le_of_tendsto hsumm_b.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

/-! ### Section 4: Sine non-vanishing and exponential decay on vertical strips -/

private lemma sin_pi_mul_ne_zero {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : w = (k : ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
  have hre : w.re = (k : ℝ) := by rw [hw]; simp
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

private lemma norm_sin_strip_ge {w : ℂ} (hw0 : 1 / 2 < w.re) (hw1 : w.re ≤ 9 / 16) :
    Real.exp (Real.pi * |w.im|) / 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set δ : ℝ := 2 * w.re - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 / 8 := by dsimp [δ]; linarith
  set a : ℝ := Real.pi * w.re
  set b : ℝ := Real.pi * w.im
  have harg : (Real.pi : ℂ) * w = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im]
  rw [harg]
  have hsin_decomp : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rfl
  have hsq : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    rw [hsin_decomp, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add]
    have h1 := Real.cosh_sq_sub_sinh_sq b
    have h2 := Real.sin_sq_add_cos_sq a
    linear_combination Real.sin a ^ 2 * h1 + Real.sinh b ^ 2 * h2
  have hsin_a : 1 / 2 ≤ Real.sin a ^ 2 := by
    have ha : a = Real.pi * δ / 2 + Real.pi / 2 := by dsimp [a, δ]; ring
    rw [ha, Real.sin_add_pi_div_two]
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * δ / 2) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · linarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rw [Real.cos_pi_div_four] at hcos_le
    have hsq_le : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi * δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_le 2
    have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hsinh_id : 1 / 2 + Real.sinh b ^ 2 = (Real.exp (2 * b) + Real.exp (-2 * b)) / 4 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-b) ^ 2 = Real.exp (-2 * b) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (h1 - 2 * h3 + h2) / 4
  have hexp_abs : Real.exp (2 * |b|) ≤ Real.exp (2 * b) + Real.exp (-2 * b) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]; linarith [Real.exp_pos (-2 * b)]
    · rw [abs_of_nonpos hb, show 2 * -b = -2 * b by ring]; linarith [Real.exp_pos (2 * b)]
  have hb_abs : |b| = Real.pi * |w.im| := by
    dsimp [b]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsq_bound : (Real.exp (Real.pi * |w.im|) / 2) ^ 2 ≤
      ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    have hlhs : (Real.exp (Real.pi * |w.im|) / 2) ^ 2 = Real.exp (2 * |b|) / 4 := by
      rw [← hb_abs, div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hlhs, hsq]
    linarith
  have hpos : 0 < Real.exp (Real.pi * |w.im|) / 2 := by positivity
  have hnn : 0 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith

private lemma norm_inv_sin_strip_le {w : ℂ} (hw0 : 1 / 2 < w.re) (hw1 : w.re ≤ 9 / 16) :
    ‖(Complex.sin ((Real.pi : ℂ) * w))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |w.im|) := by
  have hge := norm_sin_strip_ge hw0 hw1
  rw [norm_inv]
  have hpos : 0 < Real.exp (Real.pi * |w.im|) / 2 := by positivity
  calc
    ‖Complex.sin ((Real.pi : ℂ) * w)‖⁻¹ ≤ (Real.exp (Real.pi * |w.im|) / 2)⁻¹ :=
      inv_anti₀ hpos hge
    _ = 2 * Real.exp (-Real.pi * |w.im|) := by
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

/-! ### Section 5: Selector Mellin holomorphicity and uniform exponential decay -/

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (w * Complex.I).re = -w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (-w * Complex.I).re = w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        rw [Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

private lemma norm_sin_le_norm_mul_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp |w.im| := by
  let f : ℝ → ℂ := fun t => Complex.sin ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t => Complex.cos ((t : ℂ) * w) * w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t _
    have h3 : HasDerivAt f (f' t) t := by
      have hc := (((hasDerivAt_id (t : ℂ)).mul_const w).csin).comp_ofReal
      simpa [f, f'] using hc
    exact h3.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * Real.exp |w.im| := by
    intro t ht
    have hcos : ‖Complex.cos ((t : ℂ) * w)‖ ≤ Real.exp |w.im| := by
      refine (norm_cos_le_exp_abs_im ((t : ℂ) * w)).trans ?_
      apply Real.exp_le_exp.mpr
      have him : ((t : ℂ) * w).im = t * w.im := by simp
      rw [him, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg w.im) ht.2
    calc
      ‖f' t‖ = ‖Complex.cos ((t : ℂ) * w)‖ * ‖w‖ := norm_mul _ _
      _ ≤ Real.exp |w.im| * ‖w‖ := by gcongr
      _ = ‖w‖ * Real.exp |w.im| := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := (1 : ℝ))
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

private noncomputable def csinc (z : ℂ) : ℂ :=
  if z = 1 then 1 else Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))

private noncomputable def sincR (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

private noncomputable def wR (x : ℝ) : ℝ :=
  Real.exp (20 * (1 - x)) * (sincR x) ^ 2

private noncomputable def wFn (x : ℝ) : ℂ :=
  ((wR x : ℝ) : ℂ)

private lemma csinc_ofReal (x : ℝ) : csinc (x : ℂ) = (sincR x : ℂ) := by
  unfold csinc sincR
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxc : (x : ℂ) ≠ 1 := fun h => hx (Complex.ofReal_injective (by simpa using h))
    simp [hx, hxc, Complex.ofReal_sin]

private lemma differentiable_csinc : Differentiable ℂ csinc := by
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (z - 1)) / (Real.pi : ℂ)
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_sin.comp
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).const_mul (Real.pi : ℂ))).div_const
      (Real.pi : ℂ)
  have hg1 : g 1 = 0 := by simp [g]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_deriv : HasDerivAt g 1 1 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (z - 1)) (Real.pi : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (Real.pi : ℂ)
    have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * (z - 1))) (Real.pi : ℂ) 1 := by
      simpa using hlin.csin
    simpa [g, div_self hpi] using hsin.div_const (Real.pi : ℂ)
  have heq : csinc = dslope g 1 := by
    funext z
    by_cases hz : z = 1
    · subst hz
      rw [dslope_same, hg_deriv.deriv]
      simp [csinc]
    · rw [dslope_of_ne g hz, slope_def_field, hg1, sub_zero]
      simp only [csinc, hz, ↓reduceIte, g]
      rw [div_div]
  rw [heq, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff.differentiableOn

private lemma sincR_continuous : Continuous sincR := by
  rw [show sincR = fun u : ℝ => (csinc (u : ℂ)).re from
    funext fun u => by rw [csinc_ofReal, Complex.ofReal_re]]
  exact Complex.continuous_re.comp (differentiable_csinc.continuous.comp Complex.continuous_ofReal)

private lemma abs_sincR_le_one (u : ℝ) : |sincR u| ≤ 1 := by
  unfold sincR
  by_cases hu : u = 1
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)))]
    exact Real.abs_sin_le_abs

private lemma wR_nonneg (u : ℝ) : 0 ≤ wR u :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma wR_le_exp (u : ℝ) : wR u ≤ Real.exp 20 * Real.exp (-20 * u) := by
  unfold wR
  rw [show Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) by
    rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_of_le_one_right (by positivity)
    (by nlinarith [abs_sincR_le_one u, abs_nonneg (sincR u), sq_abs (sincR u)])

private lemma wR_continuous : Continuous wR :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
    (sincR_continuous.pow 2)

private lemma mellin_wFn_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin wFn) s := by
  have hloc : LocallyIntegrableOn wFn (Ioi (0 : ℝ)) :=
    (Complex.continuous_ofReal.comp wR_continuous).locallyIntegrable.locallyIntegrableOn _
  have htop : wFn =O[atTop] (fun u : ℝ => Real.exp (-20 * u)) :=
    isBigO_iff.mpr ⟨Real.exp 20, Eventually.of_forall fun u => by
      dsimp [wFn]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u),
        abs_of_pos (Real.exp_pos _)]
      exact wR_le_exp u⟩
  have hbot : wFn =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨Real.exp 20, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    dsimp [wFn]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u)]
    simpa using (wR_le_exp u).trans
      (mul_le_of_le_one_right (Real.exp_pos 20).le
        (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hu])))
  exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20) hloc htop hbot hs

private lemma norm_csinc_le (z : ℂ) :
    ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
  by_cases hsmall : ‖z - 1‖ < 1 / 2
  · have hnorm_z : 1 / 2 ≤ ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖z - (z - 1)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith
    have hcs : ‖csinc z‖ ≤ Real.exp (Real.pi * |z.im|) := by
      unfold csinc
      by_cases hz : z = 1
      · subst hz
        simp
      · simp only [hz, ↓reduceIte]
        set w : ℂ := (Real.pi : ℂ) * (z - 1)
        have hw0 : w ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwim : |w.im| = Real.pi * |z.im| := by
          have him : w.im = Real.pi * z.im := by simp [w]
          rw [him, abs_mul, abs_of_pos Real.pi_pos]
        calc
          ‖Complex.sin w / w‖ = ‖Complex.sin w‖ / ‖w‖ := norm_div _ _
          _ ≤ (‖w‖ * Real.exp |w.im|) / ‖w‖ := by
              gcongr
              exact norm_sin_le_norm_mul_exp_abs_im w
          _ = Real.exp |w.im| := mul_div_cancel_left₀ _ hwn.ne'
          _ = Real.exp (Real.pi * |z.im|) := by rw [hwim]
    calc
      ‖csinc z‖ ≤ 1 * Real.exp (Real.pi * |z.im|) := by linarith
      _ ≤ (2 * ‖z‖) * Real.exp (Real.pi * |z.im|) := by gcongr; linarith
  · have hsmall' : 1 / 2 ≤ ‖z - 1‖ := not_lt.mp hsmall
    have hz : z ≠ 1 := by
      intro h
      subst h
      simp at hsmall'
      linarith
    unfold csinc
    simp only [hz, ↓reduceIte]
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * (z - 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
      have harg : (Real.pi : ℂ) * (z - 1) = (Real.pi : ℂ) * z - (Real.pi : ℂ) := by ring
      rw [harg, Complex.sin_sub_pi]
    have hnum : ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ ≤
        Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
      rw [hsin_eq, norm_neg]
      have hb := norm_sin_le_norm_mul_exp_abs_im ((Real.pi : ℂ) * z)
      have hnorm_piz : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have him_piz : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
        have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
      rwa [hnorm_piz, him_piz] at hb
    have hden : Real.pi / 2 ≤ ‖(Real.pi : ℂ) * (z - 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hsmall']
    have hden_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    calc
      ‖Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))‖
        = ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ / ‖(Real.pi : ℂ) * (z - 1)‖ := norm_div _ _
      _ ≤ (Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|)) / (Real.pi / 2) := by gcongr
      _ = 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]

private noncomputable def entireIntegrand (s : ℂ) (ζ : ℂ) : ℂ :=
  Complex.exp (s * ζ) * (Complex.exp ((20 : ℂ) * (1 - Complex.exp ζ)) * (csinc (Complex.exp ζ)) ^ 2)

private lemma differentiable_entireIntegrand (s : ℂ) :
    Differentiable ℂ (entireIntegrand s) := by
  intro ζ
  unfold entireIntegrand
  have h1 : DifferentiableAt ℂ (fun z => Complex.exp (s * z)) ζ :=
    Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul s)
  have h2 : DifferentiableAt ℂ (fun z => Complex.exp ((20 : ℂ) * (1 - Complex.exp z))) ζ :=
    Complex.differentiableAt_exp.comp ζ
      (((differentiableAt_const (1 : ℂ)).sub Complex.differentiableAt_exp).const_mul (20 : ℂ))
  have h3 : DifferentiableAt ℂ (fun z => (csinc (Complex.exp z)) ^ 2) ζ :=
    ((differentiable_csinc (Complex.exp ζ)).comp ζ Complex.differentiableAt_exp).pow 2
  exact h1.mul (h2.mul h3)

private noncomputable def kHalf : ℝ := 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)

private lemma one_le_kHalf : 1 ≤ kHalf := by
  have hsin_nn : 0 ≤ Real.sin (1 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hpyth : Real.sin (1 / 2) ^ 2 + Real.cos (1 / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (1 / 2)
  have hcos_ge : 1 / 2 ≤ Real.cos (1 / 2) := by nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  unfold kHalf
  nlinarith

private lemma norm_entireIntegrand_le {σ y : ℝ} (u α : ℝ) (hα : |α| ≤ 1 / 2) :
    ‖entireIntegrand ((σ : ℂ) + (y : ℂ) * Complex.I) ((u : ℂ) + (α : ℂ) * Complex.I)‖ ≤
      4 * Real.exp 20 * Real.exp (-y * α) *
        Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_le : Real.cos (1 / 2) ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith) hα
  have hsin_le : |Real.sin α| ≤ Real.sin (1 / 2) := by
    rw [abs_le]
    have hα_bounds := abs_le.mp hα
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.2
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set ζ : ℂ := (u : ℂ) + (α : ℂ) * Complex.I
  set z : ℂ := Complex.exp ζ
  have hζ_re : ζ.re = u := by simp [ζ]
  have hζ_im : ζ.im = α := by simp [ζ]
  have hz_norm : ‖z‖ = Real.exp u := by rw [Complex.norm_exp, hζ_re]
  have hz_re : z.re = Real.exp u * Real.cos α := by rw [Complex.exp_re, hζ_re, hζ_im]
  have hz_im : z.im = Real.exp u * Real.sin α := by rw [Complex.exp_im, hζ_re, hζ_im]
  have hb1 : ‖Complex.exp (s * ζ)‖ = Real.exp (σ * u - y * α) := by
    rw [Complex.norm_exp]
    have hre : (s * ζ).re = σ * u - y * α := by simp [s, ζ, Complex.mul_re]
    rw [hre]
  have hb2 : ‖Complex.exp ((20 : ℂ) * (1 - z))‖ ≤
      Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((20 : ℂ) * (1 - z)).re = 20 * (1 - z.re) := by simp
    rw [hre, hz_re]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    nlinarith
  have hb3 : ‖(csinc z) ^ 2‖ ≤
      4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u) := by
    rw [norm_pow]
    have hcs := norm_csinc_le z
    have hzim : |z.im| ≤ Real.exp u * Real.sin (1 / 2) := by
      rw [hz_im, abs_mul, abs_of_pos (Real.exp_pos u)]
      gcongr
    have hcs' : ‖csinc z‖ ≤ 2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u) := by
      calc
        ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := hcs
        _ = 2 * Real.exp u * Real.exp (Real.pi * |z.im|) := by rw [hz_norm]
        _ ≤ 2 * Real.exp u * Real.exp (Real.pi * (Real.exp u * Real.sin (1 / 2))) := by gcongr
        _ = 2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u) := by ring_nf
    calc
      ‖csinc z‖ ^ 2 ≤ (2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs' 2
      _ = 4 * (Real.exp u) ^ 2 * (Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u)) ^ 2 := by ring
      _ = 4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
          ring_nf
  unfold entireIntegrand
  rw [norm_mul, norm_mul, hb1]
  calc
    Real.exp (σ * u - y * α) * (‖Complex.exp ((20 : ℂ) * (1 - z))‖ * ‖(csinc z) ^ 2‖)
      ≤ Real.exp (σ * u - y * α) *
          (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
            (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u))) := by
        gcongr
    _ = 4 * Real.exp 20 * Real.exp (-y * α) * Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by
        have hexp_eq :
            σ * u - y * α + (20 - 20 * Real.cos (1 / 2) * Real.exp u +
              (2 * u + 2 * Real.pi * Real.sin (1 / 2) * Real.exp u)) =
            20 + -y * α + ((σ + 2) * u - kHalf * Real.exp u) := by
          unfold kHalf
          ring
        calc
          Real.exp (σ * u - y * α) *
              (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
                (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u)))
            = 4 * (Real.exp (σ * u - y * α) *
                (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
                  (Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u)))) := by
                ring
          _ = 4 * Real.exp (σ * u - y * α + (20 - 20 * Real.cos (1 / 2) * Real.exp u +
                (2 * u + 2 * Real.pi * Real.sin (1 / 2) * Real.exp u))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = 4 * Real.exp (20 + -y * α + ((σ + 2) * u - kHalf * Real.exp u)) := by rw [hexp_eq]
          _ = 4 * (Real.exp 20 * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - kHalf * Real.exp u)) := by
              rw [Real.exp_add, Real.exp_add]
          _ = 4 * Real.exp 20 * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by ring

private lemma integrable_and_integral_exp_gamma {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) ∧
      (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) = Real.Gamma (σ + 2) / k ^ (σ + 2) := by
  have hσ2 : 0 < σ + 2 := by linarith
  let f : ℝ → ℝ := fun u => k * Real.exp u
  let f' : ℝ → ℝ := fun u => k * Real.exp u
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ ((σ + 2) - 1)
  have hf_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f' u) Set.univ u :=
    fun u _ => ((Real.hasDerivAt_exp u).const_mul k).hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := fun _ _ _ _ huv =>
    Real.exp_injective (mul_left_cancel₀ hk.ne' huv)
  have hf_image : f '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨u, rfl⟩
      exact mul_pos hk (Real.exp_pos u)
    · intro hx
      refine ⟨Real.log (x / k), ?_⟩
      rw [Real.exp_log (div_pos hx hk)]
      exact mul_div_cancel₀ x hk.ne'
  have hpoint : ∀ u : ℝ,
      |f' u| • g (f u) = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
    intro u
    have hfu_pos : 0 < k * Real.exp u := mul_pos hk (Real.exp_pos u)
    simp only [smul_eq_mul, f, f', g]
    rw [abs_of_pos hfu_pos]
    calc
      (k * Real.exp u) * (Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ ((σ + 2) - 1))
        = Real.exp (-(k * Real.exp u)) *
            ((k * Real.exp u) ^ (1 : ℝ) * (k * Real.exp u) ^ ((σ + 2) - 1)) := by
          rw [Real.rpow_one]
          ring
      _ = Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ (σ + 2) := by
          rw [← Real.rpow_add hfu_pos]
          ring_nf
      _ = Real.exp (-(k * Real.exp u)) * (k ^ (σ + 2) * (Real.exp u) ^ (σ + 2)) := by
          rw [Real.mul_rpow hk.le (Real.exp_pos u).le]
      _ = k ^ (σ + 2) * (Real.exp (u * (σ + 2)) * Real.exp (-(k * Real.exp u))) := by
          rw [← Real.exp_mul]
          ring
      _ = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hg_int : IntegrableOn g (f '' Set.univ) volume := by
    rw [hf_image]
    exact Real.GammaIntegral_convergent hσ2
  have hmul_int : Integrable (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g).mp hg_int
    rw [integrableOn_univ] at h1
    have hfun : (fun u : ℝ => |f' u| • g (f u)) =
        (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := funext hpoint
    rwa [hfun] at h1
  have hk_pow_pos : 0 < k ^ (σ + 2) := Real.rpow_pos_of_pos hk (σ + 2)
  have hint : Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h2 := hmul_int.const_mul (k ^ (σ + 2))⁻¹
    simpa [inv_mul_cancel_left₀ hk_pow_pos.ne'] using h2
  have heval : (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) =
      Real.Gamma (σ + 2) / k ^ (σ + 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g
    rw [hf_image, ← Real.Gamma_eq_integral hσ2, MeasureTheory.setIntegral_univ] at hchg
    have hchg2 : Real.Gamma (σ + 2) =
        k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) := by
      calc
        Real.Gamma (σ + 2) = ∫ u : ℝ, |f' u| • g (f u) := hchg
        _ = ∫ u : ℝ, k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
            congr 1; funext u; exact hpoint u
        _ = k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) :=
            MeasureTheory.integral_const_mul _ _
    exact eq_div_of_mul_eq hk_pow_pos.ne' (by linarith)
  exact ⟨hint, heval⟩

private lemma tendsto_exp_left {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))))
      atTop (nhds 0) := by
  have hσ2 : 0 < σ + 2 := by linarith
  refine squeeze_zero (g := fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ))))
    (fun n => (Real.exp_pos _).le) ?_ ?_
  · intro n
    apply Real.exp_le_exp.mpr
    have hkn : 0 ≤ k * Real.exp (-(n : ℝ)) := (mul_pos hk (Real.exp_pos _)).le
    linarith
  · have hlin : Tendsto (fun n : ℕ => (σ + 2) * (-(n : ℝ))) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot hσ2
    exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_exp_right (σ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero' (g := fun n : ℕ => Real.exp (-(n : ℝ)))
    (Eventually.of_forall (fun n => (Real.exp_pos _).le)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * (σ + 3) / k))] with n hn
    have hn_ge : 4 * (σ + 3) / k ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hhalf : (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by
      have := Real.add_one_le_exp ((n : ℝ) / 2)
      linarith
    have hsq : ((n : ℝ) / 2) ^ 2 ≤ Real.exp (n : ℝ) := by
      calc
        ((n : ℝ) / 2) ^ 2 ≤ (Real.exp ((n : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        _ = Real.exp (2 * ((n : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (n : ℝ) := by ring_nf
    apply Real.exp_le_exp.mpr
    have hk_n : 4 * (σ + 3) ≤ (n : ℝ) * k := (div_le_iff₀ hk).mp hn_ge
    nlinarith
  · exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

private lemma mellin_eq_integral_entireIntegrand (s : ℂ) :
    mellin wFn s = ∫ u : ℝ, entireIntegrand s (u : ℂ) := by
  change ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • wFn x = ∫ u : ℝ, entireIntegrand s (u : ℂ)
  have hexp_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hexp_inj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hexp_image : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← hexp_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hexp_deriv hexp_inj,
    MeasureTheory.setIntegral_univ]
  congr 1
  funext u
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, Complex.ofReal_exp]
  have hcpow : (Complex.exp (u : ℂ)) ^ (s - 1) = Complex.exp ((u : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have hlog : Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) :=
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
    rw [hlog]
  have hw : wFn (Real.exp u) =
      Complex.exp ((20 : ℂ) * (1 - Complex.exp (u : ℂ))) * (csinc (Complex.exp (u : ℂ))) ^ 2 := by
    unfold wFn wR
    rw [← Complex.ofReal_exp, csinc_ofReal]
    push_cast
    rfl
  rw [hcpow, hw]
  unfold entireIntegrand
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private noncomputable def mellinConst : ℝ :=
  4 * Real.exp 20 * (Real.Gamma 4 + Real.Gamma 5)

private lemma mellinConst_nonneg : 0 ≤ mellinConst := by
  unfold mellinConst
  have h4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have h5 : 0 < Real.Gamma 5 := Real.Gamma_pos_of_pos (by norm_num)
  positivity

private lemma norm_mellin_wFn_le {ζ : ℂ} (hζ0 : 2 ≤ ζ.re) (hζ1 : ζ.re ≤ 3) :
    ‖mellin wFn ζ‖ ≤ mellinConst * Real.exp (-(1 / 2) * |ζ.im|) := by
  set σ : ℝ := ζ.re
  set y : ℝ := ζ.im
  have hζ_eq : ζ = (σ : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  rw [hζ_eq]
  have hk_ge1 : 1 ≤ kHalf := one_le_kHalf
  have hk : 0 < kHalf := lt_of_lt_of_le zero_lt_one hk_ge1
  have hσ : -2 < σ := by linarith
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set φ : ℝ := if 0 ≤ y then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  have hφ_abs : |φ| = 1 / 2 := by
    by_cases hy : 0 ≤ y <;> simp [φ, hy]
  have hyφ : -y * φ = -(1 / 2) * |y| := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_nonneg hy]; ring
    · have hy' : y < 0 := not_le.mp hy
      simp [φ, hy, abs_of_neg hy']; ring
  have hγ := integrable_and_integral_exp_gamma hσ hk
  set h : ℝ → ℝ := fun u => Real.exp ((σ + 2) * u - kHalf * Real.exp u)
  have hh_int : Integrable h := hγ.1
  have hh_eval : (∫ u : ℝ, h u) = Real.Gamma (σ + 2) / kHalf ^ (σ + 2) := hγ.2
  have hG_diff : Differentiable ℂ (entireIntegrand s) := differentiable_entireIntegrand s
  have hG_cont : Continuous (entireIntegrand s) := hG_diff.continuous
  have hint_bot : Integrable (fun u : ℝ => entireIntegrand s (u : ℂ)) := by
    refine (hh_int.const_mul (4 * Real.exp 20)).mono' ?_ ?_
    · exact (hG_cont.comp Complex.continuous_ofReal).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) u 0 (by norm_num)
      simpa [s, h] using hb
  have hint_top : Integrable (fun u : ℝ => entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)) := by
    refine (hh_int.const_mul (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|))).mono' ?_ ?_
    · exact (hG_cont.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) u φ hφ_abs.le
      simpa [s, h, hyφ, mul_assoc] using hb
  have hshift :
      (∫ u : ℝ, entireIntegrand s (u : ℂ)) =
        ∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    let B : ℕ → ℂ := fun n => ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand s (u : ℂ)
    let T : ℕ → ℂ := fun n =>
      ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)
    let R : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)
    let L : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)
    have hrect : ∀ n : ℕ, (B n - T n) + Complex.I • R n - Complex.I • L n = 0 := by
      intro n
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (entireIntegrand s) (-(n : ℝ) : ℂ) ((n : ℝ) + (φ : ℂ) * Complex.I)
        hG_diff.differentiableOn
      have hzre : ((-(n : ℝ) : ℂ)).re = -(n : ℝ) := by simp
      have hzim : ((-(n : ℝ) : ℂ)).im = 0 := by simp
      have hwre : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).re = (n : ℝ) := by simp
      have hwim : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
      simpa [B, T, R, L, hzre, hzim, hwre, hwim] using h0
    have hB : Tendsto B atTop (nhds (∫ u : ℝ, entireIntegrand s (u : ℂ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_bot
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hT : Tendsto T atTop
        (nhds (∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_top
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hα_bound : ∀ α ∈ Set.uIoc (0 : ℝ) φ, |α| ≤ 1 / 2 := by
      intro α hα
      have hmem := Set.uIoc_subset_uIcc hα
      rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        have hφle : φ ≤ 1 / 2 := (le_abs_self φ).trans hφ_abs.le
        linarith
      · rw [abs_of_nonpos h2]
        have hφge : -(1 / 2 : ℝ) ≤ φ := by linarith [neg_abs_le φ, hφ_abs]
        linarith
    have hR : Tendsto R atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|) *
            Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp 20 * Real.exp (|y| * (1 / 2))) *
                Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by
          intro α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) (n : ℝ) α (hα_bound α hα)
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * (1 / 2)) := by
            apply Real.exp_le_exp.mpr
            calc -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * (1 / 2) := by gcongr; exact hα_bound α hα
          calc ‖entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp 20 * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by
                simpa [s] using hstep
            _ ≤ 4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) *
                  Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [R, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_right σ hk).const_mul
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|)
    have hL : Tendsto L atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|) *
            Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ)))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp 20 * Real.exp (|y| * (1 / 2))) *
                Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by
          intro α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) (-(n : ℝ)) α (hα_bound α hα)
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * (1 / 2)) := by
            apply Real.exp_le_exp.mpr
            calc -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * (1 / 2) := by gcongr; exact hα_bound α hα
          calc ‖entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp 20 * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by
                simpa [s] using hstep
            _ ≤ 4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [L, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_left hσ hk).const_mul
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|)
    have hcomb :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop
          (nhds ((∫ u : ℝ, entireIntegrand s (u : ℂ)) -
            (∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)))) := by
      have h1 := ((hB.sub hT).add (hR.const_smul Complex.I)).sub (hL.const_smul Complex.I)
      simpa using h1
    have hzero :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop (nhds 0) := by
      simp only [hrect]
      exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  have hGamma_le : Real.Gamma (σ + 2) ≤ Real.Gamma 4 + Real.Gamma 5 := by
    let u : ℝ := 5 - (σ + 2)
    let v : ℝ := (σ + 2) - 4
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have huv : u + v = 1 := by dsimp [u, v]; ring
    have hcomb : u • (4 : ℝ) + v • (5 : ℝ) = σ + 2 := by
      simp only [smul_eq_mul, u, v]; ring
    have hconv := Real.convexOn_Gamma.2 (show (4 : ℝ) ∈ Ioi 0 by norm_num)
      (show (5 : ℝ) ∈ Ioi 0 by norm_num) hu hv huv
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have h4 : 0 ≤ Real.Gamma 4 := (Real.Gamma_pos_of_pos (by norm_num)).le
    have h5 : 0 ≤ Real.Gamma 5 := (Real.Gamma_pos_of_pos (by norm_num)).le
    nlinarith
  have hk_pow_ge1 : 1 ≤ kHalf ^ (σ + 2) := Real.one_le_rpow hk_ge1 (by linarith)
  have hdiv_le : Real.Gamma (σ + 2) / kHalf ^ (σ + 2) ≤ Real.Gamma 4 + Real.Gamma 5 := by
    calc Real.Gamma (σ + 2) / kHalf ^ (σ + 2)
        ≤ Real.Gamma (σ + 2) / 1 :=
          div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by linarith)).le zero_lt_one hk_pow_ge1
      _ = Real.Gamma (σ + 2) := div_one _
      _ ≤ Real.Gamma 4 + Real.Gamma 5 := hGamma_le
  rw [mellin_eq_integral_entireIntegrand s, hshift]
  calc
    ‖∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)‖
      ≤ ∫ u : ℝ, ‖entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|)) * h u := by
        refine MeasureTheory.integral_mono hint_top.norm (hh_int.const_mul _) ?_
        intro u
        have hb := norm_entireIntegrand_le (σ := σ) (y := y) u φ hφ_abs.le
        simpa [s, h, hyφ, mul_assoc] using hb
    _ = (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|)) * ∫ u : ℝ, h u :=
        MeasureTheory.integral_const_mul _ _
    _ = (4 * Real.exp 20 * (Real.Gamma (σ + 2) / kHalf ^ (σ + 2))) *
          Real.exp (-(1 / 2) * |y|) := by rw [hh_eval]; ring
    _ ≤ (4 * Real.exp 20 * (Real.Gamma 4 + Real.Gamma 5)) * Real.exp (-(1 / 2) * |y|) := by
        gcongr
    _ = mellinConst * Real.exp (-(1 / 2) * |y|) := rfl

/-! ### Section 6: 2D integrability, 1D vertical Cauchy shift, and main assembly -/

private lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-a * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) (0 : ℝ)).congr_fun
      (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp : Integrable (fun y : ℝ => (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Real.exp (-a * |t|)) (-y)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun y => ?_)
    by_cases hy : y < 0
    · have hy1 : y ∈ Iio (0 : ℝ) := hy
      have hy2 : -y ∈ Ioi (0 : ℝ) := neg_pos.mpr hy
      simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
    · have hy1 : y ∉ Iio (0 : ℝ) := hy
      have hy2 : -y ∉ Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
  simpa [compl_Ioi] using hpos.union hneg

private lemma integrable_exp_prod_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)) := by
  let g : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_snd).abs))
  have hint_a : Integrable (fun u : ℝ => Real.exp (-a * |u|)) := integrable_exp_neg_abs ha
  have hint_b : Integrable (fun w : ℝ => Real.exp (-b * |w|)) := integrable_exp_neg_abs hb
  have hinner_int : ∀ u : ℝ, Integrable (fun v : ℝ => g (u, v)) :=
    fun u => (hint_b.comp_add_left u).const_mul (Real.exp (-a * |u|))
  have hinner_norm : ∀ u : ℝ, (∫ v : ℝ, ‖g (u, v)‖) =
      Real.exp (-a * |u|) * (∫ w : ℝ, Real.exp (-b * |w|)) := by
    intro u
    have heq : (fun v : ℝ => ‖g (u, v)‖) = fun v : ℝ => g (u, v) := by
      funext v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [heq]
    change (∫ v : ℝ, Real.exp (-a * |u|) * Real.exp (-b * |u + v|)) = _
    rw [integral_const_mul, integral_add_left_eq_self (fun w : ℝ => Real.exp (-b * |w|)) u]
  change Integrable g (volume.prod volume)
  rw [integrable_prod_iff hg_cont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hinner_int, ?_⟩
  simp_rw [hinner_norm]
  exact hint_a.mul_const _

private lemma integrable_exp_prod_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)) := by
  let g1 : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.1|) * Real.exp (-b * |p.1 + p.2|)
  let g2 : ℝ × ℝ → ℝ := fun p => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)
  have h1 : Integrable g1 := integrable_exp_prod_left ha hb
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
    Measure.measurePreserving_swap
  have hcomp_eq : g2 = g1 ∘ Prod.swap := by
    funext p
    dsimp [g1, g2]
    rw [add_comm]
  rw [show (fun p : ℝ × ℝ => Real.exp (-a * |p.2|) * Real.exp (-b * |p.1 + p.2|)) = g2 from rfl,
    hcomp_eq]
  exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1

private lemma poly_exp_absorb (x y : ℝ) :
    (1 + |x|) * (1 + |y|) * Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|) ≤
      20 * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|)) := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hxy0 : 0 ≤ |x + y| := abs_nonneg (x + y)
  have hy_le : |y| ≤ |x| + |x + y| := by
    have h := abs_add_le (x + y) (-x)
    have heq : (x + y) + -x = y := by ring
    rw [heq, abs_neg] at h
    linarith
  have h1y : 1 + |y| ≤ (1 + |x|) * (1 + |x + y|) := by nlinarith
  have h1x : 1 + |x| ≤ 2 * Real.exp |x| := by
    have h1 := Real.add_one_le_exp |x|
    have h2 : 1 ≤ Real.exp |x| := Real.one_le_exp hx0
    linarith
  have h1x_sq : (1 + |x|) ^ 2 ≤ 4 * Real.exp (2 * |x|) := by
    calc (1 + |x|) ^ 2 ≤ (2 * Real.exp |x|) ^ 2 := pow_le_pow_left₀ (by positivity) h1x 2
      _ = 4 * (Real.exp |x|) ^ 2 := by ring
      _ = 4 * Real.exp (2 * |x|) := by rw [← Real.exp_nat_mul]; norm_num
  have h1xy : 1 + |x + y| ≤ 5 * Real.exp ((1 / 4) * |x + y|) := by
    have h1 := Real.add_one_le_exp ((1 / 4) * |x + y|)
    have h2 : 1 ≤ Real.exp ((1 / 4) * |x + y|) := Real.one_le_exp (by positivity)
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_x : Real.exp (2 * |x|) * Real.exp (-Real.pi * |x|) ≤ Real.exp (-|x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_xy : Real.exp ((1 / 4) * |x + y|) * Real.exp (-(1 / 2) * |x + y|) =
      Real.exp (-(1 / 4) * |x + y|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoly : (1 + |x|) * (1 + |y|) ≤ 20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|)) := by
    calc (1 + |x|) * (1 + |y|)
        ≤ (1 + |x|) * ((1 + |x|) * (1 + |x + y|)) :=
          mul_le_mul_of_nonneg_left h1y (by positivity)
      _ = (1 + |x|) ^ 2 * (1 + |x + y|) := by ring
      _ ≤ (4 * Real.exp (2 * |x|)) * (5 * Real.exp ((1 / 4) * |x + y|)) :=
          mul_le_mul h1x_sq h1xy (by positivity) (by positivity)
      _ = 20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|)) := by ring
  calc (1 + |x|) * (1 + |y|) * Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|)
      ≤ (20 * (Real.exp (2 * |x|) * Real.exp ((1 / 4) * |x + y|))) *
          Real.exp (-Real.pi * |x|) * Real.exp (-(1 / 2) * |x + y|) := by gcongr
    _ = 20 * ((Real.exp (2 * |x|) * Real.exp (-Real.pi * |x|)) *
          (Real.exp ((1 / 4) * |x + y|) * Real.exp (-(1 / 2) * |x + y|))) := by ring
    _ ≤ 20 * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|)) := by
        rw [hexp_xy]
        gcongr

private lemma exp_dom_le_left (x y : ℝ) :
    Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
      Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤
      2 * Real.exp (-(1 / 4) * |x|) := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have hxy0 : 0 ≤ |x + y| := abs_nonneg (x + y)
  have h1 : Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) ≤ Real.exp (-(1 / 4) * |x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hx_tri : |x| ≤ |x + y| + |y| := by
    have h := abs_add_le (x + y) (-y)
    have heq : (x + y) + -y = x := by ring
    rw [heq, abs_neg] at h
    exact h
  have h2 : Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤ Real.exp (-(1 / 4) * |x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma vertical_line_shift
    {U : Set ℂ} {f : ℂ → ℂ} {σ₀ σ₁ C α : ℝ}
    (hα : 0 < α)
    (hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U)
    (hdiff : DifferentiableOn ℂ f U)
    (hbound : ∀ σ y : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-α * |y|)) :
    (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I) := by
  have hcont_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Continuous (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact hdiff.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun y => hsubU _ (by simp [hlo]) (by simp [hhi]))
  have hint_line : ∀ σ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      Integrable (fun y : ℝ => f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro σ hlo hhi
    exact ((integrable_exp_neg_abs hα).const_mul C).mono'
      (hcont_line σ hlo hhi).aestronglyMeasurable
      (Eventually.of_forall fun y => hbound σ y hlo hhi)
  have hint0 : Integrable (fun y : ℝ => f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₀ (min_le_left _ _) (le_max_left _ _)
  have hint1 : Integrable (fun y : ℝ => f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) :=
    hint_line σ₁ (min_le_right _ _) (le_max_right _ _)
  let Hbot : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I)
  let Htop : ℕ → ℂ := fun n =>
    ∫ σ in σ₀..σ₁, f ((σ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I)
  let V1 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
  let V0 : ℕ → ℂ := fun n =>
    ∫ y in (-(n : ℝ))..(n : ℝ), f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
  have hrect : ∀ n : ℕ, (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n = 0 := by
    intro n
    let z0 : ℂ := (σ₀ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) * Complex.I
    let w0 : ℂ := (σ₁ : ℂ) + (((n : ℝ) : ℝ) : ℂ) * Complex.I
    have hzre : z0.re = σ₀ := by simp [z0]
    have hzim : z0.im = -(n : ℝ) := by simp [z0]
    have hwre : w0.re = σ₁ := by simp [w0]
    have hwim : w0.im = (n : ℝ) := by simp [w0]
    have hsub : uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im ⊆ U := by
      rintro s ⟨hre, _⟩
      rw [hzre, hwre, Set.uIcc] at hre
      exact hsubU s hre.1 hre.2
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z0 w0 (hdiff.mono hsub)
    simpa [Hbot, Htop, V1, V0, hzre, hzim, hwre, hwim] using h0
  have hhoriz : ∀ c : ℝ, |c| = 1 →
      Tendsto (fun n : ℕ => ∫ σ in σ₀..σ₁, f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))
        atTop (nhds 0) := by
    intro c hc
    refine squeeze_zero_norm
      (a := fun n : ℕ => (C * |σ₁ - σ₀|) * Real.exp (-α * (n : ℝ))) ?_ ?_
    · intro n
      have hb : ∀ σ ∈ Set.uIoc σ₀ σ₁,
          ‖f ((σ : ℂ) + ((c * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
            C * Real.exp (-α * (n : ℝ)) := by
        intro σ hσ
        have hmem := Set.uIoc_subset_uIcc hσ
        rw [Set.uIcc] at hmem
        have hstep := hbound σ (c * (n : ℝ)) hmem.1 hmem.2
        have hcn : |c * (n : ℝ)| = (n : ℝ) := by
          rw [abs_mul, hc, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        rwa [hcn] at hstep
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      simpa [mul_assoc, mul_left_comm, mul_comm] using hi
    · have hexp : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -α < 0))
      simpa using hexp.const_mul (C * |σ₁ - σ₀|)
  have hHbot : Tendsto Hbot atTop (nhds 0) := by
    have h1 := hhoriz (-1) (by norm_num)
    simpa [Hbot] using h1
  have hHtop : Tendsto Htop atTop (nhds 0) := by
    have h1 := hhoriz 1 (by norm_num)
    simpa [Htop] using h1
  have hV1 : Tendsto V1 atTop (nhds (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint1
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hV0 : Tendsto V0 atTop (nhds (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint0
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hcomb :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n) atTop
        (nhds (Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)))) := by
    have h1 := ((hHbot.sub hHtop).add (hV1.const_smul Complex.I)).sub (hV0.const_smul Complex.I)
    simpa using h1
  have hzero :
      Tendsto (fun n : ℕ => (Hbot n - Htop n) + Complex.I • V1 n - Complex.I • V0 n)
        atTop (nhds 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have heqI : Complex.I • (∫ y : ℝ, f ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ, f ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  simp only [smul_eq_mul] at heqI
  exact (mul_left_cancel₀ Complex.I_ne_zero heqI).symm

private noncomputable def Gfn (s t : ℂ) : ℂ :=
  let z := s + t - 1
  (Real.pi : ℂ) * Rfn s t * (riemannZeta z * riemannZeta (1 + z) / z) *
    ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
    mellin wFn (s + t + 1)

private noncomputable def Kfn (N : ℕ) (s t : ℂ) : ℂ :=
  (N : ℂ) ^ (s + t - 1) * Sfn N (s + t - 1) * Gfn s t

private def Strip : Set ℂ := {w : ℂ | 1 / 2 < w.re ∧ w.re < 5 / 8}

private lemma differentiableAt_Rfn_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => Rfn u t) s := by
  have hs_pos : 0 < s.re := by linarith [hs.1]
  have ht_pos : 0 < t.re := by linarith [ht.1]
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hGt_ne : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht_pos
  have hst_ne : s + t ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [hs.1, ht.1])
  have dGs1 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u + 1 / 2)) s :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith [hs.1])).comp s
      (differentiableAt_id.add_const (1 / 2 : ℂ))
  have dGs : DifferentiableAt ℂ Complex.Gamma s := differentiableAt_Gamma_of_re_pos hs_pos
  change DifferentiableAt ℂ (fun u : ℂ =>
    Complex.Gamma (u + 1 / 2) * Complex.Gamma (t + 1 / 2) /
      (Complex.Gamma u * Complex.Gamma t * (u + t))) s
  refine (dGs1.mul (differentiableAt_const _)).div ?_
    (mul_ne_zero (mul_ne_zero hGs_ne hGt_ne) hst_ne)
  exact (dGs.mul (differentiableAt_const _)).mul (differentiableAt_id.add_const t)

private lemma differentiableAt_zetaPair_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ
      (fun u : ℂ => riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1)) s := by
  have hz_pos : 0 < (s + t - 1).re := by simp; linarith [hs.1, ht.1]
  have hz_ne0 : s + t - 1 ≠ 0 := Complex.ne_zero_of_re_pos hz_pos
  have hz_ne1 : s + t - 1 ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [hs.2, ht.2]
  have h1z_ne1 : 1 + (s + t - 1) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [hs.1, ht.1]
  have dz : DifferentiableAt ℂ (fun u : ℂ => u + t - 1) s :=
    (differentiableAt_id.add_const t).sub_const 1
  have dZ1 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (u + t - 1)) s :=
    (differentiableAt_riemannZeta hz_ne1).comp s dz
  have dZ2 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + (u + t - 1))) s :=
    (differentiableAt_riemannZeta h1z_ne1).comp s ((differentiableAt_const (1 : ℂ)).add dz)
  exact (dZ1.mul dZ2).div dz hz_ne0

private lemma differentiableAt_sinSum_left {s t : ℂ} (hs : s ∈ Strip) :
    DifferentiableAt ℂ
      (fun u : ℂ => (Complex.sin ((Real.pi : ℂ) * u))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) s := by
  have hsin_s : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 :=
    sin_pi_mul_ne_zero (by linarith [hs.1]) (by linarith [hs.2])
  have h1 : DifferentiableAt ℂ (fun u : ℂ => Complex.sin ((Real.pi : ℂ) * u)) s :=
    (differentiableAt_id.const_mul (Real.pi : ℂ)).csin
  exact (h1.inv hsin_s).add (differentiableAt_const _)

private lemma differentiableAt_mellin_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => mellin wFn (u + t + 1)) s :=
  (mellin_wFn_differentiableAt (by simp; linarith [hs.1, ht.1])).comp s
    ((differentiableAt_id.add_const t).add_const 1)

private lemma differentiableAt_Gfn_left {s t : ℂ} (hs : s ∈ Strip) (ht : t ∈ Strip) :
    DifferentiableAt ℂ (fun u : ℂ => Gfn u t) s := by
  have dR := differentiableAt_Rfn_left hs ht
  have dZ := differentiableAt_zetaPair_left hs ht
  have dSin := differentiableAt_sinSum_left (t := t) hs
  have dMel := differentiableAt_mellin_left hs ht
  have h1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) * Rfn u t) s :=
    (differentiableAt_const (Real.pi : ℂ)).mul dR
  have h2 : DifferentiableAt ℂ (fun u : ℂ =>
      (Real.pi : ℂ) * Rfn u t *
        (riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1))) s :=
    h1.mul dZ
  have h3 : DifferentiableAt ℂ (fun u : ℂ =>
      (Real.pi : ℂ) * Rfn u t *
        (riemannZeta (u + t - 1) * riemannZeta (1 + (u + t - 1)) / (u + t - 1)) *
        ((Complex.sin ((Real.pi : ℂ) * u))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹)) s :=
    h2.mul dSin
  exact h3.mul dMel

private lemma differentiableOn_Kfn_left {N : ℕ} (hN : 2 ≤ N) {t : ℂ} (ht : t ∈ Strip) :
    DifferentiableOn ℂ (fun s => Kfn N s t) Strip := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  intro s hs
  have hz_pos : 0 < (s + t - 1).re := by simp; linarith [hs.1, ht.1]
  have dz : DifferentiableAt ℂ (fun u : ℂ => u + t - 1) s :=
    (differentiableAt_id.add_const t).sub_const 1
  have dN : DifferentiableAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1)) s :=
    dz.const_cpow (Or.inl hN0)
  have dS : DifferentiableAt ℂ (fun u : ℂ => Sfn N (u + t - 1)) s :=
    ((differentiableOn_Sfn N).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos)).comp s dz
  have dG : DifferentiableAt ℂ (fun u : ℂ => Gfn u t) s := differentiableAt_Gfn_left hs ht
  change DifferentiableWithinAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1) * Sfn N (u + t - 1) * Gfn u t) Strip s
  exact ((dN.mul dS).mul dG).differentiableWithinAt

private lemma Kfn_symm (N : ℕ) (s t : ℂ) : Kfn N s t = Kfn N t s := by
  unfold Kfn Gfn Rfn
  have h1 : s + t = t + s := add_comm s t
  rw [h1]
  ring

private lemma differentiableOn_Kfn_right {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : s ∈ Strip) :
    DifferentiableOn ℂ (fun t => Kfn N s t) Strip := by
  have heq : (fun t => Kfn N s t) = fun t => Kfn N t s := funext fun t => Kfn_symm N s t
  rw [heq]
  exact differentiableOn_Kfn_left hN hs

private lemma continuous_Kfn_lines {N : ℕ} (hN : 2 ≤ N) {σ τ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 5 / 8) (hτ0 : 1 / 2 < τ) (hτ1 : τ < 5 / 8) :
    Continuous (fun p : ℝ × ℝ =>
      Kfn N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  let s : ℝ × ℝ → ℂ := fun p => (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let t : ℝ × ℝ → ℂ := fun p => (τ : ℂ) + (p.2 : ℂ) * Complex.I
  let z : ℝ × ℝ → ℂ := fun p => s p + t p - 1
  have hs_cont : Continuous s :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have ht_cont : Continuous t :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hz_cont : Continuous z := (hs_cont.add ht_cont).sub continuous_const
  have hN_cont : Continuous (fun p => (N : ℂ) ^ (z p)) :=
    continuous_const.cpow hz_cont fun _ => Or.inl (by simp; omega)
  have hS_cont : Continuous (fun p => Sfn N (z p)) :=
    (differentiableOn_Sfn N).continuousOn.comp_continuous hz_cont fun p => by
      change 0 < (z p).re; simp [z, s, t]; linarith
  have hGs1 : Continuous (fun p => Complex.Gamma (s p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := fun q => s q + 1 / 2) (hs_cont.add continuous_const).continuousAt
  have hGt1 : Continuous (fun p => Complex.Gamma (t p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := fun q => t q + 1 / 2) (ht_cont.add continuous_const).continuousAt
  have hGs : Continuous (fun p => Complex.Gamma (s p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := s) hs_cont.continuousAt
  have hGt : Continuous (fun p => Complex.Gamma (t p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := t) ht_cont.continuousAt
  have hR_cont : Continuous (fun p => Rfn (s p) (t p)) := by
    unfold Rfn
    refine (hGs1.mul hGt1).div ((hGs.mul hGt).mul (hs_cont.add ht_cont)) fun p => ?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [t]; linarith)
    · exact Complex.ne_zero_of_re_pos (by simp [s, t]; linarith)
  have hZ1 : Continuous (fun p => riemannZeta (z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := z) hz_cont.continuousAt
  have hZ2 : Continuous (fun p => riemannZeta (1 + z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := fun q => 1 + z q) (continuous_const.add hz_cont).continuousAt
  have hZ_cont : Continuous (fun p => riemannZeta (z p) * riemannZeta (1 + z p) / z p) :=
    (hZ1.mul hZ2).div hz_cont fun p => Complex.ne_zero_of_re_pos (by simp [z, s, t]; linarith)
  have hSin1 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * s p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul hs_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [s]; linarith) (by simp [s]; linarith)
  have hSin2 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * t p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul ht_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [t]; linarith) (by simp [t]; linarith)
  have hMel : Continuous (fun p => mellin wFn (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (mellin_wFn_differentiableAt (by simp [s, t]; linarith)).continuousAt.comp
        (f := fun q => s q + t q + 1) ((hs_cont.add ht_cont).add continuous_const).continuousAt
  have hG_cont : Continuous (fun p => Gfn (s p) (t p)) :=
    ((((continuous_const.mul hR_cont).mul hZ_cont).mul (hSin1.add hSin2)).mul hMel)
  exact (hN_cont.mul hS_cont).mul hG_cont

private lemma norm_Kfn_le {N : ℕ} (hN : 2 ≤ N) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℂ,
      (1 + δ₀) / 2 ≤ s.re → s.re ≤ 9 / 16 →
      (1 + δ₀) / 2 ≤ t.re → t.re ≤ 9 / 16 →
      ‖Kfn N s t‖ ≤ M *
        (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
  let Cbase : ℝ := (N : ℝ) * CS N * Real.pi * betaConst ^ 2 *
    ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) * mellinConst
  have hCbase : 0 ≤ Cbase := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hcs := CS_nonneg N
    have hbc := betaConst_nonneg
    have hmc := mellinConst_nonneg
    dsimp [Cbase]
    positivity
  refine ⟨40 * Cbase, by positivity, ?_⟩
  intro s t hs0 hs1 ht0 ht1
  set z : ℂ := s + t - 1
  have hz_lo : δ₀ ≤ z.re := by simp [z]; linarith
  have hz_hi : z.re ≤ 1 / 8 := by simp [z]; linarith
  have hz_nn : 0 ≤ z.re := le_trans hδ0.le hz_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_bd : ‖(N : ℂ) ^ z‖ ≤ (N : ℝ) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hN_pos z
    simp only [Complex.ofReal_natCast] at h
    rw [h]
    calc (N : ℝ) ^ z.re ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hS_bd : ‖Sfn N z‖ ≤ CS N := norm_Sfn_le N hz_nn hz_hi
  have hR_bd : ‖Rfn s t‖ ≤ betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) :=
    norm_Rfn_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hZ_bd : ‖riemannZeta z * riemannZeta (1 + z) / z‖ ≤ (8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹) := by
    rw [mul_div_right_comm, norm_mul]
    exact mul_le_mul (norm_riemannZeta_div_le hδ0 hz_lo hz_hi)
      (norm_riemannZeta_one_add_le hδ0 hz_lo) (norm_nonneg _) (by positivity)
  have hSin_bd : ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
      2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|) :=
    (norm_add_le _ _).trans (add_le_add
      (norm_inv_sin_strip_le (by linarith) hs1)
      (norm_inv_sin_strip_le (by linarith) ht1))
  have hMel_bd : ‖mellin wFn (s + t + 1)‖ ≤ mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|) := by
    have him : (s + t + 1).im = s.im + t.im := by simp
    simpa [him] using norm_mellin_wFn_le (ζ := s + t + 1)
      (by simp; linarith) (by simp; linarith)
  have hK_norm : ‖Kfn N s t‖ =
      ‖(N : ℂ) ^ z‖ * ‖Sfn N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖) := by
    unfold Kfn Gfn
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hterm1 := poly_exp_absorb s.im t.im
  have hterm2 : (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
      Real.exp (-(1 / 2) * |s.im + t.im|) ≤
      20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
    have h := poly_exp_absorb t.im s.im
    rw [add_comm t.im s.im] at h
    linarith
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hcs_nn : 0 ≤ CS N := CS_nonneg N
  have hNcs_nn : 0 ≤ (N : ℝ) * CS N := mul_nonneg hN_pos.le hcs_nn
  have hbc_nn : 0 ≤ betaConst := betaConst_nonneg
  have hmc_nn : 0 ≤ mellinConst := mellinConst_nonneg
  rw [hK_norm]
  calc ‖(N : ℂ) ^ z‖ * ‖Sfn N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖)
      ≤ (N : ℝ) * CS N * (Real.pi * (betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|)) *
          ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) *
          (2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|)) *
          (mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|))) := by
        gcongr
    _ = 2 * Cbase *
          ((1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |s.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|) +
          (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|)) := by
        dsimp [Cbase]; ring
    _ ≤ 2 * Cbase *
          (20 * (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) +
          20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = (40 * Cbase) *
          (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by ring

private noncomputable def lineFn (d x : ℝ) : ℂ :=
  (((1 + d) / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I

private lemma main_invariance :
    ∀ (N : ℕ), 2 ≤ N → ∀ d : ℝ, 0 < d → d ≤ 1 / 8 →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => Kfn N (lineFn d p.1) (lineFn d p.2)) ∧
      (∫ p : ℝ × ℝ, Kfn N (lineFn d p.1) (lineFn d p.2)) =
        ∫ p : ℝ × ℝ, Kfn N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2) := by
  intro N hN d hd0 hd1
  let d₁ : ℝ := 1 / 96
  let δ₀ : ℝ := min d d₁
  have hδ0 : 0 < δ₀ := lt_min hd0 (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 8 := (min_le_left d d₁).trans hd1
  let σ₀ : ℝ := (1 + d) / 2
  let σ₁ : ℝ := (1 + d₁) / 2
  have hmin_ge : (1 + δ₀) / 2 ≤ min σ₀ σ₁ :=
    le_min
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_left d d₁)) (by norm_num))
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_right d d₁)) (by norm_num))
  have hmax_le : max σ₀ σ₁ ≤ 9 / 16 := max_le (by dsimp [σ₀]; linarith) (by dsimp [σ₁, d₁]; norm_num)
  have hmin_gt : (1 / 2 : ℝ) < min σ₀ σ₁ := by linarith
  have hmax_lt : max σ₀ σ₁ < (5 / 8 : ℝ) := by linarith
  rcases norm_Kfn_le hN hδ0 hδ1 with ⟨M, hM0, hM⟩
  let H : ℝ → ℝ → ℝ × ℝ → ℂ := fun σ τ p =>
    Kfn N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      M * (Real.exp (-|p.1|) * Real.exp (-(1 / 4) * |p.1 + p.2|) +
        Real.exp (-|p.2|) * Real.exp (-(1 / 4) * |p.1 + p.2|))) := by
    have h1 := integrable_exp_prod_left (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    have h2 := integrable_exp_prod_right (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    simpa [neg_one_mul] using (h1.add h2).const_mul M
  have hH_int : ∀ σ τ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      min σ₀ σ₁ ≤ τ → τ ≤ max σ₀ σ₁ → Integrable (H σ τ) := by
    intro σ τ hσ0 hσ1 hτ0 hτ1
    have hcont : Continuous (H σ τ) :=
      continuous_Kfn_lines hN
        (lt_of_lt_of_le hmin_gt hσ0) (lt_of_le_of_lt hσ1 hmax_lt)
        (lt_of_lt_of_le hmin_gt hτ0) (lt_of_le_of_lt hτ1 hmax_lt)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hb := hM ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    simpa [H] using hb
  have hInt00 : Integrable (H σ₀ σ₀) :=
    hH_int σ₀ σ₀ (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt10 : Integrable (H σ₁ σ₀) :=
    hH_int σ₁ σ₀ (min_le_right _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt11 : Integrable (H σ₁ σ₁) :=
    hH_int σ₁ σ₁ (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
  have hsubStrip : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ Strip :=
    fun w hlo hhi => ⟨lt_of_lt_of_le hmin_gt hlo, lt_of_le_of_lt hhi hmax_lt⟩
  have hstep1 : ∀ y : ℝ, (∫ x : ℝ, H σ₀ σ₀ (x, y)) = ∫ x : ℝ, H σ₁ σ₀ (x, y) := by
    intro y
    have htStrip : ((σ₀ : ℂ) + (y : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ x : ℝ, Kfn N ((σ₀ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ x : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun s => Kfn N s ((σ₀ : ℂ) + (y : ℂ) * Complex.I))
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn_left hN htStrip) ?_
    intro σ x hσ0 hσ1
    have hb := hM ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge (min_le_left σ₀ σ₁))
      (by simp; exact le_trans (le_max_left σ₀ σ₁) hmax_le)
    have him1 : ((σ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((σ₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    calc ‖Kfn N ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |x|)) :=
          mul_le_mul_of_nonneg_left (exp_dom_le_left x y) hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |x|) := by ring
  have hstep2 : ∀ x : ℝ, (∫ y : ℝ, H σ₁ σ₀ (x, y)) = ∫ y : ℝ, H σ₁ σ₁ (x, y) := by
    intro x
    have hsStrip : ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ y : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun t => Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) t)
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn_right hN hsStrip) ?_
    intro τ y hτ0 hτ1
    have hb := hM ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge (min_le_right σ₀ σ₁))
      (by simp; exact le_trans (le_max_right σ₀ σ₁) hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    have him1 : ((σ₁ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((τ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    have hdom_r : Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
        Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤ 2 * Real.exp (-(1 / 4) * |y|) := by
      have h := exp_dom_le_left y x
      rw [add_comm y x] at h
      linarith
    calc ‖Kfn N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |y|)) :=
          mul_le_mul_of_nonneg_left hdom_r hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |y|) := by ring
  refine ⟨hInt00, ?_⟩
  change (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume)) =
    ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume)
  calc (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume))
      = ∫ x : ℝ, ∫ y : ℝ, H σ₀ σ₀ (x, y) := MeasureTheory.integral_prod (H σ₀ σ₀) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₀ σ₀ (x, y) :=
        MeasureTheory.integral_integral_swap (f := fun x y => H σ₀ σ₀ (x, y)) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₁ σ₀ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₀ (x, y) :=
        (MeasureTheory.integral_integral_swap (f := fun x y => H σ₁ σ₀ (x, y)) hInt10).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₁ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep2)
    _ = ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume) :=
        (MeasureTheory.integral_prod (H σ₁ σ₁) hInt11).symm

end AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityLineInvariance : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let S := fun N (z : ℂ) =>
      ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q*(q : ℂ)^(-z)*E q z
    let F := fun (N : ℕ) (d : ℝ) (p : ℝ × ℝ) =>
      let s := line d p.1
      let t := line d p.2
      let z := s+t-1
      (N : ℂ)^z*S N z*G s t
    ∀ (N : ℕ), 2 ≤ N → ∀ d : ℝ, 0 < d → d ≤ 1/8 →
      MeasureTheory.Integrable (F N d) ∧
      (∫ p : ℝ × ℝ, F N d p) = ∫ p : ℝ × ℝ, F N (1/96) p) := by
  dsimp only
  intro N hN d hd0 hd1
  have hF_eq : ∀ d' : ℝ,
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
          ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) *
            (1 - (p_1 : ℂ) ^ (-1 - ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) /
            (1 - 1 / (p_1 : ℂ)) ^ 2) *
          ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1))) /
              ((p_1 : ℂ) - 1)) ^ 2 else 1)) *
        ((Real.pi : ℂ) *
          (Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
            (Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) *
              Complex.Gamma ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) *
          (riemannZeta ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
            riemannZeta (1 + ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) /
            ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
          ((Complex.sin ((Real.pi : ℂ) *
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ +
            (Complex.sin ((Real.pi : ℂ) *
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))⁻¹) *
          mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
            (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
            ((((1 + d') / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + d') / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1))) =
      fun p : ℝ × ℝ =>
        AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Kfn N
          (AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.lineFn d' p.1)
          (AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.lineFn d' p.2) := by
    intro d'
    funext p
    have hw_eq : (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ)) =
        AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.wFn := by
      funext x
      unfold AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.wFn
        AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.wR
        AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.sincR
      by_cases hx : x = 1 <;> simp [hx]
    have hS_eq : ∀ z : ℂ,
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-z) *
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + z)) * (1 - (p_1 : ℂ) ^ (-1 - z)) /
              (1 - 1 / (p_1 : ℂ)) ^ 2) *
          ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-z)) / ((p_1 : ℂ) - 1)) ^ 2 else 1)) =
        AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Sfn N z := by
      intro z
      unfold AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Sfn
      refine Finset.sum_congr (by ext q; simp) fun q _ => ?_
      have hd_eq :
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) =
          AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.deltaFn q := by
        unfold AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.deltaFn
        by_cases h2 : 2 ∣ q <;> simp [h2]
      have hE_eq :
          ((∏ p_1 ∈ q.primeFactors,
            (1 - (p_1 : ℂ) ^ (-1 + z)) * (1 - (p_1 : ℂ) ^ (-1 - z)) /
              (1 - 1 / (p_1 : ℂ)) ^ 2) *
          ∏' p_1 : ℕ, if Nat.Prime p_1 ∧ ¬ p_1 ∣ q then
            1 - ((1 - (p_1 : ℂ) ^ (-z)) / ((p_1 : ℂ) - 1)) ^ 2 else 1) =
          AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Efn q z := by
        unfold AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Efn
          AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Bfn
          AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.tailQ
          AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Afn
        apply congrArg₂ (· * ·) rfl
        refine tprod_congr fun p_1 => ?_
        by_cases hp : Nat.Prime p_1 ∧ ¬ p_1 ∣ q <;> simp [hp]
      rw [hd_eq, hE_eq]
    simp only [AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Kfn,
      AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Gfn,
      AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.Rfn,
      AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.lineFn, hw_eq, hS_eq]
  rw [hF_eq d, hF_eq (1 / 96)]
  exact AlpogeRouteRatiosSqrtReflectedParityLineInvarianceAux.main_invariance N hN d hd0 hd1
