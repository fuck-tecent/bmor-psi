import Conjectures.Tfc.Tf074.Base
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a : ℕ → ℝ} {m : X → ℝ}

/- Compare the powers by the two endpoint secants of the exponential. -/
private lemma secant_estimate {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ t, 0 ≤ f t) {b : ℝ} (hb : b ∈ Icc (1/2) (3/2)) :
    f (1-3) ≤ f (1/2-3) + f (3/2-3) ∧
    |f (b-3) - f (1-3)| ≤ 2*|b-1| * (f (1/2-3) + f (3/2-3)) := by
  obtain ⟨hlo,hhi⟩ := hb
  constructor
  · have ht := hc.2 (mem_univ (1/2-3)) (mem_univ (3/2-3))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at ht
    rw [show (1:ℝ)/2 * (1/2-3) + 1/2 * (3/2-3) = 1-3 by norm_num] at ht
    linarith [hn (1/2-3),hn (3/2-3)]
  by_cases hb1 : b = 1
  · simp [hb1]
  have hl := hc.secant_mono (mem_univ (1-3)) (mem_univ (1/2-3)) (mem_univ (b-3))
    (by norm_num) (sub_left_inj.not.mpr hb1) (by linarith)
  have hu := hc.secant_mono (mem_univ (1-3)) (mem_univ (b-3)) (mem_univ (3/2-3))
    (sub_left_inj.not.mpr hb1) (by norm_num) (by linarith)
  rw [show (b-3) - (1-3) = b-1 by ring] at hl hu
  have hd : |(f (b-3)-f (1-3))/(b-1)| ≤ 2*(f (1/2-3)+f (3/2-3)) := by
    rw [show (1:ℝ)/2-3-(1-3) = -1/2 by norm_num,div_eq_mul_inv] at hl
    rw [show (3:ℝ)/2-3-(1-3) = 1/2 by norm_num,div_eq_mul_inv (f (3/2-3) - f (1-3))] at hu
    apply abs_le.mpr
    norm_num at hl hu ⊢
    constructor <;> linarith [hn (-2),hn (-(5/2)),hn (-(3/2))]
  rw [abs_div] at hd
  exact ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hb1))).mp hd).trans_eq
    (mul_right_comm _ _ _)

private def major (z : X) :=
  ‖z‖ ^ ((1:ℝ)/2 - 3) + ‖z‖ ^ ((3:ℝ)/2 - 3)

private def mismatch (b : ℝ) :=
  |rieszConstant 3 b| * (2*|b-1|) + |rieszConstant 3 b - rieszConstant 3 1|

private lemma mismatch_nn (b : ℝ) : 0 ≤ mismatch b := by
  unfold mismatch
  positivity

private lemma mismatch_limit (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => mismatch (a n)) atTop (𝓝 0) := by
  have hc := constant_tendsto ha
  simpa only [mismatch,sub_self,abs_zero,mul_zero,add_zero] using
    (hc.abs.mul ((ha.sub_const 1).abs.const_mul 2)).add (hc.sub_const (rieszConstant 3 1)).abs

private lemma kernel_compare {b : ℝ} (hb : b ∈ Icc (1/2) (3/2)) (z : X) :
    |rieszKernel 3 b z - rieszKernel 3 1 z| ≤ mismatch b * major z := by
  by_cases hz : z = 0
  · rw [hz,rieszKernel_zero,rieszKernel_zero,sub_self,abs_zero]
    exact mul_nonneg (mismatch_nn _) (by unfold major; positivity)
  have hp := norm_pos_iff.mpr hz
  obtain ⟨hs,hd⟩ := secant_estimate (convexOn_rpow_left hp)
    (fun t => Real.rpow_nonneg hp.le t) hb
  rw [rieszKernel_eq_of_ne_zero 3 b hz, rieszKernel_eq_of_ne_zero 3 1 hz]
  simp only [Nat.cast_ofNat]
  refine (abs_sub_le _ (rieszConstant 3 b * ‖z‖^((1:ℝ)-3)) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le _),
    mismatch,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

/- The next estimates use the argument of kamyururi,
   Tf072.Jacobi, Guard.small and Guard.row_under, at general order. -/
private lemma conv_bound75 (hm : Guard m) {b : ℝ} (hb : 0 < b) (hb3 : b < 3) :
    ∃ B : ℝ, ∀ x, conv b m x ≤ B := by
  have hb3' : b < (↑(3:ℕ) : ℝ) := by simpa
  have hc : Continuous (conv b m) :=
    continuous_iff_continuousAt.mpr fun x =>
      PotentialRegularity.densityPotential_continuousAt (N:=3)
        (by decide) hb hb3' hm.integ (hm.local_bound x)
  have hd : Tendsto (conv b m) (cocompact X) (𝓝 0) := by
    refine PotentialRegularity.densityPotential_tendsto_zero (N:=3)
      (by decide) hb hb3' hm.integ ?_
    intro ε hε
    have he := hm.decay.eventually (gt_mem_nhds hε)
    rw [← Metric.cobounded_eq_cocompact] at he
    obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
    refine ⟨max 1 R,by positivity,Eventually.of_forall fun y hy => ?_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (hm.nn y)]
    exact (hR (le_trans (le_max_right _ _) hy)).le
  let F : ZeroAtInftyContinuousMap X ℝ := ⟨⟨conv b m,hc⟩,hd⟩
  obtain ⟨B,hB⟩ := F.isBounded_range.bddAbove
  exact ⟨B, fun x => hB ⟨x,rfl⟩⟩

private lemma row75 (hm : Guard m) {b : ℝ} (hb : 0 < b) (hb3 : b < 3) (x : X) :
    Integrable (fun y => rieszKernel 3 b (x-y) * m y) volume :=
  PotentialRegularity.densityPotential_row_integrable (N:=3) (by decide) hb
    (by simpa) hm.integ (hm.local_bound x)

private lemma row_under75 (hm : Guard m) {g : X → ℝ} (hg : under m g)
    {b : ℝ} (hb : 0 < b) (hb3 : b < 3) (x : X) :
    Integrable (fun y => rieszKernel 3 b (x-y) * g y) volume := by
  have hmeas : Measurable (fun y => rieszKernel 3 b (x-y)) :=
    (rieszKernel_measurable 3 b).comp (measurable_const.sub measurable_id)
  apply (row75 hm hb hb3 x).mono' (hmeas.aestronglyMeasurable.mul hg.1)
  filter_upwards [hg.2] with y hy
  have hn : 0 ≤ rieszKernel 3 b (x-y) := rieszKernel_nonneg hb (by simpa) (x-y)
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left hy hn

private lemma power_rows75 (hm : Guard m) {b : ℝ} (hb : 0 < b) (hb3 : b < 3) :
    ∃ B : ℝ, ∀ x : X,
      Integrable (fun y => ‖x-y‖ ^ (b-3) * m y) volume ∧
      (∫ y, ‖x-y‖ ^ (b-3) * m y) ≤ B := by
  obtain ⟨B,hB⟩ := conv_bound75 hm hb hb3
  have hC : 0 < rieszConstant 3 b := rieszConstant_pos hb (by simpa)
  refine ⟨(rieszConstant 3 b)⁻¹ * B, fun x => ?_⟩
  have he : (fun y => ‖x-y‖ ^ (b-3) * m y) =
      (fun y => (rieszConstant 3 b)⁻¹ * (rieszKernel 3 b (x-y) * m y)) := by
    funext y
    rw [rieszKernel_eq_norm_rpow (N:=3) (alpha:=b) (by simpa)]
    simp only [Nat.cast_ofNat,mul_assoc,inv_mul_cancel_left₀ hC.ne']
  rw [he,integral_const_mul]
  exact ⟨(row75 hm hb hb3 x).const_mul _,mul_le_mul_of_nonneg_left (hB x) (by positivity)⟩

private lemma major_rows75 (hm : Guard m) :
    ∃ B : ℝ, ∀ x : X, Integrable (fun y => major (x-y) * m y) volume ∧
      (∫ y, major (x-y) * m y) ≤ B := by
  obtain ⟨A,hA⟩ := power_rows75 (b:=1/2) hm (by norm_num) (by norm_num)
  obtain ⟨B,hB⟩ := power_rows75 (b:=3/2) hm (by norm_num) (by norm_num)
  refine ⟨A+B,fun x => ?_⟩
  simp only [major,add_mul]
  rw [integral_add (hA x).1 (hB x).1]
  exact ⟨(hA x).1.add (hB x).1,add_le_add (hA x).2 (hB x).2⟩

private lemma conv_compare75 (hm : Guard m) {g : X → ℝ} (hg : under m g)
    {b : ℝ} (hb : b ∈ Icc (1/2) (3/2)) (x : X)
    (hi : Integrable (fun y => major (x-y) * m y) volume) :
    dist (field g x) (conv b g x) ≤ mismatch b * ∫ y, major (x-y) * m y := by
  have hu := row_under75 hm hg (b:=b) (by linarith [hb.1]) (by linarith [hb.2]) x
  have hv := hm.row_under hg x
  rw [dist_comm,Real.dist_eq,conv,field,← integral_sub hu hv,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hu.sub hv).abs (hi.const_mul _) ?_)
  filter_upwards [hg.2] with y hy
  rw [← sub_mul,abs_mul,← mul_assoc]
  have hk := kernel_compare hb (x-y)
  exact mul_le_mul hk hy (abs_nonneg _) ((abs_nonneg _).trans hk)

private lemma conv_uniform75 {g : ℕ → X → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hm : Guard m) (hg : ∀ n, under m (g n)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, dist (field (g n) x) (conv (a n) (g n) x) < ε := by
  obtain ⟨B,hB⟩ := major_rows75 hm
  have hl : Tendsto (fun n => mismatch (a n) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (mismatch_limit ha).mul_const B
  intro ε hε
  filter_upwards [ha.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 3/2)),hl.eventually (gt_mem_nhds hε)] with n hn hs
  intro x
  refine (conv_compare75 hm (hg n) hn x (hB x).1).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left (hB x).2 (mismatch_nn _)).trans_lt hs

private lemma conv_transfer75 {g : ℕ → X → ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hm : Guard m) (hg : ∀ n, under m (g n)) (x : X) {L : ℝ}
    (hl : Tendsto (fun n => field (g n) x) atTop (𝓝 L)) :
    Tendsto (fun n => conv (a n) (g n) x) atTop (𝓝 L) := by
  apply hl.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [conv_uniform75 ha hm hg ε hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hn x

/- The fixed field step uses the argument of kamyururi in
   Tf072.CompactLimit, Guard.limit_eq. -/
theorem conv_tendsto {g : ℕ → X → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hm : Guard m)
    (hg : ∀ n, under m (g n)) {f : X → ℝ}
    (hp : ∀ᵐ y ∂volume, Tendsto (fun n => g n y) atTop (𝓝 (f y))) (x : X) :
    Tendsto (fun n => conv (a n) (g n) x) atTop (𝓝 (field f x)) := by
  apply conv_transfer75 ha hm hg x
  apply tendsto_integral_of_dominated_convergence (F:=fun n y => k (x-y)*g n y)
    (f:=fun y => k (x-y)*f y) (fun y => k (x-y)*m y)
    (fun n => (hm.row_under (hg n) x).aestronglyMeasurable) (hm.row x)
  · intro n
    filter_upwards [(hg n).2] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k_nonneg _)]
    exact mul_le_mul_of_nonneg_left hy (k_nonneg _)
  · filter_upwards [hp] with y hy
    exact hy.const_mul _

private lemma field_compact75 {g : ℕ → X → ℝ} (hm : Guard m)
    (hg : ∀ n, under m (g n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ W : X → ℝ, Continuous W ∧
      ∀ x, Tendsto (fun n => field (g (i n)) x) atTop (𝓝 (W x)) := by
  obtain ⟨C,hC⟩ := conv_bound75 hm (b:=1) (by norm_num) (by norm_num)
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let G : ℕ → X → ℝ := fun n y => g n y / B
  have hG (n : ℕ) : under m (G n) := by
    refine ⟨(hg n).1.div₀ (aestronglyMeasurable_const (b:=B)),?_⟩
    filter_upwards [(hg n).2] with y hy
    dsimp only [G]
    rw [abs_div,abs_of_pos hBp]
    exact (div_le_self (abs_nonneg _) hB).trans hy
  have hf (n : ℕ) (x : X) : field (G n) x = field (g n) x / B := by
    simp only [field,G,← mul_div_assoc,integral_div]
  have hb (n : ℕ) (x : X) : |field (G n) x| ≤ 1 := by
    rw [hf,abs_div,abs_of_pos hBp,div_le_iff₀ hBp,one_mul]
    exact (hm.field_bound (hg n) x).trans ((hC x).trans (le_max_right _ _))
  obtain ⟨i,hi,V,hV,_,hl⟩ := point_subseq (F:=fun n => field (G n)) hb (hm.equi hG)
  refine ⟨i,hi,fun x => V x * B,hV.mul continuous_const,fun x => ?_⟩
  refine ((hl x).mul_const B).congr' (Eventually.of_forall fun n => ?_)
  rw [hf,div_mul_cancel₀ _ hBp.ne']

theorem conv_compact {g : ℕ → X → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hm : Guard m)
    (hg : ∀ n, under m (g n)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ W : X → ℝ, Continuous W ∧
      (∀ x, Tendsto (fun n => conv (a (i n)) (g (i n)) x) atTop (𝓝 (W x))) ∧
      ((∀ n, ∃ x, 3/4 < |conv (a n) (g n) x|) → W ≠ 0) := by
  obtain ⟨i,hi,W,hW,hl⟩ := field_compact75 hm hg
  have hu (n : ℕ) : under m ((g ∘ i) n) := hg (i n)
  refine ⟨i,hi,W,hW,fun x => conv_transfer75 (ha.comp hi.tendsto_atTop) hm hu x (hl x),?_⟩
  intro hlarge
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (conv_uniform75 (ha.comp hi.tendsto_atTop) hm hu (1/4) (by norm_num))
  let j (n : ℕ) := N+n
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_left h _
  have hsub (n : ℕ) : under m (g (i (j n))) := hg _
  refine point_nonzero (F:=fun n => field (g (i (j n)))) (hm.equi hsub) hm.small
    (fun n => hm.field_bound (hsub n)) ?_ (fun x => (hl x).comp hj.tendsto_atTop)
  intro n
  obtain ⟨x,hx⟩ := hlarge (i (j n))
  refine ⟨x,?_⟩
  have hd : dist (field (g (i (j n))) x) (conv (a (i (j n))) (g (i (j n))) x) < 1/4 :=
    hN (j n) (Nat.le_add_right N n) x
  rw [dist_comm,Real.dist_eq] at hd
  linarith [(abs_sub_abs_le_abs_sub _ _).trans_lt hd]

end Near75
