import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.FoldedGrid
import Main

/-! Sharp cutoffs on ragged, separated lists at every additive residue.
The cutoff may vary sample by sample. This is the analytic input (2) of
FareyMax.md, with an extra harmless logarithm from the weighted grid. -/

namespace Worst23.Sharp
open AddCircle Finset MeasureTheory WnqmGoldbach19 WnqmGoldbach19.Damped WnqmGoldbach19.Additive
open GoldbachDensity GoldbachDensityCircle WnqmKcDeviation ArithmeticFunction

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def weight (Y : ℝ) (z : (AddCircle (1:ℝ))) := Y / (1 + Y*‖z‖)

theorem weight_mass : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 4 ≤ Y →
    (∫ z, weight Y z ∂haarAddCircle) ≤ C * Real.log (3*Y) := by
  obtain ⟨C,hC,H⟩ := cumulative
  refine ⟨C*2, by positivity, ?_⟩
  intro Y hY
  have hm := H Y 2 (fun _ => Y) hY (by norm_num) continuous_const (fun _ => by linarith)
    (by intro r _ _; rw [intervalIntegral.integral_const,smul_eq_mul]; linarith)
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 (-(1/2)),
    show (-(1/2):ℝ) + 1 = 1/2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  refine le_trans (le_of_eq ?_) hm
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  intro u hu
  simp only [weight, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (show |u| ≤ |(1:ℝ)|/2 by rw [abs_one]; exact abs_le.mpr hu)]

variable {Y R : ℝ}

private theorem weight_cont (hy : 0 < Y) : Continuous (weight Y) := by
  unfold weight
  exact continuous_const.div (continuous_const.add (continuous_const.mul continuous_norm))
    (fun z => ne_of_gt (show 0 < 1 + Y*‖z‖ by positivity))

private theorem weight_nonneg (hy : 0 < Y) (z : (AddCircle (1:ℝ))) : 0 ≤ weight Y z := by
  unfold weight
  positivity

private theorem compact_int {E : Type} [NormedAddCommGroup E] {f : (AddCircle (1:ℝ)) → E} (h : Continuous f) :
    Integrable f haarAddCircle := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem weighted_cs (hy : 0 < Y) {F : (AddCircle (1:ℝ)) → ℂ} (hc : Continuous F)
    {M : ℝ} (hm : 0 < M) (h : (∫ z, weight Y z ∂haarAddCircle) ≤ M) :
    (∫ z, ‖F z‖ * weight Y z ∂haarAddCircle)^2 ≤
      M * ∫ z, ‖F z‖^2 * weight Y z ∂haarAddCircle := by
  let I := ∫ z, ‖F z‖ * weight Y z ∂haarAddCircle
  have hw := weight_cont hy
  have hJ : Integrable (fun z => M * (‖F z‖^2 * weight Y z)) haarAddCircle :=
    compact_int (continuous_const.mul ((hc.norm.pow 2).mul hw))
  have ht : Integrable (fun z => I^2/M * weight Y z) haarAddCircle :=
    compact_int (continuous_const.mul hw)
  have hu : (∫ z, (2*I) * (‖F z‖ * weight Y z) ∂haarAddCircle) ≤
      ∫ z, M * (‖F z‖^2 * weight Y z) + (I^2/M) * weight Y z ∂haarAddCircle := by
    refine integral_mono ?_ (hJ.add ht) ?_
    · exact compact_int (continuous_const.mul (hc.norm.mul hw))
    intro z
    change 2*I * (‖F z‖ * weight Y z) ≤ M * (‖F z‖^2 * weight Y z) + I^2/M * weight Y z
    apply le_of_mul_le_mul_left _ hm
    rw [mul_add, ← mul_assoc M (I^2/M), mul_div_cancel₀ _ hm.ne']
    linarith only [mul_nonneg (sq_nonneg (M * ‖F z‖ - I)) (weight_nonneg hy z)]
  rw [integral_const_mul, integral_add hJ ht, integral_const_mul, integral_const_mul] at hu
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ I^2/M)
  rw [div_mul_cancel₀ _ hm.ne'] at he
  change I^2 ≤ _
  change 2*I*I ≤ _ at hu
  linarith only [hu,he]

/-- Bound a single hard cutoff by a log-weighted residual integral. -/
theorem prefix_bound {a : ℕ → ℂ} (hY : 4 ≤ Y) (hs : Summable (fun n => ‖damp Y a n‖))
    {M : ℝ} (hm : 0 < M) (h : (∫ z, weight Y z ∂haarAddCircle) ≤ M)
    (m : ℕ) (hmY : (m:ℝ) ≤ Y) :
    ‖∑ j ∈ range (m+1), a j‖^2 ≤ (Real.exp 1 * 4)^2 * M *
      ∫ z, ‖positiveFrequencySeries (damp Y a) z‖^2 * weight Y z ∂haarAddCircle := by
  let F := positiveFrequencySeries (damp Y a)
  have hy : 0 < Y := by linarith
  have hc : Continuous F := series_continuous hs
  have hp : 1 ≤ Real.exp 1 * rate Y ^ m := by
    rw [rate_pow, ← Real.exp_add, Real.one_le_exp_iff, neg_div]
    linarith only [(div_le_one hy).mpr hmY]
  have hi : ‖fourierCoeff (fun z => F z * geom Y z) (m:ℤ)‖ ≤
      4 * ∫ z, ‖F z‖ * weight Y z ∂haarAddCircle := by
    rw [fourierCoeff, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
      (compact_int (continuous_const.mul (hc.norm.mul (weight_cont hy)))) ?_
    filter_upwards with z
    simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_mul]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [weight, ← mul_div_assoc]
    exact geometric_decay (by linarith) z
  unfold F at hi
  rw [prefix_coeff hy hs, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (rate_pos Y)] at hi
  have hu := le_mul_of_one_le_left (norm_nonneg (∑ j ∈ range (m+1), a j)) hp
  rw [mul_assoc] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)
  rw [← mul_assoc] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  rw [mul_pow, mul_assoc ((Real.exp 1 * 4)^2)]
  exact mul_le_mul_of_nonneg_left (weighted_cs hy hc hm h) (sq_nonneg _)


/-- A separated list of translates obeys a weighted bound even far
outside the arc containing the list. -/
theorem shifted_sum (hY : 4 ≤ Y) (hr : 0 ≤ R) (s : Finset ℕ) (x : ℕ → (AddCircle (1:ℝ)))
    (hs : ∀ j ∈ s, ‖x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j)) (z : (AddCircle (1:ℝ))) :
    (∑ j ∈ s, weight Y (z-x j)) ≤
      4 * Y * (1 + 2*Y*R) * Real.log (3*Y) / (1 + Y*‖z‖) := by
  have hy : 0 < Y := by linarith
  have hn : (s.card:ℝ) ≤ (1+Y*R) * (4*Real.log (3*Y)) := by
    calc
      _ = ∑ _j ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ j ∈ s, (1+Y*R)*(1/(1+Y*‖0-x j‖)) := by
        refine sum_le_sum fun j hj => ?_
        rw [zero_sub, norm_neg, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
        gcongr
        exact hs j hj
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (separated_sum hY hsep 0) (by positivity)
  rw [le_div_iff₀ (by positivity),sum_mul]
  calc
    _ ≤ ∑ j ∈ s, (Y + Y^2 * R * (1/(1+Y*‖z-x j‖))) := by
      refine sum_le_sum fun j hj => ?_
      have ht : ‖z‖ ≤ ‖z-x j‖ + R := by linarith only [norm_sub_norm_le z (x j),hs j hj]
      unfold weight
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ht hy.le]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const,nsmul_eq_mul,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_right hn hy.le,
        mul_le_mul_of_nonneg_left (separated_sum hY hsep z) (by positivity : 0 ≤ Y^2*R)]

variable {q : ℕ} [NeZero q]

/-- Inclusive initial segment; both the prime sum and the unit main term start at one. -/
noncomputable def sharp (q a : ℕ) [NeZero q] (v : (AddCircle (1:ℝ))) (m : ℕ) : ℂ :=
  ∑ j ∈ range (m+1), if j = 0 then 0 else (vonMangoldt j : ℂ) *
    fourier (j:ℤ) (v + (((a:ℝ)/q : ℝ) : (AddCircle (1:ℝ)))) - ramanujanCoeff q a * fourier (j:ℤ) v

theorem point (hY : 4 ≤ Y) {M : ℝ} (hm : 0 < M)
    (h : (∫ z, weight Y z ∂haarAddCircle) ≤ M) {a : ℕ} (ha : a < q)
    (v : (AddCircle (1:ℝ))) (m : ℕ) (hmY : (m:ℝ) ≤ Y) :
    ‖sharp q a v m‖^2 ≤ (Real.exp 1 * 4)^2 * M *
      ∫ z, ‖residual Y q a z‖^2 * weight Y (z-v) ∂haarAddCircle := by
  obtain ⟨r,c,_,_,_,_,he,hg⟩ := reduce_phase q a ha
  let i := (r,c)
  have hcen : arcCenter i = (a:ℝ)/q := he.symm
  have hamp : amplitude i.1 = ramanujanCoeff q a := hg.symm
  let b := WnqmGoldbach19.Additive.offset v
  have hv : (b : (AddCircle (1:ℝ))) = v := WnqmGoldbach19.Additive.offset_coe v
  have h1 : 1 ≤ Y := by linarith
  have hsh : sharp q a v m = ∑ n ∈ range (m+1), Damped.atom i b n := by
    simp only [sharp, Damped.atom, hcen, hamp, AddCircle.coe_add,hv]
  rw [hsh]
  apply (prefix_bound hY (atom_series h1 i b 0).1 hm h m hmY).trans_eq
  have hf (s : (AddCircle (1:ℝ))) : ‖positiveFrequencySeries (damp Y (Damped.atom i b)) s‖^2 * weight Y s =
      (fun z => ‖residual Y q a z‖^2 * weight Y (z-v)) (s+v) := by
    rw [(atom_series h1 i b s).2]
    simp only [Damped.error,hcen,hamp,AddCircle.coe_add,hv,← add_assoc,
      WnqmGoldbach19.Additive.residual,add_sub_cancel_right]
  simp_rw [hf]
  rw [integral_add_right_eq_self (fun z => ‖residual Y q a z‖^2 * weight Y (z-v)) v]

private theorem residue_samples (hY : 4 ≤ Y) (hr : 0 ≤ R) (a : ℕ) (s : Finset ℕ)
    (x : ℕ → (AddCircle (1:ℝ))) (hs : ∀ j ∈ s, ‖x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j)) :
    (∑ j ∈ s, ∫ z, ‖residual Y q a z‖^2 * weight Y (z-x j) ∂haarAddCircle) ≤
      4 * Y * (1 + 2*Y*R) * Real.log (3*Y) *
        ∫ z, weightedTerm Y q a z ∂haarAddCircle := by
  have hy : 0 < Y := by linarith
  have hi (j : ℕ) (_ : j ∈ s) : Integrable
      (fun z => ‖residual Y q a z‖^2 * weight Y (z-x j)) haarAddCircle :=
    compact_int (((residual_continuous (by linarith : 1 ≤ Y) q a).norm.pow 2).mul
      ((weight_cont hy).comp (continuous_id.sub continuous_const)))
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hi) ((weighted_integrable hY a).const_mul _)
  intro z
  change ∑ j ∈ s, ‖residual Y q a z‖^2 * weight Y (z-x j) ≤ _
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (shifted_sum hY hr s x hs hsep z) (sq_nonneg _)).trans_eq
  unfold weightedTerm
  ring


theorem all_residues (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y R : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y → 0 ≤ R →
    ∀ (s : ℕ → Finset ℕ) (x : ℕ → ℕ → (AddCircle (1:ℝ))) (m : ℕ → ℕ → ℕ),
    (∀ a ∈ range q, ∀ j ∈ s a, (m a j:ℝ) ≤ Y) →
    (∀ a ∈ range q, ∀ j ∈ s a, ‖x a j‖ ≤ R) →
    (∀ a ∈ range q, ∀ i ∈ s a, ∀ j ∈ s a, i ≠ j → 1/Y ≤ dist (x a i) (x a j)) →
    (∑ a ∈ range q, ∑ j ∈ s a, ‖sharp q a (x a j) (m a j)‖^2) ≤
      C * Y * ((q:ℝ) + 2*Y*q*R) * Real.log (3*Y)^5 := by
  obtain ⟨C,hC,hc⟩ := weighted_grid hg
  obtain ⟨A,hA,ha⟩ := weight_mass
  refine ⟨(Real.exp 1 * 4)^2 * A * 4 * C, by positivity, ?_⟩
  intro q hq Y R hY hqY hr s x m hm hs hd
  have hy : 0 < Y := by linarith
  have hlog : 0 < Real.log (3*Y) := by linarith only [log_ge_one hY]
  let U := (Real.exp 1 * 4)^2 * (A * Real.log (3*Y))
  let V := 4 * Y * (1 + 2*Y*R) * Real.log (3*Y)
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  have hp (a : ℕ) (ha' : a ∈ range q) :
      (∑ j ∈ s a, ‖sharp q a (x a j) (m a j)‖^2) ≤
        U * (V * ∫ z, weightedTerm Y q a z ∂haarAddCircle) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (residue_samples (q:=q) hY hr a
      (s a) (x a) (hs a ha') (hd a ha')) hu.le)
    rw [mul_sum]
    exact sum_le_sum fun j hj => point hY (by positivity) (ha Y hY) (mem_range.mp ha')
      (x a j) (m a j) (hm a ha' j hj)
  have hi (a : ℕ) (_ : a ∈ range q) : Integrable (weightedTerm Y q a) haarAddCircle :=
    weighted_integrable hY a
  apply (sum_le_sum hp).trans
  rw [← mul_sum, ← mul_sum, ← integral_finsetSum _ hi]
  simp only [weightedTerm,← sum_div]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc q Y hY hqY) hv.le) hu.le).trans_eq
  unfold U V
  ring


/-- A differentiated or translated sampling grid is not assumed. Points
are assigned to any nearest residue at the requested auxiliary modulus. -/
theorem folded (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y T V : ℝ),
    4 ≤ Y → (q:ℝ) ≤ Y → 0 ≤ T → 0 ≤ V →
    ∀ (I : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (m : ℕ → ℕ),
    (∀ j ∈ I, (m j:ℝ) ≤ Y) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1/Y ≤ dist (θ i) (θ j)) →
    (∀ a < q, ∀ j ∈ I, V ≤ ‖sharp q a (θ j - (((a:ℝ)/q : ℝ) : (AddCircle (1:ℝ)))) (m j)‖) →
    ((I.filter fun j => ‖q • θ j‖ ≤ T).card:ℝ) * V^2 ≤
      C * Y * ((q:ℝ) + 2*Y*T) * Real.log (3*Y)^5 := by
  obtain ⟨C,hC,g⟩ := all_residues hg
  refine ⟨C,hC,?_⟩
  intro q hq Y T V hY hqY hT hV I θ m hm hd h
  let x (a j : ℕ) := θ j - (((a:ℝ)/q : ℝ) : (AddCircle (1:ℝ)))
  let s (a : ℕ) := I.filter fun j => ‖x a j‖ ≤ T/q
  have hc : (I.filter fun j => ‖q • θ j‖ ≤ T).card ≤ ∑ a ∈ range q, (s a).card := by
    apply le_trans _ (card_biUnion_le (s:=range q) (t:=s))
    apply card_le_card
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    obtain ⟨a,ha,he⟩ := ArcChoice.near_residue (NeZero.pos q) (θ i)
    exact mem_biUnion.mpr ⟨a,mem_range.mpr ha,
      mem_filter.mpr ⟨hi,he.le.trans (div_le_div_of_nonneg_right hv (by positivity))⟩⟩
  have hsep (a : ℕ) (_ : a ∈ range q) (i : ℕ) (hi : i ∈ s a)
      (j : ℕ) (hj : j ∈ s a) (hne : i ≠ j) : 1/Y ≤ dist (x a i) (x a j) := by
    unfold x
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
  have hu := g q Y (T/q) hY hqY (by positivity) s x (fun _ => m)
    (fun _ _ j hj => hm j (mem_filter.mp hj).1) (fun _ _ _ hj => (mem_filter.mp hj).2) hsep
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg V)).trans
  rw [Nat.cast_sum,sum_mul]
  refine le_trans ?_ (hu.trans_eq ?_)
  · refine sum_le_sum fun a ha => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => pow_le_pow_left₀ hV (h a (mem_range.mp ha) j (mem_filter.mp hj).1) 2
  · have hp : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp


end Worst23.Sharp
