import Conjectures.Goldbach.Hx1454MeanSquare.Part008

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GridAbel -/
section
namespace HXMS19.Additive

open GoldbachDensity GoldbachDensityCircle ExtendedModel ArcChoice Damped KcDeviation
open AddCircle Finset MeasureTheory
open scoped NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {K : ℝ≥0} {X : ℕ} {Y : ℝ}

noncomputable def deviationEnergy (Y : ℝ) (q a : ℕ) [NeZero q]
    (v z : AddCircle (1:ℝ)) : ℝ :=
  ‖residual Y q a z‖^2 * ‖geom Y (z-v)‖^2

theorem discrepancy_integral (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1))
    (hx : 0 < X) (hY : Y = 4*(X:ℝ)) {q a : ℕ} [NeZero q] (hq : q ≤ 4*X) (ha : a < q) :
    ∃ i ∈ majorArcIndices (4*X), ∀ t : AddCircle (1:ℝ),
      ‖discrepancy ψ X (fun _ => i) t‖^2 ≤
        (4 * (K:ℝ)^2 * Real.exp 4 ^2 / Y) *
          ∫ z, deviationEnergy Y q a (t - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))) z ∂haarAddCircle := by
  obtain ⟨k,c,hk,hkq,hc,hck,he,hg⟩ := reduce_phase q a ha
  let i := (k,c)
  have hcen : arcCenter i = (a:ℝ)/q := he.symm
  have hamp : amplitude i.1 = ramanujanCoeff q a := hg.symm
  have h1 : 1 ≤ Y := by linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hy : 0 < Y := by linarith
  have hN : ((4*X : ℕ):ℝ) ≤ 4*Y := by push_cast; linarith
  refine ⟨i,mem_majorArcIndices.mpr ⟨hk,hkq.trans hq,hc,hck⟩,?_⟩
  intro t
  let b := arcCoordinate i t
  let v := t - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hv : v = (b : AddCircle (1:ℝ)) := by
    have ht := lift_arcCoordinate i t
    rw [AddCircle.coe_add,hcen] at ht
    exact sub_eq_of_eq_add ht.symm
  let F := deviationEnergy Y q a v
  have hf (s : AddCircle (1:ℝ)) :
      ‖positiveFrequencySeries (damp Y (atom i b)) s * geom Y s‖^2 = F (s+v) := by
    rw [(atom_series h1 i b s).2,norm_mul,mul_pow]
    unfold F deviationEnergy
    rw [add_sub_cancel_right,hv,Damped.error,hamp,hcen,AddCircle.coe_add,← add_assoc]
    rfl
  rw [atom_sum hψ hx]
  refine (abel_energy hψ hK hx (atom i b)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (prefix_energy hy (atom_series h1 i b 0).1 _ hN) (by positivity : 0 ≤ (K:ℝ)^2 / X)).trans_eq ?_
  simp_rw [hf]
  rw [integral_add_right_eq_self]
  change _ = _ * ∫ z, F z ∂haarAddCircle
  rw [← mul_assoc]
  congr 1
  rw [hY]
  field_simp

theorem block_point {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
    (hψ : Cutoff ψ) (hK : LipschitzOnWith K ψ (Set.Icc 0 1)) (hx : 0 < X)
    (hY : Y = 4*(X:ℝ)) (h : Block ψ X δ t J V P)
    {q a : ℕ} [NeZero q] (hq : q ≤ 4*X) (ha : a < q) {j : ℕ} (hj : j ∈ J) :
    V^2 ≤ (16 * (K:ℝ)^2 * Real.exp 4 ^2 / Y) *
      ∫ z, deviationEnergy Y q a
        (t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))) z ∂haarAddCircle := by
  obtain ⟨i,hi,hb⟩ := discrepancy_integral hψ hK hx hY hq ha
  apply (pow_le_pow_left₀ h.2.1.le (h.comparison hj i hi).1 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)).trans_eq
  ring

end HXMS19.Additive
end

/- Goldbach19.WeightedGrid -/
section
namespace HXMS19.Additive

open AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def gridEnergy (Y : ℝ) (q : ℕ) [NeZero q] (z : AddCircle (1:ℝ)) : ℝ :=
  ∑ a ∈ range q, ‖residual Y q a z‖^2

theorem energy_continuous {Y : ℝ} (hY : 1 ≤ Y) (q : ℕ) [NeZero q] :
    Continuous (gridEnergy Y q) :=
  continuous_finsetSum _ fun a _ => (residual_continuous hY q a).norm.pow _

theorem weighted_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y →
      (∫ z, gridEnergy Y q z / (1 + Y*‖z‖) ∂haarAddCircle) ≤
        C * (q:ℝ) * Real.log (3*Y)^3 := by
  obtain ⟨A,hA,h⟩ := periodic_grid hg
  obtain ⟨B,hB,g⟩ := cumulative
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro q hq Y hY hqY
  have hc := (energy_continuous (show 1 ≤ Y by linarith) q).comp (AddCircle.continuous_mk' 1)
  have hF := g Y (A * (q:ℝ) * Real.log (3*Y)^2)
    (fun u => gridEnergy Y q (u : AddCircle (1:ℝ))) hY (by positivity) hc
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun r hr hr' => h q Y r hY hqY hr hr')
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← AddCircle.integral_preimage 1 (-(1/2)),
    show (-(1/2):ℝ) + 1 = 1/2 by norm_num,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  refine le_trans (le_of_eq ?_) (hF.trans_eq (by ring))
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  intro u hu
  dsimp only
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact abs_le.mpr hu)]

end HXMS19.Additive
end

/- Goldbach19.SampleGrid -/
section
namespace HXMS19.Additive

open Damped AddCircle Finset MeasureTheory

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Y R : ℝ} {q : ℕ} [NeZero q]

noncomputable def weightedTerm (Y : ℝ) (q a : ℕ) [NeZero q] (z : AddCircle (1:ℝ)) : ℝ :=
  ‖residual Y q a z‖^2 / (1 + Y*‖z‖)

theorem weighted_integrable (hY : 4 ≤ Y) (a : ℕ) :
    Integrable (weightedTerm Y q a) haarAddCircle := by
  have hy : 0 < Y := by linarith
  have hc : Continuous (weightedTerm Y q a) := by
    apply ((residual_continuous (show 1 ≤ Y by linarith) q a).norm.pow 2).div
      (continuous_const.add (continuous_const.mul continuous_norm))
    intro z
    exact ne_of_gt (show 0 < 1 + Y*‖z‖ by positivity)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sum_deviations (hY : 4 ≤ Y) (hr : 0 ≤ R) (a : ℕ) (s : Finset ℕ)
    (x : ℕ → AddCircle (1:ℝ)) (hs : ∀ j ∈ s, ‖x j‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/Y ≤ dist (x i) (x j)) :
    ∑ j ∈ s, (∫ z, deviationEnergy Y q a (x j) z ∂haarAddCircle) ≤
      64 * Y^2 * (1 + Y*R) * Real.log (3*Y) *
        ∫ z, weightedTerm Y q a z ∂haarAddCircle := by
  have hy : 0 < Y := by linarith
  let L := 64 * Y^2 * (1 + Y*R) * Real.log (3*Y)
  have hf (j : ℕ) (_ : j ∈ s) : Integrable (deviationEnergy Y q a (x j)) haarAddCircle := by
    have hc : Continuous (deviationEnergy Y q a (x j)) :=
      ((residual_continuous (show 1 ≤ Y by linarith) q a).norm.pow 2).mul
        (((continuous_geom hy).comp (continuous_id.sub continuous_const)).norm.pow 2)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ hf, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ hf) ((weighted_integrable hY a).const_mul L)
  intro z
  change ∑ j ∈ s, deviationEnergy Y q a (x j) z ≤ L * weightedTerm Y q a z
  unfold deviationEnergy weightedTerm
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric_sum hY hr hs hsep z) (sq_nonneg _)).trans_eq
  unfold L
  ring

theorem sample_grid (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Y R : ℝ), 4 ≤ Y → (q:ℝ) ≤ Y → 0 ≤ R →
      ∀ (s : ℕ → Finset ℕ) (x : ℕ → ℕ → AddCircle (1:ℝ)),
      (∀ a ∈ range q, ∀ j ∈ s a, ‖x a j‖ ≤ R) →
      (∀ a ∈ range q, ∀ i ∈ s a, ∀ j ∈ s a, i ≠ j → 1/Y ≤ dist (x a i) (x a j)) →
      (∑ a ∈ range q, ∑ j ∈ s a, ∫ z, deviationEnergy Y q a (x a j) z ∂haarAddCircle) ≤
        C * q * Y^2 * (1 + Y*R) * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := weighted_grid hg
  refine ⟨64*C, by positivity, ?_⟩
  intro q hq Y R hY hqY hr s x hs hd
  have hl : 0 < Real.log (3*Y) := by linarith [log_ge_one hY]
  have hy : 0 < Y := by linarith
  apply (sum_le_sum (s := range q) fun a ha =>
    sum_deviations (q := q) hY hr a (s a) (x a) (hs a ha) (hd a ha)).trans
  have hi (a : ℕ) (_ : a ∈ range q) : Integrable (weightedTerm Y q a) haarAddCircle :=
    weighted_integrable hY a
  rw [← mul_sum, ← integral_finsetSum _ hi]
  simp only [weightedTerm, ← sum_div]
  apply (mul_le_mul_of_nonneg_left (h q Y hY hqY) (by positivity :
    0 ≤ 64 * Y^2 * (1 + Y*R) * Real.log (3*Y))).trans_eq
  ring

end HXMS19.Additive
end

/- Goldbach19.FoldedGrid -/
section
namespace HXMS19.ArcChoice

open ExtendedModel GoldbachDensityCircle HXMS19.Additive AddCircle Finset MeasureTheory
open scoped Classical NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X q : ℕ} {δ V P T : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem near_residue (hq : 0 < q) (x : AddCircle (1:ℝ)) :
    ∃ a < q, ‖x - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))‖ = ‖q • x‖ / (q:ℝ) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  let w := offset (q • x)
  let v : AddCircle (1:ℝ) := ((w/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hv : q • (x-v) = 0 := by
    rw [nsmul_sub, sub_eq_zero]
    unfold v
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    exact (offset_coe _).symm
  obtain ⟨a,ha,he⟩ := (AddCircle.nsmul_eq_zero_iff hq).mp hv
  rw [mul_one] at he
  refine ⟨a,ha,?_⟩
  rw [he,sub_sub_cancel]
  have hw : |w| ≤ 1/2 := coordinate_half _ _
  have hb : |w / (q:ℝ)| ≤ |(1:ℝ)|/2 := by
    rw [abs_div,abs_one,abs_of_pos (by positivity : 0 < (q:ℝ))]
    exact (div_le_self (abs_nonneg _) hq').trans hw
  unfold v
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hb, abs_div,
    abs_of_pos (show 0 < (q:ℝ) by positivity), show |w| = ‖q • x‖ from offset_norm _]

noncomputable def foldedSet (X q : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (T : ℝ) :=
  J.filter fun j => ‖q • (t + sample X j)‖ ≤ T

noncomputable def near (X q a : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (T : ℝ) :=
  J.filter fun j => ‖t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))‖ ≤ T/(q:ℝ)

theorem folded_card (hq : 0 < q) :
    (foldedSet X q t J T).card ≤ ∑ a ∈ range q, (near X q a t J T).card := by
  apply le_trans _ (card_biUnion_le (s := range q) (t := fun a => near X q a t J T))
  apply card_le_card
  intro j hj
  obtain ⟨hj,hw⟩ := mem_filter.mp hj
  obtain ⟨a,ha,he⟩ := near_residue hq (t + sample X j)
  exact mem_biUnion.mpr ⟨a,mem_range.mpr ha,
    mem_filter.mpr ⟨hj,he.le.trans (div_le_div_of_nonneg_right hw (by positivity))⟩⟩

theorem Block.all_residues (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P →
      ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
      let Y := 4*(X:ℝ)
      (∑ a ∈ range q, ((near X q a t J T).card : ℝ)) * V^2 ≤
        C * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by
  obtain ⟨K,hK⟩ := hreg.exists_lipschitzOnWith (by simp) (convex_Icc 0 1) isCompact_Icc
  obtain ⟨A,hA,g⟩ := sample_grid hg
  let B := 16*(K:ℝ)^2 * Real.exp 4 ^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B*A + 1, by positivity, ?_⟩
  intro X δ t J V P hx h q T hq hqX ht
  let _ : NeZero q := ⟨hq.ne'⟩
  let Y := 4*(X:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hY : 4 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hqY : (q:ℝ) ≤ Y := by unfold Y; exact_mod_cast hqX
  let s (a : ℕ) := near X q a t J T
  let x (a j : ℕ) := t + sample X j - ((a/(q:ℝ):ℝ) : AddCircle (1:ℝ))
  have hs (a : ℕ) (_ : a ∈ range q) (j : ℕ) (hj : j ∈ s a) :
      ‖x a j‖ ≤ T/(q:ℝ) := (mem_filter.mp hj).2
  have hd (a : ℕ) (_ : a ∈ range q) (i : ℕ) (hi : i ∈ s a)
      (j : ℕ) (hj : j ∈ s a) (hne : i ≠ j) : 1/Y ≤ dist (x a i) (x a j) := by
    unfold x
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact h.separated (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne
  have he := g q Y (T/(q:ℝ)) hY hqY (by positivity) s x hs hd
  calc
    _ = ∑ a ∈ range q, ∑ _j ∈ s a, V^2 := by
      simp only [s,sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ B/Y * ∑ a ∈ range q, ∑ j ∈ s a,
        ∫ z, deviationEnergy Y q a (x a j) z ∂haarAddCircle := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [mul_sum]
      exact sum_le_sum fun j hj =>
        block_point hψ hK hx rfl h hqX (mem_range.mp ha) (mem_filter.mp hj).1
    _ ≤ B/Y * (A * q * Y^2 * (1 + Y*(T/(q:ℝ))) * Real.log (3*Y)^4) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = B*A * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hy.le)
        (by positivity)) (by positivity)

theorem Block.folded (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P →
      ∀ (q : ℕ) (T : ℝ), 0 < q → q ≤ 4*X → 0 ≤ T →
      let Y := 4*(X:ℝ)
      ((foldedSet X q t J T).card : ℝ) * V^2 ≤
        C * Y * ((q:ℝ) + Y*T) * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := Block.all_residues hg hψ hreg
  refine ⟨C,hC,?_⟩
  intro X δ t J V P hx hb q T hq hqX ht
  refine le_trans ?_ (h X δ t J V P hx hb q T hq hqX ht)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast folded_card (X := X) (t := t) (J := J) (T := T) hq

end HXMS19.ArcChoice
end

/- Goldbach19.Denominators -/
section
namespace HXMS19.ArcChoice

open ExtendedModel GoldbachDensityCircle AddCircle Finset
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X q : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem chosen_multiple (hx : 0 < X) (x : AddCircle (1:ℝ)) :
    let q := (pick (order X) x).1
    0 < q ∧ q ≤ order X ∧ ‖q • x‖ ≤ 1 / Real.sqrt (4*(X:ℝ)) := by
  have hh := order_ge_two hx
  let i := pick (order X) x
  obtain ⟨hi,hq,_⟩ := mem_majorArcIndices.mp ((pick_spec (show 0 < order X by omega)).2 x).1
  refine ⟨hi,hq,?_⟩
  let b := arcCoordinate i x
  have hc : i.1 • (arcCenter i : AddCircle (1:ℝ)) = 0 := by
    have h : 0 < i.1 := hi
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,arcCenter,mul_div_cancel₀ _ (by positivity)]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨(i.2:ℤ),by simp⟩
  have ht := lift_arcCoordinate i x
  rw [AddCircle.coe_add] at ht
  have hs : i.1 • x = i.1 • (b : AddCircle (1:ℝ)) := by
    rw [← ht,smul_add,hc,add_zero]
  refine le_trans ?_ (widths hx x).1
  change ‖i.1 • x‖ ≤ (i.1:ℝ) * |b|
  rw [hs]
  apply norm_nsmul_le.trans_eq
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (show |b| ≤ |(1:ℝ)|/2 by rw [abs_one]; exact coordinate_half _ _)]

noncomputable def atDenom (X q : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) :=
  J.filter fun j => (pick (order X) (t + sample X j)).1 = q

theorem Block.per_denominator (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P → ∀ q : ℕ,
      let Y := 4*(X:ℝ)
      ((atDenom X q t J).card : ℝ) * V^2 ≤
        C * Y * Real.sqrt Y * Real.log (3*Y)^4 := by
  obtain ⟨C,hC,h⟩ := Block.folded hg hψ hreg
  refine ⟨2*C, by positivity, ?_⟩
  intro X δ t J V P hx hb q
  let Y := 4*(X:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hys := Real.sqrt_pos.mpr hy
  rcases (atDenom X q t J).eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    dsimp
    positivity
  have hp := chosen_multiple hx (t + sample X j)
  dsimp only at hp
  rw [(mem_filter.mp hj).2] at hp
  have hq : (q:ℝ) ≤ Real.sqrt Y :=
    (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : q ≤ 4*X := by
    have hy1 : 1 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
    have hq' := hq.trans (Real.sqrt_le_iff.mpr ⟨hy.le,by nlinarith⟩ : Real.sqrt Y ≤ Y)
    unfold Y at hq'
    exact_mod_cast hq'
  have hs : atDenom X q t J ⊆ foldedSet X q t J (1/Real.sqrt Y) := by
    intro k hk
    obtain ⟨hkj,hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkj,?_⟩
    rw [← hke]
    exact (chosen_multiple hx _).2.2
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg V)).trans
  apply (h X δ t J V P hx hb q _ hp.1 hqX (by positivity)).trans
  have ht : Y * (1/Real.sqrt Y) = Real.sqrt Y := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hys.ne',Real.mul_self_sqrt hy.le]
  change C * Y * ((q:ℝ) + Y * (1/Real.sqrt Y)) * _ ≤ _
  rw [ht]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hq (Real.sqrt Y)) (by positivity : 0 ≤ C * Y))
    (by positivity : 0 ≤ Real.log (3*Y)^4)).trans_eq
  ring

theorem Block.range_energy (hg : DirichletGRH) (hψ : Cutoff ψ)
    (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (δ : ℝ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
      (V P : ℝ), 0 < X → Block ψ X δ t J V P → J.Nonempty →
      let D := C * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4
      V^2 ≤ D ∧ (J.card:ℝ) * V^2 ≤ P * D := by
  obtain ⟨C,hC,h⟩ := Block.per_denominator hg hψ hreg
  refine ⟨24*C, by positivity, ?_⟩
  intro X δ t J V P hx hb hn
  let D := 8*C * (X:ℝ)^(3/2:ℝ) * Real.log (12*(X:ℝ))^4
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 (q : ℕ) : ((atDenom X q t J).card : ℝ) * V^2 ≤ D := by
    refine (h X δ t J V P hx hb q).trans_eq ?_
    unfold D
    have hxx : 0 < (X:ℝ) := by positivity
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
      Real.sqrt_eq_rpow, show (3/2:ℝ) = 1+1/2 by ring, Real.rpow_add hxx,Real.rpow_one,
      show (3:ℝ) * (4*X) = 12*X by ring]
    ring
  let s := range (⌊2*P⌋₊+1)
  have hp := hb.2.2.1
  have hs : (s.card:ℝ) ≤ 3*P := by
    simp only [s,card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*P by linarith)]
  have hsub : J ⊆ s.biUnion (fun q => atDenom X q t J) := by
    intro j hj
    let q := (pick (order X) (t + sample X j)).1
    have hq : (q:ℝ) < 2*P := (hb.2.2.2 j hj).2.2.2.2
    exact mem_biUnion.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hq.le)),
      mem_filter.mpr ⟨hj,rfl⟩⟩
  have hcard : (J.card:ℝ) ≤ ∑ q ∈ s, ((atDenom X q t J).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  constructor
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨q,_,hj'⟩ := mem_biUnion.mp (hsub hj)
    have hl : (1:ℝ) ≤ (atDenom X q t J).card := by
      exact_mod_cast card_pos.mpr (show (atDenom X q t J).Nonempty from ⟨j,hj'⟩)
    apply ((le_mul_of_one_le_left (sq_nonneg _) hl).trans (h1 q)).trans
    apply (show D ≤ 3*D by linarith).trans_eq
    unfold D
    ring
  apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg V)).trans
  rw [sum_mul]
  apply (sum_le_sum fun q _ => h1 q).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs hd).trans_eq
  unfold D
  ring

end HXMS19.ArcChoice
end
