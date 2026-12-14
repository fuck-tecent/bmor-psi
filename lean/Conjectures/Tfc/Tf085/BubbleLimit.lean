import Conjectures.Tfc.Tf042
import Conjectures.Tfc.Tf082SmoothTests.Maximizer

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF085

/-! ### Section 1: Constant kappa3 and exact bridge to Tf042 / TfcTf000 -/

def kappa3 : ℝ :=
  -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
    (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2

private lemma kappa3_eq_offset : kappa3 = Dot042.offset 3 := by
  unfold kappa3 Dot042.offset Dot042.psi
  norm_num

private lemma sigma_eq_sigma3 : TF082.σ = Tf042Selection.Selection033.sigma 3 := by
  rw [← TF082.sphere_factor, measureReal_def]
  unfold Tf042Selection.Selection033.sigma
  norm_num

private lemma A_eq_massL2 (f : TF082.X → ℝ) : TF082.A f = TfcTf000.massL2 f := by
  unfold TF082.A TfcTf000.massL2 TfcTf000.lebesgue
  congr 1
  funext x
  exact (sq_abs (f x)).symm

private lemma inc_eq_sub (f : TF082.X → ℝ) (z : TF082.X) :
    (∫ x : TF082.X, (f (x + z) - f x) ^ 2) = ∫ x : TF082.X, |f (x - z) - f x| ^ 2 := by
  rw [← integral_sub_right_eq_self (fun x : TF082.X => (f (x + z) - f x) ^ 2) z]
  congr 1
  funext x
  rw [sub_add_cancel, sq_abs]
  ring

private lemma corr_eq_sub (f : TF082.X → ℝ) (z : TF082.X) :
    (∫ x : TF082.X, f x * f (x + z)) = ∫ x : TF082.X, f x * f (x - z) := by
  rw [← integral_sub_right_eq_self (fun x : TF082.X => f x * f (x + z)) z]
  congr 1
  funext x
  rw [sub_add_cancel, mul_comm]

private lemma H_eq_H042 (f : TF082.X → ℝ) : TF082.H f = Tf042Selection.Selection033.H f := by
  unfold TF082.H Tf042Selection.Selection033.H
  refine lintegral_congr fun z => ?_
  simp only [inc_eq_sub f z]
  norm_num

private lemma fr_eq_farPart (f : TF082.X → ℝ) :
    (∫ z : TF082.X, TF082.fr 1 f z) = Tf042Selection.Selection033.farPart f := by
  unfold TF082.fr TF082.kernel TF082.corr Tf042Selection.Selection033.farPart
  congr 1
  funext z
  simp only [corr_eq_sub f z]
  norm_num

private lemma J_eq_literalJ (κ : ℝ) (f : TF082.X → ℝ) :
    TF082.J κ f = Tf042Selection.Selection033.literalJ κ f := by
  unfold TF082.J Tf042Selection.Selection033.literalJ
  rw [A_eq_massL2, H_eq_H042, fr_eq_farPart, sigma_eq_sigma3]
  rfl

private lemma finiteNear_of_H {f : TF082.X → ℝ} (hf : MemLp f 2 volume) (hH : TF082.H f ≠ ⊤) :
    TfcTf000.CriticalProfile.FiniteNearForm f := by
  rw [H_eq_H042] at hH
  exact (Tf042Selection.Selection033.H_iff (by decide : 1 ≤ 3) hf).mp hH

private lemma J_eq_criticalForm {f : TF082.X → ℝ}
    (hf : TfcTf000.CriticalProfile.FiniteNearForm f) :
    TF082.J kappa3 f = TfcTf000.AlphaZero.criticalForm f := by
  have hN : 1 ≤ (3 : ℕ) := by decide
  have hs : Tf042Selection.Selection033.sigma 3 = TfcTf000.AlphaZero.sphereCoefficient 3 :=
    (TfcTf000.AlphaZero.sphereCoefficient_eq_dimension_ballVolume hN).symm
  have hk : kappa3 = TfcTf000.AlphaZero.firstCoefficient 3 := by
    rw [kappa3_eq_offset, Dot042.offset_eq hN]
  rw [J_eq_literalJ, Tf042Selection.Selection033.literalJ, TfcTf000.AlphaZero.criticalForm,
    Tf042Selection.Selection033.H_toReal hN hf, Tf042Selection.Selection033.farPart_eq hN, hs, hk]
  rfl

private lemma ae_congr_H_fr {f g : TF082.X → ℝ} (hfg : f =ᵐ[volume] g) :
    TF082.H f = TF082.H g ∧ TF082.fr 1 f = TF082.fr 1 g ∧ TF082.A f = TF082.A g := by
  have hinc (z : TF082.X) :
      (∫ x : TF082.X, (f (x + z) - f x) ^ 2) = ∫ x : TF082.X, (g (x + z) - g x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hfg, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hfg]
      with x hx hxz
    rw [hx, hxz]
  have hcorr (z : TF082.X) : TF082.corr f z = TF082.corr g z := by
    unfold TF082.corr
    refine integral_congr_ae ?_
    filter_upwards [hfg, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hfg]
      with x hx hxz
    rw [hx, hxz]
  refine ⟨?_, ?_, ?_⟩
  · unfold TF082.H
    refine lintegral_congr fun z => ?_
    simp only [hinc z]
  · funext z
    unfold TF082.fr
    rw [hcorr z]
  · unfold TF082.A
    refine integral_congr_ae ?_
    filter_upwards [hfg] with x hx
    rw [hx]

private lemma ae_congr_valid_J {f g : TF082.X → ℝ} (hfg : f =ᵐ[volume] g) (hg : TF082.valid g) :
    TF082.valid f ∧ TF082.J kappa3 f = TF082.J kappa3 g := by
  obtain ⟨hH, hfr, hA⟩ := ae_congr_H_fr hfg
  have hJ : TF082.J kappa3 f = TF082.J kappa3 g := by
    unfold TF082.J
    rw [hA, hH, hfr]
  refine ⟨⟨hg.1.congr hfg.symm, ?_, hH.symm ▸ hg.2.2.1, ?_, hA.trans hg.2.2.2.2.1, ?_, ?_⟩, hJ⟩
  · filter_upwards [hfg, hg.2.1] with x hx hnn
    rwa [hx]
  · exact hg.2.2.2.1.congr (hfg.symm.mono fun x hx => by simp only [hx])
  · unfold TF082.Ent
    exact (integral_congr_ae (hfg.mono fun x hx => by rw [hx])).trans hg.2.2.2.2.2.1
  · exact hg.2.2.2.2.2.2.congr (hfg.symm.mono fun x hx => by simp only [hx])

/-! ### Section 2: Bubble admissibility and critical value -/

private lemma bubble_decreasing : TF082.decreasing (Dot042.bubble 3) := by
  let a : ℝ := Dot042.scale 3
  let c : ℝ := a ^ ((3 : ℝ) / 2) * Dot042.area 3 ^ (-(1 : ℝ) / 2)
  let g : ℝ → ℝ := fun r => c * (2 / (1 + (a * r) ^ 2)) ^ ((3 : ℝ) / 2)
  have ha : 0 < a := Real.exp_pos _
  have hc : 0 < c := by
    have := Dot042.area_pos 3
    unfold c
    positivity
  refine ⟨g, ?_, ?_⟩
  · intro r hr s hs hrs
    have hr0 : 0 < r := hr
    have hs0 : 0 < s := hs
    dsimp only [g]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    refine div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) ?_
    have h1 : a * r ≤ a * s := mul_le_mul_of_nonneg_left hrs ha.le
    have h2 : (a * r) ^ 2 ≤ (a * s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  · refine Eventually.of_forall fun x => ?_
    unfold Dot042.bubble Dot042.base
    dsimp only [g, c, a]
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    norm_num
    ring

private lemma mom_le_rpow {a : ℝ} (ha : 0 < a) :
    TF082.mom a ≤ 16 * (a ^ ((3 : ℝ) / 2) + a ^ ((5 : ℝ) / 2)) := by
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  have habs : |Real.log a| ≤ 4 * (a ^ (-(1 : ℝ) / 4) + a ^ ((1 : ℝ) / 4)) := by
    rcases le_total 1 a with h | h
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have hl := Real.log_le_rpow_div ha.le hquarter
      have hpos : 0 ≤ a ^ (-(1 : ℝ) / 4) := Real.rpow_nonneg ha.le _
      linarith
    · rw [abs_of_nonpos (Real.log_nonpos ha.le h), ← Real.log_inv]
      have hl := Real.log_le_rpow_div (inv_nonneg.mpr ha.le) hquarter
      rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at hl
      have hpos : 0 ≤ a ^ ((1 : ℝ) / 4) := Real.rpow_nonneg ha.le _
      have heq : -(1 / 4 : ℝ) = -(1 : ℝ) / 4 := by ring
      rw [heq] at hl
      linarith
  have hlog : (Real.log a) ^ 2 ≤ 16 * (a ^ (-(1 : ℝ) / 2) + a ^ ((1 : ℝ) / 2)) := by
    rcases le_total 1 a with h | h
    · have hl : Real.log a ≤ 4 * a ^ ((1 : ℝ) / 4) := by
        have := Real.log_le_rpow_div ha.le hquarter
        linarith
      have hsq : (Real.log a) ^ 2 ≤ (4 * a ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg h) hl 2
      rw [mul_pow, ← Real.rpow_mul_natCast ha.le] at hsq
      norm_num at hsq
      have hpos : 0 ≤ a ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg ha.le _
      linarith
    · have hl : -Real.log a ≤ 4 * a ^ (-(1 : ℝ) / 4) := by
        have := Real.log_le_rpow_div (inv_nonneg.mpr ha.le) hquarter
        rw [Real.log_inv, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at this
        have heq : -(1 / 4 : ℝ) = -(1 : ℝ) / 4 := by ring
        rw [heq] at this
        linarith
      have hsq : (-Real.log a) ^ 2 ≤ (4 * a ^ (-(1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos ha.le h)) hl 2
      rw [neg_sq, mul_pow, ← Real.rpow_mul_natCast ha.le] at hsq
      norm_num at hsq
      have hpos : 0 ≤ a ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ha.le _
      linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg a)
  rw [TF082.mom, mul_pow]
  refine hmul.trans_eq ?_
  have h1 : a ^ 2 * a ^ (-(1 : ℝ) / 2) = a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    norm_num
  have h2 : a ^ 2 * a ^ ((1 : ℝ) / 2) = a ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    norm_num
  linarith [h1, h2]

private lemma bubble_mom_int :
    Integrable (fun x : TF082.X => TF082.mom (Dot042.bubble 3 x)) volume := by
  have h3 : Integrable (fun x : TF082.X => Dot042.bubble 3 x ^ ((3 : ℝ) / 2)) volume :=
    Dot042.bubble_power 3 (by decide) (by norm_num : (1 : ℝ) < 3 / 2)
  have h5 : Integrable (fun x : TF082.X => Dot042.bubble 3 x ^ ((5 : ℝ) / 2)) volume :=
    Dot042.bubble_power 3 (by decide) (by norm_num : (1 : ℝ) < 5 / 2)
  have hmeas : AEStronglyMeasurable (fun x : TF082.X => TF082.mom (Dot042.bubble 3 x)) volume :=
    (((Dot042.bubble_meas 3).mul (Dot042.bubble_meas 3).log).pow_const 2).aestronglyMeasurable
  refine ((h3.add h5).const_mul 16).mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ TF082.mom (Dot042.bubble 3 x) from sq_nonneg _)]
  exact mom_le_rpow (Dot042.bubble_pos 3 x)

private lemma bubble_valid : TF082.valid (Dot042.bubble 3) := by
  have hN : 1 ≤ (3 : ℕ) := by decide
  have hl2 : MemLp (Dot042.bubble 3) 2 volume := Dot042.bubble_l2 3 hN
  have hnn : ∀ᵐ x ∂volume, 0 ≤ Dot042.bubble 3 x :=
    Eventually.of_forall fun x => (Dot042.bubble_pos 3 x).le
  have hH : TF082.H (Dot042.bubble 3) ≠ ⊤ := by
    rw [H_eq_H042]
    exact (Tf042Selection.Selection033.H_iff hN hl2).mpr (Dot042.bubble_near 3 hN)
  have hA : TF082.A (Dot042.bubble 3) = 1 := Dot042.bubble_mass 3 hN
  have hE : TF082.Ent (Dot042.bubble 3) = 0 := Dot042.bubble_entropy 3 hN
  have hent_int : Integrable (fun x : TF082.X => TF082.ent (Dot042.bubble 3 x)) volume :=
    Dot042.bubble_log_int hN
  have hW : Integrable (fun x : TF082.X => TF082.W x * Dot042.bubble 3 x ^ 2) volume :=
    TF082.weight_bound bubble_decreasing hl2 hnn hA hent_int
  exact ⟨(Dot042.bubble_meas 3).aemeasurable, hnn, hH, hW, hA, hE, bubble_mom_int⟩

private lemma bubble_J_eq : TF082.J kappa3 (Dot042.bubble 3) = Dot042.threshold 3 := by
  rw [J_eq_literalJ, kappa3_eq_offset]
  exact Dot042.bubble_value (N := 3) (by decide)

/-! ### Section 3: Moment derivative and sharp logarithmic HLS inequality -/

private lemma bounded_compact_memLp {u : TF082.X → ℝ} {B R : ℝ}
    (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0) (q : ℝ≥0∞) :
    MemLp u q volume := by
  have heq : (closedBall (0 : TF082.X) R).indicator u = u := by
    funext x
    by_cases hx : x ∈ closedBall (0 : TF082.X) R
    · exact indicator_of_mem hx u
    · rw [indicator_of_notMem hx]
      exact (hsupp x (not_le.mp (fun h => hx (mem_closedBall_zero_iff.mpr h)))).symm
  rw [← heq]
  apply (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : TF082.X) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine MemLp.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hb x).1]
  exact (hb x).2

private lemma bounded_compact_rpow_int {u : TF082.X → ℝ} {B R s : ℝ}
    (hs0 : 0 < s) (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0) :
    Integrable (fun x : TF082.X => u x ^ s) volume := by
  have hB0 : 0 ≤ B := (hb 0).1.trans (hb 0).2
  have hind : Integrable ((closedBall (0 : TF082.X) R).indicator (fun _ => B ^ s)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hind.mono' (hm.pow_const s).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb x).1 s)]
  by_cases hx : x ∈ closedBall (0 : TF082.X) R
  · rw [indicator_of_mem hx]
    exact Real.rpow_le_rpow (hb x).1 (hb x).2 hs0.le
  · rw [indicator_of_notMem hx,
      hsupp x (not_le.mp (fun h => hx (mem_closedBall_zero_iff.mpr h))),
      Real.zero_rpow hs0.ne']

private lemma bounded_compact_rpow_pos {u : TF082.X → ℝ} {B R s : ℝ}
    (hs0 : 0 < s) (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0) (hA : 0 < TF082.A u) :
    0 < ∫ x : TF082.X, u x ^ s := by
  have hi := bounded_compact_rpow_int hs0 hm hb hsupp
  refine lt_of_le_of_ne (integral_nonneg fun x => Real.rpow_nonneg (hb x).1 s) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hb x).1 s) hi).mp hz.symm
  have hsq : (fun x : TF082.X => u x ^ 2) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hzero] with x hx
    have hu0 : u x = 0 := (Real.rpow_eq_zero (hb x).1 hs0.ne').mp hx
    simp [hu0]
  unfold TF082.A at hA
  rw [integral_congr_ae hsq, integral_zero] at hA
  exact lt_irrefl _ hA

private lemma bounded_compact_raw {u : TF082.X → ℝ} {B R p : ℝ}
    (hp : 1 < p) (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0) (hH : TF082.H u ≠ ⊤) (hA : 0 < TF082.A u) :
    Tf042Selection.Selection033.Raw p u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 < 2 / p := by positivity
  have hl2 : MemLp u 2 volume := bounded_compact_memLp hm hb hsupp 2
  have hpos : 0 < TfcTf000.localLq (2 / p) u := by
    have heq : TfcTf000.localLq (2 / p) u = ∫ x : TF082.X, u x ^ (2 / p) := by
      unfold TfcTf000.localLq TfcTf000.absPow TfcTf000.lebesgue
      congr 1
      funext x
      rw [abs_of_nonneg (hb x).1]
    rw [heq]
    exact bounded_compact_rpow_pos hm0 hm hb hsupp hA
  refine ⟨Eventually.of_forall fun x => (hb x).1, bounded_compact_memLp hm hb hsupp _,
    hl2, hpos, ?_, finiteNear_of_H hl2 hH⟩
  rw [← A_eq_massL2]
  exact hA

private lemma rpow_hasDerivAt_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => a ^ t) (a ^ s * Real.log a) s := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hev : (fun t : ℝ => (0 : ℝ) ^ t) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact Real.zero_rpow ht.ne'
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s (0 : ℝ)
    simpa only [Real.zero_rpow hs.ne', zero_mul] using hd.congr_of_eventuallyEq hev
  · simpa only [mul_one, one_mul, id_eq, mul_comm] using HasDerivAt.const_rpow hpos (hasDerivAt_id s)

private lemma bounded_compact_moment_hasDerivAt {u : TF082.X → ℝ} {B R : ℝ}
    (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0) :
    HasDerivAt (fun s : ℝ => ∫ x : TF082.X, u x ^ s) (TF082.Ent u) 2 := by
  let F : ℝ → TF082.X → ℝ := fun s x => u x ^ s
  let F' : ℝ → TF082.X → ℝ := fun s x => u x ^ s * Real.log (u x)
  have hB0 : 0 ≤ B := (hb 0).1.trans (hb 0).2
  let M0 : ℝ := 4 * (B ^ ((3 : ℝ) / 2) + B ^ ((5 : ℝ) / 2))
  let bound : TF082.X → ℝ := (closedBall (0 : TF082.X) R).indicator (fun _ => M0)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hIoo : Ioo (7 / 4 : ℝ) (9 / 4) ∈ 𝓝 (2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hEnt : (∫ x : TF082.X, F' 2 x) = TF082.Ent u := by
    unfold F' TF082.Ent
    congr 1
    funext x
    rw [Real.rpow_two]
  rw [← hEnt]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hIoo ?_ ?_ ?_ ?_
    hbound_int ?_).2
  · exact Eventually.of_forall fun s => (hm.pow_const s).aestronglyMeasurable
  · exact bounded_compact_rpow_int (by norm_num : (0 : ℝ) < 2) hm hb hsupp
  · exact ((hm.pow_const (2 : ℝ)).mul hm.log).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    have hsIcc : s ∈ Icc (7 / 4 : ℝ) (9 / 4) := ⟨hs.1.le, hs.2.le⟩
    have hspos : 0 < s := by linarith [hs.1]
    by_cases hx : x ∈ closedBall (0 : TF082.X) R
    · rw [show bound x = M0 from indicator_of_mem hx _]
      rcases (hb x).1.eq_or_lt with hu0 | hupos
      · simp only [F', ← hu0, Real.zero_rpow hspos.ne', zero_mul, norm_zero]
        unfold M0
        positivity
      · refine (Dot042.log_cap hupos hsIcc).trans ?_
        unfold M0
        have h1 : u x ^ ((3 : ℝ) / 2) ≤ B ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (hb x).1 (hb x).2 (by positivity)
        have h2 : u x ^ ((5 : ℝ) / 2) ≤ B ^ ((5 : ℝ) / 2) :=
          Real.rpow_le_rpow (hb x).1 (hb x).2 (by positivity)
        linarith
    · have hu0 : u x = 0 := hsupp x (not_le.mp (fun h => hx (mem_closedBall_zero_iff.mpr h)))
      simp only [F', bound, indicator_of_notMem hx, hu0, Real.zero_rpow hspos.ne', zero_mul,
        norm_zero, le_rfl]
  · refine Eventually.of_forall fun x s hs => ?_
    exact rpow_hasDerivAt_nonneg (hb x).1 (by linarith [hs.1])

private lemma log_hls_smooth {h : TF082.X → ℝ} (hh : TF082.valid h)
    (hcont : Continuous h) (hsupp : HasCompactSupport h) (hnn : ∀ x, 0 ≤ h x) :
    TF082.J kappa3 h ≤ Dot042.threshold 3 := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  let B : ℝ := max 0 C
  have hb : ∀ x, 0 ≤ h x ∧ h x ≤ B := fun x =>
    ⟨hnn x, (le_abs_self (h x)).trans
      ((show |h x| ≤ C by simpa only [Real.norm_eq_abs] using hC x).trans (le_max_right 0 C))⟩
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : TF082.X)
  have hvan : ∀ x, R < ‖x‖ → h x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport h := subset_closure (show x ∈ Function.support h from hne)
    exact hx.not_ge (mem_closedBall_zero_iff.mp (hR hmem))
  have hA : TF082.A h = 1 := hh.2.2.2.2.1
  have hE : TF082.Ent h = 0 := hh.2.2.2.2.2.1
  let I : ℝ → ℝ := fun m => ∫ x : TF082.X, h x ^ m
  have hI2 : I 2 = 1 := by
    dsimp only [I]
    simp_rw [Real.rpow_two]
    exact hA
  have hIderiv : HasDerivAt I 0 2 := by
    rw [← hE]
    exact bounded_compact_moment_hasDerivAt hcont.measurable hb hvan
  have hlog_deriv : HasDerivAt (fun m => Real.log (I m)) 0 2 := by
    simpa only [zero_div] using hIderiv.log (by rw [hI2]; norm_num)
  have hslope : Tendsto (fun m => Real.log (I m) / (m - 2)) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    have h1 := hlog_deriv.tendsto_slope
    have h2 := h1.mono_left (nhdsLT_le_nhdsNE (2 : ℝ))
    refine h2.congr fun m => ?_
    simp only [slope_def_field, hI2, Real.log_one, sub_zero]
  have hlim : Tendsto (fun m => TF082.J kappa3 h + (2 / 3 : ℝ) * (Real.log (I m) / (m - 2)))
      (𝓝[<] (2 : ℝ)) (𝓝 (TF082.J kappa3 h)) := by
    simpa only [mul_zero, add_zero] using (hslope.const_mul (2 / 3 : ℝ)).const_add (TF082.J kappa3 h)
  have hgt1 : ∀ᶠ m in 𝓝[<] (2 : ℝ), (1 : ℝ) < m :=
    (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, hgt1] with m hm2 hm1
  have hm0 : 0 < m := zero_lt_one.trans hm1
  let p : ℝ := 2 / m
  have hp : 1 < p := (one_lt_div hm0).mpr hm2
  have h2p : 2 / p = m := by dsimp only [p]; field_simp
  have hraw : Tf042Selection.Selection033.Raw p h :=
    bounded_compact_raw hp hcont.measurable hb hvan hh.2.2.1 (hA.symm ▸ zero_lt_one)
  obtain ⟨hdc, hfn, hval⟩ := hraw.gauge (by decide : 1 ≤ 3) hp
  have hup := Dot042.critical_upper (by decide : 1 ≤ 3) hp hdc hfn
  rw [hval] at hup
  have hmass : TfcTf000.massL2 h = 1 := (A_eq_massL2 h).symm.trans hA
  have hloc : TfcTf000.localLq (2 / p) h = I m := by
    rw [h2p]
    unfold TfcTf000.localLq TfcTf000.absPow TfcTf000.lebesgue I
    congr 1
    funext x
    rw [abs_of_nonneg (hnn x)]
  have hcrit : TfcTf000.AlphaZero.criticalForm h = TF082.J kappa3 h :=
    (J_eq_criticalForm hraw.near).symm
  rw [hmass, hloc, hcrit, div_one, Real.log_one, zero_sub] at hup
  norm_num at hup
  have halg : -(p * Real.log (I m)) / ((3 : ℝ) * (p - 1)) =
      (2 / 3 : ℝ) * (Real.log (I m) / (m - 2)) := by
    have hne : m - 2 ≠ 0 := (sub_neg.mpr hm2).ne
    have h2m : 2 - m ≠ 0 := (sub_pos.mpr hm2).ne'
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    dsimp only [p] at hp1 ⊢
    field_simp [hm0.ne', hne, h2m]
    ring
  rw [halg] at hup
  exact hup

private lemma log_hls_valid {f : TF082.X → ℝ} (hf : TF082.valid f) :
    TF082.J kappa3 f ≤ Dot042.threshold 3 := by
  by_contra! hlt
  have hlt' : Dot042.threshold 3 < TF082.J kappa3 f - 0 * TF082.M f / 2 := by
    simpa only [zero_mul, zero_div, sub_zero] using hlt
  obtain ⟨h, hh, hd, hsupp, hnn, hJ⟩ := TF082.Approx.approximate hf hlt'
  simp only [zero_mul, zero_div, sub_zero] at hJ
  exact hJ.not_ge (log_hls_smooth hh (hd 0).continuous hsupp hnn)

theorem log_hls_general {u : TF082.X → ℝ}
    (hu : TF086transfer.Espace u)
    (hnn : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hA : TF082.A u = 1)
    (hM : Integrable (fun x => TF082.mom (u x)) volume) :
    TF082.J kappa3 u + (2 / 3) * TF082.Ent u ≤ Dot042.threshold 3 := by
  obtain ⟨g, hg, hval⟩ := TF082.normalize_value kappa3 0 hu hnn hM (by linarith)
  have heq : TF082.J kappa3 g = TF082.J kappa3 u + (2 / 3) * TF082.Ent u := by
    simp only [hA, div_one, Real.log_one, zero_sub, zero_mul, zero_div, sub_zero] at hval
    linarith
  rw [← heq]
  exact log_hls_valid hg

/-! ### Section 4: Identifying any valid decreasing maximizer as Dot042.bubble 3 -/

private lemma rieszDensityEnergy_const_mul (α c : ℝ) (u : TF082.X → ℝ) :
    TfcTf000.CriticalProfile.rieszDensityEnergy 3 α (fun x => c * u x) =
      c ^ 2 * TfcTf000.CriticalProfile.rieszDensityEnergy 3 α u := by
  unfold TfcTf000.CriticalProfile.rieszDensityEnergy TfcTf000.AlphaZero.pairEnergy
  rw [← integral_const_mul]
  congr 1
  funext z
  unfold TfcTf000.AlphaZero.pairIntegrand
  ring

private lemma index3_hasDerivAt : HasDerivAt (Dot042.index 3) (-(2 / 3 : ℝ)) 0 := by
  have hden : HasDerivAt (fun α : ℝ => (3 : ℝ) + α) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add (3 : ℝ)
  have hq := (hasDerivAt_const (0 : ℝ) (2 * (3 : ℝ))).div hden (by norm_num)
  convert hq using 1
  · funext α
    unfold Dot042.index
    norm_num
  · norm_num

private lemma rescaled_deficit_tendsto {u : TF082.X → ℝ} {B R : ℝ}
    (hm : Measurable u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B)
    (hsupp : ∀ x, R < ‖x‖ → u x = 0)
    (hH : TF082.H u ≠ ⊤) (hA : 0 < TF082.A u) :
    let I : ℝ → ℝ := fun α => ∫ x : TF082.X, u x ^ Dot042.index 3 α
    let c : ℝ → ℝ := fun α => (I α) ^ (-(Dot042.index 3 α)⁻¹)
    Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 (TF082.A u)) ∧
    Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 ((TF082.A u) ^ (-(1 / 2 : ℝ)))) ∧
    Tendsto (fun α : ℝ =>
        (Dot042.sharpExt 3 α -
          TfcTf000.CriticalProfile.rieszDensityEnergy 3 α (fun x => c α * u x)) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 (Dot042.threshold 3 - TF082.Approx.value kappa3 0 u)) := by
  intro I c
  have hM : HasDerivAt (fun s : ℝ => ∫ x : TF082.X, u x ^ s) (TF082.Ent u) 2 :=
    bounded_compact_moment_hasDerivAt hm hb hsupp
  have hr0 : Dot042.index 3 0 = 2 := by unfold Dot042.index; norm_num
  have hI0 : I 0 = TF082.A u := by
    dsimp only [I]
    rw [hr0]
    unfold TF082.A
    congr 1
    funext x
    exact Real.rpow_two (u x)
  have hId : HasDerivAt I (TF082.Ent u * (-(2 / 3 : ℝ))) 0 := by
    have hcomp := (hr0 ▸ hM).comp 0 index3_hasDerivAt
    exact hcomp
  have hIcont : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 (TF082.A u)) := by
    rw [← hI0]
    exact hId.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hrcont : Tendsto (Dot042.index 3) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    rw [← hr0]
    exact index3_hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc_lim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 ((TF082.A u) ^ (-(1 / 2 : ℝ)))) := by
    have hexp : Tendsto (fun α : ℝ => -(Dot042.index 3 α)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
      simpa only [one_div] using (hrcont.inv₀ (by norm_num : (2 : ℝ) ≠ 0)).neg
    exact hIcont.rpow hexp (Or.inl hA.ne')
  let e : ℝ → ℝ := fun α => -(1 + α / 3)
  let s : ℝ → ℝ := fun α => (I α) ^ (e α)
  have he : HasDerivAt e (-(1 / 3 : ℝ)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).div_const (3 : ℝ)).const_add 1).neg
  have hs0 : s 0 = (TF082.A u)⁻¹ := by
    dsimp only [s, e]
    rw [hI0, zero_div, add_zero, Real.rpow_neg_one]
  have hsderiv : HasDerivAt s
      ((TF082.A u)⁻¹ * (-(Real.log (TF082.A u) - 2 * TF082.Ent u / TF082.A u) / 3)) 0 := by
    have hpow := hId.rpow he (hI0.symm ▸ hA)
    convert hpow using 1
    rw [hI0]
    dsimp only [e]
    rw [zero_div, add_zero, Real.rpow_neg_one,
      show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hA.le, Real.rpow_two]
    have hA' : TF082.A u ≠ 0 := hA.ne'
    field_simp [hA']
    ring
  have hscont : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 (TF082.A u)⁻¹) := by
    rw [← hs0]
    exact hsderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsslope : Tendsto (fun α : ℝ => (s α - (TF082.A u)⁻¹) / α)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((TF082.A u)⁻¹ * (-(Real.log (TF082.A u) - 2 * TF082.Ent u / TF082.A u) / 3))) := by
    have h1 := hsderiv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine h1.congr fun α => ?_
    simp only [zero_add, hs0, smul_eq_mul, div_eq_inv_mul]
  have hraw : Tf042Selection.Selection033.Raw (3 / 2) u :=
    bounded_compact_raw (by norm_num : (1 : ℝ) < 3 / 2) hm hb hsupp hH hA
  have hpair := hraw.pair_limit (by decide : 1 ≤ 3) (by norm_num : (1 : ℝ) < 3 / 2)
  rw [← A_eq_massL2, ← J_eq_criticalForm hraw.near] at hpair
  have hsharp : Tendsto (fun α : ℝ => (Dot042.sharpExt 3 α - 1) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 (Dot042.threshold 3)) := by
    have h1 := (Dot042.sharp_deriv (N := 3) (by decide)).tendsto_slope_zero.mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
    have h0 : Dot042.sharpExt 3 0 = 1 := by
      simp [Dot042.sharpExt, Dot042.factor_zero (N := 3) (by decide)]
    refine h1.congr fun α => ?_
    simp only [zero_add, h0, smul_eq_mul, div_eq_inv_mul]
  have hprod : Tendsto (fun α : ℝ =>
      s α * ((TfcTf000.CriticalProfile.rieszDensityEnergy 3 α u - TF082.A u) / α) +
        TF082.A u * ((s α - (TF082.A u)⁻¹) / α))
      (𝓝[>] (0 : ℝ)) (𝓝 (TF082.Approx.value kappa3 0 u)) := by
    have hlim := (hscont.mul hpair).add (hsslope.const_mul (TF082.A u))
    convert hlim using 2
    unfold TF082.Approx.value TF082.Approx.score
    have hA' : TF082.A u ≠ 0 := hA.ne'
    field_simp [hA']
    ring
  refine ⟨hIcont, hc_lim, ?_⟩
  have hsub := hsharp.sub hprod
  refine hsub.congr' ?_
  have hIpos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < I α := hIcont.eventually_const_lt hA
  filter_upwards [self_mem_nhdsWithin, hIpos] with α hα hIα
  have hα0 : 0 < α := hα
  have hcsq : c α ^ 2 = s α := by
    dsimp only [c, s, e]
    rw [← Real.rpow_mul_natCast hIα.le]
    congr 1
    unfold Dot042.index
    have h3α : (0 : ℝ) < (3 : ℝ) + α := by positivity
    field_simp [h3α.ne']
    ring
  rw [rieszDensityEnergy_const_mul, hcsq]
  have hA' : TF082.A u ≠ 0 := hA.ne'
  field_simp [hα0.ne', hA']
  ring

private lemma cut_step_gain {u : TF082.X → ℝ} {B R ε : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hm : Measurable u)
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ B) (hsupp : ∀ x, R < ‖x‖ → u x = 0)
    (hH : TF082.H u ≠ ⊤) (hA : 0 < TF082.A u) :
    ∃ α c : ℝ, 0 < α ∧ α < ε ∧ 0 < c ∧
      |c - (TF082.A u) ^ (-(1 / 2 : ℝ))| < ε ∧
      ∀ (c0 : Dot042.Space 3) (r : ℝ), 0 < r →
        Dot042.SmallGain (Dot042.outside c0 r) (Dot042.gain α c0 r (fun x => c * u x))
          (Dot042.threshold 3 - TF082.Approx.value kappa3 0 u + ε) := by
  let I : ℝ → ℝ := fun α => ∫ x : TF082.X, u x ^ Dot042.index 3 α
  let c : ℝ → ℝ := fun α => (I α) ^ (-(Dot042.index 3 α)⁻¹)
  obtain ⟨hIcont, hc_lim, hdef⟩ := rescaled_deficit_tendsto hm hb hsupp hH hA
  have h1 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α := self_mem_nhdsWithin
  have h2 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < ε :=
    (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < min 2 (3 : ℝ) :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < min 2 (3 : ℝ))).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      α < TfcTf000.AlphaZero.alphaZeroWindow 3 (3 / 2) :=
    (gt_mem_nhds (TfcTf000.AlphaZero.alphaZeroWindow_pos (by decide : 1 ≤ 3)
      (by norm_num : (1 : ℝ) < 3 / 2))).filter_mono nhdsWithin_le_nhds
  have h5 : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < I α := hIcont.eventually_const_lt hA
  have h6 : ∀ᶠ α in 𝓝[>] (0 : ℝ), |c α - (TF082.A u) ^ (-(1 / 2 : ℝ))| < ε := by
    have hdist := Metric.tendsto_nhds.mp hc_lim ε hε
    exact hdist.mono fun α hα => by simpa only [Real.dist_eq] using hα
  have h7 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (Dot042.sharpExt 3 α -
        TfcTf000.CriticalProfile.rieszDensityEnergy 3 α (fun x => c α * u x)) / α <
        Dot042.threshold 3 - TF082.Approx.value kappa3 0 u + ε :=
    hdef.eventually_lt_const (lt_add_of_pos_right _ hε)
  obtain ⟨α, hα0, hαε, hαmin, hαwin, hIα, hcε, hdefα⟩ :=
    (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))).exists
  have hcpos : 0 < c α := Real.rpow_pos_of_pos hIα _
  have hidx_pos : 0 < Dot042.index 3 α := by unfold Dot042.index; positivity
  have hpar := TfcTf000.AlphaZero.zeroParameters_isAdmissible
    (by decide : 1 ≤ 3) (by norm_num : (1 : ℝ) < 3 / 2) le_rfl hα0 hαwin.le
  have hInt_u : Integrable (fun x : TF082.X => u x ^ Dot042.index 3 α) volume :=
    bounded_compact_rpow_int hidx_pos hm hb hsupp
  have hpow_eq : (fun x : TF082.X => (c α * u x) ^ Dot042.index 3 α) =
      fun x => (I α)⁻¹ * u x ^ Dot042.index 3 α := by
    funext x
    rw [Real.mul_rpow hcpos.le (hb x).1]
    dsimp only [c]
    rw [← Real.rpow_mul hIα.le, neg_mul, inv_mul_cancel₀ hidx_pos.ne', Real.rpow_neg_one]
  have hInt_F : Integrable (fun x : TF082.X => (c α * u x) ^ Dot042.index 3 α) volume := by
    rw [hpow_eq]
    exact hInt_u.const_mul _
  have hMass_F : (∫ x : TF082.X, (c α * u x) ^ Dot042.index 3 α) = 1 := by
    rw [hpow_eq, integral_const_mul]
    exact inv_mul_cancel₀ hIα.ne'
  refine ⟨α, c α, hα0, hαε, hcpos, hcε, ?_⟩
  intro c0 r hr
  have hgb := Dot042.gain_bound (N := 3) (by decide : 1 ≤ 3) hα0 hαmin hpar hr c0
    (measurable_const.mul hm) (mul_pos hcpos hB)
    (fun x => ⟨mul_nonneg hcpos.le (hb x).1, mul_le_mul_of_nonneg_left (hb x).2 hcpos.le⟩)
    hInt_F (hMass_F.symm ▸ zero_lt_one) hMass_F.le
  exact ⟨hgb.1, hgb.2.1, hgb.2.2.trans hdefα.le⟩

private lemma cut_value_tendsto {g : TF082.X → ℝ} (hg : TF082.valid g) :
    Tendsto (fun n : ℕ => TF082.Approx.value kappa3 0 (TF082.Approx.cut g n))
      atTop (𝓝 (TF082.J kappa3 g)) := by
  have hA := TF082.Approx.cut_A hg
  have hE := TF082.Approx.cut_Ent hg
  have hH := TF082.Approx.cut_H hg
  have hfar := TF082.Approx.cut_far hg
  rw [hg.2.2.2.2.1] at hA
  rw [hg.2.2.2.2.2.1] at hE
  have hJ : Tendsto (fun n : ℕ => TF082.J kappa3 (TF082.Approx.cut g n))
      atTop (𝓝 (TF082.J kappa3 g)) := by
    have he := ((TF086transfer.adm_iff g).mpr hg).1
    have hfr : Tendsto (fun n : ℕ => ∫ z, TF082.fr 1 (TF082.Approx.cut g n) z)
        atTop (𝓝 (∫ z, TF082.fr 1 g z)) := by
      rw [← TF086transfer.far_eq he]
      exact hfar.congr fun n => TF086transfer.far_eq (TF082.Approx.cut_space hg n)
    unfold TF082.J
    rw [hg.2.2.2.2.1]
    exact ((hA.const_mul kappa3).sub (hH.div_const (2 * TF082.σ))).add (hfr.div_const TF082.σ)
  unfold TF082.Approx.value TF082.Approx.score
  have hlim := (hJ.div hA one_ne_zero).sub
    (((hA.log one_ne_zero).sub ((hE.const_mul 2).div hA one_ne_zero)).div_const 3)
  simp only [div_one, Real.log_one, mul_zero, zero_div, sub_zero, zero_mul] at hlim ⊢
  exact hlim

private lemma maximizer_exterior_order {g G : TF082.X → ℝ} (hg : TF082.valid g)
    (hJ : TF082.J kappa3 g = Dot042.threshold 3) (hG : g =ᵐ[volume] G) :
    Dot042.ExteriorOrder G := by
  let g1 : TF082.X → ℝ := fun x => max (hg.1.mk g x) 0
  have hg1_meas : Measurable g1 := hg.1.measurable_mk.max measurable_const
  have hg1_nn : ∀ x, 0 ≤ g1 x := fun x => le_max_right _ _
  have hg1_ae : g1 =ᵐ[volume] g := by
    filter_upwards [hg.1.ae_eq_mk, hg.2.1] with x hmk hnn
    dsimp only [g1]
    rw [← hmk, max_eq_left hnn]
  obtain ⟨hg1_val, hg1_J⟩ := ae_congr_valid_J hg1_ae hg
  have hcutA : Tendsto (fun n : ℕ => TF082.A (TF082.Approx.cut g1 n)) atTop (𝓝 1) := by
    simpa only [hg1_val.2.2.2.2.1] using TF082.Approx.cut_A hg1_val
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hcutA.eventually_const_lt zero_lt_one)
  let u : ℕ → TF082.X → ℝ := fun i => TF082.Approx.cut g1 (i + N0)
  have hu_meas (i : ℕ) : Measurable (u i) := by
    unfold u TF082.Approx.cut TF082.Approx.θ TF082.Approx.crop
    exact (measurable_const.min (measurable_const.max (measurable_const.sub measurable_norm))).mul
      (measurable_const.min (measurable_const.max hg1_meas))
  have hu_H (i : ℕ) : TF082.H (u i) ≠ ⊤ :=
    (TF086transfer.H_iff (TF082.Approx.cut_space hg1_val (i + N0)).1).mp
      (TF082.Approx.cut_space hg1_val (i + N0)).2.1
  have hu_A (i : ℕ) : 0 < TF082.A (u i) := hN0 (i + N0) (Nat.le_add_left N0 i)
  let ε : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hε_pos (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep (i : ℕ) : ∃ α c : ℝ, 0 < α ∧ α < ε i ∧ 0 < c ∧
      |c - (TF082.A (u i)) ^ (-(1 / 2 : ℝ))| < ε i ∧
      ∀ (c0 : Dot042.Space 3) (r : ℝ), 0 < r →
        Dot042.SmallGain (Dot042.outside c0 r) (Dot042.gain α c0 r (fun x => c * u i x))
          (Dot042.threshold 3 - TF082.Approx.value kappa3 0 (u i) + ε i) := by
    refine cut_step_gain (B := ((i + N0 : ℕ) : ℝ) + 1) (R := ((i + N0 : ℕ) : ℝ))
      (by positivity) (hε_pos i) (hu_meas i) ?_ (TF082.Approx.cut_supp g1 (i + N0))
      (hu_H i) (hu_A i)
    intro x
    obtain ⟨h1, h2⟩ := TF082.Approx.cut_bounded g1 (i + N0) x
    exact ⟨h1, h2.trans (by linarith)⟩
  choose α c hα_pos hα_lt hc_pos hc_diff hgain using hstep
  have hα_tend : Tendsto α atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hα_pos⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
      (fun i => (hα_pos i).le) (fun i => (hα_lt i).le)
  have huA_tend : Tendsto (fun i => TF082.A (u i)) atTop (𝓝 1) :=
    hcutA.comp (tendsto_add_atTop_nat N0)
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have hpow : Tendsto (fun i => (TF082.A (u i)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using huA_tend.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)
    have hd : Tendsto (fun i => c i - (TF082.A (u i)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun i => (hc_diff i).le) hε_tend
    simpa only [sub_add_cancel, zero_add] using hd.add hpow
  let F : ℕ → TF082.X → ℝ := fun i x => c i * u i x
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
    filter_upwards [hg1_ae, hG] with x hx1 hxG
    have hev : ∀ᶠ i in atTop, u i x = g1 x :=
      (tendsto_add_atTop_nat N0).eventually (TF082.Approx.cut_eventually g1 (hg1_nn x))
    have hu_lim : Tendsto (fun i => u i x) atTop (𝓝 (g1 x)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    rw [← hxG, ← hx1]
    simpa only [one_mul] using hc_tend.mul hu_lim
  have hb_tend : Tendsto (fun i => Dot042.threshold 3 - TF082.Approx.value kappa3 0 (u i) + ε i)
      atTop (𝓝 0) := by
    have hval := (cut_value_tendsto hg1_val).comp (tendsto_add_atTop_nat N0)
    rw [hg1_J, hJ] at hval
    simpa only [Function.comp_def, u, sub_self, zero_add] using
      (hval.const_sub (Dot042.threshold 3)).add hε_tend
  intro c0 _ R hR
  have hz := Dot042.double_vanish (fun i => hgain i c0 R hR) hb_tend
  let μ := Dot042.outside c0 R
  let d : TF082.X → ℝ := fun x => G x - CriticalScale.kelvin (3 : ℝ) c0 R G x
  have hI := Dot042.inversion_ae (by decide : 1 ≤ 3) hR c0 hF_ae
  have hpair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ d x * d y := by
    filter_upwards [Dot042.outside_ae c0 R, hz, ae_restrict_of_ae hF_ae, ae_restrict_of_ae hI]
      with x hx hxz h1 h3
    filter_upwards [Dot042.outside_ae c0 R, hxz, ae_restrict_of_ae hF_ae, ae_restrict_of_ae hI,
      ae_restrict_of_ae (volume.ae_ne x)] with y hy hyz h2 h4 hyx
    exact Dot042.point_gain (by decide : 1 ≤ 3) hα_tend hR c0 x y hx hy hyx.symm h1 h2 h3 h4 hyz
  by_cases h : ∀ᵐ x ∂μ, 0 ≤ d x
  · exact Or.inl (h.mono fun _ hh => sub_nonneg.mp hh)
  · right
    by_contra hh
    apply h
    filter_upwards [hpair] with x hx
    by_contra! hxneg
    apply hh
    filter_upwards [hx] with y hy
    exact sub_nonpos.mp (le_of_not_gt fun hypos => (mul_neg_of_neg_of_pos hxneg hypos).not_ge hy)

private lemma maximizer_eq_bubble {g : TF082.X → ℝ} (hg : TF082.valid g)
    (hdec : TF082.decreasing g) (hJ : TF082.J kappa3 g = Dot042.threshold 3) :
    g =ᵐ[volume] Dot042.bubble 3 := by
  have hN : 1 ≤ (3 : ℕ) := by decide
  obtain ⟨u, hu, hgu⟩ := hdec
  let u' : ℝ → ℝ := fun r => max (u r) 0
  have hu'_anti : AntitoneOn u' (Ioi 0) := fun _ ha _ hb hab => max_le_max (hu ha hb hab) le_rfl
  let G : TF082.X → ℝ := TfcTf000.OriginalRearrangement.radialRepresentative (N := 3) u'
  have hG_nn : ∀ x, 0 ≤ G x :=
    TfcTf000.OriginalRearrangement.radialRepresentative_nonnegative (fun _ _ => le_max_right _ _)
  have hG_even : ∀ x, G (-x) = G x := fun x => by
    simp [G, TfcTf000.OriginalRearrangement.radialRepresentative]
  have hgG : g =ᵐ[volume] G := by
    filter_upwards [hgu, hg.2.1, volume.ae_ne (0 : TF082.X)] with x hx hnn hx0
    simp only [G, TfcTf000.OriginalRearrangement.radialRepresentative, hx0, ite_false, u', ← hx,
      max_eq_left hnn]
  have hG_mass : (∫ x : TF082.X, G x ^ 2) = 1 := by
    rw [← hg.2.2.2.2.1]
    unfold TF082.A
    exact integral_congr_ae (hgG.symm.mono fun x hx => by dsimp only; rw [hx])
  have horder : Dot042.ExteriorOrder G := maximizer_exterior_order hg hJ hgG
  obtain ⟨R, hR, hsym⟩ := Dot042.exterior_symmetry hN hG_nn hG_even hG_mass horder
  have hrad := Dot042.radial_formula hN hu'_anti hR hsym
  obtain ⟨a, ha, hshape⟩ := Dot042.shape_normalization hN hG_nn hG_mass hR hrad
  exact Dot042.unique_scale hN hg.2.2.2.2.2.1 ha (hgG.trans hshape)

/-! ### Section 5: Full-sequence convergence to the bubble -/

private lemma l2_sq_tendsto_of_eLpNorm {F : ℕ → TF082.X → ℝ} {b : TF082.X → ℝ}
    (hF : ∀ n, MemLp (F n) 2 volume) (hb : MemLp b 2 volume)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - b x) (ENNReal.ofReal 2) volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : TF082.X, (F n x - b x) ^ 2) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => (eLpNorm (fun x => F n x - b x) 2 volume).toReal ^ 2)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [ENNReal.ofReal_ofNat, ENNReal.toReal_zero] at h1
    simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      h1.pow 2
  refine hsq.congr fun n => ?_
  have hdiff : MemLp (fun x => F n x - b x) 2 volume := (hF n).sub hb
  have heq := hdiff.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hnn : 0 ≤ ∫ x : TF082.X, (F n x - b x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [heq]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul_natCast hnn]
  norm_num

private lemma riesz_scheffe_sq {u : ℕ → TF082.X → ℝ} {v : TF082.X → ℝ}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : MemLp v 2 volume)
    (hbound : ∀ n, (∫ x : TF082.X, u n x ^ 2) ≤ ∫ x : TF082.X, v x ^ 2)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x : TF082.X, (u n x - v x) ^ 2) atTop (𝓝 0) := by
  let W : ℕ → TF082.X → ℝ := fun n x => (u n x + v x) ^ 2
  let Wlim : TF082.X → ℝ := fun x => 4 * v x ^ 2
  have hW_int (n : ℕ) : Integrable (W n) volume := ((hu n).add hv).integrable_sq
  have hWlim_int : Integrable Wlim volume := hv.integrable_sq.const_mul 4
  have hW_nn (n : ℕ) : ∀ᵐ x ∂volume, 0 ≤ W n x := Eventually.of_forall fun _ => sq_nonneg _
  have hW_ae : ∀ᵐ x ∂volume, Tendsto (fun n => W n x) atTop (𝓝 (Wlim x)) := by
    filter_upwards [hae] with x hx
    have h2 := (hx.add_const (v x)).pow 2
    convert h2 using 2
    dsimp only [Wlim]
    ring
  have hWlim_val : (∫ x : TF082.X, Wlim x) = 4 * ∫ x : TF082.X, v x ^ 2 :=
    integral_const_mul 4 (fun x => v x ^ 2)
  have hident (n : ℕ) :
      (∫ x : TF082.X, W n x) + (∫ x : TF082.X, (u n x - v x) ^ 2) =
        2 * (∫ x : TF082.X, u n x ^ 2) + 2 * (∫ x : TF082.X, v x ^ 2) := by
    have hdiff_int : Integrable (fun x => (u n x - v x) ^ 2) volume := ((hu n).sub hv).integrable_sq
    rw [← integral_add (hW_int n) hdiff_int]
    have hpt : (fun x : TF082.X => W n x + (u n x - v x) ^ 2) =
        fun x => 2 * u n x ^ 2 + 2 * v x ^ 2 := by
      funext x
      dsimp only [W]
      ring
    rw [hpt, integral_add ((hu n).integrable_sq.const_mul 2) (hv.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ha : (∫ x : TF082.X, Wlim x) - ε < ∫ x : TF082.X, Wlim x := sub_lt_self _ hε
  filter_upwards [TF082.lower_pass hW_int hWlim_int hW_nn hW_ae ha] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  rw [hWlim_val] at hn
  linarith [hident n, hbound n]

private lemma upper_J_pass {F : ℕ → TF082.X → ℝ} {g : TF082.X → ℝ} {C L : ℝ}
    (hf : ∀ n, TF082.valid (F n)) (hr : ∀ n, TF082.decreasing (F n))
    (hb : ∀ n, TF082.M (F n) ≤ C)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hg : TF082.valid g)
    (hv : Tendsto (fun n => TF082.J kappa3 (F n)) atTop (𝓝 L)) :
    L ≤ TF082.J kappa3 g := by
  by_contra! h
  let d : ℝ := (L - TF082.J kappa3 g) / 4
  have hd : 0 < d := by dsimp only [d]; linarith only [h]
  have hs : 0 < TF082.σ := by unfold TF082.σ; positivity
  have he (n : ℕ) := ((TF086transfer.adm_iff _).mpr (hf n)).1
  have he' := ((TF086transfer.adm_iff _).mpr hg).1
  have hH : ∀ᶠ n in atTop, (TF082.H g).toReal / (2 * TF082.σ) - d <
      (TF082.H (F n)).toReal / (2 * TF082.σ) := by
    have ha : (∫ z, TF086transfer.near g g z ∂TF086transfer.μ) - d * (2 * TF082.σ) <
        ∫ z, TF086transfer.near g g z ∂TF086transfer.μ := sub_lt_self _ (by positivity)
    filter_upwards [TF082.lower_pass (fun n => (he n).2.1) he'.2.1
      (fun n => Eventually.of_forall (TF086transfer.near_nn (F n)))
      (TF082.near_limit hl) ha] with n hn
    rw [TF086transfer.H_eq he', TF086transfer.H_eq (he n)] at hn
    rw [lt_div_iff₀ (by positivity : 0 < 2 * TF082.σ), sub_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact hn
  have hF := (TF082.far_limit hf hr hb hl hg).div_const TF082.σ
  obtain ⟨n, hn, ha, hb'⟩ := (hH.and
    ((hF.eventually_lt_const (lt_add_of_pos_right _ hd)).and
      (hv.eventually_const_lt (sub_lt_self _ hd)))).exists
  have hd' : d * 4 = L - TF082.J kappa3 g := by dsimp only [d]; ring
  unfold TF082.J at hb' hd'
  rw [(hf n).2.2.2.2.1] at hb'
  rw [hg.2.2.2.2.1] at hd'
  linarith only [hd, hn, ha, hb', hd']

private lemma subseq_bubble_conv {f : ℕ → TF082.X → ℝ} {D : ℝ}
    (hf_val : ∀ j, TF082.valid (f j))
    (hf_dec : ∀ j, TF082.decreasing (f j))
    (hM_le : ∀ j, TF082.M (f j) ≤ TF082.M (Dot042.bubble 3))
    (hH_le : ∀ j, (TF082.H (f j)).toReal ≤ D)
    (hJ_tend : Tendsto (fun j => TF082.J kappa3 (f j)) atTop (𝓝 (Dot042.threshold 3)))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ,
      Tendsto (fun n => TF082.M (f (ns (ms n)))) atTop (𝓝 (TF082.M (Dot042.bubble 3))) ∧
      Tendsto (fun n => ∫ x : TF082.X, (f (ns (ms n)) x - Dot042.bubble 3 x) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x : TF082.X, (f (ns (ms n)) x * Real.log (f (ns (ms n)) x) -
        Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨ms, g, hms, hg_dec, hl⟩ :=
    TF082.radial_extract (fun n => hf_val (ns n)) (fun n => hf_dec (ns n))
  let F : ℕ → TF082.X → ℝ := fun n => f (ns (ms n))
  have hF_val (n : ℕ) : TF082.valid (F n) := hf_val (ns (ms n))
  have hF_dec (n : ℕ) : TF082.decreasing (F n) := hf_dec (ns (ms n))
  have hF_M (n : ℕ) : TF082.M (F n) ≤ TF082.M (Dot042.bubble 3) := hM_le (ns (ms n))
  have hF_H (n : ℕ) : (TF082.H (F n)).toReal ≤ D := hH_le (ns (ms n))
  have hF_J : Tendsto (fun n => TF082.J kappa3 (F n)) atTop (𝓝 (Dot042.threshold 3)) :=
    (hJ_tend.comp hns).comp hms.tendsto_atTop
  have hg_val : TF082.valid g := TF082.limit_valid hF_val hF_dec hF_M hF_H hl hg_dec
  have hg_J_ge : Dot042.threshold 3 ≤ TF082.J kappa3 g :=
    upper_J_pass hF_val hF_dec hF_M hl hg_val hF_J
  have hg_J : TF082.J kappa3 g = Dot042.threshold 3 :=
    le_antisymm (log_hls_valid hg_val) hg_J_ge
  have hgb : g =ᵐ[volume] Dot042.bubble 3 := maximizer_eq_bubble hg_val hg_dec hg_J
  have hl_b : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (Dot042.bubble 3 x)) := by
    filter_upwards [hl, hgb] with x hx hxeq
    rwa [← hxeq]
  have hM_tend : Tendsto (fun n => TF082.M (F n)) atTop (𝓝 (TF082.M (Dot042.bubble 3))) := by
    rw [tendsto_order]
    refine ⟨?_, ?_⟩
    · intro a ha
      have hmom_ae : ∀ᵐ x ∂volume,
          Tendsto (fun n => TF082.mom (F n x)) atTop (𝓝 (TF082.mom (Dot042.bubble 3 x))) := by
        filter_upwards [hl_b] with x hx
        exact ((Real.continuous_mul_log.tendsto _).comp hx).pow 2
      exact TF082.lower_pass (fun n => (hF_val n).2.2.2.2.2.2) bubble_valid.2.2.2.2.2.2
        (fun _ => Eventually.of_forall fun _ => sq_nonneg _) hmom_ae ha
    · intro a ha
      exact Eventually.of_forall fun n => (hF_M n).trans_lt ha
  have hL2_tend : Tendsto (fun n => ∫ x : TF082.X, (F n x - Dot042.bubble 3 x) ^ 2)
      atTop (𝓝 0) := by
    have hsq := (TF082.sq_limit hF_val hF_dec hF_M hl_b).2.2.2
    exact l2_sq_tendsto_of_eLpNorm (fun n => (hF_val n).mem) bubble_valid.mem hsq
  have hLog_tend : Tendsto (fun n => ∫ x : TF082.X,
      (F n x * Real.log (F n x) - Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2)
      atTop (𝓝 0) := by
    have hu (n : ℕ) : MemLp (fun x => F n x * Real.log (F n x)) 2 volume :=
      (memLp_two_iff_integrable_sq
        ((hF_val n).1.mul (hF_val n).1.log).aestronglyMeasurable).mpr (hF_val n).2.2.2.2.2.2
    have hv : MemLp (fun x => Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) 2 volume :=
      (memLp_two_iff_integrable_sq
        (bubble_valid.1.mul bubble_valid.1.log).aestronglyMeasurable).mpr bubble_valid.2.2.2.2.2.2
    have hlog_ae : ∀ᵐ x ∂volume, Tendsto (fun n => F n x * Real.log (F n x))
        atTop (𝓝 (Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x))) := by
      filter_upwards [hl_b] with x hx
      exact (Real.continuous_mul_log.tendsto _).comp hx
    exact riesz_scheffe_sq hu hv hF_M hlog_ae
  exact ⟨ms, hM_tend, hL2_tend, hLog_tend⟩

theorem bubble_convergence {s : ℕ → ℝ} {f : ℕ → TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hs_tend : Tendsto s atTop (𝓝 0))
    (hf_val : ∀ j, TF082.valid (f j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hf_max : ∀ j g, TF082.valid g →
      TF082.J kappa3 g - s j * TF082.M g / 2 ≤ TF082.J kappa3 (f j) - s j * TF082.M (f j) / 2) :
    (∀ j, TF082.M (f j) ≤ TF082.M (Dot042.bubble 3)) ∧
    Tendsto (fun j => TF082.J kappa3 (f j) - s j * TF082.M (f j) / 2) atTop (𝓝 (Dot042.threshold 3)) ∧
    Tendsto (fun j => TF082.M (f j)) atTop (𝓝 (TF082.M (Dot042.bubble 3))) ∧
    Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, (f j x * Real.log (f j x) -
      Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0) := by
  have hcomp (j : ℕ) :
      Dot042.threshold 3 - s j * TF082.M (Dot042.bubble 3) / 2 ≤
        TF082.J kappa3 (f j) - s j * TF082.M (f j) / 2 := by
    rw [← bubble_J_eq]
    exact hf_max j (Dot042.bubble 3) bubble_valid
  have hup (j : ℕ) : TF082.J kappa3 (f j) ≤ Dot042.threshold 3 := log_hls_valid (hf_val j)
  have hM_nn (j : ℕ) : 0 ≤ TF082.M (f j) := integral_nonneg fun _ => sq_nonneg _
  have hM_le (j : ℕ) : TF082.M (f j) ≤ TF082.M (Dot042.bubble 3) := by
    have h1 : s j * TF082.M (f j) / 2 ≤ s j * TF082.M (Dot042.bubble 3) / 2 := by
      linarith [hcomp j, hup j]
    have h2 : s j * TF082.M (f j) ≤ s j * TF082.M (Dot042.bubble 3) := by linarith
    exact le_of_mul_le_mul_left h2 (hs_pos j)
  have hlow_tend : Tendsto (fun j => Dot042.threshold 3 - s j * TF082.M (Dot042.bubble 3) / 2)
      atTop (𝓝 (Dot042.threshold 3)) := by
    simpa only [zero_mul, zero_div, sub_zero] using
      ((hs_tend.mul_const (TF082.M (Dot042.bubble 3))).div_const 2).const_sub (Dot042.threshold 3)
  have hF_tend : Tendsto (fun j => TF082.J kappa3 (f j) - s j * TF082.M (f j) / 2)
      atTop (𝓝 (Dot042.threshold 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds hcomp ?_
    intro j
    have hpen : 0 ≤ s j * TF082.M (f j) / 2 := by
      have := hs_pos j
      have := hM_nn j
      positivity
    linarith [hup j]
  have hJ_tend : Tendsto (fun j => TF082.J kappa3 (f j)) atTop (𝓝 (Dot042.threshold 3)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds ?_ hup
    intro j
    have hpen : 0 ≤ s j * TF082.M (f j) / 2 := by
      have := hs_pos j
      have := hM_nn j
      positivity
    linarith [hcomp j]
  obtain ⟨L0, hL0⟩ := hJ_tend.bddBelow_range
  let D : ℝ := (kappa3 + 1 / TF082.σ + 6 + TF082.M (Dot042.bubble 3) - L0) * (2 * TF082.σ)
  have hH_le (j : ℕ) : (TF082.H (f j)).toReal ≤ D := by
    have hσ : 0 < TF082.σ := by unfold TF082.σ; positivity
    have hj := TF082.J_upper (hf_val j) kappa3 zero_lt_one
    have hlo : L0 ≤ TF082.J kappa3 (f j) := hL0 (mem_range_self j)
    have hdiv : (TF082.H (f j)).toReal / (2 * TF082.σ) ≤
        kappa3 + 1 / TF082.σ + 6 + TF082.M (Dot042.bubble 3) - L0 := by
      linarith [hj, hlo, hM_le j]
    exact (div_le_iff₀ (by positivity : 0 < 2 * TF082.σ)).mp hdiv
  have hf_dec (j : ℕ) : TF082.decreasing (f j) := by
    obtain ⟨u, hu, he⟩ := hf_cen j
    exact ⟨u, hu.mono Ioi_subset_Ici_self, he⟩
  refine ⟨hM_le, hF_tend, ?_, ?_, ?_⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hM, -, -⟩ := subseq_bubble_conv hf_val hf_dec hM_le hH_le hJ_tend hns
    exact ⟨ms, hM⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, -, hL2, -⟩ := subseq_bubble_conv hf_val hf_dec hM_le hH_le hJ_tend hns
    exact ⟨ms, hL2⟩
  · apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, -, -, hLog⟩ := subseq_bubble_conv hf_val hf_dec hM_le hH_le hJ_tend hns
    exact ⟨ms, hLog⟩

end TF085

end
