import Mathlib

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Complex Real Set Filter MeasureTheory Metric MeromorphicOn ArithmeticFunction
open scoped BigOperators Topology Classical

noncomputable section

/-! ## GRH Statement and Explicit Log-Derivative Bounds -/

/-- Generalized Riemann Hypothesis for all Dirichlet L-functions in the critical strip. -/
def GRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Explicit constant for the GRH log-derivative bound at distance `δ` from `Re(s) = 1/2`. -/
def grhLogDerivConst (δ : ℝ) : ℝ :=
  (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 11 + 8

lemma grhLogDerivConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < grhLogDerivConst δ := by
  have h1 : 0 < Real.log (47 / 46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  dsimp [grhLogDerivConst]
  positivity

private lemma half_le_norm_LFunction_of_re_eq_three {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 3) :
    (1 / 2 : ℝ) ≤ ‖χ.LFunction s‖ := by
  have hhalf : 1 < s.re := by rw [hs]; norm_num
  let f := LSeries.term (fun n : ℕ => χ (n : ZMod q)) s
  let u (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hf : Summable f := χ.LSeriesSummable_of_one_lt_re hhalf
  have hterm (k : ℕ) : ‖f (k + 2)‖ ≤ u k - u (k + 1) := by
    have hk : k + 2 ≠ 0 := by omega
    have hnorm : ‖f (k + 2)‖ =
        ‖χ ((k + 2 : ℕ) : ZMod q)‖ / (((k : ℝ) + 2) ^ 3) := by
      simp only [f, LSeries.norm_term_eq, ite_eq_right hk, hs]
      norm_cast
    rw [hnorm]
    calc
      _ ≤ 1 / (((k : ℝ) + 2) ^ 3) :=
        div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
      _ ≤ _ := by
        simp only [u, Nat.cast_add_one]
        have h1 : 0 < (k : ℝ) + 1 := by positivity
        have h2 : 0 < (k : ℝ) + 2 := by positivity
        rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
        field_simp
        nlinarith [sq_nonneg (k : ℝ)]
  have htail : ‖∑' k : ℕ, f (k + 2)‖ ≤ 1 / 2 := by
    have hshift := (summable_nat_add_iff (f := f) 2).mpr hf
    apply le_of_tendsto hshift.hasSum.tendsto_sum_nat.norm
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ k ∈ Finset.range n, (u k - u (k + 1)) :=
        norm_sum_le_of_le _ (fun k _ => hterm k)
      _ = u 0 - u n := Finset.sum_range_sub' u n
      _ ≤ 1 / 2 := by
        have hn : 0 ≤ u n := by dsimp [u]; positivity
        simpa [u] using sub_le_self (u 0) hn
  have hfirst : (∑ k ∈ Finset.range 2, f k) = 1 := by
    simp [Finset.sum_range_succ, f]
  have hsplit : (1 : ℂ) + (∑' k : ℕ, f (k + 2)) = χ.LFunction s := by
    rw [χ.LFunction_eq_LSeries hhalf, ← hfirst]
    exact hf.sum_add_tsum_nat_add 2
  have htriangle := norm_sub_le (χ.LFunction s) (∑' k : ℕ, f (k + 2))
  rw [← hsplit, add_sub_cancel_right, norm_one, hsplit] at htriangle
  linarith

private lemma complete_character_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) :
    ∑ k ∈ Finset.range q, χ (k : ZMod q) = 0 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range]
    convert χ.sum_eq_zero_of_ne_one hne using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma char_trunc_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ (q : ℝ) + 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr (m : ℕ) : ‖∑ k ∈ Finset.range m, χ (k : ZMod q)‖ ≤ (q : ℝ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < q
      · calc
          _ ≤ ∑ k ∈ Finset.range m, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
          _ ≤ (q : ℝ) := by simpa using (Nat.cast_le.mpr hm.le : (m : ℝ) ≤ q)
      · have hmq : m = q + (m - q) := by omega
        conv_lhs => rw [hmq, Finset.sum_range_add, complete_character_sum χ hne, zero_add]
        simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih (m - q) (by omega)
  have htotal : ∑ k ∈ Finset.range (n + 1), χ (k : ZMod q) =
      χ 0 + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero,
      ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, Finset.sum_insert (by simp)]
    simp
  have hdiff : (∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) =
      (∑ k ∈ Finset.range (n + 1), χ (k : ZMod q)) - χ 0 := by rw [htotal]; abel
  rw [hdiff]
  exact (norm_sub_le ..).trans (add_le_add (hr _) (χ.norm_le_one _))

private def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)

private lemma charSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (charSum χ) :=
  (measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor

private def charMellin {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (Ioi (1 : ℝ)).indicator (charSum χ)

private lemma charMellin_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (charMellin χ) (-s) =
      ∫ t in Ioi (1 : ℝ), charSum χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • charMellin χ t) =
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => charSum χ t * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;>
      simp [charMellin, Set.indicator, ht, smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

private lemma nonprincipal_LFunction_eq_trunc_integral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  let F := charMellin χ
  have hbound (t : ℝ) : ‖F t‖ ≤ (q : ℝ) + 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simpa [F, charMellin, Set.indicator_of_mem ht, charSum] using char_trunc_norm χ hne ⌊t⌋₊
    · simp [F, charMellin, Set.indicator_of_notMem ht]
      positivity
  have hmeas : Measurable F := (charSum_measurable χ).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn F (Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro K _ hK
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have htop : F =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound ((q : ℝ) + 1)
    exact Eventually.of_forall (fun t => by simpa using hbound t)
  have hbot (b : ℝ) : F =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsm] with t ht
    simp [F, charMellin, not_lt.mpr ht.le]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi
  have hd : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin F (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz)) (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.mul (hm.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hχ : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hne).differentiableOn.analyticOnNhd ho
  have hagree : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] fun z => z * mellin F (-z) := by
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound ((q : ℝ) + 1)
      exact Eventually.of_forall (fun n => by simpa using char_trunc_norm χ hne n)
    rw [show F = charMellin χ from rfl, charMellin_eq, χ.LFunction_eq_LSeries hz]
    exact LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hz) (χ.LSeriesSummable_of_one_lt_re hz) hO
  have hh := hχ.eqOn_of_preconnected_of_eventuallyEq hd (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) hagree hs
  simpa only [F, charMellin_eq, charSum] using hh

private lemma nonprincipal_LFunction_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * ((q : ℝ) + 1) / s.re := by
  rw [nonprincipal_LFunction_eq_trunc_integral χ hne s hs, norm_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), ((q : ℝ) + 1) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul ((q : ℝ) + 1))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
      simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
      exact mul_le_mul_of_nonneg_right (char_trunc_norm χ hne _) (Real.rpow_nonneg ht'.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one,
        Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring]
      simp [div_eq_mul_inv]

private lemma remove_prescribed_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hc : f c ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧
      (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hR := hr.trans hrR
  have hcenter : c ∈ closedBall c R := by simpa using hR
  have hfinite := (hf.exists_analyticOrderAt_ne_top_iff_forall (isConnected_closedBall hR)).mp
    ⟨⟨c, hcenter⟩, by rw [(hf c hcenter).analyticOrderAt_eq_zero.mpr hc]; simp⟩
  let m (z : ℂ) := analyticOrderNatAt f z
  let P (w : ℂ) := ∏ z ∈ Z, (w - z) ^ m z
  let Q (z w : ℂ) := ∏ a ∈ Z.erase z, (w - a) ^ m a
  have hsplit {z : ℂ} (hz : z ∈ Z) (w : ℂ) : P w = (w - z) ^ m z * Q z w :=
    (Z.mul_prod_erase (fun a => (w - a) ^ m a) hz).symm
  have hprod {F : Finset ℂ} {w : ℂ} (hw : w ∉ F) :
      (∏ a ∈ F, (w - a) ^ m a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hw (he ▸ ha)))
  have hprodAn (F : Finset ℂ) (w : ℂ) : AnalyticAt ℂ (fun b => ∏ a ∈ F, (b - a) ^ m a) w := by
    fun_prop
  have hlocal (z : ℂ) (hz : z ∈ Z) :
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, f w = (w - z) ^ m z * u w := by
    have hzR := closedBall_subset_closedBall hrR ((hZ z).mp hz).1
    exact (hf z hzR).analyticOrderAt_ne_top.mp (hfinite ⟨z, hzR⟩)
  choose u hu hune hfac using hlocal
  let g (w : ℂ) := if hw : w ∈ Z then u w hw w / Q w w else f w / P w
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hzR
    by_cases hz : z ∈ Z
    · have hQ : Q z z ≠ 0 := hprod (Finset.notMem_erase _ _)
      apply ((hu z hz).div (hprodAn (Z.erase z) z) hQ).congr
      have havoid : ∀ᶠ w in 𝓝 z, w ∉ Z.erase z :=
        (Z.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
      filter_upwards [havoid, hfac z hz] with w hw hfw
      change u z hz w / Q z w = g w
      by_cases hwz : w = z
      · subst w
        simp [g, hz]
      · have hwZ : w ∉ Z := fun h => hw (Finset.mem_erase.mpr ⟨hwz, h⟩)
        have hpow := pow_ne_zero (m z) (sub_ne_zero.mpr hwz)
        simp only [g, dite_eq_right hwZ, hfw, hsplit hz w]
        field_simp
    · apply ((hf z hzR).div (hprodAn Z z) (hprod hz)).congr
      filter_upwards [Z.isClosed.isOpen_compl.mem_nhds (show z ∉ Z from hz)] with w hw
      change w ∉ Z at hw
      simp [g, hw, P]
  · intro z hzr
    by_cases hz : z ∈ Z
    · simp only [g, dite_eq_left hz]
      exact div_ne_zero (hune z hz) (hprod (Finset.notMem_erase _ _))
    · simp only [g, dite_eq_right hz]
      exact div_ne_zero (fun he => hz ((hZ z).mpr ⟨hzr, he⟩)) (hprod hz)
  · intro w
    change f w = P w * g w
    by_cases hw : w ∈ Z
    · have h := (hfac w hw).self_of_nhds
      rw [h, hsplit hw w]
      simp only [g, dite_eq_left hw]
      have hQ : Q w w ≠ 0 := hprod (Finset.notMem_erase _ _)
      field_simp
    · simp only [g, dite_eq_right hw]
      have hP : P w ≠ 0 := hprod hw
      field_simp

private lemma remove_disk_zeros (f : ℂ → ℂ) (c : ℂ) (r R : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (∀ z : ℂ, z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ closedBall c r, g z ≠ 0) ∧
      ∀ w, f w = (∏ z ∈ Z, (w - z) ^ analyticOrderNatAt f z) * g w := by
  classical
  have hrAn : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR)
  have hd := hrAn.preimage_zero_mem_codiscreteWithin hc (mem_closedBall_self hr)
    (isConnected_closedBall hr)
  have hfinite : {z ∈ closedBall c r | f z = 0}.Finite :=
    ((isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hd).subset
      (fun z hz => ⟨hz.1, by simp [hz.2]⟩)
  let Z := hfinite.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ closedBall c r ∧ f z = 0 := hfinite.mem_toFinset
  obtain ⟨g, han, hnz, hfac⟩ := remove_prescribed_disk_zeros f c r R hr hrR hf hc Z hZ
  exact ⟨Z, g, hZ, han, hnz, hfac⟩

private lemma logDeriv_bound_nonvanishing_disk (f : ℂ → ℂ) {M : ℝ} (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 (23 / 8)))
    (hn : ∀ z ∈ ball (0 : ℂ) (23 / 8), f z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) (23 / 8), ‖f z‖ ≤ ‖f 0‖ * Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 11 / 4) :
    ‖logDeriv f z‖ ≤ 1440 * M := by
  have h0 : (0 : ℂ) ∈ ball 0 (23 / 8) := mem_ball_self (by norm_num)
  have hh : DifferentiableOn ℂ (logDeriv f) (ball 0 (23 / 8)) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g, hg₀, hg⟩ := hh.isExactOn_ball.with_val_at (0 : ℂ) 0
  have hgd : DifferentiableOn ℂ g (ball 0 (23 / 8)) :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have heg : DifferentiableOn ℂ (fun x => Complex.exp (g x)) (ball 0 (23 / 8)) :=
    fun x hx => (hg x hx).cexp.differentiableAt.differentiableWithinAt
  have hrel := (logDeriv_eqOn_iff hf heg isOpen_ball (convex_ball _ _).isPreconnected
    (fun x _ => Complex.exp_ne_zero (g x)) hn).mp
  obtain ⟨k, hk, hfac⟩ := hrel (by
    intro x hx
    rw [logDeriv_apply (fun x => Complex.exp (g x)), (hg x hx).cexp.deriv]
    field_simp)
  have hk₀ : f 0 = k := by simpa [hg₀] using hfac h0
  have hre (w : ℂ) (hw : w ∈ ball 0 (23 / 8)) : (g w).re ≤ M := by
    apply Real.exp_le_exp.mp
    have heq : f w = f 0 * Complex.exp (g w) := by simpa [hk₀] using hfac hw
    have h := hbound w hw
    rw [heq, norm_mul, Complex.norm_exp] at h
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn 0 h0))).mp h
  have hgeo (w : ℂ) (hw : w ∈ closedBall z (1 / 16)) : ‖w‖ ≤ 45 / 16 := by
    have hs : ‖w - z‖ ≤ 1 / 16 := by simpa [mem_closedBall, dist_eq_norm] using hw
    linarith [norm_le_norm_sub_add w z]
  have hsub : closedBall z (1 / 16) ⊆ ball (0 : ℂ) (23 / 8) := by
    intro w hw
    rw [mem_ball_zero_iff]
    linarith [hgeo w hw]
  have hC : ∀ w ∈ sphere z (1 / 16), ‖g w‖ ≤ 90 * M := by
    intro w hw
    have hb := sphere_subset_closedBall hw
    have hle := hgeo w hb
    have hd : 0 < 23 / 8 - ‖w‖ := by linarith
    apply (borelCaratheodory_zero hM hgd (fun w hw => hre w hw) (by norm_num) (hsub hb) hg₀).trans
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hM.le (sub_nonneg.mpr hle)]
  have hzb : z ∈ ball (0 : ℂ) (23 / 8) := mem_ball_zero_iff.mpr (by linarith)
  rw [← (hg z hzb).deriv]
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 16)
    (hgd.diffContOnCl_ball hsub) hC).trans
  linarith

private lemma logDeriv_bound_after_removing_zeros (f g : ℂ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hroots : ∀ ρ ∈ Z, ‖ρ‖ ≤ 23 / 8)
    (hfac : ∀ w ∈ closedBall (0 : ℂ) (47 / 16),
      f w = (∏ ρ ∈ Z, (w - ρ) ^ m ρ) * g w)
    (hg : DiffContOnCl ℂ g (ball 0 (47 / 16)))
    (hgn : ∀ w ∈ ball (0 : ℂ) (23 / 8), g w ≠ 0)
    {M : ℝ} (hM : 0 < M)
    (hfbound : ∀ w ∈ sphere (0 : ℂ) (47 / 16), ‖f w‖ ≤ ‖f 0‖ * Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ 11 / 4) (hzZ : z ∉ Z) :
    ‖logDeriv f z - ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ)‖ ≤
      1440 * (M + (∑ ρ ∈ Z, m ρ : ℕ) * Real.log 48) := by
  classical
  let P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ
  let N := ∑ ρ ∈ Z, m ρ
  have hcenter : ‖f 0‖ ≤ (3 : ℝ) ^ N * ‖g 0‖ := by
    rw [hfac 0 (mem_closedBall_self (by norm_num)), norm_mul, norm_prod,
      ← Finset.prod_pow_eq_pow_sum Z m (3 : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro ρ hρ
    rw [norm_pow, zero_sub, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hroots ρ hρ]) _
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (47 / 16)) :
      ‖g w‖ ≤ ‖g 0‖ * Real.exp (M + (N : ℝ) * Real.log 48) := by
    have hnw : ‖w‖ = 47 / 16 := by simpa [mem_sphere, dist_zero_right] using hw
    have hP : (1 / 16 : ℝ) ^ N ≤ ‖P w‖ := by
      rw [show ‖P w‖ = _ from norm_prod .., ← Finset.prod_pow_eq_pow_sum Z m (1 / 16 : ℝ)]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro ρ hρ
      rw [norm_pow]
      apply pow_le_pow_left₀ (by norm_num)
      linarith [norm_le_norm_sub_add w ρ, hroots ρ hρ]
    have hU := hfbound w hw
    rw [hfac w (sphere_subset_closedBall hw), norm_mul] at hU
    have hval : (1 / 16 : ℝ) ^ N * ‖g w‖ ≤ (3 : ℝ) ^ N * ‖g 0‖ * Real.exp M :=
      (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans
        (hU.trans (mul_le_mul_of_nonneg_right hcenter (Real.exp_pos M).le))
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 48)]
    apply (mul_le_mul_iff_right₀ (show 0 < (1 / 16 : ℝ) ^ N by positivity)).mp
    calc
      _ ≤ _ := hval
      _ = _ := by
        have hk : ((1 / 16 : ℝ) ^ N) * (48 : ℝ) ^ N = 3 ^ N := by rw [← mul_pow]; norm_num
        linear_combination -(‖g 0‖ * Real.exp M) * hk
  have hUpos : 0 < M + (N : ℝ) * Real.log 48 := by
    exact add_pos_of_pos_of_nonneg hM (mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num)))
  have hsubset : ball (0 : ℂ) (23 / 8) ⊆ ball 0 (47 / 16) := ball_subset_ball (by norm_num)
  have hregular := logDeriv_bound_nonvanishing_disk g hUpos (hg.1.mono hsubset) hgn
    (fun w hw => norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
      (fun v hv => hboundary v (by rwa [frontier_ball (0 : ℂ) (by norm_num : (47 / 16 : ℝ) ≠ 0)] at hv))
      (subset_closure (hsubset hw))) hz
  have hzin : z ∈ ball (0 : ℂ) (23 / 8) := mem_ball_zero_iff.mpr (by linarith)
  have heq : f =ᶠ[nhds z] fun w => P w * g w := by
    filter_upwards [isOpen_ball.mem_nhds (hsubset hzin)] with w hw
    exact hfac w (ball_subset_closedBall hw)
  have hpz (ρ : ℂ) (hρ : ρ ∈ Z) : z - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hzZ (e ▸ hρ))
  have hPdiff : DifferentiableAt ℂ P z := by dsimp [P]; fun_prop
  have hPz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun ρ hρ => pow_ne_zero _ (hpz ρ hρ))
  have hPder : logDeriv P z = ∑ ρ ∈ Z, (m ρ : ℂ) / (z - ρ) := by
    rw [show logDeriv P z = _ from logDeriv_fun_prod
      (f := fun ρ (w : ℂ) => (w - ρ) ^ m ρ) (fun ρ hρ => pow_ne_zero _ (hpz ρ hρ))
      (fun _ _ => by fun_prop)]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (by fun_prop)]
    simp [logDeriv_apply, div_eq_mul_inv]
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul z hPz (hgn z hzin) hPdiff
      (hg.1.differentiableAt (isOpen_ball.mem_nhds (hsubset hzin))), hPder, add_sub_cancel_left]
  exact hregular

private lemma inner_disk_multiplicity_bound {f : ℂ → ℂ} (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ 23 / 8)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (47 / 16))) (hf₀ : f 0 ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (hboundary : ∀ z ∈ sphere 0 (47 / 16), ‖f z‖ ≤ B) :
    ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℝ) ≤
      Real.log (B / ‖f 0‖) / Real.log (47 / 46) := by
  classical
  let K := closedBall (0 : ℂ) (23 / 8)
  let d := MeromorphicOn.divisor f K
  have ha : AnalyticOnNhd ℂ f K := hf.mono (closedBall_subset_closedBall (by norm_num))
  have hs := d.finiteSupport (isCompact_closedBall 0 (23 / 8))
  let U := Z ∪ hs.toFinset
  have hu : Function.support d ⊆ (U : Set ℂ) :=
    fun _ hi => Finset.mem_union_right _ (hs.mem_toFinset.mpr hi)
  have hcount : ((∑ ρ ∈ Z, analyticOrderNatAt f ρ : ℕ) : ℤ) ≤ ∑ᶠ w, d w := by
    rw [finsum_eq_sum_of_support_subset _ hu, Nat.cast_sum]
    calc
      _ = ∑ w ∈ Z, d w := by
        apply Finset.sum_congr rfl
        intro w hw
        change _ = MeromorphicOn.divisor f K w
        rw [ha.divisor_apply (mem_closedBall_zero_iff.mpr (hZ w hw))]
        unfold analyticOrderNatAt
        cases h : analyticOrderAt f w using ENat.recTopCoe <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun w _ _ => ha.divisor_nonneg w)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := (23 / 8 : ℝ))
    (R := (47 / 16 : ℝ)) (M := B) (by norm_num) (by norm_num) hB
    (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 47 / 16)] using hf) hf₀
    (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 47 / 16)] using hboundary)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 23 / 8),
    show (47 / 16 : ℝ) / (23 / 8) = 47 / 46 by norm_num] at hJ
  exact le_trans (by exact_mod_cast hcount) hJ

private lemma local_logDeriv_bound_of_distance (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (47 / 16))) (hf₀ : f 0 ≠ 0)
    {B D δ : ℝ} (hB : 1 ≤ B) (hD : 0 < D) (hδ : 0 < δ)
    (hboundary : ∀ w ∈ sphere 0 (47 / 16), ‖f w‖ ≤ B)
    (hlog : Real.log (B / ‖f 0‖) ≤ D)
    {z : ℂ} (hz : ‖z‖ ≤ 11 / 4)
    (hsep : ∀ ρ ∈ closedBall (0 : ℂ) (23 / 8), f ρ = 0 → δ ≤ ‖z - ρ‖) :
    ‖logDeriv f z‖ ≤ (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * D := by
  classical
  obtain ⟨Z, g, hZ, hg, hgn, hfac⟩ :=
    remove_disk_zeros f 0 (23 / 8) (47 / 16) (by norm_num) (by norm_num) hf hf₀
  let N := ∑ ρ ∈ Z, analyticOrderNatAt f ρ
  have hr (ρ) (hρ : ρ ∈ Z) := (hZ ρ).mp hρ
  have hd (ρ) (hρ : ρ ∈ Z) : δ ≤ ‖z - ρ‖ := hsep ρ (hr ρ hρ).1 (hr ρ hρ).2
  have hroot (ρ) (hρ : ρ ∈ Z) : ‖ρ‖ ≤ 23 / 8 := mem_closedBall_zero_iff.mp (hr ρ hρ).1
  have hfrel (w : ℂ) (hw : w ∈ sphere 0 (47 / 16)) : ‖f w‖ ≤ ‖f 0‖ * Real.exp D := by
    apply (hboundary w hw).trans
    have hn := norm_pos_iff.mpr hf₀
    have h := (Real.log_le_iff_le_exp (div_pos (by linarith) hn)).mp hlog
    simpa only [mul_comm] using (div_le_iff₀ hn).mp h
  have hzZ : z ∉ Z := by
    intro hzZ
    have := hd z hzZ
    simp at this
    linarith
  have hlogder := logDeriv_bound_after_removing_zeros f g Z (analyticOrderNatAt f)
    hroot (fun w _ => hfac w)
    (hg.differentiableOn.diffContOnCl_ball Set.Subset.rfl)
    (fun w hw => hgn w (ball_subset_closedBall hw)) hD hfrel hz hzZ
  have hN : (N : ℝ) ≤ D / Real.log (47 / 46) :=
    (inner_disk_multiplicity_bound Z hroot hf hf₀ hB hboundary).trans
      (div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num)))
  have hsum : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤ (N : ℝ) * (1 / δ) := by
    apply (norm_sum_le ..).trans
    rw [show (N : ℝ) = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) by simp [N], Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [norm_div, Complex.norm_natCast, mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (hd ρ hρ)
  have hK : 0 ≤ 1440 * Real.log 48 + 1 / δ := by positivity
  calc
    _ ≤ _ := norm_le_norm_sub_add (logDeriv f z) (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ))
    _ ≤ 1440 * (D + (N : ℝ) * Real.log 48) + N * (1 / δ) := add_le_add hlogder hsum
    _ = 1440 * D + (N : ℝ) * (1440 * Real.log 48 + 1 / δ) := by ring
    _ ≤ 1440 * D + (D / Real.log (47 / 46)) * (1440 * Real.log 48 + 1 / δ) := by gcongr
    _ = _ := by ring

lemma nonprincipal_LFunction_ne_zero_of_half_lt_re (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {z : ℂ} (hz : 1 / 2 < z.re) :
    χ.LFunction z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro h0
    have := hGRH q χ z (by linarith) h1 h0
    linarith
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (not_lt.mp h1)

lemma nonprincipal_grh_logDeriv_le (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz0 : 1 / 2 + δ ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖deriv χ.LFunction z / χ.LFunction z‖ ≤
      grhLogDerivConst δ * Real.log ((q : ℝ) * (2 + |z.im|)) := by
  let c : ℂ := ⟨3, z.im⟩
  let F (w : ℂ) := χ.LFunction (w + c)
  let U : ℝ := (q : ℝ) * (2 + |z.im|)
  let B := 128 * U
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hU : 2 ≤ U := calc
    (2 : ℝ) ≤ 2 + |z.im| := le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ U := le_mul_of_one_le_left (by positivity) hq1
  have hUpos : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hc : ‖c‖ ≤ 3 + |z.im| := by simpa [c] using Complex.norm_le_abs_re_add_abs_im c
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (47 / 16)) : ‖F w‖ ≤ B := by
    have hwN : ‖w‖ = 47 / 16 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hwre := (abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hwN)).1
    have hRe : 1 / 16 ≤ (w + c).re := by simp only [Complex.add_re, c]; linarith
    have hRepos : 0 < (w + c).re := by linarith
    have hnorm : ‖w + c‖ ≤ 4 * (2 + |z.im|) := by
      linarith [norm_add_le w c, abs_nonneg z.im]
    calc
      _ ≤ ‖w + c‖ * ((q : ℝ) + 1) / (w + c).re :=
        nonprincipal_LFunction_norm_le χ hχ (w + c) hRepos
      _ ≤ 32 * (q : ℝ) * ‖w + c‖ := by
        apply (div_le_iff₀ hRepos).mpr
        have h₁ := mul_le_mul_of_nonneg_right hRe (show 0 ≤ 32 * (q : ℝ) * ‖w + c‖ by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hq1 (norm_nonneg (w + c))
        linarith only [h₁, h₂]
      _ ≤ 32 * (q : ℝ) * (4 * (2 + |z.im|)) := by gcongr
      _ = B := by dsimp only [B, U]; ring
  have hlower : 1 / 2 ≤ ‖F 0‖ := by
    simpa only [F, zero_add] using (half_le_norm_LFunction_of_re_eq_three χ (s := c) rfl)
  have hFpos : 0 < ‖F 0‖ := by linarith
  have hratio : B / ‖F 0‖ ≤ 256 * U := by
    apply (div_le_iff₀ hFpos).mpr
    calc B = 256 * U * (1 / 2) := by dsimp only [B]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
  have hlog : Real.log (B / ‖F 0‖) ≤ 9 * Real.log U := by
    calc
      _ ≤ Real.log (256 * U) := Real.log_le_log (div_pos (by linarith) hFpos) hratio
      _ = 8 * Real.log 2 + Real.log U := by
        rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_mul (by norm_num) hUpos.ne', Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hU]
  have hFa : AnalyticOnNhd ℂ F (closedBall 0 (47 / 16)) := fun w _ =>
    ((χ.differentiable_LFunction hχ).comp (differentiable_id.add_const c)).analyticAt w
  have hz : ‖z - c‖ ≤ 11 / 4 := by
    have heq : z - c = ((z.re - 3 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist (ρ : ℂ) (hρ : ρ ∈ closedBall 0 (23 / 8)) (hzero : F ρ = 0) :
      δ ≤ ‖z - c - ρ‖ := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm ρ).trans (mem_closedBall_zero_iff.mp hρ))).1
    have hpos : 0 < (ρ + c).re := by simp only [Complex.add_re, c]; linarith
    have hlt : (ρ + c).re < 1 := by
      by_contra! h
      exact (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h) hzero
    rw [show z - c - ρ = z - (ρ + c) by ring]
    have hre2 := Complex.abs_re_le_norm (z - (ρ + c))
    rw [Complex.sub_re, hGRH q χ (ρ + c) hpos hlt hzero] at hre2
    exact (by linarith : δ ≤ z.re - 1 / 2).trans ((le_abs_self _).trans hre2)
  have hD : 0 < 9 * Real.log U := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hh := local_logDeriv_bound_of_distance F hFa (norm_pos_iff.mp hFpos)
    hB hD hδ hboundary hlog hz hdist
  have htrans : logDeriv F (z - c) = deriv χ.LFunction z / χ.LFunction z := by
    simp only [F, logDeriv_apply, deriv_comp_add_const, sub_add_cancel]
  rw [htrans] at hh
  have hlog_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hA : 0 ≤ 1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46) := by
    have h1 : 0 < Real.log (47 / 46) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  have hC_ge : (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 9 ≤
      grhLogDerivConst δ := by
    dsimp [grhLogDerivConst]
    linarith
  calc
    ‖deriv χ.LFunction z / χ.LFunction z‖
      ≤ (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * (9 * Real.log U) := hh
    _ = ((1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 9) * Real.log U := by ring
    _ ≤ grhLogDerivConst δ * Real.log U := mul_le_mul_of_nonneg_right hC_ge hlog_nn

/-! ## Regularized Zeta Function and Its GRH Log-Derivative Bound -/

/-- Entire-on-`ℂ \ {0}` regularization `(s - 1) * riemannZeta s`. -/
def zetaReg (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) * (Complex.Gammaℝ s)⁻¹

lemma zetaReg_analytic {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℂ zetaReg s := by
  have hd : DifferentiableOn ℂ zetaReg {z : ℂ | z ≠ 0} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold zetaReg
    exact (((differentiableAt_id.sub_const 1).mul
      ((differentiable_completedZeta₀ z).sub ((differentiableAt_const 1).div differentiableAt_id hz))).add_const 1).mul
      (Complex.differentiable_Gammaℝ_inv z)
  exact hd.analyticAt (isOpen_ne.mem_nhds hs)

lemma zetaReg_eq_mul_riemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    zetaReg s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
  unfold zetaReg
  have hs : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

private def fractMellin : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t : ℝ => ((Int.fract t : ℝ) : ℂ))

private lemma fractMellin_eq (s : ℂ) :
    mellin fractMellin (-s) =
      ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fractMellin t) =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;>
      simp [fractMellin, Set.indicator, ht, smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

private lemma integral_Ioi_cpow_neg {z : ℂ} (hz : 1 < z.re) :
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z) = (z - 1)⁻¹ := by
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (1 - z) / (1 - z)
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt F ((t : ℂ) ^ (-z)) t := by
    intro t ht
    have ht0 : 0 < t := by have : 1 ≤ t := ht; linarith
    have hcp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - z)) ((1 - z) * (t : ℂ) ^ (-z)) t := by
      have h1 := ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 - z) (Or.inl ht0)).comp_ofReal
      simpa [Function.comp_def, show (1 - z) - 1 = -z by ring] using h1
    convert hcp.div_const (1 - z) using 1
    field_simp [hz1]
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-z.re)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact ((continuousAt_cpow_const (a := (t : ℂ)) (b := -z) (Or.inl ht0)).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re]
  have htend : Tendsto F atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => t ^ (1 - z.re) / ‖1 - z‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (1 - z.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - z.re)) |>.congr (fun t => by congr 1; ring)
      simpa using h0.div_const ‖1 - z‖
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [F, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [F, Complex.ofReal_one, Complex.one_cpow]
  have hz1' : z - 1 ≠ 0 := by intro h; apply hz1; linear_combination -h
  field_simp [hz1, hz1']
  ring

private lemma zetaReg_eq_fract_integral {s : ℂ} (hs : 0 < s.re) :
    zetaReg s = s - s * (s - 1) *
      ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hbound (t : ℝ) : ‖fractMellin t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [fractMellin, Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    · simp [fractMellin, Set.indicator_of_notMem ht]
  have hmeas : Measurable fractMellin :=
    (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn fractMellin (Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro K _ hK
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have htop : fractMellin =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall (fun t => by simpa using hbound t)
  have hbot (b : ℝ) : fractMellin =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsm] with t ht
    simp [fractMellin, not_lt.mpr ht.le]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi
  have hrhs_an : AnalyticOnNhd ℂ (fun z : ℂ => z - z * (z - 1) * mellin fractMellin (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz)) (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (hm.comp z differentiableAt_id.neg))).differentiableWithinAt
  have hlhs_an : AnalyticOnNhd ℂ zetaReg U := fun z hz =>
    zetaReg_analytic (Complex.ne_zero_of_re_pos hz)
  have hagree : zetaReg =ᶠ[𝓝 (2 : ℂ)] fun z => z - z * (z - 1) * mellin fractMellin (-z) := by
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    change 1 < z.re at hz
    have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hz1 : z ≠ 1 := by intro h; subst h; simp at hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.zeta k : ℂ))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound 1
      refine Eventually.of_forall fun n => ?_
      have hsum : ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.zeta k : ℂ) = (n : ℂ) := by
        have h1 : ∀ k ∈ Finset.Icc 1 n, (ArithmeticFunction.zeta k : ℂ) = 1 := fun k hk => by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [ArithmeticFunction.zeta_apply, hk0]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
        simp
      rw [hsum, Complex.norm_natCast, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul]
    have hL := LSeries_eq_mul_integral (f := fun k => (ArithmeticFunction.zeta k : ℂ))
      (r := 1) (by norm_num) hz (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz) hO
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz] at hL
    have hfloor_int :
        (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.zeta k : ℂ)) * (t : ℂ) ^ (-(z + 1))) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) -
          ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) := by
        have hdom : IntegrableOn (fun t : ℝ => t ^ (-z.re)) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        refine hdom.mono' ?_ ?_
        · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
          intro t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          exact ((continuousAt_cpow_const (a := (t : ℂ)) (b := -z) (Or.inl ht0)).comp
            Complex.continuous_ofReal.continuousAt).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re]
      have hint2 : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
        have hdom : IntegrableOn (fun t : ℝ => t ^ (-(z.re + 1))) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        refine hdom.mono' ?_ ?_
        · have hm1 : Measurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp measurable_fract
          have hm2 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) (volume.restrict (Ioi (1 : ℝ))) := by
            apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
            intro t ht
            have ht0 : 0 < t := zero_lt_one.trans ht
            exact ((continuousAt_cpow_const (a := (t : ℂ)) (b := -(z + 1)) (Or.inl ht0)).comp
              Complex.continuous_ofReal.continuousAt).continuousWithinAt
          exact hm1.aestronglyMeasurable.mul hm2
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, Complex.add_re, Complex.one_re]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hsum : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.zeta k : ℂ) = (⌊t⌋₊ : ℂ) := by
        have h1 : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.zeta k : ℂ) = 1 := fun k hk => by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [ArithmeticFunction.zeta_apply, hk0]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
        simp
      rw [hsum]
      have hfl : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
        have h1 : (⌊t⌋₊ : ℝ) = (⌊t⌋ : ℝ) := by
          rw [← Int.cast_natCast, Int.natCast_floor_eq_floor ht0.le]
        linarith [Int.floor_add_fract t]
      have hflC : (⌊t⌋₊ : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
        exact_mod_cast hfl
      rw [hflC, sub_mul]
      congr 1
      have htp : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      calc
        (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (1 + -(z + 1)) := (Complex.cpow_add _ _ htp).symm
        _ = (t : ℂ) ^ (-z) := by congr 1; ring
    rw [zetaReg_eq_mul_riemannZeta hz0 hz1, hL, hfloor_int, integral_Ioi_cpow_neg hz, fractMellin_eq]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hsub]
  have hh := hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) hagree hs
  simpa only [fractMellin_eq] using hh

lemma zetaReg_one : zetaReg 1 = 1 := by
  have h := zetaReg_eq_fract_integral (s := (1 : ℂ)) (by norm_num)
  simpa using h

lemma riemannZeta_ne_zero_of_half_lt_re (hGRH : GRH) {z : ℂ} (hz : 1 / 2 < z.re)
    (_h1 : z ≠ 1) : riemannZeta z ≠ 0 := by
  intro h0
  by_cases hlt : z.re < 1
  · have hhalf := hGRH 1 (1 : DirichletCharacter ℂ 1) z (by linarith) hlt (by simpa using h0)
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hlt) h0

lemma zetaReg_ne_zero_of_half_lt_re (hGRH : GRH) {z : ℂ} (hz : 1 / 2 < z.re) :
    zetaReg z ≠ 0 := by
  by_cases hz1 : z = 1
  · rw [hz1, zetaReg_one]
    exact one_ne_zero
  · have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    rw [zetaReg_eq_mul_riemannZeta hz0 hz1]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_half_lt_re hGRH hz hz1)

lemma logDeriv_zetaReg_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaReg s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
  have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
  have heq : zetaReg =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz'
    exact zetaReg_eq_mul_riemannZeta hz'.1 hz'.2
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun z : ℂ => z - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs1) hz (differentiableAt_id.sub_const 1)
      (differentiableAt_riemannZeta hs1)]
  simp [logDeriv_apply]

private lemma norm_zetaReg_le_of_pos_re {s : ℂ} (hs : 0 < s.re) :
    ‖zetaReg s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaReg_eq_fract_integral hs]
  have hint_bd : ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
    have he : -(s.re + 1) < -1 := by linarith
    calc
      _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
        apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, Complex.add_re, Complex.one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
      _ = 1 / s.re := by
        rw [integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring]
        simp [div_eq_mul_inv]
  calc
    ‖s - s * (s - 1) * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ + ‖s * (s - 1) * ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by gcongr
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring

lemma zetaReg_grh_logDeriv_le (hGRH : GRH)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz0 : 1 / 2 + δ ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖logDeriv zetaReg z‖ ≤ grhLogDerivConst δ * Real.log (2 + |z.im|) := by
  let c : ℂ := ⟨3, z.im⟩
  let F (w : ℂ) := zetaReg (w + c)
  let U : ℝ := 2 + |z.im|
  let B : ℝ := 512 * U ^ 2
  have hU : 2 ≤ U := le_add_of_nonneg_right (abs_nonneg _)
  have hUpos : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith
  have hc : ‖c‖ ≤ 3 + |z.im| := by simpa [c] using Complex.norm_le_abs_re_add_abs_im c
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (47 / 16)) : ‖F w‖ ≤ B := by
    have hwN : ‖w‖ = 47 / 16 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hwre := (abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hwN)).1
    have hRe : 1 / 16 ≤ (w + c).re := by simp only [Complex.add_re, c]; linarith
    have hRepos : 0 < (w + c).re := by linarith
    have hnorm : ‖w + c‖ ≤ 4 * U := by
      dsimp only [U]
      linarith [norm_add_le w c, abs_nonneg z.im]
    have hnorm1 : ‖w + c - 1‖ ≤ 5 * U := by
      calc ‖w + c - 1‖ ≤ ‖w + c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w + c‖ + 1 := by simp
        _ ≤ 4 * U + U := by linarith
        _ = 5 * U := by ring
    have hinv : 1 / (w + c).re ≤ 16 := by
      rw [div_le_iff₀ hRepos]
      linarith
    calc
      ‖F w‖ ≤ ‖w + c‖ + ‖w + c‖ * ‖w + c - 1‖ / (w + c).re :=
        norm_zetaReg_le_of_pos_re hRepos
      _ = ‖w + c‖ + (‖w + c‖ * ‖w + c - 1‖) * (1 / (w + c).re) := by ring
      _ ≤ 4 * U + (4 * U * (5 * U)) * 16 := by
        have h1 : ‖w + c‖ * ‖w + c - 1‖ ≤ 4 * U * (5 * U) :=
          mul_le_mul hnorm hnorm1 (norm_nonneg _) (by positivity)
        have h2 : (‖w + c‖ * ‖w + c - 1‖) * (1 / (w + c).re) ≤ (4 * U * (5 * U)) * 16 :=
          mul_le_mul h1 hinv (by positivity) (by positivity)
        linarith
      _ ≤ B := by dsimp only [B]; nlinarith
  have hlower : 1 ≤ ‖F 0‖ := by
    have hc0 : c ≠ 0 := Complex.ne_zero_of_re_pos (by simp [c])
    have hc1 : c ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [c] at this
    have hzeta : (1 / 2 : ℝ) ≤ ‖riemannZeta c‖ := by
      have h := half_le_norm_LFunction_of_re_eq_three (1 : DirichletCharacter ℂ 1) (s := c) rfl
      simpa using h
    have hcsub : (2 : ℝ) ≤ ‖c - 1‖ := by
      have hre := Complex.abs_re_le_norm (c - 1)
      simp only [Complex.sub_re, Complex.one_re, c] at hre
      linarith [(le_abs_self (3 - 1 : ℝ)).trans hre]
    change 1 ≤ ‖zetaReg (0 + c)‖
    rw [zero_add, zetaReg_eq_mul_riemannZeta hc0 hc1, norm_mul]
    nlinarith
  have hFpos : 0 < ‖F 0‖ := by linarith
  have hratio : B / ‖F 0‖ ≤ 512 * U ^ 2 := by
    apply (div_le_iff₀ hFpos).mpr
    calc B = 512 * U ^ 2 * 1 := by dsimp only [B]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
  have hlog : Real.log (B / ‖F 0‖) ≤ 11 * Real.log U := by
    calc
      _ ≤ Real.log (512 * U ^ 2) := Real.log_le_log (div_pos (by linarith) hFpos) hratio
      _ = 9 * Real.log 2 + 2 * Real.log U := by
        rw [show (512 : ℝ) = 2 ^ 9 by norm_num,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hU]
  have hFa : AnalyticOnNhd ℂ F (closedBall 0 (47 / 16)) := by
    have hdiff_ball : DifferentiableOn ℂ F (ball (0 : ℂ) 3) := by
      intro w hw
      have hwN : ‖w‖ < 3 := mem_ball_zero_iff.mp hw
      have hwre := (abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt hwN)).1
      have hne0 : w + c ≠ 0 := Complex.ne_zero_of_re_pos (by simp only [Complex.add_re, c]; linarith)
      exact ((zetaReg_analytic hne0).differentiableAt.comp w (differentiableAt_id.add_const c)).differentiableWithinAt
    exact (hdiff_ball.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by norm_num))
  have hz : ‖z - c‖ ≤ 11 / 4 := by
    have heq : z - c = ((z.re - 3 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist (ρ : ℂ) (hρ : ρ ∈ closedBall 0 (23 / 8)) (hzero : F ρ = 0) :
      δ ≤ ‖z - c - ρ‖ := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm ρ).trans (mem_closedBall_zero_iff.mp hρ))).1
    have hpos : 0 < (ρ + c).re := by simp only [Complex.add_re, c]; linarith
    have hne0 : ρ + c ≠ 0 := Complex.ne_zero_of_re_pos hpos
    have hne1 : ρ + c ≠ 1 := by
      intro h1
      have : zetaReg (ρ + c) = 1 := by rw [h1, zetaReg_one]
      exact one_ne_zero (this.symm.trans hzero)
    have hz0' : riemannZeta (ρ + c) = 0 := by
      have hm : (ρ + c - 1) * riemannZeta (ρ + c) = 0 := by
        rw [← zetaReg_eq_mul_riemannZeta hne0 hne1]
        exact hzero
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne1)
    have hlt : (ρ + c).re < 1 := by
      by_contra! h
      exact riemannZeta_ne_zero_of_one_le_re h hz0'
    rw [show z - c - ρ = z - (ρ + c) by ring]
    have hre2 := Complex.abs_re_le_norm (z - (ρ + c))
    rw [Complex.sub_re, hGRH 1 (1 : DirichletCharacter ℂ 1) (ρ + c) hpos hlt (by simpa using hz0')] at hre2
    exact (by linarith : δ ≤ z.re - 1 / 2).trans ((le_abs_self _).trans hre2)
  have hD : 0 < 11 * Real.log U := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hh := local_logDeriv_bound_of_distance F hFa (norm_pos_iff.mp hFpos)
    hB hD hδ hboundary hlog hz hdist
  have htrans : logDeriv F (z - c) = logDeriv zetaReg z := by
    simp only [F, logDeriv_apply, deriv_comp_add_const, sub_add_cancel]
  rw [htrans] at hh
  have hlog_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hC_ge : (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 11 ≤
      grhLogDerivConst δ := by
    dsimp [grhLogDerivConst]
    linarith
  calc
    ‖logDeriv zetaReg z‖
      ≤ (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * (11 * Real.log U) := hh
    _ = ((1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 11) * Real.log U := by ring
    _ ≤ grhLogDerivConst δ * Real.log U := mul_le_mul_of_nonneg_right hC_ge hlog_nn

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
