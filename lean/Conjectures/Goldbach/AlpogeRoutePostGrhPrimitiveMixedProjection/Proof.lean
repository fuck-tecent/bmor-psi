import Mathlib

namespace AlpogeRoutePostGrhPrimitiveMixedProjectionAux

open Complex Real Set Filter MeasureTheory Metric MeromorphicOn ArithmeticFunction
open scoped BigOperators Topology Classical

/-! ### Section 1: Explicit GRH log-derivative bound for nonprincipal characters -/

private noncomputable def Cconst (δ : ℝ) : ℝ :=
  (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 11 + 8

private noncomputable def Ebound (q : ℕ) (η δ X y : ℝ) : ℝ :=
  4 * Cconst δ / (η - δ) * X ^ (-(η - δ)) * (Real.log ((q : ℝ) * (2 + |y|)) + 2)

private noncomputable def acoeff (s : ℂ) (X : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * ((1 - (n : ℝ) / X : ℝ) : ℂ)

private noncomputable def Dlog (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  deriv χ.LFunction s / χ.LFunction s

private lemma Cconst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < Cconst δ := by
  have h1 : 0 < Real.log (47 / 46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  dsimp [Cconst]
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

private lemma char_partial_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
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

private noncomputable def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)

private lemma charSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (charSum χ) :=
  (measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor

private noncomputable def charMellin {q : ℕ} (χ : DirichletCharacter ℂ q) :=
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

private lemma nonprincipal_LFunction_eq_partial_integral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  let F := charMellin χ
  have hbound (t : ℝ) : ‖F t‖ ≤ (q : ℝ) + 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simpa [F, charMellin, Set.indicator_of_mem ht, charSum] using char_partial_norm χ hne ⌊t⌋₊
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
      exact Eventually.of_forall (fun n => by simpa using char_partial_norm χ hne n)
    rw [show F = charMellin χ from rfl, charMellin_eq, χ.LFunction_eq_LSeries hz]
    exact LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hz) (χ.LSeriesSummable_of_one_lt_re hz) hO
  have hh := hχ.eqOn_of_preconnected_of_eventuallyEq hd (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) hagree hs
  simpa only [F, charMellin_eq, charSum] using hh

private lemma nonprincipal_LFunction_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * ((q : ℝ) + 1) / s.re := by
  rw [nonprincipal_LFunction_eq_partial_integral χ hne s hs, norm_mul, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), ((q : ℝ) + 1) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul ((q : ℝ) + 1))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
      simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
      exact mul_le_mul_of_nonneg_right (char_partial_norm χ hne _) (Real.rpow_nonneg ht'.le _)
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

private lemma nonprincipal_strip_logDeriv_of_separation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ)
    (hs₀ : 1 / 4 ≤ s.re) (hs₁ : s.re ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → δ ≤ ‖s - ρ‖) :
    ‖logDeriv χ.LFunction s‖ ≤
      (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) *
      (9 * Real.log ((q : ℝ) * (2 + |s.im|))) := by
  let c : ℂ := ⟨3, s.im⟩
  let F (w : ℂ) := χ.LFunction (w + c)
  let U : ℝ := (q : ℝ) * (2 + |s.im|)
  let B := 128 * U
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hU : 2 ≤ U := calc
    (2 : ℝ) ≤ 2 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ U := le_mul_of_one_le_left (by positivity) hq
  have hUpos : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hc : ‖c‖ ≤ 3 + |s.im| := by simpa [c] using Complex.norm_le_abs_re_add_abs_im c
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 (47 / 16)) : ‖F w‖ ≤ B := by
    have hwN : ‖w‖ = 47 / 16 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hwre := (abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hwN)).1
    have hRe : 1 / 16 ≤ (w + c).re := by simp only [Complex.add_re, c]; linarith
    have hRepos : 0 < (w + c).re := by linarith
    have hnorm : ‖w + c‖ ≤ 4 * (2 + |s.im|) := by
      linarith [norm_add_le w c, abs_nonneg s.im]
    calc
      _ ≤ ‖w + c‖ * ((q : ℝ) + 1) / (w + c).re :=
        nonprincipal_LFunction_norm_le χ hχ (w + c) hRepos
      _ ≤ 32 * (q : ℝ) * ‖w + c‖ := by
        apply (div_le_iff₀ hRepos).mpr
        have h₁ := mul_le_mul_of_nonneg_right hRe (show 0 ≤ 32 * (q : ℝ) * ‖w + c‖ by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hq (norm_nonneg (w + c))
        linarith only [h₁, h₂]
      _ ≤ 32 * (q : ℝ) * (4 * (2 + |s.im|)) := by gcongr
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
  have hz : ‖s - c‖ ≤ 11 / 4 := by
    have heq : s - c = ((s.re - 3 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist (ρ : ℂ) (hρ : ρ ∈ closedBall 0 (23 / 8)) (hzero : F ρ = 0) :
      δ ≤ ‖s - c - ρ‖ := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm ρ).trans (mem_closedBall_zero_iff.mp hρ))).1
    have hpos : 0 < (ρ + c).re := by simp only [Complex.add_re, c]; linarith
    have hlt : (ρ + c).re < 1 := by
      by_contra! h
      exact (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h) hzero
    rw [show s - c - ρ = s - (ρ + c) by ring]
    exact hsep _ hpos hlt hzero
  have hD : 0 < 9 * Real.log U := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hh := local_logDeriv_bound_of_distance F hFa (norm_pos_iff.mp hFpos)
    hB hD hδ hboundary hlog hz hdist
  have htrans : logDeriv F (s - c) = logDeriv χ.LFunction s := by
    simp only [F, logDeriv_apply, deriv_comp_add_const, sub_add_cancel]
  rwa [htrans] at hh

private lemma nonprincipal_grh_logDeriv_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz0 : 1 / 2 + δ ≤ z.re) (hz1 : z.re ≤ 2) :
    ‖Dlog q χ z‖ ≤ Cconst δ * Real.log ((q : ℝ) * (2 + |z.im|)) := by
  have hsep : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → δ ≤ ‖z - ρ‖ := by
    intro ρ h0 h1 hL
    have hre := Complex.abs_re_le_norm (z - ρ)
    rw [Complex.sub_re, hGRH ρ h0 h1 hL] at hre
    exact (by linarith : δ ≤ z.re - 1 / 2).trans ((le_abs_self _).trans hre)
  have hld := nonprincipal_strip_logDeriv_of_separation χ hχ z (by linarith) hz1 hδ hsep
  rw [logDeriv_apply] at hld
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |z.im|)) := by
    apply Real.log_nonneg
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [abs_nonneg z.im]
  have hA : 0 ≤ 1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46) := by
    have h1 : 0 < Real.log (47 / 46) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  have hC_ge : (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 9 ≤ Cconst δ := by
    dsimp [Cconst]
    linarith
  calc
    ‖Dlog q χ z‖ ≤ (1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) *
        (9 * Real.log ((q : ℝ) * (2 + |z.im|))) := hld
    _ = ((1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)) * 9) *
          Real.log ((q : ℝ) * (2 + |z.im|)) := by ring
    _ ≤ Cconst δ * Real.log ((q : ℝ) * (2 + |z.im|)) :=
          mul_le_mul_of_nonneg_right hC_ge hlog_nn

private lemma primitive_ne_one_of_three_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = q := hprim
  rw [h1, DirichletCharacter.conductor_one] at hc
  omega

private lemma nonprincipal_LFunction_ne_zero_of_half_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {z : ℂ} (hz : 1 / 2 < z.re) : χ.LFunction z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro h0
    have := hGRH z (by linarith) h1 h0
    linarith
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (not_lt.mp h1)

/-! ### Section 2: Primitive character orthogonality via Mobius inversion -/

private lemma prim_char_sum_eq_K {q : ℕ} [NeZero q] (m n : ℕ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
      χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q)) =
    if (m * n).Coprime q then
      ∑ d ∈ q.divisors.filter (fun d => d ∣ m + n),
        (d.totient : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
    else 0 := by
  classical
  split_ifs with hcop
  · have hm : m.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).1
    have hn : n.Coprime q := (Nat.coprime_mul_iff_left.mp hcop).2
    let u : ∀ d : ℕ, d ∣ q → (ZMod d)ˣ := fun d hd =>
      (-1 : (ZMod d)ˣ) * ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) *
        (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹
    have hu_map : ∀ {c d : ℕ} (hcd : c ∣ d) (hd : d ∣ q),
        ZMod.unitsMap hcd (u d hd) = u c (hcd.trans hd) := by
      intro c d hcd hd
      have h1 : ZMod.unitsMap hcd (-1 : (ZMod d)ˣ) = (-1 : (ZMod c)ˣ) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
        have hm1 := map_neg (ZMod.castHom hcd (ZMod c)) (1 : ZMod d)
        rw [map_one] at hm1
        simpa [ZMod.castHom_apply] using hm1
      have h2 : ZMod.unitsMap hcd (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd)) =
          ZMod.unitOfCoprime m (hm.coprime_dvd_right (hcd.trans hd)) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
      have h3 : ZMod.unitsMap hcd (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)) =
          ZMod.unitOfCoprime n (hn.coprime_dvd_right (hcd.trans hd)) := by
        apply Units.ext
        rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hcd]
      simp only [u, map_mul, map_inv, h1, h2, h3]
    have hu_eval : ∀ {d : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ d),
        χ (-1 : ZMod d) * χ (m : ZMod d) * (χ⁻¹) (n : ZMod d) = χ (u d hd : ZMod d) := by
      intro d hd χ
      have hn_unit : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hn.coprime_dvd_right hd)
      have hinv : (χ⁻¹) (n : ZMod d) =
          χ (((ZMod.unitOfCoprime n (hn.coprime_dvd_right hd))⁻¹ : (ZMod d)ˣ) : ZMod d) := by
        have hcoe : (n : ZMod d) = (ZMod.unitOfCoprime n (hn.coprime_dvd_right hd) : ZMod d) := by
          rw [ZMod.coe_unitOfCoprime]
        rw [hcoe, MulChar.inv_apply, Ring.inverse_unit]
      rw [hinv, show (m : ZMod d) = (ZMod.unitOfCoprime m (hm.coprime_dvd_right hd) : ZMod d) from
        (ZMod.coe_unitOfCoprime _ _).symm,
        show (-1 : ZMod d) = ((-1 : (ZMod d)ˣ) : ZMod d) by simp,
        ← map_mul, ← map_mul]
      rfl
    have hu_one_iff : ∀ {d : ℕ} (hd : d ∣ q), ((u d hd : ZMod d) = 1) ↔ d ∣ m + n := by
      intro d hd
      set un : (ZMod d)ˣ := ZMod.unitOfCoprime n (hn.coprime_dvd_right hd)
      have hun_val : (un : ZMod d) = (n : ZMod d) := ZMod.coe_unitOfCoprime _ _
      have hu_val : (u d hd : ZMod d) = (-(m : ZMod d)) * (un⁻¹ : (ZMod d)ˣ) := by
        simp [u, un, ZMod.coe_unitOfCoprime]
      rw [hu_val]
      constructor
      · intro h
        have hmul := congrArg (fun x : ZMod d => x * (un : ZMod d)) h
        rw [mul_assoc, Units.inv_mul, mul_one, one_mul, hun_val] at hmul
        have hsum : ((m + n : ℕ) : ZMod d) = 0 := by
          rw [Nat.cast_add, ← hmul, add_neg_cancel]
        exact (ZMod.natCast_eq_zero_iff (m + n) d).mp hsum
      · intro hdvd
        have hsum : ((m + n : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (m + n) d).mpr hdvd
        have hmn : -(m : ZMod d) = (n : ZMod d) := by
          rw [Nat.cast_add] at hsum
          linear_combination -hsum
        rw [hmn, ← hun_val, Units.mul_inv]
    let f : ℕ → ℂ := fun d =>
      if hd : d ∣ q then
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
          χ (u d hd : ZMod d)
      else 0
    let g : ℕ → ℂ := fun d =>
      if hd : d ∣ q then
        ∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)
      else 0
    have hsum_fg : ∀ d > 0, d ∈ {k : ℕ | k ∣ q} → ∑ c ∈ d.divisors, f c = g d := by
      intro d _ hd
      change d ∣ q at hd
      have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd⟩
      simp only [g, dite_eq_left hd]
      have hpart :
          (∑ χ : DirichletCharacter ℂ d, χ (u d hd : ZMod d)) =
            ∑ c ∈ d.divisors, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = c),
              χ (u d hd : ZMod d) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩) _
      rw [hpart]
      apply Finset.sum_congr rfl
      intro c hc_mem
      have hcd : c ∣ d := (Nat.mem_divisors.mp hc_mem).1
      have hc : c ∣ q := hcd.trans hd
      have : NeZero c := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne d) hcd⟩
      simp only [f, dite_eq_left hc]
      refine Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hcd ψ) ?_ ?_ ?_ ?_
      · intro ψ hψ
        have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [DirichletCharacter.conductor_changeLevel ψ hcd]
        exact hprim
      · intro ψ₁ _ ψ₂ _ heq
        exact DirichletCharacter.changeLevel_injective hcd heq
      · intro χ hχ
        have hcon : χ.conductor = c := (Finset.mem_filter.mp hχ).2
        have hcc : χ.conductor ∣ c := dvd_of_eq hcon
        let ψ : DirichletCharacter ℂ c := DirichletCharacter.changeLevel hcc χ.primitiveCharacter
        refine ⟨ψ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          show ψ.conductor = c
          rw [DirichletCharacter.conductor_changeLevel χ.primitiveCharacter hcc]
          have hp := χ.primitiveCharacter_isPrimitive
          rw [DirichletCharacter.isPrimitive_def] at hp
          rw [hp, hcon]
        · dsimp only [ψ]
          rw [← DirichletCharacter.changeLevel_trans χ.primitiveCharacter hcc hcd]
          exact χ.changeLevel_primitiveCharacter
      · intro ψ _
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hcd (u d hd),
          ← ZMod.unitsMap_val hcd (u d hd), hu_map hcd hd]
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {k : ℕ | k ∣ q}
      (fun _ _ h1 h2 => h1.trans h2)).mp hsum_fg q (Nat.pos_of_ne_zero (NeZero.ne q)) (dvd_refl q)
    have hfq : f q = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q) := by
      simp only [f, dite_eq_left (dvd_refl q)]
      apply Finset.sum_congr rfl
      intro χ _
      exact (hu_eval (dvd_refl q) χ).symm
    rw [← hfq, ← hmob]
    have hanti :
        (∑ x ∈ q.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * g x.2) =
          ∑ d ∈ q.divisors, g d * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have hmem := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hmem.1.symm⟩, hmem.2⟩
      · intro x hx y hy hxy
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hy' := Nat.mem_divisorsAntidiagonal.mp hy
        have hpos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero]))
        have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos (by rw [hx'.1, ← hy'.1, hxy])
        exact Prod.ext hfst hxy
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        refine ⟨(q / d, d), ?_, rfl⟩
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hd'.1, hd'.2⟩
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hpos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero]))
        have hdiv : q / x.2 = x.1 := by
          rw [← hx'.1, Nat.mul_div_cancel x.1 hpos]
        rw [hdiv, mul_comm]
    rw [hanti]
    have hg_eval : ∀ d ∈ q.divisors,
        g d * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) =
          if d ∣ m + n then (d.totient : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0 := by
      intro d hd_mem
      have hd : d ∣ q := (Nat.mem_divisors.mp hd_mem).1
      have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hd⟩
      simp only [g, dite_eq_left hd, DirichletCharacter.sum_characters_eq ℂ (u d hd : ZMod d),
        hu_one_iff hd]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hg_eval, ← Finset.sum_filter]
  · apply Finset.sum_eq_zero
    intro χ _
    have hnot : ¬ (m.Coprime q ∧ n.Coprime q) := by
      rwa [← Nat.coprime_mul_iff_left]
    rw [not_and_or] at hnot
    rcases hnot with hm | hn
    · have hnu : ¬ IsUnit (m : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit χ hnu, mul_zero, zero_mul]
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit (χ⁻¹) hnu, mul_zero]

/-! ### Section 3: Riesz-mean Mellin inversion and rational vertical integrals -/

private noncomputable def rieszKernel : ℝ → ℂ :=
  (Ioc 0 1).indicator (fun t => 1 - (t : ℂ))

private lemma hasMellin_rieszKernel {s : ℂ} (hs : 0 < s.re) :
    HasMellin rieszKernel s (1 / (s * (s + 1))) := by
  have h₀ := hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0 < s.re + (1 : ℂ).re)
  have hh := hasMellin_sub h₀.1 h₁.1
  rw [h₀.2, h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1 : ℂ)) t -
      (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t) = rieszKernel := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [rieszKernel, ht]
  rw [he] at hh
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rwa [heval] at hh

private lemma rieszKernel_eq_max {x : ℝ} (hx : 0 < x) :
    rieszKernel x = ((max (1 - x) 0 : ℝ) : ℂ) := by
  by_cases hx1 : x ≤ 1
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1]
  · simp [rieszKernel, Set.mem_Ioc, hx, hx1, max_eq_right (by linarith : 1 - x ≤ (0 : ℝ))]

private lemma rieszKernel_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt rieszKernel x := by
  have he : rieszKernel =ᶠ[𝓝 x] (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact rieszKernel_eq_max hy
  exact (show ContinuousAt (fun y : ℝ => ((max (1 - y) 0 : ℝ) : ℂ)) x by fun_prop).congr he.symm

private lemma rieszDenominator_bound {s : ℂ} (hs : 1 ≤ s.re) :
    ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2) := by
  have ha : 1 ≤ ‖s‖ := hs.trans (Complex.re_le_norm s)
  have hb : 1 ≤ ‖s + 1‖ := by have h := Complex.re_le_norm (s + 1); simp at h; linarith
  have hai : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hbi : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hp : 1 ≤ ‖s‖ * ‖s + 1‖ := one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div, norm_one, norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (by positivity : 0 < 1 + s.im ^ 2)).mpr
  nlinarith

private lemma rieszDenominator_verticalIntegrable {σ : ℝ} (hσ : 1 ≤ σ) :
    VerticalIntegrable (fun s : ℂ => 1 / (s * (s + 1))) σ := by
  have hne (t : ℝ) : (σ : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne1 (t : ℝ) : (σ : ℂ) + (t : ℂ) * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hlin : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden : Continuous (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) :=
    hlin.mul (hlin.add continuous_const)
  have hm : Continuous (fun t : ℝ => (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
    have hinv : Continuous (fun t : ℝ => (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))⁻¹) :=
      hden.inv₀ (fun t => mul_ne_zero (hne t) (hne1 t))
    simpa only [one_div] using hinv
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
  have hb := rieszDenominator_bound (s := (σ : ℂ) + (t : ℂ) * I) (by rw [hre]; exact hσ)
  rw [him, div_eq_mul_inv] at hb
  exact hb

private lemma rieszKernel_mellinInv {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ (fun s : ℂ => 1 / (s * (s + 1))) x = rieszKernel x := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hm (t : ℝ) : mellin rieszKernel (σ + t * I) = 1 / ((σ + t * I) * (σ + t * I + 1)) :=
    (hasMellin_rieszKernel (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin rieszKernel) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact rieszDenominator_verticalIntegrable hσ
  rw [← mellinInv_mellin_eq σ rieszKernel hx (hasMellin_rieszKernel (by simpa using hσ0)).1 hF
    (rieszKernel_continuousAt hx)]
  simp only [mellinInv, hm]

private lemma mellinInv_term_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n / (s * (s + 1))) y =
      if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * y) := by
  by_cases hn : n = 0
  · simp [hn, mellinInv]
  rw [ite_eq_right hn]
  have hi := rieszKernel_mellinInv hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [← hi]
  simp only [mellinInv, LSeries.term_of_ne_zero hn, smul_eq_mul, Complex.real_smul]
  rw [mul_left_comm (a n) ((1 / (2 * π) : ℝ) : ℂ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg]
  ring

private lemma riesz_inverse_integrand_norm {σ y : ℝ} (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) * (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖ =
      (y ^ (-σ) * ‖LSeries.term a (σ : ℂ) n‖) * ‖1 / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))‖ := by
  simp only [norm_mul, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero, LSeries.norm_term_eq]
  ring

private lemma riesz_inverse_integrand_summable {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    (∀ n : ℕ, Integrable (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ, ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
    have hz (t : ℝ) : (σ : ℂ) + t * I ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hz1 (t : ℝ) : (σ : ℂ) + t * I + 1 ≠ 0 := by
      intro hh; have := congrArg Complex.re hh; simp at this; linarith
    have hd : Continuous (fun t : ℝ => ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ : ℂ) + t * I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n = 0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0 : ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ : ℂ) + t * I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y : ℂ) ^ (-((σ : ℂ) + t * I)) *
      (LSeries.term a ((σ : ℂ) + t * I) n / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))‖) := by
    simp_rw [riesz_inverse_integrand_norm hy]
    exact (rieszDenominator_verticalIntegrable hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
  simp_rw [riesz_inverse_integrand_norm hy, integral_const_mul]
  exact (ha.norm.mul_left (y ^ (-σ))).mul_right _

private lemma mellinInv_LSeries_riesz {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) y =
      ∑' n : ℕ, if n = 0 then 0 else a n * rieszKernel ((n : ℝ) * y) := by
  obtain ⟨hi, hs⟩ := riesz_inverse_integrand_summable hσ hy a ha
  have he := integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  simp only [LSeries, ← tsum_div_const, ← tsum_mul_left]
  rw [← he, ← tsum_mul_left]
  apply tsum_congr
  intro n
  exact mellinInv_term_riesz hσ hy a n

private lemma rieszSum_mellinInv_Icc {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (a : ℕ → ℂ) (ha : LSeriesSummable a (σ : ℂ)) :
    mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  classical
  rw [mellinInv_LSeries_riesz hσ (one_div_pos.mpr hx) a ha]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hn0' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0 < (n : ℝ) * (1 / x) := mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n : ℝ) * (1 / x) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [ite_eq_right hn0, rieszKernel,
      Set.indicator_of_mem (show (n : ℝ) * (1 / x) ∈ Ioc (0 : ℝ) 1 from ⟨hm0, hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnx : x < (n : ℝ) := by
      have hnot : ¬ n ≤ ⌊x⌋₊ := by
        intro h
        exact hn (Finset.mem_Icc.mpr ⟨by omega, h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬ (n : ℝ) * (1 / x) ≤ 1 := by
      rw [mul_one_div]
      exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [ite_eq_right hn0, rieszKernel,
      Set.indicator_of_notMem (show (n : ℝ) * (1 / x) ∉ Ioc (0 : ℝ) 1 from fun h => hm1 h.2),
      mul_zero]

private lemma integral_cauchy_real {c : ℝ} (hc : 0 < c) :
    (∫ u : ℝ, c / (c ^ 2 + u ^ 2)) = Real.pi := by
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ => c / (c ^ 2 + u ^ 2)) c
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hsub
  have hfun : (fun x : ℝ => c / (c ^ 2 + (c * x) ^ 2)) =
      fun x : ℝ => c⁻¹ * (1 + x ^ 2)⁻¹ := by
    funext x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    field_simp [hc.ne', hpos.ne']
  rw [hfun, integral_const_mul, integral_univ_inv_one_add_sq] at hsub
  exact (mul_left_cancel₀ (inv_ne_zero hc.ne') hsub).symm

private lemma integrable_cauchy_real {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => c / (c ^ 2 + u ^ 2)) := by
  have hcomp : Integrable (fun u : ℝ => (1 + (c⁻¹ * u) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  have heq : (fun u : ℝ => c / (c ^ 2 + u ^ 2)) =
      fun u : ℝ => c⁻¹ * (1 + (c⁻¹ * u) ^ 2)⁻¹ := by
    funext u
    have hpos1 : 0 < c ^ 2 + u ^ 2 := by positivity
    have hpos2 : 0 < 1 + (c⁻¹ * u) ^ 2 := by positivity
    field_simp [hc.ne', hpos1.ne', hpos2.ne']
  rw [heq]
  exact hcomp.const_mul c⁻¹

private lemma integral_rieszDenom_right :
    (∫ u : ℝ, (1 : ℂ) / (((1 : ℂ) + (u : ℂ) * I) * ((1 : ℂ) + (u : ℂ) * I + 1))) = 0 := by
  have hm := rieszKernel_mellinInv (σ := 1) (x := 1) le_rfl zero_lt_one
  have hr1 : rieszKernel 1 = 0 := by simp [rieszKernel]
  rw [hr1] at hm
  simp only [mellinInv, Complex.ofReal_one, Complex.one_cpow, one_mul, smul_eq_mul,
    Complex.real_smul] at hm
  have hpi : ((1 / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp hm).resolve_left hpi

private lemma integral_rieszDenom_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ u : ℝ, (1 : ℂ) / (((-a : ℝ) : ℂ) + (u : ℂ) * I) / ((((-a : ℝ) : ℂ) + (u : ℂ) * I) + 1)) =
      -((2 * Real.pi : ℝ) : ℂ) := by
  set b : ℝ := 1 - a
  have hb0 : 0 < b := sub_pos.mpr ha1
  let rePart : ℝ → ℝ := fun u => -(a / (a ^ 2 + u ^ 2)) - b / (b ^ 2 + u ^ 2)
  let imPart : ℝ → ℝ := fun u => u * (a ^ 2 - b ^ 2) / ((a ^ 2 + u ^ 2) * (b ^ 2 + u ^ 2))
  have hsplit : ∀ u : ℝ,
      (1 : ℂ) / (((-a : ℝ) : ℂ) + (u : ℂ) * I) / ((((-a : ℝ) : ℂ) + (u : ℂ) * I) + 1) =
        (rePart u : ℂ) + (imPart u : ℂ) * I := by
    intro u
    have ha_ne : (((-a : ℝ) : ℂ) + (u : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hb_eq : (((-a : ℝ) : ℂ) + (u : ℂ) * I) + 1 = (b : ℂ) + (u : ℂ) * I := by
      dsimp only [b]; push_cast; ring
    have hb_ne : (b : ℂ) + (u : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hda : (a ^ 2 + u ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (show a ^ 2 + u ^ 2 ≠ 0 by positivity)
    have hdb : (b ^ 2 + u ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (show b ^ 2 + u ^ 2 ≠ 0 by positivity)
    have hpf : (1 : ℂ) / (((-a : ℝ) : ℂ) + (u : ℂ) * I) / ((((-a : ℝ) : ℂ) + (u : ℂ) * I) + 1) =
        (1 : ℂ) / (((-a : ℝ) : ℂ) + (u : ℂ) * I) - (1 : ℂ) / ((b : ℂ) + (u : ℂ) * I) := by
      rw [hb_eq]
      field_simp [ha_ne, hb_ne]
      dsimp only [b]; push_cast; ring
    have h1 : (1 : ℂ) / (((-a : ℝ) : ℂ) + (u : ℂ) * I) =
        (((-a : ℝ) : ℂ) - (u : ℂ) * I) / ((a : ℂ) ^ 2 + (u : ℂ) ^ 2) := by
      field_simp [ha_ne, hda]
      push_cast; ring_nf; simp [Complex.I_sq]
    have h2 : (1 : ℂ) / ((b : ℂ) + (u : ℂ) * I) =
        ((b : ℂ) - (u : ℂ) * I) / ((b : ℂ) ^ 2 + (u : ℂ) ^ 2) := by
      field_simp [hb_ne, hdb]
      ring_nf; simp [Complex.I_sq]
    rw [hpf, h1, h2]
    dsimp only [rePart, imPart]
    push_cast
    field_simp [hda, hdb]
    ring
  have hre_int : Integrable rePart :=
    (integrable_cauchy_real ha0).neg.sub (integrable_cauchy_real hb0)
  have him_cont : Continuous imPart := by
    refine (continuous_id.mul continuous_const).div
      ((continuous_const.add (continuous_pow 2)).mul (continuous_const.add (continuous_pow 2))) ?_
    intro u
    exact mul_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha0) (sq_nonneg u)))
      (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb0) (sq_nonneg u)))
  have him_int : Integrable imPart := by
    have hdom : Integrable (fun u : ℝ => (|a ^ 2 - b ^ 2| / (2 * b * a)) * (a / (a ^ 2 + u ^ 2))) :=
      (integrable_cauchy_real ha0).const_mul _
    apply hdom.mono' him_cont.aestronglyMeasurable
    filter_upwards [] with u
    rw [Real.norm_eq_abs]
    dsimp only [imPart]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (show 0 < a ^ 2 + u ^ 2 by positivity),
      abs_of_pos (show 0 < b ^ 2 + u ^ 2 by positivity)]
    have ham : 2 * b * |u| ≤ b ^ 2 + u ^ 2 := by
      have hsq : 0 ≤ (b - |u|) ^ 2 := sq_nonneg _
      have hxu : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith
    have h1 : |u| / (b ^ 2 + u ^ 2) ≤ 1 / (2 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hda_pos : 0 < a ^ 2 + u ^ 2 := by positivity
    have hdb_pos : 0 < b ^ 2 + u ^ 2 := by positivity
    calc
      |u| * |a ^ 2 - b ^ 2| / ((a ^ 2 + u ^ 2) * (b ^ 2 + u ^ 2))
          = |a ^ 2 - b ^ 2| * (|u| / (b ^ 2 + u ^ 2)) / (a ^ 2 + u ^ 2) := by
            field_simp [hda_pos.ne', hdb_pos.ne']
      _ ≤ |a ^ 2 - b ^ 2| * (1 / (2 * b)) / (a ^ 2 + u ^ 2) := by
            gcongr
      _ = |a ^ 2 - b ^ 2| / (2 * b * a) * (a / (a ^ 2 + u ^ 2)) := by
            field_simp [ha0.ne', hb0.ne', hda_pos.ne']
  have him_zero : (∫ u : ℝ, imPart u) = 0 := by
    have hneg := Measure.integral_comp_mul_left imPart (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    have hodd : (fun u : ℝ => imPart (-u)) = fun u : ℝ => -imPart u := by
      funext u; dsimp only [imPart]; ring
    rw [hodd, integral_neg] at hneg
    linarith
  have hre_val : (∫ u : ℝ, rePart u) = -(2 * Real.pi) := by
    have hneg_int : Integrable (fun u : ℝ => -(a / (a ^ 2 + u ^ 2))) :=
      (integrable_cauchy_real ha0).neg
    dsimp only [rePart]
    rw [integral_sub hneg_int (integrable_cauchy_real hb0),
      integral_neg, integral_cauchy_real ha0, integral_cauchy_real hb0]
    ring
  simp_rw [hsplit]
  have hre_c : Integrable (fun u : ℝ => (rePart u : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hre_int
  have him_c : Integrable (fun u : ℝ => (imPart u : ℂ) * I) :=
    (Complex.ofRealCLM.integrable_comp him_int).mul_const I
  have hre_comm : (∫ u : ℝ, (rePart u : ℂ)) = ((∫ u : ℝ, rePart u : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hre_int
  have him_comm : (∫ u : ℝ, (imPart u : ℂ)) = ((∫ u : ℝ, imPart u : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm him_int
  rw [integral_add hre_c him_c, integral_mul_const, hre_comm, him_comm, hre_val, him_zero]
  simp

/-! ### Section 4: Contour shift and explicit Riesz truncation error bound -/

private lemma log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have h1 : 1 + Real.sqrt t ≤ Real.exp (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.sqrt t)]
  have h2 : 1 + t ≤ (1 + Real.sqrt t) ^ 2 := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    nlinarith [Real.sqrt_nonneg t]
  have h3 : 1 + t ≤ Real.exp (2 * Real.sqrt t) := by
    calc
      1 + t ≤ (1 + Real.sqrt t) ^ 2 := h2
      _ ≤ (Real.exp (Real.sqrt t)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * Real.sqrt t) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h3

private lemma log_shift_bound {q : ℕ} (hq : 3 ≤ q) (y u : ℝ) :
    Real.log ((q : ℝ) * (2 + |y + u|)) ≤
      Real.log ((q : ℝ) * (2 + |y|)) + Real.log (1 + |u|) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : 0 < (q : ℝ) * (2 + |y + u|) := by positivity
  have h2 : 0 < (q : ℝ) * (2 + |y|) := by positivity
  have h3 : 0 < 1 + |u| := by positivity
  have hmul : (q : ℝ) * (2 + |y + u|) ≤ (q : ℝ) * (2 + |y|) * (1 + |u|) := by
    have habs : |y + u| ≤ |y| + |u| := abs_add_le y u
    have hbase : 2 + |y + u| ≤ (2 + |y|) * (1 + |u|) := by
      nlinarith [abs_nonneg y, abs_nonneg u]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbase hq_pos.le
  calc
    Real.log ((q : ℝ) * (2 + |y + u|))
        ≤ Real.log ((q : ℝ) * (2 + |y|) * (1 + |u|)) := Real.log_le_log h1 hmul
    _ = Real.log ((q : ℝ) * (2 + |y|)) + Real.log (1 + |u|) :=
          Real.log_mul h2.ne' h3.ne'

private lemma integral_rpow_tail_abs :
    Integrable (fun u : ℝ => if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0) ∧
    (∫ u : ℝ, if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0) = 8 := by
  let g : ℝ → ℝ := fun u => if 1 < |u| then 2 * |u| ^ (-(3 / 2 : ℝ)) else 0
  have hpos_int : IntegrableOn (fun u : ℝ => 2 * u ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2
  have hpos_val : (∫ u in Ioi (1 : ℝ), 2 * u ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
    norm_num
  have hset : {u : ℝ | 1 < |u|} = Ioi (1 : ℝ) ∪ Iio (-1 : ℝ) := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi (1 : ℝ)) (Iio (-1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [mem_Ioi, mem_Iio] at h1 h2
    linarith
  have hg_ind : g = ({u : ℝ | 1 < |u|}).indicator (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) := by
    funext u
    by_cases hu : 1 < |u| <;> simp [g, Set.indicator, hu]
  have hpos_g : IntegrableOn (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    hpos_int.congr_fun (fun u hu => by rw [abs_of_pos (lt_trans zero_lt_one hu)]) measurableSet_Ioi
  have hneg_g : IntegrableOn (fun u : ℝ => 2 * |u| ^ (-(3 / 2 : ℝ))) (Iio (-1 : ℝ)) := by
    have hcomp : Integrable (fun u : ℝ => (Ioi (1 : ℝ)).indicator (fun t : ℝ => 2 * |t| ^ (-(3 / 2 : ℝ))) (-u)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hpos_g).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (.of_forall fun u => ?_)
    by_cases hu : u < -1
    · have h1 : u ∈ Iio (-1 : ℝ) := hu
      have h2 : -u ∈ Ioi (1 : ℝ) := by simp [mem_Ioi]; linarith
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ Iio (-1 : ℝ) := hu
      have h2 : -u ∉ Ioi (1 : ℝ) := by simp [mem_Ioi]; linarith
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hmeas_set : MeasurableSet {u : ℝ | 1 < |u|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hint_g : Integrable g := by
    rw [hg_ind, integrable_indicator_iff hmeas_set, hset]
    exact hpos_g.union hneg_g
  refine ⟨hint_g, ?_⟩
  change (∫ u : ℝ, g u) = 8
  rw [hg_ind, integral_indicator hmeas_set, hset,
    setIntegral_union hdisj measurableSet_Iio hpos_g hneg_g]
  have hpos_eq : (∫ u in Ioi (1 : ℝ), 2 * |u| ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [← hpos_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [abs_of_pos (lt_trans zero_lt_one hu)]
  have hneg_eq : (∫ u in Iio (-1 : ℝ), 2 * |u| ^ (-(3 / 2 : ℝ))) = 4 := by
    rw [← hpos_eq, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ => (Iio (-1 : ℝ)).indicator (fun t : ℝ => 2 * |t| ^ (-(3 / 2 : ℝ))) u) (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp]
    congr 1
    ext u
    by_cases hu : 1 < u
    · have h1 : u ∈ Ioi (1 : ℝ) := hu
      have h2 : -u ∈ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : u ∉ Ioi (1 : ℝ) := hu
      have h2 : -u ∉ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  linarith

private lemma vertical_shift_holomorphic {a b : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hdiff : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ f w)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ))) :
    Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) ∧
    (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I) := by
  obtain ⟨K, hK, hbd⟩ := hbound
  have hcont_line : ∀ x : ℝ, a ≤ x → x ≤ b → Continuous (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hax hxb
    rw [continuous_iff_continuousAt]
    intro y
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    exact (hdiff _ (by linarith) (by linarith)).continuousAt.comp (by fun_prop)
  have hint_line : ∀ x : ℝ, a ≤ x → x ≤ b → Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) := by
    intro x hax hxb
    have hcont := hcont_line x hax hxb
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    let maj : ℝ → ℝ := fun y =>
      (Icc (-1 : ℝ) 1).indicator (fun _ => max M 0) y +
        (K / 2) * (if 1 < |y| then 2 * |y| ^ (-(3 / 2 : ℝ)) else 0)
    have hmaj_int : Integrable maj := by
      have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => max M 0)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      exact h1.add (integral_rpow_tail_abs.1.const_mul (K / 2))
    apply hmaj_int.mono' hcont.aestronglyMeasurable
    filter_upwards [] with y
    dsimp only [maj]
    by_cases hy : 1 < |y|
    · have hnot : y ∉ Icc (-1 : ℝ) 1 := by
        simp only [mem_Icc, not_and_or, not_le]
        rw [lt_abs] at hy
        rcases hy with h | h
        · right; linarith
        · left; linarith
      rw [Set.indicator_of_notMem hnot, zero_add, ite_eq_left hy]
      have hle := hbd x y hax hxb hy.le
      calc
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ)) := hle
        _ = K / 2 * (2 * |y| ^ (-(3 / 2 : ℝ))) := by ring
    · have hmem : y ∈ Icc (-1 : ℝ) 1 := by
        rw [not_lt, abs_le] at hy
        exact hy
      rw [Set.indicator_of_mem hmem, ite_eq_right hy, mul_zero, add_zero]
      exact (hM y hmem).trans (le_max_left M 0)
  have hint_a : Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) := hint_line a le_rfl hab.le
  have hint_b : Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) := hint_line b hab.le le_rfl
  refine ⟨hint_a, hint_b, ?_⟩
  have hrect : ∀ T : ℝ, 1 ≤ T →
      I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) =
      (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    intro T _
    let z₁ : ℂ := ⟨a, -T⟩
    let z₂ : ℂ := ⟨b, T⟩
    have hdiff_rect : DifferentiableOn ℂ f (uIcc z₁.re z₂.re ×ℂ uIcc z₁.im z₂.im) := by
      intro w hw
      have hre : w.re ∈ uIcc a b := hw.1
      rw [Set.uIcc_of_le hab.le] at hre
      exact (hdiff w hre.1 hre.2).differentiableWithinAt
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₁ z₂ hdiff_rect
    dsimp only [z₁, z₂] at h0
    linear_combination h0
  have hhoriz : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro s hs
    have hnorm_zero : Tendsto (fun T : ℝ => (b - a) * (K * T ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)
      simpa using (h1.const_mul K).const_mul (b - a)
    refine squeeze_zero_norm' ?_ hnorm_zero
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have habs_sT : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (lt_of_lt_of_le zero_lt_one hT)]
    have hbd_seg : ∀ x ∈ uIoc a b, ‖f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I)‖ ≤ K * T ^ (-(3 / 2 : ℝ)) := by
      intro x hx
      rw [Set.uIoc_of_le hab.le] at hx
      have h1 := hbd x (s * T) hx.1.le hx.2 (by rw [habs_sT]; exact hT)
      rwa [habs_sT] at h1
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg
    rwa [abs_of_pos (sub_pos.mpr hab), mul_comm (K * T ^ (-(3 / 2 : ℝ))) (b - a)] at hint_le
  have htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz 1 (Or.inl rfl)
  have hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz (-1) (Or.inr rfl)
  have hrhs : Tendsto (fun T : ℝ =>
      (∫ x in a..b, f ((x : ℂ) + (T : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I)))
      atTop (𝓝 0) := by
    simpa using htop.sub hbot
  have hvert_b : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id
  have hvert_a : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id
  have hlhs : Tendsto (fun T : ℝ =>
      I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 (I • (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)))) :=
    (hvert_b.const_smul I).sub (hvert_a.const_smul I)
  have hzero : I • (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    refine tendsto_nhds_unique hlhs ?_
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hsub0 : I * ((∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * I)) -
      ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    simp only [smul_eq_mul] at hzero
    linear_combination hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left Complex.I_ne_zero)

private lemma norm_riesz_left_ge {σ₀ : ℝ} (h1 : σ₀ ≤ 1 / 16) (y : ℝ) :
    σ₀ ^ 2 + y ^ 2 ≤
      ‖((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I‖ * ‖(((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1‖ := by
  set w : ℂ := ((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I
  have ha : ‖w‖ ^ 2 = σ₀ ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have hb : ‖w‖ ≤ ‖w + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    have hre1 : (w + 1).re = 1 - σ₀ := by simp [w]; ring
    have him1 : (w + 1).im = y := by simp [w]
    have hre0 : w.re = -σ₀ := by simp [w]
    have him0 : w.im = y := by simp [w]
    rw [hre0, him0, hre1, him1]
    nlinarith only [h1]
  have hnn : 0 ≤ ‖w‖ := norm_nonneg w
  nlinarith only [ha, hb, hnn]

private lemma riesz_truncation_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2)
    {η δ X : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (hδ0 : 0 < δ) (hδ1 : δ ≤ η / 2)
    (hX : 2 ≤ X) {s : ℂ} (hs : s.re = 1 / 2 + η) :
    ‖Dlog q χ s + ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, acoeff s X n * χ (n : ZMod q)‖ ≤
      Ebound q η δ X s.im := by
  set σ₀ : ℝ := η - δ
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < η := by dsimp [σ₀]; linarith
  have hσ₀_le : σ₀ ≤ 1 / 16 := by dsimp [σ₀]; linarith
  have hX_pos : 0 < X := by linarith
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  -- Step 1: Identify the finite Riesz sum with the vertical integral on Re(w) = 1
  let b : ℕ → ℂ := fun n =>
    if n = 0 then 0 else (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-s)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term b w n =
        LSeries.term (fun k : ℕ => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) (s + w) n := by
    intro w n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, b, ite_eq_right hn]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
      have h1 : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hnC)
      have h2 : (n : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hnC)
      field_simp [h1, h2]
  have hb_summable : LSeriesSummable b (1 : ℂ) := by
    have hre1 : 1 < (s + 1).re := by simp [hs]; linarith
    have htw := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hre1
    unfold LSeriesSummable
    have hfun : LSeries.term b (1 : ℂ) =
        LSeries.term (fun k : ℕ => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) (s + 1) :=
      funext (hterm_eq 1)
    rw [hfun]
    exact htw
  have hL_eq : ∀ w : ℂ, 1 < (s + w).re → LSeries b w = -Dlog q χ (s + w) := by
    intro w hw
    have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw
    have heq : LSeries b w =
        LSeries (fun k : ℕ => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) (s + w) := by
      unfold LSeries
      exact tsum_congr (hterm_eq w)
    rw [heq]
    have htw' : LSeries (fun k : ℕ => χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) (s + w) =
        -deriv (LSeries fun k : ℕ => χ (k : ZMod q)) (s + w) /
          LSeries (fun k : ℕ => χ (k : ZMod q)) (s + w) := by
      simpa [LSeries, LSeries.term, Pi.mul_apply] using htw
    rw [htw', ← DirichletCharacter.LFunction_eq_LSeries χ hw,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hw]
    dsimp only [Dlog]
    ring
  have hsum_eq_mellin :
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, acoeff s X n * χ (n : ZMod q)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ u : ℝ, (X : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) * (-Dlog q χ (s + ((1 : ℂ) + (u : ℂ) * I))) /
            (((1 : ℂ) + (u : ℂ) * I) * (((1 : ℂ) + (u : ℂ) * I) + 1)) := by
    have hm := rieszSum_mellinInv_Icc (σ := 1) (x := X) le_rfl hX_pos b hb_summable
    have hsum_congr :
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n * ((1 - (n : ℝ) / X : ℝ) : ℂ)) =
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, acoeff s X n * χ (n : ZMod q) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp only [b, ite_eq_right hn0, acoeff]
      ring
    rw [← hsum_congr, ← hm]
    simp only [mellinInv, smul_eq_mul, Complex.real_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with u
    have hre : 1 < (s + ((1 : ℂ) + (u : ℂ) * I)).re := by simp [hs]; linarith
    have hpow : ((1 / X : ℝ) : ℂ) ^ (-((1 : ℂ) + (u : ℂ) * I)) = (X : ℂ) ^ ((1 : ℂ) + (u : ℂ) * I) := by
      rw [one_div, Complex.ofReal_inv,
        Complex.inv_cpow (X : ℂ) _ (by rw [Complex.arg_ofReal_of_nonneg hX_pos.le]; exact Real.pi_pos.ne),
        Complex.cpow_neg, inv_inv]
    simp only [Complex.ofReal_one]
    rw [hpow, hL_eq _ hre]
    ring
  -- Step 2: Holomorphic residue-subtracted integrand Ftilde on the strip [-σ₀, 1]
  let h : ℂ → ℂ := fun w => (X : ℂ) ^ w * (-Dlog q χ (s + w))
  let Ftilde : ℂ → ℂ := fun w => dslope h 0 w / (w + 1)
  have hU_open : IsOpen {w : ℂ | -η < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hh_diff : DifferentiableOn ℂ h {w : ℂ | -η < w.re} := by
    intro w hw
    have hre : 1 / 2 < (s + w).re := by simp [hs]; change -η < w.re at hw; linarith
    have hL_diff : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
    have hL'_diff_on : DifferentiableOn ℂ (deriv χ.LFunction) Set.univ :=
      ((hL_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv).differentiableOn
    have hL'_at : DifferentiableAt ℂ (deriv χ.LFunction) (s + w) :=
      hL'_diff_on.differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hL_ne : χ.LFunction (s + w) ≠ 0 :=
      nonprincipal_LFunction_ne_zero_of_half_lt_re χ hχ hGRH hre
    have hD_diff : DifferentiableAt ℂ (fun z => -Dlog q χ (s + z)) w := by
      dsimp only [Dlog]
      exact (((hL'_at.comp w (differentiableAt_id.const_add s)).div
        (hL_diff.differentiableAt.comp w (differentiableAt_id.const_add s)) hL_ne).neg)
    have hX_diff : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
    exact (hX_diff.mul hD_diff).differentiableWithinAt
  have hFtilde_diff_on : DifferentiableOn ℂ Ftilde {w : ℂ | -η < w.re} := by
    have h0U : (0 : ℂ) ∈ {w : ℂ | -η < w.re} := by simp [hη0]
    have hdslope := (Complex.differentiableOn_dslope (hU_open.mem_nhds h0U)).mpr hh_diff
    intro w hw
    have hw1 : w + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      change -η < w.re at hw
      linarith
    exact ((hdslope w hw).div ((differentiableAt_id.add (differentiableAt_const 1)).differentiableWithinAt) hw1)
  have hFtilde_diff : ∀ w : ℂ, -σ₀ ≤ w.re → w.re ≤ 1 → DifferentiableAt ℂ Ftilde w := by
    intro w hw0 _
    exact hFtilde_diff_on.differentiableAt (hU_open.mem_nhds (by change -η < w.re; linarith))
  -- Step 3: Decay bound of Ftilde uniformly on [-σ₀, 1] for |y| >= 1
  have hlog_s_nn : 0 ≤ Real.log ((q : ℝ) * (2 + |s.im|)) := by
    apply Real.log_nonneg; nlinarith [abs_nonneg s.im]
  have hCδ_pos : 0 < Cconst δ := Cconst_pos hδ0
  have hFtilde_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, -σ₀ ≤ x → x ≤ 1 → 1 ≤ |y| →
      ‖Ftilde ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * |y| ^ (-(3 / 2 : ℝ)) := by
    let K : ℝ := X * Cconst δ * (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) + ‖h 0‖
    refine ⟨K, by dsimp [K]; positivity, ?_⟩
    intro x y hx0 hx1 hy1
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp [w] at this
      rw [this, abs_zero] at hy1
      linarith
    have hF_eq : Ftilde w = (h w - h 0) / (w * (w + 1)) := by
      dsimp only [Ftilde]
      rw [dslope_of_ne _ hw_ne, slope_def_field, sub_zero, div_div]
    rw [hF_eq, norm_div]
    have hre_sw0 : 1 / 2 + δ ≤ (s + w).re := by simp [w, hs]; linarith
    have hre_sw1 : (s + w).re ≤ 2 := by simp [w, hs]; linarith
    have him_sw : (s + w).im = s.im + y := by simp [w]
    have hD_le : ‖-Dlog q χ (s + w)‖ ≤ Cconst δ * Real.log ((q : ℝ) * (2 + |s.im + y|)) := by
      rw [norm_neg, ← him_sw]
      exact nonprincipal_grh_logDeriv_le hq χ hχ hGRH hδ0 hre_sw0 hre_sw1
    have hlog_le : Real.log ((q : ℝ) * (2 + |s.im + y|)) ≤
        (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) * Real.sqrt |y| := by
      have h1 := log_shift_bound hq s.im y
      have h2 := log_one_add_le_two_sqrt (abs_nonneg y)
      have hsqrt1 : 1 ≤ Real.sqrt |y| := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hy1
      nlinarith
    have hX_le : ‖(X : ℂ) ^ w‖ ≤ X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hwre : w.re = x := by simp [w]
      rw [hwre]
      calc
        X ^ x ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hx1
        _ = X := Real.rpow_one X
    have hhw : ‖h w‖ ≤ X * Cconst δ * (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) * Real.sqrt |y| := by
      dsimp only [h]
      rw [norm_mul]
      calc
        ‖(X : ℂ) ^ w‖ * ‖-Dlog q χ (s + w)‖
            ≤ X * (Cconst δ * ((Real.log ((q : ℝ) * (2 + |s.im|)) + 2) * Real.sqrt |y|)) := by
              exact mul_le_mul hX_le (hD_le.trans (mul_le_mul_of_nonneg_left hlog_le hCδ_pos.le))
                (norm_nonneg _) hX_pos.le
        _ = X * Cconst δ * (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) * Real.sqrt |y| := by ring
    have hsqrt1 : 1 ≤ Real.sqrt |y| := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hy1
    have hnum : ‖h w - h 0‖ ≤ K * Real.sqrt |y| := by
      calc
        ‖h w - h 0‖ ≤ ‖h w‖ + ‖h 0‖ := norm_sub_le _ _
        _ ≤ X * Cconst δ * (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) * Real.sqrt |y| +
              ‖h 0‖ * Real.sqrt |y| := by
            exact add_le_add hhw (le_mul_of_one_le_right (norm_nonneg _) hsqrt1)
        _ = K * Real.sqrt |y| := by dsimp [K]; ring
    have hden : |y| ^ 2 ≤ ‖w * (w + 1)‖ := by
      rw [norm_mul, sq]
      have h1 : |y| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
      have h2 : |y| ≤ ‖w + 1‖ := by simpa [w] using Complex.abs_im_le_norm (w + 1)
      exact mul_le_mul h1 h2 (abs_nonneg y) (norm_nonneg w)
    have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy1
    have hden_pos : 0 < ‖w * (w + 1)‖ := lt_of_lt_of_le (by positivity) hden
    have hrpow_eq : Real.sqrt |y| / |y| ^ 2 = |y| ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |y| 2, ← Real.rpow_sub hy_pos]
      norm_num
    calc
      ‖h w - h 0‖ / ‖w * (w + 1)‖ ≤ (K * Real.sqrt |y|) / |y| ^ 2 := by
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = K * (Real.sqrt |y| / |y| ^ 2) := by ring
      _ = K * |y| ^ (-(3 / 2 : ℝ)) := by rw [hrpow_eq]
  -- Step 4: Shift the vertical integral of Ftilde from Re = 1 to Re = -σ₀
  obtain ⟨hFt_left_int, hFt_right_int, hFt_eq⟩ :=
    vertical_shift_holomorphic (a := -σ₀) (b := 1) (by linarith) hFtilde_diff hFtilde_bound
  -- Step 5: Split Ftilde back into F and h(0) / (w*(w+1)) on both lines
  let F : ℂ → ℂ := fun w => h w / (w * (w + 1))
  have hFtilde_eq_sub : ∀ (x : ℝ), x ≠ 0 → ∀ y : ℝ,
      Ftilde ((x : ℂ) + (y : ℂ) * I) =
        F ((x : ℂ) + (y : ℂ) * I) -
          h 0 * (1 / (((x : ℂ) + (y : ℂ) * I) * (((x : ℂ) + (y : ℂ) * I) + 1))) := by
    intro x hx y
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hw_ne : w ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [w] at this; exact hx this
    dsimp only [Ftilde, F]
    rw [dslope_of_ne _ hw_ne, slope_def_field, sub_zero, div_div, sub_div, mul_one_div]
  have hden_left_int : Integrable (fun y : ℝ =>
      (1 : ℂ) / ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) * ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1))) := by
    have hlin : Continuous (fun y : ℝ => ((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous (fun y : ℝ =>
        (1 : ℂ) / ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) * ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1))) := by
      apply continuous_const.div (hlin.mul (hlin.add continuous_const))
      intro y
      apply mul_ne_zero
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    apply ((integrable_cauchy_real hσ₀_pos).const_mul (1 / σ₀)).mono' hcont.aestronglyMeasurable
    filter_upwards [] with y
    rw [norm_div, norm_one, norm_mul]
    have h1 : σ₀ ^ 2 + y ^ 2 ≤ ‖((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I‖ *
        ‖(((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1‖ :=
      norm_riesz_left_ge hσ₀_le y
    calc
      1 / (‖((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I‖ * ‖(((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1‖)
          ≤ 1 / (σ₀ ^ 2 + y ^ 2) := one_div_le_one_div_of_le (by positivity) h1
      _ = 1 / σ₀ * (σ₀ / (σ₀ ^ 2 + y ^ 2)) := by field_simp [hσ₀_pos.ne']
  have hden_right_int : Integrable (fun y : ℝ =>
      (1 : ℂ) / (((1 : ℂ) + (y : ℂ) * I) * (((1 : ℂ) + (y : ℂ) * I) + 1))) :=
    rieszDenominator_verticalIntegrable (σ := 1) le_rfl
  have hF_right_int : Integrable (fun y : ℝ => F ((1 : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ => F ((1 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => Ftilde ((1 : ℂ) + (y : ℂ) * I) +
          h 0 * (1 / (((1 : ℂ) + (y : ℂ) * I) * (((1 : ℂ) + (y : ℂ) * I) + 1))) := by
      funext y
      have h1 := hFtilde_eq_sub 1 one_ne_zero y
      simp only [Complex.ofReal_one] at h1
      linear_combination -h1
    rw [heq]
    exact hFt_right_int.add (hden_right_int.const_mul _)
  have hF_left_int : Integrable (fun y : ℝ => F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ => F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => Ftilde (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) +
          h 0 * (1 / ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) * ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1))) := by
      funext y
      have h1 := hFtilde_eq_sub (-σ₀) (neg_ne_zero.mpr hσ₀_pos.ne') y
      linear_combination -h1
    rw [heq]
    exact hFt_left_int.add (hden_left_int.const_mul _)
  have hright_eval :
      (∫ y : ℝ, Ftilde ((1 : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) := by
    have hfun : (fun y : ℝ => Ftilde ((1 : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => F ((1 : ℂ) + (y : ℂ) * I) -
          h 0 * (1 / (((1 : ℂ) + (y : ℂ) * I) * (((1 : ℂ) + (y : ℂ) * I) + 1))) := by
      funext y
      simpa only [Complex.ofReal_one] using hFtilde_eq_sub 1 one_ne_zero y
    rw [hfun, integral_sub hF_right_int (hden_right_int.const_mul _),
      integral_const_mul, integral_rieszDenom_right, mul_zero, sub_zero]
  have hleft_eval :
      (∫ y : ℝ, Ftilde (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) + h 0 * ((2 * Real.pi : ℝ) : ℂ) := by
    have hfun : (fun y : ℝ => Ftilde (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) -
          h 0 * (1 / ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) * ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1))) := by
      funext y
      exact hFtilde_eq_sub (-σ₀) (neg_ne_zero.mpr hσ₀_pos.ne') y
    have hden_val :
        (∫ y : ℝ, (1 : ℂ) / ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) * ((((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) + 1))) =
          -((2 * Real.pi : ℝ) : ℂ) := by
      simpa only [div_div] using integral_rieszDenom_left hσ₀_pos (by linarith)
    rw [hfun, integral_sub hF_left_int (hden_left_int.const_mul _),
      integral_const_mul, hden_val]
    ring
  have hh0 : h 0 = -Dlog q χ s := by
    simp [h]
  have hident :
      Dlog q χ s + ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, acoeff s X n * χ (n : ZMod q) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I) := by
    set J : ℂ := ∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)
    have h1 : (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) = J + h 0 * ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← hright_eval, ← hleft_eval]
      simpa only [Complex.ofReal_one] using hFt_eq
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, acoeff s X n * χ (n : ZMod q) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) := hsum_eq_mellin
    rw [h2, h1, hh0]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi]
    ring
  -- Step 6: Bound the shifted vertical integral on Re(w) = -σ₀
  rw [hident, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set L : ℝ := Real.log ((q : ℝ) * (2 + |s.im|))
  let tail : ℝ → ℝ := fun y => if 1 < |y| then 2 * |y| ^ (-(3 / 2 : ℝ)) else 0
  let maj : ℝ → ℝ := fun y =>
    X ^ (-σ₀) * Cconst δ * ((L + 1) * (1 / (σ₀ ^ 2 + y ^ 2)) + tail y)
  have hinv_sq_int : Integrable (fun y : ℝ => 1 / (σ₀ ^ 2 + y ^ 2)) := by
    have heq : (fun y : ℝ => 1 / (σ₀ ^ 2 + y ^ 2)) = fun y : ℝ => σ₀⁻¹ * (σ₀ / (σ₀ ^ 2 + y ^ 2)) := by
      funext y; field_simp [hσ₀_pos.ne']
    rw [heq]
    exact (integrable_cauchy_real hσ₀_pos).const_mul σ₀⁻¹
  have hinv_sq_val : (∫ y : ℝ, 1 / (σ₀ ^ 2 + y ^ 2)) = Real.pi / σ₀ := by
    have heq : (fun y : ℝ => 1 / (σ₀ ^ 2 + y ^ 2)) = fun y : ℝ => σ₀⁻¹ * (σ₀ / (σ₀ ^ 2 + y ^ 2)) := by
      funext y; field_simp [hσ₀_pos.ne']
    rw [heq, integral_const_mul, integral_cauchy_real hσ₀_pos]
    ring
  have hmaj_int : Integrable maj := by
    exact ((hinv_sq_int.const_mul (L + 1)).add integral_rpow_tail_abs.1).const_mul (X ^ (-σ₀) * Cconst δ)
  have hpw : ∀ y : ℝ, ‖F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ maj y := by
    intro y
    set w : ℂ := ((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I
    dsimp only [F, h]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, norm_neg, norm_mul]
    have hwre : w.re = -σ₀ := by simp [w]
    rw [hwre]
    have hre_sw : (s + w).re = 1 / 2 + δ := by simp [w, hs, σ₀]
    have him_sw : (s + w).im = s.im + y := by simp [w]
    have hD_le : ‖Dlog q χ (s + w)‖ ≤ Cconst δ * Real.log ((q : ℝ) * (2 + |s.im + y|)) := by
      rw [← him_sw]
      exact nonprincipal_grh_logDeriv_le hq χ hχ hGRH hδ0 (by linarith) (by linarith)
    have hlog_le : Real.log ((q : ℝ) * (2 + |s.im + y|)) ≤ L + Real.log (1 + |y|) :=
      log_shift_bound hq s.im y
    have hden_ge : σ₀ ^ 2 + y ^ 2 ≤ ‖w‖ * ‖w + 1‖ :=
      norm_riesz_left_ge hσ₀_le y
    have hden_pos : 0 < ‖w‖ * ‖w + 1‖ := lt_of_lt_of_le (by positivity) hden_ge
    have hpiece1 : L / (‖w‖ * ‖w + 1‖) ≤ L * (1 / (σ₀ ^ 2 + y ^ 2)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hlog_s_nn (by positivity) hden_ge
    have hpiece2 : Real.log (1 + |y|) / (‖w‖ * ‖w + 1‖) ≤ 1 / (σ₀ ^ 2 + y ^ 2) + tail y := by
      by_cases hy1 : 1 < |y|
      · have hlog2 : Real.log (1 + |y|) ≤ 2 * Real.sqrt |y| := log_one_add_le_two_sqrt (abs_nonneg y)
        have hden_y : |y| ^ 2 ≤ ‖w‖ * ‖w + 1‖ := by
          rw [sq]
          have h1 : |y| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
          have h2 : |y| ≤ ‖w + 1‖ := by simpa [w] using Complex.abs_im_le_norm (w + 1)
          exact mul_le_mul h1 h2 (abs_nonneg y) (norm_nonneg w)
        have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy1.le
        have hrpow_eq : Real.sqrt |y| / |y| ^ 2 = |y| ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast |y| 2, ← Real.rpow_sub hy_pos]
          norm_num
        have hmain : Real.log (1 + |y|) / (‖w‖ * ‖w + 1‖) ≤ 2 * |y| ^ (-(3 / 2 : ℝ)) := by
          calc
            Real.log (1 + |y|) / (‖w‖ * ‖w + 1‖) ≤ (2 * Real.sqrt |y|) / |y| ^ 2 :=
              div_le_div₀ (by positivity) hlog2 (by positivity) hden_y
            _ = 2 * (Real.sqrt |y| / |y| ^ 2) := by ring
            _ = 2 * |y| ^ (-(3 / 2 : ℝ)) := by rw [hrpow_eq]
        dsimp only [tail]
        rw [ite_eq_left hy1]
        linarith [show (0 : ℝ) ≤ 1 / (σ₀ ^ 2 + y ^ 2) by positivity]
      · have hlog1 : Real.log (1 + |y|) ≤ 1 := by
          have hle1 : |y| ≤ 1 := not_lt.mp hy1
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)]
        have htail_nn : 0 ≤ tail y := by dsimp only [tail]; rw [ite_eq_right hy1]
        have hdiv : Real.log (1 + |y|) / (‖w‖ * ‖w + 1‖) ≤ 1 / (σ₀ ^ 2 + y ^ 2) :=
          div_le_div₀ zero_le_one hlog1 (by positivity) hden_ge
        linarith
    have hcomb : (L + Real.log (1 + |y|)) / (‖w‖ * ‖w + 1‖) ≤
        (L + 1) * (1 / (σ₀ ^ 2 + y ^ 2)) + tail y := by
      rw [add_div]
      linarith
    have hnum_le : X ^ (-σ₀) * ‖Dlog q χ (s + w)‖ ≤
        X ^ (-σ₀) * Cconst δ * (L + Real.log (1 + |y|)) := by
      have h1 : ‖Dlog q χ (s + w)‖ ≤ Cconst δ * (L + Real.log (1 + |y|)) :=
        hD_le.trans (mul_le_mul_of_nonneg_left hlog_le hCδ_pos.le)
      calc
        X ^ (-σ₀) * ‖Dlog q χ (s + w)‖ ≤ X ^ (-σ₀) * (Cconst δ * (L + Real.log (1 + |y|))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = X ^ (-σ₀) * Cconst δ * (L + Real.log (1 + |y|)) := by ring
    dsimp only [maj]
    calc
      X ^ (-σ₀) * ‖Dlog q χ (s + w)‖ / (‖w‖ * ‖w + 1‖)
          ≤ (X ^ (-σ₀) * Cconst δ * (L + Real.log (1 + |y|))) / (‖w‖ * ‖w + 1‖) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = X ^ (-σ₀) * Cconst δ * ((L + Real.log (1 + |y|)) / (‖w‖ * ‖w + 1‖)) := by ring
      _ ≤ X ^ (-σ₀) * Cconst δ * ((L + 1) * (1 / (σ₀ ^ 2 + y ^ 2)) + tail y) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hint_bound : ‖∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      X ^ (-σ₀) * Cconst δ * ((L + 1) * (Real.pi / σ₀) + 8) := by
    calc
      ‖∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ ∫ y : ℝ, maj y :=
        norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall hpw)
      _ = X ^ (-σ₀) * Cconst δ * ((L + 1) * (Real.pi / σ₀) + 8) := by
        dsimp only [maj]
        rw [integral_const_mul, integral_add (hinv_sq_int.const_mul (L + 1)) integral_rpow_tail_abs.1,
          integral_const_mul, hinv_sq_val, integral_rpow_tail_abs.2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hfinal_const : 1 / (2 * Real.pi) * ((L + 1) * (Real.pi / σ₀) + 8) ≤ 4 / σ₀ * (L + 2) := by
    have h4pi : 4 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ hpi_pos]
      linarith only [Real.pi_gt_three]
    have h2sig : (2 : ℝ) ≤ 1 / (8 * σ₀) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hσ₀_le]
    have h1 : 1 / (2 * Real.pi) * ((L + 1) * (Real.pi / σ₀) + 8) =
        (L + 1) / (2 * σ₀) + 4 / Real.pi := by
      field_simp [hpi_pos.ne', hσ₀_pos.ne']
      ring
    rw [h1]
    have h2 : (L + 1) / (2 * σ₀) + 4 / Real.pi ≤ (L + 1) / (2 * σ₀) + 1 / (8 * σ₀) := by
      linarith only [h4pi, h2sig]
    have h3 : (L + 1) / (2 * σ₀) + 1 / (8 * σ₀) ≤ 4 / σ₀ * (L + 2) := by
      have hdiff : 4 / σ₀ * (L + 2) - ((L + 1) / (2 * σ₀) + 1 / (8 * σ₀)) =
          (28 * L + 59) / (8 * σ₀) := by
        field_simp [hσ₀_pos.ne']
        ring
      have hpos : 0 ≤ (28 * L + 59) / (8 * σ₀) := by positivity
      linarith only [hdiff, hpos]
    exact h2.trans h3
  dsimp only [Ebound]
  calc
    1 / (2 * Real.pi) * ‖∫ y : ℝ, F (((-σ₀ : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ 1 / (2 * Real.pi) * (X ^ (-σ₀) * Cconst δ * ((L + 1) * (Real.pi / σ₀) + 8)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = X ^ (-σ₀) * Cconst δ * (1 / (2 * Real.pi) * ((L + 1) * (Real.pi / σ₀) + 8)) := by ring
    _ ≤ X ^ (-σ₀) * Cconst δ * (4 / σ₀ * (L + 2)) :=
          mul_le_mul_of_nonneg_left hfinal_const (by positivity)
    _ = 4 * Cconst δ / (η - δ) * X ^ (-(η - δ)) * (Real.log ((q : ℝ) * (2 + |s.im|)) + 2) := by
          dsimp only [σ₀, L]
          ring

end AlpogeRoutePostGrhPrimitiveMixedProjectionAux

/-! ### Section 5: Main theorem from GRH -/

theorem Conjectures.Goldbach.AlpogeRoutePostGrhPrimitiveMixedProjection.proof_from_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) : (by
  classical
  exact
    let C := fun δ : ℝ => (1440+(1440*Real.log 48+1/δ)/Real.log (47/46))*11+8
    let E := fun (q : ℕ) (η δ X y : ℝ) =>
      4*C δ/(η-δ)*X^(-(η-δ))*(Real.log ((q : ℝ)*(2+|y|))+2)
    let a := fun (s : ℂ) (X : ℝ) (n : ℕ) =>
      (ArithmeticFunction.vonMangoldt n : ℂ)*(n : ℂ)^(-s)*((1-(n : ℝ)/X : ℝ) : ℂ)
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) =>
      deriv χ.LFunction s / χ.LFunction s
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let K := fun (q m n : ℕ) => if (m*n).Coprime q then
      ∑ d ∈ q.divisors.filter (fun d => d ∣ m+n),
        (d.totient : ℂ)*((ArithmeticFunction.moebius (q/d) : ℤ) : ℂ)
      else 0
    let M := fun (q : ℕ) (η y : ℝ) => C η*Real.log ((q : ℝ)*(2+|y|))
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (η δ X Y : ℝ),
      0 < η → η ≤ 1/16 → 0 < δ → δ ≤ η/2 → 2 ≤ X → 2 ≤ Y →
      ∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η →
        let A := ∑ χ ∈ prim q, χ (-1 : ZMod q)*D q χ s*D q (χ⁻¹) t
        let B := ∑ m ∈ Finset.Icc 1 (Nat.floor X), ∑ n ∈ Finset.Icc 1 (Nat.floor Y),
          a s X m*a t Y n*K q m n
        let Eₛ := E q η δ X s.im
        let Eₜ := E q η δ Y t.im
        ‖A-B‖ ≤ ((prim q).card : ℝ)*
          (Eₛ*M q η t.im+Eₜ*M q η s.im+Eₛ*Eₜ)) := by
  classical
  dsimp only
  intro q _ hq η δ X Y hη0 hη1 hδ0 hδ1 hX hY s t hs ht
  set prim : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  set A : ℂ := ∑ χ ∈ prim, χ (-1 : ZMod q) *
    AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s *
    AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t
  set B : ℂ := ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
    AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m *
    AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff t Y n *
    (if (m * n).Coprime q then
      ∑ d ∈ q.divisors.filter (fun d => d ∣ m + n),
        (d.totient : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
    else 0)
  let Ss : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m * χ (m : ZMod q)
  let St : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff t Y n * (χ⁻¹) (n : ZMod q)
  have hB_eq : B = ∑ χ ∈ prim, χ (-1 : ZMod q) * Ss χ * St χ := by
    calc
      B = ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            ∑ χ ∈ prim,
              AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m *
              AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff t Y n *
              (χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q)) := by
          dsimp only [B]
          apply Finset.sum_congr rfl
          intro m _
          apply Finset.sum_congr rfl
          intro n _
          rw [← AlpogeRoutePostGrhPrimitiveMixedProjectionAux.prim_char_sum_eq_K m n,
            Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ χ ∈ prim, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m *
            AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff t Y n *
            (χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q)) := by
          apply Finset.sum_congr rfl
          intro m _
          exact Finset.sum_comm
      _ = ∑ χ ∈ prim, ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m *
            AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff t Y n *
            (χ (-1 : ZMod q) * χ (m : ZMod q) * (χ⁻¹) (n : ZMod q)) := Finset.sum_comm
      _ = ∑ χ ∈ prim, χ (-1 : ZMod q) * Ss χ * St χ := by
          apply Finset.sum_congr rfl
          intro χ _
          dsimp only [Ss, St]
          have h1 : χ (-1 : ZMod q) *
              (∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
                AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m * χ (m : ZMod q)) =
              ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
                χ (-1 : ZMod q) *
                  (AlpogeRoutePostGrhPrimitiveMixedProjectionAux.acoeff s X m * χ (m : ZMod q)) :=
            Finset.mul_sum _ _ _
          rw [h1, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
  have hAB : A - B = ∑ χ ∈ prim, χ (-1 : ZMod q) *
      (AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s *
        AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t - Ss χ * St χ) := by
    rw [hB_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  set Es : ℝ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Ebound q η δ X s.im
  set Et : ℝ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Ebound q η δ Y t.im
  set Ms : ℝ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Cconst η *
    Real.log ((q : ℝ) * (2 + |s.im|))
  set Mt : ℝ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Cconst η *
    Real.log ((q : ℝ) * (2 + |t.im|))
  have hterm : ∀ χ ∈ prim,
      ‖χ (-1 : ZMod q) *
        (AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s *
          AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t - Ss χ * St χ)‖ ≤
        Es * Mt + Et * Ms + Es * Et := by
    intro χ hχ_mem
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
    have hχ1 : χ ≠ 1 := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.primitive_ne_one_of_three_le hq hprim
    have hχi1 : χ⁻¹ ≠ 1 := by
      intro h
      apply hχ1
      have := congrArg (fun ξ : DirichletCharacter ℂ q => ξ⁻¹) h
      simpa using this
    let Ds : ℂ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s
    let Dt : ℂ := AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t
    let errS : ℂ := Ds + Ss χ
    let errT : ℂ := Dt + St χ
    have herrS : ‖errS‖ ≤ Es :=
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.riesz_truncation_bound
        hq χ hχ1 (hGRH q χ) hη0 hη1 hδ0 hδ1 hX hs
    have herrT : ‖errT‖ ≤ Et :=
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.riesz_truncation_bound
        hq (χ⁻¹) hχi1 (hGRH q (χ⁻¹)) hη0 hη1 hδ0 hδ1 hY ht
    have hDs : ‖Ds‖ ≤ Ms :=
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.nonprincipal_grh_logDeriv_le
        hq χ hχ1 (hGRH q χ) hη0 (by linarith) (by linarith)
    have hDt : ‖Dt‖ ≤ Mt :=
      AlpogeRoutePostGrhPrimitiveMixedProjectionAux.nonprincipal_grh_logDeriv_le
        hq (χ⁻¹) hχi1 (hGRH q (χ⁻¹)) hη0 (by linarith) (by linarith)
    have halg : Ds * Dt - Ss χ * St χ = errS * Dt + Ds * errT - errS * errT := by
      dsimp only [errS, errT]
      ring
    have hdiff : ‖Ds * Dt - Ss χ * St χ‖ ≤ Es * Mt + Et * Ms + Es * Et := by
      rw [halg]
      have h1 : ‖errS * Dt + Ds * errT - errS * errT‖ ≤
          ‖errS * Dt‖ + ‖Ds * errT‖ + ‖errS * errT‖ := by
        calc
          ‖errS * Dt + Ds * errT - errS * errT‖
              ≤ ‖errS * Dt + Ds * errT‖ + ‖errS * errT‖ := norm_sub_le _ _
          _ ≤ ‖errS * Dt‖ + ‖Ds * errT‖ + ‖errS * errT‖ := by
                exact add_le_add (norm_add_le _ _) le_rfl
      have h2 : ‖errS * Dt‖ ≤ Es * Mt := by
        rw [norm_mul]
        exact mul_le_mul herrS hDt (norm_nonneg _) (le_trans (norm_nonneg _) herrS)
      have h3 : ‖Ds * errT‖ ≤ Et * Ms := by
        rw [norm_mul, mul_comm Et Ms]
        exact mul_le_mul hDs herrT (norm_nonneg _) (le_trans (norm_nonneg _) hDs)
      have h4 : ‖errS * errT‖ ≤ Es * Et := by
        rw [norm_mul]
        exact mul_le_mul herrS herrT (norm_nonneg _) (le_trans (norm_nonneg _) herrS)
      linarith
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hdiff
  change ‖A - B‖ ≤ (prim.card : ℝ) * (Es * Mt + Et * Ms + Es * Et)
  rw [hAB]
  calc
    ‖∑ χ ∈ prim, χ (-1 : ZMod q) *
        (AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s *
          AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t - Ss χ * St χ)‖
        ≤ ∑ χ ∈ prim, ‖χ (-1 : ZMod q) *
            (AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q χ s *
              AlpogeRoutePostGrhPrimitiveMixedProjectionAux.Dlog q (χ⁻¹) t - Ss χ * St χ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _χ ∈ prim, (Es * Mt + Et * Ms + Es * Et) := Finset.sum_le_sum hterm
    _ = (prim.card : ℝ) * (Es * Mt + Et * Ms + Es * Et) := by
          rw [Finset.sum_const, nsmul_eq_mul]
