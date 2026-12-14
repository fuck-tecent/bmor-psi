import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart071
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart072
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart073

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitLogCaps

open scoped BigOperators Classical

open MeasureTheory Set

namespace Wu2008DoubleSieve.HighUnit

theorem graphBox_cube {n : ℕ} {A B : Fin (n+1) → ℝ} {phi : ℝ}
    (hA : ∀ i, 1/10 ≤ A i) (hB : ∀ i, B i ≤ 1/2)
    {t : Fin n → ℝ} (ht : graphBox A B phi t) : t ∈ continuousCube n := by
  intro i _
  have hi := ht i.castSucc
  simpa only [append, Fin.snoc_castSucc, mem_Icc] using
    And.intro ((hA i.castSucc).trans hi.1) (hi.2.trans (hB i.castSucc))

theorem section21_sum_ae {a b : ℝ} (ha : 1/10 ≤ a) (hb : b ≤ 1/2) (phi : ℝ) :
    (fun t => ∑ p : Equiv.Perm (Fin 6), section21 a b phi (graphPerm phi p t)) =ᵐ[volume]
      graphWeight (fun _ => a) (fun _ => b) phi := by
  filter_upwards [append_injective_ae (n := 5) phi] with t ht
  simp only [section21_chamber, append_graphPerm, graphWeight21_perm]
  by_cases hc : t ∈ continuousCube 5
  · exact weighted_sorting_partition (append phi t) (ht hc) _
  · have hw : graphWeight (fun _ : Fin 6 => a) (fun _ => b) phi t = 0 := by
      apply ite_eq_right
      exact fun h => hc (graphBox_cube (fun _ => ha) (fun _ => hb) h)
    simp [hw]

theorem section20_sum_ae {a2 a b : ℝ} (ha : 1/10 ≤ a2) (haa : a2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    (fun t => ∑ p : Equiv.Perm (Fin 4), section20 a2 a b phi (graphPerm phi (fixLow p) t)) =ᵐ[volume]
      graphWeight (Fin.cons a2 (fun _ => a)) (Fin.cons a (fun _ => b)) phi := by
  filter_upwards [append_injective_ae (n := 4) phi] with t ht
  simp only [section20_chamber, append_graphPerm, fixLow_succ, graphWeight20_perm]
  by_cases hc : t ∈ continuousCube 4
  · exact weighted_sorting_partition (fun j : Fin 4 => append phi t j.succ)
      ((ht hc).comp (Fin.succ_injective 4)) _
  · have hw : graphWeight (Fin.cons a2 (fun _ : Fin 4 => a))
        (Fin.cons a (fun _ => b)) phi t = 0 := by
      apply ite_eq_right
      intro h
      apply hc
      apply graphBox_cube (A := Fin.cons a2 (fun _ => a)) (B := Fin.cons a (fun _ => b)) _ _ h
      · intro i; exact Fin.cases ha (fun _ => ha.trans haa) i
      · intro i; exact Fin.cases (hab.trans hb) (fun _ => hb) i
    simp [hw]

theorem graphWeight21_integrable {a b : ℝ} (ha : 1/10 ≤ a) (hb : b ≤ 1/2) (phi : ℝ) :
    Integrable (graphWeight (fun _ : Fin 6 => a) (fun _ => b) phi) := by
  have hi : ∀ p : Equiv.Perm (Fin 6), Integrable (fun t => section21 a b phi (graphPerm phi p t)) :=
    fun p => (graphPerm_measurePreserving phi p).integrable_comp_of_integrable (section21_integrable ha hb phi)
  exact (integrable_finsetSum _ (fun p _ => hi p)).congr (section21_sum_ae ha hb phi)

theorem graphWeight20_integrable {a2 a b : ℝ} (ha : 1/10 ≤ a2) (haa : a2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    Integrable (graphWeight (Fin.cons a2 (fun _ : Fin 4 => a)) (Fin.cons a (fun _ => b)) phi) := by
  have hi : ∀ p : Equiv.Perm (Fin 4), Integrable (fun t => section20 a2 a b phi (graphPerm phi (fixLow p) t)) :=
    fun p => (graphPerm_measurePreserving phi (fixLow p)).integrable_comp_of_integrable (section20_integrable ha hb phi)
  exact (integrable_finsetSum _ (fun p _ => hi p)).congr (section20_sum_ae ha haa hab hb phi)

theorem J21_chamber_factor {a b : ℝ} (ha : 1/10 ≤ a) (hb : b ≤ 1/2) (phi : ℝ) :
    720 * J21 a b phi = ∫ t, graphWeight (fun _ : Fin 6 => a) (fun _ => b) phi t := by
  rw [← integral_congr_ae (section21_sum_ae ha hb phi)]
  rw [integral_finsetSum (f := fun p t => section21 a b phi (graphPerm phi p t)) _ (fun p _ => (graphPerm_measurePreserving phi p).integrable_comp_of_integrable
    (section21_integrable ha hb phi))]
  simp only [integral_graphPerm]
  simp [J21, Fintype.card_perm, Nat.factorial]

theorem J20_chamber_factor {a2 a b : ℝ} (ha : 1/10 ≤ a2) (haa : a2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    24 * J20 a2 a b phi = ∫ t, graphWeight (Fin.cons a2 (fun _ : Fin 4 => a))
      (Fin.cons a (fun _ => b)) phi t := by
  rw [← integral_congr_ae (section20_sum_ae ha haa hab hb phi)]
  rw [integral_finsetSum (f := fun p t => section20 a2 a b phi (graphPerm phi (fixLow p) t)) _ (fun p _ => (graphPerm_measurePreserving phi (fixLow p)).integrable_comp_of_integrable
    (section20_integrable ha hb phi))]
  simp only [integral_graphPerm]
  simp [J20, Fintype.card_perm, Nat.factorial]

theorem reciprocalRectangle_measurable {n : ℕ} (A B : Fin n → ℝ) :
    MeasurableSet (continuousRectangle A B) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem rectangle_density_nonneg {n : ℕ} {A B : Fin n → ℝ}
    (hA : ∀ i, 1/10 ≤ A i) {t : Fin n → ℝ} (ht : t ∈ continuousRectangle A B) :
    0 ≤ continuousDensity t := by
  apply Finset.prod_nonneg
  intro i _
  exact div_nonneg zero_le_one (by linarith [(ht i (mem_univ i)).1, hA i])

theorem graphWeight_rectangle_bound {n : ℕ} (A B : Fin (n+1) → ℝ) (phi c : ℝ)
    (hc : 0 < c) (hA : ∀ i, 1/10 ≤ A i) (hlast : c ≤ A (Fin.last n))
    (t : Fin n → ℝ) :
    0 ≤ graphWeight A B phi t ∧ graphWeight A B phi t ≤
      (1/c) * (continuousRectangle (fun i => A i.castSucc) (fun i => B i.castSucc)).indicator
        continuousDensity t := by
  let R := continuousRectangle (fun i : Fin n => A i.castSucc) (fun i => B i.castSucc)
  have hpos : ∀ t ∈ R, 0 ≤ continuousDensity t :=
    fun t ht => rectangle_density_nonneg (fun i => hA i.castSucc) ht
  by_cases ht : graphBox A B phi t
  · have hr : t ∈ R := by
      intro i _
      simpa only [append, Fin.snoc_castSucc, mem_Icc] using ht i.castSucc
    have hv : c ≤ phi - ∑ i, t i := by
      simpa only [append, Fin.snoc_last] using hlast.trans (ht (Fin.last n)).1
    have hp : (∏ i, append phi t i) = (∏ i, t i) * (phi - ∑ i, t i) := by
      rw [Fin.prod_univ_castSucc]
      simp only [append, Fin.snoc_castSucc, Fin.snoc_last]
    rw [graphWeight, ite_eq_left ht, hp, density_reciprocal, indicator_of_mem hr]
    exact ⟨mul_nonneg (div_nonneg zero_le_one (hc.le.trans hv)) (hpos t hr),
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc hv) (hpos t hr)⟩
  · rw [graphWeight, ite_eq_right ht]
    refine ⟨le_refl _, mul_nonneg (by positivity) ?_⟩
    by_cases hr : t ∈ R
    · rw [indicator_of_mem hr]
      exact hpos t hr
    · rw [indicator_of_notMem hr]

theorem reciprocalRectangle_log_integral {n : ℕ} (A B : Fin n → ℝ)
    (hA : ∀ i, 1/10 ≤ A i) (hAB : ∀ i, A i ≤ B i) :
    (∫ t in continuousRectangle A B, continuousDensity t) = ∏ i, Real.log (B i / A i) := by
  rw [continuousRectangle_factorization A B hAB]
  apply Finset.prod_congr rfl
  intro i _
  have ha : 0 < A i := by linarith [hA i]
  have hb : 0 < B i := ha.trans_le (hAB i)
  exact integral_one_div_of_pos ha hb

theorem graphWeight_integral_log_le {n : ℕ} (A B : Fin (n+1) → ℝ) (phi c : ℝ)
    (hc : 0 < c) (hA : ∀ i, 1/10 ≤ A i) (hAB : ∀ i, A i ≤ B i)
    (hlast : c ≤ A (Fin.last n)) (hi : Integrable (graphWeight A B phi)) :
    (∫ t, graphWeight A B phi t) ≤ (1/c) * ∏ i : Fin n, Real.log (B i.castSucc / A i.castSucc) := by
  let A' : Fin n → ℝ := fun i => A i.castSucc
  let B' : Fin n → ℝ := fun i => B i.castSucc
  have hm := reciprocalRectangle_measurable A' B'
  have hr := (integrable_indicator_iff hm).mpr
    (continuousRectangle_integrable A' B' (fun i => hA i.castSucc))
  calc
    _ ≤ ∫ t, (1/c) * (continuousRectangle A' B').indicator continuousDensity t :=
      integral_mono hi (hr.const_mul (1/c)) (fun t => (graphWeight_rectangle_bound A B phi c hc hA hlast t).2)
    _ = _ := by
      rw [integral_const_mul, integral_indicator hm,
        reciprocalRectangle_log_integral A' B' (fun i => hA i.castSucc) (fun i => hAB i.castSucc)]

theorem J21_log_cap {a b : ℝ} (ha : 1/10 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    J21 a b phi ≤ Real.log (b/a)^5 / (720*a) := by
  have ha0 : 0 < a := by linarith
  have h := graphWeight_integral_log_le (fun _ : Fin 6 => a) (fun _ => b) phi a ha0
    (fun _ => ha) (fun _ => hab) (le_refl a) (graphWeight21_integrable ha hb phi)
  rw [← J21_chamber_factor ha hb phi] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply (le_div_iff₀ (by positivity : 0 < 720*a)).mpr
  have h' := (mul_le_mul_of_nonneg_right h ha0.le)
  field_simp at h'
  nlinarith [h']

theorem J20_log_cap {a2 a b : ℝ} (ha : 1/10 ≤ a2) (haa : a2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    J20 a2 a b phi ≤ Real.log (a/a2) * Real.log (b/a)^3 / (24*a) := by
  have ha0 : 0 < a := by linarith
  have hA : ∀ i : Fin 5, (1:ℝ)/10 ≤ (Fin.cons a2 (fun _ => a) : Fin 5 → ℝ) i :=
    fun i => Fin.cases ha (fun _ => ha.trans haa) i
  have hAB : ∀ i : Fin 5, (Fin.cons a2 (fun _ => a) : Fin 5 → ℝ) i ≤ (Fin.cons a (fun _ => b) : Fin 5 → ℝ) i :=
    fun i => Fin.cases haa (fun _ => hab) i
  have h := graphWeight_integral_log_le (Fin.cons a2 (fun _ : Fin 4 => a))
    (Fin.cons a (fun _ => b)) phi a ha0 hA hAB (le_refl a)
    (graphWeight20_integrable ha haa hab hb phi)
  rw [← J20_chamber_factor ha haa hab hb phi, Fin.prod_univ_succ] at h
  simp only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  apply (le_div_iff₀ (by positivity : 0 < 24*a)).mpr
  have h' := mul_le_mul_of_nonneg_right h ha0.le
  field_simp at h'
  nlinarith [h']

theorem J21_nonneg {a b : ℝ} (ha : 1/10 ≤ a) (hb : b ≤ 1/2) (phi : ℝ) :
    0 ≤ J21 a b phi := by
  have ha0 : 0 < a := by linarith
  have h : (0:ℝ) ≤ ∫ t, graphWeight (fun _ : Fin 6 => a) (fun _ => b) phi t :=
    integral_nonneg (fun t : Fin 5 → ℝ =>
    (graphWeight_rectangle_bound (fun _ => a) (fun _ => b) phi a ha0
      (fun _ => ha) (le_refl a) t).1)
  rw [← J21_chamber_factor ha hb phi] at h
  linarith

theorem J20_nonneg {a2 a b : ℝ} (ha : 1/10 ≤ a2) (haa : a2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/2) (phi : ℝ) :
    0 ≤ J20 a2 a b phi := by
  have ha0 : 0 < a := by linarith
  have hA : ∀ i : Fin 5, (1:ℝ)/10 ≤ (Fin.cons a2 (fun _ => a) : Fin 5 → ℝ) i :=
    fun i => Fin.cases ha (fun _ => ha.trans haa) i
  have h : (0:ℝ) ≤ ∫ t, graphWeight (Fin.cons a2 (fun _ : Fin 4 => a)) (Fin.cons a (fun _ => b)) phi t :=
    integral_nonneg (fun t : Fin 4 → ℝ =>
    (graphWeight_rectangle_bound (Fin.cons a2 (fun _ => a)) (Fin.cons a (fun _ => b))
      phi a ha0 hA (le_refl a) t).1)
  rw [← J20_chamber_factor ha haa hab hb phi] at h
  linarith

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSourceLogCap

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open HighUnit

noncomputable def unitLogCap20 (a2 a b : ℝ) : ℝ :=
  Real.log (a/a2) * Real.log (b/a)^3 / (24*a)

noncomputable def unitLogCap21 (a b : ℝ) : ℝ := Real.log (b/a)^5 / (720*a)

theorem parameter_log_cap_bounds {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    1/10 ≤ 1/p.kappa2 ∧ 1/p.kappa2 ≤ 1/p.kappa3 ∧
      1/p.kappa3 ≤ 1/p.s ∧ 1/p.s ≤ 1/2 := by
  have h3 : 0 < p.kappa3 := by linarith [hp.s_le_kappa3]
  exact ⟨(parameter_outer_bounds hp hs).1,
    one_div_le_one_div_of_le h3 hp.kappa3_lt_kappa2.le,
    one_div_le_one_div_of_le (by linarith) hp.s_le_kappa3,
    (parameter_outer_bounds hp hs).2.2⟩

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitMassTheta

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open Finset Real HighUnit

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem trueLi_near_one {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      (N : ℝ) / log N ≤ (1 + τ) * logarithmicIntegral N := by
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * (1 + τ) / τ)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hTN : (T : ℝ) ≤ N := by exact_mod_cast ((le_max_right 4 T).trans hN)
  have hp : 2 * (1 + τ) ≤ (N : ℝ) * τ := (div_le_iff₀ hτ).mp (hT.trans hTN)
  have hl : 0 < log (N : ℝ) := log_pos (by linarith)
  have hli := box_trueLi_sub_lower (show (2 : ℝ) ≤ 2 by norm_num)
    (show (2 : ℝ) ≤ N by linarith)
  have hli2 : 0 ≤ logarithmicIntegral 2 :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by norm_num)
  calc
    _ ≤ (1 + τ) * (((N : ℝ) - 2) / log N) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hl.le
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem unitLogCap_pair_compact {a2 a b : ℝ}
    (ha : 1/10 ≤ a2) (haa : a2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    0 ≤ unitLogCap20 a2 a b + unitLogCap21 a b ∧
      unitLogCap20 a2 a b + unitLogCap21 a b ≤ 2000 := by
  have ha2 : 0 < a2 := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h10 : (1:ℝ) ≤ a / a2 := (le_div_iff₀ ha2).mpr (by linarith)
  have h11 : (1:ℝ) ≤ b / a := (le_div_iff₀ ha0).mpr (by linarith)
  have h50 : a / a2 ≤ 5 := (div_le_iff₀ ha2).mpr (by linarith)
  have h51 : b / a ≤ 5 := (div_le_iff₀ ha0).mpr (by linarith)
  have hl0 : 0 ≤ log (a/a2) := log_nonneg h10
  have hl1 : 0 ≤ log (b/a) := log_nonneg h11
  have hl5 : log (a/a2) ≤ 5 := (log_le_sub_one_of_pos (div_pos ha0 ha2)).trans (by linarith)
  have hl6 : log (b/a) ≤ 5 := (log_le_sub_one_of_pos (div_pos hb0 ha0)).trans (by linarith)
  have h20 : unitLogCap20 a2 a b ≤ 1000 := by
    unfold unitLogCap20
    calc
      _ ≤ (5:ℝ) * 5^3 / (24*(1/10)) := by gcongr; linarith
      _ ≤ 1000 := by norm_num
  have h21 : unitLogCap21 a b ≤ 1000 := by
    unfold unitLogCap21
    calc
      _ ≤ (5:ℝ)^5 / (720*(1/10)) := by gcongr; linarith
      _ ≤ 1000 := by norm_num
  constructor
  · unfold unitLogCap20 unitLogCap21
    positivity
  · linarith

theorem reciprocalMass_theta_payment {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) :
    wuSingularSeries N / log N * ((N:ℝ) / log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ≤
      boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) / 2 := by
  have h := omega3_source_theta_lower_singular hN hδ hδhi hb
  have heq : 2 * (wuSingularSeries N / log N * ((N:ℝ) / log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) =
      2 * wuSingularSeries N * (N:ℝ) / log N ^ 2 *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by ring
  linarith

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairClassicalPorts

namespace Wu2008DoubleSieve.MotherPair

open Finset Real

open scoped Classical

noncomputable def classicalIntegral (p : SecondFunctionalParameters) : Term → ℝ
  | .gammaFive => rectIntegral (1/p.S) (1/p.kappa2) (1/p.S) (1/p.kappa2)
  | .gammaSix => rectIntegral (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3)
  | .gammaSeven => rectIntegral (1/p.S) (1/p.kappa1) (1/p.S) (1/p.kappa1)
  | .gammaEight => rectIntegral (1/p.S) (1/p.kappa1) (1/p.kappa1) (1/p.kappa2)

theorem classical_cap {p : SecondFunctionalParameters} (hp : AnalyticParameters p) :
    CapAdmissible p.S (1/p.kappa3) := by
  obtain ⟨_,hab,hbc,hce,hef,hf⟩ := parameter_order hp
  exact ⟨hp.three_le_S,hp.S_le_five,(hab.trans hbc.le).trans hce.le,hef.trans_lt hf⟩

theorem classicalIntegral_bounds {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) : 0 ≤ classicalIntegral p j ∧
      classicalIntegral p j ≤ 16*(1/(1-2*(1/p.kappa3))) := by
  obtain ⟨ha,hab,hbc,hce,hef,hf⟩ := parameter_order hp
  have hU := hef.trans_lt hf
  have hA : (1/10:ℝ) ≤ 1/p.S := by linarith
  have hB := hA.trans hab
  have hC := hB.trans hbc.le
  have hAE := (hab.trans hbc.le).trans hce.le
  cases j with
  | gammaFive => exact rectIntegral_bounds hU hA (hab.trans hbc.le) hce.le hA (hab.trans hbc.le) hce.le
  | gammaSix => exact rectIntegral_bounds hU hA hab (hbc.le.trans hce.le) hC hce.le le_rfl
  | gammaSeven => exact rectIntegral_bounds hU hA hab (hbc.le.trans hce.le) hA hab (hbc.le.trans hce.le)
  | gammaEight => exact rectIntegral_bounds hU hA hab (hbc.le.trans hce.le) hB hbc.le hce.le

theorem rectLabels_subset_cap {S U B C D : ℝ} (hDU : D ≤ U)
    {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0<δ) (hδhi : δ<1/2) (hb : wuSourceBox k δ N i Δ V) :
    rectLabels N δ (convolutionWuWindows N Δ V) (1/S) B C D ⊆
      capLabels S U N δ (convolutionWuWindows N Δ V) := by
  intro x hx
  obtain ⟨hx,hp,hq,hpN,hqN,hpa,_hpb,_hqc,hqd,hpq⟩ := mem_filter.mp hx
  have hR := (gamma5Mass_support_geometry hN hδ hδhi hb (mem_product.mp hx).1).2.2.1
  exact mem_filter.mpr ⟨hx,hp,hq,hpN,hqN,hpa,hpq,
    hqd.trans_le (rpow_le_rpow_of_exponent_le hR.le hDU)⟩

theorem termLabels_subset_cap {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    (j : Term) {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0<δ) (hδhi : δ<1/2) (hb : wuSourceBox k δ N i Δ V) :
    termLabels p j N δ (convolutionWuWindows N Δ V) ⊆
      capLabels p.S (1/p.kappa3) N δ (convolutionWuWindows N Δ V) := by
  obtain ⟨_,_,hbc,hce,_,_⟩ := parameter_order hp
  cases j with
  | gammaFive => exact rectLabels_subset_cap hce.le hN hδ hδhi hb
  | gammaSix => exact rectLabels_subset_cap le_rfl hN hδ hδhi hb
  | gammaSeven => exact rectLabels_subset_cap (hbc.le.trans hce.le) hN hδ hδhi hb
  | gammaEight => exact rectLabels_subset_cap hce.le hN hδ hδhi hb

theorem termCount_le_fixedCount {i : ℕ} (p : SecondFunctionalParameters) (j : Term)
    (N : ℕ) (δ U : ℝ) (W : Fin i → Finset ℕ) (X : Finset Gamma5ClassicalLabel)
    (hX : X ⊆ capLabels p.S U N δ W) :
    termCount p j N δ W X ≤ fixedCount p.S N δ W X := by
  have hs : (∑ x ∈ X, (convolutionCoeff W x.1:ℝ)*
      (sourceSieveCount N (gamma5ClassicalProduct x) (x.1*N) (x.2.1:ℝ):ℝ)) ≤
      fixedCount p.S N δ W X := by
    apply sum_le_sum
    intro x hx
    have hz := (mem_filter.mp (hX hx)).2.2.2.2.2.1
    exact mul_le_mul_of_nonneg_left
      (gamma5Classical_source_count_antitone N (gamma5ClassicalProduct x) (x.1*N) hz)
      (Nat.cast_nonneg _)
  cases j with
  | gammaFive => exact le_rfl
  | gammaSix => exact le_rfl
  | gammaSeven => exact hs
  | gammaEight => exact hs

theorem term_mass (p : SecondFunctionalParameters) (hp : AnalyticParameters p) (k : ℕ)
    {δ ε : ℝ} (hδ : 0<δ) (hδhi : δ≤1/10) (hε : 0<ε) :
    ∃ T : ℕ, 4≤T ∧ ∀ N, T≤N → ∀ i Δ V, wuSourceBox k δ N i Δ V → ∀ j : Term,
      |gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
          (termLabels p j N δ (convolutionWuWindows N Δ V)) -
        classicalIntegral p j * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)| ≤
        ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨ha,hab,hbc,hce,hef,hf⟩ := parameter_order hp
  have hA : (1/10:ℝ) ≤ 1/p.S := by linarith
  obtain ⟨T,hT,hm⟩ := rectangle_mass hA ((hab.trans hbc.le).trans hce.le)
    (hef.trans_lt hf) k hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb j
  have hm' := hm N hN i Δ V hb
  cases j with
  | gammaFive => exact hm' _ _ _ _ le_rfl (hab.trans hbc.le) hce.le le_rfl (hab.trans hbc.le) hce.le
  | gammaSix => exact hm' _ _ _ _ le_rfl hab (hbc.le.trans hce.le) (hab.trans hbc.le) hce.le le_rfl
  | gammaSeven => exact hm' _ _ _ _ le_rfl hab (hbc.le.trans hce.le) le_rfl hab (hbc.le.trans hce.le)
  | gammaEight => exact hm' _ _ _ _ le_rfl hab (hbc.le.trans hce.le) hab hbc.le hce.le

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainMass

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def packingSmooth (U : ℝ) (v : ℝ × ℝ) : ℝ :=
  1 / (max (1/10:ℝ) v.1 * max (1/10:ℝ) v.2 * max (1-2*U) (1-v.1-v.2))

theorem packing_smooth_continuous {U : ℝ} (hU : U < 1/2) : Continuous (packingSmooth U) := by
  have hd (v : ℝ × ℝ) : 0 < max (1/10:ℝ) v.1 * max (1/10:ℝ) v.2 *
      max (1-2*U) (1-v.1-v.2) :=
    mul_pos (mul_pos ((by norm_num : (0:ℝ)<1/10).trans_le (le_max_left _ _))
      ((by norm_num : (0:ℝ)<1/10).trans_le (le_max_left _ _)))
      ((by linarith : 0<1-2*U).trans_le (le_max_left _ _))
  have hf : Continuous (fun v : ℝ × ℝ => max (1/10 : ℝ) v.1) :=
    continuous_const.max continuous_fst
  have hg : Continuous (fun v : ℝ × ℝ => max (1/10 : ℝ) v.2) :=
    continuous_const.max continuous_snd
  have hh : Continuous (fun v : ℝ × ℝ => max (1 - 2 * U) (1 - v.1 - v.2)) :=
    continuous_const.max ((continuous_const.sub continuous_fst).sub continuous_snd)
  exact continuous_const.div ((hf.mul hg).mul hh) (fun v => (hd v).ne')

theorem packing_smooth_eq {U t u : ℝ}
    (ht : t ∈ Icc (1/10:ℝ) U) (hu : u ∈ Icc (1/10:ℝ) U) :
    packingSmooth U (t,u) = gamma5MassKernel t u := by
  simp only [packingSmooth, gamma5MassKernel, max_eq_right ht.1, max_eq_right hu.1,
    max_eq_right (show 1-2*U ≤ 1-t-u by linarith [ht.2,hu.2])]

noncomputable def packingSmoothRectangle (U A B C D : ℝ) : ℝ :=
  ∫ t in A..B, ∫ u in C..D, packingSmooth U (t,u)

theorem packing_smooth_rectangle_continuous {U : ℝ} (hU : U < 1/2) :
    Continuous (fun z : ℝ × ℝ × ℝ × ℝ => packingSmoothRectangle U z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold packingSmoothRectangle
  apply gamma5Gain_moving_integral
  · apply gamma5Gain_moving_integral
    · exact (packing_smooth_continuous hU).comp (by fun_prop)
    · fun_prop
    · fun_prop
  · fun_prop
  · fun_prop

theorem packing_smooth_rectangle_eq {U A B C D : ℝ}
    (hA : 1/10 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D) (hD : D ≤ U) :
    packingSmoothRectangle U A B C D = rectIntegral A B C D := by
  unfold packingSmoothRectangle rectIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc A B := by simpa only [uIcc_of_le hAB] using ht
  dsimp only
  simp only [max_eq_left (ht'.2.trans hBC), min_eq_right hCD]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc C D := by simpa only [uIcc_of_le hCD] using hu
  exact packing_smooth_eq ⟨hA.trans ht'.1,ht'.2.trans (hBC.trans (hCD.trans hD))⟩
    ⟨hA.trans (hAB.trans (hBC.trans hu'.1)),hu'.2.trans hD⟩

theorem packing_inner_approx {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j)
    (hA0 : 1/10 ≤ r.A) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ r.A + τ < r.B - τ ∧ r.C + τ < r.D - τ ∧
      rectIntegral r.A r.B r.C r.D - ε <
        rectIntegral (r.A + τ) (r.B - τ) (r.C + τ) (r.D - τ) := by
  have ht : Tendsto (fun τ : ℝ =>
      packingSmoothRectangle r.D (r.A + τ) (r.B - τ) (r.C + τ) (r.D - τ))
      (𝓝 0) (𝓝 (packingSmoothRectangle r.D r.A r.B r.C r.D)) := by
    have hc : Continuous (fun τ : ℝ => (r.A + τ, r.B - τ, r.C + τ, r.D - τ)) := by fun_prop
    simpa only [Function.comp_def, add_zero, sub_zero] using
      ((packing_smooth_rectangle_continuous (by linarith [r.twiceD_lt_one] : r.D < 1/2)).comp hc).continuousAt.tendsto (x := (0 : ℝ))
  have he := ht.eventually (lt_mem_nhds (sub_lt_self _ hε))
  have hab : ∀ᶠ τ : ℝ in 𝓝 0, r.A + τ < r.B - τ :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using r.A_lt_B)
  have hcd : ∀ᶠ τ : ℝ in 𝓝 0, r.C + τ < r.D - τ :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using r.C_lt_D)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hab.and (hcd.and he))
  let τ := ρ / 2
  have hτ : 0 < τ := half_pos hρ
  obtain ⟨hA, hC, hI⟩ := hball (show dist τ 0 < ρ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
    dsimp [τ]
    linarith)
  refine ⟨τ, hτ, hA, hC, ?_⟩
  rw [packing_smooth_rectangle_eq hA0 r.A_lt_B.le r.B_lt_C.le r.C_lt_D.le le_rfl,
    packing_smooth_rectangle_eq (by linarith) hA.le
      (by linarith [r.B_lt_C]) hC.le (by linarith)] at hI
  exact hI

theorem term_mask_mass_summand_nonneg {p : SecondFunctionalParameters} (h : AnalyticParameters p) (j : Term) {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hb : wuSourceBox k δ N i Δ V)
    {x : Gamma5ClassicalLabel} (hx : x ∈ termLabels p j N δ (convolutionWuWindows N Δ V)) :
    0 ≤ (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
      wuSingularSeries (gamma5ClassicalProduct x * N) /
        ((Nat.totient (gamma5ClassicalProduct x) : ℝ) *
          log ((N : ℝ) ^ (1 / 2 - δ) / gamma5ClassicalProduct x)) := by
  have hg := classical_label_geometry (classical_cap h) hN hδ hδhi hb
    (termLabels_subset_cap h j hN hδ hδhi hb hx)
  have hs := wuSingularSeries_pos (gamma5ClassicalProduct x * N)
    (Nat.mul_pos hg.product_pos (by omega))
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le)
    (mul_nonneg (Nat.cast_nonneg _) (log_pos hg.level_gt_one).le)

theorem term_mask_mass_mono {p : SecondFunctionalParameters} (h : AnalyticParameters p) (j : Term) {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hb : wuSourceBox k δ N i Δ V)
    {X Y : Finset Gamma5ClassicalLabel} (hXY : X ⊆ Y)
    (hY : Y ⊆ termLabels p j N δ (convolutionWuWindows N Δ V)) :
    gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X ≤
      gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) Y := by
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg
      0 (by norm_num) (by exact_mod_cast hN))
  apply mul_le_mul_of_nonneg_left _ hli
  exact sum_le_sum_of_subset_of_nonneg hXY
    (fun x hx _ => term_mask_mass_summand_nonneg h j hN hδ hδhi hb (hY hx))

theorem term_mask_mass_nonneg {p : SecondFunctionalParameters} (h : AnalyticParameters p) (j : Term) {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hb : wuSourceBox k δ N i Δ V)
    {X : Finset Gamma5ClassicalLabel}
    (hX : X ⊆ termLabels p j N δ (convolutionWuWindows N Δ V)) :
    0 ≤ gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X := by
  simpa only [gamma5ClassicalMainMass, sum_empty, mul_zero] using
    term_mask_mass_mono h j hN hδ hδhi hb (empty_subset X) hX

theorem packing_contains_inner {p : SecondFunctionalParameters} {j : Term} (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hτ : 0 < τ) (r : GainRectangle p j) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      rectLabels N δ (convolutionWuWindows N Δ V)
        (r.A + τ) (r.B - τ) (r.C + τ) (r.D - τ) ⊆ packing N δ Δ V r := by
  filter_upwards [gamma5Gain_mesh_eventually k hδ hδhi (half_pos hτ),
    eventually_ge_atTop (2 : ℕ)] with N hm hN
  intro i Δ V hb x hx
  have hh := hm i Δ V hb
  have hstep := gamma5Gain_step_pos hh.2.1 hh.1
  have hsmall : ((k : ℝ) + 1) * gamma5GainStep (gamma5GainScale N δ V) Δ < τ / 2 := by
    simpa only [gamma5GainStep, mul_div_assoc] using hh.2.2
  have hstepτ : gamma5GainStep (gamma5GainScale N δ V) Δ < τ / 2 :=
    (le_mul_of_one_le_left hstep.le
      (by linarith [show (0 : ℝ) ≤ k by positivity] : (1 : ℝ) ≤ (k : ℝ) + 1)).trans_lt hsmall
  have him : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hb.1.trans (Nat.le_succ k)
  have hime : (i : ℝ) * log Δ / log (gamma5GainScale N δ V) < τ / 2 := by
    simpa only [gamma5GainStep, mul_div_assoc] using
      (mul_le_mul_of_nonneg_right him hstep.le).trans_lt hsmall
  obtain ⟨hxl,hp,hq,hpN,hqN,hpa,hpb,hqc,hqd,_⟩ := mem_filter.mp hx
  have hd := (mem_product.mp hxl).1
  have hRd := (gamma5Mass_support_geometry hN hδ (by linarith) hb hd).2.2.1
  have hp0 : (0:ℝ)<x.2.1 := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ)<x.2.2 := by exact_mod_cast hq.pos
  have hRd0 : 0<(N:ℝ)^(1/2-δ)/x.1 := by linarith
  have hcoords : r.A+τ ≤ gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1 ∧
      gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1 < r.B-τ ∧
      r.C+τ ≤ gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2 ∧
      gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2 < r.D-τ := by
    refine ⟨?_,?_,?_,?_⟩
    · apply (le_div_iff₀ (log_pos hRd)).mpr
      simpa only [log_rpow hRd0] using log_le_log (rpow_pos_of_pos hRd0 _) hpa
    · apply (div_lt_iff₀ (log_pos hRd)).mpr
      simpa only [log_rpow hRd0] using log_lt_log hp0 hpb
    · apply (le_div_iff₀ (log_pos hRd)).mpr
      simpa only [log_rpow hRd0] using log_le_log (rpow_pos_of_pos hRd0 _) hqc
    · apply (div_lt_iff₀ (log_pos hRd)).mpr
      simpa only [log_rpow hRd0] using log_lt_log hq0 hqd
  have hqR : (x.2.2:ℝ) ≤ (N:ℝ)^(1/2-δ)/x.1 := by
    apply hqd.le.trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hRd.le
      (show r.D-τ ≤ 1 by linarith [r.twiceD_lt_one])
  have hpR : (x.2.1:ℝ) ≤ (N:ℝ)^(1/2-δ)/x.1 := by
    apply hpb.le.trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hRd.le
      (show r.B-τ ≤ 1 by linarith [r.B_lt_C,r.C_lt_D,r.twiceD_lt_one])
  have hpd := gamma5Gain_coordinate_drift hN hδ hδhi hb hd hp.one_le hpR
  have hqd := gamma5Gain_coordinate_drift hN hδ hδhi hb hd hq.one_le hqR
  have hpt := (gamma5Gain_terminal_bounds hh.2.1 hh.1 r.A_lt_B.le).2.2
  have hqt := (gamma5Gain_terminal_bounds hh.2.1 hh.1 r.C_lt_D.le).2.2
  refine mem_product.mpr ⟨hd, mem_product.mpr ⟨?_, ?_⟩⟩
  · exact gamma5Gain_coordinate_window hh.2.1 hp hpN (by linarith [hcoords.1])
      (by linarith [hcoords.2.1])
  · exact gamma5Gain_coordinate_window hh.2.1 hq hqN (by linarith [hcoords.2.2.1])
      (by linarith [hcoords.2.2.2])

theorem packing_mass (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      (rectIntegral r.A r.B r.C r.D-ε)*
        boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
      gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) (packing N δ Δ V r) := by
  have hA : 1/10 ≤ r.A := by linarith [(parameter_order h).1,r.lowerP_lt_A]
  obtain ⟨τ,hτ,hAB,hCD,hcoef⟩ := packing_inner_approx r hA (half_pos hε)
  obtain ⟨TI,hi⟩ := eventually_atTop.mp (packing_contains_inner k hδ hδhi hτ r)
  obtain ⟨TA,ha⟩ := eventually_atTop.mp (packing_admission p h j r k hδ hδhi)
  obtain ⟨TM,hTM,hm⟩ := rectangle_mass (le_rfl : (1/10:ℝ) ≤ 1/10)
    (show 1/10 ≤ r.D by linarith [r.A_lt_B,r.B_lt_C,r.C_lt_D])
    (show r.D < 1/2 by linarith [r.twiceD_lt_one]) k hδ hδhi (half_pos hε)
  refine ⟨max TM (max TI TA),hTM.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb
  have hNM : TM ≤ N := (le_max_left _ _).trans hN
  have hNI : TI ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNA : TA ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := by have := hTM.trans hNM; omega
  have hsub := ha N hNA i Δ V hb
  have hmass := hm N hNM i Δ V hb (r.A+τ) (r.B-τ) (r.C+τ) (r.D-τ)
    (by linarith) hAB.le (by linarith [r.B_lt_C,r.C_lt_D])
    (by linarith [r.A_lt_B,r.B_lt_C]) hCD.le (by linarith)
  have htheta := gamma5Mass_theta_nonneg hN2 hδ (by linarith) hb
  have hmono := term_mask_mass_mono h j hN2 hδ (by linarith) hb (hi N hNI i Δ V hb) hsub
  have hpaid := mul_le_mul_of_nonneg_right hcoef.le htheta
  have hlow := (neg_le_abs _).trans hmass
  nlinarith

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairClassicalSource

namespace Wu2008DoubleSieve.MotherPair

open Finset Real

open scoped Classical

theorem classical_term_mask_upper (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (k : ℕ) (hk : 1≤k) {δ η ε : ℝ} (hδ : 0<δ) (hδhi : δ≤1/10)
    (hη : 0<η) (hε : 0<ε) :
    ∃ T : ℕ, 4≤T ∧ ∀ N, T≤N → Even N → ∀ i Δ V, wuSourceBox k δ N i Δ V →
      ∀ j : Term, ∀ X : Finset Gamma5ClassicalLabel,
      X ⊆ termLabels p j N δ (convolutionWuWindows N Δ V) →
      termCount p j N δ (convolutionWuWindows N Δ V) X ≤
        (1+η)^2*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X +
          ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,h⟩ := classical_mask_upper (classical_cap hp) k hk hδ hδhi hη hε
  refine ⟨T,hT,?_⟩
  intro N hN he i Δ V hb j X hX
  have hN2 : 2≤N := by omega
  have hs := hX.trans (termLabels_subset_cap hp j hN2 hδ (by linarith) hb)
  exact (termCount_le_fixedCount p j N δ _ _ X hs).trans (h N hN he i Δ V hb X hs)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainAssembly

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

theorem packing_sample_bounds {p : SecondFunctionalParameters} {j : Term}
    (r : GainRectangle p j) {δ : ℝ} (hδ : 0<δ) (hδhi : δ<1/2) :
    0 ≤ wuImprovementLimit true δ r.sample ∧ wuImprovementLimit true δ r.sample ≤ 1 := by
  simpa only [gamma5GainH, gamma5Gain_clip_eq ⟨r.sample_lower.le,r.sample_upper.le⟩]
    using gamma5Gain_H_bounds hδ hδhi r.sample

theorem term_count_partition {α : Type*} [Fintype α] {i : ℕ}
    (p : SecondFunctionalParameters) (j : Term) (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ)
    (L : Finset Gamma5ClassicalLabel) (P : α → Finset Gamma5ClassicalLabel)
    (hd : Pairwise (fun a b => Disjoint (P a) (P b))) (hs : ∀ a, P a ⊆ L) :
    termCount p j N δ W L = termCount p j N δ W (L \ univ.biUnion P) +
      ∑ a, termCount p j N δ W (P a) := by
  cases j <;> exact gamma5Gain_partition_sum L P hd hs _

theorem packing_finite_upper {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {α : Type*} [Fintype α] {i k N : ℕ} {δ Δ ρ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0<δ) (hδhi : δ<1/2) (hb : wuSourceBox k δ N i Δ V)
    (hρ : 0 ≤ ρ) (P : α → Finset Gamma5ClassicalLabel) (H : α → ℝ)
    (hd : Pairwise (fun a b => Disjoint (P a) (P b)))
    (hs : ∀ a, P a ⊆ termLabels p j N δ (convolutionWuWindows N Δ V))
    (hclass : termCount p j N δ (convolutionWuWindows N Δ V)
        (termLabels p j N δ (convolutionWuWindows N Δ V) \ univ.biUnion P) ≤
      (1+ρ)^2*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
        (termLabels p j N δ (convolutionWuWindows N Δ V) \ univ.biUnion P) +
      ρ*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V))
    (hcell : ∀ a, termCount p j N δ (convolutionWuWindows N Δ V) (P a) ≤
      (1-H a+ρ)*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) (P a)) :
    termCount p j N δ (convolutionWuWindows N Δ V)
        (termLabels p j N δ (convolutionWuWindows N Δ V)) ≤
      (1+ρ)^2*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
        (termLabels p j N δ (convolutionWuWindows N Δ V)) -
      ∑ a, H a*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) (P a) +
      ρ*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  exact gamma5Gain_finite_upper hρ
    (term_count_partition p j N δ _ _ P hd hs)
    (gamma5Gain_main_mass_partition N δ _ _ P hd hs)
    (fun a => term_mask_mass_nonneg h j hN hδ hδhi hb (hs a)) hclass hcell

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainFamily

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

theorem family_producers (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (F : Finset (GainRectangle p j)) (k : ℕ) (hk : 1 ≤ k) {δ ρ ζ : ℝ}
    (hδ : 0<δ) (hδhi : δ≤1/10) (hρ : 0<ρ) (hζ : 0<ζ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      1<Δ ∧ 1<gamma5GainScale N δ V ∧
      (∀ X : Finset Gamma5ClassicalLabel, X ⊆ termLabels p j N δ (convolutionWuWindows N Δ V) →
        termCount p j N δ (convolutionWuWindows N Δ V) X ≤
          (1+ρ)^2*gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) X +
          ρ*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      |gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
          (termLabels p j N δ (convolutionWuWindows N Δ V)) -
          classicalIntegral p j*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)| ≤
        ρ*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      ∀ r : F,
        (packing N δ Δ V r.val ⊆ termLabels p j N δ (convolutionWuWindows N Δ V) ∧
        termCount p j N δ (convolutionWuWindows N Δ V) (packing N δ Δ V r.val) ≤
          (1-wuImprovementLimit true δ r.val.sample+ρ)*gamma5ClassicalMainMass N δ
            (convolutionWuWindows N Δ V) (packing N δ Δ V r.val)) ∧
        (rectIntegral r.val.A r.val.B r.val.C r.val.D-ζ)*
          boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
          gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V) (packing N δ Δ V r.val) := by
  choose TP hTP4 hTP using (fun r : F => packing_actual p h j r.val k hδ hδhi hρ)
  choose TM hTM4 hTM using (fun r : F => packing_mass p h j r.val k hδ hδhi hζ)
  obtain ⟨TC,hTC4,hTC⟩ := classical_term_mask_upper p h k hk hδ hδhi hρ hρ
  obtain ⟨TT,hTT4,hTT⟩ := term_mass p h k hδ hδhi hρ
  obtain ⟨TG,hTG⟩ := eventually_atTop.mp
    (gamma5Gain_mesh_eventually k hδ hδhi (by norm_num : (0:ℝ)<1))
  let T := max TC (max TT (max TG (max (univ.sup TP) (univ.sup TM))))
  refine ⟨T,hTC4.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb
  have hNC : TC ≤ N := (le_max_left _ _).trans hN
  have hNT : TT ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNG : TG ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNP : ∀ r : F, TP r ≤ N := by
    intro r
    exact (le_sup (f := TP) (mem_univ r)).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hNM : ∀ r : F, TM r ≤ N := by
    intro r
    exact (le_sup (f := TM) (mem_univ r)).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  obtain ⟨hΔ,hR,_⟩ := hTG N hNG i Δ V hb
  refine ⟨hΔ,hR,hTC N hNC he i Δ V hb j,hTT N hNT i Δ V hb j,?_⟩
  intro r
  exact ⟨hTP r N (hNP r) he i Δ V hb,hTM r N (hNM r) i Δ V hb⟩

theorem fixed_family_original_upper (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (F : Finset (GainRectangle p j))
    (hF : (F : Set (GainRectangle p j)).Pairwise (fun r s => Disjoint (Set.Ico r.A r.B ×ˢ Set.Ico r.C r.D)
      (Set.Ico s.A s.B ×ˢ Set.Ico s.C s.D)))
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) j.index ≤
        (classicalIntegral p j -
          (∑ r ∈ F, wuImprovementLimit true δ r.sample * rectIntegral r.A r.B r.C r.D) + ε) *
        boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := classicalIntegral p j
  have hC : 0 ≤ C := (classicalIntegral_bounds h j).1
  let ρ := min 1 (ε/(16*(C+1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hpay : 16*(C+1)*ρ ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 16*(C+1) by positivity)).mp
      (min_le_right 1 (ε/(16*(C+1))))
    exact (mul_comm _ _).le.trans hh
  let ζ := ρ/((F.card:ℝ)+1)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζρ : (Fintype.card F:ℝ)*ζ ≤ ρ := by
    have heq : ((F.card:ℝ)+1)*ζ = ρ := mul_div_cancel₀ _ (by positivity)
    have hcard : Fintype.card F = F.card := Fintype.card_coe _
    rw [hcard]
    nlinarith only [heq,hζ.le]
  obtain ⟨T,hT4,hT⟩ := family_producers p h j F k hk hδ hδhi hρ hζ
  refine ⟨T,hT4,?_⟩
  intro N hN he i Δ V hb
  obtain ⟨hΔ,hR,hclass,htotal,hrect⟩ := hT N hN he i Δ V hb
  have hN2 : 2 ≤ N := by omega
  have hδhalf : δ < 1/2 := by linarith
  let W := convolutionWuWindows N Δ V
  let L := termLabels p j N δ W
  let P := fun r : F => packing N δ Δ V r.val
  let H := fun r : F => wuImprovementLimit true δ r.val.sample
  let J := fun r : F => rectIntegral r.val.A r.val.B r.val.C r.val.D
  let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) W
  let M := gamma5ClassicalMainMass N δ W L
  let G := ∑ r : F, H r * J r
  have hs : ∀ r : F, P r ⊆ L := fun r => (hrect r).1.1
  have hd : Pairwise (fun r s : F => Disjoint (P r) (P s)) := by
    intro r s hrs
    apply packing_disjoint hR hΔ
    exact hF r.property s.property (fun heq => hrs (Subtype.ext heq))
  have hθ : 0 ≤ Θ := gamma5Mass_theta_nonneg hN2 hδ hδhalf hb
  have hupper := packing_finite_upper h j hN2 hδ hδhalf hb hρ.le P H hd hs
    (hclass _ sdiff_subset)
    (fun r => (hrect r).1.2)
  have hgain : (G-2*ρ)*Θ ≤ ∑ r : F, H r*gamma5ClassicalMainMass N δ W (P r) := by
    apply gamma5Gain_weighted_transport (H := H) (J := J)
      (m := fun r => gamma5ClassicalMainMass N δ W (P r)) (ρ := ρ) (G := G) hθ hζ.le
      (fun r => packing_sample_bounds r.val hδ hδhalf)
      (fun r => (hrect r).2) hζρ
    exact sub_le_self _ hρ.le
  have hmass : M ≤ (C+ρ)*Θ := by
    have hh := (abs_le.mp htotal).2
    change M-C*Θ ≤ ρ*Θ at hh
    linarith only [hh]
  have hmass' := mul_le_mul_of_nonneg_left hmass (sq_nonneg (1+ρ))
  have hbudget := mul_le_mul_of_nonneg_right
    (gamma5Gain_budget (G := G) hC hρ.le hρ1 hpay) hθ
  have hG : G = ∑ r ∈ F, wuImprovementLimit true δ r.sample * rectIntegral r.A r.B r.C r.D := by
    exact Finset.sum_coe_sort F (fun r => wuImprovementLimit true δ r.sample * rectIntegral r.A r.B r.C r.D)
  rw [← termCount_eq_original p h j hN2 hδ hδhalf hb, ← hG]
  change termCount p j N δ W L ≤ (C-G+ε)*Θ
  change termCount p j N δ W L ≤ (1+ρ)^2*M -
    (∑ r : F, H r*gamma5ClassicalMainMass N δ W (P r)) + ρ*Θ at hupper
  nlinarith only [hupper,hgain,hmass',hbudget]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairGainUpper

namespace Wu2008DoubleSieve.MotherPair

open Finset Real

open scoped Classical

theorem original_gain_upper (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (j : Term) (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i Δ V, wuSourceBox k δ N i Δ V →
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) j.index ≤
          (classicalIntegral p j - gainIntegral p j δ + ε) *
            boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hδhalf : δ < 1/2 := by linarith
  obtain ⟨F,hF,hgain⟩ := sufficient_family hp j hδ hδhalf (half_pos hε)
  obtain ⟨T,hT,hcount⟩ := fixed_family_original_upper p hp j F hF k hk hδ hδhi (half_pos hε)
  refine ⟨T,hT,?_⟩
  intro N hN he i Δ V hb
  have hθ := gamma5Mass_theta_nonneg (by omega : 2 ≤ N) hδ hδhalf hb
  apply (hcount N hN he i Δ V hb).trans
  apply mul_le_mul_of_nonneg_right _ hθ
  linarith only [hgain]

theorem original_gain_upper_uniform (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i Δ V, wuSourceBox k δ N i Δ V → ∀ j : Term,
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) j.index ≤
          (classicalIntegral p j - gainIntegral p j δ + ε) *
            boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  choose T hT h using (fun j : Term => original_gain_upper p hp j k hk hδ hδhi hε)
  refine ⟨univ.sup T,(hT .gammaFive).trans (le_sup (mem_univ _)),?_⟩
  intro N hN he i Δ V hb j
  exact h j N ((le_sup (mem_univ j)).trans hN) he i Δ V hb

noncomputable def fourIntegralUpper (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  (classicalIntegral p .gammaFive - gainIntegral p .gammaFive δ) +
  (classicalIntegral p .gammaSix - gainIntegral p .gammaSix δ) +
  (classicalIntegral p .gammaSeven - gainIntegral p .gammaSeven δ) +
  (classicalIntegral p .gammaEight - gainIntegral p .gammaEight δ)

theorem original_four_gain_upper (p : SecondFunctionalParameters) (hp : AnalyticParameters p)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i Δ V, wuSourceBox k δ N i Δ V →
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 5 +
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 6 +
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 7 +
        secondFunctionalMotherGammaSum p N δ (convolutionWuWindows N Δ V) 8 ≤
          (fourIntegralUpper p δ + ε) *
            boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,h⟩ := original_gain_upper_uniform p hp k hk hδ hδhi (show 0 < ε/4 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN he i Δ V hb
  have h5 := h N hN he i Δ V hb .gammaFive
  have h6 := h N hN he i Δ V hb .gammaSix
  have h7 := h N hN he i Δ V hb .gammaSeven
  have h8 := h N hN he i Δ V hb .gammaEight
  simp only [Term.index] at h5 h6 h7 h8
  unfold fourIntegralUpper
  linarith only [h5,h6,h7,h8]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainBounds

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem classicalIntegral_literal (p : SecondFunctionalParameters) (j : Term) :
    classicalIntegral p j = ∫ t in (1/p.S)..(upperP p j),
      ∫ u in (min (upperQ p j) (max (lowerQ p j) t))..(upperQ p j),
        1/(t*u*(1-t-u)) := by
  cases j <;> rfl

theorem classical_inner_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) :
    IntervalIntegrable (fun u => 1/(t*u*(1-t-u))) volume
      (min (upperQ p j) (max (lowerQ p j) t)) (upperQ p j) := by
  have hc : ContinuousOn (fun u => 1/(t*u*(1-t-u)))
      (uIcc (min (upperQ p j) (max (lowerQ p j) t)) (upperQ p j)) := by
    apply continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul
        ((continuousOn_const.sub continuousOn_const).sub continuousOn_id))
    intro u hu
    apply ne_of_gt (pair_denominator_bound h j ?_).1
    apply (pairRegion_iff_slice h j ht u).mpr
    simpa only [uIcc_of_le (gain_start_bounds h j ht).2.2] using hu
  exact hc.intervalIntegrable

theorem classical_inner_eq_section {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) :
    (∫ u in (min (upperQ p j) (max (lowerQ p j) t))..(upperQ p j), 1/(t*u*(1-t-u))) =
    kernelSection (1/p.kappa3) (lowerQ p j) (upperQ p j) t / t := by
  unfold kernelSection
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc (min (upperQ p j) (max (lowerQ p j) t)) (upperQ p j) := by
    simpa only [gamma5MassSectionStart,uIcc_of_le (gain_start_bounds h j ht).2.2] using hu
  have hr := pairRegion_bounds h j ((pairRegion_iff_slice h j ht u).mpr hu')
  dsimp only
  rw [clipH_eq hr.2.1 hr.2.2.2]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem classical_outer_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : IntervalIntegrable
    (fun t => ∫ u in (min (upperQ p j) (max (lowerQ p j) t))..(upperQ p j),
      1/(t*u*(1-t-u))) volume (1/p.S) (upperP p j) := by
  obtain ⟨ha,hAB,hBU,hAC,hCD,hDU,hU⟩ := gain_endpoint_order h j
  have hA : (1/10:ℝ) ≤ 1/p.S := by linarith
  have hc := primeOrdered_continuous_of_lipschitz
    (fun x _ y _ => (kernelSection_regular hU (hA.trans hAC) hCD (hDU.trans hU.le)).2 x y)
  apply (primeOrdered_integrable hc ⟨hA,(hAB.trans hBU).trans hU.le⟩
    ⟨hA.trans hAB,hBU.trans hU.le⟩).congr
  intro t ht
  exact (classical_inner_eq_section h j
    (by simpa only [uIcc_of_le hAB] using uIoc_subset_uIcc ht)).symm

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairFeedbackGeometry

namespace Wu2008DoubleSieve.MotherPair

open Set Real MeasureTheory

open scoped Classical Topology Interval

noncomputable def feedbackJac (p : SecondFunctionalParameters) : Term → ℝ → ℝ
  | .gammaFive, _ => 1/p.S
  | .gammaSix, _ => 1/p.S
  | .gammaSeven, t => t
  | .gammaEight, t => t

noncomputable def feedbackU (p : SecondFunctionalParameters) (j : Term) (v t : ℝ) : ℝ :=
  1-t-feedbackJac p j t*v

noncomputable def feedbackLower (p : SecondFunctionalParameters) (j : Term) (v : ℝ) : ℝ :=
  match j with
  | .gammaFive | .gammaSix =>
    max (1/p.S) (max (1-v/p.S-upperQ p j) (1-v/p.S-1/2))
  | .gammaSeven | .gammaEight =>
    max (1/p.S) (max ((1-upperQ p j)/(v+1)) (1/(2*(v+1))))

noncomputable def feedbackUpper (p : SecondFunctionalParameters) (j : Term) (v : ℝ) : ℝ :=
  match j with
  | .gammaFive | .gammaSix =>
    min (upperP p j) (min (1-v/p.S-lowerQ p j) (min ((1-v/p.S)/2) (v/p.S)))
  | .gammaSeven | .gammaEight =>
    min (upperP p j) (min ((1-lowerQ p j)/(v+1)) (1/(v+2)))

theorem feedback_jac_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) :
    0 < feedbackJac p j t ∧ feedbackJac p j t ≤ 1 := by
  obtain ⟨ha,_,hBU,_,_,_,hU⟩ := gain_endpoint_order h j
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t ≤ 1 := by linarith [ht.2]
  have hA0 : 0 < 1/p.S := by linarith
  have hA1 : 1/p.S ≤ 1 := by linarith [ht.1]
  cases j <;> simp only [feedbackJac] <;> exact ⟨by assumption, by assumption⟩

theorem feedback_inverse_ratio {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) (v : ℝ) :
    Hratio p j t (feedbackU p j v t) = v := by
  have hS : p.S ≠ 0 := ne_of_gt (by linarith [h.three_le_S])
  have ht0 : t ≠ 0 := ne_of_gt (by
    have := (gain_endpoint_order h j).1
    linarith [ht.1])
  cases j <;> dsimp [Hratio, feedbackU, feedbackJac] <;> field_simp <;> ring

theorem feedback_fixed_section (A B C D q r t : ℝ) (hqr : q+r=1) :
    (A ≤ t ∧ t ≤ B ∧ C ≤ q-t ∧ q-t ≤ D ∧ t ≤ q-t ∧
      2*(q-t) ≤ 1 ∧ q-t+2*t ≤ 1) ↔
    max A (max (q-D) (q-1/2)) ≤ t ∧
      t ≤ min B (min (q-C) (min (q/2) r)) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨ha,hb,hc,hd,ho,h1,h2⟩
    exact ⟨⟨ha,by linarith,by linarith⟩,hb,by linarith,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hd,h1⟩,hb,hc,ho,h2⟩
    exact ⟨ha,hb,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem feedback_selected_section {A B C D v t : ℝ} (hA : 0 < A) (hv : 1 ≤ v) :
    (A ≤ t ∧ t ≤ B ∧ C ≤ 1-(v+1)*t ∧ 1-(v+1)*t ≤ D ∧
      t ≤ 1-(v+1)*t ∧ 2*(1-(v+1)*t) ≤ 1 ∧ 1-(v+1)*t+2*t ≤ 1) ↔
    max A (max ((1-D)/(v+1)) (1/(2*(v+1)))) ≤ t ∧
      t ≤ min B (min ((1-C)/(v+1)) (1/(v+2))) := by
  have hv1 : 0 < v+1 := by linarith
  have hv2 : 0 < v+2 := by linarith
  have hv12 : 0 < 2*(v+1) := by positivity
  simp only [max_le_iff, le_min_iff, div_le_iff₀ hv1, div_le_iff₀ hv12,
    le_div_iff₀ hv1, le_div_iff₀ hv2]
  constructor
  · rintro ⟨ha,hb,hc,hd,ho,h1,_⟩
    exact ⟨⟨ha,by nlinarith,by nlinarith⟩,hb,by nlinarith,by nlinarith⟩
  · rintro ⟨⟨ha,hd,h1⟩,hb,hc,ho⟩
    have ht : 0 < t := hA.trans_le ha
    exact ⟨ha,hb,by nlinarith,by nlinarith,by nlinarith,by nlinarith,
      by nlinarith [mul_nonneg (sub_nonneg.mpr hv) ht.le]⟩

theorem feedback_section_iff {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {v : ℝ} (hv : v ∈ Icc 1 3) (t : ℝ) :
    (t,feedbackU p j v t) ∈ gainRegion p j ↔
      t ∈ Icc (feedbackLower p j v) (feedbackUpper p j v) := by
  have he : ∀ u, (t,u) ∈ gainRegion p j ↔
      1/p.S ≤ t ∧ t ≤ upperP p j ∧ lowerQ p j ≤ u ∧ u ≤ upperQ p j ∧
        t ≤ u ∧ 2*u ≤ 1 ∧ u+2*t ≤ 1 := by
    intro u
    simp only [gainRegion, mem_ofPred_eq, pairRegion_iff h j, mem_Icc, max_le_iff,
      gamma5GainLegal]
    tauto
  rw [he]
  have ha : 0 < 1/p.S := by have := (gain_endpoint_order h j).1; linarith
  cases j with
  | gammaFive =>
    simpa only [feedbackU,feedbackJac,feedbackLower,feedbackUpper,mem_Icc,
      one_div_mul_eq_div, show 1-t-v/p.S = (1-v/p.S)-t by ring] using
      feedback_fixed_section (1/p.S) (upperP p .gammaFive) (lowerQ p .gammaFive)
        (upperQ p .gammaFive) (1-v/p.S) (v/p.S) t (by ring)
  | gammaSix =>
    simpa only [feedbackU,feedbackJac,feedbackLower,feedbackUpper,mem_Icc,
      one_div_mul_eq_div, show 1-t-v/p.S = (1-v/p.S)-t by ring] using
      feedback_fixed_section (1/p.S) (upperP p .gammaSix) (lowerQ p .gammaSix)
        (upperQ p .gammaSix) (1-v/p.S) (v/p.S) t (by ring)
  | gammaSeven =>
    simpa only [feedbackU,feedbackJac,feedbackLower,feedbackUpper,mem_Icc,
      show 1-t-t*v = 1-(v+1)*t by ring] using
      feedback_selected_section (B := upperP p .gammaSeven) (C := lowerQ p .gammaSeven)
        (D := upperQ p .gammaSeven) (t := t) ha hv.1
  | gammaEight =>
    simpa only [feedbackU,feedbackJac,feedbackLower,feedbackUpper,mem_Icc,
      show 1-t-t*v = 1-(v+1)*t by ring] using
      feedback_selected_section (B := upperP p .gammaEight) (C := lowerQ p .gammaEight)
        (D := upperQ p .gammaEight) (t := t) ha hv.1

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairFeedbackKernel

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

noncomputable def feedbackDensity (p : SecondFunctionalParameters) (j : Term) (v t : ℝ) : ℝ :=
  feedbackJac p j t / (t*feedbackU p j v t*(1-t-feedbackU p j v t))

noncomputable def feedbackMasked (p : SecondFunctionalParameters) (j : Term) (v t : ℝ) : ℝ :=
  if (t,feedbackU p j v t) ∈ gainRegion p j then feedbackDensity p j v t else 0

noncomputable def feedbackKernel (p : SecondFunctionalParameters) (j : Term) (v : ℝ) : ℝ :=
  ∫ t : ℝ, feedbackMasked p j v t

theorem feedback_density_fixed (p : SecondFunctionalParameters) (j : Term)
    (hj : j = .gammaFive ∨ j = .gammaSix) (hS : p.S ≠ 0) (v t : ℝ) :
    feedbackDensity p j v t = 1/(v*t*(1-v/p.S-t)) := by
  rcases hj with rfl | rfl <;> dsimp [feedbackDensity,feedbackU,feedbackJac] <;>
    field_simp <;> ring

theorem feedback_density_selected (p : SecondFunctionalParameters) (j : Term)
    (hj : j = .gammaSeven ∨ j = .gammaEight) {t : ℝ} (ht : t ≠ 0) (v : ℝ) :
    feedbackDensity p j v t = 1/(v*t*(1-(v+1)*t)) := by
  have he : t*(1-t-t*v)*(1-t-(1-t-t*v)) =
      t*(v*t*(1-(v+1)*t)) := by ring
  rcases hj with rfl | rfl <;> dsimp [feedbackDensity,feedbackU,feedbackJac] <;>
    rw [he, div_mul_cancel_left₀ ht, one_div]

theorem feedback_masked_measurable (p : SecondFunctionalParameters) (j : Term) :
    Measurable (fun z : ℝ × ℝ => feedbackMasked p j z.1 z.2) := by
  have hj : Measurable (fun z : ℝ × ℝ => feedbackJac p j z.2) := by
    cases j <;> dsimp [feedbackJac] <;> fun_prop
  have hu : Measurable (fun z : ℝ × ℝ => feedbackU p j z.1 z.2) := by
    exact (measurable_const.sub measurable_snd).sub (hj.mul measurable_fst)
  exact (hj.div ((measurable_snd.mul hu).mul
    ((measurable_const.sub measurable_snd).sub hu))).ite
      ((gain_region_measurable p j).preimage (measurable_snd.prodMk hu)) measurable_const

theorem feedback_masked_support {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : Function.support (fun z : ℝ × ℝ => feedbackMasked p j z.1 z.2) ⊆
      Icc (1:ℝ) 3 ×ˢ Icc (1/p.S) (1/p.kappa3) := by
  intro z hz
  have hr : (z.2,feedbackU p j z.1 z.2) ∈ gainRegion p j := by
    by_contra hn
    exact hz (ite_eq_right hn)
  have ht := ((pairRegion_iff h j _ _).mp hr.1).1
  have hv := gain_ratio_mem h j hr
  rw [feedback_inverse_ratio h j ht] at hv
  exact ⟨hv,ht.1,ht.2.trans (gain_endpoint_order h j).2.2.1⟩

theorem feedback_masked_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (v t : ℝ) :
    0 ≤ feedbackMasked p j v t ∧
      feedbackMasked p j v t ≤ 25/(1-2*(1/p.kappa3)) := by
  have hg : 0 < 1-2*(1/p.kappa3) := by
    have := (gain_endpoint_order h j).2.2.2.2.2.2
    linarith
  unfold feedbackMasked
  split_ifs with hr
  · have ht := ((pairRegion_iff h j _ _).mp hr.1).1
    have hJ := feedback_jac_bounds h j ht
    have hd := pair_denominator_bound h j hr.1
    refine ⟨div_nonneg hJ.1.le hd.1.le, ?_⟩
    exact (div_le_div₀ (by norm_num) hJ.2 (mul_pos (by norm_num) hg) hd.2).trans_eq
      (by field_simp)
  · exact ⟨le_rfl,by positivity⟩

theorem feedback_weighted_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {H : ℝ → ℝ} (hm : Measurable H) (hb : ∀ v, |H v| ≤ 1) :
    Integrable (fun z : ℝ × ℝ => H z.1 * feedbackMasked p j z.1 z.2) := by
  have hs : Function.support (fun z : ℝ × ℝ => H z.1 * feedbackMasked p j z.1 z.2) ⊆
      Icc (1:ℝ) 3 ×ˢ Icc (1/p.S) (1/p.kappa3) := by
    intro z hz
    apply feedback_masked_support h j
    intro he
    exact hz (by simp only [he,mul_zero])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  apply Measure.integrableOn_of_bounded (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    ((hm.comp measurable_fst).mul (feedback_masked_measurable p j)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖H z.1 * feedbackMasked p j z.1 z.2‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (feedback_masked_bounds h j z.1 z.2).1]
  exact (mul_le_mul_of_nonneg_right (hb z.1) (feedback_masked_bounds h j z.1 z.2).1).trans
    (by simpa only [one_mul] using (feedback_masked_bounds h j z.1 z.2).2)

theorem feedback_masked_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : Integrable (fun z : ℝ × ℝ => feedbackMasked p j z.1 z.2) := by
  simpa only [one_mul] using feedback_weighted_integrable h j
    (H := fun _ => 1) measurable_const (fun _ => by norm_num)

theorem feedback_kernel_nonnegative {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (v : ℝ) : 0 ≤ feedbackKernel p j v :=
  integral_nonneg (fun t => (feedback_masked_bounds h j v t).1)

theorem feedback_kernel_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : Integrable (feedbackKernel p j) :=
  (feedback_masked_integrable h j).integral_prod_left

theorem feedback_kernel_weighted_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {H : ℝ → ℝ} (hm : Measurable H) (hb : ∀ v, |H v| ≤ 1) :
    Integrable (fun v => H v * feedbackKernel p j v) := by
  have hi := (feedback_weighted_integrable h j hm hb).integral_prod_left
  simpa only [integral_const_mul,feedbackKernel] using hi

theorem feedback_kernel_section {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {v : ℝ} (hv : v ∈ Icc 1 3) :
    feedbackKernel p j v =
      if feedbackLower p j v < feedbackUpper p j v then
        ∫ t in (feedbackLower p j v)..(feedbackUpper p j v), feedbackDensity p j v t
      else 0 := by
  unfold feedbackKernel feedbackMasked
  simp_rw [feedback_section_iff h j hv, mem_Icc]
  split_ifs with hLU
  · exact gamma5Feedback_mask_interval _ hLU.le
  · exact gamma5Feedback_mask_zero _ (le_of_not_gt hLU)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairFeedbackTransport

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem feedback_weighted_pullback {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ : ℝ) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) (v : ℝ) :
    gamma5GainH δ v * feedbackMasked p j v t =
      feedbackJac p j t * gainKernel p j δ (t,feedbackU p j v t) := by
  unfold feedbackMasked gainKernel
  split_ifs with hr
  · rw [feedback_inverse_ratio h j ht]
    dsimp [feedbackDensity]
    ring
  · simp

theorem feedback_inner_substitution {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ t : ℝ) :
    (∫ u : ℝ, gainKernel p j δ (t,u)) =
      ∫ v : ℝ, gamma5GainH δ v * feedbackMasked p j v t := by
  by_cases ht : t ∈ Icc (1/p.S) (upperP p j)
  · have hJ := (feedback_jac_bounds h j ht).1
    simp_rw [feedback_weighted_pullback h j δ ht]
    rw [integral_const_mul]
    change _ = feedbackJac p j t * ∫ v : ℝ,
      (fun w => gainKernel p j δ (t,(1-t)-w)) (feedbackJac p j t*v)
    rw [Measure.integral_comp_mul_left (fun w => gainKernel p j δ (t,(1-t)-w)),smul_eq_mul,
      abs_of_pos (inv_pos.mpr hJ),
      integral_sub_left_eq_self (fun u => gainKernel p j δ (t,u)) volume (1-t)]
    rw [← mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul]
  · have hg (u : ℝ) : gainKernel p j δ (t,u) = 0 := by
      apply ite_eq_right
      exact fun hr => ht ((pairRegion_iff h j t u).mp hr.1).1
    have hm (v : ℝ) : feedbackMasked p j v t = 0 := by
      apply ite_eq_right
      exact fun hr => ht ((pairRegion_iff h j t _).mp hr.1).1
    simp only [hg,hm,mul_zero,integral_zero]

theorem feedback_kernel_support {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : Function.support (feedbackKernel p j) ⊆ Icc (1:ℝ) 3 := by
  intro v hv
  by_contra hn
  have he (t : ℝ) : feedbackMasked p j v t = 0 := by
    by_contra he
    exact hn (feedback_masked_support h j (a := (v,t)) he).1
  exact hv (by simp only [feedbackKernel,he,integral_zero])

theorem gainIntegral_feedback {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    gainIntegral p j δ =
      ∫ v in (1:ℝ)..3, wuImprovementLimit true δ v * feedbackKernel p j v := by
  have hm := (gamma5Gain_H_antitone hδ hδhi).measurable
  have hb : ∀ v, |gamma5GainH δ v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (gamma5Gain_H_bounds hδ hδhi v).1]
    exact (gamma5Gain_H_bounds hδ hδhi v).2
  rw [gain_integral_eq h j hδ hδhi]
  rw [show (∫ z : ℝ × ℝ, gainKernel p j δ z) = ∫ t, ∫ u, gainKernel p j δ (t,u) from
    integral_prod _ (gain_kernel_integrable h j hδ hδhi)]
  simp_rw [feedback_inner_substitution h j δ]
  rw [integral_integral_swap (f := fun t v => gamma5GainH δ v * feedbackMasked p j v t)
    (feedback_weighted_integrable h j hm hb).swap]
  simp_rw [integral_const_mul]
  change (∫ v : ℝ, gamma5GainH δ v * feedbackKernel p j v) = _
  have hs : Function.support (fun v => gamma5GainH δ v * feedbackKernel p j v) ⊆ Icc (1:ℝ) 3 := by
    intro v hv
    apply feedback_kernel_support h j
    intro he
    exact hv (by simp only [he,mul_zero])
  rw [truncatedSixthMass_integral_eq_interval (by norm_num : (1:ℝ) ≤ 3) hs]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv' : v ∈ Icc (1:ℝ) 3 := by simpa only [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] using hv
  change gamma5GainH δ v * feedbackKernel p j v = _
  rw [gamma5GainH,gamma5Gain_clip_eq hv']

theorem feedback_actual_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    IntervalIntegrable (fun v => wuImprovementLimit true δ v * feedbackKernel p j v)
      volume 1 3 := by
  have hm := (gamma5Gain_H_antitone hδ hδhi).measurable
  have hb : ∀ v, |gamma5GainH δ v| ≤ 1 := fun v => by
    rw [abs_of_nonneg (gamma5Gain_H_bounds hδ hδhi v).1]
    exact (gamma5Gain_H_bounds hδ hδhi v).2
  apply (feedback_kernel_weighted_integrable h j hm hb).intervalIntegrable.congr
  intro v hv
  have hv' : v ∈ Icc (1:ℝ) 3 := by
    simpa only [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] using uIoc_subset_uIcc hv
  change gamma5GainH δ v * feedbackKernel p j v = _
  rw [gamma5GainH,gamma5Gain_clip_eq hv']

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairFeedbackLog

namespace Wu2008DoubleSieve.MotherPair

open Set Real MeasureTheory

open scoped Classical Topology Interval

noncomputable def feedbackPole (p : SecondFunctionalParameters) : Term → ℝ → ℝ
  | .gammaFive, v => 1-v/p.S
  | .gammaSix, v => 1-v/p.S
  | .gammaSeven, v => 1/(v+1)
  | .gammaEight, v => 1/(v+1)

noncomputable def feedbackFactor (p : SecondFunctionalParameters) : Term → ℝ → ℝ
  | .gammaFive, v => 1/(v*(1-v/p.S))
  | .gammaSix, v => 1/(v*(1-v/p.S))
  | .gammaSeven, v => 1/v
  | .gammaEight, v => 1/v

noncomputable def feedbackLogKernel (p : SecondFunctionalParameters) (j : Term) (v : ℝ) : ℝ :=
  if v ∈ Icc 1 3 ∧ feedbackLower p j v < feedbackUpper p j v then
    feedbackFactor p j v * log
      (feedbackUpper p j v * (feedbackPole p j v-feedbackLower p j v) /
        (feedbackLower p j v * (feedbackPole p j v-feedbackUpper p j v)))
  else 0

theorem feedback_pole_geometry {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {v t : ℝ} (hv : v ∈ Icc 1 3)
    (ht : t ∈ Icc (feedbackLower p j v) (feedbackUpper p j v)) :
    0 < t ∧ t < feedbackPole p j v := by
  have hr := (feedback_section_iff h j hv t).mpr ht
  obtain ⟨hAt,_,htu,_⟩ := pairRegion_bounds h j hr.1
  have ht0 : 0 < t := by have := (gain_endpoint_order h j).1; linarith
  have hu0 : 0 < feedbackU p j v t := ht0.trans_le htu
  have hv1 : 0 < v+1 := by linarith [hv.1]
  refine ⟨ht0,?_⟩
  cases j <;> dsimp [feedbackPole,feedbackU,feedbackJac] at hu0 ⊢
  · rw [one_div_mul_eq_div] at hu0
    linarith
  · rw [one_div_mul_eq_div] at hu0
    linarith
  · apply (lt_div_iff₀ hv1).mpr
    nlinarith
  · apply (lt_div_iff₀ hv1).mpr
    nlinarith

theorem feedback_fixed_factor {q : ℝ} (hq : q ≠ 0) (v t : ℝ) :
    1/(v*t*(q-t)) = 1/(v*q)*firstFeedbackWeightedKernel q t := by
  dsimp [firstFeedbackWeightedKernel]
  field_simp

theorem feedback_density_weighted {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {v t : ℝ} (hv : v ∈ Icc 1 3)
    (ht : t ∈ Icc (feedbackLower p j v) (feedbackUpper p j v)) :
    feedbackDensity p j v t =
      feedbackFactor p j v * firstFeedbackWeightedKernel (feedbackPole p j v) t := by
  have hg := feedback_pole_geometry h j hv ht
  have hP : feedbackPole p j v ≠ 0 := ne_of_gt (hg.1.trans hg.2)
  have ht0 := hg.1.ne'
  have hv0 : v ≠ 0 := ne_of_gt (by linarith [hv.1])
  have hv1 : v+1 ≠ 0 := ne_of_gt (by linarith [hv.1])
  have hS : p.S ≠ 0 := ne_of_gt (by linarith [h.three_le_S])
  cases j with
  | gammaFive =>
    rw [feedback_density_fixed p .gammaFive (Or.inl rfl) hS]
    exact feedback_fixed_factor hP v t
  | gammaSix =>
    rw [feedback_density_fixed p .gammaSix (Or.inr rfl) hS]
    exact feedback_fixed_factor hP v t
  | gammaSeven =>
    rw [feedback_density_selected p .gammaSeven (Or.inl rfl) ht0]
    dsimp [feedbackFactor,feedbackPole,firstFeedbackWeightedKernel]
    field_simp
  | gammaEight =>
    rw [feedback_density_selected p .gammaEight (Or.inr rfl) ht0]
    dsimp [feedbackFactor,feedbackPole,firstFeedbackWeightedKernel]
    field_simp

theorem feedback_kernel_log {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (v : ℝ) : feedbackKernel p j v = feedbackLogKernel p j v := by
  by_cases hv : v ∈ Icc 1 3
  · rw [feedback_kernel_section h j hv]
    by_cases hLU : feedbackLower p j v < feedbackUpper p j v
    · rw [ite_eq_left hLU,feedbackLogKernel,ite_eq_left ⟨hv,hLU⟩]
      have hL := feedback_pole_geometry h j hv ⟨le_rfl,hLU.le⟩
      have hU := feedback_pole_geometry h j hv ⟨hLU.le,le_rfl⟩
      calc
        _ = ∫ t in (feedbackLower p j v)..(feedbackUpper p j v),
            feedbackFactor p j v * firstFeedbackWeightedKernel (feedbackPole p j v) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply feedback_density_weighted h j hv
          simpa only [uIcc_of_le hLU.le] using ht
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,
            firstFeedbackWeightedKernel_integral hL.1 hLU.le hU.2]
    · simp only [feedbackLogKernel,hv,hLU,and_false,ite_false]
  · have he : feedbackKernel p j v = 0 := by
      by_contra he
      exact hv (feedback_kernel_support h j he)
    simp only [he,feedbackLogKernel,hv,false_and,ite_false]

theorem feedback_log_nonnegative {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (v : ℝ) : 0 ≤ feedbackLogKernel p j v := by
  rw [← feedback_kernel_log h j]
  exact feedback_kernel_nonnegative h j v

theorem feedback_log_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : Integrable (feedbackLogKernel p j) := by
  have he : feedbackKernel p j = feedbackLogKernel p j := funext (feedback_kernel_log h j)
  rw [← he]
  exact feedback_kernel_integrable h j

theorem gainIntegral_feedbackLog {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    gainIntegral p j δ =
      ∫ v in (1:ℝ)..3, wuImprovementLimit true δ v * feedbackLogKernel p j v := by
  rw [gainIntegral_feedback h j hδ hδhi]
  simp_rw [feedback_kernel_log h j]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairFeedbackMain

namespace Wu2008DoubleSieve.MotherPair

open Set Real MeasureTheory SecondFunctionalParameters

open scoped Classical Topology Interval

theorem feedback_log_actual_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    IntervalIntegrable (fun v => wuImprovementLimit true δ v * feedbackLogKernel p j v)
      volume 1 3 := by
  have hi := feedback_actual_integrable h j hδ hδhi
  simpa only [feedback_kernel_log h j] using hi

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairClassicalTriangles

namespace Wu2008DoubleSieve.SecondFunctionalSignedCore

open Set MeasureTheory MotherPair

open scoped Interval

theorem diagonal_rectangle {a b : ℝ} (hab : a ≤ b) :
    rectIntegral a b a b = ∫ t in a..b, ∫ u in t..b, gamma5MassKernel t u := by
  unfold rectIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  simp only [max_eq_right ht.1, min_eq_right ht.2, gamma5MassKernel]

theorem adjacent_slices {p : SecondFunctionalParameters} (hp : AnalyticParameters p)
    {t : ℝ} (ht : t ∈ Icc (1/p.S) (1/p.kappa1)) :
    (∫ u in min (upperQ p .gammaSeven) (max (lowerQ p .gammaSeven) t)..
      upperQ p .gammaSeven, 1/(t*u*(1-t-u))) +
    (∫ u in min (upperQ p .gammaEight) (max (lowerQ p .gammaEight) t)..
      upperQ p .gammaEight, 1/(t*u*(1-t-u))) +
    (∫ u in min (upperQ p .gammaSix) (max (lowerQ p .gammaSix) t)..
      upperQ p .gammaSix, 1/(t*u*(1-t-u))) =
    ∫ u in t..(1/p.kappa3), gamma5MassKernel t u := by
  obtain ⟨_, _, hbc, hce, _, _⟩ := parameter_order hp
  have h7 := classical_inner_integrable hp .gammaSeven ht
  have h8 := classical_inner_integrable hp .gammaEight ht
  have h6 := classical_inner_integrable hp .gammaSix ht
  simp only [upperQ, lowerQ, max_eq_right ht.1, min_eq_right ht.2,
    max_eq_left ht.2, max_eq_left (ht.2.trans hbc.le), min_eq_right hbc.le,
    min_eq_right hce.le] at h7 h8 h6 ⊢
  rw [intervalIntegral.integral_add_adjacent_intervals h7 h8,
    intervalIntegral.integral_add_adjacent_intervals (h7.trans h8) h6]
  rfl

end Wu2008DoubleSieve.SecondFunctionalSignedCore

namespace Wu2008DoubleSieve.MotherPair

open Set MeasureTheory Real

open scoped Interval

theorem classical_gammaFive_triangle {p : SecondFunctionalParameters}
    (h : AnalyticParameters p) :
    classicalIntegral p .gammaFive = fourthRowClassicalTriangle p.S p.kappa2 :=
  SecondFunctionalSignedCore.diagonal_rectangle
    ((parameter_order h).2.1.trans (parameter_order h).2.2.1.le)

theorem classical_gammaSixSevenEight_strip {p : SecondFunctionalParameters}
    (h : AnalyticParameters p) :
    classicalIntegral p .gammaSix + classicalIntegral p .gammaSeven +
      classicalIntegral p .gammaEight =
      ∫ t in (1/p.S)..(1/p.kappa1), ∫ u in t..(1/p.kappa3), gamma5MassKernel t u := by
  have hab := (parameter_order h).2.1
  have ho6 := classical_outer_integrable h .gammaSix
  have ho7 := classical_outer_integrable h .gammaSeven
  have ho8 := classical_outer_integrable h .gammaEight
  rw [show classicalIntegral p .gammaSix + classicalIntegral p .gammaSeven +
      classicalIntegral p .gammaEight =
      (classicalIntegral p .gammaSeven + classicalIntegral p .gammaEight) +
        classicalIntegral p .gammaSix by ring]
  simp only [classicalIntegral_literal,upperP] at ho6 ho7 ho8 ⊢
  rw [← intervalIntegral.integral_add ho7 ho8,
    ← intervalIntegral.integral_add (ho7.add ho8) ho6]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  dsimp only
  exact SecondFunctionalSignedCore.adjacent_slices h ht

theorem classical_gammaSixSevenEight_triangles {p : SecondFunctionalParameters}
    (h : AnalyticParameters p) :
    classicalIntegral p .gammaSix + classicalIntegral p .gammaSeven +
      classicalIntegral p .gammaEight =
      fourthRowClassicalTriangle p.S p.kappa3 -
        fourthRowClassicalTriangle p.kappa1 p.kappa3 := by
  obtain ⟨ha,hab,hbc,hce,hef,hf⟩ := parameter_order h
  have hbe := hbc.le.trans hce.le
  have hae := hab.trans hbe
  have hi := (fourthRowClassical_triangle_fubini (by linarith : 0 < 1/p.S)
    hae (hef.trans_lt hf)).1
  have hi1 := hi.mono_set (show uIcc (1/p.S) (1/p.kappa1) ⊆
      uIcc (1/p.S) (1/p.kappa3) by
    rw [uIcc_of_le hab,uIcc_of_le hae]
    exact Icc_subset_Icc_right hbe)
  have hi2 := hi.mono_set (show uIcc (1/p.kappa1) (1/p.kappa3) ⊆
      uIcc (1/p.S) (1/p.kappa3) by
    rw [uIcc_of_le hbe,uIcc_of_le hae]
    exact Icc_subset_Icc_left hab)
  have he := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [classical_gammaSixSevenEight_strip h]
  unfold fourthRowClassicalTriangle
  linarith only [he]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureAssembly

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def truncatedSixthClosurePerturbedSum (gain : Bool) (δ η : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ truncatedSixthClosureInner gain δ n,
    max 0 (truncatedSixthClosureWeight gain δ n j - 15 * η) * truncatedSixthClosureRcoef δ n j

noncomputable def truncatedSixthClosureTotalR (gain : Bool) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ truncatedSixthClosureInner gain δ n, truncatedSixthClosureRcoef δ n j

theorem truncatedSixthClosure_totalR_nonneg (gain : Bool) (δ : ℝ) (n : ℕ) :
    0 ≤ truncatedSixthClosureTotalR gain δ n :=
  sum_nonneg (fun _ hj => truncatedSixthClosure_rcoef_nonneg hj)

theorem truncatedSixthClosure_perturbation (gain : Bool) (δ η : ℝ) (n : ℕ) :
    truncatedSixthClosureSum gain δ n - 15 * η * truncatedSixthClosureTotalR gain δ n ≤
      truncatedSixthClosurePerturbedSum gain δ η n := by
  unfold truncatedSixthClosureSum truncatedSixthClosureTotalR truncatedSixthClosurePerturbedSum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have h := mul_le_mul_of_nonneg_right
    (le_max_right 0 (truncatedSixthClosureWeight gain δ n j - 15 * η))
    (truncatedSixthClosure_rcoef_nonneg hj)
  simpa only [sub_mul] using h

theorem truncatedSixthClosure_inner_disjoint (δ : ℝ) (n : ℕ) :
    Disjoint (truncatedSixthClosureInner false δ n) (truncatedSixthClosureInner true δ n) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have hl : truncatedSixthLowerC δ / 2 < truncatedSixthClosureLo n j.2 :=
    (mem_filter.mp hj).2.1.2
  have hu : truncatedSixthClosureHi n j.2 ≤ truncatedSixthLowerC δ / 2 :=
    (mem_filter.mp hk).2.2.2
  linarith [truncatedSixthClosure_lo_lt_hi n j.2]

theorem truncatedSixthClosure_grid_pairs_disjoint {N n : ℕ} (hN : 1 < N) :
    Pairwise (fun j k : ℕ × ℕ =>
      Disjoint
        (truncatedSixthClosurePairs N (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
          (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2))
        (truncatedSixthClosurePairs N (truncatedSixthClosureLo n k.1) (truncatedSixthClosureHi n k.1)
          (truncatedSixthClosureLo n k.2) (truncatedSixthClosureHi n k.2))) := by
  intro j k hjk
  have hsep {i l : ℕ} (h : i < l) : truncatedSixthClosureHi n i ≤ truncatedSixthClosureLo n l := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show i + 1 ≤ l by omega)
  apply truncatedSixthMass_rectangle_disjoint hN
  rcases lt_trichotomy j.1 k.1 with h | h | h
  · exact Or.inl (hsep h)
  · have hne : j.2 ≠ k.2 := fun h2 => hjk (Prod.ext h h2)
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact Or.inr (Or.inr (Or.inl (hsep h2)))
    · exact Or.inr (Or.inr (Or.inr (hsep h2)))
  · exact Or.inr (Or.inl (hsep h))

theorem truncatedSixthClosure_counts_le_actual {N n : ℕ} {δ : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) :
    (∑ j ∈ truncatedSixthClosureInner false δ n,
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)) +
    (∑ j ∈ truncatedSixthClosureInner true δ n,
      truncatedSixthClosureCount N
        (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
        (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)) ≤
    (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
      ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  let K := truncatedSixthClosureInner false δ n ∪ truncatedSixthClosureInner true δ n
  let P := fun j : ℕ × ℕ => truncatedSixthClosurePairs N
    (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)
  have hsub : K.biUnion P ⊆ truncatedSixthLowerPairs N δ := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    rcases mem_union.mp hj with hj | hj
    all_goals
      have hg := truncatedSixthClosure_inner_geometry hj
      exact truncatedSixthClosure_pairs_subset hN hg.1 hg.2.1 hg.2.2 hp
  have hdisj : Set.PairwiseDisjoint (K : Set (ℕ × ℕ)) P := by
    intro j _ k _ hjk
    exact truncatedSixthClosure_grid_pairs_disjoint hN hjk
  have hact := truncatedSixthLower_mask_mass_le hN hδ _ hsub
  rw [sum_biUnion hdisj, show K = _ from rfl, sum_union (truncatedSixthClosure_inner_disjoint δ n)] at hact
  exact hact

theorem truncatedSixthClosure_family_count {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (truncatedSixthClosurePerturbedSum false δ η n +
        truncatedSixthClosurePerturbedSum true δ η n - ε) * truncatedSixthMassScale N ≤
      (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  let C : ℝ := (truncatedSixthClosureInner false δ n).card + (truncatedSixthClosureInner true δ n).card
  let e := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hclass := (eventually_all_finset (truncatedSixthClosureInner false δ n)).mpr
    (fun j hj => truncatedSixthClosure_classical_count hδ hδhi hη hηhi he hj)
  have hgain := (eventually_all_finset (truncatedSixthClosureInner true δ n)).mpr
    (fun j hj => truncatedSixthClosure_gain_count hδ hδhi hη he hj)
  filter_upwards [hclass, hgain, eventually_ge_atTop (4 : ℕ)] with N hclass hgain hN hEven
  have h1 := sum_le_sum (fun j hj => hclass j hj hEven)
  have h2 := sum_le_sum (fun j hj => hgain j hj hEven)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at h1 h2
  have hmain := (add_le_add h1 h2).trans (truncatedSixthClosure_counts_le_actual (by omega) hδ)
  have hbudget : C * e ≤ ε := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_right hbudget (truncatedSixthClosure_scale_nonneg hN)
  change (_ - _ * e) * truncatedSixthMassScale N + (_ - _ * e) * truncatedSixthMassScale N ≤ _ at hmain
  dsimp [C] at hpaid
  unfold truncatedSixthClosurePerturbedSum
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureEndpoint

namespace Wu2008DoubleSieve

open Real Filter

open scoped Classical Topology

theorem truncatedSixthClosure_actual_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨n, hmass⟩ := truncatedSixthClosure_sum_sufficient hδ hδhi (half_pos hε)
  let R := truncatedSixthClosureTotalR false δ n + truncatedSixthClosureTotalR true δ n
  have hR : 0 ≤ R := add_nonneg (truncatedSixthClosure_totalR_nonneg false δ n)
    (truncatedSixthClosure_totalR_nonneg true δ n)
  let η := min 1 (ε / (60 * (R + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhi : η ≤ 1 := min_le_left _ _
  have hηbound : η ≤ ε / (60 * (R + 1)) := min_le_right _ _
  have hbudget : 15 * η * R ≤ ε / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 60 * (R + 1))).mp hηbound
    nlinarith
  have hpert0 := truncatedSixthClosure_perturbation false δ η n
  have hpert1 := truncatedSixthClosure_perturbation true δ η n
  have hcoefficient :
      truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ - ε ≤
        truncatedSixthClosurePerturbedSum false δ η n +
          truncatedSixthClosurePerturbedSum true δ η n - ε / 4 := by
    dsimp [R] at hbudget
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (truncatedSixthClosure_family_count hδ hδhi hη hηhi (show 0 < ε / 4 by positivity) n)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hcount := hT N ((le_max_right _ _).trans hN) he
  have hmain := (mul_le_mul_of_nonneg_right hcoefficient (truncatedSixthClosure_scale_nonneg hN4)).trans hcount
  simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hmain

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthZeroDeltaClassical

namespace Wu2008DoubleSieve

open Set Real MeasureTheory

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem truncatedSixthZeroDelta_coefficient_zero {s : ℝ} (hs : s ≤ 2) :
    wuLowerCoefficient s = 0 := by
  simp only [wuLowerCoefficient, jr1965f_initial hs, mul_zero, zero_div]

theorem truncatedSixthZeroDelta_clip_zero {s : ℝ} (hs : s ≤ 2) :
    wuLowerCoefficient (truncatedSixthMassClip s) = 0 := by
  have hclip : truncatedSixthMassClip s = 2 := by
    exact max_eq_left ((min_le_right _ _).trans hs)
  rw [hclip]
  exact truncatedSixthZeroDelta_coefficient_zero le_rfl

noncomputable def truncatedSixthZeroDeltaRegular (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  wuLowerCoefficient (truncatedSixthMassClip (truncatedSixthLowerS δ v.1 v.2)) /
    truncatedSixthMassDenominator δ v

theorem truncatedSixthZeroDelta_regular_eq {δ x y : ℝ}
    (hδ : 0 ≤ δ)
    (hx : x ∈ Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta)
    (hy : y ∈ Icc truncatedSixthLowerBeta truncatedSixthLowerSigma) :
    truncatedSixthZeroDeltaRegular δ (x, y) =
      if truncatedSixthLowerRegion δ x y then
        wuLowerCoefficient (truncatedSixthLowerS δ x y) /
          (x * y * (truncatedSixthLowerC δ - x - y)) else 0 := by
  by_cases hr : truncatedSixthLowerRegion δ x y
  · simp only [truncatedSixthZeroDeltaRegular, ite_eq_left hr,
      truncatedSixthMass_clip_eq (truncatedSixthLower_region_bounds hδ hr).2.2.2,
      truncatedSixthMass_denominator_eq (v := (x, y)) hδ hr]
  · have hsum : ¬ x + y ≤ truncatedSixthLowerC δ - 2 * truncatedSixthLowerAlpha :=
      fun h => hr ⟨hx.1, hx.2, hy.1, hy.2, h⟩
    have hs : truncatedSixthLowerS δ x y ≤ 2 := by
      apply (div_le_iff₀ truncatedSixthLower_parameters.1).mpr
      linarith [lt_of_not_ge hsum]
    simp only [truncatedSixthZeroDeltaRegular, truncatedSixthZeroDelta_clip_zero hs, zero_div, ite_eq_right hr]

theorem truncatedSixthZeroDelta_regular_continuous :
    Continuous (fun p : ℝ × (ℝ × ℝ) => truncatedSixthZeroDeltaRegular p.1 p.2) := by
  have hs : Continuous (fun p : ℝ × (ℝ × ℝ) => truncatedSixthLowerS p.1 p.2.1 p.2.2) := by
    unfold truncatedSixthLowerS truncatedSixthLowerC
    fun_prop
  have hd : Continuous (fun p : ℝ × (ℝ × ℝ) => truncatedSixthMassDenominator p.1 p.2) := by
    unfold truncatedSixthMassDenominator truncatedSixthLowerC
    fun_prop
  exact (truncatedSixthMass_clipped_classical_continuous.comp hs).div hd
    (fun p => (truncatedSixthMass_denominator_pos p.1 p.2).ne')

noncomputable def truncatedSixthZeroDeltaExtension (δ : ℝ) : ℝ :=
  4 * ∫ x in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
    ∫ y in truncatedSixthLowerBeta..truncatedSixthLowerSigma,
      truncatedSixthZeroDeltaRegular δ (x, y)

theorem truncatedSixthZeroDelta_extension_eq {δ : ℝ} (hδ : 0 ≤ δ) :
    truncatedSixthZeroDeltaExtension δ = truncatedSixthLowerFdelta δ := by
  unfold truncatedSixthZeroDeltaExtension truncatedSixthLowerFdelta
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le truncatedSixthLower_parameters.2.1.le] at hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le truncatedSixthLower_parameters.2.2.1.le] at hy
  exact truncatedSixthZeroDelta_regular_eq hδ hx hy

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthZeroDeltaLimit

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

theorem truncatedSixthZeroDelta_extension_continuous :
    Continuous truncatedSixthZeroDeltaExtension := by
  have hinner : Continuous (fun p : ℝ × ℝ =>
      ∫ y in Icc truncatedSixthLowerBeta truncatedSixthLowerSigma,
        truncatedSixthZeroDeltaRegular p.1 (p.2, y)) := by
    apply continuous_parametric_integral_of_continuous
      (f := fun (p : ℝ × ℝ) (y : ℝ) => truncatedSixthZeroDeltaRegular p.1 (p.2, y))
      (μ := volume) _ isCompact_Icc
    change Continuous (fun p : (ℝ × ℝ) × ℝ => truncatedSixthZeroDeltaRegular p.1.1 (p.1.2, p.2))
    exact truncatedSixthZeroDelta_regular_continuous.comp
      (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.1.2, p.2)))
      (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) by fun_prop)
  have houter : Continuous (fun δ : ℝ =>
      ∫ x in Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta,
        ∫ y in Icc truncatedSixthLowerBeta truncatedSixthLowerSigma,
          truncatedSixthZeroDeltaRegular δ (x, y)) :=
    continuous_parametric_integral_of_continuous
      (f := fun (δ x : ℝ) => ∫ y in Icc truncatedSixthLowerBeta truncatedSixthLowerSigma,
        truncatedSixthZeroDeltaRegular δ (x, y)) (μ := volume) hinner isCompact_Icc
  have heq (δ : ℝ) : truncatedSixthZeroDeltaExtension δ =
      4 * ∫ x in Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta,
        ∫ y in Icc truncatedSixthLowerBeta truncatedSixthLowerSigma,
          truncatedSixthZeroDeltaRegular δ (x, y) := by
    unfold truncatedSixthZeroDeltaExtension
    rw [intervalIntegral.integral_of_le truncatedSixthLower_parameters.2.1.le,
      ← integral_Icc_eq_integral_Ioc]
    simp_rw [intervalIntegral.integral_of_le truncatedSixthLower_parameters.2.2.1.le,
      ← integral_Icc_eq_integral_Ioc]
  change Continuous (fun δ => truncatedSixthZeroDeltaExtension δ)
  simp_rw [heq]
  exact houter.const_mul 4

theorem truncatedSixthZeroDelta_Fdelta_right_limit :
    Tendsto truncatedSixthLowerFdelta (𝓝[>] (0 : ℝ)) (𝓝 truncatedSixthLowerF6lin) := by
  have hlim : Tendsto truncatedSixthZeroDeltaExtension (𝓝[>] (0 : ℝ))
      (𝓝 (truncatedSixthZeroDeltaExtension 0)) :=
    truncatedSixthZeroDelta_extension_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [truncatedSixthZeroDelta_extension_eq (le_refl 0)] at hlim
  change Tendsto truncatedSixthZeroDeltaExtension (𝓝[>] (0 : ℝ)) (𝓝 truncatedSixthLowerF6lin) at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact truncatedSixthZeroDelta_extension_eq (le_of_lt hδ)

theorem truncatedSixthZeroDelta_Fdelta_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 100 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 →
        |truncatedSixthLowerFdelta δ - truncatedSixthLowerF6lin| < ε := by
  obtain ⟨r, hr, hclose⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp truncatedSixthZeroDelta_Fdelta_right_limit ε hε
  refine ⟨min r (1 / 100), lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  intro δ hδ hδ0
  have hdist : dist δ 0 < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hδ0.trans_le (min_le_left _ _)
  exact (show dist (truncatedSixthLowerFdelta δ) truncatedSixthLowerF6lin < ε from
    hclose hδ hdist)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthZeroDeltaEndpoint

namespace Wu2008DoubleSieve

open Real

open scoped Classical

theorem truncatedSixthZeroDelta_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 100 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 →
        ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
          (truncatedSixthLowerF6lin + truncatedSixthLowerHadmdelta δ - ε) *
            wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
          (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
            ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
            ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨δ0, hδ0, hδ0hi, hclose⟩ := truncatedSixthZeroDelta_Fdelta_close (half_pos hε)
  refine ⟨δ0, hδ0, hδ0hi, ?_⟩
  intro δ hδ hδsmall
  have hclassical := (abs_lt.mp (hclose δ hδ hδsmall)).1
  obtain ⟨T, hT, hcount⟩ :=
    truncatedSixthClosure_actual_lower hδ (hδsmall.trans_le hδ0hi) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  intro N hN he
  have hcoef : truncatedSixthLowerF6lin + truncatedSixthLowerHadmdelta δ - ε ≤
      truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ - ε / 2 := by
    linarith
  have hmain := mul_le_mul_of_nonneg_right hcoef
    (truncatedSixthClosure_scale_nonneg (hT.trans hN))
  have hmain' :
      (truncatedSixthLowerF6lin + truncatedSixthLowerHadmdelta δ - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ - ε / 2) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hmain
  exact hmain'.trans (hcount N hN he)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase5Positive

namespace Wu2008DoubleSieve.HighSixPhase5

open Real Set MeasureTheory

noncomputable section

def jLog (v : ℝ) : ℝ := (179/50)*log v/((v+1)*(179/50-1-v))

def lowerPrimitive (v : ℝ) : ℝ :=
  (3330663700/68782062249)*v+(387091900/2547483787)*v^2/2-
  (43240145000/68782062249)*v^3/3+(1404000000/2547483787)*v^4/4-
  (8450000000/68782062249)*v^5/5

def upperPrimitive (v : ℝ) : ℝ := (v-1)^2/4-(v-1)^3/(6*q)

theorem lowerPoly_integral : (∫ v in q..r, lowerPoly v) = 23865281381837/906685144566318 := by
  have h : (∫ v in q..r, lowerPoly v) = lowerPrimitive r-lowerPrimitive q := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := lowerPrimitive)
    · intro x _
      have h1 := (hasDerivAt_id x).const_mul (3330663700/68782062249)
      have h2 := (((hasDerivAt_id x).pow 2).const_mul (387091900/2547483787)).div_const 2
      have h3 := (((hasDerivAt_id x).pow 3).const_mul (43240145000/68782062249)).div_const 3
      have h4 := (((hasDerivAt_id x).pow 4).const_mul (1404000000/2547483787)).div_const 4
      have h5 := (((hasDerivAt_id x).pow 5).const_mul (8450000000/68782062249)).div_const 5
      convert (((h1.add h2).sub h3).add h4).sub h5 using 1 <;>
        first | rfl | (dsimp [lowerPoly,d,e,q,r]; ring)
    · exact (by unfold lowerPoly; fun_prop : Continuous lowerPoly).intervalIntegrable _ _
  rw [h]
  norm_num [lowerPrimitive,q,r]

theorem upperPoly_integral : (∫ v in (1 : ℝ)..q, upperPoly v) = 377883/41299375 := by
  have h : (∫ v in (1 : ℝ)..q, upperPoly v) = upperPrimitive q-upperPrimitive 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := upperPrimitive)
    · intro x _
      have h0 := (hasDerivAt_id x).sub_const 1
      convert ((h0.pow 2).div_const 4).sub ((h0.pow 3).div_const (6*q)) using 1 <;>
        first | rfl | (dsimp [upperPoly]; ring)
    · exact (by unfold upperPoly; fun_prop : Continuous upperPoly).intervalIntegrable _ _
  rw [h]
  norm_num [upperPrimitive,q]

theorem baseLog_continuous {a b : ℝ} (ha : 1 ≤ a) : ContinuousOn baseLog (Icc a b) := by
  unfold baseLog
  apply ContinuousOn.div
  · exact continuousOn_id.log (fun x hx => by change x ≠ 0; linarith [hx.1])
  · exact continuousOn_id.add continuousOn_const
  · intro x hx
    change x + 1 ≠ 0
    exact (show 0 < x + 1 by linarith [hx.1]).ne'

set_option maxHeartbeats 1200000 in

theorem combined_continuous : ContinuousOn combined (Icc q r) := by
  unfold combined
  apply ContinuousOn.div
  · apply ContinuousOn.mul
    · exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
          continuousOn_const)
    · exact continuousOn_id.log (fun x hx => by change x ≠ 0; norm_num [q] at hx; linarith [hx.1])
  · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_id.add continuousOn_const)
  · intro x hx
    have h1 : 0 < 179/50-1-x := by norm_num [r] at hx; linarith [hx.2]
    have h2 : 0 < x+1 := by norm_num [q] at hx; linarith [hx.1]
    change 2 * (179/50-1-x) * (x+1) ≠ 0
    exact (mul_pos (mul_pos (by norm_num) h1) h2).ne'

theorem combined_integral_lower :
    23865281381837/906685144566318 ≤ ∫ v in q..r, combined v := by
  rw [← lowerPoly_integral]
  apply intervalIntegral.integral_mono_on (by norm_num [q,r])
    ((by unfold lowerPoly; fun_prop : Continuous lowerPoly).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le (show q ≤ r by norm_num [q,r])] using combined_continuous))
  exact fun v hv => combined_lower hv

theorem baseLog_integral_upper : (∫ v in (1 : ℝ)..q, baseLog v) ≤ 377883/41299375 := by
  rw [← upperPoly_integral]
  apply intervalIntegral.integral_mono_on (by norm_num [q])
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le (show (1 : ℝ) ≤ q by norm_num [q])] using baseLog_continuous (b := q) le_rfl))
    ((by unfold upperPoly; fun_prop : Continuous upperPoly).intervalIntegrable _ _)
  exact fun v hv => baseLog_upper hv

theorem original_J_change :
    (∫ u in (1-1/(13/5) : ℝ)..(1-1/(179/50)),
      log ((179/50)*u-1)/(u*(1-u))) = ∫ v in q..r, jLog v := by
  calc
    _ = ∫ u in (1-1/(13/5) : ℝ)..(1-1/(179/50)), (179/50)*jLog ((179/50)*u-1) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      have hu0 : u ≠ 0 := by norm_num at hu; linarith [hu.1]
      have hu1 : 1-u ≠ 0 := by norm_num at hu; linarith [hu.2]
      have hu3 : 179-u*179 ≠ 0 := by intro he; apply hu1; linarith
      unfold jLog
      field_simp
      ring_nf
      field_simp [hu3]
      ring
    _ = (179/50)*(∫ u in (1-1/(13/5) : ℝ)..(1-1/(179/50)), jLog ((179/50)*u-1)) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := by
      have h := intervalIntegral.smul_integral_comp_mul_sub (f := jLog)
        (a := (1-1/(13/5) : ℝ)) (b := 1-1/(179/50)) (179/50) 1
      norm_num [q,r,smul_eq_mul] at h ⊢
      exact h

theorem original_A_change :
    (∫ v in (2 : ℝ)..(179/50-1), log (v-1)/v) = ∫ v in (1 : ℝ)..r, baseLog v := by
  calc
    _ = ∫ v in (2 : ℝ)..(179/50-1), baseLog (v-1) := by
      apply intervalIntegral.integral_congr
      intro v _
      simp [baseLog]
    _ = _ := by
      have h := intervalIntegral.integral_comp_sub_right (f := baseLog)
        (a := (2 : ℝ)) (b := 179/50-1) 1
      simpa only [r, show (2 : ℝ)-1=1 by norm_num, show (179/50 : ℝ)-1-1=79/50 by norm_num] using h

set_option maxHeartbeats 1200000 in

theorem original_combined :
    firstFunctionalGainPsiOne (13/5) (179/50) =
      (∫ v in q..r, combined v)-(∫ v in (1 : ℝ)..q, baseLog v)-
        omega3XIntegralEnvelope (13/5) (179/50) := by
  have hbase1 : IntervalIntegrable baseLog volume 1 q :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le (show (1 : ℝ) ≤ q by norm_num [q])] using baseLog_continuous (b := q) le_rfl)
  have hbase2 : IntervalIntegrable baseLog volume q r :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le (show q ≤ r by norm_num [q,r])] using baseLog_continuous (b := r) (show 1 ≤ q by norm_num [q]))
  have hj : ContinuousOn jLog (Icc q r) := by
    unfold jLog
    apply ContinuousOn.div
    · exact continuousOn_const.mul (continuousOn_id.log (fun x hx => by change x ≠ 0; norm_num [q] at hx; linarith [hx.1]))
    · exact (continuousOn_id.add continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id)
    · intro x hx
      have h1 : 0 < 179/50-1-x := by norm_num [r] at hx; linarith [hx.2]
      have h2 : 0 < x+1 := by norm_num [q] at hx; linarith [hx.1]
      change (x+1) * (179/50-1-x) ≠ 0
      exact (mul_pos h2 h1).ne'
  have hji : IntervalIntegrable jLog volume q r :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le (show q ≤ r by norm_num [q,r])] using hj)
  have hid : (∫ v in q..r, combined v) = (1/2)*(∫ v in q..r, jLog v)-(∫ v in q..r, baseLog v) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hji.const_mul _) hbase2]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num [q,r])] at hv
    have h1 : 179/50-1-v ≠ 0 := by norm_num [r] at hv; linarith [hv.2]
    have h2 : v+1 ≠ 0 := by norm_num [q] at hv; linarith [hv.1]
    have h3 : 129-v*50 ≠ 0 := by intro he; apply h1; linarith
    change (2 + 2 * v - 179/50) * log v / (2 * (179/50-1-v) * (v+1)) =
      1/2 * ((179/50) * log v / ((v+1) * (179/50-1-v))) - log v / (v+1)
    have halgebra (a b L : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
        (a - b) * L / (2 * b * a) =
          1/2 * ((b+a) * L / (a*b)) - L/a := by
      field_simp [ha, hb]
      ring
    convert halgebra (v+1) (179/50-1-v) (log v) h2 h1 using 1 <;> ring_nf
  have hadd := intervalIntegral.integral_add_adjacent_intervals hbase1 hbase2
  unfold firstFunctionalGainPsiOne
  rw [original_J_change,original_A_change]
  linarith only [hid,hadd]

theorem psi_lower :
    (3629895479136046171/1363514967405501300000 : ℝ) ≤
      firstFunctionalGainPsiOne (13/5) (179/50) := by
  rw [original_combined]
  linarith only [combined_integral_lower,baseLog_integral_upper,envelope_upper]

theorem psi_positive : 0 < firstFunctionalGainPsiOne (13/5) (179/50) := by
  exact lt_of_lt_of_le (by norm_num) psi_lower

end

end Wu2008DoubleSieve.HighSixPhase5

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase7Feedback

namespace Wu2008DoubleSieve.HighSixPhase7

open Real Set MeasureTheory

noncomputable section

def seed : ℝ := 4193986163027492227/1772569457627151690000

end

end Wu2008DoubleSieve.HighSixPhase7

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase9Shape

namespace Wu2008DoubleSieve.HighSixPhase9

open Real Set MeasureTheory

noncomputable def amplitude (δ : ℝ) : ℝ := wuImprovementLimit true δ (13/5)

theorem amplitude_nonneg {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ amplitude δ :=
  wuImprovementLimit_nonneg true hδ (by linarith) (by norm_num) (by norm_num)

noncomputable section

theorem h_linear {δ u : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hu : u ∈ Icc (2 : ℝ) (18/5)) :
    (amplitude δ)*(5/13)*(18/5-u) ≤ wuImprovementLimit false δ u := by
  have hc := wuImprovementLimit_lower_cross (s := u) (t := (18/5 : ℝ))
    hδ (by linarith) hu.1 hu.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg false hδ (by linarith : δ < 1/2)
    (s := (18/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ v in (u-1)..(13/5 : ℝ), (amplitude δ)*(5/13)) ≤
      ∫ v in (u-1)..(13/5 : ℝ), wuImprovementLimit true δ v/v := by
    apply intervalIntegral.integral_mono_on (by linarith [hu.2]) intervalIntegrable_const
      (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
        (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num))
    intro v hv
    have hs : amplitude δ ≤ wuImprovementLimit true δ v :=
      wuImprovementLimit_upper_antitone hδ (by linarith)
        ⟨by linarith [hu.1,hv.1],by linarith [hv.2]⟩
        ⟨by norm_num,by norm_num⟩ hv.2
    apply (le_div_iff₀ (by linarith [hu.1,hv.1])).2
    have hh := mul_le_mul_of_nonneg_left hv.2 (amplitude_nonneg hδ hδhi)
    nlinarith only [hs,hh]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith only [hc,hn,hm]

theorem linear_integral (a b k : ℝ) :
    (∫ u in a..b, k*(b-u)) = k/2*(b-a)^2 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(k/2)*(b-x)^2) (k*(b-u)) u := by
    intro u
    have hh := (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 2).const_mul (-(k/2))
    convert hh using 1 <;> first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable (fun u : ℝ => k*(b-u)) volume a b :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) hi
  calc
    _ = -(k/2)*(b-b)^2-(-(k/2)*(b-a)^2) := hf
    _ = _ := by ring

theorem H_quadratic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (3 : ℝ) (23/5)) :
    (amplitude δ)*(25/468)*(23/5-s)^2 ≤ wuImprovementLimit true δ s := by
  have hc := wuImprovementLimit_upper_cross (s := s) (t := (23/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg true hδ (by linarith : δ < 1/2)
    (s := (23/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ u in (s-1)..(18/5 : ℝ), ((amplitude δ)*(5/13)*(5/18))*(18/5-u)) ≤
      ∫ u in (s-1)..(18/5 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      (wuImprovementLimit_div_intervalIntegrable false hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := h_linear hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hp : 0 ≤ (amplitude δ)*(5/13)*(18/5-u) :=
      mul_nonneg (mul_nonneg (amplitude_nonneg hδ hδhi) (by norm_num)) (by linarith [hu.2])
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    nlinarith only [hl,hh]
  rw [linear_integral] at hm
  nlinarith only [hc,hn,hm]

end

end Wu2008DoubleSieve.HighSixPhase9

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase9Feedback

namespace Wu2008DoubleSieve.HighSixPhase9

open Real Set MeasureTheory

noncomputable section

def sourceP : ℝ := 3629895479136046171/1363514967405501300000

def envelopeE : ℝ := 9563183/659100000

def penalty (δ : ℝ) : ℝ := 2*δ/(1-2*δ)

theorem psi_delta_raw {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    sourceP-penalty δ*envelopeE ≤ firstFunctionalGainPsi δ (13/5) (179/50) := by
  rw [firstFunctionalGainPsi_eq_source_sub_penalty (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hd : 0 ≤ penalty δ := div_nonneg (by linarith) (by linarith)
  have hp := mul_le_mul_of_nonneg_left HighSixPhase5.envelope_upper hd
  dsimp [sourceP,envelopeE,penalty] at *
  linarith only [HighSixPhase5.psi_lower,hp]

theorem weighted_h_integrable {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    IntervalIntegrable (fun u : ℝ => wuImprovementLimit false δ ((179/50)*u)/(u*(1-u)))
      volume (8/13) (129/179) := by
  convert firstFunctionalGain_limit_intervalIntegrable (s := (13/5 : ℝ))
    (t := (179/50 : ℝ)) hδ (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1 <;> norm_num

theorem affine_integral (A : ℝ) :
    (∫ u in (8/13 : ℝ)..(129/179), 4*(A*(5/13)*(18/5-(179/50)*u))) =
      A*(76979/393263) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun x : ℝ => 4*(A*(5/13))*((18/5)*x-(179/100)*x^2))
      (4*(A*(5/13)*(18/5-(179/50)*u))) u := by
    intro u
    have hh := (((hasDerivAt_id u).const_mul (18/5)).sub
      (((hasDerivAt_id u).pow 2).const_mul (179/100))).const_mul (4*(A*(5/13)))
    convert hh using 1 <;> first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable (fun u : ℝ => 4*(A*(5/13)*(18/5-(179/50)*u)))
      volume (8/13) (129/179) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  calc
    _ = 4*(A*(5/13))*((18/5)*(129/179)-(179/100)*(129/179)^2)-
        4*(A*(5/13))*((18/5)*(8/13)-(179/100)*(8/13)^2) := hf
    _ = _ := by ring

end

end Wu2008DoubleSieve.HighSixPhase9

end

section

-- Source: Phase10AffineKernel

namespace Wu2008DoubleSieve.Phase10

open Real Set MeasureTheory

noncomputable section

theorem weighted_affine_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (A B : ℝ) :
    IntervalIntegrable (fun u : ℝ => (A-B*u)/(u*(1-u))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply ContinuousOn.div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
  intro u hu
  change u * (1 - u) ≠ 0
  exact ne_of_gt (mul_pos (lt_of_lt_of_le ha hu.1) (sub_pos.mpr (hu.2.trans_lt hb)))

theorem weighted_affine_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (A B : ℝ) :
    (∫ u in a..b, (A-B*u)/(u*(1-u))) =
      A*log (b/a)+(A-B)*log ((1-a)/(1-b)) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt
      (fun x : ℝ => A*log x-(A-B)*log (1-x)) ((A-B*u)/(u*(1-u))) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hu.1)
    have hu1 : 1-u ≠ 0 := ne_of_gt (by linarith [hu.2])
    have hh := ((hasDerivAt_log hu0).const_mul A).sub
      ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log hu1).const_mul (A-B))
    dsimp only [Pi.sub_apply, id_eq] at hh
    convert hh using 1
    field_simp
    ring
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (weighted_affine_integrable ha hab hb A B)
  rw [log_div (ne_of_gt (ha.trans_le hab)) (ne_of_gt ha),
    log_div (ne_of_gt (by linarith : 0 < 1-a)) (ne_of_gt (by linarith : 0 < 1-b))]
  rw [hf]
  ring

def L : ℝ := (18/13)*log (1677/1432)+(1/130)*log (179/130)

theorem literal_affine_integral (A : ℝ) :
    (∫ u in (8/13 : ℝ)..(129/179), (A*(5/13)*(18/5-(179/50)*u))/(u*(1-u))) = A*L := by
  have he : (fun u : ℝ => (A*(5/13)*(18/5-(179/50)*u))/(u*(1-u))) =
      (fun u : ℝ => (A*(18/13)-(A*(179/130))*u)/(u*(1-u))) := by
    funext u
    congr 1
    ring
  rw [he, weighted_affine_integral (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  unfold L
  ring

end

end Wu2008DoubleSieve.Phase10

end
