import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorBudget
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorPointwise

namespace KawadaWooley.QuinticPruning
open Finset Filter MeasureTheory KawadaQuinticIntegral KawadaQuinticMoments KawadaQuinticTail
open QuinticRationalMean KawadaQuinticRows AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def integerRanges (P : ℝ) (j : ℕ) := QuarticRanges.dyadic (rangeSize P j)
def primeRanges (P : ℝ) (j : ℕ) := primeDyadic (rangeSize P j)

private theorem prime_sub (P : ℝ) (j : ℕ) : primeRanges P j ⊆ integerRanges P j :=
  filter_subset _ _

private theorem cutoff_last {P : ℝ} (hp : 1≤P) : (⌊P^(10*saving)⌋₊:ℝ) ≤ rangeSize P 9 :=
  (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hp) _)).trans
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num [saving,rangeExponent]))

private theorem T_subset {P : ℝ} (hP : 1 < P) (hl : 1 ≤ Real.log P) :
    minorArcsFixed ((Real.log P)^10000) (P^5/(Real.log P)^10000) ⊆ Set.Icc 0 1 := by
  exact fun _ hx => minor_interval_at (zero_lt_one.trans hP) hl hx

private theorem weight_integral : ∃ D : ℝ, 0<D ∧ ∀ P : ℝ, 1<P → 1≤Real.log P →
    let L := (Real.log P)^10000
    (∫ x in minorArcsFixed L (P^5/L), minorWeight P x*‖fifth (primeRanges P 9) x‖^2) ≤
      D/P^5*(rangeSize P 9)^2 := by
  obtain ⟨D,hD,hd⟩ := circle_pruning (1/100) (by norm_num)
  let I := Finset.Icc (-2:ℤ) 2
  refine ⟨5*D,by positivity,?_⟩
  intro P hP hl
  have hp := zero_lt_one.trans hP
  have hw := circleWeightCube_continuous (1/100) (pow_nonneg hp.le 5) ⌊P^(10*saving)⌋₊ I
  have hf : Continuous (fifth (primeRanges P 9)) := continuous_genExpSum _ _ _
  have hcont := hw.mul (hf.norm.pow 2)
  dsimp only
  apply (setIntegral_mono_set (hcont.integrableOn_Icc (a:=0) (b:=1))
    (.of_forall fun x => mul_nonneg (circleWeightCube_nonneg _ (pow_nonneg hp.le 5) _ I _) (sq_nonneg _))
    (.of_forall (T_subset hP hl))).trans
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hi := hd P (rangeSize P 9) _ I hp (cutoff_last hP.le) (by norm_num : (0:ℝ)≤1)
  have hc : I.card=5 := by decide
  rw [hc] at hi
  exact hi.trans_eq (by push_cast; ring)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
/-- Lemma 6.3 from the two integer mean values, uniform for the full prime range
and for the semiprime subset of the long dyadic interval. -/
theorem minor_integral_of_means {ι : Type*} {σ ε C D K : ℝ} (H : ι → ℝ → ℝ → ℂ)
    (hε : 5-saving+(4*σ+ε) < massExponent) (hC : 0<C) (hD : 0<D) (hK : 0<K)
    (hfirst : ∀ᶠ P : ℝ in atTop, moment (full (integerRanges P 1) (integerRanges P)) ≤
      C*P^ε*realMass P)
    (hsecond : ∀ᶠ P : ℝ in atTop, ∀ i : Fin 9,
      moment (fun x => fifth (integerRanges P (i.val+1)) x*full (integerRanges P 1) (integerRanges P) x) ≤
      D/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (i.val+1))^2)
    (hpt : ∀ᶠ P : ℝ in atTop, ∀ (i : ι), ∀ x ∈ minorArcsFixed ((Real.log P)^10000) (P^5/(Real.log P)^10000),
      ‖H i P x‖ ≤ K*(P^(1-saving+4*σ)+P/(Real.log P)^195*(minorWeight P x)^(1/10:ℝ))) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ P : ℝ in atTop, ∀ (i : ι), ∀ U ⊆ integerRanges P 1,
      let L := (Real.log P)^10000
      (∫ x in minorArcsFixed L (P^5/L),
        ‖H i P x‖*‖fifth U x*fifth (primeRanges P 1) x*(box (tailRanges (primeRanges P)) x)^2‖) ≤
        B*mainScale P/(Real.log P)^100 := by
  obtain ⟨D₁,hD₁,hW⟩ := weight_integral
  let E := D+D₁
  have hE : 0≤E := by dsimp [E]; positivity
  refine ⟨K*(C+E),by positivity,?_⟩
  filter_upwards [hfirst,hsecond,hpt,first_mean_budget hε,eventually_ge_atTop (32:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with P h₁ h₂ hpt hbudget hP hlog i U hU
  let L := (Real.log P)^(10000:ℕ)
  let T := minorArcsFixed L (P^5/L)
  let V (x : ℝ) := ‖fifth U x*fifth (primeRanges P 1) x*(box (tailRanges (primeRanges P)) x)^2‖
  let Z (x : ℝ) := (minorWeight P x)^(1/10:ℝ)
  let Y := P^(1-saving+4*σ)
  let A := P/(Real.log P)^195
  have hp : 1<P := by linarith
  have h0 := zero_lt_one.trans hp
  have hl := Real.log_pos hp
  have hA : 0≤A := div_nonneg h0.le (pow_nonneg hl.le 195)
  have hY : 0≤Y := Real.rpow_nonneg h0.le _
  have hV (x : ℝ) : 0≤V x := norm_nonneg _
  have hZ (x : ℝ) : 0 ≤ minorWeight P x := circleWeightCube_nonneg _ (pow_nonneg h0.le 5) _ _ _
  have hcW : Continuous (minorWeight P) := circleWeightCube_continuous _ (pow_nonneg h0.le 5) _ _
  have hcF (B : Finset ℕ) : Continuous (fifth B) := continuous_genExpSum _ _ _
  have hcV : Continuous V := ((hcF U).mul (hcF _) |>.mul ((continuous_finsetProd _ fun _ _ => hcF _).pow 2)).norm
  have hcZ : Continuous Z := hcW.rpow_const (fun _ => Or.inr (by norm_num))
  have hT : T ⊆ Set.Icc 0 1 := T_subset hp hlog
  have hiV : IntegrableOn V T := hcV.integrableOn_Icc.mono_set hT
  have hiZ : IntegrableOn (fun x => Z x*V x) T := (hcZ.mul hcV).integrableOn_Icc.mono_set hT
  have hm1 : (∫ x in T,V x) ≤ C*P^ε*realMass P := by
    apply (setIntegral_mono_set hcV.integrableOn_Icc (.of_forall hV) (.of_forall hT)).trans
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    exact (K1_integral_le hU (fun j _ _ => prime_sub P j)).trans h₁
  have hmult {a b : ℝ} (hab : a≤b) : a/P^5 ≤ b/P^5 := div_le_div_of_nonneg_right hab (pow_nonneg h0.le _)
  have hscale (i : Fin 9) : D/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (i.val+1))^2 ≤
      E/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (i.val+1))^2 := by
    gcongr
    exact le_add_of_nonneg_right hD₁.le
  have hweight := (hW P hp hlog).trans (mul_le_mul_of_nonneg_right
    (hmult (show D₁≤E by dsimp [E]; linarith)) (sq_nonneg _))
  have hT' : T ⊆ Set.Icc 0 (0+1) := by simpa using hT
  have hm2 := holder_range_bound h0 hE hlog hU (fun j _ _ => prime_sub P j) hT' hZ
    ((hcW.mul ((hcF _).norm.pow 2)).integrableOn_Icc.mono_set hT) hweight (fun i => (h₂ i).trans (hscale i))
  have hMain := (main_pos hp).le
  change (∫ x in T,‖H i P x‖*V x) ≤ _
  by_cases hint : IntegrableOn (fun x => ‖H i P x‖*V x) T
  · have heq (x : ℝ) : K*(Y+A*Z x)*V x=(K*Y)*V x+(K*A)*(Z x*V x) := by ring
    have hm := setIntegral_mono_on hint ((hiV.const_mul (K*Y)).add (hiZ.const_mul (K*A)))
      (measurableSet_minorArcsFixed _ _) (fun x hx => (mul_le_mul_of_nonneg_right (hpt i x hx) (hV x)).trans_eq (heq x))
    simp only [Pi.add_apply] at hm
    rw [integral_add (hiV.const_mul (K*Y)) (hiZ.const_mul (K*A)),integral_const_mul,integral_const_mul] at hm
    have hy : (K*Y)*(C*P^ε*realMass P) ≤ K*C*(mainScale P/(Real.log P)^100) := by
      apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbudget (mul_nonneg hK.le hC.le))
      dsimp only [Y,saving]
      rw [show 1-183/10000+(4*σ+ε)=(1-183/10000+4*σ)+ε by ring,Real.rpow_add h0 (1-183/10000+4*σ) ε]
      ring
    have ha : (K*A)*(E/P^5*(Real.log P)^2*(realMass P)^2) ≤ K*E*(mainScale P/(Real.log P)^100) := by
      apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (second_mean_budget hP hlog) (mul_nonneg hK.le hE))
      dsimp only [A]
      ring
    apply hm.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hm1 (mul_nonneg hK.le hY))
      (mul_le_mul_of_nonneg_left hm2 (mul_nonneg hK.le hA))).trans
    exact (add_le_add hy ha).trans_eq (by ring)
  · rw [integral_undef hint]
    positivity

end
end KawadaWooley.QuinticPruning
