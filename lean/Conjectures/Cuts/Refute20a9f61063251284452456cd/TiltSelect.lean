import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltMass

noncomputable section
open MeasureTheory Set Filter
namespace Shift20.TiltData

theorem tilt_of_energy (P : ℕ) {a b γ : ℝ} (hab : a < b) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop,
    (γ*(K:ℝ)^2*Real.log K ≤
      ∫ x in Icc (-((b-a)*K/4)) ((b-a)*K/4),
        ∫ y in Icc (-((b-a)*K/4)) ((b-a)*K/4),
          tiltWeight P (-((a+b)*K/2)+x+y) *
            (innerMass K (-((a+b)*K/2)+x+y) -
              1000*outerMass K (-((a+b)*K/2)+x+y))) →
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc (-b*K) (-a*K) ∧
      c * K * Real.log K ≤ (∫ y in S, innerMass K y) ∧
      ∀ y ∈ S, 1 ≤ innerMass K y ∧ 1000 * outerMass K y ≤ innerMass K y := by
  let D : ℝ := (bank P:ℝ)^2
  let c : ℝ := γ / (D*(b-a))
  have hD : 0 < D := by
    dsimp [D]
    have h : 0 < (bank P:ℝ) := by exact_mod_cast bank_pos P
    positivity
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  have hh : ∀ᶠ K : ℕ in atTop, 1 ≤ (K:ℝ) ∧ 1+(b-a)/c ≤ Real.log K := by
    have hlog : Tendsto (fun K : ℕ => Real.log (K:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (1:ℕ), hlog.eventually_ge_atTop (1+(b-a)/c)]
      with K hK hL
    exact ⟨by exact_mod_cast hK,hL⟩
  filter_upwards [hh] with K ⟨hK,hL⟩ hEnergy
  let l : ℝ := (b-a)*K/4
  let u : ℝ := -((a+b)*K/2)
  let I : Set ℝ := Icc (-b*K) (-a*K)
  let V : ℝ → ℝ := fun y => innerMass K y - 1000*outerMass K y
  let S : Set ℝ := I ∩ {y | 1 ≤ innerMass K y} ∩ {y | 0 ≤ V y}
  have hl : 0 < l := by dsimp [l]; positivity
  have hlow : -b*K ≤ u-2*l := by dsimp [u,l]; nlinarith
  have hhi : u+2*l ≤ -a*K := by dsimp [u,l]; nlinarith
  have hi : Continuous (innerMass K) := energy_cont K _ _
  have ho : Continuous (outerMass K) := (energy_cont K _ _).sub hi
  have hv : Continuous V := hi.sub (continuous_const.mul ho)
  have hS : MeasurableSet S := (measurableSet_Icc.inter
     (isClosed_le continuous_const hi).measurableSet).inter
      (isClosed_le continuous_const hv).measurableSet
  have hSI : S ⊆ I := fun y hy => hy.1.1
  have hoo : ∀ y : ℝ, 0 ≤ outerMass K y := by
    intro y
    unfold outerMass innerMass
    apply sub_nonneg.mpr
    exact setIntegral_mono_set
      ((((F_cont K).comp (continuous_const.add continuous_id)).norm.pow 2).integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hpos : ∀ y : ℝ, 0 ≤ tiltWeight P y := fun y => sq_nonneg _
  let f : ℝ → ℝ := fun y => tiltWeight P y * max 0 (V y)
  have hf : Continuous f := (tilt_cont P).mul (continuous_const.max hv)
  have hfn : ∀ y, 0 ≤ f y := fun y => mul_nonneg (hpos y) (le_max_left _ _)
  have hEnergy' : γ*(K:ℝ)^2*Real.log K ≤
      (∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f (u+x+y)) := by
    apply hEnergy.trans
    apply setIntegral_mono_on
    · apply (int_cont (s := -l) (t := l) ?_).integrableOn_Icc
      exact ((tilt_cont P).mul hv).comp ((continuous_const.add continuous_fst).add continuous_snd)
    · apply (int_cont (s := -l) (t := l) ?_).integrableOn_Icc
      exact hf.comp ((continuous_const.add continuous_fst).add continuous_snd)
    · exact measurableSet_Icc
    · intro x hx
      apply setIntegral_mono_on
      · exact (((tilt_cont P).mul hv).comp (continuous_const.add continuous_id)).integrableOn_Icc
      · exact (hf.comp (continuous_const.add continuous_id)).integrableOn_Icc
      · exact measurableSet_Icc
      · intro y hy
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos _)
  have hrect := hEnergy'.trans (rect_dom hf hfn hl hlow hhi)
  have hcharged : ∫ y in I, f y ≤ D*(∫ y in S, innerMass K y) + D*((b-a)*K) := by
    have hfI : IntegrableOn f I := hf.integrableOn_Icc
    have hiI : IntegrableOn (innerMass K) I := hi.integrableOn_Icc
    have hχ : IntegrableOn (S.indicator (innerMass K)) I := hiI.indicator hS
    calc
      _ ≤ ∫ y in I, D * (S.indicator (innerMass K) y + 1) := by
        apply setIntegral_mono_on hfI ((hχ.add (continuous_const.integrableOn_Icc)).const_mul D)
          measurableSet_Icc
        intro y hy
        change f y ≤ D * (S.indicator (innerMass K) y + 1)
        have hb : tiltWeight P y ≤ D := tilt_le P y
        by_cases hys : y ∈ S
        · rw [indicator_of_mem hys]
          have hinner : 1 ≤ innerMass K y := hys.1.2
          have hv' : V y ≤ innerMass K y := by dsimp [V]; linarith [hoo y]
          calc
            f y ≤ D * max 0 (V y) := mul_le_mul_of_nonneg_right hb (le_max_left _ _)
            _ ≤ D * (innerMass K y + 1) := by
              gcongr
              exact max_le (by linarith [hys.1.2]) (by linarith)
        · rw [indicator_of_notMem hys,zero_add,mul_one]
          have hs : innerMass K y < 1 ∨ V y < 0 := by
            contrapose! hys
            exact ⟨⟨hy,hys.1⟩,hys.2⟩
          have hmax : max 0 (V y) ≤ 1 := by
            refine max_le (by norm_num) ?_
            rcases hs with H|H <;> dsimp [V] at * <;> linarith [hoo y]
          exact (mul_le_mul_of_nonneg_right hb (le_max_left _ _)).trans
            (mul_le_of_le_one_right hD.le hmax)
      _ = _ := by
        rw [integral_const_mul, integral_add hχ (continuous_const.integrableOn_Icc),
          integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSI, setIntegral_const]
        change D * (_ + volume.real (Icc (-b*K) (-a*K)) * 1) = _
        have hB : -b*(K:ℝ) ≤ -a*(K:ℝ) := by nlinarith
        rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hB)]
        ring
  have hh₁ : γ*K^2*Real.log K ≤
      (2*l)*(D*(∫ y in S, innerMass K y) + D*((b-a)*K)) :=
    hrect.trans (mul_le_mul_of_nonneg_left hcharged (by positivity))
  have hh₂ : 2*c*K*Real.log K ≤ (∫ y in S, innerMass K y) + ((b-a)*K) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2*l*D by positivity)).mp
    convert hh₁ using 1
    · dsimp [l,c]
      field_simp [show b-a ≠ 0 by linarith, hD.ne']
      ring
    · ring
  refine ⟨S,hS,hSI,?_,fun y hy => ⟨hy.1.2, by have : 0 ≤ V y := hy.2; dsimp [V] at this; linarith⟩⟩
  have hc : 0 < c := by dsimp [c]; positivity
  have hL' : (b-a) ≤ c*Real.log K := by
    have h : (b-a)/c ≤ Real.log K := by linarith
    simpa [mul_comm] using (div_le_iff₀ hc).mp h
  have hx := mul_le_mul_of_nonneg_right hL' (show 0 ≤ (K:ℝ) by positivity)
  linarith only [hh₂,hx]

end Shift20.TiltData
