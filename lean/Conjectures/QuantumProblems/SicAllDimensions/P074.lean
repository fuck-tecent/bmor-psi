import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P031
import Conjectures.QuantumProblems.SicAllDimensions.P033
import Conjectures.QuantumProblems.SicAllDimensions.P072
import Conjectures.QuantumProblems.SicAllDimensions.P073

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups
namespace SIC
def principalFiveTermKernelComplex (d : ℕ) (ℓ p : ℤ) (w y τ : ℂ)
    (m : ℤ) (z : ℂ) : ℂ :=
  principalFaddeevComplex d (m + 1) 0 z τ /
    principalFaddeevComplex d (m + p) 0 (z + y) τ *
      Complex.exp (2 * Real.pi * I *
        (((((principalA d) 1 0 : ℤ) : ℂ) * z +
              fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
            fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)))
set_option maxHeartbeats 1000000 in
theorem principalFiveTermKernelComplex_principalRoot (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) (z : ℂ) :
    principalFiveTermKernelComplex d ℓ p w y (principalRoot d) m z =
      principalFiveTermKernel d ℓ p w y m z := by
  have hJ := fltDenominator_principalA_principalRoot_complex d hd
  have hc : (((principalA d) 1 0 : ℤ) : ℂ) =
      (d : ℂ) * ((d : ℂ) - 2) := by simp [coe_principalA]
  simp only [principalFiveTermKernelComplex, principalFiveTermKernel,
    principalFaddeevComplex_principalRoot d hd, hc]
  change _ = principalFaddeev d (m + 1) 0 z /
      principalFaddeev d (m + p) 0 (z + y) *
        Complex.exp (2 * Real.pi * I *
          ((((d : ℂ) * ((d : ℂ) - 2) * z + (principalRoot d : ℂ) ^ 3 * m) * w) /
            (principalRoot d : ℂ) ^ 3 + ℓ * (z + m * (principalRoot d : ℂ))))
  have hphase :
      ((((d : ℂ) * ((d : ℂ) - 2) * z +
          fltDenominator (principalA d : Matrix (Fin 2) (Fin 2) ℤ)
            (principalRoot d : ℂ) * m) * w /
          fltDenominator (principalA d : Matrix (Fin 2) (Fin 2) ℤ)
            (principalRoot d : ℂ)) + ℓ * (z + m * (principalRoot d : ℂ))) =
      ((((d : ℂ) * ((d : ℂ) - 2) * z +
          (principalRoot d : ℂ) ^ 3 * m) * w /
          (principalRoot d : ℂ) ^ 3) +
        ℓ * (z + m * (principalRoot d : ℂ))) := by
    rw [hJ]
  have hexp := congrArg Complex.exp
    (congrArg (fun q : ℂ => 2 * Real.pi * I * q) hphase)
  rw [hexp]
set_option maxHeartbeats 1000000 in
theorem ae_kernelUHP_principalA (d : ℕ)
    (ℓ p m : ℤ) (w y τ a b : ℂ) (hτ : 0 < τ.im) (ha : a ≠ 0) :
    ∀ᵐ t : ℝ, fiveTermKernelUHP (principalA d) ℓ p w y τ m (a * t + b) =
      principalFiveTermKernelComplex d ℓ p w y τ m (a * t + b) := by
  have hn := ae_faddeevModularUHP_principalA
    d (m + 1) 0 τ a b hτ ha
  have hden := ae_faddeevModularUHP_principalA
    d (m + p) 0 τ a (b + y) hτ ha
  filter_upwards [hn, hden] with t hnt hdt
  have harg : (a * (t : ℂ) + b) + y = a * t + (b + y) := by ring
  rw [fiveTermKernelUHP, principalFiveTermKernelComplex, hnt, harg, hdt]
set_option maxHeartbeats 1000000 in
theorem ae_kernelUHP_principalA_vertical
    (d : ℕ) (ℓ p m : ℤ)
    (w y x : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    ∀ᵐ t : ℝ,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (x + t * I) =
        principalFiveTermKernelComplex d ℓ p w y τ m (x + t * I) := by
  have h := ae_kernelUHP_principalA d ℓ p m w y τ I x
    hτ Complex.I_ne_zero
  have harg (t : ℝ) : I * (t : ℂ) + x = (x : ℂ) + t * I := by ring
  simpa only [harg] using h
set_option maxHeartbeats 1000000 in
private lemma aestronglyMeasurable_kernelComplex_affine
    (d : ℕ) (ℓ p m : ℤ) (w y : ℝ) (τ c b : ℂ)
    (hτ : 0 < τ.im) (hc : c ≠ 0) :
    AEStronglyMeasurable (fun t : ℝ =>
      principalFiveTermKernelComplex d ℓ p w y τ m (c * t + b)) := by
  have hz : Measurable (fun t : ℝ => c * (t : ℂ) + b) := by fun_prop
  have hk : Measurable (fun t : ℝ =>
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (c * t + b)) :=
    (measurable_fiveTermKernelUHP (principalA d) ℓ p w y τ hτ m).comp hz
  exact hk.aestronglyMeasurable.congr
    (ae_kernelUHP_principalA d ℓ p m w y τ c b hτ hc)
set_option maxHeartbeats 1000000 in
theorem aestronglyMeasurable_principalFiveTermKernelComplex
    (d : ℕ) (ℓ p m : ℤ) (w y x : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    AEStronglyMeasurable (fun t : ℝ =>
      principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I)) := by
  have h := aestronglyMeasurable_kernelComplex_affine
    d ℓ p m w y τ I x hτ Complex.I_ne_zero
  have harg (t : ℝ) : I * (t : ℂ) + x = (x : ℂ) + t * I := by ring
  simpa only [harg] using h
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermKernelComplex (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z)
    (hzy : ¬ IsPeriodLatticePoint (principalRoot d) (z + y)) :
    ContinuousAt (fun q : ℂ × ℂ =>
      principalFiveTermKernelComplex d ℓ p w y q.2 m q.1)
      (z, (principalRoot d : ℂ)) := by
  have hn := continuousAt_principalFaddeevComplex_of_notMem
    d hd (m + 1) 0 z hz
  have harg : ContinuousAt
      (fun q : ℂ × ℂ => (q.1 + y, q.2))
      (z, (principalRoot d : ℂ)) := by fun_prop
  have hden0 := continuousAt_principalFaddeevComplex_of_notMem
    d hd (m + p) 0 (z + y) hzy
  have hden : ContinuousAt (fun q : ℂ × ℂ =>
      principalFaddeevComplex d (m + p) 0 (q.1 + y) q.2)
      (z, (principalRoot d : ℂ)) := by
    simpa only [Function.comp_def] using hden0.comp_of_eq harg rfl
  have hnonzero : principalFaddeevComplex d (m + p) 0
      (z + y) (principalRoot d) ≠ 0 := by
    rw [principalFaddeevComplex_principalRoot d hd]
    exact principalFaddeev_ne_zero_of_notMem d hd _ _ _ hzy
  have hJ := fltDenominator_principalA_principalRoot_ne_zero d hd
  have hphase := continuousAt_fiveTermPhase (principalA d) ℓ m w z
    (principalRoot d : ℂ) hJ
  exact (hn.div hden hnonzero).mul hphase
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermKernelComplex_vertical
    (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x t : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y)) :
    ContinuousAt (fun q : ℝ × ℂ =>
      principalFiveTermKernelComplex d ℓ p w y q.2 m (x + q.1 * I))
      (t, (principalRoot d : ℂ)) := by
  have hz := not_isPeriodLatticePoint_vertical (principalRoot d) x t hx
  have hshift : ((x : ℂ) + (t : ℂ) * I) + y =
      ((x + y : ℝ) : ℂ) + t * I := by push_cast; ring
  have hzy : ¬ IsPeriodLatticePoint (principalRoot d)
      (((x : ℂ) + t * I) + y) := by
    rw [hshift]
    exact not_isPeriodLatticePoint_vertical (principalRoot d) (x + y) t
      (by simpa only [Complex.ofReal_add] using hxy)
  have h := continuousAt_principalFiveTermKernelComplex d hd ℓ p m w y
    ((x : ℂ) + t * I) hz hzy
  have harg : ContinuousAt (fun q : ℝ × ℂ =>
      ((x : ℂ) + q.1 * I, q.2)) (t, (principalRoot d : ℂ)) := by fun_prop
  simpa only [Function.comp_def] using h.comp_of_eq harg rfl
set_option maxHeartbeats 1000000 in
lemma continuous_principalFiveTermKernel_vertical (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y)) :
    Continuous (fun t : ℝ =>
      principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := continuousAt_principalFiveTermKernelComplex_vertical
    d hd ℓ p m w y x t hx hxy
  have hs : ContinuousAt (fun s : ℝ => (s, (principalRoot d : ℂ))) t :=
    continuousAt_id.prodMk continuousAt_const
  simpa only [Function.comp_def, principalFiveTermKernelComplex_principalRoot
    d hd ℓ p m w y] using h.comp_of_eq hs rfl
set_option maxHeartbeats 1000000 in
theorem integrable_principalFiveTermKernel (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y))
    (hupper : 0 < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Integrable (fun t : ℝ =>
      principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)) := by
  let f : ℝ → ℂ := fun t =>
    principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)
  obtain ⟨T₁, hupperT⟩ :=
    integrableOn_principalFiveTermKernel_upper d hd ℓ p m w y x hupper
  obtain ⟨T₂, hlowerT⟩ :=
    integrableOn_principalFiveTermKernel_lower d hd ℓ p m w y x hlower
  let a := min (-T₂) T₁
  let b := max (-T₂) T₁
  have ha : IntegrableOn f (Iio a) :=
    hlowerT.mono_set (Iio_subset_Iio (min_le_left _ _))
  have hb : IntegrableOn f (Ioi b) :=
    hupperT.mono_set (Ioi_subset_Ioi (le_max_right _ _))
  have hm : IntegrableOn f (Icc a b) :=
    (continuous_principalFiveTermKernel_vertical d hd ℓ p m w y x hx hxy).continuousOn
      |>.integrableOn_Icc
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  change Integrable f
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := b),
    ← Set.Iio_union_Icc_eq_Iic hab]
  exact (ha.union hm).union hb
set_option maxHeartbeats 1000000 in
private lemma aestronglyMeasurable_kernelComplex_vertical_mul_I
    (d : ℕ) (ℓ p m : ℤ) (w y x a b : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    AEStronglyMeasurable (fun t : ℝ =>
      principalFiveTermKernelComplex d ℓ p w y τ m (x + t * I) * I)
      (volume.restrict (Set.uIoc a b)) := by
  exact (aestronglyMeasurable_principalFiveTermKernelComplex
    d ℓ p m w y x τ hτ).mul_const I |>.restrict
set_option maxHeartbeats 1000000 in
private lemma intervalIntegral_kernelUHP_eq_complex_affine
    (d : ℕ) (ℓ p m : ℤ) (w y : ℝ) (τ c b k : ℂ) (s₁ s₂ : ℝ)
    (hτ : 0 < τ.im) (hc : c ≠ 0) :
    (∫ t in s₁..s₂,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (c * t + b) * k) =
      ∫ t in s₁..s₂,
        principalFiveTermKernelComplex d ℓ p w y τ m (c * t + b) * k := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_kernelUHP_principalA
    d ℓ p m w y τ c b hτ hc]
    with t ht _
  rw [ht]
set_option maxHeartbeats 1000000 in
private lemma intervalIntegral_kernelUHP_eq_complex
    (d : ℕ) (ℓ p m : ℤ) (w y x a b : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    (∫ t in a..b,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (x + t * I) * I) =
      ∫ t in a..b,
        principalFiveTermKernelComplex d ℓ p w y τ m (x + t * I) * I := by
  have h := intervalIntegral_kernelUHP_eq_complex_affine
    d ℓ p m w y τ I x I a b hτ Complex.I_ne_zero
  have harg (t : ℝ) : I * (t : ℂ) + x = (x : ℂ) + t * I := by ring
  simpa only [harg] using h
set_option maxHeartbeats 1000000 in
theorem tendsto_intervalIntegral_kernelUHP_principalA
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x a b : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y)) :
    Tendsto
      (fun τ : ℂ => ∫ t in a..b,
        fiveTermKernelUHP (principalA d) ℓ p w y τ m (x + t * I) * I)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (∫ t in a..b,
        principalFiveTermKernel d ℓ p w y m (x + t * I) * I)) := by
  let U : Set ℂ := {τ | 0 < τ.im}
  have hf : ∀ t ∈ Set.uIcc a b, ContinuousAt
      (fun q : ℝ × ℂ =>
        principalFiveTermKernelComplex d ℓ p w y q.2 m (x + q.1 * I) * I)
      (t, (principalRoot d : ℂ)) := by
    intro t _
    exact (continuousAt_principalFiveTermKernelComplex_vertical
      d hd ℓ p m w y x t hx hxy).mul continuousAt_const
  have hmeas : ∀ᶠ τ in 𝓝[U] (principalRoot d : ℂ),
      AEStronglyMeasurable (fun t : ℝ =>
        principalFiveTermKernelComplex d ℓ p w y τ m (x + t * I) * I)
        (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact aestronglyMeasurable_kernelComplex_vertical_mul_I
      d ℓ p m w y x a b τ hτ
  have hlim := tendsto_intervalIntegral_of_continuousAt_prod
    nhdsWithin_le_nhds a b hf hmeas
  have heq : (fun τ : ℂ => ∫ t in a..b,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (x + t * I) * I) =ᶠ[
      𝓝[U] (principalRoot d : ℂ)] (fun τ : ℂ => ∫ t in a..b,
      principalFiveTermKernelComplex d ℓ p w y τ m (x + t * I) * I) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact intervalIntegral_kernelUHP_eq_complex
      d ℓ p m w y x a b τ hτ
  apply Filter.Tendsto.congr' heq.symm
  simpa only [principalFiveTermKernelComplex_principalRoot d hd ℓ p m w y]
    using hlim
set_option maxHeartbeats 1000000 in
private lemma continuousAt_kernelComplex_horizontal
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y a s : ℝ) (ha : a ≠ 0) :
    ContinuousAt (fun q : ℝ × ℂ =>
      principalFiveTermKernelComplex d ℓ p w y q.2 m (q.1 + a * I))
      (s, (principalRoot d : ℂ)) := by
  have hz_im : (((s : ℂ) + a * I)).im = a := by simp
  have hzy_im : ((((s : ℂ) + a * I) + y)).im = a := by simp
  have hz_nonzero : (((s : ℂ) + a * I)).im ≠ 0 := by
    rw [hz_im]
    exact ha
  have hzy_nonzero : ((((s : ℂ) + a * I) + y)).im ≠ 0 := by
    rw [hzy_im]
    exact ha
  have hz := not_isPeriodLatticePoint_of_im_ne_zero
    ((s : ℂ) + a * I) (principalRoot d) hz_nonzero
  have hzy := not_isPeriodLatticePoint_of_im_ne_zero
    (((s : ℂ) + a * I) + y) (principalRoot d) hzy_nonzero
  have h := continuousAt_principalFiveTermKernelComplex
    d hd ℓ p m w y ((s : ℂ) + a * I) hz hzy
  have harg : ContinuousAt (fun q : ℝ × ℂ =>
      ((q.1 : ℂ) + a * I, q.2)) (s, (principalRoot d : ℂ)) := by fun_prop
  simpa only [Function.comp_def] using h.comp_of_eq harg rfl
set_option maxHeartbeats 1000000 in
theorem tendsto_intervalIntegral_kernelUHP_principalA_horizontal
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y a s₁ s₂ : ℝ) (ha : a ≠ 0) :
    Tendsto
      (fun τ : ℂ => ∫ s in s₁..s₂,
        fiveTermKernelUHP (principalA d) ℓ p w y τ m (s + a * I))
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (∫ s in s₁..s₂, principalFiveTermKernel d ℓ p w y m (s + a * I))) := by
  let U : Set ℂ := {τ | 0 < τ.im}
  have hf : ∀ s ∈ Set.uIcc s₁ s₂, ContinuousAt
      (fun q : ℝ × ℂ =>
        principalFiveTermKernelComplex d ℓ p w y q.2 m (q.1 + a * I))
      (s, (principalRoot d : ℂ)) := by
    intro s _
    exact continuousAt_kernelComplex_horizontal
      d hd ℓ p m w y a s ha
  have hmeas : ∀ᶠ τ in 𝓝[U] (principalRoot d : ℂ),
      AEStronglyMeasurable (fun s : ℝ =>
        principalFiveTermKernelComplex d ℓ p w y τ m (s + a * I))
        (volume.restrict (Set.uIoc s₁ s₂)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := aestronglyMeasurable_kernelComplex_affine
      d ℓ p m w y τ 1 (a * I) hτ one_ne_zero
    simpa only [one_mul] using (h.restrict (s := Set.uIoc s₁ s₂))
  have hlim := tendsto_intervalIntegral_of_continuousAt_prod
    nhdsWithin_le_nhds s₁ s₂ hf hmeas
  have heq : (fun τ : ℂ => ∫ s in s₁..s₂,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m (s + a * I)) =ᶠ[
      𝓝[U] (principalRoot d : ℂ)] (fun τ : ℂ => ∫ s in s₁..s₂,
      principalFiveTermKernelComplex d ℓ p w y τ m (s + a * I)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := intervalIntegral_kernelUHP_eq_complex_affine
      d ℓ p m w y τ 1 (a * I) 1 s₁ s₂ hτ one_ne_zero
    simpa only [one_mul, mul_one] using h
  apply Filter.Tendsto.congr' heq.symm
  simpa only [principalFiveTermKernelComplex_principalRoot d hd ℓ p m w y]
    using hlim
set_option maxHeartbeats 1000000 in
theorem tendsto_rectBoundaryIntegral_kernelUHP_principalA
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y : ℝ) (z₁ z₂ : ℂ)
    (h₁ : z₁.im ≠ 0) (h₂ : z₂.im ≠ 0)
    (hx₁ : IsRegularPeriodLatticeCrossing (principalRoot d) y z₁.re)
    (hx₂ : IsRegularPeriodLatticeCrossing (principalRoot d) y z₂.re) :
    Tendsto (fun τ : ℂ =>
      rectBoundaryIntegral (fiveTermKernelUHP (principalA d) ℓ p w y τ m) z₁ z₂)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (rectBoundaryIntegral (principalFiveTermKernel d ℓ p w y m) z₁ z₂)) := by
  have hbottom := tendsto_intervalIntegral_kernelUHP_principalA_horizontal
    d hd ℓ p m w y z₁.im z₁.re z₂.re h₁
  have htop := tendsto_intervalIntegral_kernelUHP_principalA_horizontal
    d hd ℓ p m w y z₂.im z₁.re z₂.re h₂
  have hright := tendsto_intervalIntegral_kernelUHP_principalA
    d hd ℓ p m w y z₂.re z₁.im z₂.im hx₂.base hx₂.shifted
  have hleft := tendsto_intervalIntegral_kernelUHP_principalA
    d hd ℓ p m w y z₁.re z₁.im z₂.im hx₁.base hx₁.shifted
  simp only [intervalIntegral.integral_mul_const] at hright hleft
  simpa only [rectBoundaryIntegral, smul_eq_mul, mul_comm I] using
    ((hbottom.sub htop).add hright).sub hleft
end SIC
end
end

section
noncomputable section
open Complex
namespace SIC
set_option maxHeartbeats 1000000 in
lemma principalFiveTermKernelComplex_eq_lower_normalized
    (d : ℕ) (ℓ p m : ℤ) (w y τ z : ℂ) :
    principalFiveTermKernelComplex d ℓ p w y τ m z =
      (principalFaddeevComplex d (m + 1) 0 z τ /
          Complex.exp (principalFaddeevLowerExponentComplex d (m + 1) 0 z τ)) /
        (principalFaddeevComplex d (m + p) 0 (z + y) τ /
          Complex.exp (principalFaddeevLowerExponentComplex d (m + p) 0 (z + y) τ)) *
        Complex.exp (principalFiveTermReflectedPhaseComplex d ℓ p m w y z τ) := by
  let N := principalFaddeevComplex d (m + 1) 0 z τ
  let D := principalFaddeevComplex d (m + p) 0 (z + y) τ
  let E₁ := principalFaddeevLowerExponentComplex d (m + 1) 0 z τ
  let E₂ := principalFaddeevLowerExponentComplex d (m + p) 0 (z + y) τ
  let P := principalFiveTermPhaseComplex d ℓ w m z τ
  change N / D * Complex.exp P =
    (N / Complex.exp E₁) / (D / Complex.exp E₂) *
      Complex.exp (E₁ - E₂ + P)
  rw [show Complex.exp (E₁ - E₂ + P) =
      (Complex.exp E₁ / Complex.exp E₂) * Complex.exp P by
    rw [Complex.exp_add, Complex.exp_sub],
    div_div_div_comm, ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero (Complex.exp_ne_zero E₁) (Complex.exp_ne_zero E₂))]
set_option maxHeartbeats 1000000 in
private lemma exists_norm_complex_ratio_le_three_upper
    (d : ℕ) (hd : 3 < d) (p m : ℤ) (y x : ℝ) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, T ≤ t →
        ‖principalFaddeevComplex d (m + 1) 0 ((x : ℂ) + t * I) τ /
          principalFaddeevComplex d (m + p) 0
            (((x : ℂ) + t * I) + y) τ‖ ≤ 3 := by
  obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, _, hκ₁, _, h₁⟩ :=
    exists_norm_principalFaddeevComplex_sub_one_le d hd (m + 1) 0 1
  obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, _, hκ₂, _, h₂⟩ :=
    exists_norm_principalFaddeevComplex_sub_one_le d hd (m + p) 0 1
  let ε := min ε₁ ε₂
  let T := max 1 (max |x| (max |x + y|
    (max R₁ (max R₂ (max (2 * C₁ / κ₁) (2 * C₂ / κ₂))))))
  refine ⟨ε, T, lt_min hε₁ hε₂,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ hτ t ht => ?_⟩
  have hle (a : ℝ) (ha : a ≤ T) : a ≤ t := ha.trans ht
  have hτ₁ : ‖τ - (principalRoot d : ℂ)‖ ≤ ε₁ := hτ.trans (by simp [ε])
  have hτ₂ : ‖τ - (principalRoot d : ℂ)‖ ≤ ε₂ := hτ.trans (by simp [ε])
  have h₁' := h₁ τ ((x : ℂ) + t * I) hτ₁
    (by simpa using hle |x| (by simp [T])) (by simpa using hle R₁ (by simp [T]))
  have h₂' := h₂ τ (((x : ℂ) + t * I) + y) hτ₂
    (by simpa using hle |x + y| (by simp [T])) (by simpa using hle R₂ (by simp [T]))
  have hC₁ : 2 * C₁ ≤ κ₁ * t := by
    have := (div_le_iff₀ hκ₁).mp (hle (2 * C₁ / κ₁) (by simp [T]))
    nlinarith
  have hC₂ : 2 * C₂ ≤ κ₂ * t := by
    have := (div_le_iff₀ hκ₂).mp (hle (2 * C₂ / κ₂) (by simp [T]))
    nlinarith
  apply norm_div_le_three_of_exponential_bounds _ _ hC₁ hC₂
  · simpa using h₁'
  · simpa using h₂'
set_option maxHeartbeats 1000000 in
private lemma exists_norm_complex_ratio_le_three_lower
    (d : ℕ) (hd : 3 < d) (p m : ℤ) (y x : ℝ) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ -T →
        ‖(principalFaddeevComplex d (m + 1) 0 ((x : ℂ) + t * I) τ /
            Complex.exp (principalFaddeevLowerExponentComplex d (m + 1) 0
              ((x : ℂ) + t * I) τ)) /
          (principalFaddeevComplex d (m + p) 0 (((x : ℂ) + t * I) + y) τ /
            Complex.exp (principalFaddeevLowerExponentComplex d (m + p) 0
              (((x : ℂ) + t * I) + y) τ))‖ ≤ 3 := by
  obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, _, hκ₁, _, h₁⟩ :=
    exists_norm_principalFaddeevComplex_div_exp_sub_one_le d hd (m + 1) 0 1
  obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, _, hκ₂, _, h₂⟩ :=
    exists_norm_principalFaddeevComplex_div_exp_sub_one_le d hd (m + p) 0 1
  let ε := min ε₁ ε₂
  let T := max 1 (max |x| (max |x + y|
    (max R₁ (max R₂ (max (2 * C₁ / κ₁) (2 * C₂ / κ₂))))))
  refine ⟨ε, T, lt_min hε₁ hε₂,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ hτ t ht => ?_⟩
  have hheight : T ≤ -t := by linarith
  have hle (a : ℝ) (ha : a ≤ T) : a ≤ -t := ha.trans hheight
  have hτ₁ : ‖τ - (principalRoot d : ℂ)‖ ≤ ε₁ := hτ.trans (by simp [ε])
  have hτ₂ : ‖τ - (principalRoot d : ℂ)‖ ≤ ε₂ := hτ.trans (by simp [ε])
  have h₁' := h₁ τ ((x : ℂ) + t * I) hτ₁
    (by simpa using hle |x| (by simp [T])) (by simpa using hle R₁ (by simp [T]))
  have h₂' := h₂ τ (((x : ℂ) + t * I) + y) hτ₂
    (by simpa using hle |x + y| (by simp [T])) (by simpa using hle R₂ (by simp [T]))
  have hC₁ : 2 * C₁ ≤ κ₁ * (-t) := by
    have := (div_le_iff₀ hκ₁).mp (hle (2 * C₁ / κ₁) (by simp [T]))
    nlinarith
  have hC₂ : 2 * C₂ ≤ κ₂ * (-t) := by
    have := (div_le_iff₀ hκ₂).mp (hle (2 * C₂ / κ₂) (by simp [T]))
    nlinarith
  apply norm_div_le_three_of_exponential_bounds _ _ hC₁ hC₂
  · simpa using h₁'
  · simpa using h₂'
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFiveTermKernelComplex_upper
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : 0 < principalFiveTermUpperRate d ℓ w) :
    ∃ ε C κ T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, T ≤ t →
        ‖principalFiveTermKernelComplex d ℓ p w y τ m
          ((x : ℂ) + t * I)‖ ≤ C * Real.exp (-κ * t) := by
  obtain ⟨ε₁, T, hε₁, hT, hratio⟩ :=
    exists_norm_complex_ratio_le_three_upper d hd p m y x
  obtain ⟨ε₂, C, κ, hε₂, hC, hκ, hphase⟩ :=
    exists_norm_exp_principalFiveTermPhaseComplex_le d hd ℓ m w x hRate
  let ε := min ε₁ ε₂
  refine ⟨ε, 3 * C, κ, T, lt_min hε₁ hε₂, mul_pos (by norm_num) hC, hκ, hT,
    fun τ hτ t ht => ?_⟩
  have hratio' := hratio τ (hτ.trans (by simp [ε])) t ht
  have hphase' := hphase τ (hτ.trans (by simp [ε])) t (hT.le.trans ht)
  change ‖principalFaddeevComplex d (m + 1) 0 ((x : ℂ) + t * I) τ /
      principalFaddeevComplex d (m + p) 0 (((x : ℂ) + t * I) + y) τ *
        Complex.exp (principalFiveTermPhaseComplex d ℓ w m ((x : ℂ) + t * I) τ)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ 3 * (C * Real.exp (-κ * t)) :=
      mul_le_mul hratio' hphase' (norm_nonneg _) (by norm_num)
    _ = (3 * C) * Real.exp (-κ * t) := by ring
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFiveTermKernelComplex_lower
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ ε C κ T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ -T →
        ‖principalFiveTermKernelComplex d ℓ p w y τ m
          ((x : ℂ) + t * I)‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨ε₁, T, hε₁, hT, hratio⟩ :=
    exists_norm_complex_ratio_le_three_lower d hd p m y x
  obtain ⟨ε₂, C, κ, hε₂, hC, hκ, hphase⟩ :=
    exists_norm_exp_principalFiveTermReflectedPhaseComplex_le
      d hd ℓ p m w y x hRate
  let ε := min ε₁ ε₂
  refine ⟨ε, 3 * C, κ, T, lt_min hε₁ hε₂, mul_pos (by norm_num) hC, hκ, hT,
    fun τ hτ t ht => ?_⟩
  have hratio' := hratio τ (hτ.trans (by simp [ε])) t ht
  have hphase' := hphase τ (hτ.trans (by simp [ε])) t
    (ht.trans (neg_nonpos.mpr hT.le))
  rw [principalFiveTermKernelComplex_eq_lower_normalized]
  rw [norm_mul]
  calc
    _ ≤ 3 * (C * Real.exp (κ * t)) :=
      mul_le_mul hratio' hphase' (norm_nonneg _) (by norm_num)
    _ = (3 * C) * Real.exp (κ * t) := by ring
end SIC
end
end

section
noncomputable section
open Complex Filter Topology MeasureTheory
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma eventually_aestronglyMeasurable_kernelComplex
    (d : ℕ) (ℓ p m : ℤ) (w y x : ℝ) :
    ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ),
      AEStronglyMeasurable (fun t : ℝ =>
        principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I)) := by
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact aestronglyMeasurable_principalFiveTermKernelComplex
    d ℓ p m w y x τ hτ
set_option maxHeartbeats 1000000 in
private lemma exists_eventually_upperTail_kernelComplex
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : 0 < principalFiveTermUpperRate d ℓ w) :
    ∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ), ∀ t : ℝ, T ≤ t →
        ‖principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (-κ * t) := by
  obtain ⟨ε, C, κ, T, hε, _, hκ, _, hbound⟩ :=
    exists_norm_principalFiveTermKernelComplex_upper
      d hd ℓ p m w y x hRate
  exact ⟨C, κ, T, hκ, eventually_tail_bound_of_uniform hε
    (fun τ t =>
      principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I))
    (fun t => T ≤ t) (fun t => C * Real.exp (-κ * t)) hbound⟩
set_option maxHeartbeats 1000000 in
private lemma exists_eventually_lowerTail_kernelComplex
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ), ∀ t : ℝ, t ≤ -T →
        ‖principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (κ * t) := by
  obtain ⟨ε, C, κ, T, hε, _, hκ, _, hbound⟩ :=
    exists_norm_principalFiveTermKernelComplex_lower
      d hd ℓ p m w y x hRate
  exact ⟨C, κ, T, hκ, eventually_tail_bound_of_uniform hε
    (fun τ t =>
      principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I))
    (fun t => t ≤ -T) (fun t => C * Real.exp (κ * t)) hbound⟩
set_option maxHeartbeats 1000000 in
theorem tendsto_integral_principalFiveTermKernelComplex
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y))
    (hupper : 0 < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Tendsto
      (fun τ : ℂ => ∫ t : ℝ,
        principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I))
      (𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ))
      (𝓝 (∫ t : ℝ,
        principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I))) := by
  have hlim := tendsto_integral_of_exp_tails
    nhdsWithin_le_nhds
    (fun t => continuousAt_principalFiveTermKernelComplex_vertical
      d hd ℓ p m w y x t hx hxy)
    (eventually_aestronglyMeasurable_kernelComplex
      d ℓ p m w y x)
    (exists_eventually_upperTail_kernelComplex
      d hd ℓ p m w y x hupper)
    (exists_eventually_lowerTail_kernelComplex
      d hd ℓ p m w y x hlower)
  simpa only [principalFiveTermKernelComplex_principalRoot d hd ℓ p m w y]
    using hlim
set_option maxHeartbeats 1000000 in
private theorem tendsto_integral_kernelUHP_bare
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : ¬ IsPeriodLatticePoint (principalRoot d) (x : ℂ))
    (hxy : ¬ IsPeriodLatticePoint (principalRoot d) ((x : ℂ) + y))
    (hupper : 0 < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Tendsto
      (fun τ : ℂ => ∫ t : ℝ,
        fiveTermKernelUHP (principalA d) ℓ p w y τ m ((x : ℂ) + t * I))
      (𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ))
      (𝓝 (∫ t : ℝ,
        principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I))) := by
  have heq : (fun τ : ℂ => ∫ t : ℝ,
      fiveTermKernelUHP (principalA d) ℓ p w y τ m ((x : ℂ) + t * I)) =ᶠ[
      𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ)] (fun τ : ℂ => ∫ t : ℝ,
        principalFiveTermKernelComplex d ℓ p w y τ m ((x : ℂ) + t * I)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact integral_congr_ae
      (ae_kernelUHP_principalA_vertical
        d ℓ p m w y x τ hτ)
  exact (tendsto_integral_principalFiveTermKernelComplex
    d hd ℓ p m w y x hx hxy hupper hlower).congr' heq.symm
set_option maxHeartbeats 1000000 in
theorem tendsto_integralSumUHP_principalA
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (x : FiveTermIndex (principalA d) → ℝ)
    (hregular : ∀ m, IsRegularPeriodLatticeCrossing (principalRoot d) y (x m))
    (hupper : 0 < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Tendsto (fun τ : ℂ =>
      fiveTermIntegralSumUHP (principalA d) ℓ p y τ x w)
      (𝓝[{q : ℂ | 0 < q.im}] (principalRoot d : ℂ))
      (𝓝 (principalFiveTermIntegralSum d ℓ p w y x)) := by
  simpa only [fiveTermIntegralSumUHP_def,
    principalFiveTermIntegralSum_def] using tendsto_finsetSum
    (Finset.univ : Finset (FiveTermIndex (principalA d))) (fun m _ =>
      (tendsto_integral_kernelUHP_bare
        d hd ℓ p ((m : ℕ) : ℤ) w y (x m) (hregular m).base
          (hregular m).shifted hupper hlower).const_mul I)
end SIC
end
end

section
noncomputable section
open Complex Filter Set
open scoped Topology MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private theorem neBot_principalRoot_upperHalfPlane (d : ℕ) :
    NeBot (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ)) := by
  have hclosure : (principalRoot d : ℂ) ∈ closure {τ : ℂ | 0 < τ.im} := by
    rw [show {τ : ℂ | 0 < τ.im} = Complex.im ⁻¹' Ioi 0 by rfl,
      Complex.closure_preimage_im]
    simp
  exact mem_closure_iff_nhdsWithin_neBot.mp hclosure
set_option maxHeartbeats 1000000 in
private theorem regular_principalFiveTerm_square_crossings
    (d : ℕ) (hd : 3 < d) (y r : ℝ)
    (hneg : IsRegularPeriodLatticeCrossing (principalRoot d) y (-r))
    (hpos : IsRegularPeriodLatticeCrossing (principalRoot d) y r)
    (k : ℤ) (j : ℕ) :
    IsRegularPeriodLatticeCrossing (principalRoot d) y
      (faddeevModularUHPPole (principalA d) (principalRoot d) k j - (r + r * I)).re ∧
    IsRegularPeriodLatticeCrossing (principalRoot d) y
      (faddeevModularUHPPole (principalA d) (principalRoot d) k j + (r + r * I)).re := by
  let K : ℤ := k * (principalA d) 1 0 - (j : ℤ) * (principalA d) 0 0
  let L : ℤ := k * (principalA d) 1 1 - (j : ℤ) * (principalA d) 0 1
  let P := faddeevModularUHPPole (principalA d) (principalRoot d) k j
  have hP : P = (K : ℂ) * (principalRoot d : ℂ) + L :=
    faddeevModularUHPPole_eq (principalA d) (principalRoot d)
      (fltDenominator_principalA_principalRoot_ne_zero d hd) k j
  have hPre : P.re = (K : ℝ) * principalRoot d + L := by
    rw [hP]
    simp
  have hleft : (P - (r + r * I)).re = -r + (K : ℝ) * principalRoot d + L := by
    simp [hPre]
    ring
  have hright : (P + (r + r * I)).re = r + (K : ℝ) * principalRoot d + L := by
    simp [hPre]
    ring
  change IsRegularPeriodLatticeCrossing (principalRoot d) y (P - (r + r * I)).re ∧
    IsRegularPeriodLatticeCrossing (principalRoot d) y (P + (r + r * I)).re
  rw [hleft, hright]
  exact ⟨IsRegularPeriodLatticeCrossing.add_int_mul_add_int
    (principalRoot d) y (-r) K L hneg,
    IsRegularPeriodLatticeCrossing.add_int_mul_add_int
      (principalRoot d) y r K L hpos⟩
set_option maxHeartbeats 1000000 in
private theorem tendsto_principalFiveTerm_crossed_corrections
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y r : ℝ) (hr : 0 < r)
    (hpos : IsRegularPeriodLatticeCrossing (principalRoot d) y r)
    (hneg : IsRegularPeriodLatticeCrossing (principalRoot d) y (-r))
    (F : FiveTermIndex (principalA d) → Finset (ℤ × ℕ)) :
    Tendsto (fun τ : ℂ =>
      ∑ m : FiveTermIndex (principalA d), ∑ kj ∈ F m,
        rectBoundaryIntegral
          (fiveTermKernelUHP (principalA d) ℓ p w y τ ((m : ℕ) : ℤ))
          (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 + (r + r * I)))
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (∑ m : FiveTermIndex (principalA d), ∑ kj ∈ F m,
        rectBoundaryIntegral (principalFiveTermKernel d ℓ p w y ((m : ℕ) : ℤ))
          (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
            (r + r * I)))) := by
  apply tendsto_finsetSum
  intro m _
  apply tendsto_finsetSum
  intro kj _
  let P := faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2
  have hPim : P.im = 0 :=
    im_faddeevModularUHPPole_ofReal (principalA d) (principalRoot d) kj.1 kj.2
  have hleft : (P - (r + r * I)).im ≠ 0 := by
    have heq : (P - (r + r * I)).im = -r := by simp [hPim]
    rw [heq]
    exact neg_ne_zero.mpr (ne_of_gt hr)
  have hright : (P + (r + r * I)).im ≠ 0 := by
    have heq : (P + (r + r * I)).im = r := by simp [hPim]
    rw [heq]
    exact ne_of_gt hr
  obtain ⟨hregLeft, hregRight⟩ :=
    regular_principalFiveTerm_square_crossings d hd y r hneg hpos kj.1 kj.2
  exact tendsto_rectBoundaryIntegral_kernelUHP_principalA
    d hd ℓ p ((m : ℕ) : ℤ) w y (P - (r + r * I)) (P + (r + r * I))
      hleft hright hregLeft hregRight
set_option maxHeartbeats 1000000 in
theorem principalFiveTermIntegralSum_eq_of_tendsto
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ))
    (C : ℂ)
    (hClosed : Tendsto (fun τ : ℂ =>
      fiveTermClosedFormUHPContinued (principalA d) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ)) (𝓝 C))
    (x : FiveTermIndex (principalA d) → ℝ)
    (hxL : ∀ m : FiveTermIndex (principalA d),
      (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) * principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) - y < x m)
    (hx : ∀ m : FiveTermIndex (principalA d),
      IsRegularPeriodLatticeCrossing (principalRoot d) y (x m))
    (hupper : 0 < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0)
    (F : FiveTermIndex (principalA d) → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re < x m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsRegularPeriodLatticeCrossing (principalRoot d) y r →
      IsRegularPeriodLatticeCrossing (principalRoot d) y (-r) →
      principalFiveTermIntegralSum d ℓ p w y x =
        C +
          ∑ m : FiveTermIndex (principalA d), ∑ kj ∈ F m,
            rectBoundaryIntegral (principalFiveTermKernel d ℓ p w y ((m : ℕ) : ℤ))
              (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 - (r + r * I))
              (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
                (r + r * I)) := by
  let l : Filter ℂ := 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ)
  have he : 0 < (fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))
      (principalRoot d : ℂ)).re := by
    simpa only [fltDenominator_principalA_principalRoot_complex d hd,
      ← Complex.ofReal_pow, Complex.ofReal_re] using pow_pos (principalRoot_pos d hd) 3
  have hxL' : ∀ m : FiveTermIndex (principalA d),
      (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
        (fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ)).re - 1) /
        ((principalA d) 1 0 : ℝ) - y < x m := by
    intro m
    simpa only [fltDenominator_principalA_principalRoot_complex d hd,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hxL m
  have hNear := eventually_fiveTermIntegralSumUHP_eq_add
    (principalA d) (principalA_lowerLeft_pos d hd) ℓ p (w : ℂ) y
      (principalRoot d) (principalRoot_irrational d hd) he hy
      ((mem_fiveTermParameterStrip_principalRoot d hd ℓ p w y).2
        ⟨hupper, hlower⟩) x (fun m => (hx m).base) hxL' F hF
  let _ : NeBot l := neBot_principalRoot_upperHalfPlane d
  filter_upwards [hNear, self_mem_nhdsWithin] with r hNearR hrIoi
  have hr : 0 < r := hrIoi
  intro hpos hneg
  have hIntegral := tendsto_integralSumUHP_principalA
    d hd ℓ p w y x hx hupper hlower
  have hCorr := tendsto_principalFiveTerm_crossed_corrections d hd ℓ p w y r hr hpos hneg F
  exact tendsto_nhds_unique hIntegral
    ((hClosed.add hCorr).congr' (hNearR.mono fun _ h => h.symm))
end SIC
end
end
