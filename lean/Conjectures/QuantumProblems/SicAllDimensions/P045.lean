import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P044

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
structure IsOrbitDecomposition (C : SL(2, ℤ)) (S R : Finset (Fin 2 → ℚ))
    (m : (Fin 2 → ℚ) → ℕ+) : Prop where
  period : ∀ y ∈ R, IsIntegralIndex (ratVecAction ((C ^ (m y : ℕ) : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y - y)
  exists_iterate : ∀ s ∈ S, ∃ y ∈ R, ∃ j < (m y : ℕ),
    IsIntegralIndex (s - ratVecAction ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y)
  exists_mem : ∀ y ∈ R, ∀ j < (m y : ℕ), ∃ s ∈ S,
    IsIntegralIndex (s - ratVecAction ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y)
  iterate_injective : ∀ y ∈ R, ∀ y' ∈ R, ∀ j < (m y : ℕ), ∀ j' < (m y' : ℕ),
    IsIntegralIndex (ratVecAction ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y -
      ratVecAction ((C ^ j' : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y') → y = y' ∧ j = j'
theorem IsOrbitDecomposition.not_isIntegralIndex_of_mem {C : SL(2, ℤ)}
    {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C S R m)
    (hS : ∀ s ∈ S, ¬ IsIntegralIndex s) {y : Fin 2 → ℚ} (hy : y ∈ R) :
    ¬ IsIntegralIndex y := by
  obtain ⟨s, hs, hsy⟩ := hR.exists_mem y hy 0 (m y).pos
  have hcongr : IsIntegralIndex (s - y) := by simpa using hsy
  exact mt (isIntegralIndex_iff_of_isIntegralIndex_sub hcongr).mpr (hS s hs)
open scoped Classical in
theorem nonintegral_image_ratVecAction (S : Finset (Fin 2 → ℚ)) (M : SL(2, ℤ)) :
    (S.filter fun s => ¬ IsIntegralIndex s).image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))) =
      (S.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)))).filter
        (fun s => ¬ IsIntegralIndex s) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hsS, hsni⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hsS,
        (isIntegralIndex_ratVecAction_iff M).not.mpr hsni⟩
  · intro ht
    obtain ⟨htS, htni⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htS
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨hs, (isIntegralIndex_ratVecAction_iff M).not.mp htni⟩)
theorem IsOrbitDecomposition.of_congruent_set {C : SL(2, ℤ)}
    {S T R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C S R m)
    (hTS : ∀ t ∈ T, ∃ s ∈ S, IsIntegralIndex (t - s))
    (hST : ∀ s ∈ S, ∃ t ∈ T, IsIntegralIndex (s - t)) :
    IsOrbitDecomposition C T R m := by
  refine ⟨hR.period, ?_, ?_, hR.iterate_injective⟩
  · intro t ht
    obtain ⟨s, hs, hts⟩ := hTS t ht
    obtain ⟨y, hy, j, hj, hsj⟩ := hR.exists_iterate s hs
    refine ⟨y, hy, j, hj, ?_⟩
    convert isIntegralIndex_add hts hsj using 1
    module
  · intro y hy j hj
    obtain ⟨s, hs, hsj⟩ := hR.exists_mem y hy j hj
    obtain ⟨t, ht, hst⟩ := hST s hs
    refine ⟨t, ht, ?_⟩
    convert isIntegralIndex_sub hsj hst using 1
    module
theorem IsOrbitDecomposition.image_ratVecAction {C : SL(2, ℤ)}
    {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C S R m) (M : SL(2, ℤ)) :
    IsOrbitDecomposition (M * C * M⁻¹)
      (S.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))))
      (R.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))))
      (fun t => m (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) t)) := by
  classical
  have hact (j : ℕ) (t : Fin 2 → ℚ) :
      ratVecAction (((M * C * M⁻¹) ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
          (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) t) =
        ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))
          (ratVecAction ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) t) := by
    rw [conj_pow]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ratVecAction_mul,
      ratVecAction_inv_ratVecAction]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [ratVecAction_inv_ratVecAction]
    rw [hact, ← ratVecAction_sub]
    exact isIntegralIndex_ratVecAction _ (hR.period x hx)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, j, hj, htj⟩ := hR.exists_iterate t ht
    refine ⟨ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) y, Finset.mem_image_of_mem _ hy,
      j, ?_, ?_⟩
    · simpa only [ratVecAction_inv_ratVecAction] using hj
    · rw [hact, ← ratVecAction_sub]
      exact isIntegralIndex_ratVecAction _ htj
  · intro y hy j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [ratVecAction_inv_ratVecAction] at hj
    obtain ⟨s, hs, hsj⟩ := hR.exists_mem x hx j hj
    refine ⟨ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) s, Finset.mem_image_of_mem _ hs, ?_⟩
    rw [hact, ← ratVecAction_sub]
    exact isIntegralIndex_ratVecAction _ hsj
  · intro y hy y' hy' j hj j' hj' hsub
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    simp only [ratVecAction_inv_ratVecAction] at hj hj'
    rw [hact, hact, ← ratVecAction_sub] at hsub
    obtain ⟨hxx', hjj'⟩ := hR.iterate_injective x hx x' hx' j hj j' hj'
      ((isIntegralIndex_ratVecAction_iff M).mp hsub)
    exact ⟨congrArg _ hxx', hjj'⟩
open scoped Classical in
theorem IsOrbitDecomposition.nonintegral {C : SL(2, ℤ)}
    {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C S R m) :
    IsOrbitDecomposition C (S.filter fun s => ¬ IsIntegralIndex s)
      (R.filter fun r => ¬ IsIntegralIndex r) m := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    exact hR.period y (Finset.mem_filter.mp hy).1
  · intro s hs
    obtain ⟨y, hy, j, hj, hcong⟩ := hR.exists_iterate s (Finset.mem_filter.mp hs).1
    have hnon : ¬ IsIntegralIndex y := by
      intro hint
      have hint' := (isIntegralIndex_ratVecAction_iff (C ^ j)).mpr hint
      exact (Finset.mem_filter.mp hs).2
        ((isIntegralIndex_iff_of_isIntegralIndex_sub hcong).mpr hint')
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hnon⟩, j, hj, hcong⟩
  · intro y hy j hj
    obtain ⟨s, hs, hcong⟩ := hR.exists_mem y (Finset.mem_filter.mp hy).1 j hj
    have hnon : ¬ IsIntegralIndex s := by
      intro hint
      have hint' := (isIntegralIndex_iff_of_isIntegralIndex_sub hcong).mp hint
      exact (Finset.mem_filter.mp hy).2
        ((isIntegralIndex_ratVecAction_iff (C ^ j)).mp hint')
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hnon⟩, hcong⟩
  · intro y hy y' hy' j hj j' hj' hcong
    exact hR.iterate_injective y (Finset.mem_filter.mp hy).1
      y' (Finset.mem_filter.mp hy').1 j hj j' hj' hcong
private theorem sfPeriodProduct_ratVecAction_flt_eq_mul {t : Fin 2 → ℚ}
    (ht : ¬ IsIntegralIndex t)
    (M : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    sfPeriodProduct (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) t) (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ)) (fracSymplecticFormRat t τ) τ * sfPeriodProduct t τ := by
  rw [sfPeriodProduct_ratVecAction_flt M t hτ,
    sfJacobiCocycleUHP_eq_quotient _ _ _ (sfPeriodProduct_ne_zero ht hτ)]
  exact (div_mul_cancel₀ _ (sfPeriodProduct_ne_zero ht hτ)).symm
private theorem qPochhammerFin_shift_ne_zero {α : ℝ} (hα : Irrational α)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (n : ℤ) :
    qPochhammerFin n ((fracSymplecticFormRat r α : ℝ) : ℂ) (α : ℂ) ≠ 0 := by
  have hlat := sigmaSLatticeFree_fracSymplecticFormRat hα hr
  apply qPochhammerFin_ne_zero_of_forall_ne_int n
    (fracSymplecticFormRat r α) α
  intro k _ m heq
  apply hlat (-k) m
  push_cast at heq ⊢
  linear_combination heq
private theorem tendsto_sfPeriodProduct_shift_div {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} (hα : Irrational α) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (e : Fin 2 → ℤ)
    (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => sfPeriodProduct (r + fun i => (e i : ℚ)) (tauSeq k) /
      sfPeriodProduct r (tauSeq k)) l
      (𝓝 (qPochhammerFin (e 1) ((fracSymplecticFormRat r α : ℝ) : ℂ) (α : ℂ))⁻¹) := by
  have hfin := qPochhammerFin_shift_ne_zero hα hr (e 1)
  have hfinT : Tendsto (fun k => qPochhammerFin (e 1)
      (fracSymplecticFormRat r (tauSeq k)) (tauSeq k)) l
      (𝓝 (qPochhammerFin (e 1) ((fracSymplecticFormRat r α : ℝ) : ℂ) (α : ℂ))) := by
    convert (continuousAt_qPochhammerFin (e 1) hfin).tendsto.comp
      ((fracSymplecticFormRat_tendsto r htau).prodMk_nhds htau) using 1
    rfl
  apply (hfinT.inv₀ hfin).congr'
  filter_upwards [him, hfinT.eventually_ne hfin] with k hk hkfin
  have harg : fracSymplecticFormRat (r + fun i => (e i : ℚ)) (tauSeq k) =
      fracSymplecticFormRat r (tauSeq k) + (e 1 : ℂ) * tauSeq k + (-e 0 : ℤ) := by
    simp only [fracSymplecticFormRat, Pi.add_apply]
    push_cast
    ring
  rw [sfPeriodProduct, sfPeriodProduct, harg,
    qPochhammer_add_intCast_mul_add_intCast _ _ hk (e 1) (-e 0) hkfin]
  exact (mul_div_cancel_right₀ _ (sfPeriodProduct_ne_zero hr hk)).symm
private def sfJacobiCocycleCharBoundary (C : SL(2, ℤ)) (t : Fin 2 → ℚ) (α : ℝ) : ℂ :=
  if h0 : 0 ≤ C 1 0 then wordSigmaS (fracSymplecticFormRat t α) α C h0
  else (wordSigmaS (fracSymplecticFormRat (ratVecAction (C : (Matrix (Fin 2) (Fin 2) ℤ)) t) α)
    α C⁻¹ (by rw [SL2Z.lowerLeft_inv]; omega))⁻¹
private theorem sfJacobiCocycle_char_inv {t : Fin 2 → ℚ}
    (ht : ¬ IsIntegralIndex t) (C : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ)) (fracSymplecticFormRat t τ) τ =
      (sfJacobiCocycleUHP ((C⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (fracSymplecticFormRat (ratVecAction (C : (Matrix (Fin 2) (Fin 2) ℤ)) t)
          (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ := by
  let tAct := ratVecAction (C : (Matrix (Fin 2) (Fin 2) ℤ)) t
  have htAct : ¬ IsIntegralIndex tAct := by
    simpa only [tAct] using mt (isIntegralIndex_ratVecAction_iff C).mp ht
  have hden := fltDenominator_ne_zero_of_im_ne_zero C hτ.ne'
  have harg : fracSymplecticFormRat tAct (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      fracSymplecticFormRat t τ /
        fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    dsimp only [tAct]
    rw [fracSymplecticFormRat_ratVecAction _ _ _ hden, C.2]
    simp
  rw [harg]
  have hnum : qPochhammer
      (fracSymplecticFormRat t τ /
        fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
    rw [← sfPeriodProduct_ratVecAction_flt C t hτ]
    exact sfPeriodProduct_ne_zero htAct (flt_im_pos C hτ)
  have hdenProd : qPochhammer (fracSymplecticFormRat t τ)
      τ ≠ 0 := sfPeriodProduct_ne_zero ht hτ
  exact (eq_inv_of_mul_eq_one_right
    (sfJacobiCocycle_inv_mul_self C _ _ hden hnum hdenProd))
private theorem tendsto_flt_pow_fixed {ι : Type*} {l : Filter ι}
    (w : ι → ℂ) {α : ℝ} {C : SL(2, ℤ)}
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hw : Tendsto w l (𝓝 (α : ℂ))) (j : ℕ) :
    Tendsto (fun k => flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (w k)) l
      (𝓝 (α : ℂ)) := by
  have hdenj : fltDenominator ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α ≠ 0 := by
    rw [fltDenominator_pow_of_flt_eq_self hj.ne' hfix]
    exact pow_ne_zero _ hj.ne'
  convert flt_tendsto ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) hw (by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hdenj) using 1
  rw [← ofReal_flt, flt_pow_of_flt_eq_self hj.ne' hfix]
private theorem tendsto_sfJacobiCocycle_char_neg {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} (hα : Irrational α) {t : Fin 2 → ℚ}
    (ht : ¬ IsIntegralIndex t) {C : SL(2, ℤ)}
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) (h0 : ¬ 0 ≤ C 1 0) :
    Tendsto (fun k => sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
      (fracSymplecticFormRat t (tauSeq k)) (tauSeq k)) l
      (𝓝 (sfJacobiCocycleCharBoundary C t α)) := by
  let t' := ratVecAction (C : (Matrix (Fin 2) (Fin 2) ℤ)) t
  have ht' : ¬ IsIntegralIndex t' := by
    simpa only [t'] using mt (isIntegralIndex_ratVecAction_iff C).mp ht
  have hjInv : 0 < fltDenominator ((C⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α := by
    have hprod := fltDenominator_inv_mul_self_of_flt_eq_self hj.ne' hfix
    have hval : fltDenominator ((C⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α =
        (fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    rw [hval]
    exact inv_pos.mpr hj
  have h0Inv : 0 ≤ (C⁻¹ : SL(2, ℤ)) 1 0 := by
    rw [SL2Z.lowerLeft_inv]
    omega
  have htau' : Tendsto (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (𝓝 (α : ℂ)) := by
    simpa only [pow_one] using tendsto_flt_pow_fixed tauSeq hfix hj htau 1
  have him' : ∀ᶠ k in l, 0 < (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    him.mono fun _ hk => flt_im_pos C hk
  have hlim := tendsto_qPochhammer_div_wordSigmaS
    (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) ht' hα h0Inv hjInv htau' him'
  have hword : wordSigmaS (fracSymplecticFormRat t' α) α C⁻¹ h0Inv ≠ 0 := by
    apply wordSigmaS_ne_zero hα _ (sigmaSLatticeFree_fracSymplecticFormRat hα ht')
      C⁻¹ h0Inv hjInv
    intro b hb
    exact (sigmaSLatticeFree_fracSymplecticFormRat_div hα ht' _ hjInv.ne') 0 b
      (by simpa using hb)
  have hlimInv : Tendsto (fun k => sfJacobiCocycleUHP
      ((C⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (fracSymplecticFormRat t' (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)))
      (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) l
      (𝓝 (wordSigmaS (fracSymplecticFormRat t' α) α C⁻¹ h0Inv)) := by
    apply hlim.congr'
    filter_upwards [him] with k hk
    exact (sfJacobiCocycleUHP_eq_quotient _ _ _
      (sfPeriodProduct_ne_zero ht' (flt_im_pos C hk))).symm
  simp only [sfJacobiCocycleCharBoundary, dite_eq_right h0]
  change Tendsto _ _ (𝓝 (wordSigmaS (fracSymplecticFormRat t' α)
    α C⁻¹ h0Inv)⁻¹)
  apply (hlimInv.inv₀ hword).congr'
  filter_upwards [him] with k hk
  exact (sfJacobiCocycle_char_inv ht C hk).symm
private theorem tendsto_sfJacobiCocycle_char {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} (hα : Irrational α) {t : Fin 2 → ℚ}
    (ht : ¬ IsIntegralIndex t) {C : SL(2, ℤ)}
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
      (fracSymplecticFormRat t (tauSeq k)) (tauSeq k)) l
      (𝓝 (sfJacobiCocycleCharBoundary C t α)) := by
  by_cases h0 : 0 ≤ C 1 0
  · simp only [sfJacobiCocycleCharBoundary, dite_eq_left h0]
    have hlim := tendsto_qPochhammer_div_wordSigmaS tauSeq ht hα h0 hj htau him
    apply hlim.congr'
    filter_upwards [him] with k hk
    exact (sfJacobiCocycleUHP_eq_quotient (C : (Matrix (Fin 2) (Fin 2) ℤ)) _ _
      (sfPeriodProduct_ne_zero ht hk)).symm
  · exact tendsto_sfJacobiCocycle_char_neg tauSeq hα ht hfix hj htau him h0
private theorem prod_range_div_shift (f g : ℕ → ℂ) (n : ℕ)
    (hf : f n ≠ 0) (hg : ∀ j ∈ Finset.range n, g j ≠ 0) :
    (∏ j ∈ Finset.range n, f j / g j) =
      (∏ j ∈ Finset.range n, f (j + 1) / g j) * f 0 / f n := by
  have hgprod : (∏ j ∈ Finset.range n, g j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hg
  have hshift : (∏ j ∈ Finset.range n, f (j + 1)) * f 0 =
      (∏ j ∈ Finset.range n, f j) * f n := by
    calc
      _ = ∏ j ∈ Finset.range (n + 1), f j := (Finset.prod_range_succ' f n).symm
      _ = _ := Finset.prod_range_succ f n
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp [hf, hgprod]
  exact hshift.symm
private def orbitIndex (C : SL(2, ℤ)) (y : Fin 2 → ℚ) (j : ℕ) : Fin 2 → ℚ :=
  ratVecAction ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y
private theorem orbitIndex_succ (C : SL(2, ℤ)) (y : Fin 2 → ℚ) (j : ℕ) :
    orbitIndex C y (j + 1) = ratVecAction (C : (Matrix (Fin 2) (Fin 2) ℤ)) (orbitIndex C y j) := by
  simp only [orbitIndex, pow_succ', Matrix.SpecialLinearGroup.coe_mul, ratVecAction_mul]
private theorem orbitIndex_ne_integral (C : SL(2, ℤ)) {y : Fin 2 → ℚ}
    (hy : ¬ IsIntegralIndex y) (j : ℕ) : ¬ IsIntegralIndex (orbitIndex C y j) := by
  exact mt (isIntegralIndex_ratVecAction_iff (C ^ j)).mp hy
private theorem flt_pow_succ (C : SL(2, ℤ)) (j : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    flt ((C ^ (j + 1) : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul]
  exact flt_mul _ _ _ (fltDenominator_ne_zero_of_im_ne_zero (C ^ j) hτ.ne')
private theorem prod_orbit_ratio_eq (C : SL(2, ℤ)) {y : Fin 2 → ℚ}
    (hy : ¬ IsIntegralIndex y) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∏ j ∈ Finset.range n,
        sfPeriodProduct (orbitIndex C y j) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          sfPeriodProduct (orbitIndex C y j) τ) =
      (∏ j ∈ Finset.range n, sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
        (fracSymplecticFormRat (orbitIndex C y j) τ) τ) *
        sfPeriodProduct y (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          sfPeriodProduct (orbitIndex C y n) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let f : ℕ → ℂ := fun j => sfPeriodProduct (orbitIndex C y j)
    (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
  let g : ℕ → ℂ := fun j => sfPeriodProduct (orbitIndex C y j) τ
  have hf (j : ℕ) : f j ≠ 0 :=
    sfPeriodProduct_ne_zero (orbitIndex_ne_integral C hy j) (flt_im_pos C hτ)
  have hg (j : ℕ) : g j ≠ 0 :=
    sfPeriodProduct_ne_zero (orbitIndex_ne_integral C hy j) hτ
  calc
    (∏ j ∈ Finset.range n, f j / g j) =
        (∏ j ∈ Finset.range n, f (j + 1) / g j) * f 0 / f n :=
      prod_range_div_shift f g n (hf n) (fun j _ => hg j)
    _ = (∏ j ∈ Finset.range n, sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
          (fracSymplecticFormRat (orbitIndex C y j) τ) τ) *
          sfPeriodProduct y (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          sfPeriodProduct (orbitIndex C y n) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
      have hprod : (∏ j ∈ Finset.range n, f (j + 1) / g j) =
          ∏ j ∈ Finset.range n, sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
            (fracSymplecticFormRat (orbitIndex C y j) τ) τ := by
        apply Finset.prod_congr rfl
        intro j _
        have hmove := sfPeriodProduct_ratVecAction_flt_eq_mul
          (orbitIndex_ne_integral C hy j) C hτ
        rw [← orbitIndex_succ C y j] at hmove
        exact (by
          dsimp only [f, g]
          rw [hmove]
          exact mul_div_cancel_right₀ _ (hg j))
      rw [hprod]
      simp only [f, orbitIndex, pow_zero, Matrix.SpecialLinearGroup.coe_one,
        ratVecAction_one]
private theorem pow_ratio_eq_prod_orbit (C : SL(2, ℤ)) {y : Fin 2 → ℚ}
    (hy : ¬ IsIntegralIndex y) (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    sfPeriodProduct y (flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
        sfPeriodProduct y τ =
      (∏ j ∈ Finset.range n,
        sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
          (fracSymplecticFormRat (orbitIndex C y j)
            (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
          (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
        sfPeriodProduct y (flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          sfPeriodProduct (orbitIndex C y n)
            (flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let f : ℕ → ℂ := fun j => sfPeriodProduct (orbitIndex C y j)
    (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
  let σ : ℕ → ℂ := fun j => sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
    (fracSymplecticFormRat (orbitIndex C y j)
      (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
  have hf0 : f 0 ≠ 0 :=
    sfPeriodProduct_ne_zero (orbitIndex_ne_integral C hy 0) (flt_im_pos (C ^ 0) hτ)
  have hstep (j : ℕ) : f (j + 1) = σ j * f j := by
    have hmove := sfPeriodProduct_ratVecAction_flt_eq_mul
      (orbitIndex_ne_integral C hy j) C (flt_im_pos (C ^ j) hτ)
    rw [← orbitIndex_succ C y j, ← flt_pow_succ C j hτ] at hmove
    exact hmove
  have htel : (∏ j ∈ Finset.range n, σ j) = f n / f 0 := by
    apply Finset.prod_range_induction σ (fun j => f j / f 0) (div_self hf0) n
    intro j _
    rw [hstep j]
    field_simp [hf0]
  rw [htel]
  simp only [f, orbitIndex, pow_zero, Matrix.SpecialLinearGroup.coe_one,
    ratVecAction_one, flt_one]
  have hfn := sfPeriodProduct_ne_zero (orbitIndex_ne_integral C hy n)
    (flt_im_pos (C ^ n) hτ)
  have hf0 := sfPeriodProduct_ne_zero hy hτ
  field_simp [hf0, show sfPeriodProduct (ratVecAction ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y)
    (flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 from hfn]
  exact (mul_div_cancel_right₀ _ hfn).symm
private theorem tendsto_orbit_endpoint_shift {ι : Type*} {l : Filter ι}
    (w : ι → ℂ) {α : ℝ} (hα : Irrational α) {C : SL(2, ℤ)}
    {y : Fin 2 → ℚ} (hy : ¬ IsIntegralIndex y) (n : ℕ) (e : Fin 2 → ℤ)
    (heq : orbitIndex C y n = y + fun i => (e i : ℚ))
    (hwT : Tendsto w l (𝓝 (α : ℂ)))
    (hwIm : ∀ᶠ k in l, 0 < (w k).im) :
    Tendsto (fun k => sfPeriodProduct y (w k) /
      sfPeriodProduct (orbitIndex C y n) (w k)) l
      (𝓝 (qPochhammerFin (e 1)
        ((fracSymplecticFormRat y α : ℝ) : ℂ) (α : ℂ))) := by
  have h := tendsto_sfPeriodProduct_shift_div w hα hy e hwT hwIm
  have h' := h.inv₀ (inv_ne_zero (qPochhammerFin_shift_ne_zero hα hy (e 1)))
  apply (show Tendsto _ l (𝓝 (qPochhammerFin (e 1)
    ((fracSymplecticFormRat y α : ℝ) : ℂ) (α : ℂ))) by
      simpa only [inv_inv] using h').congr'
  filter_upwards with k
  rw [heq, inv_div]
private theorem tendsto_sfPeriodProduct_orbit {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} (hα : Irrational α) {C : SL(2, ℤ)}
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    {y : Fin 2 → ℚ} (hy : ¬ IsIntegralIndex y) (n : ℕ)
    (hperiod : IsIntegralIndex (orbitIndex C y n - y))
    (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ∏ j ∈ Finset.range n,
      sfPeriodProduct (orbitIndex C y j) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct (orbitIndex C y j) (tauSeq k)) l
      (𝓝 (sfModularCocycleReal' y (C ^ n) α)) := by
  rcases l.eq_or_neBot with hbot | hne
  · subst l
    exact Filter.tendsto_bot
  let : l.NeBot := hne
  have hpowfix : flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α = α :=
    flt_pow_of_flt_eq_self hj.ne' hfix n
  have hpowden : 0 < fltDenominator ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α := by
    rw [fltDenominator_pow_of_flt_eq_self hj.ne' hfix]
    exact pow_pos hj n
  have hpowMem : C ^ n ∈ gammaSubgroup y :=
    mem_gammaSubgroup_of_isIntegralIndex hperiod
  let e : Fin 2 → ℤ := fun i => Classical.choose (hperiod i)
  have heq : orbitIndex C y n = y + fun i => (e i : ℚ) := by
    ext i
    have hi := Classical.choose_spec (hperiod i)
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    dsimp only [e]
    linarith
  let K : ℂ := qPochhammerFin (e 1) ((fracSymplecticFormRat y α : ℝ) : ℂ) (α : ℂ)
  have hTauPow (j : ℕ) := tendsto_flt_pow_fixed tauSeq hfix hj htau j
  have hImPow (j : ℕ) : ∀ᶠ k in l,
      0 < (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    him.mono fun _ hk => flt_im_pos (C ^ j) hk
  have hTauC : Tendsto (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (𝓝 (α : ℂ)) := by
    simpa only [pow_one] using hTauPow 1
  have hImC : ∀ᶠ k in l, 0 < (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    him.mono fun _ hk => flt_im_pos C hk
  have hshiftC := tendsto_orbit_endpoint_shift
    (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hα hy n e heq hTauC hImC
  have hshiftPow := tendsto_orbit_endpoint_shift
    (fun k => flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
    hα hy n e heq (hTauPow n) (hImPow n)
  let V : ℂ := ∏ j ∈ Finset.range n,
    sfJacobiCocycleCharBoundary C (orbitIndex C y j) α
  have hsig : Tendsto (fun k => ∏ j ∈ Finset.range n,
      sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
        (fracSymplecticFormRat (orbitIndex C y j) (tauSeq k)) (tauSeq k))
      l (𝓝 V) := by
    apply tendsto_finsetProd (Finset.range n)
    intro j _
    exact tendsto_sfJacobiCocycle_char tauSeq hα (orbitIndex_ne_integral C hy j)
      hfix hj htau him
  have hsigPow : Tendsto (fun k => ∏ j ∈ Finset.range n,
      sfJacobiCocycleUHP (C : (Matrix (Fin 2) (Fin 2) ℤ))
        (fracSymplecticFormRat (orbitIndex C y j)
          (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)))
        (flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)))
      l (𝓝 V) := by
    apply tendsto_finsetProd (Finset.range n)
    intro j _
    exact tendsto_sfJacobiCocycle_char
      (fun k => flt ((C ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
      hα (orbitIndex_ne_integral C hy j) hfix hj (hTauPow j) (hImPow j)
  have hleft : Tendsto (fun k => ∏ j ∈ Finset.range n,
      sfPeriodProduct (orbitIndex C y j) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct (orbitIndex C y j) (tauSeq k)) l (𝓝 (V * K)) := by
    apply (hsig.mul hshiftC).congr'
    filter_upwards [him] with k hk
    simpa only [mul_div_assoc] using (prod_orbit_ratio_eq C hy n hk).symm
  have hright : Tendsto (fun k =>
      sfPeriodProduct y (flt ((C ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct y (tauSeq k)) l (𝓝 (V * K)) := by
    apply (hsigPow.mul hshiftPow).congr'
    filter_upwards [him] with k hk
    simpa only [mul_div_assoc] using (pow_ratio_eq_prod_orbit C hy n hk).symm
  have hknown := tendsto_sfPeriodProduct_div_total tauSeq hpowMem hy hα hpowden
    hpowfix htau him
  have hvalue : V * K = sfModularCocycleRealTotal y (C ^ n) hpowMem α :=
    tendsto_nhds_unique hright hknown
  rw [sfModularCocycleReal'_of_mem hpowMem, ← hvalue]
  exact hleft
private theorem tendsto_sfPeriodProduct_congr_factor {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} (hα : Irrational α) {C : SL(2, ℤ)}
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    {s t : Fin 2 → ℚ} (ht : ¬ IsIntegralIndex t)
    (hcongr : IsIntegralIndex (s - t))
    (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k =>
      (sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct t (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) /
      (sfPeriodProduct s (tauSeq k) / sfPeriodProduct t (tauSeq k))) l (𝓝 (1 : ℂ)) := by
  let e : Fin 2 → ℤ := fun i => Classical.choose (hcongr i)
  have heq : s = t + fun i => (e i : ℚ) := by
    ext i
    have hi := Classical.choose_spec (hcongr i)
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    dsimp only [e]
    linarith
  have htauC : Tendsto (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (𝓝 (α : ℂ)) := by
    simpa only [pow_one] using tendsto_flt_pow_fixed tauSeq hfix hj htau 1
  have himC : ∀ᶠ k in l, 0 < (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    him.mono fun _ hk => flt_im_pos C hk
  let K : ℂ := (qPochhammerFin (e 1)
    ((fracSymplecticFormRat t α : ℝ) : ℂ) (α : ℂ))⁻¹
  have hK : K ≠ 0 := inv_ne_zero (qPochhammerFin_shift_ne_zero hα ht (e 1))
  have hshift : Tendsto (fun k => sfPeriodProduct s (tauSeq k) /
      sfPeriodProduct t (tauSeq k)) l (𝓝 K) := by
    simpa only [← heq] using tendsto_sfPeriodProduct_shift_div tauSeq hα ht e htau him
  have hshiftC : Tendsto (fun k => sfPeriodProduct s
      (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      sfPeriodProduct t (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) l (𝓝 K) := by
    simpa only [← heq] using tendsto_sfPeriodProduct_shift_div
      (fun k => flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hα ht e htauC himC
  convert hshiftC.div hshift hK using 1
  · exact congrArg 𝓝 (div_self hK).symm
private theorem sfPeriodProduct_div_eq_mul_correction {s t : Fin 2 → ℚ}
    (hs : ¬ IsIntegralIndex s) (ht : ¬ IsIntegralIndex t)
    (C : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct s τ =
      (sfPeriodProduct t (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct t τ) *
        ((sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          sfPeriodProduct t (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) /
          (sfPeriodProduct s τ / sfPeriodProduct t τ)) := by
  have hτC := flt_im_pos C hτ
  have hts := sfPeriodProduct_ne_zero ht hτ
  have hss := sfPeriodProduct_ne_zero hs hτ
  have htC := sfPeriodProduct_ne_zero ht hτC
  have hsC := sfPeriodProduct_ne_zero hs hτC
  field_simp [hts, hss, htC, hsC]
private theorem exists_orbit_representatives {C : SL(2, ℤ)}
    {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hSinj : ∀ s ∈ S, ∀ s' ∈ S, IsIntegralIndex (s - s') → s = s')
    (hR : IsOrbitDecomposition C S R m) :
    ∃ rep : Sigma (fun _ : Fin 2 → ℚ => ℕ) → Fin 2 → ℚ,
      (∀ q ∈ R.sigma (fun y => Finset.range (m y : ℕ)), rep q ∈ S) ∧
      (∀ q ∈ R.sigma (fun y => Finset.range (m y : ℕ)),
        IsIntegralIndex (rep q - orbitIndex C q.1 q.2)) ∧
      (∀ φ : (Fin 2 → ℚ) → ℂ,
        (∏ q ∈ R.sigma (fun y => Finset.range (m y : ℕ)), φ (rep q)) =
          ∏ s ∈ S, φ s) := by
  classical
  let T : Finset (Sigma (fun _ : Fin 2 → ℚ => ℕ)) :=
    R.sigma (fun y => Finset.range (m y : ℕ))
  have hexists (q : Sigma (fun _ : Fin 2 → ℚ => ℕ)) (hq : q ∈ T) :
      ∃ s ∈ S, IsIntegralIndex (s - orbitIndex C q.1 q.2) := by
    rcases Finset.mem_sigma.mp hq with ⟨hyR, hj⟩
    simpa only [orbitIndex] using
      hR.exists_mem q.1 hyR q.2 (Finset.mem_range.mp hj)
  let rep (q : Sigma (fun _ : Fin 2 → ℚ => ℕ)) : Fin 2 → ℚ :=
    if hq : q ∈ T then Classical.choose (hexists q hq) else 0
  have hrep_mem (q : Sigma (fun _ : Fin 2 → ℚ => ℕ)) (hq : q ∈ T) :
      rep q ∈ S := by
    simpa only [rep, dite_eq_left hq] using (Classical.choose_spec (hexists q hq)).1
  have hrep_congr (q : Sigma (fun _ : Fin 2 → ℚ => ℕ)) (hq : q ∈ T) :
      IsIntegralIndex (rep q - orbitIndex C q.1 q.2) := by
    simpa only [rep, dite_eq_left hq] using (Classical.choose_spec (hexists q hq)).2
  have hrep_inj (q : Sigma (fun _ : Fin 2 → ℚ => ℕ)) (hq : q ∈ T)
      (q' : Sigma (fun _ : Fin 2 → ℚ => ℕ)) (hq' : q' ∈ T)
      (heq : rep q = rep q') : q = q' := by
    rcases Finset.mem_sigma.mp hq with ⟨hyR, hj⟩
    rcases Finset.mem_sigma.mp hq' with ⟨hyR', hj'⟩
    have h1 := hrep_congr q hq
    have h2 := hrep_congr q' hq'
    rw [← heq] at h2
    have hdiff : IsIntegralIndex
        (orbitIndex C q.1 q.2 - orbitIndex C q'.1 q'.2) := by
      convert isIntegralIndex_sub h2 h1 using 1; abel
    obtain ⟨hyy, hjj⟩ := hR.iterate_injective q.1 hyR q'.1 hyR'
      q.2 (Finset.mem_range.mp hj) q'.2 (Finset.mem_range.mp hj') (by
        simpa only [orbitIndex] using hdiff)
    cases q with | mk y j =>
    cases q' with | mk y' j' =>
    cases hyy
    cases hjj
    rfl
  have hrep_surj (s : Fin 2 → ℚ) (hs : s ∈ S) :
      ∃ q, ∃ hq : q ∈ T, rep q = s := by
    obtain ⟨y, hyR, j, hj, hsj⟩ := hR.exists_iterate s hs
    let q : Sigma (fun _ : Fin 2 → ℚ => ℕ) := ⟨y, j⟩
    have hq : q ∈ T := Finset.mem_sigma.mpr
      ⟨hyR, Finset.mem_range.mpr hj⟩
    have hrep := hrep_congr q hq
    have hcongr : IsIntegralIndex (rep q - s) := by
      have hsj' : IsIntegralIndex (s - orbitIndex C y j) := by
        simpa only [orbitIndex] using hsj
      convert isIntegralIndex_sub hrep hsj' using 1; abel
    exact ⟨q, hq, hSinj (rep q) (hrep_mem q hq) s hs hcongr⟩
  have hprod_bij (φ : (Fin 2 → ℚ) → ℂ) :
      (∏ q ∈ T, φ (rep q)) = ∏ s ∈ S, φ s := by
    refine Finset.prod_bij (fun q _ => rep q)
      (fun q hq => hrep_mem q hq)
      (fun q hq q' hq' heq => hrep_inj q hq q' hq' heq)
      (fun s hs => hrep_surj s hs) ?_
    intro q _
    rfl
  exact ⟨rep, hrep_mem, hrep_congr, hprod_bij⟩
theorem tendsto_prod_sfPeriodProduct_div_orbits {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} (hα : Irrational α) {C : SL(2, ℤ)} (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) {S R : Finset (Fin 2 → ℚ)}
    {m : (Fin 2 → ℚ) → ℕ+} (hS : ∀ s ∈ S, ¬ IsIntegralIndex s)
    (hSinj : ∀ s ∈ S, ∀ s' ∈ S, IsIntegralIndex (s - s') → s = s')
    (hR : IsOrbitDecomposition C S R m) (htau : Tendsto tauSeq l (𝓝 (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ∏ s ∈ S, sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct s (tauSeq k)) l
      (𝓝 (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α)) := by
  let T : Finset (Sigma (fun _ : Fin 2 → ℚ => ℕ)) :=
    R.sigma (fun y => Finset.range (m y : ℕ))
  have hy (y : Fin 2 → ℚ) (hyR : y ∈ R) : ¬ IsIntegralIndex y :=
    hR.not_isIntegralIndex_of_mem hS hyR
  obtain ⟨rep, hrep_mem, hrep_congr, hprod_bij⟩ :=
    exists_orbit_representatives hSinj hR
  have horbit : Tendsto (fun k => ∏ q ∈ T,
      sfPeriodProduct (orbitIndex C q.1 q.2)
        (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k)) l
      (𝓝 (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α)) := by
    have h := tendsto_finsetProd R (fun y hyR =>
      tendsto_sfPeriodProduct_orbit tauSeq hα hfix hj (hy y hyR)
        (m y : ℕ) (hR.period y hyR) htau him)
    convert h using 1
    simp only [T, Finset.prod_sigma]
  have hcorrection : Tendsto (fun k => ∏ q ∈ T,
      (sfPeriodProduct (rep q) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct (orbitIndex C q.1 q.2)
          (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) /
      (sfPeriodProduct (rep q) (tauSeq k) /
        sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k))) l (𝓝 (1 : ℂ)) := by
    have h := tendsto_finsetProd T (fun q hq =>
      tendsto_sfPeriodProduct_congr_factor tauSeq hα hfix hj
        (orbitIndex_ne_integral C (hy q.1 (Finset.mem_sigma.mp hq).1) q.2)
        (hrep_congr q hq) htau him)
    simpa only [Finset.prod_const_one] using h
  have htotal := horbit.mul hcorrection
  have htotal' : Tendsto (fun k =>
      (∏ q ∈ T, sfPeriodProduct (orbitIndex C q.1 q.2)
          (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
          sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k)) *
      (∏ q ∈ T,
        (sfPeriodProduct (rep q) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
          sfPeriodProduct (orbitIndex C q.1 q.2)
            (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) /
        (sfPeriodProduct (rep q) (tauSeq k) /
          sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k)))) l
      (𝓝 (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α)) := by
    simpa only [mul_one] using htotal
  apply htotal'.congr'
  filter_upwards [him] with k hk
  calc
    (∏ q ∈ T, sfPeriodProduct (orbitIndex C q.1 q.2)
        (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k)) *
      (∏ q ∈ T,
        (sfPeriodProduct (rep q) (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
          sfPeriodProduct (orbitIndex C q.1 q.2)
            (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) /
        (sfPeriodProduct (rep q) (tauSeq k) /
          sfPeriodProduct (orbitIndex C q.1 q.2) (tauSeq k))) =
      (∏ q ∈ T, sfPeriodProduct (rep q)
        (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) / sfPeriodProduct (rep q) (tauSeq k)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro q hq
        exact (sfPeriodProduct_div_eq_mul_correction
          (hS (rep q) (hrep_mem q hq))
          (orbitIndex_ne_integral C (hy q.1 (Finset.mem_sigma.mp hq).1) q.2)
          C hk).symm
    _ = _ := hprod_bij (fun s =>
      sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct s (tauSeq k))
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def sfUpperApproach (α : ℝ) (n : ℕ) : ℂ :=
  (α : ℂ) + Complex.I / (n + 1 : ℕ)
lemma sfUpperApproach_im_pos (α : ℝ) (n : ℕ) : 0 < (sfUpperApproach α n).im := by
  simpa [sfUpperApproach, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    im_ofReal_add_I_div_pos α n
lemma tendsto_sfUpperApproach (α : ℝ) :
    Filter.Tendsto (sfUpperApproach α) Filter.atTop (nhds (α : ℂ)) := by
  change Filter.Tendsto (fun n => sfUpperApproach α n) Filter.atTop (nhds (α : ℂ))
  simpa [sfUpperApproach, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    tendsto_ofReal_add_I_div α
def sfUpperTriangularIndex (r : Fin 2 → ℚ) (a d : ℕ) (b : ℤ)
    (j : Fin a) (ell : Fin d) : Fin 2 → ℚ :=
  fun i =>
    if i = 0 then
      ((d : ℚ) * (r 0 - j) - b * (ell + r 1)) / (a * d)
    else
      (ell + r 1) / d
theorem sfUpperTriangularIndex_mem_preimage (r : Fin 2 → ℚ) {a d : ℕ} (b : ℤ) (j : Fin a)
    (ell : Fin d) : ∀ i, ∃ t : ℤ,
    (∑ k, ((!![(a : ℤ), b; 0, (d : ℤ)] : (Matrix (Fin 2) (Fin 2) ℤ)) i k : ℚ) *
        sfUpperTriangularIndex r a d b j ell k) - r i = (t : ℚ) := by
  have ha : 0 < a := Fin.pos j
  have hd : 0 < d := Fin.pos ell
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  intro i
  fin_cases i
  · refine ⟨-(j : ℤ), ?_⟩
    simp [Fin.sum_univ_two, sfUpperTriangularIndex]
    field_simp
    ring
  · refine ⟨(ell : ℤ), ?_⟩
    simp [Fin.sum_univ_two, sfUpperTriangularIndex]
    field_simp
    ring
theorem isIntegralIndex_of_sfUpperTriangularIndex (r : Fin 2 → ℚ) {a d : ℕ} (b : ℤ)
    (j : Fin a) (ell : Fin d) (h : IsIntegralIndex (sfUpperTriangularIndex r a d b j ell)) :
    IsIntegralIndex r := by
  obtain ⟨m₀, hm₀⟩ := h 0
  obtain ⟨m₁, hm₁⟩ := h 1
  have ha : 0 < a := Fin.pos j
  have hd : 0 < d := Fin.pos ell
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm₀' : ((d : ℚ) * (r 0 - j) - b * (ell + r 1)) / (a * d) = (m₀ : ℚ) := by
    simpa [sfUpperTriangularIndex] using hm₀
  have hm₁' : (ell + r 1) / d = (m₁ : ℚ) := by
    simpa [sfUpperTriangularIndex] using hm₁
  refine isIntegralIndex_of_coords ?_ ?_
  · refine ⟨(a : ℤ) * m₀ + b * m₁ + j, ?_⟩
    rw [div_eq_iff (mul_ne_zero haQ hdQ)] at hm₀'
    rw [div_eq_iff hdQ] at hm₁'
    push_cast at hm₀' hm₁' ⊢
    apply mul_left_cancel₀ hdQ
    rw [hm₁'] at hm₀'
    linear_combination hm₀'
  · refine ⟨(d : ℤ) * m₁ - ell, ?_⟩
    rw [div_eq_iff hdQ] at hm₁'
    push_cast at hm₁' ⊢
    linarith
theorem not_isIntegralIndex_sfUpperTriangularIndex (r : Fin 2 → ℚ) {a d : ℕ} (b : ℤ)
    (j : Fin a) (ell : Fin d) (hr : ¬ IsIntegralIndex r) :
    ¬ IsIntegralIndex (sfUpperTriangularIndex r a d b j ell) :=
  fun h => hr (isIntegralIndex_of_sfUpperTriangularIndex r b j ell h)
private theorem fin_eq_of_int_sub_eq_mul {n : ℕ} (u v : Fin n) (m : ℤ)
    (h : (u : ℤ) - v = m * n) : u = v := by
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.mpr ?_) u.isLt v.isLt
  exact ⟨-m, by
    calc
      (v : ℤ) - u = -((u : ℤ) - v) := by ring
      _ = -(m * n) := by rw [h]
      _ = (n : ℤ) * -m := by ring⟩
theorem sfUpperTriangularIndex_eq_of_sub_integral (r : Fin 2 → ℚ) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (b : ℤ) (p q : Fin d × Fin a)
    (h : IsIntegralIndex
      (sfUpperTriangularIndex r a d b p.2 p.1 -
        sfUpperTriangularIndex r a d b q.2 q.1)) : p = q := by
  obtain ⟨m₁, hm₁⟩ := h 1
  have hdQ : (d : ℚ) ≠ 0 := by positivity
  simp only [Pi.sub_apply, sfUpperTriangularIndex, Fin.isValue] at hm₁
  norm_num at hm₁
  have hm₁' : (p.1 : ℚ) - q.1 = (m₁ : ℚ) * d := by
    field_simp at hm₁
    linarith
  have hell : p.1 = q.1 := fin_eq_of_int_sub_eq_mul p.1 q.1 m₁ (by
    exact_mod_cast hm₁')
  obtain ⟨m₀, hm₀⟩ := h 0
  simp only [Pi.sub_apply, sfUpperTriangularIndex, ↓reduceIte] at hm₀
  rw [hell, div_sub_div_same, div_eq_iff (by positivity : (a : ℚ) * d ≠ 0)] at hm₀
  have hm₀' : (p.2 : ℚ) - q.2 = -(m₀ : ℚ) * a := by
    have hh : (d : ℚ) * ((q.2 : ℚ) - p.2) = d * (a * m₀) := by
      convert hm₀ using 1 <;> ring
    have hc := mul_left_cancel₀ hdQ hh
    linarith
  exact Prod.ext hell (fin_eq_of_int_sub_eq_mul p.2 q.2 (-m₀) (by
    exact_mod_cast hm₀'))
theorem sfPeriodProduct_ratio_upperTriangular (r : Fin 2 → ℚ)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (b : ℤ) (A : SL(2, ℤ)) (tau : ℂ)
    (htau : 0 < tau.im) :
    sfPeriodProduct r
          (((a : ℂ) * flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) tau + (b : ℂ)) / (d : ℂ)) /
        sfPeriodProduct r (((a : ℂ) * tau + (b : ℂ)) / (d : ℂ)) =
      ∏ ell : Fin d, ∏ j : Fin a,
        sfPeriodProduct (sfUpperTriangularIndex r a d b j ell)
              (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) tau) /
            sfPeriodProduct (sfUpperTriangularIndex r a d b j ell) tau := by
  rw [sfPeriodProduct_eq_prod_upperTriangular r a d ha hd b _
      (flt_im_pos A htau),
    sfPeriodProduct_eq_prod_upperTriangular r a d ha hd b _ htau,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro ell _
  rw [← Finset.prod_div_distrib]
  rfl
section UpperTriangularConjugate
variable {K : Type*} [Field K] [CharZero K]
theorem fltDenominator_eq_of_upperTriangular_semiconj {C D : (Matrix (Fin 2) (Fin 2) ℤ)}
    {a b d : ℤ} (hd : d ≠ 0) (hconj : !![a, b; 0, d] * C = D * !![a, b; 0, d]) (x : K) :
    fltDenominator D (((a : K) * x + b) / d) = fltDenominator C x := by
  have h10 := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) ↦ M 1 0) hconj
  have h11 := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) ↦ M 1 1) hconj
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h10 h11
  have h10K : (d : K) * C 1 0 = D 1 0 * a := by exact_mod_cast h10
  have h11K : (d : K) * C 1 1 = D 1 0 * b + D 1 1 * d := by exact_mod_cast h11
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  simp only [fltDenominator]
  field_simp
  linear_combination -x * h10K - h11K
theorem flt_upperTriangular_semiconj {C D : (Matrix (Fin 2) (Fin 2) ℤ)} {a b d : ℤ}
    (hd : d ≠ 0) (hconj : !![a, b; 0, d] * C = D * !![a, b; 0, d]) {x : K}
    (hden : fltDenominator C x ≠ 0) :
    flt D (((a : K) * x + b) / d) = ((a : K) * flt C x + b) / d := by
  have hjU (y : K) : fltDenominator !![a, b; 0, d] y ≠ 0 := by
    rw [fltDenominator_upperTriangular]
    exact_mod_cast hd
  have h := congrArg (fun M ↦ flt M x) hconj
  rw [flt_mul _ _ _ hden, flt_mul _ _ _ (hjU _),
    flt_upperTriangular, flt_upperTriangular] at h
  exact h.symm
theorem flt_upperTriangular_eq_self_of_semiconj {C D : (Matrix (Fin 2) (Fin 2) ℤ)} {a b d : ℤ}
    (hd : d ≠ 0) (hconj : !![a, b; 0, d] * C = D * !![a, b; 0, d]) {x : K}
    (hden : fltDenominator C x ≠ 0) (hfix : flt C x = x) :
    flt D (((a : K) * x + b) / d) = ((a : K) * x + b) / d := by
  rw [flt_upperTriangular_semiconj hd hconj hden, hfix]
end UpperTriangularConjugate
lemma tendsto_sfUpperTriangularApproach (a d : ℕ) (b : ℤ) (α : ℝ) :
    Filter.Tendsto
      (fun n ↦ ((a : ℂ) * sfUpperApproach α n + (b : ℂ)) / (d : ℂ))
      Filter.atTop (nhds ((((a : ℝ) * α + b) / d : ℝ) : ℂ)) := by
  have h := (((tendsto_sfUpperApproach α).const_mul (a : ℂ)).add_const (b : ℂ)).div_const
    (d : ℂ)
  norm_cast at h ⊢
lemma sfUpperTriangularApproach_im_pos (a d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (b : ℤ) (α : ℝ) (n : ℕ) :
    0 < (((a : ℂ) * sfUpperApproach α n + (b : ℂ)) / (d : ℂ)).im := by
  rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero, Complex.intCast_im]
  exact div_pos (mul_pos (by exact_mod_cast ha) (sfUpperApproach_im_pos α n))
    (by exact_mod_cast hd)
lemma flt_upperTriangular_semiconj_complex (a d : ℕ) (hd : 0 < d) (b : ℤ)
    (C D : SL(2, ℤ))
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    (tau : ℂ) (htau : 0 < tau.im) :
    flt (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℂ) * tau + b) / d) =
      ((a : ℂ) * flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) tau + b) / d := by
  simpa only [Int.cast_natCast] using flt_upperTriangular_semiconj
    (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0) hconj
    (fltDenominator_ne_zero_of_im_ne_zero C htau.ne')
private theorem tendsto_upperTriangularLeftRatio {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ)
    {C D : SL(2, ℤ)}
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    (hD : D ∈ gammaSubgroup r) {α : ℝ} (hα : Irrational α)
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) :
    Filter.Tendsto
      (fun n => sfPeriodProduct r
          (((a : ℂ) * flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) (sfUpperApproach α n) + b) / d) /
        sfPeriodProduct r (((a : ℂ) * sfUpperApproach α n + b) / d))
      Filter.atTop
      (nhds (sfModularCocycleRealTotal r D hD (((a : ℝ) * α + b) / d))) := by
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hβ : Irrational (((a : ℝ) * α + b) / d) :=
    ((hα.natCast_mul ha.ne').add_intCast b).div_natCast hd.ne'
  have hjD : 0 < fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ))
      (((a : ℝ) * α + b) / d) := by
    calc
      fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℝ) * α + b) / d) =
          fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α := by
        simpa only [Int.cast_natCast] using
          fltDenominator_eq_of_upperTriangular_semiconj hdZ hconj α
      _ > 0 := hj
  have hfixD : flt (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℝ) * α + b) / d) =
      ((a : ℝ) * α + b) / d :=
    flt_upperTriangular_eq_self_of_semiconj hdZ hconj hj.ne' hfix
  have hleft₀ := tendsto_sfPeriodProduct_div_total
    (fun n ↦ ((a : ℂ) * sfUpperApproach α n + (b : ℂ)) / (d : ℂ))
    hD hr hβ hjD hfixD (tendsto_sfUpperTriangularApproach a d b α)
    (Filter.Eventually.of_forall (sfUpperTriangularApproach_im_pos a d ha hd b α))
  exact hleft₀.congr' (Filter.Eventually.of_forall fun n ↦ by
    rw [flt_upperTriangular_semiconj_complex a d hd b C D hconj
      (sfUpperApproach α n) (sfUpperApproach_im_pos α n)])
theorem sfModularCocycleRealTotal_eq_prod_orbits_upperTriangular {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) {C D : SL(2, ℤ)}
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    (hD : D ∈ gammaSubgroup r)
    {α : ℝ} (hα : Irrational α) (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    {R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C
      (Finset.univ.image fun p : Fin d × Fin a ↦ sfUpperTriangularIndex r a d b p.2 p.1)
      R m) :
    sfModularCocycleRealTotal r D hD (((a : ℝ) * α + b) / d) =
      ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α := by
  classical
  let index : Fin d × Fin a → Fin 2 → ℚ :=
    fun p => sfUpperTriangularIndex r a d b p.2 p.1
  let S := Finset.univ.image index
  have hSnot : ∀ s ∈ S, ¬ IsIntegralIndex s := by
    intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact not_isIntegralIndex_sfUpperTriangularIndex r b p.2 p.1 hr
  have hSinj : ∀ s ∈ S, ∀ s' ∈ S,
      IsIntegralIndex (s - s') → s = s' := by
    intro s hs s' hs' hsub
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs'
    exact congrArg index (sfUpperTriangularIndex_eq_of_sub_integral r ha hd b p q hsub)
  have hinj : Function.Injective index := by
    intro p q hpq
    apply sfUpperTriangularIndex_eq_of_sub_integral r ha hd b p q
    simpa only [index, hpq, sub_self] using
      (show IsIntegralIndex (0 : Fin 2 → ℚ) from fun _ => ⟨0, by simp⟩)
  have hleft := tendsto_upperTriangularLeftRatio hr ha hd b hconj hD hα hfix hj
  have hprod := tendsto_prod_sfPeriodProduct_div_orbits
    (sfUpperApproach α) hα hfix hj hSnot hSinj hR
    (tendsto_sfUpperApproach α)
    (Filter.Eventually.of_forall (sfUpperApproach_im_pos α))
  apply tendsto_nhds_unique hleft
  apply hprod.congr'
  filter_upwards with n
  rw [Finset.prod_image hinj.injOn, Fintype.prod_prod_type]
  exact (sfPeriodProduct_ratio_upperTriangular r a d ha hd b C
    (sfUpperApproach α n) (sfUpperApproach_im_pos α n)).symm
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
structure IsPreimageTransversal (B : (Matrix (Fin 2) (Fin 2) ℤ)) (r : Fin 2 → ℚ)
    (S : Finset (Fin 2 → ℚ)) : Prop where
  mem_preimage : ∀ s ∈ S, IsIntegralIndex (ratVecAction B s - r)
  eq_of_isIntegralIndex_sub : ∀ s ∈ S, ∀ s' ∈ S, IsIntegralIndex (s - s') → s = s'
  exists_mem : ∀ s, IsIntegralIndex (ratVecAction B s - r) → ∃ s' ∈ S, IsIntegralIndex (s - s')
theorem IsPreimageTransversal.of_isIntegralIndex_sub {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    {r r' : Fin 2 → ℚ} {S : Finset (Fin 2 → ℚ)}
    (hS : IsPreimageTransversal B r S) (hrr' : IsIntegralIndex (r - r')) :
    IsPreimageTransversal B r' S := by
  refine ⟨?_, hS.eq_of_isIntegralIndex_sub, ?_⟩
  · intro s hs
    convert isIntegralIndex_add (hS.mem_preimage s hs) hrr' using 1; module
  · intro s hs
    apply hS.exists_mem s
    convert isIntegralIndex_sub hs hrr' using 1; module
open scoped Classical in
theorem IsPreimageTransversal.congruent_nonintegral {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    {r : Fin 2 → ℚ} {S T : Finset (Fin 2 → ℚ)}
    (hS : IsPreimageTransversal B r S) (hT : IsPreimageTransversal B r T) :
    (∀ t ∈ T.filter (fun s => ¬ IsIntegralIndex s),
      ∃ s ∈ S.filter (fun s => ¬ IsIntegralIndex s), IsIntegralIndex (t - s)) ∧
    (∀ s ∈ S.filter (fun s => ¬ IsIntegralIndex s),
      ∃ t ∈ T.filter (fun s => ¬ IsIntegralIndex s), IsIntegralIndex (s - t)) := by
  classical
  constructor
  · intro t ht
    obtain ⟨htT, htni⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, hsS, hts⟩ := hS.exists_mem t (hT.mem_preimage t htT)
    have hsni : ¬ IsIntegralIndex s := by
      intro hsi
      exact htni ((isIntegralIndex_iff_of_isIntegralIndex_sub hts).mpr hsi)
    exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hsni⟩, hts⟩
  · intro s hs
    obtain ⟨hsS, hsni⟩ := Finset.mem_filter.mp hs
    obtain ⟨t, htT, hst⟩ := hT.exists_mem s (hS.mem_preimage s hsS)
    have htni : ¬ IsIntegralIndex t := by
      intro hti
      exact hsni ((isIntegralIndex_iff_of_isIntegralIndex_sub hst).mpr hti)
    exact ⟨t, Finset.mem_filter.mpr ⟨htT, htni⟩, hst⟩
private theorem isIntegralIndex_preimage_of_sub {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    {r s s' : Fin 2 → ℚ} (hs : IsIntegralIndex (ratVecAction B s - r))
    (hsub : IsIntegralIndex (s - s')) : IsIntegralIndex (ratVecAction B s' - r) := by
  have hBsub := isIntegralIndex_ratVecAction B hsub
  have h := isIntegralIndex_sub hs hBsub
  convert h using 1
  rw [ratVecAction_sub]
  module
theorem sfModularCocycleReal'_conj_pow {s : Fin 2 → ℚ} {C : SL(2, ℤ)} (n : ℕ)
    (hCn : C ^ n ∈ gammaSubgroup s) (M : SL(2, ℤ)) {α : ℝ}
    (hα : Irrational α) (hs : ¬ IsIntegralIndex s)
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hjC : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hjM : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) :
    sfModularCocycleReal' (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) s)
        ((M * C * M⁻¹) ^ n) (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) =
      sfModularCocycleReal' s (C ^ n) α := by
  rw [conj_pow]
  rw [sfModularCocycleReal'_of_mem
    (mul_mul_inv_mem_gammaSubgroup_ratVecAction hCn M),
    sfModularCocycleReal'_of_mem hCn]
  exact sfModularCocycleRealTotal_mul_mul_inv hCn M hα hs
    (flt_pow_of_flt_eq_self hjC.ne' hfix n)
    (by rw [fltDenominator_pow_of_flt_eq_self hjC.ne' hfix]; positivity) hjM
theorem sfUpperTriangularIndex_injective (r : Fin 2 → ℚ) (a d : ℕ) (b : ℤ) :
    Function.Injective fun p : Fin d × Fin a ↦ sfUpperTriangularIndex r a d b p.2 p.1 := by
  intro p q hpq
  apply sfUpperTriangularIndex_eq_of_sub_integral r (Fin.pos p.2) (Fin.pos p.1) b p q
  simpa only [hpq, sub_self] using
    (show IsIntegralIndex (0 : Fin 2 → ℚ) from fun _ => ⟨0, by simp⟩)
private theorem exists_int_mul_add_fin (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ∃ q : ℤ, ∃ e : Fin n, q * n + e = k := by
  let e : Fin n := ⟨(k % (n : ℤ)).toNat, by
    have hnonneg := Int.emod_nonneg k (by positivity : (n : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < n)
    omega⟩
  have he : (e : ℤ) = k % (n : ℤ) := by
    simp only [e]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))]
  exact ⟨k / n, e, by rw [he]; exact Int.ediv_mul_add_emod k n⟩
private theorem exists_sfUpperTriangularIndex_sub_integral (r : Fin 2 → ℚ) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (b : ℤ) (s : Fin 2 → ℚ)
    (hs : IsIntegralIndex (ratVecAction !![(a : ℤ), b; 0, (d : ℤ)] s - r)) :
    ∃ p : Fin d × Fin a,
      IsIntegralIndex (s - sfUpperTriangularIndex r a d b p.2 p.1) := by
  obtain ⟨k₀, hk₀⟩ := (isIntegralIndex_ratVecAction_sub_iff.mp hs) 0
  obtain ⟨k₁, hk₁⟩ := (isIntegralIndex_ratVecAction_sub_iff.mp hs) 1
  norm_num [Fin.sum_univ_two] at hk₀ hk₁
  obtain ⟨y, ell, hy⟩ := exists_int_mul_add_fin d hd k₁
  let t : ℤ := k₀ - b * y
  obtain ⟨q, j, hq⟩ := exists_int_mul_add_fin a ha (-t)
  let x : ℤ := -q
  have hx : t + (j : ℤ) = (a : ℤ) * x := by
    dsimp only [x]
    linarith
  refine ⟨(ell, j), fun i => ?_⟩
  fin_cases i
  · refine ⟨x, ?_⟩
    change s 0 -
      ((d : ℚ) * (r 0 - j) - b * (ell + r 1)) / (a * d) = (x : ℚ)
    field_simp
    have hxQ : (t : ℚ) + j = a * x := by exact_mod_cast hx
    have hyQ : (y : ℚ) * d + ell = k₁ := by exact_mod_cast hy
    dsimp only [t] at hxQ
    push_cast at hxQ
    linear_combination d * hk₀ - b * hk₁ + d * hxQ + b * hyQ
  · refine ⟨y, ?_⟩
    change s 1 - (ell + r 1) / d = (y : ℚ)
    field_simp
    have hyQ : (y : ℚ) * d + ell = k₁ := by exact_mod_cast hy
    ring_nf at hk₁ hyQ ⊢
    linarith
theorem isPreimageTransversal_upperTriangular (r : Fin 2 → ℚ) {a d : ℕ} (ha : 0 < a)
    (hd : 0 < d) (b : ℤ) :
    IsPreimageTransversal !![(a : ℤ), b; 0, (d : ℤ)] r
      (Finset.univ.image fun p : Fin d × Fin a ↦ sfUpperTriangularIndex r a d b p.2 p.1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact isIntegralIndex_ratVecAction_sub_iff.2
      (sfUpperTriangularIndex_mem_preimage r b p.2 p.1)
  · intro s hs s' hs' hsub
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hs'
    subst s'
    exact congrArg (fun z => sfUpperTriangularIndex r a d b z.2 z.1)
      (sfUpperTriangularIndex_eq_of_sub_integral r ha hd b p q hsub)
  · intro s hs
    obtain ⟨p, hp⟩ := exists_sfUpperTriangularIndex_sub_integral r ha hd b s hs
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p), hp⟩
theorem IsPreimageTransversal.image_ratVecAction_inv {U : (Matrix (Fin 2) (Fin 2) ℤ)}
    {r : Fin 2 → ℚ} {S : Finset (Fin 2 → ℚ)} (hS : IsPreimageTransversal U r S) (R : SL(2, ℤ)) :
    IsPreimageTransversal (U * (R : (Matrix (Fin 2) (Fin 2) ℤ))) r
      (S.image (ratVecAction ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [ratVecAction_mul, ratVecAction_ratVecAction_inv]
    exact hS.mem_preimage t ht
  · intro s hs s' hs' hsub
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
    have htt' : IsIntegralIndex (t - t') := by
      rw [← ratVecAction_sub] at hsub
      exact (isIntegralIndex_ratVecAction_iff (R⁻¹)).mp hsub
    exact congrArg _ (hS.eq_of_isIntegralIndex_sub t ht t' ht' htt')
  · intro s hs
    rw [ratVecAction_mul] at hs
    obtain ⟨t, ht, hst⟩ := hS.exists_mem _ hs
    refine ⟨ratVecAction ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) t,
      Finset.mem_image_of_mem _ ht, ?_⟩
    apply (isIntegralIndex_ratVecAction_iff R).mp
    rw [ratVecAction_sub, ratVecAction_ratVecAction_inv]
    exact hst
private theorem not_isIntegralIndex_of_mem_preimage {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    {r s : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hs : IsIntegralIndex (ratVecAction B s - r)) : ¬ IsIntegralIndex s := by
  intro hsint
  apply hr
  have h := isIntegralIndex_sub (isIntegralIndex_ratVecAction B hsint) hs
  convert h using 1
  module
theorem upperTriangular_semiconj_of_factor {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    {A C : SL(2, ℤ)} (a d : ℕ) (b : ℤ) (R : SL(2, ℤ))
    (hfac : B = !![(a : ℤ), b; 0, (d : ℤ)] * R)
    (hconj : B * (C : (Matrix (Fin 2) (Fin 2) ℤ)) = (A : (Matrix (Fin 2) (Fin 2) ℤ)) * B) :
    !![(a : ℤ), b; 0, (d : ℤ)] *
        ((R * C * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (A : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)] := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [hfac] at hconj
  have hRR : (R : (Matrix (Fin 2) (Fin 2) ℤ)) *
      ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl
  calc
    _ = ((!![(a : ℤ), b; 0, (d : ℤ)] * R) * C) * (R⁻¹ : SL(2, ℤ)) := by
      noncomm_ring
    _ = ((A : (Matrix (Fin 2) (Fin 2) ℤ)) *
        (!![(a : ℤ), b; 0, (d : ℤ)] * R)) * (R⁻¹ : SL(2, ℤ)) := by rw [hconj]
    _ = ((A : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)]) *
        ((R : (Matrix (Fin 2) (Fin 2) ℤ)) * (R⁻¹ : SL(2, ℤ))) := by noncomm_ring
    _ = _ := by rw [hRR, Matrix.mul_one]
theorem fltDenominator_pos_of_upperTriangular_factor
    {B : (Matrix (Fin 2) (Fin 2) ℤ)} (a d : ℕ) (b : ℤ) (R : SL(2, ℤ)) {α : ℝ}
    (hd : 0 < d) (hfac : B = !![(a : ℤ), b; 0, (d : ℤ)] * R)
    (hRden : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) α ≠ 0)
    (hjB : 0 < fltDenominator B α) :
    0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) α := by
  rw [hfac, fltDenominator_mul _ _ _ hRden, fltDenominator_upperTriangular] at hjB
  have hdR : (0 : ℝ) < d := by positivity
  exact pos_of_mul_pos_right hjB hdR.le
private theorem flt_eq_upperTriangular_of_factor
    {B : (Matrix (Fin 2) (Fin 2) ℤ)} (a d : ℕ) (b : ℤ) (R : SL(2, ℤ)) {α : ℝ}
    (hfac : B = !![(a : ℤ), b; 0, (d : ℤ)] * R)
    (hRden : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) α ≠ 0) :
    flt B α = ((a : ℝ) * flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) α + b) / d := by
  rw [hfac, flt_mul _ _ _ hRden]
  simpa only [Int.cast_natCast] using
    flt_upperTriangular (K := ℝ) (a : ℤ) b (d : ℤ)
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) α)
private theorem orbitDecomp_upperTriangular_of_factor {B : (Matrix (Fin 2) (Fin 2) ℤ)} {r : Fin 2 → ℚ}
    {C : SL(2, ℤ)} {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hS : IsPreimageTransversal B r S) (hR : IsOrbitDecomposition C S R m)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ) (M : SL(2, ℤ))
    (hfac : B = !![(a : ℤ), b; 0, (d : ℤ)] * M) :
    IsOrbitDecomposition (M * C * M⁻¹)
      (Finset.univ.image fun p : Fin d × Fin a ↦ sfUpperTriangularIndex r a d b p.2 p.1)
      (R.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))))
      (fun t => m (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) t)) := by
  classical
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := !![(a : ℤ), b; 0, (d : ℤ)]
  let T := Finset.univ.image fun p : Fin d × Fin a ↦
    sfUpperTriangularIndex r a d b p.2 p.1
  let S' := S.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)))
  have hmat : B * ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) = U := by
    rw [hfac]
    change (U * (M : (Matrix (Fin 2) (Fin 2) ℤ))) * (M⁻¹ : SL(2, ℤ)) = U
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    simp
  have hS' : IsPreimageTransversal U r S' := by
    have hh := hS.image_ratVecAction_inv (M⁻¹)
    rw [hmat] at hh
    simpa only [inv_inv, S'] using hh
  have hT : IsPreimageTransversal U r T := isPreimageTransversal_upperTriangular r ha hd b
  exact (hR.image_ratVecAction M).of_congruent_set
    (fun t ht => hS'.exists_mem t (hT.mem_preimage t ht))
    (fun s hs => hT.exists_mem s (hS'.mem_preimage s hs))
private theorem prod_orbitFactors_conj {B : (Matrix (Fin 2) (Fin 2) ℤ)} {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) {C : SL(2, ℤ)} {S R : Finset (Fin 2 → ℚ)}
    {m : (Fin 2 → ℚ) → ℕ+} (hS : IsPreimageTransversal B r S)
    (hR : IsOrbitDecomposition C S R m) {α : ℝ} (hα : Irrational α)
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hjC : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) (M : SL(2, ℤ))
    (hjM : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) :
    ∏ y ∈ R.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))),
        sfModularCocycleReal' y ((M * C * M⁻¹) ^
          (m (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y) : ℕ))
          (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) =
      ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α := by
  classical
  have hinj : Function.Injective (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))) := by
    intro s t hst
    have h := congrArg (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) hst
    simpa only [ratVecAction_inv_ratVecAction] using h
  rw [Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro y hy
  obtain ⟨s, hs, hsy⟩ := hR.exists_mem y hy 0 (m y).pos
  have hpre : IsIntegralIndex (ratVecAction B y - r) :=
    isIntegralIndex_preimage_of_sub (hS.mem_preimage s hs) (by simpa using hsy)
  have hCn : C ^ (m y : ℕ) ∈ gammaSubgroup y :=
    mem_gammaSubgroup_of_isIntegralIndex (hR.period y hy)
  simpa only [ratVecAction_inv_ratVecAction] using
    sfModularCocycleReal'_conj_pow (m y : ℕ) hCn M hα
      (not_isIntegralIndex_of_mem_preimage hr hpre) hfix hjC hjM
theorem sfModularCocycleRealTotal_eq_prod_orbits_of_mem_Gf {f : ℕ} (hf : 0 < f)
    {B : (Matrix (Fin 2) (Fin 2) ℤ)} (hB : B ∈ Gf (f : ℤ)) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) {A C : SL(2, ℤ)}
    (hconj : B * (C : (Matrix (Fin 2) (Fin 2) ℤ)) = (A : (Matrix (Fin 2) (Fin 2) ℤ)) * B)
    (hA : A ∈ gammaSubgroup r)
    {α : ℝ} (hα : Irrational α) (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hjC : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hjB : 0 < fltDenominator B α) {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hS : IsPreimageTransversal B r S) (hR : IsOrbitDecomposition C S R m) :
    sfModularCocycleRealTotal r A hA (flt B α) =
      ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α := by
  classical
  obtain ⟨a, d, b, M, had, _, _, hfac⟩ :=
    exists_eq_upperTriangular_mul_of_mem_Gf hf hB
  have hadpos : 0 < a * d := by simpa only [had] using hf
  have ha : 0 < a := Nat.pos_of_mul_pos_right hadpos
  have hd : 0 < d := Nat.pos_of_mul_pos_left hadpos
  let C' : SL(2, ℤ) := M * C * M⁻¹
  let α' : ℝ := flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α
  have hMden := fltDenominator_ne_zero_of_irrational hα M
  have hα' : Irrational α' := Irrational.flt hα M
  have hjM := fltDenominator_pos_of_upperTriangular_factor a d b M hd hfac hMden hjB
  have hfix' : flt (C' : (Matrix (Fin 2) (Fin 2) ℤ)) α' = α' :=
    flt_mul_mul_inv_of_flt_eq_self M hMden hjC.ne' hfix
  have hjC' : 0 < fltDenominator (C' : (Matrix (Fin 2) (Fin 2) ℤ)) α' := by
    rw [fltDenominator_mul_mul_inv_of_flt_eq_self M hMden hjC.ne' hfix]
    exact hjC
  have hconj' := upperTriangular_semiconj_of_factor a d b M hfac hconj
  have hmain := sfModularCocycleRealTotal_eq_prod_orbits_upperTriangular
    hr ha hd b hconj' hA hα' hfix' hjC'
      (orbitDecomp_upperTriangular_of_factor hS hR ha hd b M hfac)
  rw [flt_eq_upperTriangular_of_factor a d b M hfac hMden]
  calc
    sfModularCocycleRealTotal r A hA (((a : ℝ) * α' + b) / d) =
        ∏ y ∈ R.image (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))),
          sfModularCocycleReal' y (C' ^
            (m (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y) : ℕ)) α' := hmain
    _ = _ := prod_orbitFactors_conj hr hS hR hα hfix hjC M hjM
end SIC
end
end
