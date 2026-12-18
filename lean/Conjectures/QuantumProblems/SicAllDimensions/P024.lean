import Conjectures.QuantumProblems.SicAllDimensions.P010
import Conjectures.QuantumProblems.SicAllDimensions.P011
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P023

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real ModularGroup
open scoped MatrixGroups
namespace SIC
private lemma sfJacobiCocycle_of_eq_T_zpow_mul_S_mul {M N : SL(2, ℤ)} {r : ℤ}
    (hMeq : M = T ^ r * (S * N)) (z τ : ℂ) (hτ : 0 < τ.im)
    (hnum : qPochhammer (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0)
    (hmid : qPochhammer (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ)) z τ =
      sfJacobiCocycleUHP (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ))
          (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        sfJacobiCocycleUHP (N : (Matrix (Fin 2) (Fin 2) ℤ)) z τ := by
  subst hMeq
  have hSN : fltDenominator ((S * N : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero (S * N : SL(2, ℤ)) hτ.ne'
  rw [Matrix.SpecialLinearGroup.coe_mul (T ^ r), fltDenominator_mul _ _ τ hSN,
    fltDenominator_T_zpow, one_mul, flt_mul _ _ τ hSN, flt_T_zpow,
    qPochhammer_tau_add_intCast] at hnum
  calc sfJacobiCocycleUHP ((T ^ r * (S * N) : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) z τ
      = sfJacobiCocycleUHP ((S * N : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) z τ :=
        sfJacobiCocycle_T_zpow_mul r (S * N) z τ hτ
    _ = _ := by
      simpa using sfJacobiCocycle_mul_of_num_ne_zero ModularGroup.S N z τ hτ hnum hmid
theorem sfJacobiCocycle_hjStep (M : SL(2, ℤ)) (z τ : ℂ) (hτ : 0 < τ.im)
    (hnum : qPochhammer (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0)
    (hmid : qPochhammer (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ)) z τ =
      sfJacobiCocycleUHP (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ))
          (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        sfJacobiCocycleUHP ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) z τ :=
  sfJacobiCocycle_of_eq_T_zpow_mul_S_mul
    (by rw [← mul_assoc]; exact hjStep_reconstruct M) z τ hτ hnum hmid
theorem tendsto_sfJacobiCocycle_word {ι : Type*} {l : Filter ι}
    (zSeq tauSeq : ι → ℂ) (z τ : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hterm : M 1 0 = 0 → 0 < M 0 0)
    (hzT : Filter.Tendsto zSeq l (nhds (z : ℂ)))
    (htauT : Filter.Tendsto tauSeq l (nhds (τ : ℂ)))
    (him : ∀ᶠ n in l, 0 < (tauSeq n).im)
    (hper : ∀ N : SL(2, ℤ), WordSigmaSVisits M N →
      0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlatReal : ∀ N : SL(2, ℤ), WordSigmaSVisits M N →
      SigmaSLatticeFree (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (hlat : ∀ N : SL(2, ℤ), N = M ∨ WordSigmaSVisits M N →
      ∀ᶠ n in l, ¬ IsPeriodLatticePoint (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n))
        (zSeq n / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n))) :
    Filter.Tendsto (fun n => sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ))
        (zSeq n) (tauSeq n)) l (nhds (wordSigmaS z τ M h0)) := by
  by_cases hz : M 1 0 = 0
  ·
    obtain ⟨k, hMT⟩ : ∃ k : ℤ, M = T ^ k :=
      ⟨M 0 1, eq_T_zpow_of_lowerLeft_eq_zero M hz (hterm hz)⟩
    rw [wordSigmaS_of_lowerLeft_eq_zero z τ M h0 hz]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [him, hlat M (Or.inl rfl)] with n hn1 hn2
    have hn : qPochhammer (zSeq n / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n))
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n)) ≠ 0 :=
      qPochhammer_ne_zero_of_not_isPeriodLatticePoint (flt_im_pos M hn1) hn2
    rw [hMT] at hn ⊢
    rw [fltDenominator_T_zpow, flt_T_zpow, div_one, qPochhammer_tau_add_intCast] at hn
    exact (sfJacobiCocycle_T_zpow k (zSeq n) (tauSeq n) hn).symm
  · have hpos : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
    have h0' : 0 ≤ (hjStep M).2 1 0 := by
      rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hpos.ne'
    have hlt : (hjStep M).2 1 0 < M 1 0 := by
      rw [hjStep_snd_lowerLeft]; exact Int.emod_lt_of_pos _ hpos
    have hvis : WordSigmaSVisits M (hjStep M).2 := WordSigmaSVisits.base hz
    have hperN : 0 < flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := hper _ hvis
    have hden0 : fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
      intro h
      rw [show flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 0 by
        unfold flt; unfold fltDenominator at h; rw [h, div_zero]] at hperN
      exact lt_irrefl 0 hperN
    have hdenC : fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
      rw [← ofReal_fltDenominator]
      exact_mod_cast hden0
    have hargT : Filter.Tendsto
        (fun n => zSeq n / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n)) l
        (nhds ((z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div, ofReal_fltDenominator]
      exact hzT.div (fltDenominator_tendsto _ htauT) hdenC
    have hmodT : Filter.Tendsto
        (fun n => flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n)) l
        (nhds ((flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) := by
      simpa only [ofReal_flt] using
        flt_tendsto ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hdenC
    have hS := tendsto_sfJacobiCocycle_S_sigmaSHonest
      (fun n => zSeq n / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n))
      (fun n => flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq n))
      (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) hperN (hlatReal _ hvis) hargT hmodT
      (by filter_upwards [him] with n hn; exact flt_im_pos (hjStep M).2 hn)
      (hlat _ (Or.inr hvis))
    have hIH := tendsto_sfJacobiCocycle_word zSeq tauSeq z τ (hjStep M).2 h0'
      (fun _ => by rw [(hjStep_snd_entries M).1]; exact hpos) hzT htauT him
      (fun P hP => hper P (hvis.trans hP)) (fun P hP => hlatReal P (hvis.trans hP))
      (fun P hP => hlat P (by
        rcases hP with rfl | hP
        · exact Or.inr hvis
        · exact Or.inr (hvis.trans hP)))
    rw [wordSigmaS_of_lowerLeft_ne_zero z τ M h0 hz h0']
    refine Filter.Tendsto.congr' ?_ (hS.mul hIH)
    filter_upwards [him, hlat M (Or.inl rfl), hlat _ (Or.inr hvis)] with n hn1 hn2 hn3
    exact (sfJacobiCocycle_hjStep M (zSeq n) (tauSeq n) hn1
      (qPochhammer_ne_zero_of_not_isPeriodLatticePoint (flt_im_pos M hn1) hn2)
      (qPochhammer_ne_zero_of_not_isPeriodLatticePoint
        (flt_im_pos (hjStep M).2 hn1) hn3)).symm
termination_by (M 1 0).toNat
decreasing_by omega
end SIC
end
end

section
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
private lemma tendsto_qPochhammerFin_nQPInt {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ) (τ : ℝ)
    (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ))
    (hdenM : fltDenominator M τ ≠ 0)
    (htauT : Filter.Tendsto tauSeq l (nhds (τ : ℂ)))
    (hfin : qPochhammerFin (nQPInt r M)
      (((fracSymplecticFormRat r τ : ℝ) : ℂ) / ((fltDenominator M τ : ℝ) : ℂ))
      (((flt M τ : ℝ) : ℂ)) ≠ 0) :
    Filter.Tendsto (fun k => qPochhammerFin (nQPInt r M)
        (fracSymplecticFormRat r (tauSeq k) / fltDenominator M (tauSeq k))
        (flt M (tauSeq k))) l
      (nhds (qPochhammerFin (nQPInt r M)
        (((fracSymplecticFormRat r τ : ℝ) : ℂ) / ((fltDenominator M τ : ℝ) : ℂ))
        (((flt M τ : ℝ) : ℂ)))) := by
  have hdenC : fltDenominator M (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hdenM
  have hargT : Filter.Tendsto
      (fun k => fracSymplecticFormRat r (tauSeq k) / fltDenominator M (tauSeq k)) l
      (nhds (((fracSymplecticFormRat r τ : ℝ) : ℂ) / ((fltDenominator M τ : ℝ) : ℂ))) := by
    rw [ofReal_fltDenominator]
    exact (fracSymplecticFormRat_tendsto r htauT).div (fltDenominator_tendsto _ htauT) hdenC
  have hmodT : Filter.Tendsto (fun k => flt M (tauSeq k)) l (nhds ((flt M τ : ℝ) : ℂ)) := by
    rw [ofReal_flt]
    exact flt_tendsto _ htauT hdenC
  simpa only [Function.comp_def] using
    (continuousAt_qPochhammerFin (nQPInt r M) hfin).tendsto.comp (hargT.prodMk_nhds hmodT)
private lemma not_isIntegralIndex_of_latticeFree_approach {ι : Type*} {l : Filter ι}
    [l.NeBot] (tauSeq : ι → ℂ) {r : Fin 2 → ℚ} (M : SL(2, ℤ))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im)
    (hlat : ∀ᶠ k in l, ¬ IsPeriodLatticePoint (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
      (fracSymplecticFormRat r (tauSeq k) /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) :
    ¬ IsIntegralIndex r := by
  intro hr
  obtain ⟨k, himk, hlatk⟩ := (him.and hlat).exists
  have hs := isIntegralIndex_ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) hr
  obtain ⟨a, ha⟩ := hs 1
  obtain ⟨b, hb⟩ := hs 0
  apply hlatk
  refine ⟨-b, a, ?_⟩
  have harg := fracSymplecticFormRat_ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r (tauSeq k)
    (fltDenominator_ne_zero_of_im_ne_zero M himk.ne')
  rw [M.2, Int.cast_one, one_mul] at harg
  rw [← harg, fracSymplecticFormRat, ha, hb]
  push_cast
  ring
theorem tendsto_sfPeriodProduct_div_sfModularCocycleReal {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) (τ : ℝ) {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0)
    (hterm : M 1 0 = 0 → 0 < M 0 0)
    (hdenM : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (htauT : Filter.Tendsto tauSeq l (nhds (τ : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im)
    (hfin : qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
      (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
      (((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) ≠ 0)
    (hper : ∀ N : SL(2, ℤ), WordSigmaSVisits M N →
      0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlatReal : ∀ N : SL(2, ℤ), WordSigmaSVisits M N →
      SigmaSLatticeFree (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (fracSymplecticFormRat r τ / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (hlat : ∀ N : SL(2, ℤ), N = M ∨ WordSigmaSVisits M N →
      ∀ᶠ k in l, ¬ IsPeriodLatticePoint (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
        (fracSymplecticFormRat r (tauSeq k) /
          fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) :
    Filter.Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l (nhds (sfModularCocycleReal r M hM h0 τ)) := by
  rcases l.eq_or_neBot with hl | hl
  · subst l
    exact Filter.tendsto_bot
  let := hl
  have hr := not_isIntegralIndex_of_latticeFree_approach tauSeq M him (hlat M (Or.inl rfl))
  have hword := tendsto_sfJacobiCocycle_word
    (fun k => fracSymplecticFormRat r (tauSeq k)) tauSeq (fracSymplecticFormRat r τ) τ
    M h0 hterm (fracSymplecticFormRat_tendsto r htauT) htauT him hper hlatReal hlat
  have hfinT := tendsto_qPochhammerFin_nQPInt tauSeq τ r (M : (Matrix (Fin 2) (Fin 2) ℤ))
    hdenM htauT hfin
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr]
  refine Filter.Tendsto.congr' ?_ (hword.div hfinT hfin)
  filter_upwards [him, hfinT.eventually_ne hfin] with k hk1 hk2
  exact (sfPeriodProduct_flt_div_sfPeriodProduct hM hk1 (sfPeriodProduct_ne_zero hr hk1) hk2).symm
theorem tendsto_qPochhammer_div_wordSigmaS {ι : Type*}
    {l : Filter ι} (tauSeq : ι → ℂ) {τ : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hr : ¬ IsIntegralIndex r) (hτ : Irrational τ) (h0 : 0 ≤ M 1 0)
    (hdenM : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (htauT : Filter.Tendsto tauSeq l (nhds (τ : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Filter.Tendsto (fun k =>
        qPochhammer (fracSymplecticFormRat r (tauSeq k) /
            fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
          (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        qPochhammer (fracSymplecticFormRat r (tauSeq k)) (tauSeq k)) l
      (nhds (wordSigmaS (fracSymplecticFormRat r τ) τ M h0)) := by
  have hword := tendsto_sfJacobiCocycle_word
    (fun k => fracSymplecticFormRat r (tauSeq k)) tauSeq (fracSymplecticFormRat r τ) τ
    M h0 (topLeft_pos_of_lowerLeft_eq_zero hdenM)
    (fracSymplecticFormRat_tendsto r htauT) htauT him
    (fun _ hN => (WordSigmaSVisits.period_pos τ hτ h0 hdenM hN).1)
    (fun _ hN => sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr _
      (WordSigmaSVisits.period_pos τ hτ h0 hdenM hN).2.ne')
    (fun N _ => by
      filter_upwards [him] with k hk
      exact not_isPeriodLatticePoint_fracSymplecticFormRat_div hr _ hk.ne'
        (fltDenominator_ne_zero_of_im_ne_zero N hk.ne'))
  apply hword.congr'
  filter_upwards [him] with k hk
  exact sfJacobiCocycleUHP_eq_quotient (M : (Matrix (Fin 2) (Fin 2) ℤ))
    (fracSymplecticFormRat r (tauSeq k)) (tauSeq k) (sfPeriodProduct_ne_zero hr hk)
theorem tendsto_sfPeriodProduct_div_of_not_isIntegralIndex {ι : Type*}
    {l : Filter ι} (tauSeq : ι → ℂ) {τ : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hr : ¬ IsIntegralIndex r)
    (hτ : Irrational τ) (h0 : 0 ≤ M 1 0)
    (hdenM : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (htauT : Filter.Tendsto tauSeq l (nhds (τ : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Filter.Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l (nhds (sfModularCocycleReal r M hM h0 τ)) :=
  tendsto_sfPeriodProduct_div_sfModularCocycleReal tauSeq τ hM h0
    (topLeft_pos_of_lowerLeft_eq_zero hdenM) hdenM.ne' htauT him
    (qPochhammerFin_nQPInt_ne_zero_of_irrational hr _ hτ hdenM.ne')
    (fun _ hN => (WordSigmaSVisits.period_pos τ hτ h0 hdenM hN).1)
    (fun _ hN => sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr _
      (WordSigmaSVisits.period_pos τ hτ h0 hdenM hN).2.ne')
    (fun N _ => by
      filter_upwards [him] with k hk
      exact not_isPeriodLatticePoint_fracSymplecticFormRat_div hr _ hk.ne'
        (fltDenominator_ne_zero_of_im_ne_zero N hk.ne'))
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped MatrixGroups
namespace SIC
def reflectionMatrix : (Matrix (Fin 2) (Fin 2) ℤ) := !![-1, 0; 0, 1]
theorem det_reflectionMatrix : reflectionMatrix.det = -1 := by
  simp [reflectionMatrix, Matrix.det_fin_two]
theorem reflectionMatrix_mul_self : reflectionMatrix * reflectionMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflectionMatrix]
theorem fltDenominator_reflectionMatrix {K : Type*} [DivisionRing K] (τ : K) :
    fltDenominator reflectionMatrix τ = 1 := by
  simp [fltDenominator, reflectionMatrix]
theorem flt_reflectionMatrix {K : Type*} [DivisionRing K] (τ : K) :
    flt reflectionMatrix τ = -τ := by
  simp [flt, reflectionMatrix]
theorem ratVecAction_reflectionMatrix_apply (r : Fin 2 → ℚ) :
    ratVecAction reflectionMatrix r 0 = -r 0 ∧ ratVecAction reflectionMatrix r 1 = r 1 := by
  simp [ratVecAction, reflectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
theorem sfPeriodProduct_ratVecAction_flt (R : SL(2, ℤ)) (r : Fin 2 → ℚ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    sfPeriodProduct (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      qPochhammer (fracSymplecticFormRat r τ / fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  unfold sfPeriodProduct
  rw [fracSymplecticFormRat_ratVecAction _ r τ
    (fltDenominator_ne_zero_of_im_ne_zero R hτ.ne'), R.2]
  simp
theorem conj_sfPeriodProduct (r : Fin 2 → ℚ) {τ : ℂ} (hτ : 0 < τ.im) :
    starRingEnd ℂ (sfPeriodProduct r τ) =
      sfPeriodProduct (ratVecAction reflectionMatrix r) (-(starRingEnd ℂ τ)) := by
  rcases ratVecAction_reflectionMatrix_apply r with ⟨hr0, hr1⟩
  unfold sfPeriodProduct qPochhammer
  have hp := (qPochhammer_multipliable (fracSymplecticFormRat r τ) τ hτ).hasProd
  rw [← (hp.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq]
  apply tprod_congr
  intro j
  simp only [Function.comp_apply, map_sub, map_one, ← Complex.exp_conj, map_mul,
    map_add, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  simp only [fracSymplecticFormRat, hr0, hr1, Rat.cast_neg, map_sub, map_mul,
    map_ratCast]
  ring
theorem conj_flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) :
    starRingEnd ℂ (flt M τ) = flt M (starRingEnd ℂ τ) := by
  simp only [flt, map_div₀, map_add, map_mul, map_intCast]
private theorem flt_mul_reflectionMatrix_conj {A' : SL(2, ℤ)} (τ : ℂ) :
    flt (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (-(starRingEnd ℂ τ)) =
      flt ((A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix) (starRingEnd ℂ τ) := by
  rw [flt_mul _ _ _ (by simp [fltDenominator_reflectionMatrix]), flt_reflectionMatrix]
private theorem flt_reflectionMatrix_mul_conj {A : SL(2, ℤ)} {τ : ℂ} (hτ : 0 < τ.im) :
    flt (reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ))) (starRingEnd ℂ τ) =
      -(starRingEnd ℂ (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  have him : (starRingEnd ℂ τ).im ≠ 0 := by
    simp only [conj_im, ne_eq, neg_eq_zero]
    exact hτ.ne'
  rw [flt_mul _ _ _ (fltDenominator_ne_zero_of_im_ne_zero A him)]
  simp only [flt_reflectionMatrix, conj_flt]
theorem flt_neg_conj_of_mul_reflectionMatrix_eq {A A' : SL(2, ℤ)}
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ))) {τ : ℂ} (hτ : 0 < τ.im) :
    flt (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (-(starRingEnd ℂ τ)) =
      -(starRingEnd ℂ (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) := by
  rw [flt_mul_reflectionMatrix_conj τ, hconj,
    flt_reflectionMatrix_mul_conj hτ]
theorem sfModularCocycleReal_ne_zero_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) {τ : ℝ}
    (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleReal r M hM h0 τ ≠ 0 := by
  intro hz
  have hnorm := norm_sfModularCocycleReal_mul_neg_of_flt_eq_self hτ hM h0 hjac hfix
    (sigmaSLatticeFree_fracSymplecticFormRat hτ hr)
  rw [hz, zero_mul, norm_zero] at hnorm
  norm_num at hnorm
theorem sfModularCocycleRealTotal_of_neg_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hneg : M 1 0 < 0) {τ : ℝ}
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ =
      (sfModularCocycleReal r M⁻¹ (inv_mem_gammaSubgroup hM)
        (by rw [SL2Z.lowerLeft_inv]; omega) τ)⁻¹ := by
  rw [sfModularCocycleRealTotal, dite_eq_right (by omega), hfix]
private theorem fltDenominator_inv_pos_of_flt_eq_self {M : SL(2, ℤ)} {τ : ℝ}
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    0 < fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hprod := fltDenominator_inv_mul_self_of_flt_eq_self hjac.ne' hfix
  have heq : fltDenominator
      ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      1 / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    (eq_div_iff hjac.ne').mpr hprod
  rw [heq]
  positivity
theorem sfModularCocycleRealTotal_ne_zero_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) {τ : ℝ}
    (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ ≠ 0 := by
  by_cases h0 : 0 ≤ M 1 0
  · rw [sfModularCocycleRealTotal_of_nonneg hM h0]
    exact sfModularCocycleReal_ne_zero_of_flt_eq_self hM h0 hτ hr hjac hfix
  · have hneg : M 1 0 < 0 := lt_of_not_ge h0
    rw [sfModularCocycleRealTotal_of_neg_of_flt_eq_self hM hneg hfix]
    apply inv_ne_zero
    have hfix' := flt_inv_of_flt_eq_self hjac.ne' hfix
    have hjac' := fltDenominator_inv_pos_of_flt_eq_self hjac hfix
    exact sfModularCocycleReal_ne_zero_of_flt_eq_self (inv_mem_gammaSubgroup hM)
      (by rw [SL2Z.lowerLeft_inv]; omega) hτ hr hjac' hfix'
private theorem tendsto_sfPeriodProduct_div_total_of_lowerLeft_neg {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {τ : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hr : ¬ IsIntegralIndex r)
    (hτ : Irrational τ) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (hneg : M 1 0 < 0)
    (htauT : Tendsto tauSeq l (nhds (τ : ℂ))) (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l
      (nhds (sfModularCocycleRealTotal r M hM τ)) := by
  have hjacC : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjac.ne'
  have htauT' : Tendsto (fun k => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (nhds (τ : ℂ)) := by
    convert flt_tendsto (M : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hjacC using 1
    rw [← ofReal_flt, hfix]
  have him' : ∀ᶠ k in l,
      0 < (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im := by
    filter_upwards [him] with k hk
    exact flt_im_pos M hk
  have hfix' := flt_inv_of_flt_eq_self hjac.ne' hfix
  have hjac' := fltDenominator_inv_pos_of_flt_eq_self hjac hfix
  have hlim := tendsto_sfPeriodProduct_div_of_not_isIntegralIndex
    (fun k => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))
    (inv_mem_gammaSubgroup hM) hr hτ (by rw [SL2Z.lowerLeft_inv]; omega)
    hjac' htauT' him'
  have hnonzero := sfModularCocycleReal_ne_zero_of_flt_eq_self
    (inv_mem_gammaSubgroup hM) (by rw [SL2Z.lowerLeft_inv]; omega) hτ hr hjac' hfix'
  rw [sfModularCocycleRealTotal_of_neg_of_flt_eq_self hM hneg hfix]
  apply (hlim.inv₀ hnonzero).congr'
  filter_upwards [him] with k hk
  rw [inv_div, flt_inv_flt M _
    (fltDenominator_ne_zero_of_im_ne_zero M hk.ne')]
theorem tendsto_sfPeriodProduct_div_total {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {τ : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hr : ¬ IsIntegralIndex r)
    (hτ : Irrational τ) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (htauT : Tendsto tauSeq l (nhds (τ : ℂ))) (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l (nhds (sfModularCocycleRealTotal r M hM τ)) := by
  by_cases h0 : 0 ≤ M 1 0
  · rw [sfModularCocycleRealTotal_of_nonneg hM h0]
    exact tendsto_sfPeriodProduct_div_of_not_isIntegralIndex
      tauSeq hM hr hτ h0 hjac htauT him
  · exact tendsto_sfPeriodProduct_div_total_of_lowerLeft_neg tauSeq hM hr hτ hjac hfix
      (lt_of_not_ge h0) htauT him
theorem sfModularCocycleRealTotal_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (tauSeq : ι → ℂ) {τ : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hr : ¬ IsIntegralIndex r)
    (hτ : Irrational τ) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (htauT : Tendsto tauSeq l (nhds (τ : ℂ))) (him : ∀ᶠ k in l, 0 < (tauSeq k).im) {L : ℂ}
    (hL : Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l (nhds L)) :
    sfModularCocycleRealTotal r M hM τ = L :=
  tendsto_nhds_unique
    (tendsto_sfPeriodProduct_div_total tauSeq hM hr hτ hjac hfix htauT him) hL
private theorem transported_fixed_point_data {r : Fin 2 → ℚ} {A A' : SL(2, ℤ)}
    {R : (Matrix (Fin 2) (Fin 2) ℤ)} (hR : R.det = 1 ∨ R.det = -1)
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * R =
      R * (A : (Matrix (Fin 2) (Fin 2) ℤ))) {β : ℝ} (hβ : Irrational β)
    (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    Irrational (flt R β) ∧ ¬ IsIntegralIndex (ratVecAction R r) ∧
      flt (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (flt R β) = flt R β ∧
      0 < fltDenominator (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (flt R β) := by
  have hdet : R.det ≠ 0 := by rcases hR with hR | hR <;> omega
  have hjR := fltDenominator_ne_zero_of_irrational_of_det hβ hdet
  refine ⟨Irrational.flt_of_det_ne_zero hβ hdet,
    (isIntegralIndex_ratVecAction_iff_of_det hR r).not.mpr hr,
    flt_of_mul_eq_of_flt_eq_self hconj hjR hjA.ne' hfix, ?_⟩
  rw [fltDenominator_of_mul_eq_of_flt_eq_self hconj hjR hjA.ne' hfix]
  exact hjA
private theorem tendsto_flt_ofReal_add_I_div (M : (Matrix (Fin 2) (Fin 2) ℤ)) {β : ℝ}
    (hM : fltDenominator M β ≠ 0) :
    Tendsto (fun k : ℕ => flt M ((β : ℂ) + I * (1 / ((k : ℂ) + 1)))) atTop
      (nhds ((flt M β : ℝ) : ℂ)) := by
  have hMC : fltDenominator M (β : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hM
  convert flt_tendsto M (tendsto_ofReal_add_I_div β) hMC using 1
  rw [← ofReal_flt]
private theorem fltDenominator_inv_flt_pos {R : SL(2, ℤ)} {β : ℝ}
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    0 < fltDenominator ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) := by
  have hprod := fltDenominator_inv_flt R β hjR.ne'
  have heq : fltDenominator
      ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) =
      1 / fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β :=
    (eq_div_iff hjR.ne').mpr hprod
  rw [heq]
  positivity
private theorem sfPeriodProduct_conj_quotient_identity {r : Fin 2 → ℚ} {A A' R : SL(2, ℤ)}
    (hconj : A' * R = R * A) (hr : ¬ IsIntegralIndex r) {τ : ℂ} (hτ : 0 < τ.im) :
    sfPeriodProduct (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
          (flt (A' : (Matrix (Fin 2) (Fin 2) ℤ))
            (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) /
        sfPeriodProduct (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
          (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      (qPochhammer (fracSymplecticFormRat r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
            fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ))
              (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
          (flt (R : (Matrix (Fin 2) (Fin 2) ℤ))
            (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) /
        sfPeriodProduct r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) /
      (qPochhammer (fracSymplecticFormRat r τ /
            fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct r τ) *
      (sfPeriodProduct r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
        sfPeriodProduct r τ) := by
  have hR := fltDenominator_ne_zero_of_im_ne_zero R hτ.ne'
  have hA := fltDenominator_ne_zero_of_im_ne_zero A hτ.ne'
  have hflt : flt (A' : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    rw [← flt_mul _ _ τ hR]
    rw [← Matrix.SpecialLinearGroup.coe_mul, hconj, Matrix.SpecialLinearGroup.coe_mul,
      flt_mul _ _ τ hA]
  have hpτ : sfPeriodProduct r τ ≠ 0 := by
    apply qPochhammer_ne_zero_of_not_isPeriodLatticePoint hτ
    simpa [flt, fltDenominator] using
      (not_isPeriodLatticePoint_fracSymplecticFormRat_div hr 1 hτ.ne'
        (by simp [fltDenominator]))
  have hpA : sfPeriodProduct r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
    apply qPochhammer_ne_zero_of_not_isPeriodLatticePoint (flt_im_pos A hτ)
    simpa [flt, fltDenominator] using
      (not_isPeriodLatticePoint_fracSymplecticFormRat_div hr 1
        (flt_im_pos A hτ).ne' (by simp [fltDenominator]))
  have hqR : qPochhammer (fracSymplecticFormRat r τ /
      fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 :=
    qPochhammer_ne_zero_of_not_isPeriodLatticePoint (flt_im_pos R hτ)
      (not_isPeriodLatticePoint_fracSymplecticFormRat_div hr _ hτ.ne' hR)
  rw [hflt, sfPeriodProduct_ratVecAction_flt R r (flt_im_pos A hτ),
    sfPeriodProduct_ratVecAction_flt R r hτ]
  field_simp
private theorem wordSigmaS_fracSymplecticFormRat_ne_zero {r : Fin 2 → ℚ} {β : ℝ}
    (hβ : Irrational β) (hr : ¬ IsIntegralIndex r) (R : SL(2, ℤ)) (h0 : 0 ≤ R 1 0)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    wordSigmaS (fracSymplecticFormRat r β) β R h0 ≠ 0 := by
  apply wordSigmaS_ne_zero hβ _ (sigmaSLatticeFree_fracSymplecticFormRat hβ hr) R h0 hjR
  intro b hb
  exact (sigmaSLatticeFree_fracSymplecticFormRat_div hβ hr _ hjR.ne') 0 b (by simpa using hb)
private theorem tendsto_sfPeriodProduct_conj_quotient {r : Fin 2 → ℚ} {A A' R : SL(2, ℤ)}
    (tauSeq : ℕ → ℂ) (hA : A ∈ gammaSubgroup r)
    (hconj : A' * R = R * A) {β : ℝ} (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) (h0R : 0 ≤ R 1 0)
    (htauT : Tendsto tauSeq atTop (nhds (β : ℂ))) (him : ∀ k, 0 < (tauSeq k).im) :
    Tendsto (fun k =>
      sfPeriodProduct (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
          (flt (A' : (Matrix (Fin 2) (Fin 2) ℤ))
            (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) /
        sfPeriodProduct (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
          (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) atTop
      (nhds (sfModularCocycleRealTotal r A hA β)) := by
  have hAC : fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (β : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjA.ne'
  have hAT : Tendsto (fun k => flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) atTop
      (nhds (β : ℂ)) := by
    convert flt_tendsto (A : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hAC using 1
    rw [← ofReal_flt, hfix]
  have himA : ∀ᶠ k in atTop, 0 < (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    Filter.Eventually.of_forall fun k => flt_im_pos A (him k)
  have hJ := tendsto_qPochhammer_div_wordSigmaS tauSeq hr hβ h0R hjR
    htauT (Filter.Eventually.of_forall him)
  have hJA := tendsto_qPochhammer_div_wordSigmaS
    (fun k => flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hr hβ h0R hjR hAT himA
  have hbase := tendsto_sfPeriodProduct_div_total tauSeq hA hr hβ hjA
    hfix htauT (Filter.Eventually.of_forall him)
  have hsigma := wordSigmaS_fracSymplecticFormRat_ne_zero hβ hr R h0R hjR
  have hlim := (hJA.div hJ hsigma).mul hbase
  have hlim' := hlim.congr' (Filter.Eventually.of_forall fun k =>
    (sfPeriodProduct_conj_quotient_identity hconj hr (him k)).symm)
  convert hlim' using 1
  rw [div_self hsigma, one_mul]
private theorem sfModularCocycleRealTotal_conj_of_det_one_aux {r : Fin 2 → ℚ} {A A' R : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r)
    (hA' : A' ∈
      gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r))
    (hconj : A' * R = R * A) {β : ℝ} (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) (h0R : 0 ≤ R 1 0) :
    sfModularCocycleRealTotal (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) A' hA'
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) =
      sfModularCocycleRealTotal r A hA β := by
  let tauSeq : ℕ → ℂ := fun k => (β : ℂ) + I * (1 / ((k : ℂ) + 1))
  have htauT := tendsto_ofReal_add_I_div β
  have him : ∀ k, 0 < (tauSeq k).im := im_ofReal_add_I_div_pos β
  have hquot := tendsto_sfPeriodProduct_conj_quotient tauSeq hA hconj hβ hr hfix hjA hjR
    h0R htauT him
  obtain ⟨hβR, hrR, hfixR, hjAR⟩ := transported_fixed_point_data (Or.inl R.2)
    (congrArg Subtype.val hconj) hβ hr hfix hjA
  apply sfModularCocycleRealTotal_eq_of_tendsto (l := atTop)
    (fun k => flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hA' hrR hβR
  · exact hjAR
  · exact hfixR
  · exact tendsto_flt_ofReal_add_I_div R hjR.ne'
  · exact Filter.Eventually.of_forall fun k => flt_im_pos R (him k)
  · exact hquot
theorem sfModularCocycleRealTotal_conj_of_det_one {r : Fin 2 → ℚ} {A A' R : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r)
    (hA' : A' ∈
      gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r))
    (hconj : A' * R = R * A) {β : ℝ} (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    sfModularCocycleRealTotal (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) A' hA'
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) =
      sfModularCocycleRealTotal r A hA β := by
  by_cases h0 : 0 ≤ R 1 0
  · exact sfModularCocycleRealTotal_conj_of_det_one_aux hA hA' hconj hβ hr hfix hjA hjR h0
  · obtain ⟨hβ', hr', hfix', hjA'⟩ := transported_fixed_point_data (Or.inl R.2)
      (congrArg Subtype.val hconj) hβ hr hfix hjA
    have hjR' := fltDenominator_inv_flt_pos hjR
    have hconj' : A * R⁻¹ = R⁻¹ * A' := by
      calc
        A * R⁻¹ = R⁻¹ * (R * A) * R⁻¹ := by simp
        _ = R⁻¹ * (A' * R) * R⁻¹ := by rw [hconj]
        _ = R⁻¹ * A' := by simp [mul_assoc]
    have hAback : A ∈ gammaSubgroup
        (ratVecAction ((R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
          (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)) := by
      rw [ratVecAction_inv_ratVecAction]
      exact hA
    have haux := sfModularCocycleRealTotal_conj_of_det_one_aux hA' hAback hconj' hβ' hr'
      hfix' hjA' hjR' (by rw [SL2Z.lowerLeft_inv]; omega)
    simpa only [ratVecAction_inv_ratVecAction, flt_inv_flt R β hjR.ne'] using haux.symm
private theorem coe_mul_mul_inv_mul (A R : SL(2, ℤ)) :
    ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) * R =
      R * (A : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_assoc, inv_mul_cancel, mul_one]
theorem mul_mul_inv_mem_gammaSubgroup_ratVecAction {r : Fin 2 → ℚ} {A : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r) (R : SL(2, ℤ)) :
    R * A * R⁻¹ ∈ gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
  mem_gammaSubgroup_ratVecAction_of_mul_eq hA (coe_mul_mul_inv_mul A R)
theorem flt_mul_mul_inv_of_flt_eq_self {A : SL(2, ℤ)} (R : SL(2, ℤ)) {β : ℝ}
    (hjR : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0)
    (hjA : fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β) :
    flt ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) = flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β :=
  flt_of_mul_eq_of_flt_eq_self (coe_mul_mul_inv_mul A R) hjR hjA hfix
theorem fltDenominator_mul_mul_inv_of_flt_eq_self {A : SL(2, ℤ)} (R : SL(2, ℤ)) {β : ℝ}
    (hjR : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0)
    (hjA : fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β) :
    fltDenominator ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) =
      fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β :=
  fltDenominator_of_mul_eq_of_flt_eq_self (coe_mul_mul_inv_mul A R) hjR hjA hfix
theorem sfModularCocycleRealTotal_mul_mul_inv {r : Fin 2 → ℚ} {A : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r) (R : SL(2, ℤ)) {β : ℝ}
    (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    sfModularCocycleRealTotal (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) (R * A * R⁻¹)
        (mul_mul_inv_mem_gammaSubgroup_ratVecAction hA R) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) =
      sfModularCocycleRealTotal r A hA β :=
  sfModularCocycleRealTotal_conj_of_det_one hA _ (by simp only [mul_assoc, inv_mul_cancel, mul_one])
    hβ hr hfix hjA hjR
private theorem reflected_vertical_approach (β : ℝ) :
    Tendsto (fun k : ℕ => -(starRingEnd ℂ
        ((β : ℂ) + I * (1 / ((k : ℂ) + 1))))) atTop (nhds ((-β : ℝ) : ℂ)) ∧
      ∀ᶠ k : ℕ in atTop,
        0 < (-(starRingEnd ℂ ((β : ℂ) + I * (1 / ((k : ℂ) + 1))))).im := by
  constructor
  · apply (tendsto_ofReal_add_I_div (-β)).congr'
    filter_upwards [] with k
    simp [Complex.ext_iff, Complex.normSq]
  · filter_upwards [] with k
    simpa [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq] using
      im_ofReal_add_I_div_pos (-β) k
private theorem tendsto_reflected_sfPeriodProduct_quotient {r : Fin 2 → ℚ} {A A' : SL(2, ℤ)}
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ))) (tauSeq : ℕ → ℂ)
    (him : ∀ k, 0 < (tauSeq k).im) {L : ℂ}
    (hbase : Tendsto (fun k =>
      sfPeriodProduct r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) atTop (nhds L)) :
    Tendsto (fun k =>
      sfPeriodProduct (ratVecAction reflectionMatrix r)
          (flt (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (-(starRingEnd ℂ (tauSeq k)))) /
        sfPeriodProduct (ratVecAction reflectionMatrix r) (-(starRingEnd ℂ (tauSeq k))))
      atTop (nhds (starRingEnd ℂ L)) := by
  apply ((Complex.continuous_conj.tendsto _).comp hbase).congr'
  filter_upwards [] with k
  change starRingEnd ℂ
      (sfPeriodProduct r (flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) = _
  rw [map_div₀]
  rw [flt_neg_conj_of_mul_reflectionMatrix_eq hconj (him k),
    ← conj_sfPeriodProduct r (flt_im_pos A (him k)),
    ← conj_sfPeriodProduct r (him k)]
theorem sfModularCocycleRealTotal_reflect {r : Fin 2 → ℚ} {A A' : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r)
    (hA' : A' ∈ gammaSubgroup (ratVecAction reflectionMatrix r))
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ)))
    {β : ℝ} (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    sfModularCocycleRealTotal (ratVecAction reflectionMatrix r) A' hA' (-β) =
      starRingEnd ℂ (sfModularCocycleRealTotal r A hA β) := by
  let tauSeq : ℕ → ℂ := fun k => (β : ℂ) + I * (1 / ((k : ℂ) + 1))
  let refSeq : ℕ → ℂ := fun k => -(starRingEnd ℂ (tauSeq k))
  have htauT := tendsto_ofReal_add_I_div β
  have him : ∀ k, 0 < (tauSeq k).im := im_ofReal_add_I_div_pos β
  obtain ⟨hrefT, hrefim⟩ := reflected_vertical_approach β
  have hbase := tendsto_sfPeriodProduct_div_total tauSeq hA hr hβ hjA
    hfix htauT (Filter.Eventually.of_forall him)
  have hlim := tendsto_reflected_sfPeriodProduct_quotient hconj tauSeq him hbase
  obtain ⟨hβ', hr', hfix', hjA'⟩ := transported_fixed_point_data
    (Or.inr det_reflectionMatrix) hconj hβ hr hfix hjA
  rw [flt_reflectionMatrix] at hβ' hfix' hjA'
  apply sfModularCocycleRealTotal_eq_of_tendsto (l := atTop) refSeq hA'
    hr' hβ' hjA' hfix'
  · simpa only [refSeq, tauSeq] using hrefT
  · simpa only [refSeq, tauSeq] using hrefim
  · simpa only [refSeq] using hlim
private def rightReflectionFactor (R : (Matrix (Fin 2) (Fin 2) ℤ)) (hR : R.det = -1) :
    SL(2, ℤ) := by
  refine ⟨R * reflectionMatrix, ?_⟩
  rw [Matrix.det_mul, hR, det_reflectionMatrix]
  norm_num
private def reflectionConjugate (A : SL(2, ℤ)) : SL(2, ℤ) := by
  refine ⟨reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, det_reflectionMatrix, A.2]
  norm_num
private theorem reflectionConjugate_mul_reflectionMatrix (A : SL(2, ℤ)) :
    (reflectionConjugate A : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  simp [reflectionConjugate, mul_assoc, reflectionMatrix_mul_self]
private theorem ratVecAction_rightReflectionFactor (R : (Matrix (Fin 2) (Fin 2) ℤ))
    (hR : R.det = -1) (r : Fin 2 → ℚ) :
    ratVecAction (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ))
        (ratVecAction reflectionMatrix r) = ratVecAction R r := by
  change ratVecAction (R * reflectionMatrix) (ratVecAction reflectionMatrix r) = _
  rw [← ratVecAction_mul, mul_assoc, reflectionMatrix_mul_self, mul_one]
private theorem mul_rightReflectionFactor_eq {A A' : SL(2, ℤ)}
    {R : (Matrix (Fin 2) (Fin 2) ℤ)} (hR : R.det = -1)
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * R =
      R * (A : (Matrix (Fin 2) (Fin 2) ℤ))) :
    A' * rightReflectionFactor R hR = rightReflectionFactor R hR * reflectionConjugate A := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * (R * reflectionMatrix) = _
  calc
    (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * (R * reflectionMatrix) =
        ((A' : (Matrix (Fin 2) (Fin 2) ℤ)) * R) * reflectionMatrix := by rw [mul_assoc]
    _ = (R * (A : (Matrix (Fin 2) (Fin 2) ℤ))) * reflectionMatrix := by rw [hconj]
    _ = R * ((A : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix) := by rw [mul_assoc]
    _ = R * ((reflectionMatrix * reflectionMatrix) *
        ((A : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix)) := by
      rw [reflectionMatrix_mul_self, one_mul]
    _ = (R * reflectionMatrix) *
        (reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix) := by
      simp only [mul_assoc]
private theorem flt_rightReflectionFactor_neg (R : (Matrix (Fin 2) (Fin 2) ℤ))
    (hR : R.det = -1) (β : ℝ) :
    flt (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ)) (-β) =
      flt R β := by
  change flt (R * reflectionMatrix) (-β) = flt R β
  rw [flt_mul R reflectionMatrix (-β)
    (by rw [fltDenominator_reflectionMatrix]; exact one_ne_zero),
    flt_reflectionMatrix, neg_neg]
private theorem fltDenominator_rightReflectionFactor_neg_pos
    (R : (Matrix (Fin 2) (Fin 2) ℤ)) (hR : R.det = -1) {β : ℝ}
    (hjR : 0 < fltDenominator R β) :
    0 < fltDenominator (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ)) (-β) := by
  change 0 < fltDenominator (R * reflectionMatrix) (-β)
  rw [fltDenominator_mul R reflectionMatrix (-β)
    (by rw [fltDenominator_reflectionMatrix]; exact one_ne_zero),
    flt_reflectionMatrix, fltDenominator_reflectionMatrix, mul_one, neg_neg]
  exact hjR
private theorem sfModularCocycleRealTotal_rightReflectionFactor {r : Fin 2 → ℚ}
    {A' A0 : SL(2, ℤ)} {R : (Matrix (Fin 2) (Fin 2) ℤ)} (hR : R.det = -1)
    (hA' : A' ∈ gammaSubgroup (ratVecAction R r))
    (hA'Rp : A' ∈ gammaSubgroup
      (ratVecAction (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ))
        (ratVecAction reflectionMatrix r)))
    (hA0 : A0 ∈
      gammaSubgroup (ratVecAction reflectionMatrix r)) {β : ℝ}
    (hdetone : sfModularCocycleRealTotal
      (ratVecAction (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ))
        (ratVecAction reflectionMatrix r)) A' hA'Rp
          (flt (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ)) (-β)) =
      sfModularCocycleRealTotal (ratVecAction reflectionMatrix r) A0 hA0 (-β)) :
    sfModularCocycleRealTotal (ratVecAction R r) A' hA' (flt R β) =
      sfModularCocycleRealTotal (ratVecAction reflectionMatrix r) A0 hA0 (-β) := by
  have hact := ratVecAction_rightReflectionFactor R hR r
  have hflt := flt_rightReflectionFactor_neg R hR β
  calc
    sfModularCocycleRealTotal (ratVecAction R r) A' hA' (flt R β) =
        sfModularCocycleRealTotal
          (ratVecAction (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ))
            (ratVecAction reflectionMatrix r)) A' hA'Rp (flt R β) :=
      sfModularCocycleRealTotal_congr_index hact.symm hA' hA'Rp _
    _ = sfModularCocycleRealTotal
          (ratVecAction (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ))
            (ratVecAction reflectionMatrix r)) A' hA'Rp
            (flt (rightReflectionFactor R hR : (Matrix (Fin 2) (Fin 2) ℤ)) (-β)) := by
      rw [hflt]
    _ = sfModularCocycleRealTotal (ratVecAction reflectionMatrix r) A0 hA0 (-β) := hdetone
theorem sfModularCocycleRealTotal_conj_of_det_neg_one {r : Fin 2 → ℚ} {A A' : SL(2, ℤ)}
    {R : (Matrix (Fin 2) (Fin 2) ℤ)} (hR : R.det = -1)
    (hA : A ∈ gammaSubgroup r)
    (hA' : A' ∈ gammaSubgroup (ratVecAction R r))
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * R = R * (A : (Matrix (Fin 2) (Fin 2) ℤ)))
    {β : ℝ} (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjR : 0 < fltDenominator R β) :
    sfModularCocycleRealTotal (ratVecAction R r) A' hA' (flt R β) =
      starRingEnd ℂ (sfModularCocycleRealTotal r A hA β) := by
  let Rp := rightReflectionFactor R hR
  let A0 := reflectionConjugate A
  have hconj0 : (A0 : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ)) :=
    reflectionConjugate_mul_reflectionMatrix A
  have hA0 : A0 ∈
      gammaSubgroup (ratVecAction reflectionMatrix r) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hA hconj0
  have href := sfModularCocycleRealTotal_reflect hA hA0 hconj0 hβ hr hfix hjA
  have hact : ratVecAction (Rp : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction reflectionMatrix r) =
        ratVecAction R r :=
    ratVecAction_rightReflectionFactor R hR r
  have hA'Rp : A' ∈ gammaSubgroup
      (ratVecAction (Rp : (Matrix (Fin 2) (Fin 2) ℤ))
        (ratVecAction reflectionMatrix r)) := by simpa only [hact] using hA'
  have hconjRp : A' * Rp = Rp * A0 := mul_rightReflectionFactor_eq hR hconj
  obtain ⟨hβ0, hr0, hfix0, hjA0⟩ := transported_fixed_point_data
    (Or.inr det_reflectionMatrix) hconj0 hβ hr hfix hjA
  rw [flt_reflectionMatrix] at hβ0 hfix0 hjA0
  have hjRp := fltDenominator_rightReflectionFactor_neg_pos R hR hjR
  have hdetone := sfModularCocycleRealTotal_conj_of_det_one hA0 hA'Rp hconjRp
    hβ0 hr0 hfix0 hjA0 hjRp
  calc
    sfModularCocycleRealTotal (ratVecAction R r) A' hA' (flt R β) =
        sfModularCocycleRealTotal (ratVecAction reflectionMatrix r) A0 hA0 (-β) :=
      sfModularCocycleRealTotal_rightReflectionFactor hR hA' hA'Rp hA0 hdetone
    _ = starRingEnd ℂ (sfModularCocycleRealTotal r A hA β) := href
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped MatrixGroups
namespace SIC
theorem tendsto_flt_ofReal_add_I_div_of_flt_eq_self (B : (Matrix (Fin 2) (Fin 2) ℤ)) {β : ℝ}
    (hjB : fltDenominator B β ≠ 0) (hfix : flt B β = β) :
    Tendsto (fun k : ℕ => flt B ((β : ℂ) + I * (1 / ((k : ℂ) + 1)))) atTop (nhds (β : ℂ)) := by
  have hjB' : fltDenominator B (β : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjB
  have h := flt_tendsto B (tendsto_ofReal_add_I_div β) hjB'
  have hfix' : flt B (β : ℂ) = (β : ℂ) := by
    rw [← ofReal_flt, hfix]
  rwa [hfix'] at h
theorem sfModularCocycleRealTotal_mul_of_flt_eq_self {r : Fin 2 → ℚ} {A B : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r)
    (hB : B ∈ gammaSubgroup r) {β : ℝ} (hβ : Irrational β)
    (hr : ¬ IsIntegralIndex r)
    (hfixA : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hfixB : flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hjB : 0 < fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    sfModularCocycleRealTotal r (A * B)
        (mul_mem_gammaSubgroup hA hB) β =
      sfModularCocycleRealTotal r A hA β * sfModularCocycleRealTotal r B hB β := by
  let tauSeq : ℕ → ℂ := fun k => (β : ℂ) + I * (1 / ((k : ℂ) + 1))
  have htau : Tendsto tauSeq atTop (nhds (β : ℂ)) := tendsto_ofReal_add_I_div β
  have him : ∀ᶠ k in atTop, 0 < (tauSeq k).im :=
    Filter.Eventually.of_forall (im_ofReal_add_I_div_pos β)
  have hBtend := tendsto_flt_ofReal_add_I_div_of_flt_eq_self
    (B : (Matrix (Fin 2) (Fin 2) ℤ)) hjB.ne' hfixB
  have hBim : ∀ᶠ k in atTop, 0 < (flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im :=
    him.mono fun _ hk => flt_im_pos B hk
  have hABfix : flt ((A * B : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β = β := by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      flt_mul _ _ β hjB.ne', hfixB, hfixA]
  have hABden : 0 < fltDenominator
      ((A * B : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
    rw [Matrix.SpecialLinearGroup.coe_mul, fltDenominator_mul _ _ β hjB.ne', hfixB]
    exact mul_pos hjA hjB
  have hleft := tendsto_sfPeriodProduct_div_total
    tauSeq (mul_mem_gammaSubgroup hA hB) hr hβ hABden hABfix htau him
  have hright := (tendsto_sfPeriodProduct_div_total
    (fun k => flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hA hr hβ hjA hfixA
      hBtend hBim).mul
    (tendsto_sfPeriodProduct_div_total
      tauSeq hB hr hβ hjB hfixB htau him)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [him] with k hk
  have hdenB := fltDenominator_ne_zero_of_im_ne_zero B hk.ne'
  have himB := flt_im_pos B hk
  rw [Matrix.SpecialLinearGroup.coe_mul, flt_mul _ _ _ hdenB,
    div_mul_div_cancel₀ (sfPeriodProduct_ne_zero hr himB)]
theorem one_mem_gammaSubgroup (r : Fin 2 → ℚ) :
    (1 : SL(2, ℤ)) ∈ gammaSubgroup r := by
  apply mem_gammaSubgroup_of_isIntegralIndex
  change IsIntegralIndex (ratVecAction (1 : (Matrix (Fin 2) (Fin 2) ℤ)) r - r)
  rw [ratVecAction_one, sub_self]
  exact fun _ => ⟨0, rfl⟩
theorem sfModularCocycleRealTotal_one (r : Fin 2 → ℚ) {β : ℝ} :
    sfModularCocycleRealTotal r 1 (one_mem_gammaSubgroup r) β = 1 := by
  rw [sfModularCocycleRealTotal_of_nonneg _ (by simp), sfModularCocycleReal_one]
theorem sfModularCocycleRealTotal_inv_of_irrational {r : Fin 2 → ℚ}
    {A : SL(2, ℤ)} (hA : A ∈ gammaSubgroup r) {β : ℝ}
    (hβ : Irrational β) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β) :
    sfModularCocycleRealTotal r A⁻¹ (inv_mem_gammaSubgroup hA) β =
      (sfModularCocycleRealTotal r A hA β)⁻¹ := by
  have hfixInv := flt_inv_of_flt_eq_self hjA.ne' hfix
  have hdenInv := fltDenominator_inv_mul_self_of_flt_eq_self hjA.ne' hfix
  have hdenInvEq : fltDenominator
      ((A⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β =
      (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β)⁻¹ :=
    eq_inv_of_mul_eq_one_left hdenInv
  have hjInv : 0 < fltDenominator
      ((A⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
    rw [hdenInvEq]
    exact inv_pos.mpr hjA
  have hmul := sfModularCocycleRealTotal_mul_of_flt_eq_self
    (inv_mem_gammaSubgroup hA) hA hβ hr hfixInv hfix hjInv hjA
  have hproduct : sfModularCocycleRealTotal r A⁻¹ (inv_mem_gammaSubgroup hA) β *
      sfModularCocycleRealTotal r A hA β = 1 := by
    calc
      _ = sfModularCocycleRealTotal r (A⁻¹ * A)
          (mul_mem_gammaSubgroup (inv_mem_gammaSubgroup hA) hA) β := hmul.symm
      _ = sfModularCocycleRealTotal r 1 (one_mem_gammaSubgroup r) β :=
        sfModularCocycleRealTotal_congr (inv_mul_cancel A) _ _ β
      _ = 1 := sfModularCocycleRealTotal_one r
  exact eq_inv_of_mul_eq_one_left hproduct
theorem sfModularCocycleRealTotal_pow_of_flt_eq_self {r : Fin 2 → ℚ} {A : SL(2, ℤ)}
    (hA : A ∈ gammaSubgroup r) {β : ℝ} (hβ : Irrational β)
    (hr : ¬ IsIntegralIndex r) (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β) (n : ℕ) :
    sfModularCocycleRealTotal r (A ^ n) (pow_mem_gammaSubgroup hA n) β =
      sfModularCocycleRealTotal r A hA β ^ n := by
  induction n with
  | zero =>
      simpa only [pow_zero] using sfModularCocycleRealTotal_one r
  | succ n ih =>
      have hfixPow := flt_pow_of_flt_eq_self hjA.ne' hfix n
      have hjPow : 0 < fltDenominator
          ((A ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
        rw [fltDenominator_pow_of_flt_eq_self hjA.ne' hfix]
        exact pow_pos hjA n
      have hmul := sfModularCocycleRealTotal_mul_of_flt_eq_self
        (pow_mem_gammaSubgroup hA n) hA hβ hr hfixPow hfix hjPow hjA
      calc
        sfModularCocycleRealTotal r (A ^ n.succ) (pow_mem_gammaSubgroup hA n.succ) β =
            sfModularCocycleRealTotal r (A ^ n * A)
              (mul_mem_gammaSubgroup (pow_mem_gammaSubgroup hA n) hA) β :=
          sfModularCocycleRealTotal_congr (pow_succ A n) _ _ β
        _ = sfModularCocycleRealTotal r (A ^ n) (pow_mem_gammaSubgroup hA n) β *
              sfModularCocycleRealTotal r A hA β := hmul
        _ = sfModularCocycleRealTotal r A hA β ^ n *
              sfModularCocycleRealTotal r A hA β := by rw [ih]
        _ = sfModularCocycleRealTotal r A hA β ^ n.succ := (pow_succ _ n).symm
theorem eq_one_of_lowerLeft_eq_zero_of_flt_eq_self {M : SL(2, ℤ)} {β : ℝ}
    (h0 : M 1 0 = 0) (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hj : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β) : M = 1 := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at h
    exact h
  rw [fltDenominator, h0] at hj
  norm_num at hj
  obtain ⟨_, h11⟩ | ⟨_, h11⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hdet
  · apply eq_one_of_row_one_eq_zero_one_of_flt_eq_self _ hfix
    funext i
    fin_cases i <;> simp_all
  · rw [h11] at hj
    norm_num at hj
theorem sfModularCocycleRealTotal_congr_of_flt_eq_self {r r' : Fin 2 → ℚ}
    {M : SL(2, ℤ)} (hM : M ∈ gammaSubgroup r)
    (hM' : M ∈ gammaSubgroup r') {β : ℝ} (hβ : Irrational β)
    (hr : ¬ IsIntegralIndex r) (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) β = β)
    (hj : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β)
    (hdiff : IsIntegralIndex (r' - r)) :
    sfModularCocycleRealTotal r' M hM' β = sfModularCocycleRealTotal r M hM β := by
  by_cases h0 : M 1 0 = 0
  · have hMone := eq_one_of_lowerLeft_eq_zero_of_flt_eq_self h0 hfix hj
    subst M
    calc
      sfModularCocycleRealTotal r' 1 hM' β = 1 :=
        sfModularCocycleRealTotal_one r'
      _ = sfModularCocycleRealTotal r 1 hM β :=
        (sfModularCocycleRealTotal_one r).symm
  · have hdenInv := fltDenominator_inv_mul_self_of_flt_eq_self hj.ne' hfix
    have hdenInvEq : fltDenominator
        ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β =
        (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β)⁻¹ :=
      eq_inv_of_mul_eq_one_left hdenInv
    have hjInv : 0 < fltDenominator
        ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
      rw [hdenInvEq]
      exact inv_pos.mpr hj
    exact sfModularCocycleRealTotal_congr_of_sub_intVec r r' M hM hM' hβ hr
      ((mem_sfDomain_ofReal_iff M β).mpr hj)
      ((mem_sfDomain_ofReal_iff M⁻¹ β).mpr hjInv) hfix h0 hdiff
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
open scoped Classical in
def finiteDilogValue (A : SL(2, ℤ)) (τ : ℝ) (r : Fin 2 → ℚ) : ℂ :=
  if IsIntegralIndex r then ((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ)
  else etaMultiplier A / sfModularCocycleReal' r A τ
open scoped Classical in
def finiteDilogValueMinus (A : SL(2, ℤ)) (τ : ℝ) (r : Fin 2 → ℚ) : ℂ :=
  if IsIntegralIndex r then (((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ : ℝ) : ℂ)
  else etaMultiplier A / sfModularCocycleReal' r A τ
variable {A : SL(2, ℤ)} {τ : ℝ}
theorem finiteDilogValue_of_isIntegralIndex (A : SL(2, ℤ)) (τ : ℝ) {r : Fin 2 → ℚ}
    (hr : IsIntegralIndex r) :
    finiteDilogValue A τ r = ((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  simp only [finiteDilogValue, hr, ite_true]
theorem finiteDilogValue_of_not_isIntegralIndex (A : SL(2, ℤ)) (τ : ℝ) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) :
    finiteDilogValue A τ r = etaMultiplier A / sfModularCocycleReal' r A τ := by
  simp only [finiteDilogValue, hr, ite_false]
theorem finiteDilogValueMinus_of_isIntegralIndex (A : SL(2, ℤ)) (τ : ℝ) {r : Fin 2 → ℚ}
    (hr : IsIntegralIndex r) :
    finiteDilogValueMinus A τ r =
      (((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ : ℝ) : ℂ) := by
  simp only [finiteDilogValueMinus, hr, ite_true]
theorem finiteDilogValueMinus_of_not_isIntegralIndex (A : SL(2, ℤ)) (τ : ℝ) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) :
    finiteDilogValueMinus A τ r = finiteDilogValue A τ r := by
  simp only [finiteDilogValueMinus, finiteDilogValue, hr, ite_false]
theorem finiteDilogValue_ne_zero (h : IsAttractiveFixedPoint A τ) {r : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) : finiteDilogValue A τ r ≠ 0 := by
  by_cases hR : IsIntegralIndex r
  · rw [finiteDilogValue_of_isIntegralIndex A τ hR]
    exact_mod_cast Real.sqrt_ne_zero'.mpr h.fltDenominator_pos
  · rw [finiteDilogValue_of_not_isIntegralIndex A τ hR,
      sfModularCocycleReal'_of_mem hr]
    exact div_ne_zero (etaMultiplier_ne_zero _) <|
      sfModularCocycleRealTotal_ne_zero_of_flt_eq_self hr
        h.irrational hR h.fltDenominator_pos h.flt_eq
theorem finiteDilogValueMinus_ne_zero (h : IsAttractiveFixedPoint A τ) {r : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) : finiteDilogValueMinus A τ r ≠ 0 := by
  by_cases hR : IsIntegralIndex r
  · rw [finiteDilogValueMinus_of_isIntegralIndex A τ hR]
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr h.fltDenominator_pos)
  · rw [finiteDilogValueMinus_of_not_isIntegralIndex A τ hR]
    exact finiteDilogValue_ne_zero h hr
private theorem finiteDilogValue_congr_of_fixed {A : SL(2, ℤ)} {τ : ℝ}
    (hirr : Irrational τ) (hfixed : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hden : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) {r r' : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) (hdiff : IsIntegralIndex (r' - r)) :
    finiteDilogValue A τ r' = finiteDilogValue A τ r := by
  have hiff := isIntegralIndex_iff_of_isIntegralIndex_sub hdiff
  by_cases hR : IsIntegralIndex r
  · rw [finiteDilogValue_of_isIntegralIndex A τ hR,
      finiteDilogValue_of_isIntegralIndex A τ (hiff.mpr hR)]
  · have hR' : ¬ IsIntegralIndex r' := fun hh => hR (hiff.mp hh)
    have hr' : A ∈ gammaSubgroup r' := by
      rw [gammaSubgroup_eq_of_isIntegralIndex_sub hdiff]
      exact hr
    rw [finiteDilogValue_of_not_isIntegralIndex A τ hR,
      finiteDilogValue_of_not_isIntegralIndex A τ hR',
      sfModularCocycleReal'_of_mem hr,
      sfModularCocycleReal'_of_mem hr']
    congr 1
    exact sfModularCocycleRealTotal_congr_of_flt_eq_self
      hr hr' hirr hR hfixed hden hdiff
private theorem finiteDilogValueMinus_congr_of_fixed {A : SL(2, ℤ)} {τ : ℝ}
    (hirr : Irrational τ) (hfixed : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hden : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) {r r' : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) (hdiff : IsIntegralIndex (r' - r)) :
    finiteDilogValueMinus A τ r' = finiteDilogValueMinus A τ r := by
  have hiff := isIntegralIndex_iff_of_isIntegralIndex_sub hdiff
  by_cases hR : IsIntegralIndex r
  · rw [finiteDilogValueMinus_of_isIntegralIndex A τ hR,
      finiteDilogValueMinus_of_isIntegralIndex A τ (hiff.mpr hR)]
  · have hR' : ¬ IsIntegralIndex r' := fun hh => hR (hiff.mp hh)
    rw [finiteDilogValueMinus_of_not_isIntegralIndex A τ hR,
      finiteDilogValueMinus_of_not_isIntegralIndex A τ hR']
    exact finiteDilogValue_congr_of_fixed hirr hfixed hden hr hdiff
theorem finiteDilogValue_congr (h : IsAttractiveFixedPoint A τ) {r r' : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) (hdiff : IsIntegralIndex (r' - r)) :
    finiteDilogValue A τ r' = finiteDilogValue A τ r :=
  finiteDilogValue_congr_of_fixed h.irrational h.flt_eq h.fltDenominator_pos hr hdiff
theorem finiteDilogValueMinus_congr (h : IsAttractiveFixedPoint A τ) {r r' : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) (hdiff : IsIntegralIndex (r' - r)) :
    finiteDilogValueMinus A τ r' = finiteDilogValueMinus A τ r :=
  finiteDilogValueMinus_congr_of_fixed h.irrational h.flt_eq h.fltDenominator_pos hr hdiff
private lemma finiteDilogValue_reflection_nonintegral (h : IsAttractiveFixedPoint A τ)
    {r : Fin 2 → ℚ} (hr : A ∈ gammaSubgroup r) (hR : ¬ IsIntegralIndex r) :
    finiteDilogValue A τ r * finiteDilogValueMinus A τ (-r) =
      (thetaCharacter r (A : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ := by
  have hn : ¬ IsIntegralIndex (-r) :=
    fun hh => hR ((isIntegralIndex_neg_iff r).mp hh)
  have hrn := neg_mem_gammaSubgroup hr
  have hprod := sfModularCocycleRealTotal_mul_neg_eq_character
    h.irrational hR hr h.lowerLeft_nonneg h.fltDenominator_pos h.flt_eq
  rw [finiteDilogValue_of_not_isIntegralIndex A τ hR,
    finiteDilogValueMinus_of_not_isIntegralIndex A τ hn,
    finiteDilogValue_of_not_isIntegralIndex A τ hn,
    sfModularCocycleReal'_of_mem hr,
    sfModularCocycleReal'_of_mem hrn,
    div_mul_div_comm, ← pow_two, etaMultiplier_sq_of_trace_pos h.trace_pos, hprod]
  field_simp [etaMultiplierSq_ne_zero A, thetaCharacter_ne_zero r (A : (Matrix (Fin 2) (Fin 2) ℤ))]
theorem finiteDilogValue_mul_valueMinus_neg (h : IsAttractiveFixedPoint A τ) {r : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) :
    finiteDilogValue A τ r * finiteDilogValueMinus A τ (-r) =
      (thetaCharacter r (A : (Matrix (Fin 2) (Fin 2) ℤ)))⁻¹ := by
  by_cases hR : IsIntegralIndex r
  · have hn : IsIntegralIndex (-r) := (isIntegralIndex_neg_iff r).mpr hR
    rw [finiteDilogValue_of_isIntegralIndex A τ hR,
      finiteDilogValueMinus_of_isIntegralIndex A τ hn,
      thetaCharacter_of_isIntegralIndex A hR, inv_one]
    have hj : Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr h.fltDenominator_pos
    exact_mod_cast mul_inv_cancel₀ hj
  · exact finiteDilogValue_reflection_nonintegral h hr hR
theorem finiteDilogValue_mul_mul_inv (h : IsAttractiveFixedPoint A τ) {r : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) (R : SL(2, ℤ))
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    finiteDilogValue (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) =
      finiteDilogValue A τ r := by
  have hmem := mul_mul_inv_mem_gammaSubgroup_ratVecAction hr R
  by_cases hint : IsIntegralIndex r
  · have hint' := (isIntegralIndex_ratVecAction_iff R).mpr hint
    rw [finiteDilogValue_of_isIntegralIndex _ _ hint',
      finiteDilogValue_of_isIntegralIndex _ _ hint,
      fltDenominator_mul_mul_inv_of_flt_eq_self R hjR.ne'
        h.fltDenominator_pos.ne' h.flt_eq]
  · have hint' : ¬ IsIntegralIndex (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
      (isIntegralIndex_ratVecAction_iff R).not.mpr hint
    rw [finiteDilogValue_of_not_isIntegralIndex _ _ hint',
      finiteDilogValue_of_not_isIntegralIndex _ _ hint,
      sfModularCocycleReal'_of_mem hmem, sfModularCocycleReal'_of_mem hr,
      etaMultiplier_conj,
      sfModularCocycleRealTotal_mul_mul_inv hr R h.irrational hint h.flt_eq
        h.fltDenominator_pos hjR]
theorem finiteDilogValueMinus_mul_mul_inv (h : IsAttractiveFixedPoint A τ)
    {r : Fin 2 → ℚ} (hr : A ∈ gammaSubgroup r) (R : SL(2, ℤ))
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    finiteDilogValueMinus (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) =
      finiteDilogValueMinus A τ r := by
  by_cases hint : IsIntegralIndex r
  · have hint' := (isIntegralIndex_ratVecAction_iff R).mpr hint
    rw [finiteDilogValueMinus_of_isIntegralIndex _ _ hint',
      finiteDilogValueMinus_of_isIntegralIndex _ _ hint,
      fltDenominator_mul_mul_inv_of_flt_eq_self R hjR.ne'
        h.fltDenominator_pos.ne' h.flt_eq]
  · have hint' : ¬ IsIntegralIndex (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
      (isIntegralIndex_ratVecAction_iff R).not.mpr hint
    rw [finiteDilogValueMinus_of_not_isIntegralIndex _ _ hint',
      finiteDilogValueMinus_of_not_isIntegralIndex _ _ hint]
    exact finiteDilogValue_mul_mul_inv h hr R hjR
theorem finiteDilogValueMinus_ratVecAction (h : IsAttractiveFixedPoint A τ) {r : Fin 2 → ℚ}
    (hr : A ∈ gammaSubgroup r) {R : SL(2, ℤ)} (hcomm : R * A * R⁻¹ = A)
    (hR : flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    finiteDilogValueMinus A τ (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) =
      finiteDilogValueMinus A τ r := by
  simpa only [hcomm, hR] using finiteDilogValueMinus_mul_mul_inv h hr R hjR
def finiteDilogE (A : SL(2, ℤ)) (τ : ℝ) (x : Fin 2 → ZMod (finiteDilogOrder A)) : ℂ :=
  finiteDilogValue A τ (zmodCharacteristic (finiteDilogOrder A) x)
def finiteDilogEMinus (A : SL(2, ℤ)) (τ : ℝ) (x : Fin 2 → ZMod (finiteDilogOrder A)) : ℂ :=
  finiteDilogValueMinus A τ (zmodCharacteristic (finiteDilogOrder A) x)
theorem finiteDilogEMinus_ratVecAction (h : IsAttractiveFixedPoint A τ) (R : SL(2, ℤ))
    (hcomm : R * A * R⁻¹ = A) (hR : flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hjR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (x : finiteDilogGroup A) :
    finiteDilogEMinus A τ (residueMulVec R (finiteDilogOrder A) x) =
      finiteDilogEMinus A τ x := by
  let _ : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  have hr := (mem_finiteDilogGroup_iff h x).mp x.property
  have hrR : A ∈ gammaSubgroup
      (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) (zmodCharacteristic (finiteDilogOrder A) x)) := by
    simpa only [hcomm] using mul_mul_inv_mem_gammaSubgroup_ratVecAction hr R
  exact (finiteDilogValueMinus_congr h hrR
    (isIntegralIndex_residueMulVec_sub R (finiteDilogOrder A) x)).trans
      (finiteDilogValueMinus_ratVecAction h hr hcomm hR hjR)
private theorem conj_fixed_point_data (h : IsAttractiveFixedPoint A τ) (R : SL(2, ℤ))
    (hR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    flt ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
        flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∧
      0 < fltDenominator ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  have hconj : ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) * (R : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (R : (Matrix (Fin 2) (Fin 2) ℤ)) * (A : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    exact congrArg (fun M : SL(2, ℤ) => (M : (Matrix (Fin 2) (Fin 2) ℤ)))
      (show R * A * R⁻¹ * R = R * A by simp [mul_assoc])
  refine ⟨flt_of_mul_eq_of_flt_eq_self hconj hR.ne' h.fltDenominator_pos.ne' h.flt_eq, ?_⟩
  rw [fltDenominator_of_mul_eq_of_flt_eq_self hconj hR.ne'
    h.fltDenominator_pos.ne' h.flt_eq]
  exact h.fltDenominator_pos
theorem finiteDilogE_conj (h : IsAttractiveFixedPoint A τ) (R : SL(2, ℤ))
    (hR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (x : finiteDilogGroup A) :
    finiteDilogE (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (finiteDilogGroup_conjAddEquiv A R x) = finiteDilogE A τ x := by
  let _ : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  let B := R * A * R⁻¹
  obtain ⟨hfix, hden⟩ := conj_fixed_point_data h R hR
  have hr : A ∈ gammaSubgroup (zmodCharacteristic (finiteDilogOrder A) x) :=
    (mem_finiteDilogGroup_iff h x).mp x.property
  change finiteDilogValue B (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (zmodCharacteristic (finiteDilogOrder B)
      (finiteDilogGroup_conjAddEquiv A R x : Fin 2 → ZMod (finiteDilogOrder B))) =
      finiteDilogValue A τ (zmodCharacteristic (finiteDilogOrder A) x)
  rw [zmodCharacteristic_conjAddEquiv]
  exact (finiteDilogValue_congr_of_fixed (Irrational.flt h.irrational R)
    hfix hden (mul_mul_inv_mem_gammaSubgroup_ratVecAction hr R)
    (isIntegralIndex_residueMulVec_sub R (finiteDilogOrder A) x)).trans
      (finiteDilogValue_mul_mul_inv h hr R hR)
theorem finiteDilogEMinus_conj (h : IsAttractiveFixedPoint A τ) (R : SL(2, ℤ))
    (hR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (x : finiteDilogGroup A) :
    finiteDilogEMinus (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (finiteDilogGroup_conjAddEquiv A R x) = finiteDilogEMinus A τ x := by
  let _ : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  let B := R * A * R⁻¹
  obtain ⟨hfix, hden⟩ := conj_fixed_point_data h R hR
  have hr : A ∈ gammaSubgroup (zmodCharacteristic (finiteDilogOrder A) x) :=
    (mem_finiteDilogGroup_iff h x).mp x.property
  change finiteDilogValueMinus B (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (zmodCharacteristic (finiteDilogOrder B)
      (finiteDilogGroup_conjAddEquiv A R x : Fin 2 → ZMod (finiteDilogOrder B))) =
      finiteDilogValueMinus A τ (zmodCharacteristic (finiteDilogOrder A) x)
  rw [zmodCharacteristic_conjAddEquiv]
  exact (finiteDilogValueMinus_congr_of_fixed (Irrational.flt h.irrational R)
    hfix hden (mul_mul_inv_mem_gammaSubgroup_ratVecAction hr R)
    (isIntegralIndex_residueMulVec_sub R (finiteDilogOrder A) x)).trans
      (finiteDilogValueMinus_mul_mul_inv h hr R hR)
theorem finiteDilogE_zero (A : SL(2, ℤ)) (τ : ℝ) :
    finiteDilogE A τ 0 = ((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  rw [finiteDilogE, zmodCharacteristic_zero]
  exact finiteDilogValue_of_isIntegralIndex A τ (fun i => ⟨0, by simp⟩)
theorem finiteDilogEMinus_zero (A : SL(2, ℤ)) (τ : ℝ) :
    finiteDilogEMinus A τ 0 = (((Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ : ℝ) : ℂ) := by
  rw [finiteDilogEMinus, zmodCharacteristic_zero]
  exact finiteDilogValueMinus_of_isIntegralIndex A τ (fun i => ⟨0, by simp⟩)
theorem finiteDilogEMinus_of_ne_zero (h : IsAttractiveFixedPoint A τ)
    {x : Fin 2 → ZMod (finiteDilogOrder A)} (hx : x ≠ 0) :
    finiteDilogEMinus A τ x = finiteDilogE A τ x := by
  let _ : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  exact finiteDilogValueMinus_of_not_isIntegralIndex A τ
    (fun hint => hx ((isIntegralIndex_zmodCharacteristic_iff _ x).mp hint))
theorem finiteDilogE_ne_zero (h : IsAttractiveFixedPoint A τ)
    {x : Fin 2 → ZMod (finiteDilogOrder A)} (hx : x ∈ finiteDilogGroup A) :
    finiteDilogE A τ x ≠ 0 := by
  exact finiteDilogValue_ne_zero h ((mem_finiteDilogGroup_iff h x).mp hx)
theorem finiteDilogEMinus_ne_zero (h : IsAttractiveFixedPoint A τ)
    {x : Fin 2 → ZMod (finiteDilogOrder A)} (hx : x ∈ finiteDilogGroup A) :
    finiteDilogEMinus A τ x ≠ 0 := by
  exact finiteDilogValueMinus_ne_zero h ((mem_finiteDilogGroup_iff h x).mp hx)
theorem finiteDilogE_mul_EMinus_neg (h : IsAttractiveFixedPoint A τ)
    {x : Fin 2 → ZMod (finiteDilogOrder A)} (hx : x ∈ finiteDilogGroup A) :
    finiteDilogE A τ x * finiteDilogEMinus A τ (-x) =
      (fixedGaussian A (finiteDilogOrder A) x)⁻¹ := by
  let _ : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  have hr := (mem_finiteDilogGroup_iff h x).mp hx
  have hsub : IsIntegralIndex
      (zmodCharacteristic (finiteDilogOrder A) (-x) -
        -(zmodCharacteristic (finiteDilogOrder A) x)) := by
    simpa only [sub_neg_eq_add] using
      isIntegralIndex_zmodCharacteristic_neg_add (finiteDilogOrder A) x
  have hcongr := finiteDilogValueMinus_congr h (neg_mem_gammaSubgroup hr) hsub
  rw [finiteDilogE, finiteDilogEMinus, hcongr]
  exact finiteDilogValue_mul_valueMinus_neg h hr
theorem finiteDilogE_zero_sq (h : IsAttractiveFixedPoint A τ) :
    finiteDilogE A τ 0 ^ 2 =
      (Real.sqrt (finiteDilogOrder A) : ℂ) * finiteDilogE A τ 0 + 1 := by
  rw [finiteDilogE_zero]
  have hs : Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr h.fltDenominator_pos
  have hreal : Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ^ 2 =
      Real.sqrt (finiteDilogOrder A) * Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) + 1 := by
    have hsqrt := sqrt_finiteDilogOrder_eq h
    have hinv := mul_inv_cancel₀ hs
    have hmul := congrArg
      (fun t : ℝ => t * Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) hsqrt
    nlinarith [hmul]
  exact_mod_cast hreal
end SIC
end
end
