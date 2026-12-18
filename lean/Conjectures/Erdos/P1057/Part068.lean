import Conjectures.Erdos.P1057.Part067

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_original_filtered_rough_integral_precision_with_residual_multiplier_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ ρ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) → (∀ n, ‖ρ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨C,hC,?_⟩
  intro B
  let X := max 0 ((A+2*(C+B)+23)/2)
  have hAs0 : 0 ≤ X := le_max_left _ _
  have hX : (A+2*(C+B)+23)/2 ≤ X := le_max_right _ _
  have hAs : A+2*(C+B)+21 ≤ 2*X := by linarith
  have hH : A+2*(C+B)+23 ≤ 2*X := by linarith
  obtain ⟨B0,hB0,hmain⟩ := exists_ambient_rough_four_factor_integral_decay_log_radius
    (a := (1/10 : ℝ)) (beta := (1/5 : ℝ)) (Et := C+B) hZ
    (by norm_num) (by norm_num) (by norm_num) hcLog hd hBcoeff hAs0 haLong hγ hv
    hAs hH Tmod Sshift Cmod Sfreq
  let Bsave := (A+B0+2*(C+B)+7)/2
  have hsave : A+B0+2*(C+B)+7 ≤ 2*Bsave := by dsimp [Bsave]; linarith
  refine ⟨max 0 (max (max B0 Sfreq) Cmod+Bsave+5), le_max_left _ _, ?_⟩
  intro S hS0
  have hS : 0 ≤ S := (le_max_left _ _).trans hS0
  have hprecision : max (max B0 Sfreq) Cmod+Bsave+5 ≤ S := (le_max_right _ _).trans hS0
  filter_upwards [hmain Bsave hsave S hS hprecision,hres,hsmall,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hresL hsmallL hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ρ ht hb hκ hρ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  obtain ⟨hsprime,hPlo,hPhi,hcoeff⟩ := hsmallL g hg s P hs hne hsp
  have hT := hresL B r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) ht hb hκ
    (fun n => by
      rw [norm_mul]
      exact (mul_le_mul (character_typeIIPhase_norm_le χT τT n) (hρ n)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hbound := hdecay s hsprime
    (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (p.val : ZMod qP)*typeIIPhase τP p.val))
    Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp
    (hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n))
    lo hi F (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
      tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n))
    UM UT (L^(C+B)) hUM hUT (Real.rpow_nonneg hL.le _) le_rfl
    (fun n _ => hT n) hMband hFband
    aM v ν qM χM hvM hqM hν UQ Alo Blo σ qQ χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  have hQeq (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u+σ) n*χQ (n : ZMod qQ) := by
    apply sum_congr rfl
    intro n _
    rw [mul_right_comm,typeIIPhase_harmonic_mellin_shift]
  have hMeq (u : ℝ) :
      (∑ n ∈ Ioc lo hi, (ambientRoughIntervalTypeIIAlpha γrough L S aM v n : ℂ)*
        χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γrough L S aM v ν χM n*harmonicMellinWeight u n := by
    apply sum_congr rfl
    intro n hn
    rw [ambient_rough_original_phase_coefficient γrough L S aM v ν χM
      ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1)]
  have hPeq (u : ℝ) := prime_reciprocal_polynomial_eq_harmonic_sum s
    (fun n : ℕ => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (n : ZMod qP)*typeIIPhase τP n)) u
  simpa only [typeIIRestrict_nonzero_phase_mellin_sum,hPeq,hQeq,hMeq] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_filtered_prime_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_original_filtered_prime_integral_precision_with_residual_multiplier_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong T (Tmod+Rmod) Sshift (Cmod+Rmod) Sfreq
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_gt_atTop (0 : ℝ)] with L hdecay hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hquot : 0 < qRat/dRat := Nat.div_pos (Nat.le_of_dvd hqRat0 hdvd) hdRat
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (rationalResidualGcdMultiplier qRat dRat ψ) ht hb hκ
    (rational_residual_gcd_multiplier_norm_le qRat dRat ψ) g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp (qP*(qRat/dRat)) qT
    (rationalProductCharacter qRat dRat χP ψ) χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν (qM*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qM) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χM ψ) hκM hκmax
    (rational_product_modulus_power_bound hL hqM hqRat) hν UQ Alo Blo σ (qQ*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qQ) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χQ ψ) hUQ hQA hAB hBQ
    (rational_product_modulus_power_bound hL hqQ hqRat) hσ hmeanScale hresScale hlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_filtered_rough_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_original_filtered_rough_integral_precision_with_residual_multiplier_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong hγ hv T (Tmod+Rmod) Sshift (Cmod+Rmod) Sfreq
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_gt_atTop (0 : ℝ)] with L hdecay hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hquot : 0 < qRat/dRat := Nat.div_pos (Nat.le_of_dvd hqRat0 hdvd) hdRat
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (rationalResidualGcdMultiplier qRat dRat ψ) ht hb hκ
    (rational_residual_gcd_multiplier_norm_le qRat dRat ψ) g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp (qP*(qRat/dRat)) qT
    (rationalProductCharacter qRat dRat χP ψ) χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν (qM*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qM) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χM ψ) hvM
    (rational_product_modulus_power_bound hL hqM hqRat) hν UQ Alo Blo σ (qQ*(qRat/dRat)) ⟨mul_ne_zero (NeZero.ne qQ) hquot.ne'⟩
    (rationalProductCharacter qRat dRat χQ ψ) hUQ hQA hAB hBQ
    (rational_product_modulus_power_bound hL hqQ hqRat) hσ hmeanScale hresScale hlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_shifted_filtered_prime_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight (u+w) p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight (u+w) n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_filtered_prime_integral_precision_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong T Tmod (max Sshift W+1) Cmod
      (max Sfreq W+1) Rmod
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,eventually_add_frequency_power_bound Sfreq W,
    eventually_add_frequency_power_bound Sshift W] with L hdecay hfreq hshift
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ w hw
  have hresult := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT (τP+w) (τT+w)
    lo hi F UM UT hUM hUT hMband hFband κM (ν+w) qM hqMInst χM hκM hκmax hqM
    (hfreq ν w hν hw) UQ Alo Blo (σ+w) qQ hqQInst χQ hUQ hQA hAB hBQ hqQ
    (hshift σ w hσ hw) hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have hP (u : ℝ) :
      (∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*
          typeIIPhase (τP+w) p)*harmonicMellinWeight u p) =
      ∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*
          typeIIPhase τP p)*harmonicMellinWeight (u+w) p := by
    apply sum_congr rfl
    intro p _
    simpa only [mul_assoc,mul_one] using rational_phase_harmonic_common_shift
      ((1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))) 1 τP u w p
  have hQ (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase (σ+w) n*rationalProductCharacter qRat dRat χQ ψ
          (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ
          (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [one_mul] using rational_phase_harmonic_common_shift 1
      (rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))) σ u w n
  have hM (u : ℝ) :
      (∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*
          typeIIPhase (ν+w) n*harmonicMellinWeight u n) =
      ∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*
          typeIIPhase ν n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [mul_one] using rational_phase_harmonic_common_shift
      ((typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))) 1 ν u w n
  have hT (u : ℝ) :
      (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase (τT+w) n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight u n) =
      ∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    unfold candidateSelectedResidualCoefficient
    dsimp only
    rw [typeIIPhase_add, ← typeIIPhase_harmonic_mellin_shift w u n]
    ring
  simpa only [hP,hQ,hM,hT] using hresult
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_shifted_filtered_rough_integral_precision_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong γrough vMax : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      ∀ (qRat dRat : ℕ), 0 < qRat → 0 < dRat → dRat ∣ qRat →
      (qRat : ℝ) ≤ L^Rmod →
      ∀ ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*harmonicMellinWeight (u+w) p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
              rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*harmonicMellinWeight (u+w) n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*rationalResidualGcdMultiplier qRat dRat ψ n) n*
              harmonicMellinWeight (u+w) n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_filtered_rough_integral_precision_log_radius
    (A := A) hZ hc hq0 hq1 hcLog hd haLong hγ hv
    T Tmod (max Sshift W+1) Cmod (max Sfreq W+1) Rmod
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS, eventually_add_frequency_power_bound Sshift W,
    eventually_add_frequency_power_bound Sfreq W] with L hdecay hshift hfreq
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ w hw
  have hraw := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp
    qP qT χP χT (τP+w) (τT+w) lo hi F UM UT hUM hUT hMband hFband
    aM v (ν+w) qM hqMInst χM hvM hqM (hfreq ν w hν hw)
    UQ Alo Blo (σ+w) qQ hqQInst χQ hUQ hQA hAB hBQ hqQ (hshift σ w hσ hw)
    hmeanScale hresScale hlog qRat dRat hqRat0 hdRat hdvd hqRat ψ
  have heP (u : ℝ) :
      (∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase (τP+w) p)*
          harmonicMellinWeight u p) =
      ∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        (rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))*typeIIPhase τP p)*
          harmonicMellinWeight (u+w) p := by
    apply sum_congr rfl
    intro p _
    simpa only [mul_one, mul_assoc] using rational_phase_harmonic_common_shift
      ((1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
        rationalProductCharacter qRat dRat χP ψ (p : ZMod (qP*(qRat/dRat)))) 1 τP u w p
  have heQ (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase (σ+w) n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*
          harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))*
          harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [one_mul] using rational_phase_harmonic_common_shift 1
      (rationalProductCharacter qRat dRat χQ ψ (n : ZMod (qQ*(qRat/dRat)))) σ u w n
  have heM (u : ℝ) :
      (∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase (ν+w) n*
            harmonicMellinWeight u n) =
      ∑ n ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
          rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))*typeIIPhase ν n*
            harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    simpa only [mul_one] using rational_phase_harmonic_common_shift
      ((typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
        rationalProductCharacter qRat dRat χM ψ (n : ZMod (qM*(qRat/dRat)))) 1 ν u w n
  have heT (u : ℝ) :
      (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase (τT+w) n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight u n) =
      ∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*
          rationalResidualGcdMultiplier qRat dRat ψ n) n*harmonicMellinWeight (u+w) n := by
    apply sum_congr rfl
    intro n _
    unfold candidateSelectedResidualCoefficient
    dsimp only
    rw [typeIIPhase_add, ← typeIIPhase_harmonic_mellin_shift w u n]
    ring
  simpa only [heP, heQ, heM, heT] using hraw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_prime_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∀ p ∈ s, ∀ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        ∀ n ∈ F, Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧
          ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  obtain ⟨_,_,hmain⟩ := exists_rational_shifted_filtered_prime_integral_precision_log_radius
    (A := A+3*Rmod+1) hZ hc hq0 hq1 hcLog hd haLong T Tmod Sshift Cmod Sfreq Rmod
      (max W 1+1)
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hres,hsmall,
    eventually_rational_candidate_P_properties hc Rmod,
    eventually_rational_rough_Q_properties Rmod,
    eventually_rational_prime_M_properties S Rmod (hS₀.trans hS),
    eventually_rational_normalized_full_box_precision (E := C+B+1)
      (by norm_num : (0 : ℝ) < 1) hcLog (A+3*Rmod),
    eventually_harmonic_mellin_frequency_bound W 1,
    eventually_ge_atTop (max 1 Bcoeff)] with L hdecay hresL hsmallL hP hQ hM hcut hfreq hLbound
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLbound
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hBL : Bcoeff ≤ L := (le_max_right _ _).trans hLbound
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog hgeom qRat hqRat0 hqRat aRat w hw
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
    χM (n : ZMod qM)*typeIIPhase ν n
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have hp := hP g (Finset.mem_union_left _ hg) qRat hqRat0 hqRat
  have hq := hQ Alo Blo qRat hqRat0 hqRat
  have hm := hM κM hκM hκmax lo hi qRat hqRat0 hqRat
  have hFpos : ∀ n ∈ F, 0 < n := by
    intro n hn
    have hnR : (0 : ℝ) < n := zero_lt_one.trans_le (hUT.trans (hFband n hn).1)
    exact_mod_cast hnR
  have hδ : ∀ p ∈ s, ‖δ p‖ ≤ Bcoeff := by
    obtain ⟨_,_,_,hcoeff⟩ := hsmallL g hg s P hs hne hsp
    intro p hp'
    exact hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n) ⟨p,hp'⟩
  have hα : ∀ n, ‖α n‖ ≤ 1 := by
    intro n
    simpa only [α,mul_comm] using character_typeIIPhase_norm_le χQ σ n
  have hβ : ∀ n, ‖β n‖ ≤ 1 := by
    intro n
    dsimp only [β]
    rw [mul_assoc,norm_mul]
    exact (mul_le_mul (hm.1 n) (character_typeIIPhase_norm_le χM ν n)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hγ : ∀ n, ‖γ n‖ ≤ L^(C+B) := hresL B r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
    ht hb hκ (character_typeIIPhase_norm_le χT τT)
  have hprod : Bcoeff*1*1*L^(C+B) ≤ L^(C+B+1) := by
    calc
      _ ≤ L*L^(C+B) := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg hL.le (C+B))
      _ = _ := by rw [Real.rpow_add hL (C+B) 1, Real.rpow_one]; ring
  have hRL : R ≤ L*Y := hRY.trans (le_mul_of_one_le_left (zero_le_one.trans hY) hL1)
  have hbox := hcut qRat hqRat0 aRat Y hY hYhi s
    (roughBand Alo Blo (Real.exp (Real.sqrt L)))
    ((Ioc lo hi).filter (fun n =>
      (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0)) F
    δ α β γ Bcoeff 1 1 (L^(C+B)) (zero_le_one.trans hBcoeff) zero_le_one zero_le_one
    (Real.rpow_nonneg hL.le _) hprod
    (fun p hp' => (hp p (hs hp')).1.pos) (fun n hn => (hq n hn).1)
    (fun n hn => (hm.2 n hn).1) hFpos
    (fun p hp' => (hp p (hs hp')).2) (fun n hn => (hq n hn).2)
    (fun n hn => (hm.2 n hn).2) hδ (fun n _ => hα n) (fun n _ => hβ n)
    (fun n _ => hγ n) hgeom R w hR hRL (by
      intro dRat hdRat ψ u hu
      have hw' : |w+2*Real.pi*u| ≤ L^(max W 1+1) := by
        have hh := hfreq w 0 u hw (by simpa only [abs_zero] using Real.rpow_nonneg hL.le W)
          (by simpa only [Real.norm_eq_abs] using hu)
        simpa only [add_zero,abs_neg] using hh
      have hb' := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
        g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT
        lo hi F UM UT hUM hUT hMband hFband κM ν qM hqMInst χM hκM hκmax hqM hν
        UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
        hmeanScale hresScale hlog qRat dRat hqRat0 (Nat.pos_of_mem_divisors hdRat)
        (Nat.dvd_of_mem_divisors hdRat) hqRat ψ (w+2*Real.pi*u) hw'
      simpa only [δ,α,β,γ,rational_normalized_phase_twist,rational_phase_left_twist,
        rational_weighted_phase_twist,candidate_selected_rational_multiplier,add_assoc] using hb')
  exact hbox.trans (rational_box_cubic_cost hL hqRat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_rough_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong γrough vMax ρ : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∀ p ∈ s, ∀ nQ ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ nM ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        ∀ nT ∈ F, Y/128 ≤ ((p*nQ*nM*nT : ℕ) : ℝ) ∧
          ((p*nQ*nM*nT : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_shifted_filtered_rough_integral_precision_log_radius
    (A := A+3*Rmod+1) hZ hc hq0 hq1 hcLog hd haLong hγ hv
    T Tmod Sshift Cmod Sfreq Rmod (max W ρ+1)
  obtain ⟨Cres,_,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨vpool,_,hvpool,_,hpool⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS, eventually_rational_candidate_P_properties hc Rmod,
    eventually_rational_rough_Q_properties Rmod,
    eventually_rational_rough_M_properties hγ Rmod,
    hres, hpool, eventually_ge_atTop (1/vpool), eventually_ge_atTop (1 : ℝ),
    eventually_harmonic_mellin_frequency_bound W ρ,
    eventually_rational_normalized_full_box_precision (E := Cres+B+1) hρ hcLog (A+3*Rmod)]
    with L hdecay hP hQ hM hres hpool hpoolInv hL1 hfreq hcutoff
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog hgeom qRat hqRat0 hqRat aRat w hw
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
    χM (n : ZMod qM)*typeIIPhase ν n
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have hp := hP g (Finset.mem_union_left _ hg) qRat hqRat0 hqRat
  have hq := hQ Alo Blo qRat hqRat0 hqRat
  have hm := hM S aM v lo hi qRat hqRat0 hqRat
  have hFpos : ∀ n ∈ F, 0 < n := by
    intro n hn
    have hnR : (0 : ℝ) < n := zero_lt_one.trans_le (hUT.trans (hFband n hn).1)
    exact_mod_cast hnR
  have hδ : ∀ n, ‖δ n‖ ≤ L := by
    intro n
    have hvM := (hpool.2.2.2.2.2 g (Finset.mem_union_left _ hg)).1
    have hmass : 0 < ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) := hvpool.trans_le hvM
    calc
      ‖δ n‖ ≤ ‖(1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))‖*1 := by
        dsimp only [δ]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (character_typeIIPhase_norm_le χP τP n) (norm_nonneg _)
      _ = 1/(∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) := by
        simp only [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass,mul_one]
      _ ≤ 1/vpool := one_div_le_one_div_of_le hvpool hvM
      _ ≤ L := hpoolInv
  have hα : ∀ n, ‖α n‖ ≤ 1 := by
    intro n
    simpa only [α,norm_mul,typeIIPhase_norm,one_mul] using χQ.norm_le_one (n : ZMod qQ)
  have hβ : ∀ n, ‖β n‖ ≤ 1 := by
    intro n
    simpa only [β,norm_mul,typeIIPhase_norm,mul_one,one_mul] using
      mul_le_mul (hm.1 n) (χM.norm_le_one (n : ZMod qM)) (norm_nonneg _) zero_le_one
  have hγcap : ∀ n, ‖γ n‖ ≤ L^(Cres+B) :=
    hres B r jStar hr hj take hkeep ξ tmarks umarks big b κ _ ht hb hκ
      (fun n => character_typeIIPhase_norm_le χT τT n)
  have hcap : L*1*1*L^(Cres+B) ≤ L^(Cres+B+1) := by
    rw [mul_one,mul_one,Real.rpow_add hL (Cres+B) 1,Real.rpow_one]
    exact le_of_eq (mul_comm _ _)
  have hbox := hcutoff qRat hqRat0 aRat Y hY hYhi s
    (roughBand Alo Blo (Real.exp (Real.sqrt L)))
    ((Ioc lo hi).filter (fun n =>
      (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0))
    F δ α β γ L 1 1 (L^(Cres+B)) hL.le zero_le_one zero_le_one
    (Real.rpow_nonneg hL.le _) hcap
    (fun p hp' => (hp p (hs hp')).1.pos) (fun n hn => (hq n hn).1)
    (fun n hn => (hm.2 n hn).1) hFpos
    (fun p hp' => (hp p (hs hp')).2) (fun n hn => (hq n hn).2)
    (fun n hn => (hm.2 n hn).2)
    (fun n _ => hδ n) (fun n _ => hα n) (fun n _ => hβ n) (fun n _ => hγcap n)
    hgeom R w hR (hRY.trans (le_mul_of_one_le_left (zero_le_one.trans hY) hL1)) (by
      intro dRat hdRat ψ u hu
      have hshift : |w+2*Real.pi*u| ≤ L^(max W ρ+1) := by
        have hf := hfreq w 0 u hw (by simpa using Real.rpow_nonneg hL.le W)
          (by simpa only [Real.norm_eq_abs] using hu)
        simpa only [add_zero,abs_neg] using hf
      have henergy := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
        g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT
        lo hi F UM UT hUM hUT hMband hFband aM v ν qM hqMInst χM hvM hqM hν
        UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
        hmeanScale hresScale hlog qRat dRat hqRat0 (Nat.pos_of_mem_divisors hdRat)
        (Nat.dvd_of_mem_divisors hdRat) hqRat ψ (w+2*Real.pi*u) hshift
      simpa only [δ,α,β,γ,rational_normalized_phase_twist,rational_phase_left_twist,
        rational_weighted_phase_twist,candidate_selected_rational_multiplier,add_assoc] using henergy)
  exact hbox.trans (rational_box_cubic_cost hL hqRat)
end Bounty.WeakZeroFree
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
section
open scoped Topology BigOperators Classical
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_common_cell_exponential_lower {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ Z H d : ℝ, 0 < Z → d ≤ Real.exp 2*H →
      Real.exp (b*L) ≤ Z*d/2 → Real.exp ((b/2)*L) ≤ Z*H := by
  filter_upwards [eventually_ge_atTop (4/b)] with L hL
  intro Z H d hZ hcell hlower
  have hgap := (div_le_iff₀ hb).mp hL
  have he : Real.exp 2*Real.exp ((b/2)*L) ≤ Real.exp (b*L) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hgap]
  have hm := mul_le_mul_of_nonneg_left hcell hZ.le
  have hh : Real.exp 2*Real.exp ((b/2)*L) ≤ Real.exp 2*(Z*H) := by
    nlinarith only [he,hlower,hm,Real.exp_pos (b*L)]
  exact (mul_le_mul_iff_right₀ (Real.exp_pos 2)).mp hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_retained_box_scales {c b cLog : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∃ aLong : ℝ, 0 < aLong ∧
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ candidateSmallPIndices c L,
      ∀ Y P UQ UM UT Hlocal R : ℝ,
      Real.exp (b*L) ≤ Y → Real.log Y ≤ cLog*L →
      0 < UQ → 0 < UM → 0 < UT → 0 < Hlocal →
      4096*P*L ≤ Hlocal → R ≤ 2*L*Y/Hlocal →
      ∀ p q m t : ℕ, p ∈ candidatePBand (c*L) g → q ∈ candidateRoughBand c L jStar →
      P ≤ (p : ℝ) → (p : ℝ) ≤ 2*P →
      UQ < (q : ℝ) → (q : ℝ) ≤ 2*UQ →
      UM ≤ (m : ℝ) → (m : ℝ) ≤ 2*UM →
      UT ≤ (t : ℝ) → (t : ℝ) ≤ 2*UT →
      p*q*m*t ∈ (harmonicCommonSupport Y).image Int.natAbs →
      1 ≤ P ∧ Real.exp (aLong*L) ≤ UQ ∧ R ≤ Y ∧
        R ≤ UQ*UM*UT/2 ∧ Y^(3/5 : ℝ) ≤ UM*UT/2 ∧
        Real.log (8*(UQ*UM*UT)) ≤ (cLog+1)*L := by
  obtain ⟨J,hJ⟩ := exists_candidate_long_rough_dyadic_window hc (show 0 < b/5 by positivity)
  refine ⟨J,?_⟩
  intro jStar hj
  obtain ⟨aLong,haLong,hrough⟩ := hJ jStar hj
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨aLong,haLong,?_⟩
  filter_upwards [hrough,hsmall,
    eventually_four_factor_residual_scale (beta := (1/5 : ℝ)) (d := b)
      (eta := b/5) (C := 256) (by norm_num) hb (by linarith) (by norm_num),
    eventually_ge_atTop (Real.log 32+2),eventually_ge_atTop (1 : ℝ)]
    with L hroughL hsmallL hresidual hlogconst hL
  intro g hg Y P UQ UM UT Hlocal R hYlo hYlog hQ hM hT hH hwidth hR
    p q m t hp hq hpLo hpHi hqLo hqHi hmLo hmHi htLo htHi hprod
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY : 0 < Y := (Real.exp_pos _).trans_le hYlo
  have hYlower : b*L ≤ Real.log Y := (Real.le_log_iff_exp_le hY).mpr hYlo
  have hs : ({p} : Finset ℕ) ⊆ candidatePBand (c*L) g := by simpa only [singleton_subset_iff]
  have hsp : ∀ n ∈ ({p} : Finset ℕ), P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*P := by
    intro n hn
    have he : n = p := mem_singleton.mp hn
    simpa only [he] using And.intro hpLo hpHi
  obtain ⟨_,hPlower,hPupper,_⟩ := hsmallL g hg {p} P hs (singleton_nonempty p) hsp
  have hP1 : 1 ≤ P := by
    have hpow : 1 ≤ L^(1/10 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have he := Real.add_one_le_exp (L^(1/10 : ℝ))
    linarith
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hQne : ((candidateRoughBand c L jStar).filter
      (fun n : ℕ => UQ < (n : ℝ) ∧ (n : ℝ) ≤ 2*UQ)).Nonempty :=
    ⟨q,mem_filter.mpr ⟨hq,hqLo,hqHi⟩⟩
  obtain ⟨hQlong,hQshort,_⟩ := hroughL UQ hQ hQne
  have hproduct := (mem_harmonic_common_natural_support hY).mp hprod
  have hlow : P*UQ*UM*UT ≤ ((p*q*m*t : ℕ) : ℝ) := by
    push_cast
    gcongr
  have hhigh : ((p*q*m*t : ℕ) : ℝ) ≤ 16*(P*UQ*UM*UT) := by
    push_cast
    calc
      _ ≤ (2*P)*(2*UQ)*(2*UM)*(2*UT) := by gcongr
      _ = _ := by ring
  have hmean : Y/(256*P) ≤ UQ*UM*UT/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 256*P)).mpr
    nlinarith only [hproduct.1.trans hhigh]
  have hres : Y/(256*P*UQ) ≤ UM*UT/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 256*P*UQ)).mpr
    nlinarith only [hproduct.1.trans hhigh]
  have htime : 2*L*Y/Hlocal ≤ Y/(256*P) := by
    apply (div_le_div_iff₀ hH (by positivity : 0 < 256*P)).mpr
    have hw : 512*P*L ≤ Hlocal := by nlinarith only [hwidth, mul_nonneg hP.le hL0.le]
    nlinarith only [mul_le_mul_of_nonneg_left hw hY.le]
  have htriple : UQ*UM*UT ≤ 4*Real.exp 2*Y := by
    have hm : UQ*UM*UT ≤ P*(UQ*UM*UT) := le_mul_of_one_le_left (by positivity) hP1
    nlinarith only [hm,hlow,hproduct.2]
  have hlog : Real.log (8*(UQ*UM*UT)) ≤ (cLog+1)*L := by
    have hh := Real.log_le_log (by positivity : 0 < 8*(UQ*UM*UT))
      (show 8*(UQ*UM*UT) ≤ 32*Real.exp 2*Y by nlinarith only [htriple])
    rw [Real.log_mul (by positivity : (32*Real.exp 2 : ℝ) ≠ 0) hY.ne',
      Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (Real.exp_ne_zero 2),Real.log_exp] at hh
    nlinarith only [hh,hYlog,hlogconst]
  have hRY : R ≤ Y := (hR.trans htime).trans
    (div_le_self hY.le (show 1 ≤ 256*P by linarith))
  exact ⟨hP1,hQlong,hRY,hR.trans (htime.trans hmean),
    hresidual Y P UQ (UM*UT/2) hY hP hQ hYlower hPupper hQshort hres,hlog⟩
end Bounty
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_retained_prime_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    : ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R Hlocal : ℝ), s ⊆ candidatePBand (c*L) g →
      1 ≤ Y → Real.exp (d*L) ≤ Y → Real.log Y ≤ cLog*L →
      0 ≤ R → 0 < Hlocal → 4096*P*L ≤ Hlocal → R ≤ 2*L*Y/Hlocal →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      0 < UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      roughBand Alo Blo (Real.exp (Real.sqrt L)) ⊆ candidateRoughBand c L jStar →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      (∃ p ∈ s, ∃ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∃ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        ∃ n ∈ F, p*z*m*n ∈ (harmonicCommonSupport Y).image Int.natAbs) →
      (∀ p ∈ s, ∀ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        ∀ n ∈ F, Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧
          ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨J,hgeometry⟩ := exists_actual_retained_box_scales hc hd
  refine ⟨J,?_⟩
  intro jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨aLong,haLong,hscales⟩ := hgeometry jStar hjStar
  obtain ⟨C,hC,hmain⟩ := exists_rational_prime_cutoff_integral_precision
    (cLog := cLog+1) (d := d) (A := A) hZ hc hq0 hq1 (by linarith) hd haLong
      T Tmod Sshift Cmod Sfreq Rmod W
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hscales,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hscale hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R Hlocal hs
    hY hYlo hYhi hR hHlocal hwidth hRwidth hsp
    qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ
    hUQ hQA hAB hBQ hQsubset hqQ hσ hwitness hprod qRat hqRat0 hqRat aRat w hw
  obtain ⟨p,hp,z,hz,m,hm,n,hn,hwindow⟩ := hwitness
  have hzReal := (mem_roughBand_real_iff (hUQ.le.trans hQA)
    (hUQ.le.trans (hQA.trans hAB)) z).mp hz
  have hgeometryL := hscale g hg Y P UQ UM UT Hlocal R hYlo hYhi
    hUQ hUM (zero_lt_one.trans_le hUT) hHlocal hwidth hRwidth
    p z m n (hs hp) (hQsubset hz) (hsp p hp).1 (hsp p hp).2
    (hQA.trans_lt hzReal.1) (hzReal.2.1.trans hBQ)
    (hMband m (mem_filter.mp hm).1).1 (hMband m (mem_filter.mp hm).1).2
    (hFband n hn).1 (hFband n hn).2 hwindow
  have hYloglo : d*L ≤ Real.log Y :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans_le hY)).mpr hYlo
  have hYloghi : Real.log Y ≤ (cLog+1)*L := by nlinarith only [hYhi,hL]
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs ⟨p,hp⟩ hY hYloglo hYloghi hR hgeometryL.2.2.1 hsp
    qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ
    hgeometryL.2.1 hQA hAB hBQ hqQ hσ hgeometryL.2.2.2.1
    hgeometryL.2.2.2.2.1 hgeometryL.2.2.2.2.2 hprod qRat hqRat0 hqRat aRat w hw
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_retained_rough_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d γrough vMax ρ : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ)
    : ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R Hlocal : ℝ), s ⊆ candidatePBand (c*L) g →
      1 ≤ Y → Real.exp (d*L) ≤ Y → Real.log Y ≤ cLog*L →
      0 ≤ R → 0 < Hlocal → 4096*P*L ≤ Hlocal → R ≤ 2*L*Y/Hlocal →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      0 < UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      roughBand Alo Blo (Real.exp (Real.sqrt L)) ⊆ candidateRoughBand c L jStar →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      (∃ p ∈ s, ∃ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∃ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        ∃ n ∈ F, p*z*m*n ∈ (harmonicCommonSupport Y).image Int.natAbs) →
      (∀ p ∈ s, ∀ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        ∀ n ∈ F, Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧
          ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨J,hgeometry⟩ := exists_actual_retained_box_scales hc hd
  refine ⟨J,?_⟩
  intro jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨aLong,haLong,hscales⟩ := hgeometry jStar hjStar
  obtain ⟨C,hC,hmain⟩ := exists_rational_rough_cutoff_integral_precision
    (cLog := cLog+1) (d := d) (A := A) hZ hc hq0 hq1 (by linarith) hd haLong hγ hv hρ
      T Tmod Sshift Cmod Sfreq Rmod W
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hscales,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hscale hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R Hlocal hs
    hY hYlo hYhi hR hHlocal hwidth hRwidth hsp
    qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ
    hUQ hQA hAB hBQ hQsubset hqQ hσ hwitness hprod qRat hqRat0 hqRat aRat w hw
  obtain ⟨p,hp,z,hz,m,hm,n,hn,hwindow⟩ := hwitness
  have hzReal := (mem_roughBand_real_iff (hUQ.le.trans hQA)
    (hUQ.le.trans (hQA.trans hAB)) z).mp hz
  have hgeometryL := hscale g hg Y P UQ UM UT Hlocal R hYlo hYhi
    hUQ hUM (zero_lt_one.trans_le hUT) hHlocal hwidth hRwidth
    p z m n (hs hp) (hQsubset hz) (hsp p hp).1 (hsp p hp).2
    (hQA.trans_lt hzReal.1) (hzReal.2.1.trans hBQ)
    (hMband m (mem_filter.mp hm).1).1 (hMband m (mem_filter.mp hm).1).2
    (hFband n hn).1 (hFband n hn).2 hwindow
  have hYloglo : d*L ≤ Real.log Y :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans_le hY)).mpr hYlo
  have hYloghi : Real.log Y ≤ (cLog+1)*L := by nlinarith only [hYhi,hL]
  exact @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
    g hg s Y P R hs ⟨p,hp⟩ hY hYloglo hYloghi hR hgeometryL.2.2.1 hsp
    qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ
    hgeometryL.2.1 hQA hAB hBQ hqQ hσ hgeometryL.2.2.2.1
    hgeometryL.2.2.2.2.1 hgeometryL.2.2.2.2.2 hprod qRat hqRat0 hqRat aRat w hw
end Bounty.WeakZeroFree
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_box_kernel_sum_nonzero_witness (D A B C : Finset ℕ)
    (δ α β γ H : ℕ → ℂ) (hne : fourBoxKernelSum D A B C δ α β γ H ≠ 0) :
    ∃ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
      δ d ≠ 0 ∧ α a ≠ 0 ∧ β b ≠ 0 ∧ γ c ≠ 0 ∧ H (d*a*b*c) ≠ 0 := by
  unfold fourBoxKernelSum at hne
  obtain ⟨d,hd,hdne⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨a,ha,hane⟩ := exists_ne_zero_of_sum_ne_zero hdne
  obtain ⟨b,hb,hbne⟩ := exists_ne_zero_of_sum_ne_zero hane
  obtain ⟨c,hc,hcne⟩ := exists_ne_zero_of_sum_ne_zero hbne
  simp only [mul_ne_zero_iff] at hcne
  exact ⟨d,hd,a,ha,b,hb,c,hc,hcne.1.1.1.1,hcne.1.1.1.2,
    hcne.1.1.2,hcne.1.2,hcne.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_box_kernel_sum_swap_middle (D A B C : Finset ℕ)
    (δ α β γ H : ℕ → ℂ) :
    fourBoxKernelSum D A B C δ α β γ H =
      fourBoxKernelSum D B A C δ β α γ H := by
  unfold fourBoxKernelSum
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  have hn : d*a*b*c = d*b*a*c := by ring
  rw [hn]
  ring
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_cutoff_box_nonzero_witness {Y : ℝ} (hY : 0 < Y)
    (r : ℕ) (k : ℤ) (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ) (t : ℝ)
    (hne : rationalFourBoxKernelSum r k D A B C δ α β γ
      (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
        physicalMellinPhase t (n : ℝ)) ≠ 0) :
    ∃ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
      δ d ≠ 0 ∧ α a ≠ 0 ∧ β b ≠ 0 ∧ γ c ≠ 0 ∧
      d*a*b*c ∈ (harmonicCommonSupport Y).image Int.natAbs := by
  obtain ⟨d,hd,a,ha,b,hb,c,hc,hδ,hα,hβ,hγ,hH⟩ :=
    four_box_kernel_sum_nonzero_witness D A B C δ α β γ _ hne
  have hcut : harmonicCommonCutoff (((d*a*b*c : ℕ) : ℝ)/Y) ≠ 0 := by
    intro hz
    apply hH
    simp only [hz,zero_div,Complex.ofReal_zero,zero_mul]
  have hs := harmonic_common_cutoff_scaled_support hY hcut
  exact ⟨d,hd,a,ha,b,hb,c,hc,hδ,hα,hβ,hγ,
    (mem_harmonic_common_natural_support hY).mpr ⟨hs.1.le,hs.2.le⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_cutoff_box_eq_zero_of_no_supported_product {Y : ℝ} (hY : 0 < Y)
    (r : ℕ) (k : ℤ) (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hzero : ¬∃ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
      δ d ≠ 0 ∧ α a ≠ 0 ∧ β b ≠ 0 ∧ γ c ≠ 0 ∧
      d*a*b*c ∈ (harmonicCommonSupport Y).image Int.natAbs) (t : ℝ) :
    rationalFourBoxKernelSum r k D A B C δ α β γ
      (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
        physicalMellinPhase t (n : ℝ)) = 0 := by
  by_contra hne
  exact hzero (rational_cutoff_box_nonzero_witness hY r k D A B C δ α β γ t hne)
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_Icc_filter_roughBand_eq (N k : ℕ) (A B W : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (dyadicNatBucket (Icc 1 N) k).filter (fun n => n ∈ roughBand A B W) =
      roughBand (max A (originalDyadicBase k))
        (min B (min (N : ℝ) (2*originalDyadicBase k))) W := by
  classical
  rw [dyadicNatBucket_eq_real_interval (Icc 1 N) (fun n hn => (mem_Icc.mp hn).1)]
  ext n
  have hbase := originalDyadicBase_pos k
  have hupper : 0 ≤ min B (min (N : ℝ) (2*originalDyadicBase k)) := by positivity
  simp only [mem_filter, mem_Icc, mem_roughBand_real_iff hA hB,
    mem_roughBand_real_iff (le_max_of_le_left hA) hupper, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hn1, hnN⟩, hnlo, hnhi⟩, hnA, hnB, hnrough⟩
    exact ⟨⟨hnA, hnlo⟩, ⟨hnB, by exact_mod_cast hnN, hnhi⟩, hnrough⟩
  · rintro ⟨⟨hnA, hnlo⟩, ⟨hnB, hnN, hnhi⟩, hnrough⟩
    have hnpos : 0 < n := by exact_mod_cast (hA.trans_lt hnA)
    exact ⟨⟨⟨hnpos, by exact_mod_cast hnN⟩, hnlo, hnhi⟩, hnA, hnB, hnrough⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_dyadicNatBucket_Icc_Ioc (N k lo hi : ℕ) (f : ℕ → ℝ) :
    typeIIRestrict (dyadicNatBucket (Icc 1 N) k) (typeIIRestrict (Ioc lo hi) f) =
      typeIIRestrict
        (Ioc (max lo ((2 : ℕ)^k-1)) (min hi (min N ((2 : ℕ)^(k+1)-1)))) f := by
  rw [dyadicNatBucket_Icc_eq_Ioc]
  funext n
  simp only [typeIIRestrict, mem_Ioc, max_lt_iff, le_min_iff]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_Icc_filter_typeIIRestrict_ne_zero (N k lo hi : ℕ) (f : ℕ → ℝ) :
    (dyadicNatBucket (Icc 1 N) k).filter (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ) ≠ 0) =
      (Ioc (max lo ((2 : ℕ)^k-1)) (min hi (min N ((2 : ℕ)^(k+1)-1)))).filter
        (fun n => (typeIIRestrict
          (Ioc (max lo ((2 : ℕ)^k-1)) (min hi (min N ((2 : ℕ)^(k+1)-1)))) f n : ℂ) ≠ 0) := by
  classical
  rw [dyadicNatBucket_Icc_eq_Ioc]
  ext n
  simp only [mem_filter, ne_eq, Complex.ofReal_eq_zero, typeIIRestrict_ne_zero_iff,
    mem_Ioc, max_lt_iff, le_min_iff]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_clipped_dyadic_Ioc_real_bounds (N k lo hi n : ℕ)
    (hn : n ∈ Ioc (max lo ((2 : ℕ)^k-1)) (min hi (min N ((2 : ℕ)^(k+1)-1)))) :
    originalDyadicBase k < (n : ℝ) ∧ (n : ℝ) ≤ 2*originalDyadicBase k := by
  have hbucket : n ∈ dyadicNatBucket (Icc 1 N) k := by
    rw [dyadicNatBucket_Icc_eq_Ioc]
    simp only [mem_Ioc, max_lt_iff, le_min_iff] at hn ⊢
    exact ⟨hn.1.2, hn.2.2⟩
  rw [dyadicNatBucket_eq_real_interval (Icc 1 N) (fun m hm => (mem_Icc.mp hm).1)] at hbucket
  exact (mem_filter.mp hbucket).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_Icc_roughBand_nonempty_endpoints (N k : ℕ) (A B W : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hne : ((dyadicNatBucket (Icc 1 N) k).filter (fun n => n ∈ roughBand A B W)).Nonempty) :
    max A (originalDyadicBase k) ≤ min B (min (N : ℝ) (2*originalDyadicBase k)) := by
  rw [dyadicNatBucket_Icc_filter_roughBand_eq N k A B W hA hB] at hne
  obtain ⟨n, hn⟩ := hne
  have hbase := originalDyadicBase_pos k
  have hupper : 0 ≤ min B (min (N : ℝ) (2*originalDyadicBase k)) := by positivity
  have hb := (mem_roughBand_real_iff (le_max_of_le_left hA) hupper n).mp hn
  exact hb.1.le.trans hb.2.1
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_dyadic_rational_box_eq
    (N kP kM kQ kT lo hi r : ℕ) (aRat : ℤ) (Pband : Finset ℕ)
    (A B W : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : ℕ → ℝ) (δ θM θQ γ H : ℕ → ℂ) :
    rationalFourBoxKernelSum r aRat
      (dyadicNatBucket (Icc 1 N) kP) (dyadicNatBucket (Icc 1 N) kM)
      (dyadicNatBucket (Icc 1 N) kQ) (dyadicNatBucket (Icc 1 N) kT)
      (fun p => if p ∈ Pband then δ p else 0)
      (fun m => (typeIIRestrict (Ioc lo hi) f m : ℂ)*θM m)
      (fun q => if q ∈ roughBand A B W then θQ q else 0) γ H =
    rationalFourBoxKernelSum r aRat
      ((dyadicNatBucket (Icc 1 N) kP).filter (fun p => p ∈ Pband))
      (roughBand (max A (originalDyadicBase kQ))
        (min B (min (N : ℝ) (2*originalDyadicBase kQ))) W)
      ((Ioc (max lo ((2 : ℕ)^kM-1)) (min hi (min N ((2 : ℕ)^(kM+1)-1)))).filter
        (fun m => (typeIIRestrict
          (Ioc (max lo ((2 : ℕ)^kM-1)) (min hi (min N ((2 : ℕ)^(kM+1)-1)))) f m : ℂ) ≠ 0))
      (dyadicNatBucket (Icc 1 N) kT) δ θQ
      (fun m => (typeIIRestrict
        (Ioc (max lo ((2 : ℕ)^kM-1)) (min hi (min N ((2 : ℕ)^(kM+1)-1)))) f m : ℂ)*θM m)
      γ H := by
  classical
  have hM (m : ℕ) (hm : m ∈ dyadicNatBucket (Icc 1 N) kM) :
      typeIIRestrict
        (Ioc (max lo ((2 : ℕ)^kM-1)) (min hi (min N ((2 : ℕ)^(kM+1)-1)))) f m =
      typeIIRestrict (Ioc lo hi) f m := by
    have h := congrFun (typeIIRestrict_dyadicNatBucket_Icc_Ioc N kM lo hi f) m
    simpa only [typeIIRestrict, if_pos hm] using h.symm
  unfold rationalFourBoxKernelSum
  rw [four_box_kernel_sum_swap_middle]
  rw [← dyadicNatBucket_Icc_filter_roughBand_eq N kQ A B W hA hB,
    ← dyadicNatBucket_Icc_filter_typeIIRestrict_ne_zero N kM lo hi f]
  simp only [fourBoxKernelSum, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hpP : p ∈ Pband
  · simp only [hpP, if_true]
    apply sum_congr rfl
    intro q hq
    by_cases hqQ : q ∈ roughBand A B W
    · simp only [hqQ, if_true]
      apply sum_congr rfl
      intro m hm
      rw [hM m hm]
      by_cases hm0 : (typeIIRestrict (Ioc lo hi) f m : ℂ) = 0
      · simp only [hm0, ne_eq, not_true_eq_false, if_false, zero_mul, mul_zero,
          sum_const_zero]
      · simp only [hm0, ne_eq, not_false_eq_true, if_true]
    · simp only [hqQ, if_false, mul_zero, zero_mul, sum_const_zero]
  · simp only [hpP, if_false, zero_mul, sum_const_zero]
end Bounty
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_dyadic_prime_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (N kP kM kQ kT : ℕ) (Y R Hlocal : ℝ),
      1 ≤ Y → Real.exp (d*L) ≤ Y → Real.log Y ≤ cLog*L →
      0 ≤ R → 0 < Hlocal → 4096*Real.exp (L^(1/5 : ℝ))*L ≤ Hlocal →
      R ≤ 2*L*Y/Hlocal →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ),
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat
          (dyadicNatBucket (Icc 1 N) kP) (dyadicNatBucket (Icc 1 N) kM)
          (dyadicNatBucket (Icc 1 N) kQ) (dyadicNatBucket (Icc 1 N) kT)
          (fun p => if p ∈ candidatePBand (c*L) g then
            (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
              (χP (p : ZMod qP)*typeIIPhase τP p) else 0)
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
            (χM (n : ZMod qM)*typeIIPhase ν n))
          (fun n => if n ∈ candidateRoughBand c L jStar then
            typeIIPhase σ n*χQ (n : ZMod qQ) else 0)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  classical
  obtain ⟨J,hmain⟩ := exists_actual_retained_prime_cutoff_integral_precision
    hZ hc hq0 hq1 hcLog hd
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨J,?_⟩
  intro jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hsmall,eventually_gt_atTop (0 : ℝ)] with L hdecay hsmallL hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
    N kP kM kQ kT Y R Hlocal hY hYlo hYhi hR hHlocal hwidth hRwidth
    qP qT χP χT τP τT lo hi κM ν qM hqMInst χM hκM hκmax hqM hν
    σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat w hw
  let PP := dyadicNatBucket (Icc 1 N) kP
  let QQ := dyadicNatBucket (Icc 1 N) kQ
  let MM := dyadicNatBucket (Icc 1 N) kM
  let TT := dyadicNatBucket (Icc 1 N) kT
  let a0 := Real.exp (c*L/2^jStar)
  let b0 := Real.exp ((6/5 : ℝ)*c*L/2^jStar)
  let qlo := max a0 (originalDyadicBase kQ)
  let qhi := min b0 (min (N : ℝ) (2*originalDyadicBase kQ))
  let ml := max lo ((2 : ℕ)^kM-1)
  let mh := min hi (min N ((2 : ℕ)^(kM+1)-1))
  let f := ambientPrimeTypeIIAlpha κM L S
  let ps := PP.filter (fun p => p ∈ candidatePBand (c*L) g)
  let qs := roughBand qlo qhi (Real.exp (Real.sqrt L))
  let ms := (Ioc ml mh).filter (fun n => (typeIIRestrict (Ioc ml mh) f n : ℂ) ≠ 0)
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc ml mh) f n : ℂ)*
    (χM (n : ZMod qM)*typeIIPhase ν n)
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have heq (u : ℝ) := actual_dyadic_rational_box_eq N kP kM kQ kT lo hi qRat aRat
    (candidatePBand (c*L) g) a0 b0 (Real.exp (Real.sqrt L))
    (Real.exp_pos _).le (Real.exp_pos _).le f δ
    (fun n => χM (n : ZMod qM)*typeIIPhase ν n) α γ
    (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
      physicalMellinPhase (u+w) (n : ℝ))
  change (∫ u in Set.Icc (-R) R,
    ‖rationalFourBoxKernelSum qRat aRat PP MM QQ TT
      (fun p => if p ∈ candidatePBand (c*L) g then δ p else 0)
      (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν n))
      (fun n => if n ∈ roughBand a0 b0 (Real.exp (Real.sqrt L)) then α n else 0) γ
      (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
        physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A)
  suffices hgoal : (∫ u in Set.Icc (-R) R,
      ‖rationalFourBoxKernelSum qRat aRat ps qs ms TT δ α β γ
        (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
          physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) by
    calc
      _ = (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat ps qs ms TT δ α β γ
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun u =>
            congrArg (fun z : ℂ => ‖z‖^2) (heq u))
      _ ≤ _ := hgoal
  by_cases hex : ∃ p ∈ ps, ∃ z ∈ qs, ∃ m ∈ ms, ∃ n ∈ TT,
      δ p ≠ 0 ∧ α z ≠ 0 ∧ β m ≠ 0 ∧ γ n ≠ 0 ∧
      p*z*m*n ∈ (harmonicCommonSupport Y).image Int.natAbs
  · obtain ⟨p,hp,z,hz,m,hm,n,hn,_,_,_,_,hwindow⟩ := hex
    have hqs : qs = QQ.filter (fun n => n ∈ candidateRoughBand c L jStar) := by
      exact (dyadicNatBucket_Icc_filter_roughBand_eq N kQ a0 b0
        (Real.exp (Real.sqrt L)) (Real.exp_pos _).le (Real.exp_pos _).le).symm
    have hms : ms = MM.filter (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ) ≠ 0) :=
      (dyadicNatBucket_Icc_filter_typeIIRestrict_ne_zero N kM lo hi f).symm
    have hpband : ps ⊆ candidatePBand (c*L) g := fun x hx => (mem_filter.mp hx).2
    have hpP : ps ⊆ PP := filter_subset _ _
    have hQbucket : qs ⊆ QQ := by rw [hqs]; exact filter_subset _ _
    have hmM : ms ⊆ MM := by rw [hms]; exact filter_subset _ _
    have hqband : qs ⊆ candidateRoughBand c L jStar := by
      intro x hx
      exact (mem_filter.mp (hqs ▸ hx)).2
    have hsp : ∀ x ∈ ps, originalDyadicBase kP ≤ (x : ℝ) ∧
        (x : ℝ) ≤ 2*originalDyadicBase kP := by
      intro x hx
      have hx' := hpP hx
      change x ∈ dyadicNatBucket (Icc 1 N) kP at hx'
      rw [dyadicNatBucket_eq_real_interval (Icc 1 N)
        (fun n hn => (mem_Icc.mp hn).1)] at hx'
      exact ⟨(mem_filter.mp hx').2.1.le,(mem_filter.mp hx').2.2⟩
    have hMband : ∀ x ∈ Ioc ml mh, originalDyadicBase kM ≤ (x : ℝ) ∧
        (x : ℝ) ≤ 2*originalDyadicBase kM := by
      intro x hx
      have h := mem_clipped_dyadic_Ioc_real_bounds N kM lo hi x hx
      exact ⟨h.1.le,h.2⟩
    have hTband : ∀ x ∈ TT, (2 : ℝ)^kT ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*(2 : ℝ)^kT := by
      intro x hx
      obtain ⟨hl,hu⟩ := dyadicNatBucket_bounds (Icc 1 N) (fun n hn => (mem_Icc.mp hn).1) hx
      constructor
      · exact_mod_cast hl
      · have hu' : (x : ℝ) ≤ (2 : ℝ)^(kT+1) := by exact_mod_cast hu.le
        simpa only [pow_succ,mul_comm] using hu'
    have hQorder : qlo ≤ qhi := dyadicNatBucket_Icc_roughBand_nonempty_endpoints
      N kQ a0 b0 (Real.exp (Real.sqrt L)) (Real.exp_pos _).le (Real.exp_pos _).le
      ⟨z,by change z ∈ QQ.filter (fun n => n ∈ candidateRoughBand c L jStar); rw [← hqs]; exact hz⟩
    have hPupper := (hsmallL g hg ps (originalDyadicBase kP) hpband ⟨p,hp⟩ hsp).2.2.1
    have hwidthP : 4096*originalDyadicBase kP*L ≤ Hlocal :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPupper (by norm_num)) hL.le).trans hwidth
    have hretained : retainedFourDyadicBox ((harmonicCommonSupport Y).image Int.natAbs)
        N kP kQ kM kT := ⟨p,hpP hp,z,hQbucket hz,m,hmM hm,n,hn,hwindow⟩
    have hprod : ∀ p ∈ ps, ∀ z ∈ qs, ∀ m ∈ ms, ∀ n ∈ TT,
        Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧ ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y := by
      intro p hp z hz m hm n hn
      exact retained_harmonic_four_dyadic_product_bounds (zero_lt_one.trans_le hY)
        hretained (hpP hp) (hQbucket hz) (hmM hm) hn
    have hresult := @hdecay r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
      ps Y (originalDyadicBase kP) R Hlocal hpband hY hYlo hYhi hR hHlocal hwidthP hRwidth hsp
      qP qT χP χT τP τT ml mh TT (originalDyadicBase kM) ((2 : ℝ)^kT)
      (originalDyadicBase_pos kM) (one_le_pow₀ (by norm_num)) hMband hTband
      κM ν qM hqMInst χM hκM hκmax hqM hν
      (originalDyadicBase kQ) qlo qhi σ qQ hqQInst χQ (originalDyadicBase_pos kQ)
      (le_max_right _ _) hQorder (min_le_of_right_le (min_le_right _ _)) hqband hqQ hσ
      ⟨p,hp,z,hz,m,hm,n,hn,hwindow⟩ hprod qRat hqRat0 hqRat aRat w hw
    simpa only [ps,qs,ms,TT,δ,α,β,γ,f,mul_assoc] using hresult
  · have hz (u : ℝ) := rational_cutoff_box_eq_zero_of_no_supported_product
      (zero_lt_one.trans_le hY) qRat aRat ps qs ms TT δ α β γ hex (u+w)
    simp_rw [hz]
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero]
      using (Real.rpow_nonneg hL.le (-A))
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_dyadic_rough_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d γrough vMax ρ : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (N kP kM kQ kT : ℕ) (Y R Hlocal : ℝ),
      1 ≤ Y → Real.exp (d*L) ≤ Y → Real.log Y ≤ cLog*L →
      0 ≤ R → 0 < Hlocal → 4096*Real.exp (L^(1/5 : ℝ))*L ≤ Hlocal →
      R ≤ 2*L*Y/Hlocal →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ),
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat
          (dyadicNatBucket (Icc 1 N) kP) (dyadicNatBucket (Icc 1 N) kM)
          (dyadicNatBucket (Icc 1 N) kQ) (dyadicNatBucket (Icc 1 N) kT)
          (fun p => if p ∈ candidatePBand (c*L) g then
            (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
              (χP (p : ZMod qP)*typeIIPhase τP p) else 0)
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
            (χM (n : ZMod qM)*typeIIPhase ν n))
          (fun n => if n ∈ candidateRoughBand c L jStar then
            typeIIPhase σ n*χQ (n : ZMod qQ) else 0)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  classical
  obtain ⟨J,hmain⟩ := exists_actual_retained_rough_cutoff_integral_precision
    hZ hc hq0 hq1 hcLog hd hγ hv hρ
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨J,?_⟩
  intro jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar A T Tmod Sshift Cmod Sfreq Rmod W
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hsmall,eventually_gt_atTop (0 : ℝ)] with L hdecay hsmallL hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
    N kP kM kQ kT Y R Hlocal hY hYlo hYhi hR hHlocal hwidth hRwidth
    qP qT χP χT τP τT lo hi aM v ν qM hqMInst χM hvM hqM hν
    σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat w hw
  let PP := dyadicNatBucket (Icc 1 N) kP
  let QQ := dyadicNatBucket (Icc 1 N) kQ
  let MM := dyadicNatBucket (Icc 1 N) kM
  let TT := dyadicNatBucket (Icc 1 N) kT
  let a0 := Real.exp (c*L/2^jStar)
  let b0 := Real.exp ((6/5 : ℝ)*c*L/2^jStar)
  let qlo := max a0 (originalDyadicBase kQ)
  let qhi := min b0 (min (N : ℝ) (2*originalDyadicBase kQ))
  let ml := max lo ((2 : ℕ)^kM-1)
  let mh := min hi (min N ((2 : ℕ)^(kM+1)-1))
  let f := ambientRoughIntervalTypeIIAlpha γrough L S aM v
  let ps := PP.filter (fun p => p ∈ candidatePBand (c*L) g)
  let qs := roughBand qlo qhi (Real.exp (Real.sqrt L))
  let ms := (Ioc ml mh).filter (fun n => (typeIIRestrict (Ioc ml mh) f n : ℂ) ≠ 0)
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc ml mh) f n : ℂ)*
    (χM (n : ZMod qM)*typeIIPhase ν n)
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have heq (u : ℝ) := actual_dyadic_rational_box_eq N kP kM kQ kT lo hi qRat aRat
    (candidatePBand (c*L) g) a0 b0 (Real.exp (Real.sqrt L))
    (Real.exp_pos _).le (Real.exp_pos _).le f δ
    (fun n => χM (n : ZMod qM)*typeIIPhase ν n) α γ
    (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
      physicalMellinPhase (u+w) (n : ℝ))
  change (∫ u in Set.Icc (-R) R,
    ‖rationalFourBoxKernelSum qRat aRat PP MM QQ TT
      (fun p => if p ∈ candidatePBand (c*L) g then δ p else 0)
      (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν n))
      (fun n => if n ∈ roughBand a0 b0 (Real.exp (Real.sqrt L)) then α n else 0) γ
      (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
        physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A)
  suffices hgoal : (∫ u in Set.Icc (-R) R,
      ‖rationalFourBoxKernelSum qRat aRat ps qs ms TT δ α β γ
        (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
          physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) by
    calc
      _ = (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat ps qs ms TT δ α β γ
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun u =>
            congrArg (fun z : ℂ => ‖z‖^2) (heq u))
      _ ≤ _ := hgoal
  by_cases hex : ∃ p ∈ ps, ∃ z ∈ qs, ∃ m ∈ ms, ∃ n ∈ TT,
      δ p ≠ 0 ∧ α z ≠ 0 ∧ β m ≠ 0 ∧ γ n ≠ 0 ∧
      p*z*m*n ∈ (harmonicCommonSupport Y).image Int.natAbs
  · obtain ⟨p,hp,z,hz,m,hm,n,hn,_,_,_,_,hwindow⟩ := hex
    have hqs : qs = QQ.filter (fun n => n ∈ candidateRoughBand c L jStar) := by
      exact (dyadicNatBucket_Icc_filter_roughBand_eq N kQ a0 b0
        (Real.exp (Real.sqrt L)) (Real.exp_pos _).le (Real.exp_pos _).le).symm
    have hms : ms = MM.filter (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ) ≠ 0) :=
      (dyadicNatBucket_Icc_filter_typeIIRestrict_ne_zero N kM lo hi f).symm
    have hpband : ps ⊆ candidatePBand (c*L) g := fun x hx => (mem_filter.mp hx).2
    have hpP : ps ⊆ PP := filter_subset _ _
    have hQbucket : qs ⊆ QQ := by rw [hqs]; exact filter_subset _ _
    have hmM : ms ⊆ MM := by rw [hms]; exact filter_subset _ _
    have hqband : qs ⊆ candidateRoughBand c L jStar := by
      intro x hx
      exact (mem_filter.mp (hqs ▸ hx)).2
    have hsp : ∀ x ∈ ps, originalDyadicBase kP ≤ (x : ℝ) ∧
        (x : ℝ) ≤ 2*originalDyadicBase kP := by
      intro x hx
      have hx' := hpP hx
      change x ∈ dyadicNatBucket (Icc 1 N) kP at hx'
      rw [dyadicNatBucket_eq_real_interval (Icc 1 N)
        (fun n hn => (mem_Icc.mp hn).1)] at hx'
      exact ⟨(mem_filter.mp hx').2.1.le,(mem_filter.mp hx').2.2⟩
    have hMband : ∀ x ∈ Ioc ml mh, originalDyadicBase kM ≤ (x : ℝ) ∧
        (x : ℝ) ≤ 2*originalDyadicBase kM := by
      intro x hx
      have h := mem_clipped_dyadic_Ioc_real_bounds N kM lo hi x hx
      exact ⟨h.1.le,h.2⟩
    have hTband : ∀ x ∈ TT, (2 : ℝ)^kT ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*(2 : ℝ)^kT := by
      intro x hx
      obtain ⟨hl,hu⟩ := dyadicNatBucket_bounds (Icc 1 N) (fun n hn => (mem_Icc.mp hn).1) hx
      constructor
      · exact_mod_cast hl
      · have hu' : (x : ℝ) ≤ (2 : ℝ)^(kT+1) := by exact_mod_cast hu.le
        simpa only [pow_succ,mul_comm] using hu'
    have hQorder : qlo ≤ qhi := dyadicNatBucket_Icc_roughBand_nonempty_endpoints
      N kQ a0 b0 (Real.exp (Real.sqrt L)) (Real.exp_pos _).le (Real.exp_pos _).le
      ⟨z,by change z ∈ QQ.filter (fun n => n ∈ candidateRoughBand c L jStar); rw [← hqs]; exact hz⟩
    have hPupper := (hsmallL g hg ps (originalDyadicBase kP) hpband ⟨p,hp⟩ hsp).2.2.1
    have hwidthP : 4096*originalDyadicBase kP*L ≤ Hlocal :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPupper (by norm_num)) hL.le).trans hwidth
    have hretained : retainedFourDyadicBox ((harmonicCommonSupport Y).image Int.natAbs)
        N kP kQ kM kT := ⟨p,hpP hp,z,hQbucket hz,m,hmM hm,n,hn,hwindow⟩
    have hprod : ∀ p ∈ ps, ∀ z ∈ qs, ∀ m ∈ ms, ∀ n ∈ TT,
        Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧ ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y := by
      intro p hp z hz m hm n hn
      exact retained_harmonic_four_dyadic_product_bounds (zero_lt_one.trans_le hY)
        hretained (hpP hp) (hQbucket hz) (hmM hm) hn
    have hresult := @hdecay r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
      ps Y (originalDyadicBase kP) R Hlocal hpband hY hYlo hYhi hR hHlocal hwidthP hRwidth hsp
      qP qT χP χT τP τT ml mh TT (originalDyadicBase kM) ((2 : ℝ)^kT)
      (originalDyadicBase_pos kM) (one_le_pow₀ (by norm_num)) hMband hTband
      aM v ν qM hqMInst χM hvM hqM hν
      (originalDyadicBase kQ) qlo qhi σ qQ hqQInst χQ (originalDyadicBase_pos kQ)
      (le_max_right _ _) hQorder (min_le_of_right_le (min_le_right _ _)) hqband hqQ hσ
      ⟨p,hp,z,hz,m,hm,n,hn,hwindow⟩ hprod qRat hqRat0 hqRat aRat w hw
    simpa only [ps,qs,ms,TT,δ,α,β,γ,f,mul_assoc] using hresult
  · have hz (u : ℝ) := rational_cutoff_box_eq_zero_of_no_supported_product
      (zero_lt_one.trans_le hY) qRat aRat ps qs ms TT δ α β γ hex (u+w)
    simp_rw [hz]
    simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero]
      using (Real.rpow_nonneg hL.le (-A))
end Bounty.WeakZeroFree
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_source_four_dyadic_box_eq_rational
    (N : ℕ) (δ α β γ : ℕ → ℂ) (Y a v : ℝ) (aRat : ℤ) (qRat : ℕ)
    (t : ℝ) (i j k l : ℕ) :
    fourDyadicBoxSum N δ α β γ
      (commonSourceBoxKernel Y a v ((aRat : ℝ)/qRat) t) i j k l =
    rationalFourBoxKernelSum qRat aRat
      (dyadicNatBucket (Icc 1 N) i) (dyadicNatBucket (Icc 1 N) j)
      (dyadicNatBucket (Icc 1 N) k) (dyadicNatBucket (Icc 1 N) l) δ α β γ
      (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
        physicalMellinPhase (t+(-(a+v))) (n : ℝ)) := by
  have ht : t-a-v = t+(-(a+v)) := by ring
  simp only [fourDyadicBoxSum,commonSourceBoxKernel,rationalFourBoxKernelSum,
    fourBoxKernelSum,Complex.ofReal_div,Complex.ofReal_natCast,ht,mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_common_source_four_dyadic_box
    (N : ℕ) (δ α β γ : ℕ → ℂ) (Y a v center : ℝ) (i j k l : ℕ) :
    Continuous (fun t => fourDyadicBoxSum N δ α β γ
      (commonSourceBoxKernel Y a v center t) i j k l) := by
  unfold fourDyadicBoxSum commonSourceBoxKernel physicalMellinPhase
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_source_four_dyadic_box_integrable_norm_sq
    (N : ℕ) (δ α β γ : ℕ → ℂ) (Y a v center R : ℝ) (i j k l : ℕ) :
    Integrable (fun t => ‖fourDyadicBoxSum N δ α β γ
      (commonSourceBoxKernel Y a v center t) i j k l‖^2)
      (volume.restrict {t : ℝ | |t| ≤ R}) := by
  have hset : {t : ℝ | |t| ≤ R} = Set.Icc (-R) R := by
    ext t
    exact (abs_le : |t| ≤ R ↔ -R ≤ t ∧ t ≤ R)
  rw [hset]
  exact ((continuous_common_source_four_dyadic_box N δ α β γ Y a v center i j k l).norm.pow 2).integrableOn_Icc
end Bounty
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_source_fourier_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q d : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 < d) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A E : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (Y H Z a v : ℝ) (F : ℤ → ℂ),
      Real.exp (d*L) ≤ Y → Real.log Y ≤ 6*L →
      4096*Real.exp (L^(1/5 : ℝ))*L ≤ H → H ≤ Real.exp ((d/2)*L) →
      0 < Z → |a| ≤ L^W → |v| ≤ L^W →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ),
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      let δ : ℕ → ℂ := fun p => if p ∈ candidatePBand (c*L) g then
        (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
          (χP (p : ZMod qP)*typeIIPhase τP p) else 0
      let α : ℕ → ℂ := fun n =>
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
          (χM (n : ZMod qM)*typeIIPhase ν n)
      let β : ℕ → ℂ := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
      (∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n = endpointFourConvolution δ α β γ n) →
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E →
      (∫ x in Set.Icc ((aRat : ℝ)/qRat-1/H) ((aRat : ℝ)/qRat+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F) x‖^2)
        ≤ Y*L^(-A) := by
  obtain ⟨J,hmain⟩ := exists_actual_dyadic_prime_cutoff_integral_precision
    (cLog := 6) hZ hc hq0 hq1 (by norm_num) hd
  refine ⟨J,?_⟩
  intro jStar hjStar A E T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨D,hD,hfourier⟩ := eventually_common_source_fourier_of_boxes hd A E
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar D T Tmod Sshift Cmod Sfreq Rmod (W+1)
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hfourier,eventually_ge_atTop (2 : ℝ)] with L hdecay hsource hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
    Y H Z a v F hYlo hYhi hwidth hHupper hZpos ha hv
    qP qT χP χT τP τT lo hi κM ν qM hqMInst χM hκM hκmax hqM hν
    σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat δ α β γ hF hEs
  have hLpos : 0 < L := by linarith
  have hY1 : 1 ≤ Y :=
    (Real.one_le_exp (mul_nonneg hd.le hLpos.le)).trans hYlo
  have hYpos : 0 < Y := zero_lt_one.trans_le hY1
  have hexp : 1 ≤ Real.exp (L^(1/5 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hLpos.le _)
  have hH1 : 1 ≤ H := by
    calc
      1 ≤ 4096*1*2 := by norm_num
      _ ≤ 4096*Real.exp (L^(1/5 : ℝ))*L :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hL (by norm_num) (by positivity)
      _ ≤ H := hwidth
  have hHpos : 0 < H := zero_lt_one.trans_le hH1
  have hw : |-(a+v)| ≤ L^(W+1) := by
    rw [abs_neg,Real.rpow_add hLpos,Real.rpow_one]
    calc
      |a+v| ≤ |a|+|v| := abs_add_le a v
      _ ≤ L^W+L^W := add_le_add ha hv
      _ = L^W*2 := by ring
      _ ≤ L^W*L := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hLpos.le W)
  have hR : 0 ≤ L*Y/H := (div_pos (mul_pos hLpos hYpos) hHpos).le
  have hRwidth : L*Y/H ≤ 2*L*Y/H := by
    calc
      L*Y/H ≤ 2*(L*Y/H) := by linarith
      _ = 2*L*Y/H := by ring
  apply hsource Y H Z a v ((aRat : ℝ)/qRat) F δ α β γ
    hYlo hYhi hH1 hHupper hZpos hF hEs
  · intro i hiIdx j hjIdx k hk l hl hretained
    exact common_source_four_dyadic_box_integrable_norm_sq
      _ δ α β γ Y a v ((aRat : ℝ)/qRat) (L*Y/H) i j k l
  · intro i hiIdx j hjIdx k hk l hl hretained
    let N := ⌈4*Real.exp 2*Y⌉₊
    have hb := @hdecay r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
      N i j k l Y (L*Y/H) H hY1 hYlo hYhi hR hHpos hwidth hRwidth
      qP qT χP χT τP τT lo hi κM ν qM hqMInst χM hκM hκmax hqM hν
      σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat (-(a+v)) hw
    have hset : {t : ℝ | |t| ≤ L*Y/H} = Set.Icc (-(L*Y/H)) (L*Y/H) := by
      ext t
      simp only [Set.mem_ofPred_eq,Set.mem_Icc,abs_le]
    rw [hset]
    calc
      _ = (∫ t in Set.Icc (-(L*Y/H)) (L*Y/H),
        ‖rationalFourBoxKernelSum qRat aRat
          (dyadicNatBucket (Icc 1 N) i) (dyadicNatBucket (Icc 1 N) j)
          (dyadicNatBucket (Icc 1 N) k) (dyadicNatBucket (Icc 1 N) l)
          δ α β γ
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (t+(-(a+v))) (n : ℝ))‖^2) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => congrArg (fun z : ℂ => ‖z‖^2)
            (common_source_four_dyadic_box_eq_rational N δ α β γ Y a v aRat qRat t i j k l))
      _ ≤ L^(-D) := hb
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_source_fourier_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q d γrough vMax ρ : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 0 < d)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A E : ℝ) (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (Y H Z a v : ℝ) (F : ℤ → ℂ),
      Real.exp (d*L) ≤ Y → Real.log Y ≤ 6*L →
      4096*Real.exp (L^(1/5 : ℝ))*L ≤ H → H ≤ Real.exp ((d/2)*L) →
      0 < Z → |a| ≤ L^W → |v| ≤ L^W →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ),
      ∀ (aM vM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      vM ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      let δ : ℕ → ℂ := fun p => if p ∈ candidatePBand (c*L) g then
        (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
          (χP (p : ZMod qP)*typeIIPhase τP p) else 0
      let α : ℕ → ℂ := fun n =>
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
          (χM (n : ZMod qM)*typeIIPhase ν n)
      let β : ℕ → ℂ := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
      (∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n = endpointFourConvolution δ α β γ n) →
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E →
      (∫ x in Set.Icc ((aRat : ℝ)/qRat-1/H) ((aRat : ℝ)/qRat+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F) x‖^2)
        ≤ Y*L^(-A) := by
  obtain ⟨J,hmain⟩ := exists_actual_dyadic_rough_cutoff_integral_precision
    (cLog := 6) hZ hc hq0 hq1 (by norm_num) hd hγ hv hρ
  refine ⟨J,?_⟩
  intro jStar hjStar A E T Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨D,hAD,hsource⟩ := eventually_common_source_fourier_of_boxes hd A E
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar D T Tmod Sshift Cmod Sfreq Rmod (W+1)
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hsource,eventually_ge_atTop (2 : ℝ)] with L hbox hsource hL
  intro r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
    Y H Z a v F hY hlog hwidth hHu hZpos ha hvPhase
    qP qT χP χT τP τT lo hi aM vM ν qM hqMInst χM hvM hqM hν
    σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat δ α β γ hF hEs
  have hLp : 0 < L := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by positivity : 0 ≤ d*L)).trans hY
  have hYp : 0 < Y := zero_lt_one.trans_le hY1
  have hexp : 1 ≤ Real.exp (L^(1/5 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hLp.le _)
  have hH : 1 ≤ H := by
    nlinarith [mul_le_mul_of_nonneg_right hexp hLp.le]
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hR : 0 ≤ L*Y/H := by positivity
  have hRwidth : L*Y/H ≤ 2*L*Y/H := by
    apply div_le_div_of_nonneg_right _ hHp.le
    nlinarith [mul_nonneg hLp.le hYp.le]
  have hw : |-(a+v)| ≤ L^(W+1) := by
    rw [abs_neg,Real.rpow_add hLp,Real.rpow_one]
    have hp : 0 < L^W := Real.rpow_pos_of_pos hLp W
    exact (abs_add_le a v).trans ((add_le_add ha hvPhase).trans (by nlinarith [mul_le_mul_of_nonneg_left hL hp.le]))
  apply hsource Y H Z a v ((aRat : ℝ)/qRat) F δ α β γ hY hlog hH hHu hZpos hF hEs
  · intro kP hkP kM hkM kQ hkQ kT hkT hretained
    exact common_source_four_dyadic_box_integrable_norm_sq
      ⌈4*Real.exp 2*Y⌉₊ δ α β γ Y a v ((aRat : ℝ)/qRat) (L*Y/H) kP kM kQ kT
  · intro kP hkP kM hkM kQ hkQ kT hkT hretained
    have h := @hbox r hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg
      ⌈4*Real.exp 2*Y⌉₊ kP kM kQ kT Y (L*Y/H) H
      hY1 hY hlog hR hHp hwidth hRwidth
      qP qT χP χT τP τT lo hi aM vM ν qM hqMInst χM hvM hqM hν
      σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat (-(a+v)) hw
    have hset : {t : ℝ | |t| ≤ L*Y/H} = Set.Icc (-(L*Y/H)) (L*Y/H) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    rw [hset]
    have heq (t : ℝ) := congrArg (fun z : ℂ => ‖z‖^2)
      (common_source_four_dyadic_box_eq_rational ⌈4*Real.exp 2*Y⌉₊ δ α β γ
        Y a v aRat qRat t kP kM kQ kT)
    exact (le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall heq)) h)
end Bounty.WeakZeroFree
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_selected_source_energy {c : ℝ} (hc : 0 < c)
    (J ell : ℕ) (Cb : ℝ) :
    ∃ E : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin J))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (k : ℕ),
      ell+(cut g).card = k+1 → g ∉ big →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (α θQ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L))) → α n = 0) →
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖θQ n‖ ≤ 1) →
      ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ 6*L → ∀ Z a b v : ℝ,
      let P := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let β := fun n => if n ∈ candidateRoughBand c L jStar then θQ n else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      let F := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g k big b₀
        pool α β γ n.natAbs
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E ∧
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*L^E := by
  classical
  obtain ⟨E,hE⟩ := exists_candidate_harmonic_single_energy hc J ell Cb 0
  refine ⟨E,?_⟩
  filter_upwards [hE,eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L henergy hpool hL
  intro r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀ α θQ hfree hα hθQ
    Y hY hlog Z a b v
  let β : ℕ → ℂ := fun n => if n ∈ candidateRoughBand c L jStar then θQ n else 0
  let γ : ℕ → ℂ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
    take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
  have hβfree (n : ℕ) (hn : ¬ Disjoint n.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) : β n = 0 := by
    have hout : n ∉ candidateRoughBand c L jStar := by
      intro hmem
      exact hn (prime_factors_disjoint_of_rough hpool (mem_filter.mp hmem).2)
    exact if_neg hout
  have hβ (n : ℕ) : ‖β n‖ ≤ 1 := by
    dsimp only [β]
    split_ifs
    · exact hθQ n
    · simp only [norm_zero,zero_le_one]
  have hγ (n : ℕ) : ‖γ n‖ ≤ 1 := by
    dsimp only [γ]
    rw [Complex.norm_conj]
    exact norm_candidate_residual_prime_coefficient_le_one (mul_nonneg hc.le hL)
      hr hj take hkeep (candidateAllocationFourierTwist c L r jStar take ξ)
      (fun slot p hp => (candidate_allocation_fourier_twist_norm c L r jStar take ξ slot
        (Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar slot hp))).le) n
  have h := henergy (candidatePIndices c L) (subset_refl _) cut big g k hk hg b₀ hb₀
    ((candidatePIndices c L).biUnion (candidatePBand (c*L)))
    (fun j p hp => mem_biUnion.mpr ⟨j.val,j.property,hp⟩) α β γ
    hfree hβfree (by simpa only [Real.rpow_zero] using hα)
    (by simpa only [Real.rpow_zero] using hβ)
    (by simpa only [Real.rpow_zero] using hγ) Y hY hlog Z a b v
  exact h.2
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_twisted_source_properties (pool I : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ 1)
    (hfree : ∀ n, f n ≠ 0 → Disjoint n.primeFactors pool)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (ν : ℝ) :
    (∀ n, ‖(typeIIRestrict I f n : ℂ)*(χ (n : ZMod q)*typeIIPhase ν n)‖ ≤ 1) ∧
    (∀ n, ¬ Disjoint n.primeFactors pool →
      (typeIIRestrict I f n : ℂ)*(χ (n : ZMod q)*typeIIPhase ν n) = 0) := by
  constructor
  · intro n
    have hb : ‖(typeIIRestrict I f n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        typeIIRestrict_abs_le zero_le_one (fun n _ => hf n) n
    rw [norm_mul,norm_mul,typeIIPhase_norm,mul_one]
    exact (mul_le_mul hb (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro n hn
    have hz : f n = 0 := by
      by_contra hne
      exact hn (hfree n hne)
    simp only [typeIIRestrict,hz,ite_self,Complex.ofReal_zero,zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_prime_source_factor_properties {c : ℝ} (hc : 0 < c)
    (S : ℝ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ (I : Finset ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) (ν : ℝ),
      (∀ n, ‖(typeIIRestrict I (ambientPrimeTypeIIAlpha κ L S) n : ℂ)*
        (χ (n : ZMod q)*typeIIPhase ν n)‖ ≤ 1) ∧
      (∀ n, ¬ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L))) →
        (typeIIRestrict I (ambientPrimeTypeIIAlpha κ L S) n : ℂ)*
          (χ (n : ZMod q)*typeIIPhase ν n) = 0) := by
  filter_upwards [eventually_balanced_typeII_coefficient_properties S hS,
    eventually_ambient_prime_endpoint_group_free hc S hS] with L hbound hfree
  intro κ hκ hκmax I q χ ν
  exact restricted_twisted_source_properties _ I _
    (fun n => (hbound κ hκ hκmax n).1)
    (fun n hn => (hfree κ hκ hκmax n hn).2) q χ ν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_rough_source_factor_properties {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ S a v : ℝ,
      ∀ (I : Finset ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) (ν : ℝ),
      (∀ n, ‖(typeIIRestrict I (ambientRoughIntervalTypeIIAlpha γ L S a v) n : ℂ)*
        (χ (n : ZMod q)*typeIIPhase ν n)‖ ≤ 1) ∧
      (∀ n, ¬ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L))) →
        (typeIIRestrict I (ambientRoughIntervalTypeIIAlpha γ L S a v) n : ℂ)*
          (χ (n : ZMod q)*typeIIPhase ν n) = 0) := by
  filter_upwards [eventually_ambient_rough_interval_typeII_properties hγ,
    eventually_ambient_rough_endpoint_group_free hc hγ] with L hbound hfree
  intro S a v I q χ ν
  exact restricted_twisted_source_properties _ I _
    (fun n => (hbound S a v n).1)
    (fun n hn => (hfree S a v n hn).2) q χ ν
end Bounty
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
