import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral009

-- Fixed-residue adaptation of SpectralPhysical.
/- The physical skew argument is adapted from the Apache-2.0 DistributionSwitch
   declarations. The physical cutoffs and spectral gain are preserved. -/

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.ClassicalDI.IntervalMean
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial BesselTransform
open SpectralResolution SpectralProbe DIBilinear DIAverage DIMellin PairPrimeMoment
open DistributionSwitch Finset
open scoped Topology ComplexConjugate SchwartzMap FourierTransform

namespace Pascal.Spectral

noncomputable section

def TailBound (η x : ℝ) : Prop :=
    ∀ {D C U V W : ℝ},
      1 ≤ D → D ≤ x ^ (3 : ℕ) → 1 ≤ C → C ≤ x ^ (3 : ℕ) →
      U ≤ x ^ (3 : ℕ) → V ≤ x ^ (3 : ℕ) → W ≤ x ^ (3 : ℕ) →
      ∀ (Us Vs : Finset ℕ+) (F : Finset ℤ),
        (∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U) →
        (∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V) →
        (F.card : ℝ) ≤ 2 * W →
        ∀ B : ℕ+ → ℕ+ → ℤ → ℂ,
          ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
              (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
            ∑ h ∈ DIPoisson.finiteFrequencies
              (secondHRoundHeight (completionHeight η x V C D)),
              DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
                (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
            x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B)

theorem tailBound_eventually {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop, TailBound η x :=
  compact_tail_eventually hη hη₁

def blockFactor (K ρ x U V Q F Ycap : ℝ) (J : ℕ) : ℝ :=
  3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 +
    4 * (J + 1 : ℕ) ^ 2 * K * F *
      (U * V) ^ (5 * ρ) * (1 + Real.log (2 * Ycap)) ^ 2 + x ^ (-180 : ℝ))

set_option maxHeartbeats 2600000 in
private theorem skew_block_bound {η x U V D C Q F E R Z : ℝ}
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
      signedZeroBudget D U V Q E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight η x V C D)) +
        x ^ (-90 : ℝ) * Real.sqrt E := by
  let J := secondHRoundIndex (completionHeight η x V C D)
  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans hU).le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_lt_one.trans_le hV).le (mem_subtype.mp hv)
  have ht := hTail hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans hQ)) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at ht
  have hz := signed_zero_norm_sq_le DICutoff.order (zero_le_one.trans hD)
    (zero_lt_one.trans_le hC) hU.le hV (show 1 ≤ 2 * Q by linarith)
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith)⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW (zero_le_one.trans hQ) w hw).2)
    (fun u v w => B u v w)
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hx0 := zero_lt_one.trans_le hx
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity))
  have hz' := Real.le_sqrt_of_sq_le (hz.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      skewBudget U V D C Q F E Z (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_weighted_bound hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hR hZ hB hW hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht')

set_option maxHeartbeats 2600000 in
private theorem skew_block_square {η x U V D C Q F E R Z : ℝ}
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight η x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let S := skewBudget U V D C Q F E Z (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight η x V C D))
  let Z₀ := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hx0 := zero_lt_one.trans_le hx
  have hb := skew_block_bound hx hTail hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B hF hR hZ hB hW hdiv hY
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hthree : (Z₀ + S + T) ^ 2 ≤ 3 * (Z₀ ^ 2 + S ^ 2 + T ^ 2) := by
    nlinarith [sq_nonneg (Z₀ - S), sq_nonneg (Z₀ - T), sq_nonneg (S - T)]
  have hz : Z₀ ^ 2 = 160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3 * E := by
    have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
    have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    exact Real.sq_sqrt (by positivity)
  have ht : T ^ 2 = x ^ (-180 : ℝ) * E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  exact hs.trans (hthree.trans_eq (by rw [hz, ht]))

set_option maxHeartbeats 2600000 in
private theorem physical_skew_KSq_power {η ρ A x U V D C Q F Ycap E R Z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1/5) (hA : 1 ≤ A)
    (havg : ∀ {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (L ^ (2 : ℕ) / P) P
        (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
        A * L ^ (1 + 5 * ρ) * P)
    (hx : 1 ≤ x) (hTail : TailBound η x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (hYcap : 1 ≤ Ycap)
    (hZ0 : 0 < Z) (hR : 0 < R) (hZ : C ^ 2 * (U * V) ≤ Z ^ 2 * Q * R)
    (hB : DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) ≤ E)
    (hW : WeightedBlock U V Q R E negativeW B)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight η x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ Ycap) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      blockFactor (fullSourceSquareConstant * massConstant A) ρ x U V Q F Ycap
        (secondHRoundIndex (completionHeight η x V C D)) *
          skewKSq U V Q C D Z *
          E := by
  let J := secondHRoundIndex (completionHeight η x V C D)
  let B₀ := (fullSourceSquareConstant * massConstant A) * F * (U * V) ^ (5 * ρ) *
    (1 + Real.log (2 * Ycap)) ^ 2 * skewNonzero U V C D Z * E
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hD0 := zero_lt_one.trans_le hD
  have hC0 := zero_lt_one.trans_le hC
  have hK : 0 ≤ fullSourceSquareConstant * massConstant A := by
    unfold fullSourceSquareConstant massConstant
    positivity [sourceSquareConstant_pos]
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hB
  have hNZ : 0 ≤ skewNonzero U V C D Z := by unfold skewNonzero; positivity
  have hAB : 0 ≤ B₀ := by
    dsimp only [B₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hK (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _))
        (sq_nonneg _)) hNZ) hE
  have hper (j : ℕ) (hj : j ∈ range (J + 1)) :
      (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
        sourceGeometryBudget U V (secondHWindowScale j) Q (Z / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ B₀ := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (skew_square_power hρ hρ₁ hA havg hZ0 hU hV hD0 hC0
      (secondHWindowScale_one_le j) (zero_lt_one.trans_le hQ) hY1
      (hPL j hj) hQL hF hE).trans
    have hlog := Real.log_le_log (show 0 < 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)
      (mul_le_mul_of_nonneg_left (hYhi j hj) (by norm_num : (0 : ℝ) ≤ 2))
    have hsq := pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (2 * sourceWindowY U V C (secondHWindowScale j) Q) by
        linarith [Real.log_nonneg (show 1 ≤ 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)])
      (add_le_add (le_refl (1 : ℝ)) hlog) 2
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ (fullSourceSquareConstant * massConstant A) * F * (U * V) ^ (5 * ρ) *
        skewNonzero U V C D Z * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
          (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) hNZ) hE)
    dsimp only [B₀]
    convert hh using 1 <;> ring
  have hs : skewBudget U V D C Q F E Z hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * B₀ := by
    apply (skewBudget_square U V D C Q F E Z hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1 <;> ring
  have hNZle : skewNonzero U V C D Z ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_right (by positivity)
  have hZle : D ^ 2 * Q * U ≤ skewKSq U V Q C D Z :=
    le_add_of_nonneg_left hNZ
  have hK1 : 1 ≤ skewKSq U V Q C D Z :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hD) hQ) hU.le).trans hZle
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hz := mul_le_mul_of_nonneg_left hZle
    (show 0 ≤ 320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 * E by positivity)
  have hspec := mul_le_mul_of_nonneg_left hNZle
    (show 0 ≤ 4 * (J + 1 : ℕ) ^ 2 * (fullSourceSquareConstant * massConstant A) * F *
      (U * V) ^ (5 * ρ) * (1 + Real.log (2 * Ycap)) ^ 2 * E by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        hK) (by linarith))
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hE)
  have htail := mul_le_mul_of_nonneg_left hK1
    (show 0 ≤ x ^ (-180 : ℝ) * E by
      exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _) hE)
  have hb := skew_block_square hx hTail hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hR hZ hB hW hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [B₀]
    convert hspec using 1 <;> ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [blockFactor]
  convert hh' using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem skew_window_scale {η x B S : ℝ} (hη : 0 ≤ η) (hx : 1 ≤ x) (hB : 0 < B) (hS : 1 ≤ S)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ 15 * x ^ η * S := by
  let Y := completionHeight η x 1 (B * S) B
  have hY : 1 ≤ Y :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx hη)
  have hj' : j ≤ secondHRoundIndex Y := Nat.le_of_lt_succ (mem_range.mp hj)
  have hend : secondHWindowEnd j ≤ secondHRoundHeight Y :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hj')) 1
  have h : (secondHWindowEnd j : ℝ) ≤ 3 * Y :=
    (Nat.cast_le.mpr hend).trans (secondHRoundHeight_bounds hY).2
  have he : Y = 10 * x ^ η * S := by
    dsimp only [Y, completionHeight]
    rw [one_mul, mul_comm B S, mul_div_cancel_right₀ S hB.ne', max_eq_right hS]
  rw [he] at h
  unfold secondHWindowScale
  linarith only [h]

set_option maxHeartbeats 2600000 in
theorem skew_window_geometry {η x U B S W : ℝ}
    (hη : 0 ≤ η) (hx : 1 ≤ x) (hU : 1 ≤ U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ W) (hWU : W ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ B)
    (hUlarge : 15 * x ^ η * S ≤ U)
    {j : ℕ} (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :
    secondHWindowScale j ≤ U ∧
      100 * Real.exp 6 ≤ sourceWindowY U 1 (B * S) (secondHWindowScale j) W ∧
      sourceWindowY U 1 (B * S) (secondHWindowScale j) W ≤ x ^ (3 : ℕ) := by
  let P := secondHWindowScale j
  have hP : 1 ≤ P := secondHWindowScale_one_le j
  have hP' : P ≤ 15 * x ^ η * S := skew_window_scale hη hx (by linarith) hS hj
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hL : 1 ≤ x ^ η * S :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx hη) hS
  refine ⟨hP'.trans hUlarge, ?_, ?_⟩
  · have hs : Real.sqrt (P * W) ≤ 4 * (x ^ η * S) * Real.sqrt U := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h15 : 15 * (x ^ η * S) ≤ 16 * (x ^ η * S) ^ 2 := by
        nlinarith [sq_nonneg (x ^ η * S - 1)]
      calc
        P * W ≤ (15 * (x ^ η * S)) * U := by
          exact mul_le_mul (by simpa only [mul_assoc] using hP') hWU (by positivity) (by positivity)
        _ ≤ (16 * (x ^ η * S) ^ 2) * U := by gcongr
        _ = _ := by simp only [mul_pow, Real.sq_sqrt hU0]; ring
    unfold sourceWindowY
    rw [one_mul]
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt (P * W))).mpr
    calc
      _ ≤ 100 * Real.exp 6 * (2 * 4 * (4 * (x ^ η * S) * Real.sqrt U)) := by
        gcongr
        exact Real.pi_lt_four.le
      _ = (3200 * Real.exp 6 * x ^ η) * S * Real.sqrt U := by ring
      _ ≤ _ := by gcongr
  · have hs : Real.sqrt U ≤ x := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, hUx.trans (by nlinarith)⟩
    have hd : 1 ≤ 2 * Real.pi * Real.sqrt (P * W) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hP hW))
    unfold sourceWindowY
    rw [one_mul]
    calc
      _ ≤ B * S * Real.sqrt U := div_le_self (by positivity) hd
      _ ≤ x * x := mul_le_mul hCx hs (by positivity) (by linarith)
      _ ≤ x ^ (3 : ℕ) := by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

private theorem completionHeight_bound {η x V C D : ℝ}
    (hη : η ≤ 1) (hx : 10 ≤ x) (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    completionHeight η x V C D ≤ x ^ (10 : ℕ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpow : x ^ η ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hη
  have hratio : V * C / D ≤ x ^ (6 : ℕ) := by
    apply (div_le_self (by positivity : 0 ≤ V * C) hD).trans
    convert mul_le_mul hVX hCX (by linarith : 0 ≤ C) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hm : max 1 (V * C / D) ≤ x ^ (6 : ℕ) :=
    max_le (one_le_pow₀ hx1) hratio
  unfold completionHeight
  calc
    _ ≤ x * x * x ^ (6 : ℕ) := mul_le_mul
      (mul_le_mul hx hpow (Real.rpow_nonneg hx0.le _) hx0.le) hm (by positivity) (by positivity)
    _ = x ^ (8 : ℕ) := by ring
    _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)

private theorem logarithm_le_physical_power {ρ x k Z : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hx : 1 ≤ x) (hk : 1 ≤ k) (hk₄ : k ≤ 4)
    (hZ : 1 ≤ Z) (hZX : Z ≤ x ^ (3 : ℕ)) :
    1 + Real.log (k * Z) ≤ (4 / ρ) * x ^ (10 * ρ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hk₀ := zero_lt_one.trans_le hk
  have hkZ := one_le_mul_of_one_le_of_one_le hk hZ
  calc
    _ ≤ ρ⁻¹ * (k*Z)^ρ := one_add_log_le_power hρ hρ₁ hkZ
    _ ≤ ρ⁻¹ * (4 * x ^ (3 : ℕ)) ^ ρ := by gcongr
    _ = ρ⁻¹ * (4 : ℝ)^ρ * x ^ (3 * ρ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
        ← Real.rpow_natCast_mul (zero_le_one.trans hx)]
      norm_num
      ring
    _ ≤ _ := by
      have h4 : (4 : ℝ)^ρ ≤ 4 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hρ₁
      rw [div_eq_mul_inv, mul_comm 4]
      gcongr
      linarith

private theorem completionIndex_le_physical_power {η ρ x V C D : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hx : 10 ≤ x)
    (hV : 1 ≤ V) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ)) :
    ((secondHRoundIndex (completionHeight η x V C D) + 1 : ℕ) : ℝ) ≤
      (4/ρ) * x^(10*ρ) := by
  let Y := completionHeight η x V C D
  have hx₁ : 1 ≤ x := by linarith
  have hY : 1 ≤ Y := (by norm_num : (1 : ℝ) ≤ 2).trans (completionHeight_ge_two hx₁ hη)
  have hY₀ := zero_lt_one.trans_le hY
  have hlog := one_add_log_le_power hρ hρ₁ hY
  have hpow : Y ^ ρ ≤ x ^ (10*ρ) := by
    apply (Real.rpow_le_rpow hY₀.le (completionHeight_bound hη₁ hx hV hC hD hVX hCX) hρ.le).trans_eq
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hx₁)]
    norm_num
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  calc
    _ ≤ 1 + 2 * Real.log Y := secondHRoundIndex_log_bound hY
    _ ≤ 2 * (ρ⁻¹ * Y ^ ρ) := by linarith
    _ ≤ 2 * (ρ⁻¹ * x ^ (10*ρ)) := by gcongr
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith only [show 0 ≤ ρ⁻¹ * x^(10*ρ) by positivity]

set_option maxHeartbeats 2600000 in
private theorem factor_bound {η ρ K x U V D C Q F Ycap : ℝ}
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hK : 0 ≤ K) (hx : 10 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 1 ≤ Q) (hY : 1 ≤ Ycap) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hF : 1 ≤ F) (hFX : F ≤ x^ρ) (hUX : U ≤ x ^ (3 : ℕ))
    (hVX : V ≤ x ^ (3 : ℕ)) (hCX : C ≤ x ^ (3 : ℕ))
    (hQX : Q ≤ x ^ (3 : ℕ)) (hYX : Ycap ≤ x ^ (3 : ℕ)) :
    blockFactor K ρ x U V Q F Ycap (secondHRoundIndex (completionHeight η x V C D)) ≤
      (3 * (320000 * (4/ρ)^6 + 4 * K * (4/ρ)^4 + 1)) * x ^ (71*ρ) := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hp : 0 ≤ x ^ (10*ρ) := by positivity
  have hq := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 2 by norm_num)
    (by norm_num) hQ hQX
  have hv := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 4 by norm_num)
    (by norm_num) hV hVX
  have hy := logarithm_le_physical_power hρ hρ₁ hx₁ (show (1:ℝ) ≤ 2 by norm_num)
    (by norm_num) hY hYX
  have hJ := completionIndex_le_physical_power hη hη₁ hρ hρ₁ hx hV hC hD hVX hCX
  have hq₀ : 0 ≤ 1 + Real.log (2*Q) := by linarith [Real.log_nonneg (show 1 ≤ 2*Q by linarith)]
  have hv₀ : 0 ≤ 1 + Real.log (4*V) := by linarith [Real.log_nonneg (show 1 ≤ 4*V by linarith)]
  have hy₀ : 0 ≤ 1 + Real.log (2*Ycap) := by linarith [Real.log_nonneg (show 1 ≤ 2*Ycap by linarith)]
  have hUV : (U*V)^(5*ρ) ≤ x^(30*ρ) := by
    have hh : U*V ≤ x ^ (6 : ℕ) := by
      convert mul_le_mul hUX hVX (by linarith : 0 ≤ V) (pow_nonneg hx₀.le 3) using 1 <;> ring
    apply (Real.rpow_le_rpow (by positivity) hh (by positivity)).trans_eq
    rw [← Real.rpow_natCast_mul hx₀.le]
    norm_num
    ring
  have htail : x ^ (-180 : ℝ) ≤ x^(71*ρ) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  let Z := (4/ρ) * x^(10*ρ)
  have hregular : 320000 * (1 + Real.log (2*Q))^3 * (1 + Real.log (4*V))^3 ≤
      320000 * (4/ρ)^6 * x^(71*ρ) := by
    calc
      _ ≤ 320000 * Z^3 * Z^3 := by gcongr
      _ = 320000 * (4/ρ)^6 * x^(60*ρ) := by
        dsimp [Z]
        rw [mul_pow]
        have he : (x^(10*ρ))^3 * (x^(10*ρ))^3 = x^(60*ρ) := by
          rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
      _ ≤ _ := by gcongr; linarith
  have hspec : 4 * (secondHRoundIndex (completionHeight η x V C D) + 1 : ℕ)^2 * K * F *
      (U*V)^(5*ρ) * (1 + Real.log (2*Ycap))^2 ≤
        4 * K * (4/ρ)^4 * x^(71*ρ) := by
    calc
      _ ≤ 4 * Z^2 * K * x^ρ * x^(30*ρ) * Z^2 := by gcongr
      _ = _ := by
        dsimp [Z]
        have he : (x^(10*ρ))^2 * x^ρ * x^(30*ρ) * (x^(10*ρ))^2 = x^(71*ρ) := by
          rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
            ← Real.rpow_add hx₀]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
  unfold blockFactor
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hregular hspec) htail)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

def PhysicalSpectralInput (η σ x : ℝ) : Prop :=
    ∀ {U B S W E R Y : ℝ},
      1 < U → 1 ≤ B → 1 ≤ S →
      1 ≤ W → W ≤ U → U ≤ x → B * S ≤ x →
      3200 * Real.exp 6 * x ^ η ≤ B → 15 * x ^ η * S ≤ U →
      0 < R → 0 < Y → Y * U ≤ W * R →
      ∀ (negative : Bool) (b : ℕ → ℕ → ℤ → ℂ),
        DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
          (sharedShortSignedWindow negative W) (fun u v w => b u v w) ≤ E →
        WeightedBlock U 1 W R E negative b →
        ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) B (B * S) (typeISecondWindowPNats U)
            (typeISecondWindowPNats 1) (sharedShortSignedWindow negative W)
            (typeISecondCompactPNats (B * S)) (fun u v w => b u v w)‖ ^ 2 ≤
          x ^ σ * skewKSq U 1 W (B * S) B (B * S / Real.sqrt Y) * E

set_option maxHeartbeats 3000000 in
theorem physical_skew_block_single_eventually {η σ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hσ : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, PhysicalSpectralInput η σ x := by
  let ρ := min (σ/100) (1/100 : ℝ)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ ≤ 1/5 := (min_le_right _ _).trans (by norm_num)
  have hρσ : 71*ρ < σ := by
    have h := min_le_left (σ/100) (1/100 : ℝ)
    change ρ ≤ σ/100 at h
    linarith
  obtain ⟨A,hA,havg⟩ := interval_average_power hρ hρ₁
  let K := fullSourceSquareConstant * massConstant A
  have hK : 0 ≤ K := by
    dsimp [K, fullSourceSquareConstant, massConstant]
    positivity [sourceSquareConstant_pos]
  let A₀ := 3 * (320000 * (4/ρ)^6 + 4 * K * (4/ρ)^4 + 1)
  filter_upwards [eventually_ge_atTop (10 : ℝ), tailBound_eventually hη hη₁,
    divisor_dyadic_eventually hρ, constant_mul_rpow_eventually A₀ hρσ]
    with x hx htail hdiv hpay
  intro U B S W E R Y hU hB hS hW hWU hUx hCx hBlarge hUlarge hR hY hYheight negative b hMass hColumn
  have hx₁ : 1 ≤ x := by linarith
  have hx₃ : x ≤ x ^ (3 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 3)
  have hx₃₁ : 1 ≤ x ^ (3 : ℕ) := hx₁.trans hx₃
  have hC := one_le_mul_of_one_le_of_one_le hB hS
  have hBX : B ≤ x := (le_mul_of_one_le_right (by linarith) hS).trans hCx
  have hWX := hWU.trans hUx
  have hZ₀ : 0 < B*S / Real.sqrt Y := by positivity
  have hlevel : 4 * (U * 1) ≤ x ^ (3 : ℕ) := by
    rw [mul_one]
    have h4 : 4 ≤ x ^ (2 : ℕ) := by nlinarith
    calc
      4 * U ≤ 4 * x := by gcongr
      _ ≤ x ^ (2 : ℕ) * x := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hx₁)
      _ = _ := by ring
  have hdiv' (l : ℕ+) (_hlow : U * 1 ≤ (l : ℝ)) (hhigh : (l : ℝ) ≤ 4 * (U * 1)) :
      ((l : ℕ).divisors.card : ℝ) ≤ x^ρ := hdiv l l.pos (hhigh.trans hlevel)
  have hgeom {j : ℕ}
      (hj : j ∈ range (secondHRoundIndex (completionHeight η x 1 (B * S) B) + 1)) :=
    skew_window_geometry hη.le hx₁ hU.le hB hS hW hWU hUx hCx hBlarge hUlarge hj
  have hb := physical_skew_KSq_power hρ hρ₁ hA havg hx₁ htail hU le_rfl hW
    (by simpa only [mul_one] using hWU) hB (hBX.trans hx₃) hC (hCx.trans hx₃)
    (hUx.trans hx₃) hx₃₁ (hWX.trans hx₃) negative b
    (Real.one_le_rpow hx₁ hρ.le) hx₃₁ hZ₀ hR
    (skew_height_condition (zero_lt_one.trans hU) hY hYheight) hMass hColumn hdiv'
    (fun _ hj => by simpa only [mul_one] using (hgeom hj).1)
    (fun _ hj => (hgeom hj).2.1) (fun _ hj => (hgeom hj).2.2)
  have hF := Real.one_le_rpow hx₁ hρ.le
  have hfactor := (factor_bound hη.le hη₁ hρ (by linarith) hK hx hU.le le_rfl hW hx₃₁ hC hB
    hF le_rfl (hUx.trans hx₃) hx₃₁ (hCx.trans hx₃) (hWX.trans hx₃) le_rfl).trans hpay
  have hKSq := skewKSq_nonneg (by linarith : 0 ≤ U) (by norm_num : (0:ℝ) ≤ 1)
    (zero_le_one.trans hW) (zero_le_one.trans hC) (zero_le_one.trans hB) hZ₀.le
  have hE : 0 ≤ E := (DITail.coefficientMass_nonneg _ _ _ _).trans hMass
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hKSq) hE)

end

end Pascal.Spectral
