import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral010
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDoubleFinal

-- Fixed-residue adaptation of SpectralDouble.
/- The positive-frequency estimate is adapted from DistributionSwitch.Double,
   Apache-2.0. The spectral input and the final small-power payment are free. -/

open Filter Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.PairPrimeMoment TwinSwitch.Disp Finset
open TwinSwitch.ETwo (diWindow)
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double

namespace Pascal.Spectral

noncomputable section

structure Ready (x margin η : ℝ) : Prop where
  margin_pos : 0 < margin
  large : 10^8 ≤ x
  divisor : ∀ n : ℕ, (n:ℝ) ≤ x^(12:ℕ) → (n.divisors.card:ℝ) ≤ x^(margin/10000)
  log : ∀ Z : ℝ, 1 ≤ Z → Z ≤ x →
    absorbConstant*(1+Real.log (2*Z)+Real.log (x^2)) ≤ x^(3*(margin/10000))
  spectral : PhysicalSpectralInput η (margin/10000) x

theorem eventually_ready {margin η : ℝ} (hm : 0 < margin) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop, Ready x margin η := by
  have h : 0 < margin/10000 := by positivity
  filter_upwards [eventually_ge_atTop ((10:ℝ)^8), eventual_tau h, eventually_absorb_log h,
    physical_skew_block_single_eventually hη hη₁ h] with x hx hd hl hs
  exact ⟨hm,hx,hd,hl,hs⟩

set_option maxHeartbeats 2600000 in
theorem positive_bound {η σ x U B S G L P D A T R Y Z : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Params a G L H P D T V)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hω : |ω| * (H:ℝ) ≤ A)
    (hx : 1 ≤ x) (hspec : PhysicalSpectralInput η σ x)
    (hU : 1 < U) (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hW : 1 ≤ (a:ℝ)*P) (hWU : (a:ℝ)*P ≤ U)
    (hUx : U ≤ x) (hCx : B * S ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ B)
    (hUlarge : 15 * x ^ η * S ≤ U)
    (hR : 1 ≤ R) (hY : 0 < Y) (hYheight : Y * U ≤ (a:ℝ)*P * R)
    (hcase : ((a:ℝ)*R ≤ G*L ∧ Z = 1) ∨
        (R ≤ G*L ∧ (H:ℝ) ≤ 8*L ∧ L ≤ P ∧ Z = 1+a/(H:ℝ))) :
    ‖positiveBlock B (B*S) P a H ω V w‖^2 ≤
      Threshold.spectralConstant * x ^ σ *
        skewKSq U 1 (a*P) (B*S) B (B*S / Real.sqrt Y) *
        (T^2*(columnBudget G L H P D A positiveBudget T R * Z)) := by
  let X := fun p : Triple => polarColumn a (positiveFreq H) (positiveFreq H)
    p.2.1 p.2.2 H (a*P) ω (-ω) positiveBand positiveBand
  let E := T^2*(columnBudget G L H P D A positiveBudget T R * Z)
  obtain ⟨hφ,hψ⟩ := positiveBand_shorts (by exact_mod_cast b.short : 1 ≤ H) hω
  have hcluster : WeightedBlock U 1 (a*P) R E false (unitColumn (cluster V w X)) ∧
      DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
        (sharedShortSignedWindow false (a*P))
        (fun u v n => unitColumn (cluster V w X) u v n) ≤ E := by
    unfold E
    rcases hcase with ⟨hy,hz⟩ | ⟨hy,hHL,hPL,hz⟩
    · rw [hz,mul_one]
      exact cluster_single b hR hy w hV hw hA hφ hψ
        (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
    · rw [hz]
      exact cluster_double b hR hy hHL hPL w hV hw hA hφ hψ
        (fun _ _ => positiveBand_size _) (fun _ _ => positiveBand_size _) positiveBand_zero
  have hh := hspec hU hB hS hW hWU hUx hCx hBlarge hUlarge
    (zero_lt_one.trans_le hR) hY hYheight false (unitColumn (cluster V w X)) hcluster.2 hcluster.1
  rw [unit_block (zero_lt_one.trans_le hB),cluster_skew X hV] at hh
  have hcost : 0 ≤ skewKSq U 1 (a*P) (B*S) B (B*S / Real.sqrt Y) :=
    skewKSq_nonneg (by linarith) (by norm_num) (by linarith) (by positivity) (by linarith) (by positivity)
  have hE : 0 ≤ E :=
    (DITail.coefficientMass_nonneg (typeISecondWindowPNats U) (typeISecondWindowPNats 1)
      (sharedShortSignedWindow false (a*P))
      (fun u v n => unitColumn (cluster V w X) u v n)).trans hcluster.2
  have hconstant : 1 ≤ Threshold.spectralConstant := by
    unfold Threshold.spectralConstant
    exact Real.one_le_rpow (by norm_num) (by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hx) σ) hconstant) hcost) hE)

set_option maxHeartbeats 2600000 in
theorem positive_selected {η₀ σ x U B S S' G L P D A T F F₀ H₀ t δ η : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Params a (t*G) L H P D T V)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hA : 1 ≤ A) (hω : |ω| * (H:ℝ) ≤ A)
    (hx : 1 ≤ x) (hspec : PhysicalSpectralInput η₀ σ x)
    (hU : 1 < U) (hB : 1 ≤ B) (hS' : 1 ≤ S') (hCS : S' ≤ t*S)
    (hW : 1 ≤ (a:ℝ)*P) (hWU : (a:ℝ)*P ≤ U) (hW₀ : (a:ℝ)*P ≤ (t*S)*L)
    (hUx : U ≤ x) (hCx : B*S' ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η₀ ≤ B)
    (hUlarge : 15 * x ^ η₀ * S' ≤ U)
    (hUcap : U ≤ 2*((t*S)*L))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G)
    (ha : F ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ 4*t*F)
    (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : F₀ ≤ H₀)
    (hS : 1 ≤ S) (hGL : G*L = S) (hFS : F₀*H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x^(2*η)) (hηδ : η ≤ δ/2)
    (hpressure : F₀*H₀*Real.sqrt S/B ≤ x^(-δ/2)) :
    F * ‖positiveBlock B (B*S') P a H ω V w‖ ≤
      Real.sqrt (12*(2^2*positiveCost t (t*G) L D A T)*Threshold.spectralConstant) *
        (B^2*S^3) * x^((σ + (14*η-δ/2))/2) := by
  have hGL' : (t*G)*L = t*S := by rw [mul_assoc,hGL]
  obtain ⟨R,Y₀,Z,h⟩ := choose_spectral (U:=U) b hF ha (by rw [hGL']; exact hUcap)
  have hheight := h.height
  have hY : 0 < Y₀/2 := half_pos h.ypos
  have hphys := positive_bound b hV hw hA hω hx hspec hU hB hS' hW hWU hUx hCx
    hBlarge hUlarge h.rmin hY hheight h.branch
  obtain ⟨hE,hpay⟩ := positive_payment b ht hF hA ha' h.rmin h.rmax h.zmin h.zmax
  have hH := b.short
  have hK := positiveCost_nonneg ht (show 1 ≤ (t*G)*L by
    rw [hGL']; exact one_le_mul_of_one_le_of_one_le ht hS) b.d_one hA b.t_one
  have hgain := h.gain
  rw [hGL'] at hgain
  exact wFour_scaled_fixed_norm hx (zero_lt_one.trans_le hB) (by positivity)
    (mul_le_mul_of_nonneg_left hCS (by positivity)) hF hFtop hG (by positivity) hH₀ hF₀
    b.long hS hGL hFS ht htx hηδ hpressure b.p_pos.le b.width (zero_le_one.trans hW)
    hW₀ hY h.ypos hE hK (zero_lt_one.trans hU).le (by norm_num : (1:ℝ) ≤ 2)
    hUcap (by linarith [h.ypos]) hpay hgain (norm_nonneg _) hphys

set_option maxHeartbeats 2600000 in
theorem Ready.pay {x margin η B G L S t F : ℝ} {z : ℂ}
    (b : Ready x margin η) (ht : 1 ≤ t) (htx : t ≤ x^(2*(margin/10000)))
    (hS : 1 ≤ S) (hGL : G*L = S) (htS : t*S ≤ x)
    (he : F*‖z‖ ≤
      Real.sqrt (12*(2^2*positiveCost t (t*G) L (x^2) (12*dispY x margin)
        (x^(margin/10000)))*Threshold.spectralConstant) *
        (B^2*S^3) * x^(((margin/10000) +
          (14*(margin/10000)-(17*margin/20)/2))/2)) :
    F*‖z‖ ≤ (B^2*S^3)*x^(-(margin*15/100)) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have hm : 0 < margin := b.margin_pos
  have hGL' : t*G*L = t*S := by rw [mul_assoc,hGL]
  have hmin : 1 ≤ t*G*L := hGL'.symm ▸ one_le_mul_of_one_le_of_one_le ht hS
  have hq := pay_sqrt hx hm ht htx hmin (b.log _ hmin (hGL'.trans_le htS))
  apply he.trans
  calc
    _ ≤ x^(306*(margin/10000)) * (B^2*S^3) *
        x^(((margin/10000)+(14*(margin/10000)-(17*margin/20)/2))/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_comm _ (B^2*S^3),mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hx)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith :
          306*(margin/10000) + ((margin/10000)+(14*(margin/10000)-(17*margin/20)/2))/2 ≤
            -(margin*15/100))) (by positivity)

set_option maxHeartbeats 2600000 in
theorem positive_final {η x margin U B S S' G L P F F₀ H₀ t : ℝ}
    {a H : ℕ} {ω : ℝ} {V : Finset Triple} {w : Triple → ℂ}
    (b : Ready x margin η)
    (hbox : ∀ p ∈ V, TripleBox (t*G) L p)
    (hcop : ∀ p ∈ V, p.2.1.Coprime p.2.2)
    (hV : ∀ p ∈ V, level p ∈ diWindow U) (hw : ∀ p ∈ V, ‖w p‖ ≤ 1)
    (hω : |ω| * (H:ℝ) ≤ 12*dispY x margin)
    (hU : 1 < U) (hB : 1 ≤ B) (hS' : 1 ≤ S') (hCS : S' ≤ t*S)
    (hW : 1 ≤ (a:ℝ)*P)
    (hUx : U ≤ x) (hCx : B*S' ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ B)
    (hUlarge : 15 * x ^ η * S' ≤ U)
    (hUlo : t*S*L/2 ≤ U) (hUcap : U ≤ 2*(t*S*L))
    (hF : 1 ≤ F) (hFtop : F ≤ F₀) (hG : 1 ≤ G) (hL : 1 ≤ L)
    (ha : F ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ 4*t*F)
    (hH : 1 ≤ H) (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : F₀ ≤ H₀)
    (hS : 1 ≤ S) (hGL : G*L = S) (hFS : 128*F₀*H₀ ≤ S)
    (ht : 1 ≤ t) (htx : t ≤ x^(2*(margin/10000))) (htS : t*S ≤ x)
    (hP : 0 < P) (hPH : P ≤ 16*(H:ℝ)*L)
    (hpressure : F₀*H₀*Real.sqrt S/B ≤ x^(-17*margin/40)) :
    F * ‖positiveBlock B (B*S') P a H ω V w‖ ≤ (B^2*S^3)*x^(-(margin*15/100)) := by
  have hm : 0 < margin := b.margin_pos
  have hx : 1 ≤ x := by linarith [b.large]
  obtain ⟨hsmall,hheight,hW₀⟩ := frequency_bounds ht hL hP hPH hF hFtop ha' hH₀ hF₀ hFS
  have hWU := hW₀.trans hUlo
  have hW₀' : (a:ℝ)*P ≤ t*S*L := hW₀.trans (half_le_self (by positivity))
  have hh : (t*G)*L = t*S := by rw [mul_assoc,hGL]
  have hLx : L ≤ x := by
    have htG := one_le_mul_of_one_le_of_one_le ht hG
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ L) htG).trans (hh.trans_le htS)
  have hbp := params_of_box b.large (by positivity : 0 < margin/10000)
    (Nat.cast_pos.mp ((zero_lt_one.trans_le hF).trans_le ha)) (by positivity : 0 < t*G) hL
    (by exact_mod_cast hH : (1:ℝ) ≤ H) hP (hh.trans_le htS) hLx (hWU.trans hUx)
    (hsmall.trans_eq hh.symm) (hheight.trans_eq hh.symm) hPH b.divisor hbox hcop
  have hY : 1 ≤ dispY x margin := Real.one_le_rpow hx (by positivity)
  have hA : 1 ≤ 12*dispY x margin := by linarith
  have hFS' : F₀*H₀ ≤ S := by
    have hf := hF.trans hFtop
    have hh' := hf.trans hF₀
    linarith [show 0 ≤ F₀*H₀ by positivity]
  apply b.pay ht htx hS hGL htS
  exact positive_selected hbp hV hw hA hω hx b.spectral hU hB hS' hCS hW hWU hW₀'
    hUx hCx hBlarge hUlarge hUcap hF hFtop hG ha ha' hH₀ hF₀ hS hGL hFS' ht htx
    (by linarith : margin/10000 ≤ (17*margin/20)/2)
    (by rwa [show -(17*margin/20)/2 = -17*margin/40 by ring])

end

end Pascal.Spectral
