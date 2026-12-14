import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral010
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchCross

section PsLibPSpectral017Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral017
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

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

end PsLibPSpectral017Scope

section PsLibPSpectral022Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral022
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of SpectralCross, SpectralWFour, SpectralGeometry.
section SourceSpectralCross

/- The block and summation estimates are adapted from the Apache-2.0
   DistributionSwitch.Cross development. -/

open Erdos287 Erdos287.ClassicalDI Finset TwinSwitch.Disp
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Cross
open scoped Classical

namespace Pascal.Spectral

noncomputable section

set_option maxHeartbeats 2600000 in
theorem frame {η x : ℝ} {t S i : ℕ} {k : Fin 3}
    (hη : 0 ≤ η) (hx : 1 ≤ x) (hS : 0 < S)
    (ht : 60*x^η ≤ t)
    (htop : 2*(t:ℝ)*S*S ≤ x) :
    let U := wFourUScale (uBase S t i) k
    1 < U ∧ U ≤ x ∧ 15*x^η*(2*S) ≤ U ∧
    U ≤ 2*uBase S t i ∧ (t:ℝ)*S ≤ x := by
  have h₁ : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have h₂ : 1 ≤ x^η := Real.one_le_rpow hx hη
  have h₃ := length_ge S i
  have hpos : 0 ≤ uBase S t i := by unfold uBase; positivity
  obtain ⟨hlo,hhi⟩ := wFourUScale_caps hpos k
  have a : 15*x^η*(2*S) ≤ uBase S t i / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ = 60*x^η*S := by ring
      _ ≤ (t:ℝ)*S := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  have b : 2*uBase S t i ≤ x := by
    unfold uBase
    rw [← mul_assoc,← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (length_le hS i) (by positivity)) htop
  have c : 1 < 15*x^η*(2*S) := by
    have := one_le_mul_of_one_le_of_one_le h₂ h₁
    linarith
  exact ⟨c.trans_le (a.trans hlo), hhi.trans b, a.trans hlo, hhi,
    (le_mul_of_one_le_right (by positivity) h₃).trans ((by linarith : uBase S t i ≤ 2*uBase S t i).trans b)⟩

set_option maxHeartbeats 2600000 in
theorem unit_cost {N Q S H t f m : ℕ} {η x μ B S' H₀ ω : ℝ} {v : ℕ → ℂ}
    (hη : 0 ≤ η) (b : Ready x μ η) (hS : 0 < S) (hH : 0 < H)
    (hB : 1 ≤ B) (hC : B*(2*S) ≤ x)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ B)
    (hH₀ : 16*(H:ℝ) ≤ H₀) (hF₀ : 2*(N:ℝ)/Q ≤ H₀)
    (hFS : 128*(2*(N:ℝ)/Q)*H₀ ≤ S)
    (hpressure : (2*(N:ℝ)/Q)*H₀*Real.sqrt S/B ≤ x^(-17*μ/40))
    (ht : 60*x^η ≤ t) (htx : (t:ℝ) ≤ x^(2*(μ/10000)))
    (htop : 2*(t:ℝ)*S*S ≤ x)
    (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hω : |ω| * (H:ℝ) ≤ 12*dispY x μ)
    (hf : f ∈ wFourFBlock (2*N/Q) m) (hS' : 1 ≤ S') (hS₂ : S' ≤ 2*S)
    (i j : ℕ) (k : Fin 3) :
    (2:ℝ)^m * cost S H B ω v (B*S') t f i j k ≤
      2 * ((B^2*S^3)*x^(-(μ*15/100))) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have h1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη
  have ht' : 2 ≤ (t:ℝ) := by linarith
  have ht₀ : 0 < t := Nat.cast_pos.mp (by linarith : (0:ℝ) < t)
  have hS₀ : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  unfold cost
  split
  · rename_i hj
    obtain ⟨hf',hF,hFtop,ha,ha'⟩ := factor_bounds ht₀ hf
    obtain ⟨hU,hUx,hUlarge,hUcap,htS⟩ := frame (i:=i) (k:=k) hη hx hS ht htop
    have hUlo := (wFourUScale_caps (show 0 ≤ uBase S t i by
      have hl := length_ge S i
      unfold uBase; positivity) k).1
    have hW := (frequency_fits (S:=S) (t:=t) (i:=i) (a:=2*f*t) k
      (by have := Nat.mul_pos hf' ht₀; rw [mul_assoc]; omega)
      (ha'.trans (mul_le_mul_of_nonneg_left hFtop (by positivity))) hH₀
      (zero_le_one.trans (hF.trans hFtop)) hFS hj).1
    have hCS : S' ≤ (t:ℝ)*S := hS₂.trans (by gcongr)
    have hpaid : (2:ℝ)^m * ‖block S H B (B*S') ω v t f i j k‖ ≤
        (B^2*S^3)*x^(-(μ*15/100)) :=
      positive_final (V := cell S t i k) (w:=sideWeight t v) (H:=H)
        (a:=2*f*t) (t:=(t:ℝ)) (G:=gScale S i) (L:=lengthScale S i) b
        (fun _ hp => (cell_box hS ht₀ hp).1) (fun _ hp => (cell_box hS ht₀ hp).2)
        (fun _ hp => cell_window hS ht₀ hp)
        (fun _ hp => sideWeight_le ht₀ hv (cell_image hp)) hω
        hU hB hS' hCS hW hUx ((mul_le_mul_of_nonneg_left hS₂ (by positivity)).trans hC)
        hBlarge ((mul_le_mul_of_nonneg_left hS₂ (by positivity)).trans hUlarge)
        hUlo hUcap hF hFtop (scale_ge hS i) (length_ge S i) ha ha' hH hH₀ hF₀
        hS₀ (gl_eq hS i) hFS (by linarith) htx htS (bandScale_pos j) hj hpressure
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hpaid (by norm_num)
  · rw [mul_zero]
    positivity

set_option maxHeartbeats 2600000 in
theorem fixed_sum {N Q R S H J : ℕ} {η x μ ω E H₀ : ℝ} (hη : 0 ≤ η) (b : Ready x μ η)
    (hBlarge : 3200 * Real.exp 6 * x ^ η ≤ (N:ℝ)*R)
    (hfreq : 16*(H:ℝ) ≤ H₀) (hfactor : 2*(N:ℝ)/Q ≤ H₀)
    (hsmall : 128*(2*(N:ℝ)/Q)*H₀ ≤ S)
    (hpressure : (2*(N:ℝ)/Q)*H₀*Real.sqrt S/((N:ℝ)*R) ≤ x^(-17*μ/40))
    (hN : 0 < N) (hR : 0 < R) (hS : 0 < S) (hH : 0 < H)
    (T : Finset ℕ)
    (hp : ∀ t ∈ T, (2*(t:ℝ)*S*S ≤ x) ∧ (60*x^η ≤ t) ∧
        (2*((N:ℝ)*R*S) ≤ x) ∧ (t:ℝ) ≤ x^(2*(μ/10000)))
    (hT : ∀ c ∈ Icc (N*R*S) (8*(N*R*S)), ∃ t ∈ T, t.Coprime c)
    (hJ : 16*(H:ℝ)*S ≤ ((3:ℝ)/2)^J)
    (v : ℕ → ℂ) (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) (hω : |ω| * (H:ℝ) ≤ 12*dispY x μ)
    (hdiag : (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
      (diag N R S H ω v ((N*R*S:ℕ):ℝ) t f +
        diag N R S H ω v ((2*(N*R*S):ℕ):ℝ) t f)) ≤ E) :
    wFour N Q R S (positiveFreq H) v (positiveFreqWeight H ω) ≤ E +
      6*(T.card:ℝ)*(Nat.log 2 (2*N/Q) + 1:ℕ)*(Nat.log 2 (2*S) + 1:ℕ)*J*
        2*((N:ℝ)^2*R^2*S^3*x^(-(μ*15/100))) := by
  have hx : 1 ≤ x := by linarith [b.large]
  have hx₀ := zero_lt_one.trans_le hx
  have hb : 1 ≤ (N:ℝ)*R := by exact_mod_cast Nat.mul_pos hN hR
  have hs : 1 ≤ (S:ℝ) := by exact_mod_cast hS
  have hpos (t : ℕ) (ht : t ∈ T) : 0 < t := by
    have h := (hp t ht).2.1
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)
  have h := wFour_le_diagonal_blocks (Q:=Q) hN hR hS T (grid S) (range J) hT
    (positiveFreq H) v (positiveFreqWeight H ω)
    (diag N R S H ω v) (cost S H ((N*R:ℕ):ℝ) ω v)
    (A:=2*((((N:ℝ)*R)^2*S^3)*x^(-(μ*15/100)))) (by positivity)
    (fun f hf t ht C _ => smooth_le_blocks hS (hpos t ht) (mem_Icc.mp hf).1 hJ _ _ _ _)
    hdiag
  have hm : ∀ m ∈ range (Nat.log 2 (2*N/Q)+1), ∀ f ∈ wFourFBlock (2*N/Q) m,
      ∀ t ∈ T, ∀ C ∈ ({((N*R*S:ℕ):ℝ), ((2*(N*R*S):ℕ):ℝ)} : Finset ℝ),
      ∀ i ∈ grid S, ∀ j ∈ range J, ∀ k : Fin 3,
        (2:ℝ)^m * cost S H ((N*R:ℕ):ℝ) ω v C t f i j k ≤
          2*((((N:ℝ)*R)^2*S^3)*x^(-(μ*15/100))) := by
    intro m _ f hf t ht C hC i _ j _ k
    obtain ⟨hwin,hpad,hcut,htx⟩ := hp t ht
    obtain ⟨S',hS',hS₂,hCS⟩ : ∃ S' : ℝ, 1 ≤ S' ∧ S' ≤ 2*S ∧ C = (N:ℝ)*R*S' := by
      simp only [mem_insert,mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨S,hs,by linarith,by push_cast; ring⟩
      · exact ⟨2*(S:ℝ), by linarith, le_rfl, by push_cast; ring⟩
    rw [hCS,Nat.cast_mul]
    exact unit_cost hη b hS hH hb
      (by convert hcut using 1; ring) hBlarge hfreq hfactor
      hsmall hpressure
      hpad htx hwin hv hω hf hS' hS₂ i j k
  apply (h hm).trans_eq
  simp only [grid,card_range,mul_pow]
  ring

end

end Pascal.Spectral

end SourceSpectralCross

section SourceSpectralWFour

/- The fourth-moment synthesis uses the DistributionSwitch diagonal and
   covering estimates, Apache-2.0. -/

open Filter Finset TwinSwitch.Disp
open Erdos287 Erdos287.ClassicalDI DistributionSwitch
open scoped Classical

namespace Pascal.Spectral

noncomputable section

structure WFourCuts (η x μ N Q R S H : ℝ) : Prop where
  factor_le : 2 * N / Q ≤ wFourHCap x μ N Q R S
  frequency_le : 16 * H ≤ wFourHCap x μ N Q R S
  small_frequency : 128 * (2 * N / Q) * wFourHCap x μ N Q R S ≤ S
  pressure : (2 * N / Q) * wFourHCap x μ N Q R S * Real.sqrt S / (N * R) ≤
    x ^ (-(17 * μ / 40))
  lower_B : 3200 * Real.exp 6 * x ^ η ≤ N * R
  shape : N ^ 2 * R ^ 2 * S ^ 5 ≤ x ^ (2 - (99 / 100) * μ)
  factor_count : 2 * N ≤ x ^ (3 : ℝ)
  gcd_count : 2 * S ≤ x ^ (3 : ℝ)
  frequency_count : 16 * H * S ≤ x ^ (3 : ℝ)
  rounding : 60 * x ^ η ≤ x ^ (μ / 10000)
  absorb : 8192 ≤ x ^ (μ / 100)
  large : 8192 ≤ x

structure WFourPaddedCuts (η x B S t : ℝ) : Prop where
  window : 2 * t * S * S ≤ x
  lower_pad : 60 * x ^ η ≤ t
  cutoff : 2 * (B * S) ≤ x
  pad_cover : 8 * (B * S) ≤ x ^ (3 : ℕ)

theorem wFour_padded_cuts {η x μ N Q R S H t : ℝ}
    (hμ : 0 < μ) (hμhi : μ ≤ 1)
    (hB : 1 ≤ N * R) (hS : 1 ≤ S) (hT : x ^ (μ / 10000) ≤ t) (hTx : t ≤ x ^ (2 * (μ / 10000)))
    (hgeo : WFourCuts η x μ N Q R S H) :
    WFourPaddedCuts η x (N * R) S t := by
  have hx := hgeo.large
  have habs := hgeo.absorb
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := (Real.rpow_nonneg hx0.le _).trans hT
  have hshape : (N * R) ^ 2 * S ^ 5 ≤ x ^ (2 - (99 / 100) * μ) := by
    simpa only [mul_pow] using hgeo.shape
  have h2 : 2 ≤ x ^ (((99 / 100) * μ) / 2) :=
    (show (2 : ℝ) ≤ x ^ (μ / 100) by linarith).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hcap := skew_geometry_caps hx1 hB hS ht0 (show 0 ≤ S by linarith) le_rfl
    (show 2 * (μ / 10000) ≤ 1 / 5 by linarith) (show 0 ≤ (99 / 100) * μ by positivity)
    hTx h2 hshape
  have hpt : 2 * t ≤ x ^ (1 / 5 : ℝ) := by
    calc
      _ ≤ x ^ (μ / 100) * x ^ (2 * (μ / 10000)) := by gcongr; linarith
      _ ≤ _ := by rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hcap' := skew_geometry_caps hx1 hB hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0)
    (show 0 ≤ S by linarith) le_rfl (show 2 * (1 / 10 : ℝ) ≤ 1 / 5 by norm_num)
    (show 0 ≤ (99 / 100) * μ by positivity) (by norm_num at hpt ⊢; exact hpt) h2 hshape
  have hsC : 2 * (N * R * S) ≤ x := by linarith only [hcap.2]
  refine ⟨hcap'.1, hgeo.rounding.trans hT, hsC, ?_⟩
  calc
    _ ≤ 4 * x := by linarith only [hsC]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ x ^ (2 : ℕ) by nlinarith) hx0.le]

def WFourGeometryInput (κ η μ : ℝ) : Prop :=
    ∀ᶠ x : ℝ in atTop, ∀ {n q r s : ℝ} {N Q R S M H : ℕ},
      κ ≤ n → n ≤ 1 → DistributionShape.TripleShape μ n q r s →
      x ^ n / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * x ^ n →
      x / 3 ≤ (N : ℝ) * M →
      (Q : ℝ) ≤ 2 * x ^ q → (R : ℝ) ≤ 2 * x ^ r → (S : ℝ) ≤ 2 * x ^ s →
      1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ M →
      (H : ℝ) ≤ 2 * dispY x μ * baseModulus Q R S / M →
      x ^ (1 / 2 - μ / 10000) ≤ 8 * (Q : ℝ) * R * S →
      WFourCuts η x μ N Q R S H

def WFourPower (κ margin : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {t q r s : ℝ} {M N Q R S H : ℕ},
      κ ≤ t → t ≤ 1 → DistributionShape.TripleShape margin t q r s →
      x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*x →
      (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
      x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ H →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      ∀ (σ : ℕ → ℂ) (D ω : ℝ), 0 ≤ D →
        (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D) → |ω| *(H:ℝ) ≤ 12*dispY x margin →
        wFour N Q R S (positiveFreq H) σ (positiveFreqWeight H ω) ≤
          C*D^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10))

set_option maxHeartbeats 3000000 in
private theorem diagonal_of_shape (margin : ℝ) (hm : 0 < margin) (hm' : margin ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ {t q r s : ℝ} {N Q R S M H : ℕ},
      0 ≤ t → DistributionShape.TripleShape margin t q r s →
      (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M →
      (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
      1 ≤ N → 1 ≤ Q → 1 ≤ S → 1 ≤ M →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      ∀ (T : Finset ℕ) (v : ℕ → ℂ) (A ω : ℝ), 0 ≤ A →
      (∀ s ∈ Icc S (2*S), ‖v s‖ ≤ A) →
      (∑ f ∈ Icc 1 (2*N/Q), ∑ t ∈ T,
        ((smoothFourDiagonal ((N*R:ℕ):ℝ) ((N*R*S:ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re +
        (smoothFourDiagonal ((N*R:ℕ):ℝ) ((2*(N*R*S):ℕ):ℝ) S t f (positiveFreq H) v
          (positiveFreqWeight H ω)).re)) ≤
      600*(T.card:ℝ)*A^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10)) := by
  filter_upwards [eventually_ge_atTop (512:ℝ),wFour_diagonal_power margin hm] with x hx h
  intro t q r s N Q R S M H ht hs hN hNM hQ hR hS hn hq hs' hm₀ hH T v A ω hA hv
  have hx1 : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hGeom : (N:ℝ)^2*R^2*S ≤ 32*x^(1-margin) := by
    calc
      _ ≤ (2*x^t)^2*(2*x^r)^2*(2*x^s) := by gcongr
      _ = 32*x^(2*t+2*r+s) := by
        rw [Real.rpow_add hx0, Real.rpow_add hx0]
        rw [show 2*t = t+t by ring, show 2*r = r+r by ring, Real.rpow_add hx0, Real.rpow_add hx0]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith [hs.diagonal])) (by norm_num)
  have hrange : q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 := by
    have hq' := hs.short
    have h₁ := hs.diagonal
    have hr' := hs.r_nonneg
    have hs'' := hs.s_nonneg
    refine ⟨by linarith,by linarith,by linarith⟩
  have hqr : (Q:ℝ) ≤ 2*x := hQ.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.1)
  have hrr : (R:ℝ) ≤ 2*x := hR.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.2.1)
  have hsr : (S:ℝ) ≤ 2*x := hS.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hrange.2.2)
  have hY : dispY x margin ≤ x := by
    unfold dispY
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1
      (show margin/100 ≤ 1 by linarith)
  have hH' : (H:ℝ) ≤ 64*x^6 := by
    refine hH.trans ?_
    unfold baseModulus
    calc
      _ ≤ (2*dispY x margin*((Q:ℝ)*R^2*S^2)) :=
        div_le_self (by unfold dispY; positivity) (by exact_mod_cast hm₀)
      _ ≤ 2*x*(2*x*(2*x)^2*(2*x)^2) := by gcongr
      _ = _ := by ring
  have hHS : ((4*H*S:ℕ):ℝ) ≤ x^10 := by
    push_cast
    calc
      _ ≤ 4*(64*x^6)*(2*x) := by gcongr
      _ = 512*x^7 := by ring
      _ ≤ x*x^7 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  exact h hn hq hs' hm₀ hNM hGeom hH hHS T v A ω hA hv

set_option maxHeartbeats 3000000 in
theorem wFour_power_of_geometry {κ margin η : ℝ}
    (hκ : 0 < κ)
    (hm : 0 < margin) (hm₁ : margin ≤ 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hgeometry : WFourGeometryInput κ η margin) : WFourPower κ margin := by
  have hη : 0 < margin / 10000 := by positivity
  obtain ⟨K,hpad⟩ := pad_eventually hη
  refine ⟨612 * K + 1,by positivity,?_⟩
  filter_upwards [hpad, eventually_ready hm hη₀ hη₁, hgeometry,
    wFour_block_count_eventually margin hm, diagonal_of_shape margin hm hm₁]
    with x hpad hready hgeometry hcounts hdiagonal
  intro t q r s M N Q R S H ht ht' hshape hNlo hNhi hNM _hNMax hQcap hRcap hScap hlarge
    hM hN hQ hR hS hH hHband σ A ω hA hσ hω
  have hx : 1 ≤ x := by linarith [hready.large]
  have hx₀ := zero_lt_one.trans_le hx
  have hgeo := hgeometry ht ht' hshape hNlo hNhi hNM hQcap hRcap hScap hN hQ hR hS hM hHband hlarge
  obtain ⟨T,hTK,hTp,hcover⟩ := hpad
  have hNR : 1 ≤ (N:ℝ)*R :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (by exact_mod_cast hR)
  have hpadGeo (p : ℕ) (hp : p ∈ T) : WFourPaddedCuts η x ((N:ℝ)*R) S p ∧
      (p:ℝ) ≤ x ^ (2*(margin/10000)) :=
    ⟨wFour_padded_cuts hm hm₁ hNR (by exact_mod_cast hS)
      (hTp p hp).1 (hTp p hp).2 hgeo, (hTp p hp).2⟩
  have hpad' (p : ℕ) (hp : p ∈ T) :
      2 * (p:ℝ) * S * S ≤ x ∧ 60 * x^η ≤ p ∧
        2*((N:ℝ)*R*S) ≤ x ∧ (p:ℝ) ≤ x^(2*(margin/10000)) :=
    ⟨(hpadGeo p hp).1.window,(hpadGeo p hp).1.lower_pad,
      (hpadGeo p hp).1.cutoff,(hpadGeo p hp).2⟩
  have hcover' : ∀ c ∈ Icc (N*R*S) (8*(N*R*S)), ∃ p ∈ T, p.Coprime c := by
    have hx3 : (1:ℝ) ≤ x ^ (3:ℕ) := one_le_pow₀ hx
    obtain ⟨p,hp,_⟩ := hcover 1 (by decide) (by simpa only [Nat.cast_one] using hx3)
    intro c hc
    obtain ⟨hclo,hchi⟩ := mem_Icc.mp hc
    apply hcover c ((by positivity : 0 < N*R*S).trans_le hclo)
    exact (show (c:ℝ) ≤ 8*((N:ℝ)*R*S) by exact_mod_cast hchi).trans (hpadGeo p hp).1.pad_cover
  have hFcap : (((2*N/Q:ℕ):ℝ)) ≤ x ^ (3:ℝ) :=
    (Nat.cast_le.mpr (Nat.div_le_self (2*N) Q)).trans
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgeo.factor_count)
  obtain ⟨hJ,hcount⟩ := hcounts (K:=K) (Q:=Q) (N:=N)
    (show 0 < H from hH) (show 0 < S from hS) hFcap
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgeo.gcd_count) hgeo.frequency_count
  let E : ℝ := (N:ℝ)^2*R^2*S^3
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hunit (v : ℕ → ℂ) (hv : ∀ s ∈ Icc S (2*S), ‖v s‖ ≤ 1) :
      wFour N Q R S (positiveFreq H) v (positiveFreqWeight H ω) ≤
        (612 * K) * E * x ^ (-(margin/10)) := by
    have hd := hdiagonal (hκ.le.trans ht) hshape hNhi hNM hQcap hRcap hScap hN hQ hS hM hHband T v 1 ω
      (by norm_num) hv
    have hd' : (∑ f ∈ Icc 1 (2 * N / Q), ∑ p ∈ T,
        (Cross.diag N R S H ω v ((N*R*S:ℕ):ℝ) p f +
        Cross.diag N R S H ω v ((2*(N*R*S):ℕ):ℝ) p f)) ≤
        600 * (K:ℝ) * E * x ^ (-(margin/10)) := by
      simpa only [Cross.diag, hTK, one_pow, mul_one, E, mul_assoc] using hd
    have hb := fixed_sum hη₀.le hready hgeo.lower_B hgeo.frequency_le hgeo.factor_le hgeo.small_frequency
      (by rw [show -17*margin/40 = -(17*margin/40) by ring]; exact hgeo.pressure) (show 0 < N from hN) (show 0 < R from hR)
      (show 0 < S from hS) (show 0 < H from hH) T hpad' hcover' hJ v hv hω hd'
    apply wFour_combined_bound hx₀ he hcount le_rfl
    simpa only [hTK, E, mul_pow, mul_assoc] using hb
  have hw := wFour_le_of_unit N Q R S (positiveFreq H) (positiveFreqWeight H ω) hunit σ hA hσ
  refine hw.trans ?_
  calc
    _ = 612 * (K:ℝ) * A^2 * E * x ^ (-(margin/10)) := by ring
    _ ≤ (612 * (K:ℝ) + 1) * A^2 * E * x ^ (-(margin/10)) := by gcongr; linarith
    _ = _ := by dsimp only [E]; ring

end

end Pascal.Spectral

end SourceSpectralWFour

section SourceSpectralGeometry

/- Exponent payment uses the Pascadi window geometry of DistributionSwitch.WFour,
   Apache-2.0, with an arbitrary positive lower bound on the exponent of N. -/

open Filter Finset TwinSwitch.Disp DistributionSwitch
open Erdos287 Erdos287.ClassicalDI

namespace Pascal.Spectral

noncomputable section

set_option maxHeartbeats 3000000 in
theorem eventually_wFour_cuts {κ η μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hη : η < μ / 10000) (hη' : η < κ / 2) :
    WFourGeometryInput κ η μ := by
  have habs := (tendsto_rpow_atTop (show 0 < μ / 100 by positivity)).eventually
    (eventually_ge_atTop (8192 : ℝ))
  have hNabs := (tendsto_rpow_atTop (show 0 < κ / 2 by positivity)).eventually
    (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (8192 : ℝ), habs, hNabs,
    constant_mul_rpow_eventually 60 hη,
    constant_mul_rpow_eventually (3200 * Real.exp 6) hη']
    with x hx habs hNabs hpad hBabs
  intro n q r s N Q R S M H hn hn' hs hNlo hNhi hNM hQ hR hS hN1 hQ1 hR1 hS1 hM1 hH hhigh
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hN1' : 1 ≤ (N : ℝ) := by exact_mod_cast hN1
  have hQ1' : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hR1' : 1 ≤ (R : ℝ) := by exact_mod_cast hR1
  have hS1' : 1 ≤ (S : ℝ) := by exact_mod_cast hS1
  have hM0' : 0 < (M : ℝ) := by exact_mod_cast hM1
  have hH' : (H : ℝ) ≤ 2 * x ^ (μ / 100) * ((Q : ℝ) * R ^ 2 * S ^ 2) / M := hH
  have hshape := wFour_shape_raw hx0 (Nat.cast_nonneg N) (Nat.cast_nonneg R)
    (Nat.cast_nonneg S) hx1 hNhi hR hS hs.diagonal hs.offDiagonal
  have hCore := wFour_core_payment hx1 hμ hN1' hQ1' hR1' hS1' hM0' hNM hH' hhigh hshape.1 hshape.2 habs
  have hgap₂ : (N : ℝ) ^ 2 * (R : ℝ) ^ 2 * (S : ℝ) ^ 5 ≤ x ^ (2 - (99 / 100) * μ) := by
    calc
      _ ≤ 512 * x ^ (2 - μ) := hshape.2
      _ ≤ x ^ (μ / 100) * x ^ (2 - μ) := by gcongr; linarith
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hNlower : x ^ (κ / 2) ≤ (N : ℝ) := by
    apply le_trans _ hNlo
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ x ^ (κ / 2) * x ^ (κ / 2) := by gcongr
      _ = x ^ κ := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hn
  have hB : 3200 * Real.exp 6 * x ^ η ≤ (N : ℝ) * R :=
    (hBabs.trans hNlower).trans (le_mul_of_one_le_right (Nat.cast_nonneg N) hR1')
  have hSpower : (S : ℝ) ≤ 2 * x := hS.trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show s ≤ 1 by
        linarith only [hs.diagonal, hs.r_nonneg, hμ, hn, hκ])) (by norm_num))
  have hx4 : 4 * x ≤ x ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ x ^ (2 : ℕ) by nlinarith) hx0.le]
  have hNcap : 2 * (N : ℝ) ≤ x ^ (3 : ℝ) := by
    have hh : (N : ℝ) ≤ 2 * x := hNhi.trans
      (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (show n ≤ 1 by linarith)) (by norm_num))
    exact (show 2 * (N : ℝ) ≤ 4 * x by linarith).trans hx4
  have hScap : 2 * (S : ℝ) ≤ x ^ (3 : ℝ) := by
    exact (by linarith : 2 * (S : ℝ) ≤ 4 * x).trans hx4
  have hHScap : 16 * (H : ℝ) * S ≤ x ^ (3 : ℝ) := by
    have hF₁ : 1 ≤ 2 * (N : ℝ) / Q := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hQ1')).mpr
      have hf : 4 ≤ x ^ μ := (show 4 ≤ x ^ (μ / 100) by linarith).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      have hh : (Q : ℝ) ≤ (N : ℝ) := by
        calc
          _ ≤ 2 * x ^ q := hQ
          _ ≤ 2 * (x ^ q * x ^ μ / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
            gcongr
          _ = x ^ (q + μ) / 2 := by rw [Real.rpow_add hx0]; ring
          _ ≤ x ^ n / 2 := by gcongr; exact hs.short
          _ ≤ _ := hNlo
      simpa only [one_mul] using hh.trans (by linarith)
    have hcap0 : 0 ≤ wFourHCap x μ N Q R S := (zero_le_one.trans hF₁).trans hCore.1
    have hHbound : 16 * (H : ℝ) ≤ S := hCore.2.1.trans
      ((le_mul_of_one_le_left hcap0 (show 1 ≤ 128 * (2 * (N : ℝ) / Q) by nlinarith)).trans
        hCore.2.2.1)
    calc
      _ ≤ (S : ℝ) * S := mul_le_mul_of_nonneg_right hHbound (Nat.cast_nonneg S)
      _ ≤ (2 * x) ^ 2 := by rw [pow_two]; gcongr
      _ ≤ _ := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ x by linarith) (sq_nonneg x)]
  exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, hB, hgap₂,
    hNcap, hScap, hHScap, hpad, habs, hx⟩

theorem wFour_power {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) :
    WFourPower κ μ := by
  let η := min (κ / 4) (μ / 20000)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hημ : η < μ / 10000 := (min_le_right _ _).trans_lt (by linarith)
  have hηκ : η < κ / 2 := (min_le_left _ _).trans_lt (by linarith)
  exact wFour_power_of_geometry hκ hμ hμ₁ hη (by linarith)
    (eventually_wFour_cuts hκ hμ hημ hηκ)

end

end Pascal.Spectral

end SourceSpectralGeometry

end PsLibPSpectral022Scope
