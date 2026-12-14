import Conjectures.Legendre.RedAExactDivisorModel.CertPhysical
import Conjectures.Legendre.RedAExactDivisorModel.PhysicalLoss

open Finset Filter

namespace LegendreFloor.RedA.Cert

open ProjectionWindow

noncomputable section

def PhysicalMatchingBound (n : ℕ) (R : ℝ) : Prop :=
  ∀ D ⊆ physicalPool n, gradeSum (gradeCost 280 n) D ≤ 576 → D.card ≤ 24 →
    ((matchingRows (eligibleRows n 280 1) (markedSignature (physicalPool n)) D).card:ℝ) ≤
      R*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D

private theorem base_visible {p : ProjectionData} {n : ℕ} {V : Finset ℕ}
    {bad : Finset (Finset ℕ)}
    (hV : V ∈ (fundedPhysicalWindow n p bad).visibleFamily p) :
    V ∈ (fundedPhysicalWindow n p ∅).visibleFamily p := by
  simp only [visibleFamily, ProjectionWindow.grade, fundedPhysicalWindow, funded, physicalWindow] at hV ⊢
  exact hV

private theorem base_lo {p : ProjectionData} {n : ℕ} {V : Finset ℕ}
    {bad : Finset (Finset ℕ)}
    (hV : ((fundedPhysicalWindow n p bad).lo V).card ≤ p.N) :
    ((fundedPhysicalWindow n p ∅).lo V).card ≤ p.N := hV

private theorem choose_scale (k : ℕ) {A B C R δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ (2*t*A + (B+C)*t) + 2^k*(R*2^11*t) = δ :=
  choose_error_scale _ (pow_pos (by norm_num : (0:ℝ)<2) k) hA hB hC hR hδ

set_option maxRecDepth 12000 in
set_option maxHeartbeats 650000 in
private theorem transfer_active {n : ℕ} {V : Finset ℕ} {t R ε : ℝ}
    (hn : 2 ≤ n) (ht : 0 < t) (hR : 0 < R) (hraw : PhysicalMatchingBound n R)
    (hV : V ∈ (fundedPhysicalWindow n instanceData (physicalBad n t t)).visibleFamily instanceData)
    (hi : ((fundedPhysicalWindow n instanceData (physicalBad n t t)).lo V).card ≤ instanceData.N)
    (hgood : ∀ W ⊆ V, W ∉ physicalBad n t t)
    (ha : ∃ M, (fundedPhysicalWindow n instanceData ∅).Approx instanceData V M ε) :
    ∃ M, (fundedPhysicalWindow n instanceData (physicalBad n t t)).Approx instanceData V M
      (ε + 2^2800*(R*2^11*t)) := by
  obtain ⟨M,hM⟩ := ha
  let w := fundedPhysicalWindow n instanceData (physicalBad n t t)
  have hw : w.Fits instanceData :=
    fundedPhysicalWindow_fits hn instanceRules instance_nonneg (physicalBad n t t)
  have hpool : w.low ∪ w.high = physicalPool n := physical_pool_eq n (physicalBad n t t)
  have hVs : V ⊆ physicalPool n := hpool ▸ (show V ⊆ w.low ∪ w.high from vis_sub hV)
  have hcard := visible_bounds hw hV hi
  have hgrade : gradeSum (gradeCost 280 n) V < 280 := vis_grade hV
  have hl := visible_late_loss (η := t) hn ht.le hR.le hVs hcard hgrade hgood hraw
  refine ⟨M, retain_with_loss (δ := R*2^11*t) (V := V) hn (physicalBad n t t) hV hM
    (fun _ hm => markedSignature_card_le hn hm) ?_⟩
  exact hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard) hR.le) ht.le) (mass_nonneg hw V))

private def Matched (n : ℕ) (δ : ℝ) : Prop :=
  ∃ bad : Finset (Finset ℕ), let w := fundedPhysicalWindow n instanceData bad
    ∀ V ∈ w.visibleFamily instanceData, (w.lo V).card ≤ instanceData.N →
      (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) → ∃ M, w.Approx instanceData V M δ

set_option maxRecDepth 12000 in
set_option maxHeartbeats 450000 in
private theorem matched_of_bounds {n : ℕ} {t A B C R : ℝ} (hn : 2 ≤ n)
    (ht : 0 < t) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (hcap : TableCap B) (hfull : TotalGradeBound n A) (hp : InitialPilotBound n C)
    (hr : PhysicalMatchingBound n R) (he : ∅ ∉ physicalBad n t t) :
    Matched n ((2*t*A+(B+C)*t) + 2^2800*(R*2^11*t)) := by
  refine ⟨physicalBad n t t, ?_⟩
  intro w V hV hi ha
  have hgood := active_clean (n := n) (bad := physicalBad n t t) he V hV ha
  have hv₀ := base_visible (p := instanceData) (n := n) (V := V) (bad := physicalBad n t t) hV
  have hi₀ := base_lo (p := instanceData) (n := n) (V := V) (bad := physicalBad n t t) hi
  have hinit := initial_approx (V := V) hn ht ht.le hB.le hC.le hcap hfull hp
    hv₀ hi₀ (hgood V Subset.rfl)
  exact transfer_active (V := V) (ε := 2*t*A+(B+C)*t) hn ht hR hr hV hi hgood hinit

private theorem full_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, TotalGradeBound n A := by
  obtain ⟨A,hA,h⟩ := extension_bound
  exact ⟨A,hA,h.mono fun n hn => hn ∅⟩

private theorem pilot_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, InitialPilotBound n C := by
  obtain ⟨C,hC,h⟩ := uniformPilotMatching
  exact ⟨C,hC,h.mono fun n hn => hn ∅⟩

private theorem raw_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, PhysicalMatchingBound n R := uniformRawMatching

private theorem cap_bound : ∃ B : ℝ, 0 < B ∧ TableCap B := table_bounds instanceData

private theorem empty_free {F : ℕ → Finset (Finset ℕ)}
    (h : ∀ᶠ n : ℕ in atTop, familyMass (fun q : ℕ => (q:ℝ)⁻¹) (F n) < 1) :
    ∀ᶠ n : ℕ in atTop, ∅ ∉ F n :=
  h.mono (fun n hn => empty_not_family (F := F n) hn)

private theorem eventually_clean {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∅ ∉ physicalBad n t t :=
  empty_free (F := fun n => physicalBad n t t) (physicalBad_small ht ht zero_lt_one)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 250000 in
private theorem eventually_matched (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Matched n δ := by
  obtain ⟨A,hA,hall⟩ := full_bound
  obtain ⟨B,hB,hcap⟩ := cap_bound
  obtain ⟨C,hC,hp⟩ := pilot_bound
  obtain ⟨R,hR,hr⟩ := raw_bound
  obtain ⟨t,ht,heq⟩ := choose_scale 2800 hA hB hC hR hδ
  filter_upwards [eventually_ge_atTop 2,hall,hp,hr,eventually_clean ht]
    with n hn hall' hp' hr' hsmall
  exact (congrArg (Matched n) heq).mp
    (matched_of_bounds hn ht hB hC hR hcap hall' hp' hr' hsmall)

set_option maxRecDepth 12000 in
theorem instance_approx : PhysicalApprox instanceData := eventually_matched

set_option maxRecDepth 12000 in
/-- The sole remaining input is the finite directed certificate. -/
theorem model_of_projectionLP (hLP : ProjectionLP instanceData) : ExactDivisorModel :=
  model_of_approx hLP instance_approx

end

end LegendreFloor.RedA.Cert
