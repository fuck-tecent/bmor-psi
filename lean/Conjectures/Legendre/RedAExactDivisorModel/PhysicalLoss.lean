import Conjectures.Legendre.RedAExactDivisorModel.CertPhysical
import Conjectures.Legendre.RedAExactDivisorModel.Projection
import Conjectures.Legendre.RedAExactDivisorModel.ProjectionBalance

section PartPhysicalBad

open Filter Finset

namespace LegendreFloor.RedA

noncomputable section

def physicalPool (n : ℕ) := gradePool 280 n (Ico 1 280)

def physicalDomain (n : ℕ) : Finset (Finset ℕ) :=
  (physicalPool n).powerset.filter fun D => D.card ≤ 12 ∧ gradeSum (gradeCost 280 n) D ≤ 576

def physicalSeed (n : ℕ) (η : ℝ) : Finset (Finset ℕ) :=
  badCurveFamily (physicalDomain n) n η ∪ firstLossFamily n (physicalDomain n) η

def physicalBad (n : ℕ) (η κ : ℝ) : Finset (Finset ℕ) :=
  badStages (fun q : ℕ => (q:ℝ)⁻¹) (physicalDomain n) (physicalSeed n η) κ 12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalDomain_intro {n : ℕ} {D : Finset ℕ} (hD : D ⊆ physicalPool n)
    (hcard : D.card ≤ 12) (hc : gradeSum (gradeCost 280 n) D ≤ 576) : D ∈ physicalDomain n :=
  mem_filter.mpr ⟨mem_powerset.mpr hD,hcard,hc⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalDomain_down {n : ℕ} {D W : Finset ℕ}
    (hD : D ∈ physicalDomain n) (hW : W ⊆ D) : W ∈ physicalDomain n := by
  obtain ⟨hpool,hc,hg⟩ := mem_filter.mp hD
  apply physicalDomain_intro (hW.trans (mem_powerset.mp hpool)) ((card_le_card hW).trans hc)
  exact (sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => Nat.zero_le _)).trans hg

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalSeed_sub (n : ℕ) (η : ℝ) : physicalSeed n η ⊆ physicalDomain n :=
  union_subset (filter_subset _ _) (filter_subset _ _)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalBad_small {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, familyMass (fun q : ℕ => (q:ℝ)⁻¹) (physicalBad n η κ) < ε := by
  let h (q : ℕ) : ℝ := (q:ℝ)⁻¹
  have hh (q : ℕ) : 0 ≤ h q := inv_nonneg.mpr (Nat.cast_nonneg q)
  apply rowForbidden_downward_eventually (w := fun _ => h) (fun _ => hh) hκ hε
  · exact Eventually.of_forall (fun n => physicalSeed_sub n η)
  · exact Eventually.of_forall (fun n D hD => (mem_filter.mp hD).2.1)
  · intro t ht
    have hA := badCurveFamily_small hη physicalDomain (J := Ico 1 280) Subset.rfl
      (A:=12) (T:=576) (by
        intro a ha u hu
        unfold curveStop RedGrid.K
        have hmin : min a (u/279) ≤ 12 := (min_le_left _ _).trans ha
        omega)
      (Eventually.of_forall (fun n D hD => ⟨mem_powerset.mp (mem_filter.mp hD).1,(mem_filter.mp hD).2⟩))
      (t/2) (by positivity)
    have hB := firstLossFamily_small hη physicalDomain (t/2) (by positivity)
    filter_upwards [hA,hB] with n hn hm
    exact (familyMass_union_le hh _ _).trans_lt (by linarith)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem empty_not_family {F : Finset (Finset ℕ)}
    (h : familyMass (fun q : ℕ => (q:ℝ)⁻¹) F < 1) : ∅ ∉ F := by
  intro hn
  have hb := familyMass_mono (fun q : ℕ => inv_nonneg.mpr (Nat.cast_nonneg q))
    (show ({∅}:Finset (Finset ℕ)) ⊆ F from singleton_subset_iff.mpr hn)
  have h₁ : (1:ℝ) ≤ familyMass (fun q : ℕ => (q:ℝ)⁻¹) F := by
    simpa [familyMass,signatureMass] using hb
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem badCore_subset_physicalBad (n : ℕ) (η κ : ℝ) : physicalSeed n η ⊆ physicalBad n η κ :=
  badStages_contains 12

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalGood_curve {n : ℕ} {D : Finset ℕ} {η κ : ℝ}
    (hD : D ∈ physicalDomain n) (hgood : D ∉ physicalBad n η κ) :
    let a := D.card
    let t := gradeSum (gradeCost 280 n) D
    let d := labelProd D
    ((pilotLo a t:ℝ)/RedGrid.T-η)/d ≤ normalizedQuotientCount n (9/100) d ∧
      normalizedQuotientCount n (9/100) d ≤ ((pilotHi a t:ℝ)/RedGrid.T+η)/d ∧
      ((curveReserve a t:ℝ)/RedGrid.T-η)/d ≤ normalizedQuotientCount n (2001/10000) d := by
  have h : D ∉ badCurveFamily (physicalDomain n) n η := fun hb =>
    hgood (badCore_subset_physicalBad n η κ (mem_union_left _ hb))
  simp only [badCurveFamily, mem_filter, hD, true_and, not_or, not_lt] at h
  dsimp
  refine ⟨?_,h.2.1,?_⟩
  · rw [show ((pilotLo D.card (gradeSum (gradeCost 280 n) D):ℝ)/RedGrid.T-η)/(labelProd D:ℝ) =
        -((-(pilotLo D.card (gradeSum (gradeCost 280 n) D):ℝ)/RedGrid.T+η)/(labelProd D:ℝ)) by ring]
    exact neg_le.mp h.1
  · rw [show ((curveReserve D.card (gradeSum (gradeCost 280 n) D):ℝ)/RedGrid.T-η)/(labelProd D:ℝ) =
        -((-(curveReserve D.card (gradeSum (gradeCost 280 n) D):ℝ)/RedGrid.T+η)/(labelProd D:ℝ)) by ring]
    exact neg_le.mp h.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physicalGood_first {n : ℕ} {D : Finset ℕ} {η κ : ℝ}
    (hD : D ∈ physicalDomain n) (hgood : D ∉ physicalBad n η κ) :
    ((matchingRows (firstOmissions n) (markedSignature (physicalPool n)) D).card:ℝ) ≤
      η*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D := by
  have h : D ∉ firstLossFamily n (physicalDomain n) η := fun hb =>
    hgood (badCore_subset_physicalBad n η κ (mem_union_right _ hb))
  simpa only [firstLossFamily,physicalPool,mem_filter,hD,true_and,not_lt] using h

end

end LegendreFloor.RedA

end PartPhysicalBad

section PartCertPhysicalBounds

open Filter Finset

namespace LegendreFloor.RedA.Cert

open ProjectionWindow

noncomputable section

/-- A single bound for the finite collection of possible exceptional values. -/
theorem table_bounds (p : ProjectionData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j t : ℕ, j ≤ 12 → t ≤ 576 →
      |p.m j t| + p.r j t ≤ C ∧ p.L j t ≤ C := by
  let E := range 13 ×ˢ range 577
  let f := fun a : ℕ × ℕ => max (|p.m a.1 a.2| + p.r a.1 a.2) (p.L a.1 a.2)
  have hE : E.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by decide),mem_range.mpr (by decide)⟩⟩
  obtain ⟨k, _, hk⟩ := exists_max_image E f hE
  refine ⟨max 1 (f k), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j t hj ht
  have h := hk (j,t) (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
  exact max_le_iff.mp (h.trans (le_max_right _ _))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem active_clean {n : ℕ} {bad : Finset (Finset ℕ)} (he : ∅ ∉ bad) :
    let w := fundedPhysicalWindow n instanceData bad
    ∀ V ∈ w.visibleFamily instanceData, (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) →
      ∀ W ⊆ V, W ∉ bad := by
  intro w V hV hactive W hW hbad
  rcases hactive with rfl | ⟨m,hm,hVm⟩
  · exact he ((subset_empty.mp hW) ▸ hbad)
  have htest := visible_down w instanceData hV hW
  change m ∈ keptRows (eligibleRows n 280 1) w.σ (bad ∩ w.visibleFamily instanceData) at hm
  exact (mem_filter.mp hm).2 W (mem_inter.mpr ⟨hbad,htest⟩) (hW.trans hVm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem regular_bad_mass {n : ℕ} {η κ : ℝ} {V : Finset ℕ}
    (hn : 2 ≤ n) (hκ : 0 ≤ κ)
    (hV : V ∈ (fundedPhysicalWindow n instanceData ∅).visibleFamily instanceData)
    (hi : ((fundedPhysicalWindow n instanceData ∅).lo V).card ≤ instanceData.N)
    (hgood : V ∉ physicalBad n η κ) :
    let w := fundedPhysicalWindow n instanceData ∅
    (∑ D ∈ w.extensionFamily V ∩ physicalBad n η κ, w.refMass D) ≤ κ * w.refMass V := by
  intro w
  have hw : w.Fits instanceData := fundedPhysicalWindow_fits hn instanceRules instance_nonneg ∅
  have hVs : V ⊆ w.low ∪ w.high := vis_sub hV
  have hpool : w.low ∪ w.high = physicalPool n := gradePool_union n 280 126 1 (by decide) (by decide)
  have hvd : V ∈ physicalDomain n := by
    have hg : w.grade V < 280 := vis_grade hV
    have hc := visible_bounds hw hV hi
    exact physicalDomain_intro (hpool ▸ hVs) (hc.trans (by decide)) (show w.grade V ≤ 576 by omega)
  have h := badUnionExtensionMass_le (E := w.extensionFamily V)
    (fun q : ℕ => inv_nonneg.mpr (Nat.cast_nonneg q)) hκ (physicalSeed_sub n η)
    (D := 12) (fun _ hA => (mem_filter.mp hA).2.1) hvd hgood
    (fun _ hA => (extensionFamily_sub hVs hA).1)
  unfold refMass
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hw.scale.le

theorem reserve_compare_cap {w : ProjectionWindow} {p : ProjectionData} {D : Finset ℕ} {C : ℝ}
    (hw : w.Fits p) (hu : w.useReserve p D)
    (hL : 0 ≤ p.L D.card (w.grade D)) (hC : p.L D.card (w.grade D) ≤ C) :
    |(w.funded p).reserve D - w.refMass D * p.L D.card (w.grade D)| ≤ C * w.refMass D := by
  have hm := mass_nonneg hw D
  have ht : 0 ≤ w.targetReserve p D := mul_nonneg hm hL
  have hc : 0 ≤ w.exactCount D := Nat.cast_nonneg _
  rw [funded_reserve hu ht]
  change |min _ _ - w.targetReserve p D| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)), neg_sub]
  exact (sub_le_self _ (le_min hc ht)).trans (by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hC hm)

theorem initial_interval (n : ℕ) :
    (physicalWindow n instanceData ∅).I = eligibleRows n 280 1 := by
  rw [physicalWindow_I]
  change keptRows (eligibleRows n 280 1) _ _ = _
  simp [keptRows]

end

end LegendreFloor.RedA.Cert

end PartCertPhysicalBounds

section PartPhysicalLoss

open Filter Finset

namespace LegendreFloor.RedA.Cert

noncomputable section

private abbrev inst := instanceData

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physical_pool_eq (n : ℕ) (bad : Finset (Finset ℕ)) :
    let w := fundedPhysicalWindow n inst bad
    w.low ∪ w.high = physicalPool n :=
  gradePool_union n 280 126 1 (by decide) (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physical_sig_eq (n : ℕ) (bad : Finset (Finset ℕ)) :
    (fundedPhysicalWindow n inst bad).σ = markedSignature (physicalPool n) := by
  exact congrArg markedSignature (physical_pool_eq n bad)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem raw_early_loss {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1/1400 ≤ a)
    {D : Finset ℕ} (hD : D ⊆ physicalPool n) :
    rawQuotientRows n a D \ eligibleRows n 280 1 ⊆
      matchingRows (firstOmissions n) (markedSignature (physicalPool n)) D := by
  intro m hm
  obtain ⟨hmr,hmI⟩ := mem_sdiff.mp hm
  have hpre := rawQuotientRows_subset_roughModel hn (by decide : 1 < 280)
    (show gradeLower 280 1 ≤ a by norm_num [gradeLower]; exact ha) hD hmr
  have hpr : ∀ q ∈ physicalPool n,q.Prime := fun q hq =>
    ((mem_gradePool_full_iff hn (by decide : 1<280)).mp hq).1
  have he := mem_filter.mp (rawQuotientRows_subset_matching hD hpr hmr)
  exact mem_filter.mpr ⟨eligibleRows_omitted hpre hmI,he.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem visible_late_loss {n : ℕ} (hn : 2 ≤ n) {η κ C : ℝ}
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) {D : Finset ℕ}
    (hDpool : D ⊆ physicalPool n) (hDcard : D.card ≤ 11)
    (hDgrade : gradeSum (gradeCost 280 n) D < 280)
    (hgood : ∀ W ⊆ D,W ∉ physicalBad n η κ)
    (hc : ∀ E ⊆ physicalPool n, gradeSum (gradeCost 280 n) E ≤ 576 → E.card ≤ 24 →
      ((matchingRows (eligibleRows n 280 1) (markedSignature (physicalPool n)) E).card:ℝ) ≤
        C*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) E) :
    let w := fundedPhysicalWindow n inst (physicalBad n η κ)
    (((matchingRows (eligibleRows n 280 1) w.σ D).filter (fun m => m ∉ w.I)).card:ℝ) ≤
      C*(2^D.card:ℝ)*κ*w.refMass D := by
  intro w
  let bad := physicalBad n η κ
  let F := bad ∩ w.visibleFamily inst
  have hpool : w.low ∪ w.high = physicalPool n := physical_pool_eq n bad
  have hσ : w.σ = markedSignature (physicalPool n) := physical_sig_eq n bad
  have hD : D ∈ physicalDomain n := physicalDomain_intro hDpool (by omega) (by omega)
  have himp : ∀ A ∈ F, ((matchingRows (eligibleRows n 280 1) w.σ (D ∪ A)).card:ℝ) ≤
      C*w.refMass (D ∪ A) := by
    intro A hA
    have hV := (mem_inter.mp hA).2
    have hA' : A ⊆ physicalPool n ∧ gradeSum (gradeCost 280 n) A < 280 := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hV
      exact ⟨hpool ▸ mem_powerset.mp hp,hg⟩
    have hg : gradeSum (gradeCost 280 n) (D ∪ A) ≤ 576 := by
      have hsum : gradeSum (gradeCost 280 n) (D ∪ A) ≤ gradeSum (gradeCost 280 n) D+
          gradeSum (gradeCost 280 n) A := by
        unfold gradeSum
        rw [← sum_union_inter]
        exact Nat.le_add_right ..
      omega
    have hcA : (D ∪ A).card ≤ 24 := by
      have hA'' : A ∈ physicalDomain n := badStages_within (physicalSeed_sub n η) 12 (mem_inter.mp hA).1
      have hC := (mem_filter.mp hA'').2.1
      exact (card_union_le _ _).trans (by omega)
    rw [hσ]
    change _ ≤ C*(((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) (D∪A))
    simpa only [mul_assoc] using hc (D ∪ A) (union_subset hDpool hA'.1) hg hcA
  have hb : 0 ≤ w.B := (fundedPhysicalWindow_fits hn instanceRules instance_nonneg bad).scale.le
  have hupper : ∀ A ∈ F, ((matchingRows (eligibleRows n 280 1) w.σ (D∪A)).card:ℝ) ≤
      (C*w.B)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) (D∪A) := by
    intro A hA
    simpa only [ProjectionWindow.refMass,mul_assoc] using himp A hA
  have h := filteredRowLoss_le_of_subset (fun q : ℕ => inv_nonneg.mpr (Nat.cast_nonneg q)) hκ
    (physicalSeed_sub n η) (fun E he => (mem_filter.mp he).2.1) (mul_nonneg hC hb) D
    (fun E he => physicalDomain_down hD he) hgood (F:=F) inter_subset_left hupper
  rw [fundedPhysicalWindow_I n inst bad]
  apply h.trans_eq
  unfold ProjectionWindow.refMass
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physical_product_size {n : ℕ} (hn : 2 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ physicalPool n) (hcard : D.card ≤ 24)
    (hg : gradeSum (gradeCost 280 n) D ≤ 576) : (labelProd D:ℝ) ≤ X n ^ (9/20:ℝ) := by
  have h := grade_product_interval hn (by decide : 1 < 280) (J:=Ico 1 280) Subset.rfl hD
  have hsz : Sieve.size n (labelProd D) ≤ 9/20 := by
    by_cases he : D = ∅
    · norm_num [he,labelProd,Sieve.size]
    · have hu := h.2 (nonempty_iff_ne_empty.mpr he)
      norm_num [gradeLower,Nat.cast_add] at hu
      have hg' : (gradeSum (gradeCost 280 n) D:ℝ) ≤ 576 := by exact_mod_cast hg
      have hc' : (D.card:ℝ) ≤ 24 := by exact_mod_cast hcard
      have hm : min (D.card:ℝ) ((gradeSum (gradeCost 280 n) D/279:ℕ):ℝ) ≤ 2 := by
        have hn' : gradeSum (gradeCost 280 n) D/279 ≤ 2 := by omega
        exact (min_le_right _ _).trans (by exact_mod_cast hn')
      unfold labelProd
      linarith only [hu,hg',hc',hm]
  have hpr : ∀ q ∈ D,q.Prime := fun q hq =>
    ((mem_gradePool_full_iff hn (by decide : 1<280)).mp (hD hq)).1
  rw [Sieve.x_size hn (labelProd_pos hpr).ne']
  exact Real.rpow_le_rpow_of_exponent_le (Sieve.x_gt hn).le hsz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem uniformRawMatching : ∃ C > 0, ∀ᶠ n in atTop,
    ∀ D ⊆ physicalPool n, gradeSum (gradeCost 280 n) D ≤ 576 → D.card ≤ 24 →
      ((matchingRows (eligibleRows n 280 1) (markedSignature (physicalPool n)) D).card:ℝ) ≤
        C*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D := by
  obtain ⟨C,hC,h⟩ := eligibleMatching_upper (by norm_num : (9/20:ℝ)<1/2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n h hn
  exact fun D hD hg hc => h D hD (physical_product_size hn hD hc hg)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem uniformPilotMatching : ∃ C > 0, ∀ᶠ n in atTop,
    ∀ bad, let w := fundedPhysicalWindow n inst bad
    ∀ D ⊆ physicalPool n, gradeSum (gradeCost 280 n) D ≤ 576 → D.card ≤ 12 →
      w.pilotCount D ≤ C*w.refMass D := by
  obtain ⟨C,hC,h⟩ := uniformRawMatching
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn bad
  intro w D hD hg hcard
  have hσ := physical_sig_eq n bad
  have hh : w.pilotCount D ≤ ((matchingRows (eligibleRows n 280 1) w.σ D).card:ℝ) := by
    change ((w.pilotRows w.I D).card:ℝ) ≤ _
    apply Nat.cast_le.mpr
    apply card_le_card
    intro m hm
    obtain ⟨hm',hlo,hsub⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨physicalWindow_subset_eligible n inst bad hm',hsub⟩
  apply hh.trans
  rw [hσ]
  change _ ≤ C*(((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D)
  simpa only [mul_assoc] using hn D hD hg (hcard.trans (by decide : 12≤24))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem physical_good_errors {n : ℕ} (hn : 2 ≤ n) {η κ : ℝ}
    (hη : 0 < η) {D : Finset ℕ}
    (hD : D ∈ physicalDomain n) (hgood : D ∉ physicalBad n η κ) :
    let w := fundedPhysicalWindow n inst ∅
    let e := η
    |w.pilotCount D - w.refMass D * ProjectionWindow.clippedPilot (w:=w) (p:=inst) D| ≤ 2*e*w.refMass D ∧
    (w.useReserve inst D → |w.reserve D - w.refMass D*inst.L D.card (w.grade D)| ≤ 2*e*w.refMass D) := by
  intro w e
  let bad : Finset (Finset ℕ) := ∅
  have hw := fundedPhysicalWindow_fits hn instanceRules instance_nonneg bad
  have hD' : D ⊆ physicalPool n := mem_powerset.mp (mem_filter.mp hD).1
  have hsub : D ⊆ w.low ∪ w.high := (physical_pool_eq n bad).symm ▸ hD'
  have hd := labelProd_pos (fun q hq => ((mem_gradePool_full_iff hn (by decide : 1<280)).mp (hD' hq)).1)
  have hdp : 0 < (labelProd D:ℝ) := by exact_mod_cast hd
  have hh : w.refMass D = ((n:ℝ)/Real.log n)/(labelProd D:ℝ) := by
    rw [ProjectionWindow.refMass,signatureMass_eq_inv_labelProd,div_eq_mul_inv]
    rfl
  have hb : 0 < (n:ℝ)/Real.log n := hw.scale
  have hmass : 0 < w.refMass D := hh ▸ div_pos hb hdp
  have he : η ≤ e := le_rfl
  have hepos := hη.le.trans he
  have hr (a : ℝ) (ha : 1/1400 ≤ a) :
      ((rawQuotientRows n a D).card:ℝ) - ((rawQuotientRows n a D ∩ w.I).card:ℝ) ≤ e*w.refMass D := by
    have hwI : w.I = eligibleRows n 280 1 := by
      change keptRows (eligibleRows n 280 1) _ (∅ ∩ _) = _
      simp [keptRows]
    rw [hwI]
    have hcount : ((rawQuotientRows n a D \ eligibleRows n 280 1).card:ℝ) ≤
        (matchingRows (firstOmissions n) (markedSignature (physicalPool n)) D).card := by
      exact_mod_cast card_le_card (raw_early_loss hn ha hD')
    have hadd : ((rawQuotientRows n a D \ eligibleRows n 280 1).card:ℝ) +
        (rawQuotientRows n a D ∩ eligibleRows n 280 1).card = (rawQuotientRows n a D).card := by
      exact_mod_cast card_sdiff_add_card_inter (rawQuotientRows n a D) (eligibleRows n 280 1)
    have hle := hcount.trans (physicalGood_first hD hgood)
    change _ ≤ η*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D at hle
    change _ ≤ η*(((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D)
    rw [← mul_assoc]
    linarith
  have hc' := physicalGood_curve hD hgood
  have hlo (a C₀ : ℝ) (hg : (C₀-η)/(labelProd D:ℝ) ≤ normalizedQuotientCount n a (labelProd D)) :
      C₀-e ≤ ((rawQuotientRows n a D).card:ℝ)/w.refMass D := by
    rw [normCount_eq n hn] at hg
    have hg' := (le_div_iff₀ hb).mp hg
    apply (le_div_iff₀ hmass).mpr
    rw [hh]
    have hs := mul_le_mul_of_nonneg_right (sub_le_sub_left he C₀) (div_nonneg hb.le hdp.le)
    exact hs.trans (by convert hg' using 1; ring)
  have hhi (a C₀ : ℝ) (hg : normalizedQuotientCount n a (labelProd D) ≤ (C₀+η)/(labelProd D:ℝ)) :
      ((rawQuotientRows n a D).card:ℝ)/w.refMass D ≤ C₀+e := by
    rw [normCount_eq n hn] at hg
    have hg' := (div_le_iff₀ hb).mp hg
    apply (div_le_iff₀ hmass).mpr
    rw [hh]
    have hg'' : ((rawQuotientRows n a D).card:ℝ) ≤ (C₀+η)*((n:ℝ)/Real.log n)/(labelProd D:ℝ) := by
      convert hg' using 1
      ring
    exact hg''.trans_eq (by dsimp [e]; ring)
  constructor
  · apply ProjectionWindow.clippedPilot_error_le D (instanceRules.radius _ _) hmass hepos
      (x := ((rawQuotientRows n (9/100) D).card:ℝ)/w.refMass D)
    · rw [instance_lower,instance_upper]
      exact ⟨hlo _ _ hc'.1,hhi _ _ hc'.2.1⟩
    · have hrow : gradeLower 280 126 = (9/100:ℝ) := by norm_num [gradeLower]
      rw [mul_div_cancel₀ _ hmass.ne']
      have hpeq := pilotCount_eq_raw hn instanceRules hsub
      change w.pilotCount D = ((w.I ∩ rawQuotientRows n (gradeLower 280 126) D).card:ℝ) at hpeq
      rw [hpeq,hrow,inter_comm w.I]
      have hcard' : ((rawQuotientRows n (9/100) D ∩ w.I).card:ℝ) ≤ (rawQuotientRows n (9/100) D).card := by
        exact_mod_cast card_le_card (inter_subset_left (s₁:=rawQuotientRows n (9/100) D) (s₂:=w.I))
      rw [abs_of_nonpos (sub_nonpos.mpr hcard'),neg_sub]
      exact hr _ (by norm_num)
  · intro huse
    apply ProjectionWindow.insufficient_reserve_of_error hepos hmass.le
      (raw := ((rawQuotientRows n (2001/10000) D).card:ℝ))
    · rw [instance_reserve]
      exact (le_div_iff₀ hmass).mp (hlo _ _ hc'.2.2)
    · change ((rawQuotientRows n (2001/10000) D).card:ℝ)-w.exactCount D ≤ _
      have hex := exactCount_eq_raw hn instanceRules hsub
      change w.exactCount D = ((w.I ∩ rawQuotientRows n 0.2001 D).card:ℝ) at hex
      rw [hex,show (0.2001:ℝ) = 2001/10000 by norm_num,inter_comm w.I]
      exact hr _ (by norm_num)
    · exact ProjectionWindow.funded_reserve huse (mul_nonneg hmass.le (instance_nonneg _ _))

end

end LegendreFloor.RedA.Cert

end PartPhysicalLoss

section PartCertInitialApprox

open Finset Filter

namespace LegendreFloor.RedA.Cert

open ProjectionWindow

noncomputable section

/-- Uniform pilot ceiling available on the small domain of usable labels. -/
def InitialPilotBound (n : ℕ) (C : ℝ) : Prop :=
  let w := fundedPhysicalWindow n instanceData ∅
  ∀ D ⊆ physicalPool n, gradeSum (gradeCost 280 n) D ≤ 576 → D.card ≤ 12 →
    w.pilotCount D ≤ C*w.refMass D

def TableCap (B : ℝ) : Prop :=
  ∀ j t : ℕ, j ≤ 12 → t ≤ 576 →
    |instanceData.m j t| + instanceData.r j t ≤ B ∧ instanceData.L j t ≤ B

def TotalGradeBound (n : ℕ) (A : ℝ) : Prop :=
  let w := fundedPhysicalWindow n instanceData ∅
  ∀ V ∈ w.visibleFamily instanceData,
    (∑ D ∈ w.extensionFamily V, w.refMass D) ≤ A * w.refMass V

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem initial_approx {n : ℕ} {η κ A B C : ℝ} {V : Finset ℕ}
    (hn : 2 ≤ n) (hη : 0 < η) (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcap : TableCap B) (hfull : TotalGradeBound n A) (hpilot : InitialPilotBound n C)
    (hV : V ∈ (fundedPhysicalWindow n instanceData ∅).visibleFamily instanceData)
    (hi : ((fundedPhysicalWindow n instanceData ∅).lo V).card ≤ instanceData.N)
    (hgood : V ∉ physicalBad n η κ) :
    ∃ M, (fundedPhysicalWindow n instanceData ∅).Approx instanceData V M
        (2*η*A + (B+C)*κ) := by
  let w := fundedPhysicalWindow n instanceData ∅
  have hw : w.Fits instanceData := fundedPhysicalWindow_fits hn instanceRules instance_nonneg ∅
  have hVs : V ⊆ w.low ∪ w.high := vis_sub hV
  have hpool : w.low ∪ w.high = physicalPool n := physical_pool_eq n ∅
  have hm := regular_bad_mass hn hκ hV hi hgood
  refine approx_of_local_error (w := w) (p := instanceData) (physicalBad n η κ)
    hw.sep (show 0 ≤ 2*η by positivity) (add_nonneg hB hC) (mass_nonneg hw V)
    (hfull V hV) hm (fun _ _ => mass_nonneg hw _) le_rfl
    (fun _ _ _ _ => instanceRules.radius _ _) ?_ ?_
  · intro D hD hu
    obtain ⟨hj,hs⟩ := pilot_bounds hw hV hD hu
    have hsub : D ⊆ physicalPool n := hpool ▸ (extensionFamily_sub hVs hD).2
    have hj' : D.card ≤ 12 := hj.trans (by decide)
    have hdom := physicalDomain_intro hsub hj' hs
    split
    · exact clippedPilot_error_le_of_upper D (instanceRules.radius _ _) (mass_nonneg hw D)
        (hcap D.card (w.grade D) hj' hs).1 (hpilot D hsub hs hj')
    · rename_i h
      exact (physical_good_errors hn hη hdom h).1
  · intro D hD hu
    have hsub := (extensionFamily_sub hVs hD).2
    obtain ⟨hj,hs⟩ := reserve_bounds hw hsub hu
    have hs' : w.grade D ≤ 576 := hs.trans (by decide)
    have hdom := physicalDomain_intro (hpool ▸ hsub) hj hs'
    split
    · have hw₀ := physicalWindow_fits hn instanceRules ∅
      have ht := (hcap D.card (w.grade D) hj hs').2
      exact reserve_compare_cap hw₀ hu (instance_nonneg _ _) (ht.trans (le_add_of_nonneg_right hC))
    · rename_i h
      exact (physical_good_errors hn hη hdom h).2 hu

end

end LegendreFloor.RedA.Cert

end PartCertInitialApprox

section PartProjectionRetention

open Finset

namespace LegendreFloor.RedA.ProjectionWindow
noncomputable section

private theorem filteredCard_drop {I J : Finset ℕ} (hJ : J ⊆ I)
    (P : ℕ → Prop) [DecidablePred P] :
    ((I.filter P).card : ℝ) - (J.filter P).card = ((I \ J).filter P).card := by
  have he : (I.filter P \ J.filter P) = (I \ J).filter P := by
    ext m
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [← he, cast_card_sdiff (filter_subset_filter P hJ)]

private theorem filteredCard_drop_le {I J : Finset ℕ} (hJ : J ⊆ I)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ m, P m → Q m) :
    ((I.filter P).card : ℝ) - (J.filter P).card ≤ ((I \ J).filter Q).card := by
  rw [filteredCard_drop hJ P]
  have hs : (I \ J).filter P ⊆ (I \ J).filter Q := by
    intro m hm
    obtain ⟨hm, hPm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm, hPQ m hPm⟩
  exact_mod_cast card_le_card hs

private theorem pilot_drop {w' : ProjectionWindow} {p : ProjectionData}
    {J : Finset ℕ} (hJ : J ⊆ w'.I) (V D : Finset ℕ) (M : Finset ℕ → ℝ) :
    (({w' with I := J} : ProjectionWindow).funded p).pilotError p V M D ≤
      (w'.funded p).pilotError p V M D + ((matchingRows (w'.I \ J) w'.σ D).card : ℝ) := by
  classical
  let w : ProjectionWindow := {w' with I := J}
  change (w.funded p).pilotError p V M D ≤ _
  by_cases huse : w'.usePilot p V D
  · have he : (w.funded p).usePilot p V D := huse
    have he' : (w'.funded p).usePilot p V D := huse
    unfold pilotError
    rw [ite_eq_left he, ite_eq_left he']
    let a := w.pilotCount D
    let b := w'.pilotCount D
    let Q := w'.refMass D * M D
    let los : ℝ := (matchingRows (w'.I \ J) w'.σ D).card
    change |a-Q| ≤ |b-Q| + los
    let P := fun m => w'.lo (w'.σ m) = w'.lo D ∧ D ⊆ w'.σ m
    have hle : a ≤ b := by
      change ((J.filter P).card : ℝ) ≤ ((w'.I.filter P).card : ℝ)
      exact_mod_cast card_le_card (filter_subset_filter P hJ)
    have hD : b-a ≤ los := by
      change ((w'.I.filter P).card : ℝ) - (J.filter P).card ≤
        (((w'.I \ J).filter (fun m => D ⊆ w'.σ m)).card : ℝ)
      exact filteredCard_drop_le hJ P _ (fun _ hm => hm.2)
    calc
      _ = |(b-Q)+(a-b)| := by congr 1; ring
      _ ≤ |b-Q| + |a-b| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]; gcongr
  · have he : ¬ (w.funded p).usePilot p V D := huse
    have he' : ¬ (w'.funded p).usePilot p V D := huse
    unfold pilotError
    rw [ite_eq_right he, ite_eq_right he', zero_add]
    exact Nat.cast_nonneg _

private theorem reserve_drop {w' : ProjectionWindow} {p : ProjectionData}
    {J : Finset ℕ} (hJ : J ⊆ w'.I) (hw : w'.Fits p) (hL : ∀ j s, 0 ≤ p.L j s) (D : Finset ℕ) :
    (({w' with I := J} : ProjectionWindow).funded p).reserveError p D ≤
      (w'.funded p).reserveError p D + ((matchingRows (w'.I \ J) w'.σ D).card : ℝ) := by
  classical
  let w : ProjectionWindow := {w' with I := J}
  change (w.funded p).reserveError p D ≤ _
  by_cases huse : w'.useReserve p D
  · have hT' : 0 ≤ w'.targetReserve p D := mul_nonneg (mass_nonneg hw D) (hL _ _)
    have hT : 0 ≤ w.targetReserve p D := hT'
    have he : w.useReserve p D := huse
    rw [funded_reserveError he hT, funded_reserveError huse hT']
    let a := w.exactCount D
    let b := w'.exactCount D
    let T := w'.targetReserve p D
    let los : ℝ := (matchingRows (w'.I \ J) w'.σ D).card
    change max 0 (T-a) ≤ max 0 (T-b) + los
    have hlos : 0 ≤ los := Nat.cast_nonneg _
    have hD : b-a ≤ los := by
      change ((w'.I.filter (fun m => w'.σ m = D)).card : ℝ) -
        (J.filter (fun m => w'.σ m = D)).card ≤
        (((w'.I \ J).filter (fun m => D ⊆ w'.σ m)).card : ℝ)
      exact filteredCard_drop_le hJ _ _ (fun _ h => h.symm ▸ Subset.rfl)
    refine max_le (add_nonneg (le_max_left _ _) hlos) ?_
    linarith only [hD, le_max_right 0 (T-b)]
  · have he : ¬ (w.funded p).useReserve p D := huse
    have he' : ¬ (w'.funded p).useReserve p D := huse
    unfold reserveError
    rw [ite_eq_right he, ite_eq_right he', zero_add]
    exact Nat.cast_nonneg _

private theorem loss_over_labels {w' : ProjectionWindow} {J : Finset ℕ} {V S : Finset ℕ}
    {N : ℕ} (hcard : ∀ m ∈ w'.I, (w'.σ m).card ≤ N) :
    (∑ D ∈ Icc V S, ((matchingRows (w'.I \ J) w'.σ D).card : ℝ)) ≤
      (2 : ℝ)^N * (matchingRows (w'.I \ J) w'.σ V).card := by
  let R := matchingRows (w'.I \ J) w'.σ V
  have hcount (m : ℕ) (hm : m ∈ R) : ((w'.σ m).powerset).card ≤ 2^N := by
    rw [card_powerset]
    have hmI := (mem_sdiff.mp (mem_filter.mp hm).1).1
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hcard m hmI)
  have hbound := signatureLoss_sum_le R (Icc V S) (fun m => (w'.σ m).powerset) (2^N) hcount
  push_cast at hbound
  apply le_trans _ hbound
  refine sum_le_sum fun D hD => ?_
  have he : matchingRows (w'.I \ J) w'.σ D =
      R.filter (fun m => D ∈ (w'.σ m).powerset) := by
    ext m
    simp only [matchingRows, R, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨⟨h.1, (show V ⊆ D from (mem_Icc.mp hD).1).trans h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]

/-- A further deletion of retained rows preserves the approximation estimates
with an error given by the label multiplicity times the number of deleted rows. -/
theorem approx_retain {w' : ProjectionWindow} {p : ProjectionData} {V : Finset ℕ}
    {M : Finset ℕ → ℝ} {ε δ : ℝ} (J : Finset ℕ) (hJ : J ⊆ w'.I)
    (hV : V ∈ w'.visibleFamily p)
    (hcard : ∀ m ∈ w'.I, (w'.σ m).card ≤ 2800)
    (ha : (w'.funded p).Approx p V M ε)
    (hL : ∀ j s, 0 ≤ p.L j s) (hw : w'.Fits p)
    (hloss : ((matchingRows (w'.I \ J) w'.σ V).card : ℝ) ≤ δ*w'.refMass V) :
    (({w' with I := J} : ProjectionWindow).funded p).Approx p V M (ε+2^2800*δ) := by
  let w : ProjectionWindow := {w' with I := J}
  let A := Icc V (w'.low ∪ w'.high)
  let r := w'.refMass V
  have hsub : V ⊆ w'.low ∪ w'.high := vis_sub hV
  have hcost : (∑ D ∈ A, ((matchingRows (w'.I \ J) w'.σ D).card : ℝ)) ≤ 2^2800*(δ*r) :=
    (loss_over_labels (V := V) (J := J) hcard).trans (mul_le_mul_of_nonneg_left hloss (by positivity))
  have hsum (f₀ f₁ : Finset ℕ → ℝ)
      (he : ∀ D, f₁ D ≤ f₀ D + ((matchingRows (w'.I \ J) w'.σ D).card : ℝ))
      (h₀ : (w'.funded p).extensionSum V f₀ ≤ ε*r) :
      (w.funded p).extensionSum V f₁ ≤ (ε+2^2800*δ)*r := by
    have ht (F : Finset ℕ → ℝ) : w'.extensionSum V F = ∑ D ∈ A, F D :=
      extensionSum_eq_Icc hw.sep hsub F
    change w'.extensionSum V f₀ ≤ ε*r at h₀
    rw [ht] at h₀
    change w'.extensionSum V f₁ ≤ _
    rw [ht]
    calc
      _ ≤ ∑ D ∈ A, (f₀ D + ((matchingRows (w'.I \ J) w'.σ D).card : ℝ)) :=
        sum_le_sum fun D _ => he D
      _ = (∑ D ∈ A, f₀ D) + ∑ D ∈ A, ((matchingRows (w'.I \ J) w'.σ D).card : ℝ) :=
        sum_add_distrib
      _ ≤ ε*r + 2^2800*(δ*r) := add_le_add h₀ hcost
      _ = _ := by rw [add_mul, mul_assoc]
  refine ⟨ha.close, ?_, ?_⟩
  · exact hsum _ _ (fun D => pilot_drop hJ V D M) ha.pilot
  · exact hsum _ _ (reserve_drop hJ hw hL) ha.exactReserve

end
end LegendreFloor.RedA.ProjectionWindow

end PartProjectionRetention

section PartCertTolerance

open Finset

namespace LegendreFloor.RedA.Cert

open ProjectionWindow

noncomputable section

/-- Match both error scales to a common arbitrarily small tolerance. -/
theorem choose_error_scale (k : ℝ) (_hk : 0 < k) {A B C R δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ (2*t*A + (B+C)*t) + k*(R*2^11*t) = δ := by
  let s := 2*A + (B+C) + k*(R*2^11)
  have hs : 0 < s := by unfold s; positivity
  let t := δ/s
  have ht : s*t = δ := mul_div_cancel₀ δ hs.ne'
  refine ⟨t, div_pos hδ hs, ?_⟩
  apply Eq.trans _ ht
  change (2*t*A + (B+C)*t) + k*(R*2^11*t) = (2*A + (B+C) + k*(R*2^11))*t
  ring

private theorem matching_loss_eq (I J : Finset ℕ) (σ : ℕ → Finset ℕ) (V : Finset ℕ) :
    matchingRows (I \ J) σ V = (matchingRows I σ V).filter (fun m => m ∉ J) := by
  ext m
  simp only [matchingRows,mem_filter,mem_sdiff]
  tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem retain_with_loss {n : ℕ} {V : Finset ℕ} (hn : 2 ≤ n)
    (bad : Finset (Finset ℕ)) {ε δ : ℝ} {M : Finset ℕ → ℝ}
    (hV : V ∈ (fundedPhysicalWindow n instanceData bad).visibleFamily instanceData)
    (ha : (fundedPhysicalWindow n instanceData ∅).Approx instanceData V M ε)
    (hcard : ∀ m ∈ modelWindow n, (markedSignature (physicalPool n) m).card ≤ 2800)
    (hloss : let w := fundedPhysicalWindow n instanceData bad
             (((matchingRows (eligibleRows n 280 1) w.σ V).filter (fun m => m ∉ w.I)).card:ℝ) ≤
               δ*w.refMass V) :
    (fundedPhysicalWindow n instanceData bad).Approx instanceData V M (ε+2^2800*δ) := by
  let base := physicalWindow n instanceData ∅
  let w := fundedPhysicalWindow n instanceData bad
  have hi : base.I = eligibleRows n 280 1 := initial_interval n
  have hs : base.σ = markedSignature (physicalPool n) := by
    have hpool : base.low ∪ base.high = physicalPool n :=
      gradePool_union n 280 126 1 (by decide) (by decide)
    exact congrArg markedSignature hpool
  have hJ : w.I ⊆ base.I := hi ▸ physicalWindow_subset_eligible n instanceData bad
  have hc : ∀ m ∈ base.I, (base.σ m).card ≤ 2800 := by
    rw [hs]
    exact fun m hm => hcard m (physicalWindow_subset n instanceData ∅ hm)
  have hl : ((matchingRows (base.I \ w.I) base.σ V).card:ℝ) ≤ δ*base.refMass V := by
    rw [matching_loss_eq, hi]
    exact hloss
  exact approx_retain (w' := base) w.I hJ hV hc ha instance_nonneg
    (physicalWindow_fits hn instanceRules ∅) hl

end

end LegendreFloor.RedA.Cert

end PartCertTolerance
