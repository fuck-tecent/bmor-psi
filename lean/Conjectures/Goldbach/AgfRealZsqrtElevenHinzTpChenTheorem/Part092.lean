import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part081
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part086
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part088
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part090
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part024

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part092.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzVaughan HinzDivisorMoment
  HinzMitsuiUnweightedSector HinzMitsuiMertens HinzColemanCertifiedMargin
  HinzRosserPrimeBox HinzRosserMainRecurrence HinzSieveTailMass
open scoped Classical BigOperators
noncomputable section
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_coprime_iff_not_dvd {p q : Id} (hp : Prime p) :
    IsCoprime p q ↔ ¬p∣q := by
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.dvd_iff_le]
  constructor
  · intro h h'
    have e : p=⊤ := (sup_eq_left.mpr h').symm.trans h
    exact (Ideal.isPrime_of_prime hp).ne_top e
  · intro h
    by_contra he
    have hh := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    exact h (le_sup_right.trans_eq (hh.eq_of_le he (le_sup_left : p≤ p⊔q)).symm)

theorem rosser_exactMass_eq_direct_density {ξ : GZ} {z : ℝ} (hz : 0≤ z) :
    exactMass directDensity (rosserPrimes ξ z)=directSieveDensity ξ z := by
  let L := rosserPrimes ξ z
  have hL : L.toFinset=paperSmallPrimes ξ z := by
    ext p
    rw [List.mem_toFinset,mem_rosserPrimes]
  have hS : paperSmallPrimes ξ z =
      (lemma2SmallPrimes z).filter (fun p=> IsCoprime p (prin ξ)) := by
    ext p
    simp only [paperSmallPrimes,Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1,(prime_coprime_iff_not_dvd ((mem_lemma2SmallPrimes hz).1 h.1).1).2 h.2⟩
    · intro h
      exact ⟨h.1,(prime_coprime_iff_not_dvd ((mem_lemma2SmallPrimes hz).1 h.1).1).1 h.2⟩
  change (L.map (fun p=>1-directDensity p)).prod=_
  rw [←List.prod_toFinset _ (rosser_nodup ξ z),hL,hS,directSieveDensity]
  refine Finset.prod_congr rfl (fun p hp=>?_ )
  have hp' := ((mem_lemma2SmallPrimes hz).1 (Finset.mem_filter.mp hp).1).1
  have hN := GoldenDirectSieve.sieveN_ge p
  have h1 : GoldenDirectSieve.sieveN p-1≠0 := by linarith
  rw [directDensity,badEulerFactor]
  field_simp [h1]
  ring


def ActualRawNormalizedScore : Prop :=
  ∃ X₀ : ℝ, 1< X₀ ∧ ∀ x≥ X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
    (39/40:ℝ)*scoreMargin*exactMass directDensity (rosserPrimes ξ (lemma2PaperZ x)) ≤
      rawWeightedRosserMain ξ x 147

theorem actualRawRosserLower_of_normalized_score {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (hscore : ActualRawNormalizedScore) : ActualRawRosserLower r s := by
  obtain ⟨Xc,hXc,hC⟩ := exact_density_certified_margin ht hn hr
  obtain ⟨Xs,hXs,hS⟩ := hscore
  refine ⟨max Xc Xs,hXc.trans_le (le_max_left _ _),?_⟩
  intro ξ hξr hξs x hx _
  have hXc' : Xc≤ x := (le_max_left _ _).trans hx
  have hXs' : Xs≤ x := (le_max_right _ _).trans hx
  have hx1 := hXc.trans_le hXc'
  have hx0 := zero_lt_one.trans hx1
  have hξ : ξ≠0 := by
    intro e
    rw [e] at hξr
    simp [σ] at hξr
  have hN : normI (prin ξ)≤ x := (norm_prin ht hn hξr.le hξs.le).le
  have hc := hC x hXc' ξ hξ hN
  have hs := hS x hXs' ξ hξ hN
  have hz : 0≤ lemma2PaperZ x := Real.rpow_nonneg hx0.le _
  rw [rosser_exactMass_eq_direct_density hz] at hs
  have hZ : lemma2PaperZ x=x^(1/10:ℝ) := rfl
  rw [←hZ] at hc
  have h := (mul_le_mul_of_nonneg_left hc (show 0≤(39/40:ℝ) by norm_num))
  have hκ := switch_idealDensity_pos hn hr
  have hLog := Real.log_pos hx1
  calc
    _ ≤ (39/40:ℝ)*((105/100:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x)) := by
      have hpos := (paperSwitchSingularFactor_pos ξ).le
      rw [←mul_div_assoc,←mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hpos) (by positivity)
    _ ≤ _ := h.trans (by simpa only [mul_assoc] using hs)

end
end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzVaughan HinzDivisorMoment
  HinzRosserPrimeBox HinzRosserMainRecurrence HinzSieveTailMass HinzColemanCertifiedMargin
  HinzColemanDirectCertificate HinzRosserPruning HinzRosserFirstBreach HinzRosserBreachSupport
  HinzRosserPositiveLoss HinzRosserTotalRecurrence HinzIdealRosser HinzColemanExactStep
  HinzColemanRecursionIntegral
open scoped Classical BigOperators
noncomputable section


theorem upper_main_exact_add {α : Type*} [Monoid α] (w : α→ℝ) (stop : α→α→Bool) (L : List α) :
    prunedMass w stop false 1 L = exactMass w L+totalLoss w stop false 1 L := by
  have h := mass_first_breach_identity w stop false (1:α) L
  let B := firstBreaches stop false (1:α) L
  have he : B.map (breachMass w)=B.map (fun row=> -positiveLoss w row) := by
    apply List.map_congr_left
    intro row hr
    rcases row with ⟨P,T⟩
    have hodd : Odd P.length := Nat.odd_iff.mpr (by simpa using (breach_prefix_properties hr).2.2)
    unfold breachMass signedMass positiveLoss
    rw [hodd.neg_one_pow]
    ring
  have hneg (B : List (List α×List α)) :
      (B.map (fun row=> -positiveLoss w row)).sum= -(B.map (positiveLoss w)).sum := by
    induction B with
    | nil => simp
    | cons b B ih => simp [ih,add_comm]
  change exactMass w L-prunedMass w stop false 1 L=(B.map (breachMass w)).sum at h
  rw [he,hneg] at h
  change _=exactMass w L+(B.map (positiveLoss w)).sum
  linarith only [h]

theorem lower_main_of_normalizedLoss {D z U : ℝ} {L : List Id}
    (hP : ∀ p∈L,Prime p) (hs : 0< sieveParam D z)
    (h : normalizedLoss D z true L≤ U) :
    (1-U/sieveParam D z)*exactMass directDensity L≤
      prunedMass directDensity (normStop idealSize D) true 1 L := by
  let s := sieveParam D z
  let V := exactMass directDensity L
  let A := totalLoss directDensity (normStop idealSize D) true 1 L
  have hV := positive_exactMass L hP
  change s*(A/V)≤ U at h
  have hh : A≤(U/s)*V := by
    have hh : A/V≤ U/s := (le_div_iff₀ (show 0< s from hs)).mpr (by rw [mul_comm]; exact h)
    exact (div_le_iff₀ hV).mp hh
  rw [lower_main_exact_subtract]
  change _≤ V-A
  rw [sub_mul,one_mul]
  linarith only [hh]

theorem upper_main_of_normalizedLoss {D z U : ℝ} {L : List Id}
    (hP : ∀ p∈L,Prime p) (hs : 0< sieveParam D z)
    (h : normalizedLoss D z false L≤ U) :
    prunedMass directDensity (normStop idealSize D) false 1 L≤
      (1+U/sieveParam D z)*exactMass directDensity L := by
  let s := sieveParam D z
  let V := exactMass directDensity L
  let A := totalLoss directDensity (normStop idealSize D) false 1 L
  have hV := positive_exactMass L hP
  change s*(A/V)≤ U at h
  have hh : A≤(U/s)*V := by
    have hh : A/V≤ U/s := (le_div_iff₀ (show 0< s from hs)).mpr (by rw [mul_comm]; exact h)
    exact (div_le_iff₀ hV).mp hh
  rw [upper_main_exact_add]
  change V+A≤_
  rw [add_mul,one_mul]
  linarith only [hh]


theorem actual_raw_of_two_rows (ξ : GZ) (x : ℝ)
    (hr :
      let L := rosserPrimes ξ (lemma2PaperZ x)
      ((lowerAtFive:ℝ)-scoreMargin/60)*exactMass directDensity L ≤
        prunedMass directDensity (normStop idealSize (lemma2Cutoff x 147 (⊤:Id))) true 1 L)
    (he :
      let L := rosserPrimes ξ (lemma2PaperZ x)
      (∑ p∈lemma2PaperPrimes ξ x,
        directDensity p*prunedMass directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L) ≤
      ((edgeUpper:ℝ)+scoreMargin/60)*exactMass directDensity L) :
    (39/40:ℝ)*scoreMargin*exactMass directDensity (rosserPrimes ξ (lemma2PaperZ x)) ≤
      rawWeightedRosserMain ξ x 147 := by
  let V := exactMass directDensity (rosserPrimes ξ (lemma2PaperZ x))
  have h : ((lowerAtFive:ℝ)-scoreMargin/60)*V -
      ((edgeUpper:ℝ)+scoreMargin/60)*V/2 ≤ rawWeightedRosserMain ξ x 147 :=
    sub_le_sub hr (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ)≤2))
  have heq : (39/40:ℝ)*scoreMargin*V =
      ((lowerAtFive:ℝ)-scoreMargin/60)*V-((edgeUpper:ℝ)+scoreMargin/60)*V/2 := by
    unfold scoreMargin
    ring
  change (39/40:ℝ)*scoreMargin*V≤_
  rwa [heq]


def ActualRosserLossBounds : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ X₀ : ℝ, 1< X₀ ∧ ∀ x≥ X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤ x →
    let L := rosserPrimes ξ (lemma2PaperZ x)
    let V := exactMass directDensity L
    totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 (⊤:Id))) true 1 L/V ≤
        (1+ε)*(1-(lowerAtFive:ℝ)) ∧
    (∑ p∈lemma2PaperPrimes ξ x, directDensity p*
      (1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/V)) ≤
        (1+ε)*(edgeUpper:ℝ)+ε

theorem actual_raw_normalized_of_loss_bounds (h : ActualRosserLossBounds) :
    ActualRawNormalizedScore := by
  let c := 1+|1-(lowerAtFive:ℝ)|+|(edgeUpper:ℝ)|
  let e := scoreMargin/(60*c)
  have hc : 0< c := by unfold c; positivity
  have he : 0< e := div_pos scoreMargin_pos (by positivity)
  have heq : e*c=scoreMargin/60 := by
    unfold e
    field_simp [hc.ne']
  obtain ⟨X,hX,hX'⟩ := h e he
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hN
  let L := rosserPrimes ξ (lemma2PaperZ x)
  let V := exactMass directDensity L
  have hx0 := zero_lt_one.trans (hX.trans_le hx)
  have hz : 0≤ lemma2PaperZ x := Real.rpow_nonneg hx0.le _
  have hP (p : Id) (hp : p∈L) : Prime p :=
    ((mem_lemma2SmallPrimes hz).1 (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1).1
  have hV : 0< V := positive_exactMass L hP
  have hlo : e*(1-(lowerAtFive:ℝ))≤ scoreMargin/60 := by
    rw [←heq]
    apply mul_le_mul_of_nonneg_left _ he.le
    unfold c
    linarith only [le_abs_self (1-(lowerAtFive:ℝ)),abs_nonneg (edgeUpper:ℝ)]
  have hup : e*((edgeUpper:ℝ)+1)≤ scoreMargin/60 := by
    rw [←heq]
    apply mul_le_mul_of_nonneg_left _ he.le
    unfold c
    linarith only [le_abs_self (edgeUpper:ℝ),abs_nonneg (1-(lowerAtFive:ℝ))]
  obtain ⟨hl,hu⟩ := hX' x hx ξ hξ hN
  apply actual_raw_of_two_rows
  · dsimp only
    rw [lower_main_exact_subtract]
    let A := totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 (⊤:Id))) true 1 L
    change A/V≤_ at hl
    change ((lowerAtFive:ℝ)-scoreMargin/60)*V≤ V-A
    have h : A≤(1-(lowerAtFive:ℝ)+scoreMargin/60)*V :=
      (div_le_iff₀ hV).mp (hl.trans (by nlinarith only [hlo]))
    nlinarith only [h]
  · let U (p : Id) := totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L
    have heSum :
        (∑ p∈lemma2PaperPrimes ξ x, directDensity p*
          prunedMass directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L) =
        (∑ p∈lemma2PaperPrimes ξ x, directDensity p*(1+U p/V))*V := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _=>?_ )
      rw [upper_main_exact_add]
      change directDensity p*(V+U p)=_
      field_simp [hV.ne'] <;> ring
    change (∑ p∈lemma2PaperPrimes ξ x, directDensity p*
      prunedMass directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L) ≤ _
    rw [heSum]
    apply mul_le_mul_of_nonneg_right _ hV.le
    exact hu.trans (by nlinarith only [hup])

theorem actualRawRosserLower_of_loss_bounds {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (h : ActualRosserLossBounds) : ActualRawRosserLower r s :=
  actualRawRosserLower_of_normalized_score ht hn hr (actual_raw_normalized_of_loss_bounds h)

end
end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzColemanExactStep HinzColemanRecursionIntegral HinzColemanActualPartition
  HinzColemanPointwiseTable HinzColemanDirectCertificate HinzColemanDirectWitness HinzColemanProfile
  HinzRosserPruning HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzSieveTailMass
  HinzVaughan HinzDivisorMoment HinzRosserPrimeBox HinzIdealRosser GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators

theorem root_loss_from_actual_profile {x ε : ℝ} (hε : 0≤ε)
    (ξ : GZ)
    (hJ : let s := sieveParam (lemma2Cutoff x 147 (⊤:Id)) (lemma2PaperZ x)
      5-1/24≤ s ∧ s≤5)
    (hProfile : let z := lemma2PaperZ x
      let D := lemma2Cutoff x 147 (⊤:Id)
      let L := rosserPrimes ξ z
      normalizedLoss D z true L≤(1+ε)*lProfile (meshIndex true (sieveParam D z))) :
    let L := rosserPrimes ξ (lemma2PaperZ x)
    totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 (⊤:Id))) true 1 L/
        exactMass directDensity L ≤ (1+ε)*(1-(lowerAtFive:ℝ)) := by
  dsimp only at *
  let z := lemma2PaperZ x
  let D := lemma2Cutoff x 147 (⊤:Id)
  let L := rosserPrimes ξ z
  let s := sieveParam D z
  have hs : 0< s := (by norm_num : (0:ℝ)<5-1/24).trans_le hJ.1
  let T := totalLoss directDensity (normStop idealSize D) true 1 L/exactMass directDensity L
  have hh := top_pointwise_score hJ.1 hJ.2
  unfold normalizedLoss at hProfile
  change s*T≤_ at hProfile
  have h : T≤((1+ε)*lProfile (meshIndex true s))/s := (le_div_iff₀ hs).mpr (by rw [mul_comm T s]; exact hProfile)
  have he : (1:ℝ)-(lowerAtFive:ℝ)=lReal 71/(5-1/24) := by
    unfold lowerAtFive Lq lReal
    push_cast
    ring
  change T≤_
  rw [he]
  exact (h.trans_eq (mul_div_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hh (by linarith))

noncomputable def edgePointEnvelope (v : ℝ) : ℝ :=
  let i := ⌊24*(v-1)⌋₊
  1+uReal (i-1)/(1+((i-1:ℕ):ℝ)/24)

theorem bound_each_edge_loss {x ε : ℝ} (hε : 0≤ε) (ξ : GZ) (p : Id)
    (hV : let v := 5-10*(Real.log (normI p)/Real.log x)
      let s := sieveParam (lemma2Cutoff x 147 p) (lemma2PaperZ x)
      (5:ℝ)/3< v ∧ v<4 ∧ v-1/24≤ s ∧ s≤ v)
    (hProfile : let z := lemma2PaperZ x
      let D := lemma2Cutoff x 147 p
      let L := rosserPrimes ξ z
      normalizedLoss D z false L≤(1+ε)*uProfile (meshIndex false (sieveParam D z))) :
    let L := rosserPrimes ξ (lemma2PaperZ x)
    1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/
      exactMass directDensity L ≤ (1+ε)*edgePointEnvelope (5-10*(Real.log (normI p)/Real.log x)) := by
  dsimp only at *
  let v := 5-10*(Real.log (normI p)/Real.log x)
  let z := lemma2PaperZ x
  let D := lemma2Cutoff x 147 p
  let L := rosserPrimes ξ z
  let s := sieveParam D z
  let T := totalLoss directDensity (normStop idealSize D) false 1 L/exactMass directDensity L
  obtain ⟨hv,hv',hs₁,hs₂⟩ := hV
  have hs : 0< s := by change v-1/24≤ s at hs₁; change (5:ℝ)/3< v at hv; linarith
  have hh := (edge_pointwise_score hv hv' hs₁ hs₂).2.2
  unfold normalizedLoss at hProfile
  change s*T≤_ at hProfile
  have h : T≤((1+ε)*uProfile (meshIndex false s))/s := (le_div_iff₀ hs).mpr (by rw [mul_comm T s]; exact hProfile)
  have ht := (h.trans_eq (mul_div_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hh (by linarith))
  change 1+T≤(1+ε)*edgePointEnvelope v
  unfold edgePointEnvelope
  nlinarith only [ht,hε]

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzColemanActualFar
open HinzColemanActualPartition HinzColemanActualCells HinzColemanExactStep HinzColemanRecursionIntegral
open HinzColemanGridGeometry HinzColemanUpperStop HinzColemanLargeParam
open HinzColemanDirectWitness HinzColemanDirectCertificate
open HinzSieveTailMass HinzRosserMainRecurrence HinzSieveDimensionOne HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem base_ge_one (even : Bool) : 1≤ parentBase even := by
  cases even <;> norm_num [parentBase]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem param_le_iff {D x : ℝ} (hD : 1< D) (hx : 1< x) :
    1≤ sieveParam D x ↔ x≤ D := by
  unfold sieveParam
  rw [le_div_iff₀ (Real.log_pos hx),one_mul]
  exact Real.log_le_log_iff (zero_lt_one.trans hx) (zero_lt_one.trans hD)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem actual_exactMass_inv_le {r s x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hx : 2≤ x) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    (exactMass directDensity L)⁻¹≤ levelConstant r s*Real.log x := by
  exact HinzColemanTailMoment.full_mass_inv_le ht hn hr hx L hL hP hNx

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem scaled_total_child_measure {r s D x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hD : 1< D) (hx : 2≤ x) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    sieveParam D x*rowSum L (suffixMeasure L)≤ levelConstant r s*Real.log D := by
  have hV := positive_exactMass L hP
  have hx1 : 1< x := by linarith
  have hS := (sieveParam_pos hD hx1).le
  rw [row_measure_sum]
  have ha : (1-exactMass directDensity L)/exactMass directDensity L≤(exactMass directDensity L)⁻¹ := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right (by linarith [hV.le]) hV.le
  refine (mul_le_mul_of_nonneg_left (ha.trans
    (actual_exactMass_inv_le ht hn hr hx L hL hP hNx)) hS).trans_eq ?_
  unfold sieveParam
  have hxL := (Real.log_pos hx1).ne'
  field_simp [hxL]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
noncomputable def farConstant (r s : ℝ) : ℝ := 32*(levelConstant r s)^6

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem scaledFarRows_actual_bound {r s D x H : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (even : Bool) (N : ℕ) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (hOrd : L.Pairwise (fun p q=> normI q≤ normI p))
    (hx : 2≤ x) (hD : 1< D) (hLogD : 2≤ Real.log D)
    (hH : 30*(1+Real.log (Real.log D))≤ H)
    (hNode : H+1≤ cellNode even N) :
    scaledFarRows D x even N L (fun z=> childNormalized D even z.1 z.2)≤
      farConstant r s*Real.exp (-H) := by
  let C := levelConstant r s
  let M := 32*C^5*Real.exp (-H)/Real.log D
  have hC : 0< C := levelConstant_pos ht hr
  have hDlog := Real.log_pos hD
  have hM : 0≤ M := by dsimp [M]; positivity
  have hx1 : 1< x := by linarith
  have hF (z : Row) (hz : z∈suffixRows L)
      (hv : cellBase even≤ sieveParam D (normI z.1))
      (hfar : N≤ childCell even (sieveParam D (normI z.1))) :
      childNormalized D even z.1 z.2≤ M := by
    obtain ⟨hp,hz'⟩ := suffixRow_mem hz
    have hPp := hP z.1 hp
    have hpN := GoldenDirectSieve.ge_two_norm hPp
    have hp1 : 1< normI z.1 := by linarith
    obtain ⟨hbase,hHalf,hDp⟩ := continuation_child_bounds even hD hPp hv
    let Y := D/normI z.1
    let W := normI z.1
    let S := sieveParam Y W
    have hS1 : 1≤ S := (base_ge_one (!even)).trans hbase
    have hS : 0< S := zero_lt_one.trans_le hS1
    have hW : W≤ Y := (param_le_iff hDp hp1).mp hS1
    have hY1 : 1≤ Real.log Y := by dsimp [Y]; linarith
    have hYD : Y≤ D := div_le_self (zero_le_one.trans hD.le) hp1.le
    have hH' : 30*(1+Real.log (Real.log Y))≤ H := by
      refine le_trans ?_ hH
      have hl := Real.log_le_log (zero_lt_one.trans hDp) hYD
      have hh := Real.log_le_log (zero_lt_one.trans_le hY1) hl
      linarith
    have hV : H≤ S := by
      let j := childCell even (sieveParam D (normI z.1))
      have hj : cellNode even N≤ cellNode even j := by
        unfold cellNode
        have hh : (N:ℝ)≤ j := by exact_mod_cast hfar
        linarith
      have hl := ((childCell_iff even hv j).mp rfl).1
      have he := sieveParam_child (zero_lt_one.trans hD) hp1
      have hn := hNode.trans (hj.trans hl)
      dsimp [S,Y,W]
      linarith
    have hS' := direct_normalized_high ht hn hr hpN hW hY1 (!even) z.2
      (hL.sublist hz') (fun p hp=> hP p (hz'.subset hp)) (suffixRow_order hOrd hz) (hH'.trans hV)
    rw [childNormalized_continue D even z.1 z.2 (continuation_of_domain even hD hPp hv) hS.ne']
    change normalizedLoss Y W (!even) z.2/S≤ M
    have hUpper : normalizedLoss Y W (!even) z.2≤16*C^5*Real.exp (-S)/Real.log Y := hS'
    calc
      _ ≤ (16*C^5*Real.exp (-S)/Real.log Y)/S := div_le_div_of_nonneg_right hUpper hS.le
      _ ≤ 16*C^5*Real.exp (-S)/Real.log Y := div_le_self (by positivity) hS1
      _ ≤ 16*C^5*Real.exp (-H)/(Real.log D/2) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by positivity)) (by linarith) |>.trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hHalf)
      _ = _ := by dsimp [M]; ring
  have hSum := rowSum_mono L (f:=fun z=> if cellBase even≤ sieveParam D (normI z.1) ∧
    N≤ childCell even (sieveParam D (normI z.1)) then
      suffixMeasure L z*childNormalized D even z.1 z.2 else 0)
    (g:=fun z=> M*suffixMeasure L z) (fun z hz=> by
      by_cases hi : cellBase even≤ sieveParam D (normI z.1) ∧ N≤ childCell even (sieveParam D (normI z.1))
      · rw [ite_eq_left hi,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hF z hz hi.1 hi.2) (positive_rowMeasure L hP hz)
      · rw [ite_eq_right hi]
        exact mul_nonneg hM (positive_rowMeasure L hP hz))
  unfold scaledFarRows
  rw [rowSum_smul] at hSum
  calc
    _ ≤ sieveParam D x*(M*rowSum L (suffixMeasure L)) := mul_le_mul_of_nonneg_left hSum (sieveParam_pos hD hx1).le
    _ = M*(sieveParam D x*rowSum L (suffixMeasure L)) := by ring
    _ ≤ M*(C*Real.log D) := mul_le_mul_of_nonneg_left
      (scaled_total_child_measure ht hn hr hD hx L hL hP hNx) hM
    _ = _ := by
      unfold farConstant
      dsimp [M,C]
      field_simp [hDlog.ne']

end Zsqrt3Chen.HinzColemanActualFar

end

section
namespace Zsqrt3Chen.HinzColemanInductionStep
open HinzColemanActualPartition HinzColemanActualCells HinzColemanActualFar HinzColemanExactStep
open HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanInductionSlack
open HinzColemanLargeParam HinzColemanUpperStop HinzColemanProfile HinzColemanProfileFloor
open HinzColemanDirectWitness HinzColemanDirectCertificate HinzSieveDimensionOne
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def recAmp (C D : ℝ) : ℝ := 1+C/(Real.log D)^(1/1000:ℝ)
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def stateProfile (even : Bool) (s : ℝ) : ℝ :=
  if even then lProfile (meshIndex even s) else uProfile (meshIndex even s)
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def childProfile (even : Bool) (j : ℕ) : ℝ :=
  if even then uProfile j else lProfile j
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def parentSeed (even : Bool) (s : ℝ) : ℝ :=
  if even then 0 else seed (meshIndex even s)+
    if meshIndex even s< tableSize then 1/100000 else 0

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem recAmp_ge_one {C D : ℝ} (hC : 0≤ C) (hD : 1< D) : 1≤ recAmp C D := by
  unfold recAmp
  exact le_add_of_nonneg_right (div_nonneg hC (Real.rpow_nonneg (Real.log_nonneg hD.le) _))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem profile_l_nonneg (j : ℕ) : 0≤ lProfile j :=
  (by positivity : 0≤(1/100000:ℝ)*Real.exp (-(j:ℝ)/30)/(2+(j:ℝ)/24)).trans (lProfile_positive_floor j)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem profile_u_nonneg (j : ℕ) : 0≤ uProfile j :=
  (by positivity : 0≤(1/100000:ℝ)*Real.exp (-(j:ℝ)/30)/(2+(j:ℝ)/24)).trans (uProfile_positive_floor j)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem stateProfile_ge_zero (even : Bool) (s : ℝ) : 0≤ stateProfile even s := by
  cases even
  · exact profile_u_nonneg _
  · exact profile_l_nonneg _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem childProfile_nonneg (even : Bool) (j : ℕ) : 0≤ childProfile even j := by
  cases even
  · exact profile_l_nonneg _
  · exact profile_u_nonneg _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem childProfile_exact (even : Bool) (s : ℝ) : stateProfile (!even) s =
    childProfile even (meshIndex (!even) s) := by cases even <;> rfl

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem node_sub_one_pos (even : Bool) (j : ℕ) : 0< cellNode even j-1 := by
  cases even <;> simp [cellNode,cellBase] <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def gridMass (even : Bool) (s : ℝ) (N : ℕ) : ℝ :=
  tilt*(1/24)*∑ j∈Finset.Ico (childCell even s) N,childProfile even j/(cellNode even j-1)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem gridMass_nonneg (even : Bool) (s : ℝ) (N : ℕ) : 0≤ gridMass even s N := by
  unfold gridMass
  have htilt : 0≤ tilt := by norm_num [tilt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>
    div_nonneg (childProfile_nonneg even j) (node_sub_one_pos even j).le))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem gridMass_profile_upper (even : Bool) (s : ℝ) (N : ℕ) (hN : tableSize≤ N) :
    parentSeed even s+gridMass even s N≤ stateProfile even s := by
  unfold gridMass parentSeed stateProfile
  rw [childCell_start]
  cases even
  · have hh (j : ℕ) : cellNode false j-1=2+(j:ℝ)/24 := by simp [cellNode,cellBase]; ring
    simpa only [Bool.false_eq_true,ite_false,childProfile,hh] using
      upperProfile_verified N (meshIndex false s) hN
  · have hh (j : ℕ) : cellNode true j-1=1+(j:ℝ)/24 := by simp [cellNode,cellBase]; ring
    simpa only [ite_true,childProfile,hh,zero_add] using
      lowerProfile_verified N (meshIndex true s) hN

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem upper_stop_eq_zero_of_three (D x : ℝ) (hD : 1< D) (L : List Id)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) (h3 : 3≤ sieveParam D x) :
    stopPart D x false L=0 := by
  rw [upper_stop_is_rowSum D x hD L hP]
  have hSum : rowSum L (fun z=> if sieveParam D (normI z.1)<3 then suffixMeasure L z else 0)=0 := by
    calc
      _ = rowSum L (fun _=>0) := by
        apply rowSum_congr
        intro z hz
        have hN := GoldenDirectSieve.ge_two_norm (hP z.1 (suffixRow_mem hz).1)
        have h := h3.trans (sieveParam_antitone hD (by linarith : 1< normI z.1) (hNx z.1 (suffixRow_mem hz).1))
        exact ite_eq_right (not_lt.mpr h) ..
      _ = _ := by simp [rowSum]
  rw [hSum,mul_zero]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem upper_stop_table_bound {r s D x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hD : 8< D) (hx : 1< x)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=> normI q≤ normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (hbase : 1≤ sieveParam D x)
    (hsmall : 9*sieveDensityConstant r s/Real.log D≤1/200000) :
    stopPart D x false L≤ seed (meshIndex false (sieveParam D x))+1/200000 := by
  have he := actual_upper_stop_seed ht hn hr hD hx L hL hord hP hNx
  have hix : ((meshIndex false (sieveParam D x):ℕ):ℝ)≤24*(sieveParam D x-1) := by
    unfold meshIndex parentBase
    exact Nat.floor_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hbase))
  have hm : max 0 (3-sieveParam D x)≤ seed (meshIndex false (sieveParam D x)) := by
    unfold seed
    exact max_le_max le_rfl (by linarith)
  change stopPart D x false L≤_
  exact he.trans (add_le_add hm hsmall)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem upper_high_seed_zero {v : ℝ} (hb : 1≤ v) (hi : tableSize≤ meshIndex false v) :
    3≤ v := by
  have hix : ((meshIndex false v:ℕ):ℝ)≤24*(v-1) := by
    unfold meshIndex parentBase
    exact Nat.floor_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hb))
  have hi' : (288:ℝ)≤(meshIndex false v:ℕ) := by
    exact_mod_cast (show 288≤ meshIndex false v from hi)
  linarith


set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem medium_bulk_bound {r s D x C : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (even : Bool) (N : ℕ) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=> normI q≤ normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x) (hx : 1< x) (hD : 1< D) (hC : 0≤ C)
    (hY : 2< D^((cellNode even N)⁻¹))
    (hGrid : ∀ {u v : ℝ},1≤ u → u≤ v → v-u≤1/24 → v≤ cellNode even N →
      (1+sieveDensityConstant r s*u/Real.log D)*(v-u+sieveDensityConstant r s*v^2/Real.log D)
        ≤(1001/1000:ℝ)*(1/24))
    (hIH : ∀ z∈suffixRows L, cellBase even≤ sieveParam D (normI z.1) →
      normalizedLoss (D/normI z.1) (normI z.1) (!even) z.2≤
        recAmp C (D/normI z.1)*stateProfile (!even) (sieveParam (D/normI z.1) (normI z.1))) :
    ∑ j∈Finset.Ico (childCell even (sieveParam D x)) N,
        scaledCellRows D x even j L (fun z=> childNormalized D even z.1 z.2) ≤
      (199/200:ℝ)*recAmp C D*gridMass even (sieveParam D x) N := by
  let A := recAmp C D
  let G (j : ℕ) := childProfile even j/(cellNode even j-1)
  have hA : 0≤ A := zero_le_one.trans (recAmp_ge_one hC hD)
  have hG (j) : 0≤ G j := div_nonneg (childProfile_nonneg _ _) (node_sub_one_pos _ _).le
  let M (j : ℕ) := (1001/1000:ℝ)*A*G j
  have hM (j) : 0≤ M j := mul_nonneg (mul_nonneg (by norm_num) hA) (hG j)
  have hF (j : ℕ) (z : Row) (hz : z∈suffixRows L)
      (hv : cellBase even≤ sieveParam D (normI z.1))
      (hj : childCell even (sieveParam D (normI z.1))=j) :
      childNormalized D even z.1 z.2≤ M j := by
    have hp := hP z.1 (suffixRow_mem hz).1
    have hp1 : 1< normI z.1 :=
      (by norm_num : (1:ℝ)<2).trans_le (GoldenDirectSieve.ge_two_norm hp)
    obtain ⟨hB,hHalf,hDp⟩ := continuation_child_bounds even hD hp hv
    let S := sieveParam (D/normI z.1) (normI z.1)
    have hS : 0< S := zero_lt_one.trans_le ((base_ge_one (!even)).trans hB)
    have hNode : cellNode even j-1≤ S := by
      have hh := ((childCell_iff even hv j).mp hj).1
      have he := sieveParam_child (zero_lt_one.trans hD) hp1
      dsimp [S]
      linarith
    have hIndex : meshIndex (!even) S=j :=
      (child_index_exact even (zero_lt_one.trans hD) hp1).trans hj
    have ih := hIH z hz hv
    rw [childProfile_exact,hIndex] at ih
    have hAmp : recAmp C (D/normI z.1)≤(1001/1000:ℝ)*A :=
      half_log_amplification (Real.log_pos hD) (Real.log_pos hDp) hHalf hC
    rw [childNormalized_continue D even z.1 z.2 (continuation_of_domain even hD hp hv) hS.ne']
    calc
      _ ≤ recAmp C (D/normI z.1)*childProfile even j/S :=
        div_le_div_of_nonneg_right ih hS.le
      _ ≤ (1001/1000:ℝ)*A*childProfile even j/(cellNode even j-1) := by
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAmp (childProfile_nonneg _ _)) hS.le).trans
          (div_le_div_of_nonneg_left (by positivity [childProfile_nonneg even j])
           (node_sub_one_pos _ _) hNode)
      _ = _ := by dsimp [M,G]; ring
  have hCell (j : ℕ) (hj : j< N) :
      scaledCellRows D x even j L (fun z=> childNormalized D even z.1 z.2)≤
        M j*((1001/1000:ℝ)*(1/24)) := by
    have hNod : cellNode even (j+1)≤ cellNode even N := by
      unfold cellNode
      have h : ((j+1:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      push_cast at h ⊢
      linarith
    have hExp : (cellNode even N)⁻¹≤(cellNode even (j+1))⁻¹ :=
      (inv_le_inv₀ (cellNode_pos even N) (cellNode_pos even (j+1))).mpr hNod
    exact scaledCellRows_bound ht hn hr even j L hL hord hP hNx hD hx
      (hY.trans_le (Real.rpow_le_rpow_of_exponent_le hD.le hExp)) (hM j)
      (fun hu huv hw hv=> hGrid hu huv hw (hv.trans hNod)) (by norm_num)
      (fun z=> childNormalized D even z.1 z.2) (hF j)
  calc
    _ ≤ ∑ j∈Finset.Ico (childCell even (sieveParam D x)) N, M j*((1001/1000:ℝ)*(1/24)) :=
      Finset.sum_le_sum (fun j hj=> hCell j (Finset.mem_Ico.mp hj).2)
    _ ≤ ∑ j∈Finset.Ico (childCell even (sieveParam D x)) N,
          ((199/200:ℝ)*A*(tilt*(1/24)))*G j := by
      apply Finset.sum_le_sum
      intro j hj
      dsimp [M]
      have he := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (1001/1000:ℝ)^2*(1/24)≤(199/200:ℝ)*tilt*(1/24) by
          norm_num [tilt]) hA) (hG j)
      convert he using 1 <;> ring
    _ = _ := by unfold gridMass
                rw [←Finset.mul_sum]
                dsimp only [G,A]
                ring

end Zsqrt3Chen.HinzColemanInductionStep

end

section
namespace Zsqrt3Chen.HinzColemanInductionGlue
open HinzColemanActualPartition HinzColemanActualCells HinzColemanActualFar HinzColemanExactStep
open HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanInductionSlack
open HinzColemanLargeParam HinzColemanUpperStop HinzColemanProfile HinzColemanProfileFloor
open HinzColemanDirectWitness HinzColemanDirectCertificate HinzColemanInductionStep
open HinzColemanTailAbsorption HinzSieveDimensionOne HinzVaughan HinzDivisorMoment
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def slidingHeight (D : ℝ) : ℝ := 30*(1+Real.log (Real.log D))
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def endGrid (D : ℝ) : ℕ := ⌊24*slidingHeight D⌋₊+72
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def highConstant (r s : ℝ) : ℝ := 16*(levelConstant r s)^5
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def initialConstant (r s : ℝ) : ℝ := highConstant r s + farConstant r s

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem slidingHeight_bounds {D : ℝ} (hLog : 1≤ Real.log D) (even : Bool) :
    tableSize≤ endGrid D ∧ slidingHeight D+1≤ cellNode even (endGrid D) ∧
      cellNode even (endGrid D)≤ slidingHeight D+6 := by
  have hH : 30≤ slidingHeight D := by
    unfold slidingHeight
    linarith [Real.log_nonneg hLog]
  unfold endGrid
  have h0 : 0≤24*slidingHeight D := by linarith
  have hf := Nat.floor_le h0
  have hf' := Nat.lt_floor_add_one (24*slidingHeight D)
  refine ⟨?_,?_,?_⟩
  · unfold tableSize
    have hh : 720≤⌊24*slidingHeight D⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  · unfold cellNode cellBase
    push_cast
    cases even <;> norm_num <;> linarith only [hf']
  · unfold cellNode cellBase
    push_cast
    cases even <;> norm_num <;> linarith only [hf]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem meshIndex_le_height (even : Bool) {s H : ℝ} (hb : parentBase even≤ s) (hH : s≤ H) :
    ((meshIndex even s:ℕ):ℝ)≤24*H := by
  unfold meshIndex
  have h := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ)≤24) (sub_nonneg.mpr hb))
  linarith [base_ge_one even]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
def LargeConditions (r s D : ℝ) : Prop :=
  8< D ∧ 2≤ Real.log D ∧ slidingHeight D+6≤ Real.log D ∧
  150*initialConstant r s≤(1/200:ℝ)*(1/100000)*slidingHeight D ∧
  initialConstant r s≤(1/200000:ℝ)*slidingHeight D ∧
  9*sieveDensityConstant r s/Real.log D≤1/200000 ∧
  ∀ {u v : ℝ},1≤ u → u≤ v → v-u≤1/24 → v≤ slidingHeight D+6 →
    (1+sieveDensityConstant r s*u/Real.log D)*(v-u+sieveDensityConstant r s*v^2/Real.log D)
      ≤(1001/1000:ℝ)*(1/24)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem initialConstant_nonneg {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    0≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant highConstant farConstant
  positivity

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem farConstant_le_initial {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    farConstant r s≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant highConstant
  exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem highConstant_le_initial {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    highConstant r s≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant farConstant
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem actual_large_step {r s D x C : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (even : Bool) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=> normI q≤ normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x) (hx : 2≤ x) (hC : 0≤ C) (hCond : LargeConditions r s D)
    (hbase : parentBase even≤ sieveParam D x)
    (hIH : ∀ z∈suffixRows L, cellBase even≤ sieveParam D (normI z.1) →
      normalizedLoss (D/normI z.1) (normI z.1) (!even) z.2≤
        recAmp C (D/normI z.1)*stateProfile (!even) (sieveParam (D/normI z.1) (normI z.1))) :
    normalizedLoss D x even L≤ recAmp C D*stateProfile even (sieveParam D x) := by
  obtain ⟨hD8,hLog,hY0,hTailK,hTailAbs,hSeed,hGrid⟩ := hCond
  let S := sieveParam D x
  let H := slidingHeight D
  let N := endGrid D
  let R := stateProfile even S
  let A := recAmp C D
  have hR := stateProfile_ge_zero even S
  have hD : 1< D := by linarith
  have hx1 : 1< x := by linarith
  have hLog1 : 1≤ Real.log D := by linarith
  have hS1 : 1≤ S := (base_ge_one even).trans hbase
  have hxD := (param_le_iff hD hx1).mp hS1
  have hH : 1≤ H := by unfold H slidingHeight; linarith [Real.log_nonneg hLog1]
  have hA : 1≤ A := recAmp_ge_one hC hD
  have hK := initialConstant_nonneg ht hr
  have hBound {m : ℝ} (hm : H≤ m) (hi : ((meshIndex even S:ℕ):ℝ)≤24*m) :
      initialConstant r s*Real.exp (-m)≤(1/200:ℝ)*R := by
    have hh := exponential_tail_floor (hH.trans hm) hK (by norm_num : (0:ℝ)<1/200)
      (hTailK.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) (meshIndex even S) hi
    cases even
    · exact hh.2
    · exact hh.1
  by_cases hSH : H≤ S
  · have h := direct_normalized_high ht hn hr hx hxD hLog1 even L hL hP hNx hSH
    change normalizedLoss D x even L≤ A*R
    calc
      _ ≤ highConstant r s*Real.exp (-S)/Real.log D := h
      _ ≤ highConstant r s*Real.exp (-S) := div_le_self
        (mul_nonneg (by unfold highConstant; positivity [levelConstant_pos ht hr]) (Real.exp_nonneg _)) hLog1
      _ ≤ initialConstant r s*Real.exp (-S) :=
        mul_le_mul_of_nonneg_right (highConstant_le_initial ht hr) (Real.exp_nonneg _)
      _ ≤ (1/200:ℝ)*R := hBound hSH (meshIndex_le_height even hbase le_rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (1/200:ℝ)≤1).trans hA) hR
  · have hSH' : S≤ H := le_of_not_ge hSH
    obtain ⟨hN,hNlo,hNhi⟩ := slidingHeight_bounds hLog1 even
    have hlog2 : Real.log 2<1 := by
      have hh := Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
      linarith
    have hY : 2< D^((cellNode even N)⁻¹) := by
      apply (Real.lt_rpow_iff_log_lt (by norm_num : (0:ℝ)<2) (zero_lt_one.trans hD)).mpr
      rw [←div_eq_inv_mul]
      have he : 1≤ Real.log D/(cellNode even N) := by
        apply (le_div_iff₀ (cellNode_pos even N)).mpr
        rw [one_mul]
        exact hNhi.trans hY0
      exact hlog2.trans_le he
    have hBulk := medium_bulk_bound ht hn hr even N L hL hord hP hNx hx1 hD hC hY
      (fun hu huv hw hv=> hGrid hu huv hw (hv.trans hNhi)) hIH
    have hFar := scaledFarRows_actual_bound ht hn hr even N L hL hP hNx hord hx hD hLog
      (show 30*(1+Real.log (Real.log D))≤ H from le_rfl) hNlo
    have hFar1 : scaledFarRows D x even N L (fun z=> childNormalized D even z.1 z.2)≤(1/200:ℝ)*R :=
      hFar.trans ((mul_le_mul_of_nonneg_right (farConstant_le_initial ht hr) (Real.exp_nonneg _)).trans
        (hBound le_rfl (meshIndex_le_height even hbase hSH')))
    have hFar2 : scaledFarRows D x even N L (fun z=> childNormalized D even z.1 z.2)≤1/200000 := by
      refine hFar.trans ?_
      have hExp : 1+H≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have he : farConstant r s≤ initialConstant r s := farConstant_le_initial ht hr
      linarith only [hTailAbs,hExp,he]
    have hg := gridMass_profile_upper even S N hN
    have hG0 := gridMass_nonneg even S N
    have hAB : 0≤ A := zero_le_one.trans hA
    rw [normalizedLoss_grid_decomp D x even hD L hP hbase hNx N]
    by_cases he : even=false ∧ meshIndex even S< tableSize
    · obtain ⟨he,hi⟩ := he
      subst even
      have hs : stopPart D x false L≤ seed (meshIndex false S)+1/200000 :=
        upper_stop_table_bound ht hn hr hD8 hx1 L hL hord hP hNx hbase hSeed
      have hSeedR : parentSeed false S=seed (meshIndex false S)+1/100000 := by simp [parentSeed,hi]
      have hSeed0 : 0≤ parentSeed false S := by rw [hSeedR]; exact add_nonneg (le_max_left _ _) (by norm_num)
      calc
        _ ≤ (seed (meshIndex false S)+1/200000) +
              (199/200:ℝ)*A*gridMass false S N +1/200000 :=
          ( add_le_add (add_le_add hs hBulk) hFar2)
        _ ≤ A*(parentSeed false S+gridMass false S N) := by
          rw [mul_add,hSeedR]
          have h1 := mul_le_mul_of_nonneg_right hA
            (show 0≤ seed (meshIndex false S)+1/100000 by rwa [←hSeedR])
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (199/200:ℝ)≤1) hAB) hG0
          nlinarith only [h1,h2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hg hAB
    · have hzero : stopPart D x even L=0 ∧ parentSeed even S=0 := by
        cases even
        · have hi : tableSize≤ meshIndex false S := by simpa using (show ¬meshIndex false S< tableSize from fun h=> he ⟨rfl,h⟩)
          have h3 := upper_high_seed_zero hbase hi
          refine ⟨upper_stop_eq_zero_of_three D x hD L hP hNx h3,?_⟩
          have hk : (288:ℝ)≤(meshIndex false S:ℕ) := by exact_mod_cast (show 288≤ meshIndex false S from hi)
          have hZ : seed (meshIndex false S)=0 := max_eq_left (by linarith)
          simp [parentSeed,hZ,not_lt_of_ge hi]
        · simp [stopPart,parentSeed]
      rw [hzero.1,zero_add]
      have hG : gridMass even S N≤ R := by rw [hzero.2,zero_add] at hg; exact hg
      have hSl : (1/200:ℝ)≤(1/200:ℝ)*A := by
        have h := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤1/200)
        simpa only [mul_one] using h
      calc
        _ ≤ (199/200:ℝ)*A*gridMass even S N+(1/200:ℝ)*R := add_le_add hBulk hFar1
        _ ≤ (199/200:ℝ)*A*R+(1/200:ℝ)*A*R := add_le_add
          (mul_le_mul_of_nonneg_left hG (by positivity))
          (mul_le_mul_of_nonneg_right hSl hR)
        _ = _ := by change _ = A*R; ring
end Zsqrt3Chen.HinzColemanInductionGlue

end

section
namespace Zsqrt3Chen.HinzColemanInduction
open HinzColemanActualPartition HinzColemanActualCells HinzColemanActualFar HinzColemanExactStep
open HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanInductionSlack
open HinzColemanLargeParam HinzColemanProfile HinzColemanProfileFloor
open HinzColemanInductionStep HinzColemanInductionGlue
open HinzRosserTotalRecurrence HinzRosserFirstBreach HinzSieveDimensionOne
open HinzVaughan HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
private theorem kappa_nonneg {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    0≤ sieveDensityConstant r s := by
  unfold sieveDensityConstant
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc := HinzMertensSecond.mertensC_nonneg ht hr
  exact mul_nonneg h2.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem largeConditions_eventual {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    ∀ᶠ D : ℝ in atTop,LargeConditions r s D := by
  let K := sieveDensityConstant r s
  let C := initialConstant r s
  have hK : 0≤ K := kappa_nonneg ht hr
  obtain ⟨Y,hY,hGrid⟩ := grid_slack_for_induction hK
    (by norm_num : (0:ℝ)<1/24) (by norm_num : (1/24:ℝ)≤1) (by norm_num : (0:ℝ)<40)
  have hSmall := (Real.isLittleO_log_id_atTop).def (by norm_num : (0:ℝ)<1/100)
  have hL0 := Real.tendsto_log_atTop.eventually_ge_atTop (max 100 (1800000*K))
  have hLog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (max (1000000000*C) (200000*C))
  filter_upwards [eventually_gt_atTop (8:ℝ),eventually_ge_atTop Y,hL0,hLog,
    Real.tendsto_log_atTop.eventually hSmall] with D hD hY0 hL hH hS
  have hL100 : (100:ℝ)≤ Real.log D := (le_max_left _ _).trans hL
  have hL1 : 1≤ Real.log D := by linarith
  have h0 := Real.log_nonneg hL1
  have hHC : (1000000000:ℝ)*C≤ Real.log (Real.log D) := (le_max_left _ _).trans hH
  have hHe : (200000:ℝ)*C≤ Real.log (Real.log D) := (le_max_right _ _).trans hH
  simp only [id_eq] at hS
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (zero_le_one.trans hL1)] at hS
  refine ⟨hD,by linarith,?_ ,?_ ,?_ ,?_ ,?_⟩
  · unfold slidingHeight
    linarith
  · unfold slidingHeight
    linarith only [hHC,show (0:ℝ)≤ C from initialConstant_nonneg ht hr]
  · unfold slidingHeight
    linarith only [hHe,show (0:ℝ)≤ C from initialConstant_nonneg ht hr]
  · change 9*K/Real.log D≤_
    apply (div_le_iff₀ (zero_lt_one.trans_le hL1)).mpr
    have hh : 1800000*K≤ Real.log D := (le_max_right _ _).trans hL
    linarith only [hh]
  · intro u v hu huv hw hv
    exact hGrid D hY0 hu huv hw (hv.trans (by unfold slidingHeight; linarith))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem suffixRow_length_lt {L : List Id} {z : Row} (hz : z∈suffixRows L) :
    z.2.length< L.length := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    rcases hz with rfl|hz
    · simp
    · exact (ih hz).trans (by simp)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
noncomputable def boundedFloor (H : ℝ) : ℝ :=
  (1/100000)*Real.exp (-(4/5)*H)/(2+H)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem boundedFloor_pos {H : ℝ} (hH : 0≤ H) : 0< boundedFloor H := by
  unfold boundedFloor
  positivity

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem profile_ge_boundedFloor (even : Bool) {S H : ℝ}
    (hbase : parentBase even≤ S) (hSH : S≤ H) :
    boundedFloor H≤ stateProfile even S := by
  let i := meshIndex even S
  have hN := meshIndex_le_height even hbase hSH
  have hH : 0≤ H := (zero_le_one.trans (base_ge_one even)).trans (hbase.trans hSH)
  have he : boundedFloor H≤(1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24) := by
    unfold boundedFloor
    have hx : Real.exp (-(4/5:ℝ)*H)≤ Real.exp (-(i:ℝ)/30) :=
      Real.exp_le_exp.mpr (by linarith only [hN])
    have hDen : 2+(i:ℝ)/24≤2+H := by linarith only [hN]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)
  cases even
  · exact he.trans (uProfile_positive_floor i)
  · exact he.trans (lProfile_positive_floor i)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem bounded_actual_profile {r s D₀ : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) (hD₀ : 1< D₀) :
    ∃ C : ℝ, 0< C ∧ ∀ D x : ℝ,1< D → D≤ D₀ → 2≤ x →
      ∀ (even : Bool) (L : List Id),L.Nodup → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤ sieveParam D x →
      normalizedLoss D x even L≤ recAmp C D*stateProfile even (sieveParam D x) := by
  let Dlog := Real.log D₀
  let H := Dlog/Real.log 2
  let E := highConstant r s*Dlog^5
  let C := E*Dlog^(1/1000:ℝ)/boundedFloor H+1
  have hDlog := Real.log_pos hD₀
  have hH : 0≤ H := by
    have h3 := Real.log_pos (by norm_num : (1:ℝ)<2)
    exact div_nonneg hDlog.le h3.le
  have hFloor := boundedFloor_pos hH
  have hConst := levelConstant_pos ht hr
  have hE : 0≤ E := by unfold E highConstant; positivity
  have hC : 0< C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro D x hD hDD hx even L hL hP hNx hbase
  have hx1 : 1< x := by linarith
  have hxD := (param_le_iff hD hx1).mp ((base_ge_one even).trans hbase)
  have hL' := Real.log_pos hD
  have hLle : Real.log D≤ Dlog := Real.log_le_log (zero_lt_one.trans hD) hDD
  have hS : 0≤ sieveParam D x := (zero_le_one.trans (base_ge_one even)).trans hbase
  have hSle : sieveParam D x≤ H := by
    unfold sieveParam H
    refine (div_le_div_of_nonneg_right hLle (Real.log_nonneg hx1.le)).trans ?_
    exact div_le_div_of_nonneg_left hDlog.le (Real.log_pos (by norm_num : (1:ℝ)<2))
      (Real.log_le_log (by norm_num) hx)
  have hUpper := direct_normalized_exp ht hn hr hx hxD even L hL hP hNx
  have hExp : Real.exp (-(4/3:ℝ)*sieveParam D x)≤1 := Real.exp_le_one_iff.mpr
    (by linarith only [hS])
  have hLoss : normalizedLoss D x even L≤ E := by
    exact hUpper.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans
      (by unfold E highConstant; rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL'.le hLle _) (by positivity)))
  have hf := profile_ge_boundedFloor even hbase hSle
  have hPos : 0≤ stateProfile even (sieveParam D x) := stateProfile_ge_zero _ _
  have hPower : 0< Dlog^(1/1000:ℝ) := Real.rpow_pos_of_pos hDlog _
  have hRatio : C/Dlog^(1/1000:ℝ)≤ recAmp C D := by
    unfold recAmp
    exact (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hL' _)
      (Real.rpow_le_rpow hL'.le hLle (by norm_num))).trans (le_add_of_nonneg_left zero_le_one)
  have he : E≤ C/Dlog^(1/1000:ℝ)*boundedFloor H := by
    have hh : E*Dlog^(1/1000:ℝ)/boundedFloor H≤ C := le_add_of_nonneg_right zero_le_one
    have hh' := (div_le_iff₀ hFloor).mp hh
    calc
      E ≤ C*boundedFloor H/Dlog^(1/1000:ℝ) := (le_div_iff₀ hPower).mpr hh'
      _ = _ := by ring
  exact hLoss.trans (he.trans (mul_le_mul hRatio hf hFloor.le (zero_le_one.trans (recAmp_ge_one hC.le hD))))


set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem actual_normalized_profile {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    ∃ C : ℝ,0< C ∧ ∀ D x : ℝ,1< D → 1< x → ∀ (even : Bool) (L : List Id),
      L.Nodup → L.Pairwise (fun p q=> normI q≤ normI p) → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤ sieveParam D x →
      normalizedLoss D x even L≤ recAmp C D*stateProfile even (sieveParam D x) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (largeConditions_eventual ht hr)
  let D₀ := max 2 X
  have hD₀ : 1< D₀ := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  obtain ⟨C,hC,hSmall⟩ := bounded_actual_profile ht hn hr hD₀
  refine ⟨C,hC,?_⟩
  have main (n : ℕ) : ∀ D x : ℝ,1< D → 1< x → ∀ (even : Bool) (L : List Id),
      L.length=n → L.Nodup → L.Pairwise (fun p q=> normI q≤ normI p) → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤ sieveParam D x →
      normalizedLoss D x even L≤ recAmp C D*stateProfile even (sieveParam D x) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D x hD hx even L hn' hL hord hP hNx hBase
      by_cases hx3 : 2≤ x
      · by_cases hSmall' : D≤ D₀
        · exact hSmall D x hD hSmall' hx3 even L hL hP hNx hBase
        · have hCond : LargeConditions r s D := hX D ((le_max_right _ _).trans (le_of_not_ge hSmall'))
          apply actual_large_step ht hn hr even L hL hord hP hNx hx3 hC.le hCond hBase
          intro z hz hv
          obtain ⟨hp,hSub⟩ := suffixRow_mem hz
          have hp' := hP z.1 hp
          have hP3 := GoldenDirectSieve.ge_two_norm hp'
          obtain ⟨hchild,_,hDchild⟩ := continuation_child_bounds even hD hp' hv
          have hlen := suffixRow_length_lt hz
          rw [hn'] at hlen
          exact ih z.2.length hlen (D/normI z.1) (normI z.1) hDchild (by linarith) (!even) z.2
            rfl (hL.sublist hSub) (hord.sublist hSub) (fun p hp=> hP p (hSub.subset hp))
            (suffixRow_order hord hz) hchild
      · have hEmpty : L=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro p hp
          exact hx3 ((GoldenDirectSieve.ge_two_norm (hP p hp)).trans (hNx p hp))
        subst L
        simp only [normalizedLoss,totalLoss,firstBreaches,List.map_nil,List.sum_nil,zero_div,mul_zero]
        exact mul_nonneg (zero_le_one.trans (recAmp_ge_one hC.le hD)) (stateProfile_ge_zero _ _)
  exact fun D x hD hx even L => main L.length D x hD hx even L rfl

end Zsqrt3Chen.HinzColemanInduction

end

section
namespace Zsqrt3Chen.HinzColemanActualLevels
open HinzColemanInductionStep Filter
open scoped Topology


theorem recAmp_uniform_on_seventh {C ε : ℝ} (hC : 0≤ C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop,∀ D : ℝ, Real.log x/7≤ Real.log D →
      recAmp C D≤1+ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop (C/ε))
  let A := max 1 T
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (7*A)] with x hx
  intro D hD
  have hD' : A≤ Real.log D := (show A≤ Real.log x/7 by linarith).trans hD
  have hLog : 0< Real.log D := zero_lt_one.trans_le ((le_max_left _ _).trans hD')
  have he := hT (Real.log D) ((le_max_right _ _).trans hD')
  unfold recAmp
  refine add_le_add le_rfl ?_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hLog _)).mpr
  exact ((div_le_iff₀ hε).mp he).trans_eq (mul_comm _ _)

end Zsqrt3Chen.HinzColemanActualLevels

end

section
namespace Zsqrt3Chen.HinzColemanEdgeMass
open HinzColemanDirectWitness HinzColemanDirectCertificate HinzColemanActualPartition
open HinzColemanTailMoment HinzSieveTailMass HinzSieveDimensionOne HinzRosserMainRecurrence
open GoldenDirectSieve HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeParam (x : ℝ) (p : Id) : ℝ :=
  5-10*(Real.log (normI p)/Real.log x)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeIndex (x : ℝ) (p : Id) : ℕ := meshIndex false (edgeParam x p)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeWeight (i : ℕ) : ℝ :=
  1+uReal (i-1)/(1+((i-1:ℕ):ℝ)/24)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeCell (ξ : GZ) (x : ℝ) (i : ℕ) : Finset Id :=
  (lemma2PaperPrimes ξ x).filter (fun p=> edgeIndex x p=i)

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeWeight_nonneg (i : ℕ) : 0≤ edgeWeight i := by
  unfold edgeWeight uReal
  positivity

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_data {x : ℝ} {ξ : GZ} {p : Id} (hp : p∈lemma2PaperPrimes ξ x) :
    Prime p ∧ lemma2PaperZ x< normI p ∧ normI p< x^(1/3:ℝ) :=
  let h := (Finset.mem_filter.mp hp).2
  ⟨h.1,h.2.1,h.2.2.1⟩

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeParam_range {x : ℝ} (hx : 1< x) (p : Id)
    (hp : lemma2PaperZ x< normI p) (hNp : normI p< x^(1/3:ℝ)) :
    (5/3:ℝ)< edgeParam x p ∧ edgeParam x p<4 := by
  have hx0 := zero_lt_one.trans hx
  have hD := Real.log_pos hx
  have hz := Real.rpow_pos_of_pos hx0 (1/10:ℝ)
  have hz' : 0< normI p := hz.trans hp
  have ha := Real.log_lt_log hz hp
  have hb := Real.log_lt_log hz' hNp
  change Real.log (x^(1/10:ℝ))< Real.log (normI p) at ha
  rw [Real.log_rpow hx0] at ha
  rw [Real.log_rpow hx0] at hb
  have hh := ((lt_div_iff₀ hD).mpr (by linarith only [ha]) : (1/10:ℝ)< Real.log (normI p)/Real.log x)
  have hu := ((div_lt_iff₀ hD).mpr (by linarith only [hb]) : Real.log (normI p)/Real.log x<(1/3:ℝ))
  unfold edgeParam
  constructor <;> linarith only [hh,hu]

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeIndex_range {x : ℝ} (hx : 1< x) {ξ : GZ} {p : Id} (hp : p∈lemma2PaperPrimes ξ x) :
    edgeIndex x p∈Finset.Ico 16 72 := by
  obtain ⟨_,hpz,hpx⟩ := edgeCell_data hp
  obtain ⟨ha,hb⟩ := edgeParam_range hx p hpz hpx
  change ⌊24*(edgeParam x p-1)⌋₊∈Finset.Ico 16 72
  have h0 : 0≤24*(edgeParam x p-1) := by linarith
  exact Finset.mem_Ico.mpr ⟨Nat.le_floor (by push_cast; linarith),(Nat.floor_lt h0).mpr (by push_cast; linarith)⟩

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_log_bounds {x : ℝ} (hx : 1< x) {ξ : GZ} {p : Id} {i : ℕ}
    (hp : p∈edgeCell ξ x i) :
    (95-(i:ℝ))/240*Real.log x < Real.log (normI p) ∧
      Real.log (normI p)≤(96-(i:ℝ))/240*Real.log x := by
  obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hpz,hpx⟩ := edgeCell_data hp
  have he := (edgeParam_range hx p hpz hpx).1
  have h0 : 0≤24*(edgeParam x p-1) := by linarith
  have hf : ⌊24*(edgeParam x p-1)⌋₊=i := hi
  obtain ⟨h1,h2⟩ := (Nat.floor_eq_iff h0).mp hf
  unfold edgeParam at h1 h2
  have hL := Real.log_pos hx
  have hL' := div_mul_cancel₀ (Real.log (normI p)) hL.ne'
  have h1' := mul_le_mul_of_nonneg_right h1 hL.le
  have h2' := mul_lt_mul_of_pos_right h2 hL
  constructor <;> nlinarith only [h1',h2',hL']

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem sieveDensityConstant_nonneg_of_roots {r s : ℝ} (ht : r+s=6) (hr : 3<r) :
    0≤ sieveDensityConstant r s := by
  unfold sieveDensityConstant
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc := HinzMertensSecond.mertensC_nonneg ht hr
  exact mul_nonneg h2.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_density_upper {r s x : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hx : 1< x) (hX : 2< lemma2PaperZ x) (ξ : GZ) (i : ℕ) (hi : i∈Finset.Ico 16 72) :
    ∑ p∈edgeCell ξ x i,directDensity p≤1/(95-(i:ℝ))+10*sieveDensityConstant r s/Real.log x := by
  let a := x^((95-(i:ℝ))/240)
  let b := x^((96-(i:ℝ))/240)
  let S := edgeCell ξ x i
  let K := sieveDensityConstant r s
  have hK := sieveDensityConstant_nonneg_of_roots (s:=s) ht hr
  have hx0 := zero_lt_one.trans hx
  have hLog := Real.log_pos hx
  have hi0 : (16:ℝ)≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
  have hi1 : (i:ℝ)≤71 := by exact_mod_cast (show i≤71 by have h := (Finset.mem_Ico.mp hi).2; omega)
  have hab : a≤ b := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have ha : 2< a := hX.trans_le (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have ha1 : 1< a := by linarith
  have hb1 := ha1.trans_le hab
  have haL : Real.log a=(95-(i:ℝ))/240*Real.log x := Real.log_rpow hx0 _
  have hbL : Real.log b=(96-(i:ℝ))/240*Real.log x := Real.log_rpow hx0 _
  have hP (p) (hp : p∈S) : Prime p := (edgeCell_data (Finset.mem_filter.mp hp).1).1
  have hpN (p) (hp : p∈S) : a< normI p ∧ normI p≤ b := by
    obtain ⟨h1,h2⟩ := edgeCell_log_bounds hx hp
    have hp0 := (by norm_num : (0:ℝ)<2).trans_le (GoldenDirectSieve.ge_two_norm (hP p hp))
    exact ⟨(Real.log_lt_log_iff (zero_lt_one.trans ha1) hp0).mp (haL.symm ▸ h1),
      (Real.log_le_log_iff hp0 (zero_lt_one.trans hb1)).mp (hbL.symm ▸ h2)⟩
  let L := S.toList
  have hL : L.Nodup := Finset.nodup_toList S
  have hpL (p) (hp : p∈L) : Prime p := hP p (Finset.mem_toList.mp hp)
  have hV := positive_exactMass L hpL
  have ht' := direct_prime_mass_le_neg_log L hpL
  have hTV : (exactMass directDensity L)⁻¹≤ Real.log b/Real.log a*(1+K/Real.log a) := by
    rw [reciprocal_mass_of_list L hL]
    change (∏ p∈S.toList.toFinset, localRatio p)≤_
    rw [Finset.toList_toFinset]
    exact sieve_dimension_ratio_inclusive ht hn hr ha hab S
      (fun p hp=>⟨hP p hp,(hpN p hp).1.le,(hpN p hp).2⟩)
  have hPos := inv_pos.mpr hV
  have hh := Real.log_le_log hPos hTV
  rw [Real.log_inv] at hh
  have hRat : Real.log b/Real.log a = 1+1/(95-(i:ℝ)) := by
    rw [haL,hbL]
    field_simp [hLog.ne',show 95-(i:ℝ)≠0 by linarith]
    ring
  have hp1c : 0<1+1/(95-(i:ℝ)) := by
    have h : 0<95-(i:ℝ) := by linarith
    positivity
  have hp2c : 0<1+K/Real.log a := by positivity [Real.log_pos ha1]
  rw [hRat,Real.log_mul hp1c.ne' hp2c.ne'] at hh
  have h1 := Real.log_le_sub_one_of_pos hp1c
  have h2 := Real.log_le_sub_one_of_pos hp2c
  have hkA : K/Real.log a≤10*K/Real.log x := by
    have hL' : Real.log x/10≤ Real.log a := by rw [haL]; nlinarith only [hi1,hLog]
    exact (div_le_div_of_nonneg_left hK (by positivity) hL').trans_eq (by ring)
  have hs : (∑ p∈S,directDensity p)=(L.map directDensity).sum := by
    rw [←List.sum_toFinset _ hL]
    change _ = ∑ p∈S.toList.toFinset,directDensity p
    rw [Finset.toList_toFinset]
  change (∑ p∈S,directDensity p)≤1/(95-(i:ℝ))+10*K/Real.log x
  rw [hs]
  linarith only [ht',hh,h1,h2,hkA]

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeUpper_cast :
    (edgeUpper:ℝ)=∑ i∈Finset.Ico 16 72,edgeWeight i/(95-(i:ℝ)) := by
  unfold edgeUpper edgeWeight Uq uReal
  push_cast
  rfl

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeWeighted_grid_sum {r s x : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hx : 1< x) (hX : 2< lemma2PaperZ x) (ξ : GZ) :
    (∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p))≤
      (edgeUpper:ℝ)+
       (10*sieveDensityConstant r s/Real.log x)*(∑ i∈Finset.Ico 16 72,edgeWeight i) := by
  let A := lemma2PaperPrimes ξ x
  let J := Finset.Ico 16 72
  have hEq :
      (∑ p∈A,directDensity p*edgeWeight (edgeIndex x p))=
        ∑ i∈J,edgeWeight i*(∑ p∈edgeCell ξ x i,directDensity p) := by
    calc
      _ = ∑ p∈A,∑ i∈J,if edgeIndex x p=i then edgeWeight i*directDensity p else 0 := by
        refine Finset.sum_congr rfl fun p hp=>?_
        rw [Finset.sum_ite_eq,ite_eq_left (edgeIndex_range hx hp),mul_comm]
      _ = ∑ i∈J,∑ p∈A,if edgeIndex x p=i then edgeWeight i*directDensity p else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi=>?_
        rw [edgeCell,Finset.mul_sum,Finset.sum_filter]
  rw [hEq,edgeUpper_cast]
  calc
    _ ≤ ∑ i∈J,edgeWeight i*(1/(95-(i:ℝ))+10*sieveDensityConstant r s/Real.log x) :=
      Finset.sum_le_sum (fun i hi=> mul_le_mul_of_nonneg_left
        (edgeCell_density_upper ht hn hr hx hX ξ i hi) (edgeWeight_nonneg i))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring

end Zsqrt3Chen.HinzColemanEdgeMass

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzColemanExactStep HinzColemanRecursionIntegral HinzColemanActualPartition
  HinzColemanInduction HinzColemanInductionStep HinzColemanActualLevels HinzColemanEdgeMass
  HinzColemanDirectCertificate HinzSieveDimensionOne
  HinzRosserPruning HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzSieveTailMass
  HinzVaughan HinzDivisorMoment HinzRosserPrimeBox HinzIdealRosser GoldenTypeI GoldenDirectSieve
  HinzSwitch Filter
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem lemma2_top_norm : normI (⊤:Id)=1 := by
  unfold normI
  rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]


set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem actualRosserLossBounds_verified {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) : ActualRosserLossBounds := by
  intro ε hε
  obtain ⟨C,hC,hProfile⟩ := actual_normalized_profile ht hn hr
  let B := 10*sieveDensityConstant r s*(∑ i∈Finset.Ico 16 72,edgeWeight i)
  let δ := ε/(1+ε)
  have hε1 : 0<1+ε := by linarith
  have hδ : 0<δ := div_pos hε hε1
  have hδe : (1+ε)*δ=ε := by unfold δ; field_simp
  have hB : 0≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (by norm_num) (sieveDensityConstant_nonneg_of_roots ht hr))
      (Finset.sum_nonneg fun i _=> edgeWeight_nonneg i)
  have hsmall : ∀ᶠ x : ℝ in atTop, B/Real.log x≤δ := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (B/δ),eventually_gt_atTop (1:ℝ)] with x hx hx1
    apply (div_le_iff₀ (Real.log_pos hx1)).mpr
    exact ((div_le_iff₀ hδ).mp hx).trans_eq (mul_comm _ _)
  have hz2 : ∀ᶠ x : ℝ in atTop, 2< lemma2PaperZ x :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_gt_atTop 2)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (paper_cutoff_normalized_two_sided.and
    ((recAmp_uniform_on_seventh hC.le hε).and (hsmall.and hz2)))
  refine ⟨max 2 Y,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro x hx ξ hξ hN zL V
  obtain ⟨⟨hx1,hCut⟩,hAmp,hGrid,hz⟩ := hY x ((le_max_right _ _).trans hx)
  let z := lemma2PaperZ x
  let L := rosserPrimes ξ z
  let V := exactMass directDensity L
  have hz1 : 1< z := (by norm_num : (1:ℝ)<2).trans hz
  have hz0 : 0≤ z := (zero_lt_one.trans hz1).le
  have hLP (p : Id) (hp : p∈L) : Prime p ∧ normI p≤ z := by
    have h := (mem_lemma2SmallPrimes hz0).1 (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1
    exact ⟨h.1,h.2.le⟩
  have hLnd := rosser_nodup ξ z
  have hOrd := rosserPrimes_order ξ z
  have hProps (D : ℝ) (even : Bool) (hD : 1< D) (hDL : Real.log x/7≤ Real.log D)
      (hs : parentBase even≤ sieveParam D z) :
      normalizedLoss D z even L≤(1+ε)*stateProfile even (sieveParam D z) :=
    (hProfile D z hD hz1 even L hLnd hOrd (fun p hp=>(hLP p hp).1)
      (fun p hp=>(hLP p hp).2) hs).trans
        (mul_le_mul_of_nonneg_right (hAmp D hDL) (stateProfile_ge_zero even (sieveParam D z)))
  constructor
  · let D := lemma2Cutoff x 147 (⊤:Id)
    have htopx : normI (⊤:Id)≤ x^(1/3:ℝ) := by
      rw [lemma2_top_norm]
      exact Real.one_le_rpow hx1.le (by norm_num)
    obtain ⟨_,hzD,hDL,hLower,hUpper⟩ := hCut (⊤:Id) lemma2_top_norm.ge htopx
    simp only [lemma2_top_norm,Real.log_one,zero_div,mul_zero,sub_zero] at hLower hUpper
    have hs : 5-1/24≤ sieveParam D z ∧ sieveParam D z≤5 := ⟨hLower,hUpper⟩
    have hb : parentBase true≤ sieveParam D z := by
      change (2:ℝ)≤ sieveParam D z
      linarith only [hs.1]
    have hq := hProps D true (hz1.trans_le hzD) hDL hb
    exact root_loss_from_actual_profile hε.le ξ hs hq
  · have hrow (p : Id) (hp : p∈lemma2PaperPrimes ξ x) :
        1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/V ≤
          (1+ε)*edgeWeight (edgeIndex x p) := by
      obtain ⟨hpP,hpz,hpx⟩ := edgeCell_data hp
      let D := lemma2Cutoff x 147 p
      let v := edgeParam x p
      obtain ⟨hv,hv'⟩ := edgeParam_range hx1 p hpz hpx
      obtain ⟨_,hzD,hDL,hLower,hUpper⟩ :=
        hCut p (HinzDivisorEnergy.normI_ge_one hpP.ne_zero) hpx.le
      have hs1 : v-1/24≤ sieveParam D z := hLower
      have hs2 : sieveParam D z≤ v := hUpper
      have hb : parentBase false≤ sieveParam D z := by
        change (1:ℝ)≤ sieveParam D z
        linarith only [hv,hs1]
      have hq := hProps D false (hz1.trans_le hzD) hDL hb
      have hh := bound_each_edge_loss hε.le ξ p ⟨hv,hv',hs1,hs2⟩ hq
      exact hh
    have hWeights : (∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p))≤
        (edgeUpper:ℝ)+δ := by
      have h := edgeWeighted_grid_sum ht hn hr hx1 hz ξ
      have heq : (10*sieveDensityConstant r s/Real.log x)*(∑ i∈Finset.Ico 16 72,edgeWeight i) =
          B/Real.log x := by unfold B; ring
      rw [heq] at h
      exact h.trans (by linarith only [hGrid])
    change (∑ p∈lemma2PaperPrimes ξ x,directDensity p*
      (1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/V))≤_
    calc
      _ ≤ ∑ p∈lemma2PaperPrimes ξ x,directDensity p*((1+ε)*edgeWeight (edgeIndex x p)) := by
        refine Finset.sum_le_sum (fun p hp=>?_ )
        apply mul_le_mul_of_nonneg_left (hrow p hp)
        unfold directDensity
        have hN := GoldenDirectSieve.sieveN_ge p
        exact inv_nonneg.mpr (by linarith)
      _ = (1+ε)*(∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _=> by ring)
      _ ≤ (1+ε)*((edgeUpper:ℝ)+δ) := mul_le_mul_of_nonneg_left hWeights hε1.le
      _ = _ := by rw [mul_add,hδe]

end
end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge


theorem hinz_verified : HinzBridge.AnalyticRepresentation := by
  let r : ℝ := (3+Real.sqrt 11)
  let s : ℝ := 6-r
  have h5 : (Real.sqrt 11)^2=11 := Real.sq_sqrt (by norm_num)
  have ht : r+s=6 := by unfold s; ring
  have hn : r*s= -2 := by unfold s r; nlinarith
  have hr : 3<r := by
    have h : 1< Real.sqrt 11 := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold r
    linarith
  exact analyticRepresentation_of_actual_raw ht hn hr
    (actualRawRosserLower_of_loss_bounds ht hn hr (actualRosserLossBounds_verified ht hn hr))

end Zsqrt3Chen.HinzWeightedFinalBridge

end
