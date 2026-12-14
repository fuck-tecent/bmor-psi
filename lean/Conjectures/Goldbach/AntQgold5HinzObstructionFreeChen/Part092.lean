import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part083
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part087
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part089
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part091
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part088

section
namespace GoldbachDot.HinzWeightedFinalBridge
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
    exact h (le_sup_right.trans_eq (hh.eq_of_le he (le_sup_left : p≤p⊔q)).symm)

theorem rosser_exactMass_eq_direct_density {ξ : GZ} {z : ℝ} (hz : 0≤z) :
    exactMass directDensity (rosserPrimes ξ z)=directSieveDensity ξ z := by
  let L := rosserPrimes ξ z
  have hL : L.toFinset=paperSmallPrimes ξ z := by
    ext p
    rw [List.mem_toFinset,mem_rosserPrimes]
  have hS : paperSmallPrimes ξ z =
      (lemma2SmallPrimes z).filter (fun p=>IsCoprime p (prin ξ)) := by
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
  have hN := HinzTotientCharge.three_le_norm hp'
  have h1 : normI p-1≠0 := by linarith
  rw [directDensity,badEulerFactor]
  field_simp [h1]
  ring

 

def ActualRawNormalizedScore : Prop :=
  ∃ X₀ : ℝ, 1<X₀ ∧ ∀ x≥X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
    (39/40:ℝ)*scoreMargin*exactMass directDensity (rosserPrimes ξ (lemma2PaperZ x)) ≤
      rawWeightedRosserMain ξ x 147

theorem actualRawRosserLower_of_normalized_score {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (hscore : ActualRawNormalizedScore) : ActualRawRosserLower r s := by
  obtain ⟨Xc,hXc,hC⟩ := exact_density_certified_margin ht hn hr
  obtain ⟨Xs,hXs,hS⟩ := hscore
  refine ⟨max Xc Xs,hXc.trans_le (le_max_left _ _),?_⟩
  intro ξ hξr hξs x hx _
  have hXc' : Xc≤x := (le_max_left _ _).trans hx
  have hXs' : Xs≤x := (le_max_right _ _).trans hx
  have hx1 := hXc.trans_le hXc'
  have hx0 := zero_lt_one.trans hx1
  have hξ : ξ≠0 := by
    intro e
    rw [e] at hξr
    simp [σ] at hξr
  have hN : normI (prin ξ)≤x := (norm_prin ht hn hξr.le hξs.le).le
  have hc := hC x hXc' ξ hξ hN
  have hs := hS x hXs' ξ hξ hN
  have hz : 0≤lemma2PaperZ x := Real.rpow_nonneg hx0.le _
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
end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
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
    (hP : ∀ p∈L,Prime p) (hs : 0<sieveParam D z)
    (h : normalizedLoss D z true L≤U) :
    (1-U/sieveParam D z)*exactMass directDensity L≤
      prunedMass directDensity (normStop idealSize D) true 1 L := by
  let s := sieveParam D z
  let V := exactMass directDensity L
  let A := totalLoss directDensity (normStop idealSize D) true 1 L
  have hV := positive_exactMass L hP
  change s*(A/V)≤U at h
  have hh : A≤(U/s)*V := by
    have hh : A/V≤U/s := (le_div_iff₀ (show 0<s from hs)).mpr (by rw [mul_comm]; exact h)
    exact (div_le_iff₀ hV).mp hh
  rw [lower_main_exact_subtract]
  change _≤V-A
  rw [sub_mul,one_mul]
  linarith only [hh]

theorem upper_main_of_normalizedLoss {D z U : ℝ} {L : List Id}
    (hP : ∀ p∈L,Prime p) (hs : 0<sieveParam D z)
    (h : normalizedLoss D z false L≤U) :
    prunedMass directDensity (normStop idealSize D) false 1 L≤
      (1+U/sieveParam D z)*exactMass directDensity L := by
  let s := sieveParam D z
  let V := exactMass directDensity L
  let A := totalLoss directDensity (normStop idealSize D) false 1 L
  have hV := positive_exactMass L hP
  change s*(A/V)≤U at h
  have hh : A≤(U/s)*V := by
    have hh : A/V≤U/s := (le_div_iff₀ (show 0<s from hs)).mpr (by rw [mul_comm]; exact h)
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
  ∀ ε : ℝ, 0<ε → ∃ X₀ : ℝ, 1<X₀ ∧ ∀ x≥X₀, ∀ ξ : GZ, ξ≠0 → normI (prin ξ)≤x →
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
  have hc : 0<c := by unfold c; positivity
  have he : 0<e := div_pos scoreMargin_pos (by positivity)
  have heq : e*c=scoreMargin/60 := by
    unfold e
    field_simp [hc.ne']
  obtain ⟨X,hX,hX'⟩ := h e he
  refine ⟨X,hX,?_⟩
  intro x hx ξ hξ hN
  let L := rosserPrimes ξ (lemma2PaperZ x)
  let V := exactMass directDensity L
  have hx0 := zero_lt_one.trans (hX.trans_le hx)
  have hz : 0≤lemma2PaperZ x := Real.rpow_nonneg hx0.le _
  have hP (p : Id) (hp : p∈L) : Prime p :=
    ((mem_lemma2SmallPrimes hz).1 (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1).1
  have hV : 0<V := positive_exactMass L hP
  have hlo : e*(1-(lowerAtFive:ℝ))≤scoreMargin/60 := by
    rw [←heq]
    apply mul_le_mul_of_nonneg_left _ he.le
    unfold c
    linarith only [le_abs_self (1-(lowerAtFive:ℝ)),abs_nonneg (edgeUpper:ℝ)]
  have hup : e*((edgeUpper:ℝ)+1)≤scoreMargin/60 := by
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
    change ((lowerAtFive:ℝ)-scoreMargin/60)*V≤V-A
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

theorem actualRawRosserLower_of_loss_bounds {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (h : ActualRosserLossBounds) : ActualRawRosserLower r s :=
  actualRawRosserLower_of_normalized_score ht hn hr (actual_raw_normalized_of_loss_bounds h)

end
end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open HinzColemanExactStep HinzColemanRecursionIntegral HinzColemanActualPartition
  HinzColemanPointwiseTable HinzColemanDirectCertificate HinzColemanDirectWitness HinzColemanProfile
  HinzRosserPruning HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzSieveTailMass
  HinzVaughan HinzDivisorMoment HinzRosserPrimeBox HinzIdealRosser GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators

theorem root_loss_from_actual_profile {x ε : ℝ} (hε : 0≤ε)
    (ξ : GZ)
    (hJ : let s := sieveParam (lemma2Cutoff x 147 (⊤:Id)) (lemma2PaperZ x)
      5-1/24≤s ∧ s≤5)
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
  have hs : 0<s := (by norm_num : (0:ℝ)<5-1/24).trans_le hJ.1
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
      (5:ℝ)/3<v ∧ v<4 ∧ v-1/24≤s ∧ s≤v)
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
  have hs : 0<s := by change v-1/24≤s at hs₁; change (5:ℝ)/3<v at hv; linarith
  have hh := (edge_pointwise_score hv hv' hs₁ hs₂).2.2
  unfold normalizedLoss at hProfile
  change s*T≤_ at hProfile
  have h : T≤((1+ε)*uProfile (meshIndex false s))/s := (le_div_iff₀ hs).mpr (by rw [mul_comm T s]; exact hProfile)
  have ht := (h.trans_eq (mul_div_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hh (by linarith))
  change 1+T≤(1+ε)*edgePointEnvelope v
  unfold edgePointEnvelope
  nlinarith only [ht,hε]

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzColemanActualFar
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
theorem param_le_iff {D x : ℝ} (hD : 1<D) (hx : 1<x) :
    1≤ sieveParam D x ↔ x≤ D := by
  unfold sieveParam
  rw [le_div_iff₀ (Real.log_pos hx),one_mul]
  exact Real.log_le_log_iff (zero_lt_one.trans hx) (zero_lt_one.trans hD)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem actual_exactMass_inv_le {r s x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hx : 3≤ x) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    (exactMass directDensity L)⁻¹≤ levelConstant r s*Real.log x := by
  rw [reciprocal_mass_of_list L hL]
  refine (sieve_dimension_ratio_inclusive ht hn hr (by norm_num : (2:ℝ)<3) hx L.toFinset
    (fun p hp=>by
      have hh := List.mem_toFinset.mp hp
      exact ⟨hP p hh,HinzTotientCharge.three_le_norm (hP p hh),hNx p hh⟩)).trans_eq ?_
  unfold levelConstant
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem scaled_total_child_measure {r s D x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hD : 1<D) (hx : 3≤ x) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x) :
    sieveParam D x*rowSum L (suffixMeasure L)≤ levelConstant r s*Real.log D := by
  have hV := positive_exactMass L hP
  have hx1 : 1<x := by linarith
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
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (even : Bool) (N : ℕ) (L : List Id) (hL : L.Nodup)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤ x)
    (hOrd : L.Pairwise (fun p q=>normI q≤ normI p))
    (hx : 3≤ x) (hD : 1<D) (hLogD : 2≤ Real.log D)
    (hH : 30*(1+Real.log (Real.log D))≤ H)
    (hNode : H+1≤ cellNode even N) :
    scaledFarRows D x even N L (fun z=>childNormalized D even z.1 z.2)≤
      farConstant r s*Real.exp (-H) := by
  let C := levelConstant r s
  let M := 32*C^5*Real.exp (-H)/Real.log D
  have hC : 0<C := levelConstant_pos ht hr
  have hDlog := Real.log_pos hD
  have hM : 0≤ M := by dsimp [M]; positivity
  have hx1 : 1<x := by linarith
  have hF (z : Row) (hz : z∈suffixRows L)
      (hv : cellBase even≤ sieveParam D (normI z.1))
      (hfar : N≤ childCell even (sieveParam D (normI z.1))) :
      childNormalized D even z.1 z.2≤ M := by
    obtain ⟨hp,hz'⟩ := suffixRow_mem hz
    have hPp := hP z.1 hp
    have hpN := HinzTotientCharge.three_le_norm hPp
    have hp1 : 1<normI z.1 := by linarith
    obtain ⟨hbase,hHalf,hDp⟩ := continuation_child_bounds even hD hPp hv
    let Y := D/normI z.1
    let W := normI z.1
    let S := sieveParam Y W
    have hS1 : 1≤ S := (base_ge_one (!even)).trans hbase
    have hS : 0<S := zero_lt_one.trans_le hS1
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
      (hL.sublist hz') (fun p hp=>hP p (hz'.subset hp)) (suffixRow_order hOrd hz) (hH'.trans hV)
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
  have hSum := rowSum_mono L (f:=fun z=>if cellBase even≤ sieveParam D (normI z.1) ∧
    N≤ childCell even (sieveParam D (normI z.1)) then
      suffixMeasure L z*childNormalized D even z.1 z.2 else 0)
    (g:=fun z=>M*suffixMeasure L z) (fun z hz=>by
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

end GoldbachDot.HinzColemanActualFar

end

section
namespace GoldbachDot.HinzColemanInductionStep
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
    if meshIndex even s<tableSize then 1/100000 else 0

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem recAmp_ge_one {C D : ℝ} (hC : 0≤C) (hD : 1<D) : 1≤recAmp C D := by
  unfold recAmp
  exact le_add_of_nonneg_right (div_nonneg hC (Real.rpow_nonneg (Real.log_nonneg hD.le) _))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem profile_l_nonneg (j : ℕ) : 0≤lProfile j :=
  (by positivity : 0≤(1/100000:ℝ)*Real.exp (-(j:ℝ)/30)/(2+(j:ℝ)/24)).trans (lProfile_positive_floor j)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem profile_u_nonneg (j : ℕ) : 0≤uProfile j :=
  (by positivity : 0≤(1/100000:ℝ)*Real.exp (-(j:ℝ)/30)/(2+(j:ℝ)/24)).trans (uProfile_positive_floor j)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem stateProfile_ge_zero (even : Bool) (s : ℝ) : 0≤stateProfile even s := by
  cases even
  · exact profile_u_nonneg _
  · exact profile_l_nonneg _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem childProfile_nonneg (even : Bool) (j : ℕ) : 0≤childProfile even j := by
  cases even
  · exact profile_l_nonneg _
  · exact profile_u_nonneg _

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem childProfile_exact (even : Bool) (s : ℝ) : stateProfile (!even) s =
    childProfile even (meshIndex (!even) s) := by cases even <;> rfl

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem node_sub_one_pos (even : Bool) (j : ℕ) : 0<cellNode even j-1 := by
  cases even <;> simp [cellNode,cellBase] <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
noncomputable def gridMass (even : Bool) (s : ℝ) (N : ℕ) : ℝ :=
  tilt*(1/24)*∑ j∈Finset.Ico (childCell even s) N,childProfile even j/(cellNode even j-1)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem gridMass_nonneg (even : Bool) (s : ℝ) (N : ℕ) : 0≤gridMass even s N := by
  unfold gridMass
  have htilt : 0≤tilt := by norm_num [tilt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _=>
    div_nonneg (childProfile_nonneg even j) (node_sub_one_pos even j).le))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem gridMass_profile_upper (even : Bool) (s : ℝ) (N : ℕ) (hN : tableSize≤N) :
    parentSeed even s+gridMass even s N≤stateProfile even s := by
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
theorem upper_stop_eq_zero_of_three (D x : ℝ) (hD : 1<D) (L : List Id)
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x) (h3 : 3≤sieveParam D x) :
    stopPart D x false L=0 := by
  rw [upper_stop_is_rowSum D x hD L hP]
  have hSum : rowSum L (fun z=>if sieveParam D (normI z.1)<3 then suffixMeasure L z else 0)=0 := by
    calc
      _ = rowSum L (fun _=>0) := by
        apply rowSum_congr
        intro z hz
        have hN := HinzTotientCharge.three_le_norm (hP z.1 (suffixRow_mem hz).1)
        have h := h3.trans (sieveParam_antitone hD (by linarith : 1<normI z.1) (hNx z.1 (suffixRow_mem hz).1))
        exact ite_eq_right (not_lt.mpr h) ..
      _ = _ := by simp [rowSum]
  rw [hSum,mul_zero]

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem upper_stop_table_bound {r s D x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD : 8<D) (hx : 1<x)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (hbase : 1≤sieveParam D x)
    (hsmall : 9*sieveDensityConstant r s/Real.log D≤1/200000) :
    stopPart D x false L≤ seed (meshIndex false (sieveParam D x))+1/200000 := by
  have he := actual_upper_stop_seed ht hn hr hD hx L hL hord hP hNx
  have hix : ((meshIndex false (sieveParam D x):ℕ):ℝ)≤24*(sieveParam D x-1) := by
    unfold meshIndex parentBase
    exact Nat.floor_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hbase))
  have hm : max 0 (3-sieveParam D x)≤seed (meshIndex false (sieveParam D x)) := by
    unfold seed
    exact max_le_max le_rfl (by linarith)
  change stopPart D x false L≤_
  exact he.trans (add_le_add hm hsmall)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem upper_high_seed_zero {v : ℝ} (hb : 1≤v) (hi : tableSize≤meshIndex false v) :
    3≤v := by
  have hix : ((meshIndex false v:ℕ):ℝ)≤24*(v-1) := by
    unfold meshIndex parentBase
    exact Nat.floor_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hb))
  have hi' : (288:ℝ)≤(meshIndex false v:ℕ) := by
    exact_mod_cast (show 288≤meshIndex false v from hi)
  linarith

 


set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4000 in
theorem medium_bulk_bound {r s D x C : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (even : Bool) (N : ℕ) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=>normI q≤normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤x) (hx : 1<x) (hD : 1<D) (hC : 0≤C)
    (hY : 2<D^((cellNode even N)⁻¹))
    (hGrid : ∀ {u v : ℝ},1≤u → u≤v → v-u≤1/24 → v≤cellNode even N →
      (1+sieveDensityConstant r s*u/Real.log D)*(v-u+sieveDensityConstant r s*v^2/Real.log D)
        ≤(1001/1000:ℝ)*(1/24))
    (hIH : ∀ z∈suffixRows L, cellBase even≤sieveParam D (normI z.1) →
      normalizedLoss (D/normI z.1) (normI z.1) (!even) z.2≤
        recAmp C (D/normI z.1)*stateProfile (!even) (sieveParam (D/normI z.1) (normI z.1))) :
    ∑ j∈Finset.Ico (childCell even (sieveParam D x)) N,
        scaledCellRows D x even j L (fun z=>childNormalized D even z.1 z.2) ≤
      (199/200:ℝ)*recAmp C D*gridMass even (sieveParam D x) N := by
  let A := recAmp C D
  let G (j : ℕ) := childProfile even j/(cellNode even j-1)
  have hA : 0≤A := zero_le_one.trans (recAmp_ge_one hC hD)
  have hG (j) : 0≤G j := div_nonneg (childProfile_nonneg _ _) (node_sub_one_pos _ _).le
  let M (j : ℕ) := (1001/1000:ℝ)*A*G j
  have hM (j) : 0≤M j := mul_nonneg (mul_nonneg (by norm_num) hA) (hG j)
  have hF (j : ℕ) (z : Row) (hz : z∈suffixRows L)
      (hv : cellBase even≤sieveParam D (normI z.1))
      (hj : childCell even (sieveParam D (normI z.1))=j) :
      childNormalized D even z.1 z.2≤M j := by
    have hp := hP z.1 (suffixRow_mem hz).1
    have hp1 : 1<normI z.1 :=
      (by norm_num : (1:ℝ)<3).trans_le (HinzTotientCharge.three_le_norm hp)
    obtain ⟨hB,hHalf,hDp⟩ := continuation_child_bounds even hD hp hv
    let S := sieveParam (D/normI z.1) (normI z.1)
    have hS : 0<S := zero_lt_one.trans_le ((base_ge_one (!even)).trans hB)
    have hNode : cellNode even j-1≤S := by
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
  have hCell (j : ℕ) (hj : j<N) :
      scaledCellRows D x even j L (fun z=>childNormalized D even z.1 z.2)≤
        M j*((1001/1000:ℝ)*(1/24)) := by
    have hNod : cellNode even (j+1)≤cellNode even N := by
      unfold cellNode
      have h : ((j+1:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      push_cast at h ⊢
      linarith
    have hExp : (cellNode even N)⁻¹≤(cellNode even (j+1))⁻¹ :=
      (inv_le_inv₀ (cellNode_pos even N) (cellNode_pos even (j+1))).mpr hNod
    exact scaledCellRows_bound ht hn hr even j L hL hord hP hNx hD hx
      (hY.trans_le (Real.rpow_le_rpow_of_exponent_le hD.le hExp)) (hM j)
      (fun hu huv hw hv=>hGrid hu huv hw (hv.trans hNod)) (by norm_num)
      (fun z=>childNormalized D even z.1 z.2) (hF j)
  calc
    _ ≤ ∑ j∈Finset.Ico (childCell even (sieveParam D x)) N, M j*((1001/1000:ℝ)*(1/24)) :=
      Finset.sum_le_sum (fun j hj=>hCell j (Finset.mem_Ico.mp hj).2)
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

end GoldbachDot.HinzColemanInductionStep

end
