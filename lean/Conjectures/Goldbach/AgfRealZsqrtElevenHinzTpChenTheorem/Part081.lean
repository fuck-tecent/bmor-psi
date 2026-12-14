import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part076

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part081.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzDeweightMeasures HinzScalarPrimeInputs
  HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem balanced_direct_AP_remainders_verified :
    ∃ X₀ : ℝ, 1< X₀ ∧ ∀ {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(Real.log ((1+3*r)^2))
      X₀≤ x → W+H≤5*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 := balanced_direct_AP_remainders
            (unitPrimePNT_verified (fun _ hε hε1 => ZS3Mitsui.qLFunction_quadratic_siegel hε hε1))

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 1800000 in
def BalancedRawRosserLower (r s : ℝ) (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1< X₀ ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    X₀≤ x → σ r ξ+σ s ξ≤5*Real.sqrt x →
      (51/50:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) ≤ raw ξ x

set_option maxHeartbeats 1800000 in
def BalancedRawRosserRow {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1< X₀ ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let W := σ r ξ
    let H := σ s ξ
    let x := W*H
    let I := paperIntegral W H/(Real.log ((1+3*r)^2))
    let z := lemma2PaperZ x
    let S := directComplementSifted ht hn ξ hr hs z
    X₀≤ x → W+H≤5*Real.sqrt x →
      I*raw ξ x -
        (lemma2R₀ ht hn ξ hr hs I 147 z ⊤+
          (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs I 147 z p)/2) ≤
        (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2

set_option maxHeartbeats 1800000 in
theorem direct_R₀_nonneg {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (I z A : ℝ) (q : Id) :
    0≤ lemma2R₀ ht hn ξ hr hs I A z q := by
  unfold lemma2R₀
  exact Finset.sum_nonneg (fun a _=> mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤3) _) (abs_nonneg _))

set_option maxHeartbeats 1800000 in
theorem direct_AP_relative_eventually {r s C δ : ℝ} (hn : r*s= -2) (hr : 3<r)
    (hC : 0≤ C) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, ∀ ξ : GZ,
      C*x/(lemma2L x)^3≤δ*finalScale r s ξ x := by
  let K := neutralEulerConstant⁻¹/(idealDensity r s*Real.log ((1+3*r)^2))
  have hP : 0< Real.log ((1+3*r)^2) := Real.log_pos (by nlinarith)
  have hκ := switch_idealDensity_pos hn hr
  have hK : 0< K := div_pos (inv_pos.mpr neutralEulerConstant_pos) (mul_pos hκ hP)
  have hδK := mul_pos hδ hK
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/(δ*K))),
    eventually_gt_atTop (1:ℝ)] with x hx hx1 ξ
  let g := x/(Real.log x)^2
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hg : 0≤ g := div_nonneg hx0.le (sq_nonneg _)
  have hLog : C/(Real.log x)≤δ*K := by
    apply (div_le_iff₀ hL).mpr
    exact ((div_le_iff₀ hδK).mp hx).trans_eq (mul_comm _ _)
  have hTK : K*g≤ finalScale r s ξ x := by
    unfold finalScale K
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (singularFactor_uniform_lower ξ) (mul_pos hκ hP).le) hg
  calc
    _ ≤ C*x/(Real.log x)^3 := by
      unfold lemma2L
      apply div_le_div_of_nonneg_left (mul_nonneg hC hx0.le) (pow_pos hL _)
      exact pow_le_pow_left₀ hL.le (by linarith) _
    _ = (C/(Real.log x))*g := by unfold g; field_simp [hL.ne']
    _ ≤ (δ*K)*g := mul_le_mul_of_nonneg_right hLog hg
    _ = δ*(K*g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTK hδ.le

set_option maxHeartbeats 1800000 in
theorem balancedWeightedLower_of_raw {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) {raw : GZ→ℝ→ℝ}
    (hraw : BalancedRawRosserLower r s raw)
    (hrow : BalancedRawRosserRow ht hn raw) :
    BalancedDirectWeightedLower ht hn := by
  obtain ⟨Xr,hXr,hr'⟩ := hraw
  obtain ⟨Xrow,hXrow,hrow'⟩ := hrow
  obtain ⟨Xi,hXi,hi⟩ := balanced_direct_integral_eventual ht hn hr (ε:=1/200) (by norm_num)
  obtain ⟨Xa,hXa,hap⟩ := balanced_direct_AP_remainders_verified
  have hC : 0≤ lemmaOneConstant := by
    unfold lemmaOneConstant
    positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨Xe,he⟩ := eventually_atTop.1
    (direct_AP_relative_eventually hn hr hC (δ:=1/400) (by norm_num))
  let X := max (max Xr Xrow) (max Xi (max Xa Xe))
  refine ⟨1/100,X,by norm_num,hXr.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro ξ hParity hξr hξs x S hx hbal
  let W := σ r ξ
  let H := σ s ξ
  let I := paperIntegral W H/(Real.log ((1+3*r)^2))
  let z := lemma2PaperZ x
  let L := Real.log x
  let P := Real.log ((1+3*r)^2)
  let K := idealDensity r s
  let B := paperSwitchSingularFactor ξ
  let T := finalScale r s ξ x
  let E₀ := lemma2R₀ ht hn ξ hξr hξs I 147 z ⊤
  let E₁ := ∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hξr hξs I 147 z p
  have hXr' : Xr≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hXrow' : Xrow≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hXi' : Xi≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hXa' : Xa≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hXe' : Xe≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hXr.trans_le hXr'
  have hL : 0< L := Real.log_pos hx1
  have hP : 0< P := by unfold P; exact Real.log_pos (by nlinarith)
  have hK : 0< K := switch_idealDensity_pos hn hr
  have hB : 0< B := paperSwitchSingularFactor_pos ξ
  have hT : 0< T := finalScale_pos hn hr ξ hx1
  have hrawLo : (51/50:ℝ)*B/(K*L)≤ raw ξ x := hr' ξ hξr hξs hXr' hbal
  have hILo : (1-1/200:ℝ)*(x/(P*L))≤ I := hi W H hξr hξs hXi' hbal
  have hI : 0≤ I := (mul_nonneg (by norm_num : (0:ℝ)≤1-1/200)
    (div_nonneg (zero_le_one.trans hx1.le) (mul_pos hP hL).le)).trans hILo
  have hMul : (51/50:ℝ)*(1-1/200)*T≤ I*raw ξ x := by
    calc
      _ = ((1-1/200:ℝ)*(x/(P*L)))*((51/50:ℝ)*B/(K*L)) := by
        unfold T finalScale
        change _ * (B/(K*P)*(x/L^2))=_
        field_simp [hP.ne',hK.ne',hL.ne'] <;> ring
      _ ≤ _ := mul_le_mul hILo hrawLo
        (div_nonneg (mul_nonneg (by norm_num) hB.le) (mul_pos hK hL).le) hI
  have happ : E₀+E₁≤ lemmaOneConstant*x/(lemma2L x)^3 := hap ht hn hr ξ hξr hξs hXa' hbal
  have hE₁ : 0≤ E₁ := Finset.sum_nonneg (fun p _=> direct_R₀_nonneg ht hn ξ hξr hξs I z 147 p)
  have hErr : E₀+E₁/2≤(1/400:ℝ)*T :=
    (show E₀+E₁/2≤ E₀+E₁ by linarith).trans (happ.trans (he x hXe' ξ))
  have hRow := hrow' ξ hParity hξr hξs hXrow' hbal
  change (1+1/100:ℝ)*T≤_
  have hMargin : (1+1/100:ℝ)*T≤((51/50)*(1-1/200)-1/400:ℝ)*T := by
    apply mul_le_mul_of_nonneg_right _ hT.le
    norm_num
  exact hMargin.trans ((by linarith only [hMul,hErr] :
    ((51/50)*(1-1/200)-1/400:ℝ)*T≤ I*raw ξ x-(E₀+E₁/2)).trans hRow)

end
end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzIdealRosserUpper
open HinzRosserPruning HinzIdealRosser HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzMobius UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def upperSupport (D : ℝ) (L : List Id) : Finset Id :=
  ((retainedPaths (normStop idealSize D) false 1 L).toFinset).image List.prod

private theorem real_signedHit_eq {q : Id} (hq : q≠⊥) {P : List Id}
    (hP : P.Nodup) (hp : ∀ p∈P,Prime p) :
    (signedHit (fun p => decide (p∣q)) P:ℝ) =
      if P.prod∣q then muI P.prod else 0 := by
  unfold signedHit muI
  rw [(list_prime_product hp).2]
  have hco : (P : Multiset Id).Nodup := by simpa using hP
  by_cases h : P.prod∣q
  · have htrue := (all_prime_hits_iff_product_dvd hP hp hq).mpr h
    simp [h,htrue,hco]
  · have hf : ¬P.all (fun p => decide (p∣q))=true :=
      fun hh => h ((all_prime_hits_iff_product_dvd hP hp hq).mp hh)
    simp [h,hf]

theorem actual_upper_ideal_rosser {D : ℝ} {L : List Id} (hL : L.Nodup)
    (hprime : ∀ p∈L,Prime p) {q : Id} (hq : q≠⊥) :
    (exactIndicator (fun p => decide (p∣q)) L:ℝ) ≤
      ∑ d∈upperSupport D L, if d∣q then muI d else 0 := by
  let P := retainedPaths (normStop idealSize D) false (1:Id) L
  let hits (p : Id) := decide (p∣q)
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have heq := pruned_eq_path_sum hits (normStop idealSize D) false 1 L
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL hprime
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  have hrow : (∑ d∈upperSupport D L, if d∣q then muI d else 0) =
      (prunedLower hits (normStop idealSize D) false 1 L:ℝ) := by
    rw [heq]
    change (∑ d∈P.toFinset.image List.prod, if d∣q then muI d else 0)=((P.map (signedHit hits)).sum:ℝ)
    rw [Finset.sum_image hprod,List.sum_toFinset _ hnd,Int.cast_list_sum]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro R hR
    have hsub : R.Sublist L := retained_sublist _ _ _ hR
    exact (real_signedHit_eq hq (hL.sublist hsub) (fun p hp=> hprime p (hsub.subset hp))).symm
  rw [hrow]
  exact_mod_cast (pruning_comparison hits (normStop idealSize D) L).2 (1:Id)

theorem ideal_rosser_upper_bound {α : Type*} {D X : ℝ} {L : List Id}
    (hL : L.Nodup) (hprime : ∀ p∈L,Prime p) (A : Finset α) (q : α→Id)
    (hq : ∀ a∈A,q a≠⊥) (density : Id→ℝ) :
    ((A.filter fun a => ∀ p∈L, ¬p∣q a).card:ℝ) ≤
      X*(∑ d∈upperSupport D L,muI d*density d) +
      (∑ d∈upperSupport D L,|((divisorRow A q d).card:ℝ)-X*density d|) := by
  let S := upperSupport D L
  have hsum : ((A.filter fun a => ∀ p∈L,¬p∣q a).card:ℝ) ≤
      ∑ a∈A,∑ d∈S,if d∣q a then muI d else 0 := by
    have hh := Finset.sum_le_sum (s:=A) (fun a ha =>
      actual_upper_ideal_rosser (D:=D) hL hprime (hq a ha))
    simpa only [exact_ideal_indicator,Int.cast_ite,Int.cast_one,Int.cast_zero,
      ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  rw [Finset.sum_comm] at hsum
  have hswap (d : Id) : (∑ a∈A, if d∣q a then muI d else 0)=
      muI d*((divisorRow A q d).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp [divisorRow,mul_comm]
  simp_rw [hswap] at hsum
  let R (d : Id) := ((divisorRow A q d).card:ℝ)-X*density d
  have herr (d : Id) : muI d*((divisorRow A q d).card:ℝ)≤ muI d*(X*density d)+|R d| := by
    have hh : muI d*R d≤|R d| := by
      have habs : |muI d*R d|≤|R d| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_muI_le _)
      exact (le_abs_self _).trans habs
    dsimp [R] at *
    rw [mul_sub] at hh
    linarith only [hh]
  refine hsum.trans ?_
  calc
    _ ≤ ∑ d∈S,(muI d*(X*density d)+|R d|) := Finset.sum_le_sum (fun d _ => herr d)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)

end Zsqrt3Chen.HinzIdealRosserUpper

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper
  HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem rosser_mem_small {ξ : GZ} {z : ℝ} {p : Id} (hp : p∈rosserPrimes ξ z) :
    p∈lemma2SmallPrimes z := (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1

theorem rosser_nodup (ξ : GZ) (z : ℝ) : (rosserPrimes ξ z).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem retained_dvd_primorial {ξ : GZ} {z D : ℝ} {e : Bool} {L : List Id}
    (hL : L∈retainedPaths (normStop idealSize D) e 1 (rosserPrimes ξ z)) :
    L.prod∣lemma2Primorial z := by
  have hsub := retained_sublist _ _ _ hL
  have hnd := (rosser_nodup ξ z).sublist hsub
  have hm : (↑L:Multiset Id)≤(lemma2SmallPrimes z).val := by
    apply Multiset.le_iff_count.mpr
    intro p
    by_cases hp : p∈(↑L:Multiset Id)
    · have hm' : p∈(lemma2SmallPrimes z).val :=
        Finset.mem_val.mpr (rosser_mem_small (hsub.subset (by simpa using hp)))
      have h₁ := (Multiset.nodup_iff_count_le_one.mp (show (↑L:Multiset Id).Nodup by simpa using hnd)) p
      exact h₁.trans (Multiset.count_pos.mpr hm')
    · rw [Multiset.count_eq_zero_of_notMem hp]
      exact Nat.zero_le _
  exact Multiset.prod_dvd_prod_of_le hm

theorem upper_support_le_level {ξ : GZ} {z D : ℝ} (hz : 0≤ z) (hD : 1≤ D) {d : Id}
    (hd : d∈upperSupport D (rosserPrimes ξ z)) : normI d≤ D := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hd
  have hOne : idealSize (1:Id)=1 := map_one _
  have hh := retained_level idealSize D idealSize_nonneg (rosserPrimes ξ z) (rosserPrimes_order ξ z)
    (fun p hp=> normI_ge_one ((mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)).1.ne_zero)
    false 1 (hOne.symm ▸ hD) (by simp) (List.mem_toFinset.mp hP)
  rwa [one_mul] at hh

theorem upper_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤ z) (q : Id) :
    upperSupport (lemma2Cutoff x A₀ q) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z q := by
  intro d hd
  have hD : 1≤ lemma2Cutoff x A₀ q := le_max_left _ _
  have hNorm := upper_support_le_level hz hD hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

theorem lower_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤ z)
    (hD : z≤ lemma2Cutoff x A₀ (⊤:Id)) :
    idealSupport (lemma2Cutoff x A₀ (⊤:Id)) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z ⊤ := by
  intro d hd
  have hp (p : Id) (hp : p∈rosserPrimes ξ z) := (mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)
  have hNorm := idealSupport_level (le_max_left _ _) (rosserPrimes_order ξ z)
    (fun p h=> normI_ge_one (hp p h).1.ne_zero) (fun p h=>(hp p h).2.le.trans hD) hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem rosser_mem_allowed {ξ : GZ} {z : ℝ} (hz : 0≤ z) {p : Id} (hp : p∈rosserPrimes ξ z) :
    Prime p ∧ normI p< z ∧ ¬p∣prin ξ := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (mem_rosserPrimes.mp hp)
  exact ⟨(mem_lemma2SmallPrimes hz |>.mp h1).1,(mem_lemma2SmallPrimes hz |>.mp h1).2,h2⟩

theorem large_prime_coprime_small_product {p : Id} (hp : Prime p) {L : List Id}
    (hL : ∀ d∈L,Prime d ∧ d≠p) : IsCoprime p L.prod := by
  rw [Ideal.isCoprime_iff_sup_eq]
  induction L with
  | nil => simp [Ideal.one_eq_top]
  | cons q L ih =>
      have hq := hL q (by simp)
      have hpm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
      have hqm := (Ideal.isPrime_of_prime hq.1).isMaximal hq.1.ne_zero
      have he : p⊔q=⊤ := by
        by_contra hne
        have F := hpm.eq_of_le hne (le_sup_left : p≤ p⊔q)
        have G := hqm.eq_of_le hne (le_sup_right : q≤ p⊔q)
        exact hq.2 (G.trans F.symm)
      rw [List.prod_cons,Ideal.sup_mul_eq_of_coprime_left he]
      exact ih (fun d hd=> hL d (by simp [hd]))

theorem edge_density_product {ξ : GZ} (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
    {L : List Id} (hL : L.Nodup) (hpL : p∉L) (hall : ∀ q∈L,Prime q ∧ ¬q∣prin ξ) :
    (if coprimeResidue ξ (L.prod*p) then (phi (L.prod*p):ℝ)⁻¹ else 0) =
      directDensity p*(L.map directDensity).prod := by
  let R := p::L
  have hR : R.Nodup := List.nodup_cons.mpr ⟨hpL,hL⟩
  have hR' : ∀ q∈R,Prime q ∧ ¬q∣prin ξ := by
    intro q hq
    change q∈p::L at hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨hp,hpx⟩
    · exact hall _ h
  have he : R.prod=L.prod*p := by simp [R,mul_comm]
  rw [←he,if_pos (allowed_list_coprime hR'),←directDensity_phi_prod hR (fun q hq=>(hR' q hq).1)
    (fun q hq => norm_ne_two_of_allowed hParity (hR' q hq).1 (hR' q hq).2)]
  rfl

theorem upper_prunedMass_edge {ξ : GZ} (hParity : (⟨0,1⟩ : GZ) ∣ ξ) {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
    {L : List Id} (hL : L.Nodup) (hpL : p∉L) (hall : ∀ q∈L,Prime q ∧ ¬q∣prin ξ) (D : ℝ) :
    (∑ d∈upperSupport D L,muI d*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)) =
      directDensity p*prunedMass directDensity (normStop idealSize D) false 1 L := by
  let P := retainedPaths (normStop idealSize D) false (1:Id) L
  have hnd : P.Nodup := nodup_retained _ _ _ hL
  have hprod : Set.InjOn List.prod (P.toFinset : Set (List Id)) := by
    intro X hX Y hY he
    exact prime_product_unique_on_sublists hL (fun q hq=>(hall q hq).1)
      (retained_sublist _ _ _ (List.mem_toFinset.mp hX))
      (retained_sublist _ _ _ (List.mem_toFinset.mp hY)) he
  rw [prunedMass_paths]
  change (∑ d∈P.toFinset.image List.prod,muI d*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)) =
    directDensity p*(P.map (signedMass directDensity)).sum
  rw [Finset.sum_image hprod,List.sum_toFinset _ hnd]
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro R hR
  have hsub : R.Sublist L := retained_sublist _ _ _ hR
  have hR' := hL.sublist hsub
  have hPrime (q : Id) (hq : q∈R) : Prime q ∧ ¬q∣prin ξ := hall _ (hsub.subset hq)
  have hF := list_prime_product (fun q hq=>(hPrime q hq).1)
  rw [edge_density_product hParity hp hpx hR' (fun h=> hpL (hsub.subset h)) hPrime]
  unfold signedMass muI
  rw [hF.2]
  have hh : (R : Multiset Id).Nodup := by simpa using hR'
  rw [if_pos hh,Multiset.coe_card]
  ring

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  HinzDirectEligibleBox GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem primebox_coprime_double_row {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (p d : Id) (hpd : IsCoprime p d) :
    divisorRow (divisorRow (primeBox ht hn ξ hr hs) (fun ω=> prin (ξ-ω)) p)
      (fun ω=> prin (ξ-ω)) d=primeResidueSet ht hn ξ hr hs (d*p) := by
  rw [←divisorRow_primeBox]
  ext ω
  simp only [divisorRow,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hω,hp⟩,hd⟩
    exact ⟨hω,hpd.symm.mul_dvd hd hp⟩
  · rintro ⟨hω,hp⟩
    exact ⟨⟨hω,(dvd_mul_left _ _).trans hp⟩,(dvd_mul_right _ _).trans hp⟩

theorem complement_sifted_edge_card {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (p : Id) (z : ℝ) :
    ((directComplementSifted ht hn ξ hr hs z).filter (fun β=> p∣prin β)).card =
      (((divisorRow (primeBox ht hn ξ hr hs) (fun ω=> prin (ξ-ω)) p).filter
        (fun ω=>∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-ω))).card) := by
  let S := ((directComplementSifted ht hn ξ hr hs z).filter (fun β=> p∣prin β))
  let T := ((divisorRow (primeBox ht hn ξ hr hs) (fun ω=> prin (ξ-ω)) p).filter
        (fun ω=>∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-ω)))
  have hKey (β : GZ) : β∈S ↔ ξ-β∈T := by
    unfold S T directComplementSifted divisorRow primeBox
    simp only [Finset.mem_filter, mem_rosserPrimes, sub_sub_cancel]
    rw [←complement_mem_strictBox ht hn hr hs]
    tauto
  have hEq : S.image (fun β=>ξ-β)=T := by
    ext ω
    constructor
    · intro h
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp h
      exact (hKey β).mp hβ
    · intro h
      exact Finset.mem_image.mpr ⟨ξ-ω,(hKey (ξ-ω)).mpr (by simpa only [sub_sub_cancel] using h),
        sub_sub_cancel _ _⟩
  change S.card=T.card
  rw [←hEq,Finset.card_image_of_injective _ (sub_right_injective (b:=ξ))]

theorem actual_sifted_edge_upper {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {p : Id} (hp : Prime p)
    {z A₀ I : ℝ} (hz : 0≤ z) (hpz : z≤ normI p) (hpx : ¬p∣prin ξ) :
    let x := σ r ξ*σ s ξ
    let D := lemma2Cutoff x A₀ p
    (((directComplementSifted ht hn ξ hr hs z).filter (fun β=> p∣prin β)).card:ℝ) ≤
      I*(directDensity p*prunedMass directDensity (normStop idealSize D) false 1 (rosserPrimes ξ z))+
        lemma2R₀ ht hn ξ hr hs I A₀ z p := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let D := lemma2Cutoff x A₀ p
  let L := rosserPrimes ξ z
  let A := divisorRow (primeBox ht hn ξ hr hs) (fun ω=> prin (ξ-ω)) p
  have hnd := rosser_nodup ξ z
  have hallow (q : Id) (hq : q∈L) : Prime q ∧ ¬q∣prin ξ :=
    ⟨(rosser_mem_allowed hz hq).1,(rosser_mem_allowed hz hq).2.2⟩
  have hnot (q : Id) (hq : q∈L) : q≠p := fun e =>
    not_lt_of_ge hpz (e ▸ (rosser_mem_allowed hz hq).2.1)
  have hq (ω : GZ) (hω : ω∈A) : prin (ξ-ω)≠⊥ := by
    have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).1
    have hβ := (complement_mem_strictBox ht hn hr hs).mpr hv
    apply prin_ne
    intro he
    have hh := (mem_strictBox ht hn hr hs).mp hβ
    rw [he] at hh
    simp [σ] at hh
  let den (d : Id) : ℝ := if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0
  have huv := ideal_rosser_upper_bound (D:=D) (X:=I) hnd (fun q h=> (hallow q h).1) A
    (fun ω=> prin (ξ-ω)) hq den
  have hSub := upper_support_subset_lemma2 (ξ:=ξ) (x:=x) (A₀:=A₀) hz p
  have hErr : (∑ d∈upperSupport D L,|((divisorRow A (fun ω=> prin (ξ-ω)) d).card:ℝ)-I*den d|) ≤
      lemma2R₀ ht hn ξ hr hs I A₀ z p := by
    unfold lemma2R₀
    refine (Finset.sum_le_sum (fun d hd=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg hSub ?_)
    · have hpd : IsCoprime p d := by
        obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hd
        have hsub := retained_sublist _ _ _ (List.mem_toFinset.mp hR)
        exact large_prime_coprime_small_product hp (fun q h=>⟨(hallow q (hsub.subset h)).1,hnot q (hsub.subset h)⟩)
      unfold A den
      rw [primebox_coprime_double_row ht hn ξ hr hs p d hpd]
      have w : 1≤ weight 3 d := one_le_pow₀ (by norm_num)
      have he : |((primeResidueSet ht hn ξ hr hs (d*p)).card:ℝ) -
          I*(if coprimeResidue ξ (d*p) then (phi (d*p):ℝ)⁻¹ else 0)| =
          directError ht hn ξ hr hs I (d*p) := by
        simp only [directError,mul_ite,mul_zero,div_eq_mul_inv]
      rw [he]
      exact le_mul_of_one_le_left (abs_nonneg _) w
    · intro d _ _
      exact mul_nonneg (zero_le_one.trans (show 1≤ weight 3 d from one_le_pow₀ (by norm_num))) (abs_nonneg _)
  have hC := upper_prunedMass_edge hParity hp hpx hnd (fun h=> hnot p h rfl) hallow D
  unfold den at huv
  rw [hC] at huv
  rw [complement_sifted_edge_card ht hn ξ hr hs p z]
  exact huv.trans (add_le_add_right (by simpa only [den] using hErr) _)

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  HinzDirectEligibleBox GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def rawWeightedRosserMain (ξ : GZ) (x A₀ : ℝ) : ℝ :=
  let L := rosserPrimes ξ (lemma2PaperZ x)
  prunedMass directDensity (normStop idealSize (lemma2Cutoff x A₀ (⊤:Id))) true 1 L -
    (∑ p∈lemma2PaperPrimes ξ x,
      directDensity p*prunedMass directDensity (normStop idealSize (lemma2Cutoff x A₀ p)) false 1 L)/2

theorem actual_sifted_root_lower {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z A₀ I : ℝ} (hz : 0≤ z)
    (hD : z≤ lemma2Cutoff (σ r ξ*σ s ξ) A₀ (⊤:Id)) :
    let x := σ r ξ*σ s ξ
    let D := lemma2Cutoff x A₀ (⊤:Id)
    let L := rosserPrimes ξ z
    I*prunedMass directDensity (normStop idealSize D) true 1 L - lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ ≤
      ((directComplementSifted ht hn ξ hr hs z).card:ℝ) := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let D := lemma2Cutoff x A₀ (⊤:Id)
  let L := rosserPrimes ξ z
  have he := complement_sifted_edge_card ht hn ξ hr hs ⊤ z
  have hTop (d : Id) : (⊤:Id)∣d := by rw [←Ideal.one_eq_top]; exact one_dvd _
  have hh (S : Finset GZ) (f : GZ→Id) : divisorRow S f ⊤=S :=
    Finset.filter_eq_self.mpr (fun _ _=> hTop _)
  rw [Finset.filter_eq_self.mpr (fun _ _=> hTop _),hh] at he
  have hBound := direct_rosser_box ht hn ξ hr hs (D:=D) (M:=I) hz
  dsimp only at hBound
  have he' := prunedMass_actual_phi hParity (rosser_nodup ξ z) (ξ:=ξ)
    (fun p hm=>⟨(rosser_mem_allowed hz hm).1,(rosser_mem_allowed hz hm).2.2⟩) D
  rw [←he'] at hBound
  have hES : (∑ d∈idealSupport D L,directError ht hn ξ hr hs I d) ≤ lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ := by
    unfold lemma2R₀
    refine (Finset.sum_le_sum (fun d _=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (lower_support_subset_lemma2 (ξ:=ξ) hz hD) (fun d _ _=> mul_nonneg (zero_le_one.trans (show 1≤ weight 3 d from one_le_pow₀ (by norm_num))) (abs_nonneg _)))
    rw [←Ideal.one_eq_top,mul_one]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤3))
  have hP : ((primeBox ht hn ξ hr hs).filter (fun p=>
        ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))) =
      ((primeBox ht hn ξ hr hs).filter (fun p=>
        ∀ d∈rosserPrimes ξ z,¬d∣prin (ξ-p))) := by
    apply Finset.filter_congr
    intro p _
    simp only [mem_rosserPrimes]
  rw [hP,←he] at hBound
  linarith only [hES,hBound]

theorem actual_weighted_direct_rosser {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (I A₀ : ℝ)
    (hD : lemma2PaperZ (σ r ξ*σ s ξ)≤ lemma2Cutoff (σ r ξ*σ s ξ) A₀ (⊤:Id)) :
    let x := σ r ξ*σ s ξ
    let z := lemma2PaperZ x
    let S := directComplementSifted ht hn ξ hr hs z
    I*rawWeightedRosserMain ξ x A₀ -
      (lemma2R₀ ht hn ξ hr hs I A₀ z ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs I A₀ z p)/2) ≤
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2 := by
  dsimp only
  let x := σ r ξ*σ s ξ
  let z := lemma2PaperZ x
  let L := rosserPrimes ξ z
  let S := directComplementSifted ht hn ξ hr hs z
  have hz : 0≤ z := Real.rpow_nonneg (mul_nonneg hr.le hs.le) _
  have hroot := actual_sifted_root_lower ht hn ξ hParity hr hs (I:=I) hz hD
  have hrow (p : Id) (hp : p∈lemma2PaperPrimes ξ x) :
      (((S.filter (fun β=> p∣prin β)).card):ℝ) ≤
        I*(directDensity p*prunedMass directDensity
          (normStop idealSize (lemma2Cutoff x A₀ p)) false 1 L)+lemma2R₀ ht hn ξ hr hs I A₀ z p := by
    have hp' := (Finset.mem_filter.mp hp).2
    exact actual_sifted_edge_upper ht hn ξ hParity hr hs hp'.1 hz hp'.2.1.le hp'.2.2.2
  have hR := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hR
  unfold rawWeightedRosserMain
  change _≤(S.card:ℝ)-_/2
  linarith only [hroot,hR]

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open Filter GoldenTypeI GoldenDirectSieve HinzVaughan HinzDivisorMoment
open scoped Topology

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem sieve_root_cutoff_eventual :
    ∀ᶠ x : ℝ in atTop, lemma2PaperZ x≤ lemma2Cutoff x 147 (⊤:Id) := by
  have ht := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero 294
    (by norm_num : (3/5:ℝ)<1)
  filter_upwards [ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hs : 0< Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hL : Real.log (Real.sqrt x)=(Real.log x)/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    ring
  have hL0 : 0< Real.log (Real.sqrt x) := by rw [hL]; positivity
  have hE : (1+Real.log x)^294≤ x^(2/5:ℝ) := by
    have he : (1+Real.log x)^294/x*x^(3/5:ℝ)=(1+Real.log x)^294/x^(2/5:ℝ) := by
      rw [show (2/5:ℝ)=1-3/5 by norm_num,Real.rpow_sub hx0,Real.rpow_one]
      field_simp [hx0.ne', (Real.rpow_pos_of_pos hx0 (3/5:ℝ)).ne']
    rw [he] at h
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp h).le.trans_eq (one_mul _)
  have hPow : (Real.log (Real.sqrt x))^294≤(1+Real.log x)^294 := by
    apply pow_le_pow_left₀ hL0.le
    rw [hL]
    linarith
  have hN : normI (⊤:Id)=1 := by
    unfold normI
    rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top, Nat.cast_one]
  unfold lemma2Cutoff
  rw [hN,div_one]
  apply le_max_of_le_right
  rw [show (-(2*(147:ℝ)))= -((294:ℕ):ℝ) by norm_num,Real.rpow_neg hL0.le,Real.rpow_natCast,
    ←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hL0 _)).mpr
  calc
    _ ≤ lemma2PaperZ x*x^(2/5:ℝ) := mul_le_mul_of_nonneg_left (hPow.trans hE) (by
      unfold lemma2PaperZ; exact Real.rpow_nonneg hx0.le _)
    _ = _ := by unfold lemma2PaperZ; rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow]; congr 1; norm_num

end Zsqrt3Chen.HinzWeightedFinalBridge

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

abbrev ActualRawRosserLower (r s : ℝ) : Prop :=
  BalancedRawRosserLower r s (fun ξ x=> rawWeightedRosserMain ξ x 147)

theorem actual_raw_rosser_row {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) :
    BalancedRawRosserRow ht hn (fun ξ x=> rawWeightedRosserMain ξ x 147) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 sieve_root_cutoff_eventual
  refine ⟨max 2 Y,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs W H x I z S hx _
  have hD := hY x ((le_max_right _ _).trans hx)
  exact actual_weighted_direct_rosser ht hn ξ hParity hr hs I 147 hD

theorem balancedWeightedLower_of_actual_raw {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (h : ActualRawRosserLower r s) : BalancedDirectWeightedLower ht hn :=
  balancedWeightedLower_of_raw ht hn hr h (actual_raw_rosser_row ht hn)

theorem analyticRepresentation_of_actual_raw {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (h : ActualRawRosserLower r s) : HinzBridge.AnalyticRepresentation :=
  analyticRepresentation_of_balanced_direct_lower ht hn hr
    (balancedWeightedLower_of_actual_raw ht hn hr h)

end
end Zsqrt3Chen.HinzWeightedFinalBridge

end
