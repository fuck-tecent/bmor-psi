import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part076
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part081
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part074
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part028
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024

section
namespace GoldbachDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzDeweightMeasures HinzScalarPrimeInputs
  HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem balanced_direct_AP_remainders_verified :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(2*Real.log r)
      X₀≤x → W+H≤4*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 := balanced_direct_AP_remainders HinzPerronBoxCoordinates.unitPrimePNT_verified

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzSwitch HinzDirectEligibleBox HinzDeweightMeasures
  HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector Filter
open scoped Classical BigOperators Topology
noncomputable section

 

set_option maxHeartbeats 1800000 in
def BalancedRawRosserLower (r s : ℝ) (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1<X₀ ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let x := σ r ξ*σ s ξ
    X₀≤x → σ r ξ+σ s ξ≤4*Real.sqrt x →
      (51/50:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log x) ≤ raw ξ x

 

set_option maxHeartbeats 1800000 in
def BalancedRawRosserRow {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (raw : GZ→ℝ→ℝ) : Prop :=
  ∃ X₀ : ℝ, 1<X₀ ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
    let W := σ r ξ
    let H := σ s ξ
    let x := W*H
    let I := paperIntegral W H/(2*Real.log r)
    let z := lemma2PaperZ x
    let S := directComplementSifted ht hn ξ hr hs z
    X₀≤x → W+H≤4*Real.sqrt x →
      I*raw ξ x -
        (lemma2R₀ ht hn ξ hr hs I 147 z ⊤+
          (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs I 147 z p)/2) ≤
        (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2

set_option maxHeartbeats 1800000 in
theorem direct_R₀_nonneg {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (I z A : ℝ) (q : Id) :
    0≤lemma2R₀ ht hn ξ hr hs I A z q := by
  unfold lemma2R₀
  exact Finset.sum_nonneg (fun a _=>mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤3) _) (abs_nonneg _))

 

set_option maxHeartbeats 1800000 in
theorem direct_AP_relative_eventually {r s C δ : ℝ} (hn : r*s= -1) (hr : 1<r)
    (hC : 0≤C) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, ∀ ξ : GZ,
      C*x/(lemma2L x)^3≤δ*finalScale r s ξ x := by
  let K := neutralEulerConstant⁻¹/(idealDensity r s*Real.log (r^2))
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hκ := switch_idealDensity_pos hn hr
  have hK : 0<K := div_pos (inv_pos.mpr neutralEulerConstant_pos) (mul_pos hκ hP)
  have hδK := mul_pos hδ hK
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/(δ*K))),
    eventually_gt_atTop (1:ℝ)] with x hx hx1 ξ
  let g := x/(Real.log x)^2
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hg : 0≤g := div_nonneg hx0.le (sq_nonneg _)
  have hLog : C/(Real.log x)≤δ*K := by
    apply (div_le_iff₀ hL).mpr
    exact ((div_le_iff₀ hδK).mp hx).trans_eq (mul_comm _ _)
  have hTK : K*g≤finalScale r s ξ x := by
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
theorem balancedWeightedLower_of_raw {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) {raw : GZ→ℝ→ℝ}
    (hraw : BalancedRawRosserLower r s raw)
    (hrow : BalancedRawRosserRow ht hn raw) :
    BalancedDirectWeightedLower ht hn := by
  obtain ⟨Xr,hXr,hr'⟩ := hraw
  obtain ⟨Xrow,hXrow,hrow'⟩ := hrow
  obtain ⟨Xi,hXi,hi⟩ := balanced_direct_integral_eventual ht hn hr (ε:=1/200) (by norm_num)
  obtain ⟨Xa,hXa,hap⟩ := balanced_direct_AP_remainders_verified
  have hC : 0≤lemmaOneConstant := by
    unfold lemmaOneConstant
    positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  obtain ⟨Xe,he⟩ := eventually_atTop.1
    (direct_AP_relative_eventually hn hr hC (δ:=1/400) (by norm_num))
  let X := max (max Xr Xrow) (max Xi (max Xa Xe))
  refine ⟨1/100,X,by norm_num,hXr.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro ξ hξr hξs x S hx hbal
  let W := σ r ξ
  let H := σ s ξ
  let I := paperIntegral W H/(2*Real.log r)
  let z := lemma2PaperZ x
  let L := Real.log x
  let P := 2*Real.log r
  let K := idealDensity r s
  let B := paperSwitchSingularFactor ξ
  let T := finalScale r s ξ x
  let E₀ := lemma2R₀ ht hn ξ hξr hξs I 147 z ⊤
  let E₁ := ∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hξr hξs I 147 z p
  have hXr' : Xr≤x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hXrow' : Xrow≤x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hXi' : Xi≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hXa' : Xa≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hXe' : Xe≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hXr.trans_le hXr'
  have hL : 0<L := Real.log_pos hx1
  have hP : 0<P := by unfold P; positivity [Real.log_pos hr]
  have hK : 0<K := switch_idealDensity_pos hn hr
  have hB : 0<B := paperSwitchSingularFactor_pos ξ
  have hT : 0<T := finalScale_pos hn hr ξ hx1
  have hrawLo : (51/50:ℝ)*B/(K*L)≤raw ξ x := hr' ξ hξr hξs hXr' hbal
  have hILo : (1-1/200:ℝ)*(x/(P*L))≤I := hi W H hξr hξs hXi' hbal
  have hI : 0≤I := (mul_nonneg (by norm_num : (0:ℝ)≤1-1/200)
    (div_nonneg (zero_le_one.trans hx1.le) (mul_pos hP hL).le)).trans hILo
  have hxP : Real.log (r^2)=P := by unfold P; rw [Real.log_pow]; norm_num
  have hMul : (51/50:ℝ)*(1-1/200)*T≤I*raw ξ x := by
    calc
      _ = ((1-1/200:ℝ)*(x/(P*L)))*((51/50:ℝ)*B/(K*L)) := by
        unfold T finalScale
        rw [hxP]
        change _ * (B/(K*P)*(x/L^2))=_
        field_simp [hP.ne',hK.ne',hL.ne'] <;> ring
      _ ≤ _ := mul_le_mul hILo hrawLo
        (div_nonneg (mul_nonneg (by norm_num) hB.le) (mul_pos hK hL).le) hI
  have happ : E₀+E₁≤lemmaOneConstant*x/(lemma2L x)^3 := hap ht hn hr ξ hξr hξs hXa' hbal
  have hE₁ : 0≤E₁ := Finset.sum_nonneg (fun p _=>direct_R₀_nonneg ht hn ξ hξr hξs I z 147 p)
  have hErr : E₀+E₁/2≤(1/400:ℝ)*T :=
    (show E₀+E₁/2≤E₀+E₁ by linarith).trans (happ.trans (he x hXe' ξ))
  have hRow := hrow' ξ hξr hξs hXrow' hbal
  change (1+1/100:ℝ)*T≤_
  have hMargin : (1+1/100:ℝ)*T≤((51/50)*(1-1/200)-1/400:ℝ)*T := by
    apply mul_le_mul_of_nonneg_right _ hT.le
    norm_num
  exact hMargin.trans ((by linarith only [hMul,hErr] :
    ((51/50)*(1-1/200)-1/400:ℝ)*T≤I*raw ξ x-(E₀+E₁/2)).trans hRow)

end
end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzIdealRosserUpper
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
    exact (real_signedHit_eq hq (hL.sublist hsub) (fun p hp=>hprime p (hsub.subset hp))).symm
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
  have herr (d : Id) : muI d*((divisorRow A q d).card:ℝ)≤muI d*(X*density d)+|R d| := by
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


end GoldbachDot.HinzIdealRosserUpper

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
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

theorem upper_support_le_level {ξ : GZ} {z D : ℝ} (hz : 0≤z) (hD : 1≤D) {d : Id}
    (hd : d∈upperSupport D (rosserPrimes ξ z)) : normI d≤D := by
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hd
  have hOne : idealSize (1:Id)=1 := map_one _
  have hh := retained_level idealSize D idealSize_nonneg (rosserPrimes ξ z) (rosserPrimes_order ξ z)
    (fun p hp=>normI_ge_one ((mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)).1.ne_zero)
    false 1 (hOne.symm ▸ hD) (by simp) (List.mem_toFinset.mp hP)
  rwa [one_mul] at hh

theorem upper_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤z) (q : Id) :
    upperSupport (lemma2Cutoff x A₀ q) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z q := by
  intro d hd
  have hD : 1≤lemma2Cutoff x A₀ q := le_max_left _ _
  have hNorm := upper_support_le_level hz hD hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

theorem lower_support_subset_lemma2 {ξ : GZ} {x A₀ z : ℝ} (hz : 0≤z)
    (hD : z≤lemma2Cutoff x A₀ (⊤:Id)) :
    idealSupport (lemma2Cutoff x A₀ (⊤:Id)) (rosserPrimes ξ z) ⊆ lemma2Divisors x A₀ z ⊤ := by
  intro d hd
  have hp (p : Id) (hp : p∈rosserPrimes ξ z) := (mem_lemma2SmallPrimes hz).mp (rosser_mem_small hp)
  have hNorm := idealSupport_level (le_max_left _ _) (rosserPrimes_order ξ z)
    (fun p h=>normI_ge_one (hp p h).1.ne_zero) (fun p h=>(hp p h).2.le.trans hD) hd
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hd
  exact mem_lemma2Divisors.mpr ⟨retained_dvd_primorial (List.mem_toFinset.mp hL),hNorm⟩

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open HinzRosserPruning HinzRosserPrimeBox HinzIdealRosser HinzIdealRosserUpper HinzRosserActualMain
  HinzRosserMainRecurrence HinzSieveTailMass HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
  GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem rosser_mem_allowed {ξ : GZ} {z : ℝ} (hz : 0≤z) {p : Id} (hp : p∈rosserPrimes ξ z) :
    Prime p ∧ normI p<z ∧ ¬p∣prin ξ := by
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
        have F := hpm.eq_of_le hne (le_sup_left : p≤p⊔q)
        have G := hqm.eq_of_le hne (le_sup_right : q≤p⊔q)
        exact hq.2 (G.trans F.symm)
      rw [List.prod_cons,Ideal.sup_mul_eq_of_coprime_left he]
      exact ih (fun d hd=>hL d (by simp [hd]))

theorem edge_density_product {ξ : GZ} {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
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
  rw [←he,if_pos (allowed_list_coprime hR'),←directDensity_phi_prod hR (fun q hq=>(hR' q hq).1)]
  rfl

theorem upper_prunedMass_edge {ξ : GZ} {p : Id} (hp : Prime p) (hpx : ¬p∣prin ξ)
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
  rw [edge_density_product hp hpx hR' (fun h=>hpL (hsub.subset h)) hPrime]
  unfold signedMass muI
  rw [hF.2]
  have hh : (R : Multiset Id).Nodup := by simpa using hR'
  rw [if_pos hh,Multiset.coe_card]
  ring

end GoldbachDot.HinzWeightedFinalBridge

end
