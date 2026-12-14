import Conjectures.TwinPrimes.RefinedChenCount1715218.CoverPack008
import Conjectures.TwinPrimes.RefinedChenCount1715218.TriplePack011

section PartCoverSum

open Filter Finset Real ChenSwitch ChenCore
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

private theorem localUpper : LocalRectangleUpper := by
  intro η hη
  obtain ⟨K,hK,h⟩ := Triple.eventually_triple_rectangle 8 hη
  refine ⟨K,hK.le,?_⟩
  filter_upwards [h] with W hW
  intro b N V M R J hb hN hN' hV hV' hM hM' hR hJ hlong
  apply hW hb.1 hb.2 hN hN' hM hM' hV hV' hJ hR
  intro m hm
  obtain ⟨r,hr,t,hr',ht,ht',he⟩ := hlong m hm
  exact ⟨r,t,hr',ht,(mem_Icc.mp hr).1,(mem_Icc.mp hr).2,ht',he⟩

private theorem exponent_geo {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, 1 < X ∧
      ∀ i {p q : ℕ}, p ∈ geoPrimes ρ i → q ∈ geoPrimes ρ i →
        |exponent X p-exponent X q| ≤ d := by
  filter_upwards [eventually_gt_atTop (1:ℕ),log_nat_tendsto.eventually
    (eventually_ge_atTop (log ρ/d))] with X hX hL
  refine ⟨hX,?_⟩
  intro i p q hp hq
  obtain ⟨hp',hpi⟩ := (mem_geoPrimes hρ).mp hp
  obtain ⟨hq',hqi⟩ := (mem_geoPrimes hρ).mp hq
  have hL' := log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  exact (exponent_geo_close hρ hX hp'.pos hq'.pos (hpi.trans hqi.symm)).trans
    ((div_le_iff₀ hL').mpr (by nlinarith only [(div_le_iff₀ hd).mp hL]))

private theorem witness_project {X : ℕ} {high : Bool} {w : PrimeTriple} (hX : 1 < X)
    (hw : live X high w) {d : ℝ} (hd : 0 ≤ d) (hW : |exponent X (tripleProduct w)-1| ≤ d) :
    ∃ a b, angleDomain high a b ∧ |exponent X w.1-a| ≤ d ∧ |exponent X w.2.1-b| ≤ d := by
  obtain ⟨hr,hs,ht,hrs,hst,ha,hb,hh⟩ := hw.1
  have h₁ := exponent_mono hX hr.pos hrs.le
  have h₂ := exponent_mono hX hs.pos hst.le
  have h₃ := (abs_le.mp hW).2
  rw [exponent_product hr.pos hs.pos ht.pos] at h₃
  have hh' : if high then beta ≤ exponent X w.1 else exponent X w.1 ≤ beta := by
    cases high
    · exact hh.le
    · exact hh
  exact angles_project high hd ha hb h₁ (by linarith only [h₂,h₃]) hh'

private theorem box_in_slab {X : ℕ} {ρ d : ℝ} (hρ : 1 < ρ)
    (hX : 1 < X) {s : Slab} {a b : ℝ} (hs : s.Contains a b)
    {w i : PrimeTriple} (hw : w ∈ geoBox ρ i) (hw' : InWindow X 0 w)
    (ha : |exponent X w.1-a| ≤ d) (hb : |exponent X w.2.1-b| ≤ d)
    (hclose : ∀ i {p q : ℕ}, p ∈ geoPrimes ρ i → q ∈ geoPrimes ρ i →
      |exponent X p-exponent X q| ≤ d) :
    geoBox ρ i ⊆ s.paddedTriples d X (windowUpper ρ X) := by
  intro z hz
  obtain ⟨hr,ht,hu⟩ : _ ∧ _ ∧ _ := by simpa only [geoBox,mem_product] using hw
  obtain ⟨hr',ht',hu'⟩ : _ ∧ _ ∧ _ := by simpa only [geoBox,mem_product] using hz
  obtain ⟨hrP,hsP,htP,_⟩ := (mem_geoBox hρ).mp hz
  obtain ⟨_,hU,_⟩ := geoBox_window hρ hw hw' hz
  have ha' := abs_le.mp (hclose _ hr' hr)
  have hb' := abs_le.mp (hclose _ ht' ht)
  have hA := abs_le.mp ha
  have hB := abs_le.mp hb
  obtain ⟨⟨hal,hau⟩,⟨hbl,hbu⟩⟩ := hs
  refine (s.mem_paddedTriples hX).mpr ⟨hrP,hsP,htP,⟨?_,?_⟩,⟨?_,?_⟩,hU⟩
  · unfold Slab.leftA
    linarith only [ha'.1,hA.1,hal]
  · unfold Slab.rightA
    linarith only [ha'.2,hA.2,hau]
  · unfold Slab.leftB
    linarith only [hb'.1,hB.1,hbl]
  · unfold Slab.rightB
    linarith only [hb'.2,hB.2,hbu]

private theorem price_box {X : ℕ} {ρ d : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 11/10)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (W₀ : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hRect : ∀ W : ℕ, W₀ ≤ W → ∀ (b : ℝ) (N V M R : ℕ) (J : Finset ℕ),
      b ∈ Set.Icc (33/100:ℝ) (56/125) →
      (W:ℝ)^b/2 ≤ N → (N:ℝ) ≤ 2*(W:ℝ)^b → N ≤ V → V ≤ 2*N →
      (W:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(W:ℝ) →
      (W:ℝ)^(1/10:ℝ) ≤ R → J ⊆ Icc M (2*M) →
      (∀ m ∈ J, ∃ r ∈ Icc R (2*R), ∃ t : ℕ, r.Prime ∧ t.Prime ∧
        (W:ℝ)^(1/4:ℝ) ≤ t ∧ m = r*t) →
      ((rectangleSelected N V J).card:ℝ) ≤
        (((Ioc N V).filter Nat.Prime).card:ℝ)*J.card*
          (((2:ℝ)/Triple.paidLevel b+d)*(2*twinConst)/log W) + K*(W:ℝ)/(log W)^8)
    (hX : 1 < X) {high : Bool} {s : Slab} (hsPrice : s.CoversPrice) {a b : ℝ}
    (hs : s.Contains a b) (hab : angleDomain high a b)
    {w i : PrimeTriple} (hw : w ∈ geoBox ρ i) (hw' : live X high w)
    (hb : |exponent X w.2.1-b| ≤ d)
    (hRanges : let W := tripleProduct w
      W₀ ≤ W ∧ 1 < W ∧ |exponent X W-1| ≤ d ∧
      |exponent X w.2.1-exponent W w.2.1| ≤ d ∧
      exponent W w.2.1 ∈ Set.Icc (33/100:ℝ) (56/125) ∧
      20 ≤ w.1 ∧ 20 ≤ w.2.1 ∧ 20 ≤ w.2.2 ∧
      (W:ℝ)^(1/10:ℝ) ≤ (w.1:ℝ)/2 ∧ (W:ℝ)^(1/4:ℝ) ≤ (w.2.2:ℝ)/2) :
    ((chosen ρ i).card:ℝ) ≤
      ((geoBox ρ i).card:ℝ)*(s.price+17*d)*(2*twinConst)/((1-d)*log X) +
      K*(((X:ℝ)+2)/(((1-d)*log X)^8)) := by
  let W := tripleProduct w
  let t := exponent W w.2.1
  obtain ⟨hW₀,hW,hScale,hComp,hT,hr,hs',ht,hR,hV⟩ := hRanges
  obtain ⟨hNV,hNV₂,hNM,hNM',hNb,hNb',hRb,hG,hJ⟩ := box_parameters hρ hρ' hw hr hs' ht
  have hwP := (mem_geoBox hρ).mp hw
  have hPow : (W:ℝ)^t = w.2.1 := rpow_exponent hW hwP.2.1.pos
  have hN2 : (middleLower ρ i:ℝ) ≤ 2*(W:ℝ)^t := by
    rw [hPow]
    exact hNb'.trans (by linarith only [Nat.cast_nonneg (α := ℝ) w.2.1])
  have hW2 : (tripleProduct w:ℝ) ≤ 2*(W:ℝ) := by
    change (W:ℝ) ≤ 2*(W:ℝ)
    linarith only [Nat.cast_nonneg (α := ℝ) W]
  have hRect' := hRect W hW₀ t (middleLower ρ i) (middleUpper ρ i)
    (cofactorLower ρ i) (smallLower ρ i) (cofactorSet ρ i)
    hT (hPow.symm ▸ hNb) hN2
    hNV hNV₂ hNM (hNM'.trans hW2)
    (hR.trans hRb) (fun _ hm => (hJ _ hm).1) (fun m hm => by
      obtain ⟨r,hr',v,hv,hrP,he⟩ := (hJ m hm).2
      exact ⟨r,hr',v,hrP,((mem_geoPrimes hρ).mp hv).1,hV.trans (hG _ hv),he⟩)
  obtain ⟨ha0,hb0,_,hSum,_⟩ := hab
  have bRange : b ∈ Set.Icc (33/100:ℝ) (56/125) :=
    ⟨by unfold beta at hb0; linarith only [hb0],
     by unfold zCut at ha0; linarith only [ha0,hSum]⟩
  have hAbs : |t-b| ≤ 2*d := by
    apply abs_le.mpr
    obtain ⟨h₁,h₂⟩ := abs_le.mp hComp
    obtain ⟨h₃,h₄⟩ := abs_le.mp hb
    change -(2*d) ≤ exponent W w.2.1-b ∧ exponent W w.2.1-b ≤ 2*d
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  have hPrice' := price_shift hT bRange hAbs
  have hPrice : 2/Triple.paidLevel t+d ≤ s.price+17*d := by
    linarith only [hPrice',hsPrice b hs.2]
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hL' : 0 < (1-d)*log (X:ℝ) := mul_pos (by linarith only [hd']) hL
  have hLScale : (1-d)*log (X:ℝ) ≤ log (W:ℝ) := by
    have hh := (abs_le.mp hScale).1
    apply (le_div_iff₀ hL).mp
    unfold exponent at hh
    linarith only [hh]
  have hRaw : (((Ioc (middleLower ρ i) (middleUpper ρ i)).filter Nat.Prime).card:ℝ)*
      ((cofactorSet ρ i).card:ℝ) ≤ (geoBox ρ i).card := by
    rw [middleLower,middleUpper,← geo_endpoints hρ]
    exact_mod_cast raw_box_count ρ i
  have hTwo : 0 < 2*twinConst := by linarith [twinConst_pos]
  have hPaid : 0 < Triple.paidLevel t := (by norm_num : (0:ℝ) < 1/2).trans_le (paid_pos hT)
  have hW' : (W:ℝ) ≤ (X:ℝ)+2 := by exact_mod_cast hw'.2.2.1
  have hSel : ((chosen ρ i).card:ℝ) ≤
      (rectangleSelected (middleLower ρ i) (middleUpper ρ i) (cofactorSet ρ i)).card :=
    Nat.cast_le.mpr (box_count hρ i)
  apply hSel.trans (hRect'.trans _)
  apply add_le_add
  · calc
      _ ≤ (geoBox ρ i).card*((2/Triple.paidLevel t+d)*(2*twinConst)/log W) :=
        mul_le_mul_of_nonneg_right hRaw (by positivity)
      _ ≤ (geoBox ρ i).card*((s.price+17*d)*(2*twinConst)/((1-d)*log X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice hTwo.le)
          (hL'.trans_le hLScale).le).trans (div_le_div_of_nonneg_left
          (mul_nonneg (add_nonneg s.price_nonneg (by positivity)) hTwo.le) hL' hLScale)
      _ = _ := by ring
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hW' (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hL' _) (pow_le_pow_left₀ hL'.le hLScale _))) hK

theorem fixed_cover_upper {ι : Type*} (F : Finset ι) (slab : ι → Slab) (high : Bool)
    (hCover : SlabsCover F slab high) (hCost : ∀ j ∈ F, (slab j).CoversPrice)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hDom : ∀ j ∈ F, 0 < (slab j).leftA d ∧ 0 < (slab j).leftB d ∧
      (slab j).rightA d < 1-(slab j).rightB d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ((sourcePrimes X high).card:ℝ) ≤ cutoff X +
        ((1+d)*windowUpper (1+d) X/log X)*
          (∑ j ∈ F, ((slab j).price+17*d)*(slab j).paddedMass d) *
          (2*twinConst/((1-d)*log X)) +
        ((geoIndices (1+d) X).card:ℝ) * (K*(((X:ℝ)+2)/(((1-d)*log X)^8))) := by
  let ρ := 1+d
  have hρ : 1 < ρ := by dsimp [ρ]; linarith
  have hρ' : ρ ≤ 11/10 := by dsimp [ρ]; linarith
  obtain ⟨K,hK,hRect⟩ := localUpper d hd
  obtain ⟨W₀,hRect⟩ := eventually_atTop.mp hRect
  have hM : ∀ᶠ X : ℕ in atTop, ∀ j ∈ F, ∀ B : ℝ, (X:ℝ) ≤ B →
      (((slab j).paddedTriples d X B).card:ℝ) ≤ ((1+d)*B/log X)*(slab j).paddedMass d := by
    rw [eventually_all_finset]
    intro j hj
    obtain ⟨ha,hb,hc⟩ := hDom j hj
    exact (slab j).paddedTriples_upper hd ha hb hc
  refine ⟨K,hK,?_⟩
  filter_upwards [local_ranges hρ hd hd' W₀, exponent_geo hρ hd,hM] with X hRange hClose hM
  let B := windowUpper ρ X
  let keys := active ρ X high
  let P : ι → ℝ := fun j => (slab j).price+17*d
  let E : ℝ := K*(((X:ℝ)+2)/(((1-d)*log X)^8))
  let G : ℝ := 2*twinConst/((1-d)*log X)
  have hL := log_pos (show (1:ℝ) < X by exact_mod_cast hRange.1)
  have hD : 0 < 1-d := by linarith only [hd']
  have hGP : 0 ≤ G := by have h := twinConst_pos; unfold G; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : (X:ℝ) ≤ B := by
    unfold B windowUpper
    have h := one_le_pow₀ hρ.le (n := 3)
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (X:ℝ)+2 by positivity)]
  have hKey {i : PrimeTriple} (hi : i ∈ keys) :
      ∃ j ∈ F, geoBox ρ i ⊆ (slab j).paddedTriples d X B ∧
        ((chosen ρ i).card:ℝ) ≤ ((geoBox ρ i).card:ℝ)*P j*G+E := by
    obtain ⟨w,hw,hw'⟩ := active_witness hρ hi
    have hR := hRange.2 high i w hw hw'
    obtain ⟨a,b,hab,ha,hb⟩ := witness_project hRange.1 hw' hd.le hR.2.2.1
    obtain ⟨j,hj,hs⟩ := hCover a b hab
    refine ⟨j,hj,box_in_slab hρ hRange.1 hs hw hw'.2 ha hb hClose.2,?_⟩
    have hh := price_box hρ hρ' hd hd' W₀ K hK hRect hRange.1 (hCost j hj) hs hab hw hw' hb hR
    refine hh.trans_eq ?_
    unfold P G E
    ring
  let owner (i : PrimeTriple) :=
    if hh : ∃ j ∈ F, geoBox ρ i ⊆ (slab j).paddedTriples d X B ∧
        ((chosen ρ i).card:ℝ) ≤ ((geoBox ρ i).card:ℝ)*P j*G+E then some hh.choose else none
  have hOwn {i : PrimeTriple} (hi : i ∈ keys) :
      ∃ j ∈ F, owner i = some j ∧ geoBox ρ i ⊆ (slab j).paddedTriples d X B ∧
        ((chosen ρ i).card:ℝ) ≤ ((geoBox ρ i).card:ℝ)*P j*G+E := by
    have hh := hKey hi
    exact ⟨hh.choose,hh.choose_spec.1, by dsimp [owner]; rw [dite_eq_left hh],hh.choose_spec.2⟩
  let N (i : PrimeTriple) := (owner i).elim 0 P
  have hMain :
      (∑ i ∈ keys, ((chosen ρ i).card:ℝ)) ≤
        (∑ i ∈ keys, ((geoBox ρ i).card:ℝ)*N i)*G + (keys.card:ℝ)*E := by
    calc
      _ ≤ ∑ i ∈ keys, (((geoBox ρ i).card:ℝ)*N i*G+E) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j,_,hji,_,hM'⟩ := hOwn hi
        simpa only [N,hji,Option.elim_some] using hM'
      _ = _ := by simp only [sum_add_distrib,sum_mul,sum_const,nsmul_eq_mul]
  have hMass :
      (∑ i ∈ keys, ((geoBox ρ i).card:ℝ)*N i) ≤
        ((1+d)*B/log X)*(∑ j ∈ F, P j*(slab j).paddedMass d) := by
    have hMaps : ∀ i ∈ keys, owner i ∈ F.image some := by
      intro i hi
      obtain ⟨j,hj,hji,_,_⟩ := hOwn hi
      exact mem_image.mpr ⟨j,hj,hji.symm⟩
    rw [← sum_fiberwise_of_maps_to hMaps (fun i => ((geoBox ρ i).card:ℝ)*N i)]
    rw [sum_image (fun _ _ _ _ h => Option.some.inj h),mul_sum]
    apply sum_le_sum
    intro j hj
    let T := keys.filter (fun i => owner i = some j)
    have hSum :
        (∑ i ∈ T, ((geoBox ρ i).card:ℝ)) ≤ (((slab j).paddedTriples d X B).card:ℝ) := by
      have hDis : (T : Set PrimeTriple).PairwiseDisjoint (geoBox ρ) :=
        fun _ _ _ _ hne => geoBox_disjoint ρ hρ hne
      rw [← Nat.cast_sum,← card_biUnion hDis]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro w hw
      obtain ⟨i,hi,hw'⟩ := mem_biUnion.mp hw
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      obtain ⟨j',_,hji,hSub,_⟩ := hOwn hi'
      have hEq : j' = j := Option.some.inj (hji.symm.trans he)
      subst j'
      exact hSub hw'
    calc
      _ = P j*(∑ i ∈ T, ((geoBox ρ i).card:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        have hni : N i = P j := by
          change (owner i).elim 0 P = P j
          rw [(mem_filter.mp hi).2]
          rfl
        rw [hni,mul_comm]
      _ ≤ P j*(((slab j).paddedTriples d X B).card:ℝ) :=
        mul_le_mul_of_nonneg_left hSum (add_nonneg (slab j).price_nonneg (by positivity))
      _ ≤ P j*(((1+d)*B/log X)*(slab j).paddedMass d) :=
        mul_le_mul_of_nonneg_left (hM j hj B hB)
          (add_nonneg (slab j).price_nonneg (by positivity))
      _ = _ := by ring
  have hIndex : (keys.card:ℝ) ≤ (geoIndices ρ X).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hFinal := add_le_add (mul_le_mul_of_nonneg_right hMass hGP)
    (mul_le_mul_of_nonneg_right hIndex hE)
  refine (source_count hρ X high).trans ?_
  linarith only [hMain,hFinal]

end
end Chen1715.Cover

end PartCoverSum

section PartCoverLimit

open Filter Finset Real ChenSwitch ChenCore
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

def referenceMass (X : ℕ) : ℝ := (2*twinConst)*(X:ℝ)/(log (X:ℝ))^2

def paddedTotal {ι : Type*} (F : Finset ι) (slab : ι → Slab) (d : ℝ) : ℝ :=
  ((1+d)^4/(1-d))*(∑ j ∈ F, ((slab j).price+17*d)*(slab j).paddedMass d)

theorem paddedTotal_continuous {ι : Type*} (F : Finset ι) (slab : ι → Slab) :
    ContinuousAt (paddedTotal F slab) 0 := by
  have h : ContinuousAt (fun d : ℝ => (∑ j ∈ F, ((slab j).price+17*d)*(slab j).paddedMass d)) 0 :=
    tendsto_finsetSum F (fun j _ =>
      (show ContinuousAt (fun d : ℝ => (slab j).price+17*d) 0 by fun_prop).mul
        (slab j).paddedMass_continuous)
  exact (show ContinuousAt (fun d : ℝ => (1+d)^4/(1-d)) 0 by
    fun_prop (disch := norm_num)).mul h

theorem paddedTotal_zero {ι : Type*} (F : Finset ι) (slab : ι → Slab) :
    paddedTotal F slab 0 = slabTotal F slab := by
  simp [paddedTotal,slabTotal,Slab.paddedMass_zero]

theorem fixed_cover_majorant {ι : Type*} (F : Finset ι) (slab : ι → Slab) (high : Bool)
    (hCover : SlabsCover F slab high) (hCost : ∀ j ∈ F, (slab j).CoversPrice)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hDom : ∀ j ∈ F, 0 < (slab j).leftA d ∧ 0 < (slab j).leftB d ∧
      (slab j).rightA d < 1-(slab j).rightB d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ((sourcePrimes X high).card:ℝ) ≤ referenceMass X *
        ((1+2/(X:ℝ))*paddedTotal F slab d + C/(log X)^3) := by
  obtain ⟨K,hK,hBound⟩ := fixed_cover_upper F slab high hCover hCost hd hd' hDom
  let D := (2/log (1+d)+1)^3
  let C := (1+3*D*K/(1-d)^8)/(2*twinConst)
  have hD : 0 ≤ D := by
    have h : 0 < log (1+d) := log_pos (by linarith)
    unfold D
    positivity
  have hS : 0 < 1-d := by linarith
  have hTwin : 0 < 2*twinConst := by linarith [twinConst_pos]
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (3:ℕ)] with X hBound hX
  have hXr : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := by linarith
  have hL : 0 < log (X:ℝ) := log_pos (by linarith)
  have hρ : 1 < 1+d := by linarith
  have hIndex : ((geoIndices (1+d) X).card:ℝ) ≤ D*(log X)^3 := geoIndices_card_bound hρ hX
  have hP : 0 ≤ K*(((X:ℝ)+2)/(((1-d)*log X)^8)) := by positivity
  have hErr : ((geoIndices (1+d) X).card:ℝ)* (K*(((X:ℝ)+2)/(((1-d)*log X)^8))) ≤
        (3*D*K/(1-d)^8)*((X:ℝ)/(log X)^5) := by
    calc
      _ ≤ (D*(log X)^3)* (K*(((X:ℝ)+2)/(((1-d)*log X)^8))) :=
        mul_le_mul_of_nonneg_right hIndex hP
      _ ≤ (D*(log X)^3)* (K*((3*(X:ℝ))/(((1-d)*log X)^8))) := by
        gcongr
        linarith
      _ = _ := by field_simp
  have hMain :
      ((1+d)*windowUpper (1+d) X/log X)*
        (∑ j ∈ F, ((slab j).price+17*d)*(slab j).paddedMass d) *
        (2*twinConst/((1-d)*log X)) =
      referenceMass X*((1+2/(X:ℝ))*paddedTotal F slab d) := by
    unfold windowUpper referenceMass paddedTotal
    field_simp
  have hErr' : cutoff X + (3*D*K/(1-d)^8)*((X:ℝ)/(log X)^5) =
      referenceMass X*(C/(log X)^3) := by
    unfold C cutoff referenceMass
    field_simp [twinConst_pos.ne']
  calc
    _ ≤ _ := hBound
    _ ≤ _ := by rw [hMain,mul_add,← hErr']; linarith only [hErr]

theorem eventual_cover_upper {ι : Type*} (F : Finset ι) (slab : ι → Slab) (high : Bool)
    (hCover : SlabsCover F slab high) (hCost : ∀ j ∈ F, (slab j).CoversPrice)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((sourcePrimes X high).card:ℝ) ≤
      referenceMass X * (slabTotal F slab+ε) := by
  have hDom : ∀ᶠ d : ℝ in 𝓝 0, ∀ j ∈ F, 0 < (slab j).leftA d ∧ 0 < (slab j).leftB d ∧
    (slab j).rightA d < 1-(slab j).rightB d := by
    rw [eventually_all_finset]
    exact fun j _ => (slab j).domains_eventually
  have hVal := (paddedTotal_continuous F slab).eventually
    (gt_mem_nhds (show paddedTotal F slab 0 < slabTotal F slab+ε/2 by
      rw [paddedTotal_zero]; linarith))
  have hSmall :=
    (gt_mem_nhds (show (0:ℝ) < 1/1000 by norm_num) :
      ∀ᶠ x : ℝ in 𝓝 0, x < 1/1000)
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨d,hd,hDom',hVal',hSmall'⟩ := (hPos.and
    ((hDom.and (hVal.and hSmall)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < d at hd
  obtain ⟨C,hC,hBound⟩ := fixed_cover_majorant F slab high hCover hCost hd hSmall'.le hDom'
  have hx := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := log_nat_tendsto
  have ht₁ : Tendsto (fun X : ℕ => (1:ℝ)+2/(X:ℝ)) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h₂ : Tendsto (fun X : ℕ => 2*(X:ℝ)⁻¹) atTop (𝓝 (2*0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hx)
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using h₁.add h₂
  have ht₂ : Tendsto (fun X : ℕ => C/(log X)^3) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    have h₂ : Tendsto (fun X : ℕ => ((log X)^3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp hlog)
    simpa only [div_eq_mul_inv,mul_zero] using h₁.mul h₂
  have ht : Tendsto (fun X : ℕ => (1+2/(X:ℝ))*paddedTotal F slab d + C/(log X)^3)
      atTop (𝓝 (paddedTotal F slab d)) := by
    simpa only [one_mul,add_zero] using (ht₁.mul_const (paddedTotal F slab d)).add ht₂
  have hLt : paddedTotal F slab d < slabTotal F slab+ε := by
    linarith only [hVal',hε]
  filter_upwards [hBound,ht.eventually (gt_mem_nhds hLt),eventually_gt_atTop (1:ℕ)]
    with X hBound hX' hX
  refine hBound.trans (mul_le_mul_of_nonneg_left hX'.le ?_)
  have h := twinConst_pos
  unfold referenceMass
  positivity

end
end Chen1715.Cover

end PartCoverLimit
