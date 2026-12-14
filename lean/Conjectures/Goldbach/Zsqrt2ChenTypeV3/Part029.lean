import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part024
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part025
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part027
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part005
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part026

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen.Part029
(614d6d9b1, Apache-2.0).

The two real embeddings have symmetric bounds after balancing. The sum bound
for quotient side lengths retains the original constant. -/

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def paperPrimorial (ξ : GZ) (z : ℝ) : Id :=
  (paperSmallPrimes ξ z).val.prod



theorem siftCondition_iff_coprime (ξ : GZ) (z : ℝ) (β : GZ) :
    siftCondition ξ z β ↔ IsCoprime (prin (ξ-β)) (paperPrimorial ξ z) := by
  have hpr {p : Id} (hp : p ∈ paperSmallPrimes ξ z) : Prime p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hV : paperPrimorial ξ z ≠ ⊥ := by
    apply Multiset.prod_ne_zero
    intro hz
    exact (hpr (show (0:Id) ∈ paperSmallPrimes ξ z from hz)).ne_zero rfl
  have hf : UniqueFactorizationMonoid.normalizedFactors (paperPrimorial ξ z) =
      (paperSmallPrimes ξ z).val :=
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
      (fun p hp => hpr (show p ∈ paperSmallPrimes ξ z from hp))
  rw [Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro h
    by_contra hbad
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hbad
    have hvp : paperPrimorial ξ z ≤ p := le_sup_right.trans hle
    have hm := (Ideal.mem_normalizedFactors_iff hV).mpr ⟨hp.isPrime,hvp⟩
    rw [hf] at hm
    exact h p (show p ∈ paperSmallPrimes ξ z from hm)
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
  · intro h p hp hd
    have hm : p ∈ UniqueFactorizationMonoid.normalizedFactors (paperPrimorial ξ z) := by
      rw [hf]
      exact hp
    obtain ⟨hp',hpV⟩ := (Ideal.mem_normalizedFactors_iff hV).mp hm
    have ht := sup_le (Ideal.dvd_iff_le.mp hd) hpV
    rw [h] at ht
    exact hp'.ne_top (top_le_iff.mp ht)

private theorem prin_mul (a b : GZ) : prin (a*b) = prin a * prin b :=
  (Ideal.span_singleton_mul_span_singleton a b).symm




noncomputable def quotientBox {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (a : GZ) : Finset GZ :=
  if hAr : 0<σ r a then
    if hAs : 0<σ s a then
      strictBox htr hnm (div_pos hW hAr) (div_pos hH hAs)
    else ∅
  else ∅

theorem quotientBox_area {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {a : GZ} (hAr : 0<σ r a) (hAs : 0<σ s a) :
    W/σ r a*(H/σ s a) = W*H / normI (prin a) := by
  rw [norm_prin htr hnm hAr.le hAs.le]
  ring

theorem mem_quotientBox {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {a η : GZ} (hAr : 0<σ r a) (hAs : 0<σ s a) :
    η ∈ quotientBox htr hnm hW hH a ↔ a*η ∈ strictBox htr hnm hW hH := by
  have hr' : r*r=1+2*r := by linear_combination r*htr-hnm
  have hs' : s*s=1+2*s := by linear_combination s*htr-hnm
  rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs,mem_strictBox,mem_strictBox,
    σ_mul hr',σ_mul hs']
  constructor
  · rintro ⟨a₁,a₂,a₃,a₄⟩
    exact ⟨mul_pos hAr a₁,mul_comm (σ r η) _ ▸ (lt_div_iff₀ hAr).mp a₂,
      mul_pos hAs a₃,mul_comm (σ s η) _ ▸ (lt_div_iff₀ hAs).mp a₄⟩
  · rintro ⟨a₁,a₂,a₃,a₄⟩
    exact ⟨pos_of_mul_pos_right a₁ hAr.le,(lt_div_iff₀ hAr).mpr (by simpa only [mul_comm] using a₂),
      pos_of_mul_pos_right a₃ hAs.le,(lt_div_iff₀ hAs).mpr (by simpa only [mul_comm] using a₄)⟩

noncomputable def switchedQuotientBox {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (a : GZ) : Finset GZ :=
  (quotientBox htr hnm hr hs a).filter (fun η => siftCondition ξ z (a*η))



theorem switched_row_reindex {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) (m : Pair) (a : GZ)
    (hI : pairIdeal m ≠ ⊥) (ha : prin a = pairIdeal m) (hAr : 0<σ r a) (hAs : 0<σ s a) :
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, rowWeight x m β) =
      ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z a,
        lambdaI (prin η) / Real.log (x / normI (pairIdeal m)) := by
  let S := switchedSet htr hnm ξ hr hs z
  let U := switchedQuotientBox htr hnm ξ hr hs z a
  let B := S.filter (fun β => pairIdeal m ∣ prin β)
  let f (η : GZ) := a*η
  let F (β : GZ) := lambdaI (quotI (prin β) (pairIdeal m)) / Real.log (x / normI (pairIdeal m))
  have ha0 : a≠0 := by
    intro h
    exact hI (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hbij : U.image f = B := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      obtain ⟨hg,hS⟩ := Finset.mem_filter.mp hη
      have hb := (mem_quotientBox htr hnm hr hs hAr hAs).mp hg
      refine ⟨Finset.mem_filter.mpr ⟨hb,hS⟩,⟨prin η,?_⟩⟩
      exact (prin_mul a η).trans (congrArg (· * prin η) ha)
    · rintro ⟨hβ,hd⟩
      obtain ⟨hg,hS⟩ := Finset.mem_filter.mp hβ
      have hmem : β ∈ prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨η,Finset.mem_filter.mpr ⟨(mem_quotientBox htr hnm hr hs hAr hAs).mpr hg,hS⟩,rfl⟩
  have hfi : Function.Injective f := fun η η' h => mul_left_cancel₀ ha0 h
  calc
    _ = ∑ β ∈ B, F β := (Finset.sum_filter _ _).symm
    _ = ∑ η ∈ U, F (f η) := by rw [←hbij,Finset.sum_image hfi.injOn]
    _ = _ := by
      refine Finset.sum_congr rfl (fun η hη => ?_)
      have hp : prin (a*η) = pairIdeal m * prin η := by rw [prin_mul,ha]
      have hd : pairIdeal m ∣ prin (a*η) := ⟨prin η,hp⟩
      have he : quotI (prin (a*η)) (pairIdeal m) = prin η :=
        mul_left_cancel₀ hI ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans hp)
      exact congrArg (fun P => lambdaI P / Real.log (x/normI (pairIdeal m))) he



theorem switched_sum_reindex {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hx : 1<σ r ξ*σ s ξ)
    (a : Pair → GZ)
    (ha : ∀ m ∈ paperPairs ξ (σ r ξ*σ s ξ), prin (a m)=pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m)) :
    let x := σ r ξ*σ s ξ
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) =
      ∑ m ∈ paperPairs ξ x, ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z (a m),
        lambdaI (prin η) / Real.log (x/normI (pairIdeal m)) := by
  dsimp only
  unfold paperA₀
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨hA,hAr,hAs⟩ := ha m hm
  exact switched_row_reindex htr hnm ξ hr hs _ z m (a m) (pair_norm_lt hx hm).1 hA hAr hAs



theorem switched_sum_reindex_balanced {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    ∃ a : Pair → GZ,
      (∀ m ∈ paperPairs ξ x, prin (a m) = pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m) ∧
        σ r (a m) ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m)) ∧
        σ s (a m) ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m))) ∧
      (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) =
        ∑ m ∈ paperPairs ξ x, ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z (a m),
          lambdaI (prin η) / Real.log (x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  have H (m : Pair) (hm : m ∈ paperPairs ξ x) :
      ∃ a : GZ, prin a=pairIdeal m ∧ 0<σ r a ∧ 0<σ s a ∧
        σ r a ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m)) ∧
        σ s a ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m)) :=
    positive_balanced_ideal_generator htr hnm hr1 (pairIdeal m) (pair_norm_lt hx hm).1
  let a (m : Pair) := if hm : m ∈ paperPairs ξ x then (H m hm).choose else 0
  have ha (m : Pair) (hm : m ∈ paperPairs ξ x) :
      prin (a m)=pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m) ∧
        σ r (a m) ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m)) ∧
        σ s (a m) ≤ Real.sqrt 6 * Real.sqrt (normI (pairIdeal m)) := by
    dsimp only [a]
    rw [dite_eq_left hm]
    exact (H m hm).choose_spec
  refine ⟨a,ha,switched_sum_reindex htr hnm ξ hr hs z hx a ?_⟩
  intro m hm
  exact ⟨(ha m hm).1,(ha m hm).2.1,(ha m hm).2.2.1⟩

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzDirectSquareTail
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI HinzSwitch HinzMitsuiAngle
open UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem divisible_strictBox_count {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) {q : Id} (hq : q≠⊥) :
    (((strictBox ht hn hW hH).filter (fun β => q∣prin β)).card:ℝ)≤ W*H/normI q+1 := by
  obtain ⟨a,ha,hAr,hAs,_,_⟩ := positive_balanced_ideal_generator ht hn hr q hq
  have ha' : prin a=q := ha
  have ha0 : a≠0 := by rintro rfl; simp [σ] at hAr
  let U := quotientBox ht hn hW hH a
  let V := (strictBox ht hn hW hH).filter (fun β => q∣prin β)
  have he : U.image (fun η => a*η)=V := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      refine ⟨(mem_quotientBox ht hn hW hH hAr hAs).mp hη,⟨prin η,?_⟩⟩
      exact (Ideal.span_singleton_mul_span_singleton a η).symm.trans (congrArg (·*prin η) ha)
    · rintro ⟨hβ,hd⟩
      have hmem : β ∈ prin a := by
        rw [ha']
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      exact ⟨η,(mem_quotientBox ht hn hW hH hAr hAs).mpr hβ,rfl⟩
  have hcard := rectangle_pack (L:=0) (V:=0) ht hn (div_pos hW hAr).le (div_pos hH hAs) U (by
    intro η hη
    simp only [U,quotientBox,dite_eq_left hAr,dite_eq_left hAs,mem_strictBox] at hη
    simpa using ⟨hη.1.le,hη.2.1.le,hη.2.2.1.le,hη.2.2.2.le⟩)
  have hU : (U.card:ℝ) ≤ W*H/normI q+1 := by
    have h' : (U.card:ℝ)≤(⌊W/σ r a*(H/σ s a)⌋₊:ℝ)+1 := by exact_mod_cast hcard
    refine h'.trans ?_
    rw [←ha',←quotientBox_area ht hn hAr hAs]
    exact add_le_add_left (Nat.floor_le (show 0≤W/σ r a*(H/σ s a) by positivity)) _
  change (V.card:ℝ)≤W*H/normI q+1
  rw [←he,Finset.card_image_of_injective _ (fun _ _ hh=>mul_left_cancel₀ ha0 hh)]
  exact hU

theorem not_squarefree_has_square {q : Id} (hq : q≠⊥) (h : ¬(normalizedFactors q).Nodup) :
    ∃ p : Id,Prime p ∧ p^2∣q := by
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have hm : p∈normalizedFactors q := Multiset.count_pos.mp (by omega)
  have hP := prime_of_normalized_factor p hm
  exact ⟨p,hP,(power_dvd_iff_count hq hP 2).mpr (by omega)⟩



theorem direct_squareful_box_bound {r s W H z : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hx : 1≤W*H) (hz : 0<z) :
    (((strictBox ht hn hW hH).filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
        ∀ p : Id,Prime p → p∣prin β → z≤normI p)).card:ℝ) ≤
      30*(W*H)/Real.sqrt z+3*Real.sqrt (W*H)+1 := by
  let x := W*H
  let B := strictBox ht hn hW hH
  let P := (bounded (Real.sqrt x)).filter (fun p => Prime p ∧ z≤normI p)
  let R (p : Id) := B.filter (fun β => p^2∣prin β)
  let S := B.filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
        ∀ p : Id,Prime p → p∣prin β → z≤normI p)
  have hsub : S ⊆ P.biUnion R := by
    intro β hβ
    obtain ⟨hb,hnod,hR⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hrβ,hWr,hsβ,hHr⟩ := (mem_strictBox ht hn hW hH).mp hb
    have hb0 : β≠0 := by rintro rfl; simp [σ] at hrβ
    have hq := prin_ne hb0
    obtain ⟨p,hp,hd⟩ := not_squarefree_has_square hq hnod
    have hpn := hR p hp ((dvd_pow_self _ (by norm_num : (2:ℕ)≠0)).trans hd)
    have hN := normI_le_of_dvd hq hd
    have hN' : normI (prin β)≤x := by
      rw [norm_prin ht hn hrβ.le hsβ.le]
      exact mul_le_mul hWr.le hHr.le hsβ.le hW.le
    rw [pow_two,normI_mul,←pow_two] at hN
    have hP : normI p≤Real.sqrt x := by
      have hp0 : 0≤normI p := Nat.cast_nonneg _
      rw [Real.le_sqrt hp0 (zero_le_one.trans hx)]
      exact hN.trans hN'
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨(mem_bounded (Real.sqrt_nonneg x)).mpr ⟨hp.ne_zero,hP⟩,hp,hpn⟩,
        Finset.mem_filter.mpr ⟨hb,hd⟩⟩
  have hP (p : Id) (hp : p∈P) : p≠⊥ ∧ normI p≤Real.sqrt x :=
    (mem_bounded (Real.sqrt_nonneg x)).mp (Finset.mem_filter.mp hp).1
  have hC : (S.card:ℝ)≤∑ p∈P,((R p).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hR (p : Id) (hp : p∈P) : ((R p).card:ℝ)≤x/(normI p)^2+1 := by
    have h := divisible_strictBox_count ht hn hr hW hH (pow_ne_zero 2 (hP p hp).1)
    rw [pow_two,normI_mul] at h
    simpa only [R,B,x,pow_two] using h
  have hpCard : (P.card:ℝ)≤3*Real.sqrt x+1 :=
    card_real ht hn hr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)) P hP
  have hMass : (∑ p∈P,1/(normI p)^2)≤30/Real.sqrt z := by
    have hSum := HinzIdealConvergence.sum_le_thirty ht hn hr
      (by simpa using Real.sqrt_le_sqrt hx) P hP
    have hrow (p : Id) (hp : p∈P) : 1/(normI p)^2 ≤
        (Real.sqrt z)⁻¹*HinzIdealConvergence.v p := by
      let n := normI p
      have hn₀ : 0<n := zero_lt_one.trans_le (normI_ge_one (hP p hp).1)
      have hh : Real.sqrt z≤Real.sqrt n := Real.sqrt_le_sqrt (Finset.mem_filter.mp hp).2.2
      have hSn := Real.sqrt_pos.mpr hn₀
      have hSz := Real.sqrt_pos.mpr hz
      unfold HinzIdealConvergence.v HinzTotientCharge.w
      change 1/n^2≤(Real.sqrt z)⁻¹*((Real.sqrt n)⁻¹/n)
      field_simp [hn₀.ne',hSn.ne',hSz.ne']
      calc
        _ ≤ Real.sqrt n*Real.sqrt n := by gcongr
        _ = _ := by nlinarith only [Real.sq_sqrt hn₀.le]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring)
  change (S.card:ℝ)≤30*x/Real.sqrt z+3*Real.sqrt x+1
  refine hC.trans ((Finset.sum_le_sum hR).trans ?_)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.mul_sum]
  simp only [one_div] at hMass
  have hh := mul_le_mul_of_nonneg_left hMass (zero_le_one.trans hx)
  linarith only [hh,hpCard,show x*(30/Real.sqrt z)=30*x*(Real.sqrt z)⁻¹ by ring]

open HinzPrimePsiBridge HinzPrincipalMangoldt HinzPrimeNormArithmetic
open HinzIdealMertens

noncomputable def primeNormShell (z : ℝ) : Finset Id :=
  (bounded z).filter (fun p=>Prime p ∧ normI p=z)

theorem primeNormShell_card {z : ℝ} (hz : 1<z) : (primeNormShell z).card≤2 := by
  classical
  by_cases hE : (primeNormShell z).Nonempty
  · obtain ⟨p,hp⟩ := hE
    have hN := (Finset.mem_filter.mp hp).2.2
    let n := idealNatNorm p
    have hn : (n:ℝ)=z := hN
    have hn₀ : 0<Real.log n := Real.log_pos (hn ▸ hz)
    let T := (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n)
    have hsub : primeNormShell z ⊆ T := by
      intro q hq
      obtain ⟨hb,hqP,hNq⟩ := Finset.mem_filter.mp hq
      apply Finset.mem_filter.mpr
      refine ⟨hn.symm ▸ hb,?_⟩
      have hQ : (idealNatNorm q:ℝ)=(n:ℝ) := hNq.trans hn.symm
      exact_mod_cast hQ
    have hLambda (q : Id) (hq : q∈primeNormShell z) : lambdaI q=Real.log n := by
      obtain ⟨_,hqP,hQ⟩ := Finset.mem_filter.mp hq
      have hh := lambdaI_power q hqP 0
      rw [Nat.zero_add,pow_one,hQ,←hn] at hh
      exact hh
    have hh : (∑ q∈primeNormShell z,lambdaI q)≤mangoldtCoeff n := by
      rw [mangoldtCoeff_normFiber n]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro q _ _
        unfold lambdaI
        split_ifs with hh
        · exact Real.log_nonneg (normI_ge_one hh.choose_spec.1.ne_zero)
        · exact le_rfl)
    have hh' : ((primeNormShell z).card:ℝ)*Real.log n≤2*Real.log n := by
      calc
        _ = ∑ q∈primeNormShell z,lambdaI q := by
          rw [Finset.sum_congr rfl hLambda]
          simp
        _ ≤ _ := hh.trans ((mangoldtCoeff_le_two_vonMangoldt n).trans
          (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (by norm_num)))
    exact_mod_cast (le_of_mul_le_mul_right hh' hn₀)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

theorem boundary_norm_box_bound {r s W H z : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hz : 1<z) :
    (((strictBox ht hn hW hH).filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)).card:ℝ)≤
      2*(W*H/z+1) := by
  let P := primeNormShell z
  let S := strictBox ht hn hW hH
  let B := S.filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)
  let R (p : Id) := S.filter (fun β=>p∣prin β)
  have hsub : B ⊆ P.biUnion R := by
    intro β hβ
    obtain ⟨hs,p,hp,hN,hd⟩ := Finset.mem_filter.mp hβ
    have hg : p∈P := Finset.mem_filter.mpr ⟨(mem_bounded (zero_lt_one.trans hz).le).mpr
      ⟨hp.ne_zero,hN.le⟩,hp,hN⟩
    exact Finset.mem_biUnion.mpr ⟨p,hg,Finset.mem_filter.mpr ⟨hs,hd⟩⟩
  have hC : (B.card:ℝ)≤∑ p∈P,((R p).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hR (p : Id) (hp : p∈P) : ((R p).card:ℝ)≤W*H/z+1 := by
    obtain ⟨_,hpP,hN⟩ := Finset.mem_filter.mp hp
    rw [←hN]
    exact divisible_strictBox_count ht hn hr hW hH hpP.ne_zero
  refine hC.trans ((Finset.sum_le_sum hR).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primeNormShell_card hz) (by positivity)

end RootTwoDot.HinzDirectSquareTail

end

section
namespace RootTwoDot.HinzDirectChenExactWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def smallRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Id :=
  (lemma2PaperPrimes ξ x).filter (fun p => p∣q)

noncomputable def tripleRow (ξ : GZ) (x : ℝ) (q : Id) : Finset Pair :=
  (paperPairs ξ x).filter (fun m => ¬m.1∣prin ξ ∧ ¬m.2∣prin ξ ∧ ∃ p : Id, Prime p ∧ q=pairIdeal m*p)

noncomputable def pointWeight (ξ : GZ) (x : ℝ) (q : Id) : ℝ :=
  1-((smallRow ξ x q).card:ℝ)/2-((tripleRow ξ x q).card:ℝ)/2

theorem pointWeight_le_indicator {ξ : GZ} {x : ℝ} (hx : 1<x) {q : Id} (hq : q≠⊥)
    (hbudget : normI q<x) (hsf : (normalizedFactors q).Nodup)
    (hrough : ∀ p : Id, Prime p → p∣q → lemma2PaperZ x<normI p)
    (hcop : ∀ p : Id, Prime p → p∣q → normI p<Real.sqrt x → ¬p∣prin ξ) :
    pointWeight ξ x q ≤ if (normalizedFactors q).card ≤ 2 then 1 else 0 := by
  have h1 : 0≤((smallRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  have h2 : 0≤((tripleRow ξ x q).card:ℝ) := Nat.cast_nonneg _
  by_cases hcard : (normalizedFactors q).card≤2
  · rw [ite_eq_left hcard,pointWeight]; linarith
  rw [ite_eq_right hcard,pointWeight]
  let U := x^(1/3:ℝ)
  have hU : 1≤U := Real.one_le_rpow hx.le (by norm_num)
  have hUx : U^3=x := by
    rw [show U^3=U^(3:ℝ) by norm_num]
    unfold U
    rw [←Real.rpow_mul (zero_le_one.trans hx.le)]
    norm_num
  have hUS : U≤Real.sqrt x := by
    unfold U
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hsmall {p : Id} (hp : Prime p) (hd : p∣q) (hN : normI p<U) :
      p∈smallRow ξ x q := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨
      (mem_bounded (zero_le_one.trans hU)).mpr ⟨hp.ne_zero,hN.le⟩,
      hp,hrough p hp hd,hN,hcop p hp hd (hN.trans_le hUS)⟩,hd⟩
  rcases actual_ideal_correction hq hsf hU hUx hbudget hrough (lt_of_not_ge hcard) with
    ⟨p,t,hp,ht,hne,hdp,hdt,_,_,hpN,htN⟩ | ⟨p,t,u,hp,ht,hu,hQ,hpz,hpN,htN,_,hb⟩
  · have hh : 2≤(smallRow ξ x q).card := by
      apply Finset.one_lt_card.mpr
      exact ⟨p,hsmall hp hdp hpN,t,hsmall ht hdt htN,hne⟩
    have hh' : (2:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hh
    linarith
  · have hpQ : p∣q := ⟨t*u,by simpa [mul_assoc] using hQ⟩
    have hpC := hcop p hp hpQ (hpN.trans_le hUS)
    have hS : normI t<Real.sqrt (x/normI p) :=
      (Real.lt_sqrt (zero_le_one.trans (normI_ge_one ht.ne_zero))).mpr hb
    have hsqrt : Real.sqrt (x/normI p)≤Real.sqrt x := by
      exact Real.sqrt_le_sqrt (div_le_self (zero_le_one.trans hx.le) (normI_ge_one hp.ne_zero))
    have htQ : t∣q := ⟨p*u,by rw [hQ]; ring⟩
    have htC := hcop t ht htQ (hS.trans_le hsqrt)
    have hm : (p,t)∈paperPairs ξ x := (mem_paperPairs hx).mpr ⟨hp,ht,hpz.le,hpN,htN,hS⟩
    have hh : 1≤(tripleRow ξ x q).card := Finset.card_pos.mpr
      ⟨(p,t),Finset.mem_filter.mpr ⟨hm,hpC,htC,u,hu,hQ⟩⟩
    by_cases hs : 1≤(smallRow ξ x q).card
    · have hh' : (1:ℝ)≤(tripleRow ξ x q).card := by exact_mod_cast hh
      have hs' : (1:ℝ)≤(smallRow ξ x q).card := by exact_mod_cast hs
      linarith
    · exact False.elim (hs (Finset.card_pos.mpr ⟨p,hsmall hp hpQ hpN⟩))

theorem avoiding_xi_of_large_omega {ξ β : GZ} {U : ℝ}
    (hω : Prime (prin (ξ-β))) (hU : U≤normI (prin (ξ-β)))
    {p : Id} (hp : Prime p) (hb : p∣prin β) (hN : normI p<U) : ¬p∣prin ξ := by
  intro hξ
  have hb' : β∈p := (Ideal.dvd_iff_le.mp hb) (Ideal.subset_span (Set.mem_singleton β))
  have hξ' : ξ∈p := (Ideal.dvd_iff_le.mp hξ) (Ideal.subset_span (Set.mem_singleton ξ))
  have hd : p∣prin (ξ-β) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by simpa using p.sub_mem hξ' hb'))
  have hr := ((hp.dvd_prime_iff_associated hω).mp hd).dvd_dvd.2
  exact (not_lt_of_ge (hU.trans (normI_le_of_dvd hp.ne_zero hr))) hN




theorem direct_weight_sum_box {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (B : Finset GZ) (hB : B ⊆ strictBox ht hn hr hs)
    (hx : 1<σ r ξ*σ s ξ)
    (hω : ∀ β∈B, Prime (prin (ξ-β)) ∧
      Real.sqrt (σ r ξ*σ s ξ)≤normI (prin (ξ-β)))
    (hrgh : ∀ β∈B, ∀ p : Id, Prime p → p∣prin β → lemma2PaperZ (σ r ξ*σ s ξ)<normI p)
    (hsf : ∀ β∈B, (normalizedFactors (prin β)).Nodup) :
    (B.card:ℝ) - (∑ β∈B,((smallRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2
      - (∑ β∈B,((tripleRow ξ (σ r ξ*σ s ξ) (prin β)).card:ℝ))/2 ≤
      ((B.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ) := by
  let x := σ r ξ*σ s ξ
  have hpt (β : GZ) (hβ : β∈B) : pointWeight ξ x (prin β) ≤
      if (normalizedFactors (prin β)).card≤2 then 1 else 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp (hB hβ)
    have hne : β≠0 := by rintro rfl; simp [σ] at h1
    have hN : normI (prin β)<x := by
      rw [norm_prin ht hn h1.le h3.le]
      exact (mul_lt_mul_of_pos_right h2 h3).trans_le (mul_le_mul_of_nonneg_left h4.le hr.le)
    exact pointWeight_le_indicator hx (prin_ne hne) hN (hsf β hβ) (hrgh β hβ)
      (fun p hp hd hN => avoiding_xi_of_large_omega (hω β hβ).1 (hω β hβ).2 hp hd hN)
  have hsum := Finset.sum_le_sum hpt
  simp only [pointWeight,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  rw [← Finset.sum_div,← Finset.sum_div] at hsum
  rw [← Finset.sum_filter] at hsum
  simpa [x] using hsum

end RootTwoDot.HinzDirectChenExactWeight

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenModulus (GMod)
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ



theorem exists_quotient_balanced_generator {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (I : Id) (hI : I ≠ ⊥) :
    ∃ a : GZ, prin a = I ∧ 0<σ r a ∧ 0<σ s a ∧
      W/σ r a*(H/σ s a) = W*H/normI I ∧
      W/σ r a + H/σ s a ≤ 4*Real.sqrt (W*H/normI I) := by
  obtain ⟨d,hd⟩ := (inferInstance : I.IsPrincipal).principal
  change I = Ideal.span ({d}:Set GZ) at hd
  have hd0 : d ≠ 0 := by
    intro h
    exact hI (hd.trans (Ideal.span_singleton_eq_bot.mpr h))
  obtain ⟨a,ha,hAr,hAs,harea,hR,hS⟩ :=
    balanced_modulus_associate htr hnm hr1 hW hH hd0
  have he : normI I = (Nat.card (GMod d) : ℝ) := by rw [hd]; rfl
  rw [←he] at harea hR hS
  have hsum := balanced_sum_three_le htr hnm hr1 (div_pos hW hAr) (div_pos hH hAs) harea hR hS
  exact ⟨a,ha.trans hd.symm,hAr,hAs,harea,hsum.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩



theorem switched_sum_reindex_quotient_balanced {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    ∃ a : Pair → GZ,
      (∀ m ∈ paperPairs ξ x, prin (a m) = pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m) ∧
        σ r ξ/σ r (a m)*(σ s ξ/σ s (a m)) = x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m) + σ s ξ/σ s (a m) ≤ 4*Real.sqrt (x/normI (pairIdeal m))) ∧
      (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) =
        ∑ m ∈ paperPairs ξ x, ∑ η ∈ switchedQuotientBox htr hnm ξ hr hs z (a m),
          lambdaI (prin η) / Real.log (x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  have H (m : Pair) (hm : m ∈ paperPairs ξ x) :=
    exists_quotient_balanced_generator htr hnm hr1 hr hs (pairIdeal m) (pair_norm_lt hx hm).1
  let a (m : Pair) := if hm : m ∈ paperPairs ξ x then (H m hm).choose else 0
  have ha (m : Pair) (hm : m ∈ paperPairs ξ x) :
      prin (a m) = pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m) ∧
        σ r ξ/σ r (a m)*(σ s ξ/σ s (a m)) = x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m) + σ s ξ/σ s (a m) ≤ 4*Real.sqrt (x/normI (pairIdeal m)) := by
    dsimp only [a]
    rw [dite_eq_left hm]
    exact (H m hm).choose_spec
  refine ⟨a,ha,switched_sum_reindex htr hnm ξ hr hs z hx a ?_⟩
  intro m hm
  exact ⟨(ha m hm).1,(ha m hm).2.1,(ha m hm).2.2.1⟩

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ




noncomputable def primeTripleRowsAbove {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (fun β =>
    Prime (prin (ξ-β)) ∧ z < normI (prin (ξ-β)) ∧ pairIdeal m ∣ prin β ∧
    Prime (quotI (prin β) (pairIdeal m)))



noncomputable def smallThirdRows {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (x z δ : ℝ) (m : Pair) : Finset GZ :=
  (primeTripleRowsAbove htr hnm ξ hr hs z m).filter (fun β =>
    normI (quotI (prin β) (pairIdeal m)) ≤ (x/normI (pairIdeal m))^(1-δ))

theorem primeTripleRowsAbove_partition {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z δ : ℝ) (m : Pair) :
    (smallThirdRows htr hnm ξ hr hs x z δ m).card +
    (retainedRows htr hnm ξ hr hs x z δ m).card =
    (primeTripleRowsAbove htr hnm ξ hr hs z m).card := by
  have h : (primeTripleRowsAbove htr hnm ξ hr hs z m).filter
      (fun β => ¬ normI (quotI (prin β) (pairIdeal m)) ≤ (x/normI (pairIdeal m))^(1-δ)) =
      retainedRows htr hnm ξ hr hs x z δ m := by
    ext β
    simp only [primeTripleRowsAbove,retainedRows,Finset.mem_filter,not_le,and_assoc]
  unfold smallThirdRows
  rw [←h]
  exact Finset.card_filter_add_card_filter_not _

theorem pair_norm_lt_two_thirds {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : normI (pairIdeal m) < x^(2/3:ℝ) := by
  obtain ⟨hp,hq,_,hP,_,hQ⟩ := (mem_paperPairs hx).mp hm
  have hp₀ : 0 < normI m.1 := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  have hq₀ : 0 < normI m.2 := zero_lt_one.trans_le (normI_ge_one hq.ne_zero)
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hq₂ := pow_lt_pow_left₀ hQ hq₀.le (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (div_nonneg hx₀.le hp₀.le)] at hq₂
  have hQ' := (lt_div_iff₀ hp₀).mp hq₂
  have hQ'' := mul_lt_mul_of_pos_right hQ' hp₀
  have hR : (x^(2/3:ℝ))^2 = x*x^(1/3:ℝ) := by
    calc
      _ = x^((2/3:ℝ)*2) := by rw [Real.rpow_mul hx₀.le,←Real.rpow_natCast]; norm_num
      _ = x^((1:ℝ)+1/3) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hx₀,Real.rpow_one]
  have hh := mul_lt_mul_of_pos_left hP hx₀
  by_contra! hbad
  have hbad₂ := pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) hbad 2
  rw [pairIdeal,normI_mul,hR,mul_pow] at hbad₂
  nlinarith only [hQ'', hh, hbad₂]

private theorem pair_third_ratio_gt {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : x^(1/3:ℝ) < x/normI (pairIdeal m) := by
  have hx₀ := zero_lt_one.trans hx
  have hN := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
  apply (lt_div_iff₀ hN).mpr
  calc
    _ < x^(1/3:ℝ)*x^(2/3:ℝ) :=
      mul_lt_mul_of_pos_left (pair_norm_lt_two_thirds hx hm) (Real.rpow_pos_of_pos hx₀ _)
    _ = _ := by rw [←Real.rpow_add hx₀,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]

private theorem tinyRow_ui {ξ : GZ} {x δ : ℝ} (hx : 1 < x) (hδ : δ ≤ 1) {m : Pair}
    (hm : m ∈ paperPairs ξ x) : 1 ≤ (x/normI (pairIdeal m))^(1-δ) := by
  apply Real.one_le_rpow _ (by linarith)
  exact (Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 1/3)).trans (pair_third_ratio_gt hx hm).le



theorem smallThirdRows_card {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ : δ≤1)
    (hx : 1<σ r ξ*σ s ξ) (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    (m : Pair) (hm : m ∈ paperPairs ξ (σ r ξ*σ s ξ)) :
    let x := σ r ξ*σ s ξ
    ((smallThirdRows htr hnm ξ hr hs x z δ m).card : ℝ) ≤
      2*(K:ℝ)*(x/normI (pairIdeal m))^(1-δ) := by
  let x := σ r ξ*σ s ξ
  let U := (x/normI (pairIdeal m))^(1-δ)
  let B := smallThirdRows htr hnm ξ hr hs x z δ m
  have hi := (pair_norm_lt hx hm).1
  obtain ⟨a,ha,hAr,hAs,harea,_⟩ := exists_quotient_balanced_generator htr hnm hr1 hr hs (pairIdeal m) hi
  let E := (quotientBox htr hnm hr hs a).filter (fun η => a*η ∈ B)
  have ha₀ : a ≠ 0 := fun hz => hi (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr hz))
  have himg : E.image (fun η => a*η) = B := by
    ext β
    rw [Finset.mem_image]
    constructor
    · rintro ⟨η,hη,rfl⟩
      exact (Finset.mem_filter.mp hη).2
    · intro hβ
      have hdd : pairIdeal m ∣ prin β := (Finset.mem_filter.mp
        (Finset.mem_filter.mp hβ).1).2.2.2.1
      have hmem : β ∈ prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hmem
      have hb : a*η ∈ strictBox htr hnm hr hs :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).1
      exact ⟨η,Finset.mem_filter.mpr
        ⟨(mem_quotientBox htr hnm hr hs hAr hAs).mpr hb,hβ⟩,rfl⟩
  have hBC : E.card = B.card := by
    rw [←himg,Finset.card_image_of_injOn (fun η _ γ _ hg => mul_left_cancel₀ ha₀ hg)]
  have hU : 1 ≤ U := tinyRow_ui hx hδ hm
  have hN := normI_ge_one hi
  have hareaK : σ r ξ/σ r a*(σ s ξ/σ s a) < (2:ℝ)^K := by
    rw [harea]
    have hle := div_le_self (zero_le_one.trans hx.le) hN
    exact hle.trans_lt hK
  have hEc := small_norm_box_count htr hnm (div_pos hr hAr) (div_pos hs hAs)
    (zero_lt_one.trans_le hU) K hareaK E (by
      intro η hη
      obtain ⟨hQ,hηB⟩ := Finset.mem_filter.mp hη
      rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs] at hQ
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm _ _).mp hQ
      refine ⟨h1,h2.le,h3,h4.le,?_⟩
      have hprod : prin (a*η) = pairIdeal m * prin η := by
        change Ideal.span ({a*η}:Set GZ) = _
        rw [←Ideal.span_singleton_mul_span_singleton,←ha]
        rfl
      have hd : pairIdeal m ∣ prin (a*η) := ⟨_,hprod⟩
      have he : quotI (prin (a*η)) (pairIdeal m) = prin η :=
        mul_left_cancel₀ hi ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans hprod)
      have hNu := (Finset.mem_filter.mp hηB).2
      rw [he,norm_prin htr hnm h1.le h3.le] at hNu
      exact hNu)
  have hc' : (B.card:ℝ) ≤ (K:ℝ)*((⌊U⌋₊:ℝ)+1) := by
    rw [←hBC]
    exact_mod_cast hEc
  change (B.card:ℝ) ≤ _
  refine hc'.trans ?_
  have hfloor := Nat.floor_le (zero_le_one.trans hU)
  nlinarith only [mul_le_mul_of_nonneg_left (show (⌊U⌋₊:ℝ)+1 ≤ 2*U by linarith) (Nat.cast_nonneg K)]

private theorem third_ratio_decay {ξ : GZ} {x δ : ℝ} (hx : 1<x) (hδ : 0 ≤ δ)
    {m : Pair} (hm : m ∈ paperPairs ξ x) :
    (x/normI (pairIdeal m))^(1-δ) ≤
      x^(1-δ/3)*((normI m.1)⁻¹*(normI m.2)⁻¹) := by
  have hx₀ := zero_lt_one.trans hx
  have hX : 0 < x^(1/3:ℝ) := Real.rpow_pos_of_pos hx₀ _
  have hy := hX.trans (pair_third_ratio_gt hx hm)
  calc
    _ = (x/normI (pairIdeal m))*(x/normI (pairIdeal m))^(-δ) := by
      rw [sub_eq_add_neg,Real.rpow_add hy,Real.rpow_one]
    _ ≤ (x/normI (pairIdeal m))*(x^(1/3:ℝ))^(-δ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX
        (pair_third_ratio_gt hx hm).le (neg_nonpos.mpr hδ)) hy.le
    _ = _ := by
      rw [show 1-δ/3 = 1+(1/3)*(-δ) by ring, Real.rpow_add hx₀, Real.rpow_one,
        ←Real.rpow_mul hx₀.le, pairIdeal,normI_mul,div_eq_mul_inv,mul_inv]
      ring



theorem smallThirdRows_total {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ₀ : 0≤δ) (hδ₁ : δ≤1)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperPairs ξ x, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)) ≤
      128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by
  let x := σ r ξ*σ s ξ
  let H := (3+1/Real.log 2)*(1+Real.log x)
  let B := bounded x
  let f (m : Pair) : ℝ := (normI m.1)⁻¹*(normI m.2)⁻¹
  have hx₀ := zero_lt_one.trans hx
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx.le
  have hH : 0≤H := by dsimp [H]; positivity
  have hB (a : Id) (ha : a ∈ B) : a≠⊥ ∧ normI a≤x := (mem_bounded hx₀.le).mp ha
  have hnon (a : Id) (ha : a ∈ B) : 0 ≤ (normI a)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB a ha).1))
  have hsH : (∑ a ∈ B,(normI a)⁻¹) ≤ 8*H := by
    have hs' := harmonic_ideal htr hnm hr1 hx.le B hB
    dsimp [H]
    linarith only [hs']
  have hprod :
      (∑ m ∈ paperPairs ξ x,f m) ≤ (8*H)^2 := by
    calc
      _ ≤ ∑ m ∈ B.product B,f m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro m hm _
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
        exact mul_nonneg (hnon _ h1) (hnon _ h2)
      _ = (∑ a ∈ B,(normI a)⁻¹)^2 := by
        have hp := Finset.sum_product B B f
        change (∑ m ∈ B.product B, f m) = _ at hp
        rw [hp,pow_two,Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact (Finset.mul_sum B (fun b => (normI b)⁻¹) (normI a)⁻¹).symm
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg hnon) hsH 2
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx.le
  have hk : (K:ℝ) ≤ H := by
    change (K:ℝ)+1 ≤ H at hK'
    linarith
  let S := paperPairs ξ x
  change (∑ m ∈ S, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)) ≤ _
  have hX := Real.rpow_nonneg hx₀.le (1-δ/3)
  calc
    _ ≤ ∑ m ∈ S, (2*(K:ℝ)*x^(1-δ/3))*f m := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      apply (smallThirdRows_card htr hnm hr1 ξ hr hs z δ hδ₁ hx K hK m hm).trans
      have hdecay := mul_le_mul_of_nonneg_left (third_ratio_decay hx hδ₀ hm)
        (show 0≤2*(K:ℝ) by positivity)
      simpa only [f,mul_assoc] using hdecay
    _ = (2*(K:ℝ)*x^(1-δ/3))*(∑ m ∈ S,f m) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*(K:ℝ)*x^(1-δ/3))*(8*H)^2 :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (2*H*x^(1-δ/3))*(8*H)^2 := by gcongr
    _ = _ := by dsimp only [H]; ring





noncomputable def paperThirdSlack (x : ℝ) : ℝ := (Real.sqrt (Real.log x))⁻¹

theorem paper_third_absorb_logs :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x →
      0 ≤ paperThirdSlack x ∧ paperThirdSlack x ≤ 1/2 ∧
      128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-paperThirdSlack x/3) ≤
        x^(1-paperThirdSlack x/4) := by
  let C : ℝ := 128*(3+1/Real.log 2)^3
  let b : ℝ := 12^7 * (Nat.factorial 7 : ℝ)
  let T : ℝ := max 2 (8*C*b)
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : (2:ℝ) ≤ T := le_max_left _ _
  let X : ℝ := Real.exp (T^2)
  have hX : 1 < X := by
    apply Real.one_lt_exp_iff.mpr
    exact pow_pos (by linarith) _
  refine ⟨X,hX,?_⟩
  intro x hx
  have hx₀ : 0 < x := (zero_lt_one.trans hX).trans_le hx
  have hlog : T^2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (T^2)) hx
    rwa [Real.log_exp] at h
  let t : ℝ := Real.sqrt (Real.log x)
  have hlog₀ : 0 ≤ Real.log x := (sq_nonneg _).trans hlog
  have htsq : t^2 = Real.log x := Real.sq_sqrt hlog₀
  have hTt : T ≤ t := by
    apply (pow_le_pow_iff_left₀ (show 0≤T by linarith) (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
    rwa [htsq]
  have ht : 2 ≤ t := hT.trans hTt
  have ht₀ : 0 < t := by linarith
  let δ := paperThirdSlack x
  have hδ : δ=t⁻¹ := rfl
  change 0≤δ ∧ δ≤1/2 ∧ _
  refine ⟨by rw [hδ]; positivity,?_,?_⟩
  · rw [hδ,←one_div,div_le_div_iff₀ ht₀ (by norm_num)]
    norm_num
    linarith
  change C*(1+Real.log x)^3*x^(1-δ/3) ≤ x^(1-δ/4)
  have he : C*(1+Real.log x)^3 ≤ Real.exp (t/12) := by
    have ht2 : 1 ≤ t^2 := by nlinarith only [sq_nonneg (t-2),ht]
    have hfac : 0 < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
    have hf := mul_le_mul_of_nonneg_right ((le_max_right 2 (8*C*b)).trans hTt)
      (pow_nonneg ht₀.le 6)
    calc
      _ ≤ C*(2*t^2)^3 := by
        rw [←htsq]
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_left₀ (by positivity) (by linarith only [ht2]) 3
      _ = 8*C*t^6 := by ring
      _ ≤ (t/12)^7/(Nat.factorial 7 : ℝ) := by
        rw [div_pow]
        apply (le_div_iff₀ hfac).mpr
        apply (le_div_iff₀ (by norm_num : 0 < (12:ℝ)^7)).mpr
        calc
          _ = (8*C*b)*t^6 := by dsimp only [b]; ring
          _ ≤ t*t^6 := hf
          _ = t^7 := by ring
      _ ≤ _ := Real.pow_div_factorial_le_exp (t/12) (by positivity) 7
  have htphase : δ/12*Real.log x = t/12 := by
    rw [hδ,←htsq]
    field_simp
  calc
    _ ≤ Real.exp (t/12) * x^(1-δ/3) :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx₀.le _)
    _ = _ := by
      rw [Real.rpow_def_of_pos hx₀,Real.rpow_def_of_pos hx₀,←Real.exp_add]
      congr 1
      linear_combination -htphase





theorem primeTripleRowsAbove_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
      (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
        128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by
  let x := σ r ξ*σ s ξ
  let B := ∑ m ∈ paperPairs ξ x, ((smallThirdRows htr hnm ξ hr hs x z δ m).card:ℝ)
  let R := ∑ m ∈ paperPairs ξ x, ((retainedRows htr hnm ξ hr hs x z δ m).card:ℝ)
  let M := ∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β
  have hsplit : B+R = ∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ) := by
    dsimp only [B,R]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact_mod_cast primeTripleRowsAbove_partition htr hnm ξ hr hs x z δ m
  have hB : B ≤ 128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) :=
    smallThirdRows_total htr hnm hr1 ξ hr hs z δ hδ₀ (by linarith) hx
  have hR₀ : 0≤R := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hdom : (1-δ)*R ≤ M := retainedRows_le_switched htr hnm ξ hr hs z δ hx
  have hcoef : 1≤(1+2*δ)*(1-δ) := by
    nlinarith only [mul_nonneg hδ₀ (show 0≤1-2*δ by linarith)]
  have hR : R≤(1+2*δ)*M := calc
    _ = 1*R := (one_mul _).symm
    _ ≤ ((1+2*δ)*(1-δ))*R := mul_le_mul_of_nonneg_right hcoef hR₀
    _ = (1+2*δ)*((1-δ)*R) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hdom (by positivity)
  change _ ≤ (1+2*δ)*M + _
  rw [←hsplit]
  linarith only [hB,hR]



theorem paper_small_third_eventual {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperPairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,habs⟩ := paper_third_absorb_logs
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  obtain ⟨hδ₀,hδ₁,hA⟩ := habs _ hx
  exact (primeTripleRowsAbove_bound htr hnm hr1 ξ hr hs z _ hδ₀ hδ₁ (hX.trans_le hx)).trans
    (add_le_add_right hA _)




noncomputable def orderedPrimeTripleRowsAbove {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (primeTripleRowsAbove htr hnm ξ hr hs z m).filter (fun β =>
    normI m.2 ≤ normI (quotI (prin β) (pairIdeal m)))

theorem paper_ordered_small_third_eventual {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperPairs ξ x, ((orderedPrimeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_small_third_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  apply LE.le.trans _ (hbound ξ hr hs z hx)
  refine Finset.sum_le_sum (fun m _ => ?_)
  exact_mod_cast Finset.card_filter_le _ _






noncomputable def paperSigmaOnePairs (ξ : GZ) (x : ℝ) : Finset Pair :=
  (paperPairs ξ x).filter (fun m => ¬ m.1 ∣ prin ξ ∧ ¬ m.2 ∣ prin ξ)

theorem paper_sigma_one_above_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperSigmaOnePairs ξ x, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_small_third_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs z hx
  apply LE.le.trans _ (hbound ξ hr hs z hx)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

end RootTwoDot.HinzSwitch

end
