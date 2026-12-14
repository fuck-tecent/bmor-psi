import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part030
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part029
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part026

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen.Part031
(614d6d9b1, Apache-2.0).

The diagonal identity for safe targets gives the switched upper bound.
The combinatorial estimates do not require safety. -/

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem quotientIdeal_unique {d k a : Id} (hk : k≠⊥) (he : d=k*a) : quotI d k = a := by
  have h : k ∣ d := ⟨a,he⟩
  exact mul_left_cancel₀ hk ((quotI_spec (Ideal.dvd_iff_le.mp h)).symm.trans he)

private theorem coprime_sq_product {k a : Id} (hk0 : k≠⊥) (ha0 : a≠⊥) (h : sf (k*a)) :
    sf k ∧ sf a ∧ IsCoprime k a := by
  have hN := (Multiset.nodup_add.mp (by simpa only [sf,normalizedFactors_mul hk0 ha0] using h :
    (normalizedFactors k + normalizedFactors a).Nodup))
  refine ⟨hN.1,hN.2.1,?_⟩
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.sup_eq_prod_inf_factors hk0 ha0,
    Multiset.inter_eq_zero_iff_disjoint.mpr hN.2.2,Multiset.prod_zero,Ideal.one_eq_top]

theorem sf_divisor_of_sf {d a : Id} (hd0 : d≠⊥) (hds : sf d) (ha : a ∣ d) : a≠⊥ ∧ sf a := by
  have ha0 : a≠⊥ := by rintro rfl; exact hd0 (zero_dvd_iff.mp ha)
  exact ⟨ha0,Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors ha0 hd0).mp ha) hds⟩

private theorem muI_sq_of_sf {d : Id} (hd : sf d) : (muI d)^2=1 := by
  have h : |muI d| = 1 := by simp [muI,show (normalizedFactors d).Nodup from hd,abs_pow]
  rw [←sq_abs,h,one_pow]

private theorem muG_split {k a : Id} (hk : k≠⊥) (ha : a≠⊥) (h : sf (k*a)) :
    (muI (k*a) * sieveG (k*a)) * muI a = (muI k * sieveG k) * sieveG a := by
  obtain ⟨hks,has,hc⟩ := coprime_sq_product hk ha h
  have hμ : muI (k*a) = muI k * muI a := by
    have hn : (normalizedFactors k + normalizedFactors a).Nodup := by
      simpa only [sf,normalizedFactors_mul hk ha] using h
    simp only [muI,show (normalizedFactors k).Nodup from hks,
      show (normalizedFactors a).Nodup from has,ite_true,normalizedFactors_mul hk ha,hn,
      Multiset.card_add,pow_add]
  have hG : sieveG (k*a) = sieveG k * sieveG a := by
    unfold sieveG
    rw [normalizedFactors_mul hk ha,Multiset.toFinset_add,Finset.prod_union]
    have hdis : Disjoint (normalizedFactors k) (normalizedFactors a) := by
      apply (Multiset.nodup_add.mp _).2.2
      simpa only [sf,normalizedFactors_mul hk ha] using h
    exact Finset.disjoint_left.mpr (fun p hp hp' =>
      (Multiset.disjoint_left.mp hdis (Multiset.mem_toFinset.mp hp)) (Multiset.mem_toFinset.mp hp'))
  rw [hμ,hG]
  calc
    _ = (muI k * sieveG k) * sieveG a * (muI a)^2 := by ring
    _ = _ := by rw [muI_sq_of_sf has,mul_one]

private theorem nu_mul_primeProduct {k : Id} (hk : sf k) :
    sieveNu k * (∏ p ∈ (normalizedFactors k).toFinset, (1+localG p)) = sieveG k := by
  rw [sieveNu_finset hk,←Finset.prod_mul_distrib,sieveG]
  apply Finset.prod_congr rfl
  intro p _
  have h := three_le_sieveNorm p
  have h₁ : sieveNorm p-1 ≠ 0 := by linarith
  have h₂ : sieveNorm p-2 ≠ 0 := by linarith
  unfold localG
  rw [←one_div,←one_div]
  field_simp [h₁,h₂]
  ring


theorem selberg_upper_quotient_image {ξ : GZ} {z : ℝ} {k : Id}
    (hk : k ∈ selbergLevel ξ z) :
    ((selbergLevel ξ z).filter (fun d => k∣d)).image (fun d => quotI d k) =
      primorialGSupport ξ k z (z/normI k) := by
  have hV : paperPrimorial ξ z≠⊥ := paperPrimorial_ne
  obtain ⟨hk0,hks⟩ := selbergLevel_squarefree hk
  have hkN := zero_lt_one.trans_le (normI_ge_one hk0)
  ext a
  rw [Finset.mem_image,primorialGSupport,Finset.mem_filter,mem_divs hV]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨hD,hK⟩ := Finset.mem_filter.mp hd
    obtain ⟨hVd,hz⟩ := mem_selbergLevel.mp hD
    obtain ⟨hd0,hds⟩ := selbergLevel_squarefree hD
    let b := quotI d k
    have hb : d=k*b := quotI_spec (Ideal.dvd_iff_le.mp hK)
    have hbD : b∣d := ⟨k,hb.trans (mul_comm _ _)⟩
    obtain ⟨hb0,_⟩ := sf_divisor_of_sf hd0 hds hbD
    have hcd := (coprime_sq_product hk0 hb0 (hb ▸ hds)).2.2
    have hbn : normI b≤z/normI k := by
      apply (le_div_iff₀ hkN).mpr
      rw [mul_comm,←normI_mul,←hb]
      exact hz
    exact ⟨hbD.trans hVd,hbn,hcd.symm⟩
  · rintro ⟨haV,haN,hac⟩
    let d := k*a
    have kd : k∣d := ⟨a,rfl⟩
    have hVd : d ∣ paperPrimorial ξ z := by
      change k*a ∣ paperPrimorial ξ z
      rw [Ideal.mul_eq_inf_of_isCoprime hac.symm]
      exact Ideal.dvd_iff_le.mpr (le_inf (Ideal.dvd_iff_le.mp (mem_selbergLevel.mp hk).1)
        (Ideal.dvd_iff_le.mp haV))
    have hdn : normI d ≤ z := by
      rw [show d=k*a from rfl,normI_mul,mul_comm]
      exact (le_div_iff₀ hkN).mp haN
    exact ⟨d,Finset.mem_filter.mpr ⟨mem_selbergLevel.mpr ⟨hVd,hdn⟩,kd⟩,quotientIdeal_unique hk0 rfl⟩

noncomputable def idealY (ξ : GZ) (z : ℝ) (d : Id) : ℝ :=
    muI d * sieveG d / paperG ξ ⊤ z


theorem paperRho_mobius_tail {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z)
    {k : Id} (hk : k ∈ selbergLevel ξ z) :
    sieveNu k * paperRho ξ z k =
      ∑ d ∈ selbergLevel ξ z with k ∣ d, idealY ξ z d * muI (quotI d k) := by
  let D := selbergLevel ξ z
  let B := D.filter (fun d => k∣d)
  let f (d : Id) := quotI d k
  let A := primorialGSupport ξ k z (z/normI k)
  let C := muI k * sieveG k / paperG ξ ⊤ z
  obtain ⟨hk0,hks⟩ := selbergLevel_squarefree hk
  have hN1 := normI_ge_one hk0
  have hN0 := zero_lt_one.trans_le hN1
  have hinj : Set.InjOn f (B:Set Id) := by
    intro a ha b hb he
    have h₁ := quotI_spec (Ideal.dvd_iff_le.mp (Finset.mem_filter.mp ha).2)
    have h₂ := quotI_spec (Ideal.dvd_iff_le.mp (Finset.mem_filter.mp hb).2)
    change quotI a k = quotI b k at he
    rw [h₁,h₂,he]
  have hG : paperG ξ k (z/normI k) = ∑ a ∈ A, sieveG a := by
    rw [paperG,paperGSupport_eq_primorial_of_nonintegral (div_nonneg (zero_le_one.trans hz) hN0.le)
      (div_le_self (zero_le_one.trans hz) hN1) hzN]
  calc
    _ = C * paperG ξ k (z/normI k) := by
      rw [paperRho,ite_eq_left hk]
      have h := nu_mul_primeProduct hks
      dsimp only [C]
      calc
        _ = muI k *
            (sieveNu k * (∏ p ∈ (normalizedFactors k).toFinset, (1+localG p))) *
              paperG ξ k (z/normI k) / paperG ξ ⊤ z := by ring
        _ = _ := by rw [h]; ring
    _ = ∑ d ∈ B, C * sieveG (f d) := by
      have hF : B.image f = A := selberg_upper_quotient_image hk
      rw [hG,←hF,Finset.mul_sum,Finset.sum_image hinj]
    _ = _ := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      obtain ⟨hD,hdK⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd0,hds⟩ := selbergLevel_squarefree hD
      have he : d=k*f d := quotI_spec (Ideal.dvd_iff_le.mp hdK)
      have hf0 : f d≠⊥ := (sf_divisor_of_sf hd0 hds ⟨k,he.trans (mul_comm _ _)⟩).1
      have h := muG_split hk0 hf0 (he ▸ hds)
      change muI (k*f d) * sieveG (k*f d) * muI (f d) = _ at h
      rw [←he] at h
      dsimp only [C,idealY]
      calc
        _ = ((muI k * sieveG k) * sieveG (f d)) / paperG ξ ⊤ z := by ring
        _ = ((muI d * sieveG d) * muI (f d)) / paperG ξ ⊤ z := congrArg (· / paperG ξ ⊤ z) h.symm
        _ = _ := by ring

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ



theorem selberg_interval_mobius {ξ : GZ} {z : ℝ} {k n : Id}
    (hn : n ∈ selbergLevel ξ z) (hk : k ∣ n) :
    (∑ d ∈ selbergLevel ξ z with k∣d ∧ d∣n, muI (quotI n d)) = if k=n then 1 else 0 := by
  obtain ⟨hn0,_⟩ := selbergLevel_squarefree hn
  obtain ⟨t,ht⟩ := (inferInstance : n.IsPrincipal).principal
  change n = Ideal.span ({t}:Set GZ) at ht
  have ht0 : t ≠ 0 := fun h => hn0 (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  let _ : NeZero t := ⟨ht0⟩
  have htn : t∈n := by rw [ht]; exact Ideal.mem_span_singleton_self _
  let N : DivWindow t := ⟨n,htn⟩
  let K : DivWindow t := ⟨k, (Ideal.dvd_iff_le.mp hk) htn⟩
  have hNK : N ≤ K := Ideal.dvd_iff_le.mp hk
  let E := (selbergLevel ξ z).filter (fun d => k∣d ∧ d∣n)
  let f (b : DivWindow t) : Id := b.1
  have hi : (Finset.Icc N K).image f = E := by
    ext d
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp hb
      have hd : b.1∣n := Ideal.dvd_iff_le.mpr hL
      exact ⟨dvd_mem_selbergLevel hn hd,Ideal.dvd_iff_le.mpr hU,hd⟩
    · rintro ⟨_,hk',hn'⟩
      have hnd := Ideal.dvd_iff_le.mp hn'
      let b : DivWindow t := ⟨d,hnd htn⟩
      exact ⟨b,Finset.mem_Icc.mpr ⟨hnd,Ideal.dvd_iff_le.mp hk'⟩,rfl⟩
  have hinj : Set.InjOn f (Finset.Icc N K : Set (DivWindow t)) := fun _ _ _ _ h => Subtype.ext h
  have hq := quotI_spec (Ideal.dvd_iff_le.mp hk)
  have hq0 : quotI n k ≠ ⊥ := by
    intro h
    rw [h,←Ideal.zero_eq_bot,mul_zero,Ideal.zero_eq_bot] at hq
    exact hn0 hq
  have hsum := muI_divisor_sum (quotI n k) hq0 (divs (quotI n k)) (fun d => mem_divs hq0)
  have hone : quotI n k = (1:Id) ↔ k=n := by
    constructor
    · intro h
      rw [h,mul_one] at hq
      exact hq.symm
    · intro he
      have hk0 : k≠⊥ := by rwa [he]
      exact quotientIdeal_unique hk0 (by simp only [he,mul_one])
  change (∑ d ∈ E, muI (quotI n d)) = _
  calc
    _ = ∑ d ∈ Finset.Icc N K, muI (quotI n d.1) := by rw [←hi,Finset.sum_image hinj]
    _ = ∑ a ∈ divs (quotI n k), muI a :=
      HinzTypeIICoefficient.left_divisor_sum t hNK muI
    _ = _ := by rw [hsum]; simp only [hone]


theorem paperRho_zeta_tail {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z)
    {k : Id} (hk : k ∈ selbergLevel ξ z) :
    (∑ d ∈ selbergLevel ξ z with k∣d, sieveNu d * paperRho ξ z d) = idealY ξ z k := by
  let D := selbergLevel ξ z
  let Y := idealY ξ z
  calc
    _ = ∑ d ∈ D with k∣d, ∑ n ∈ D with d∣n, Y n * muI (quotI n d) := by
      refine Finset.sum_congr rfl (fun d hd => paperRho_mobius_tail hz hzN (Finset.mem_filter.mp hd).1)
    _ = ∑ d ∈ D, ∑ n ∈ D, if k∣d ∧ d∣n then Y n * muI (quotI n d) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases hd : k∣d <;> simp [hd,Finset.sum_filter]
    _ = ∑ n ∈ D, if k=n then Y n else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [←Finset.sum_filter,←Finset.mul_sum]
      by_cases hkn : k∣n
      · rw [selberg_interval_mobius hn hkn]
        by_cases he : k=n <;> simp [he]
      · have hE : D.filter (fun d=>k∣d ∧ d∣n) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hd
          exact hkn (h₁.trans h₂)
        have hh : k≠n := fun he => hkn (he ▸ dvd_rfl)
        rw [hE,Finset.sum_empty,mul_zero,ite_eq_right (fun h => hh h)]
    _ = _ := by
      have hkD : k∈D := hk
      simp [Finset.sum_ite_eq, hkD, Y]

private theorem G_top_sum {ξ : GZ} {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z) :
    paperG ξ ⊤ z = ∑ u ∈ selbergLevel ξ z, sieveG u := by
  rw [paperG,paperGSupport_eq_primorial_of_nonintegral (zero_le_one.trans hz) le_rfl hzN]
  have h : primorialGSupport ξ ⊤ z z = selbergLevel ξ z := by
    ext u
    have hc : IsCoprime u (⊤:Id) := Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _)
    simp [primorialGSupport,selbergLevel,hc]
  rw [h]


theorem paperRho_quadratic (ξ : GZ) (hSafe : Safe ξ) {z : ℝ} (hz : 1 ≤ z) (hzN : ∀ I : Id, normI I ≠ z) :
    (∑ d ∈ selbergLevel ξ z, ∑ e ∈ selbergLevel ξ z,
      paperRho ξ z d * paperRho ξ z e / (phi (d⊓e):ℝ)) = (paperG ξ ⊤ z)⁻¹ := by
  rw [switched_selberg_diagonal ξ hSafe hz (paperRho ξ z)]
  have hG := (paperG_top_pos ξ hz).ne'
  calc
    _ = ∑ k ∈ selbergLevel ξ z, sieveG k / (paperG ξ ⊤ z)^2 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [paperRho_zeta_tail hz hzN hk,idealY,div_pow,mul_pow]
      have hs := (selbergLevel_squarefree hk).2
      have hμ : (muI k)^2 = 1 := by
        have h : |muI k|=1 := by simp [muI,show (normalizedFactors k).Nodup from hs,abs_pow]
        rw [←sq_abs,h,one_pow]
      rw [hμ,one_mul,←mul_div_assoc,pow_two,←mul_assoc,inv_mul_cancel₀ (sieveG_pos k).ne',one_mul]
    _ = _ := by
      rw [←Finset.sum_div,←G_top_sum hz hzN]
      field_simp



theorem paperRho_grouped_main (ξ : GZ) (hSafe : Safe ξ) {z : ℝ} (hz : 1 ≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) :
    (∑ q ∈ selbergBigLevel ξ z, selbergCoefficient ξ z (paperRho ξ z) q / (phi q:ℝ)) =
      (paperG ξ ⊤ z)⁻¹ := by
  let D := selbergLevel ξ z
  let Δ := selbergBigLevel ξ z
  let L := paperRho ξ z
  let f (p : Id × Id) := L p.1 * L p.2 / (phi (p.1⊓p.2):ℝ)
  let g (p : Id × Id) := p.1⊓p.2
  have hmap (p : Id×Id) (hp : p ∈ D.product D) : g p ∈ Δ := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hd,_,hN⟩ := lcm_selbergLevel hz h₁ h₂
    exact mem_selbergBigLevel.mpr ⟨hd,hN⟩
  calc
    _ = ∑ q ∈ Δ, ∑ p ∈ selbergLcmRows ξ z q, f p := by
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [selbergCoefficient,Finset.sum_div]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      dsimp only [f,L]
      rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ D.product D, f p := Finset.sum_fiberwise_of_maps_to hmap f
    _ = _ := (Finset.sum_product D D f).trans (paperRho_quadratic ξ hSafe hz hzN)




theorem switched_paperRho_optimal_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hSafe : Safe ξ) (z : ℝ) (hz : 1 ≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z +
      ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
        |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)| := by
  have h := switched_paperRho_centered htr hnm ξ hr hs z hz hzN hx
  rw [paperRho_grouped_main ξ hSafe hz hzN] at h
  simpa only [div_eq_mul_inv] using h

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

def sigmaOneTripleCondition (ξ : GZ) (m : Pair) (β : GZ) : Prop :=
  Prime (prin (ξ-β)) ∧ pairIdeal m ∣ prin β ∧ Prime (quotI (prin β) (pairIdeal m))

noncomputable def sigmaOneRows {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (m : Pair) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (sigmaOneTripleCondition ξ m)

noncomputable def smallOmegaBox {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (fun β => normI (prin (ξ-β)) ≤ z)

noncomputable def smallOmegaRows {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) : Finset GZ :=
  (smallOmegaBox htr hnm ξ hr hs z).filter (sigmaOneTripleCondition ξ m)

theorem sigmaOneRows_partition {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (m : Pair) :
    (smallOmegaRows htr hnm ξ hr hs z m).card +
    (primeTripleRowsAbove htr hnm ξ hr hs z m).card =
    (sigmaOneRows htr hnm ξ hr hs m).card := by
  let P (β : GZ) := normI (prin (ξ-β)) ≤ z
  let R := sigmaOneRows htr hnm ξ hr hs m
  have h1 : R.filter P = smallOmegaRows htr hnm ξ hr hs z m := by
    ext β
    simp only [R,P,sigmaOneRows,smallOmegaRows,smallOmegaBox,Finset.mem_filter,and_assoc]
    tauto
  have h2 : R.filter (fun β => ¬P β) = primeTripleRowsAbove htr hnm ξ hr hs z m := by
    ext β
    simp only [R,P,sigmaOneRows,primeTripleRowsAbove,sigmaOneTripleCondition,
      Finset.mem_filter,not_le,and_assoc]
    tauto
  rw [←h1,←h2]
  exact Finset.card_filter_add_card_filter_not _



theorem sigmaOne_pair_fiber_card_le {ξ β : GZ} {x : ℝ} (hx : 1 < x) :
    ((paperSigmaOnePairs ξ x).filter (fun m => sigmaOneTripleCondition ξ m β)).card ≤ 9 := by
  let B := (paperSigmaOnePairs ξ x).filter (fun m => sigmaOneTripleCondition ξ m β)
  change B.card ≤ 9
  by_cases hB : B.Nonempty
  · obtain ⟨m,hm⟩ := hB
    have hpairs {e : Pair} (he : e ∈ B) : e ∈ paperPairs ξ x :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    obtain ⟨hp,hq,_,_,_,_⟩ := (mem_paperPairs hx).mp (hpairs hm)
    obtain ⟨_,hd,ht⟩ := (Finset.mem_filter.mp hm).2
    have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
    let F := normalizedFactors (prin β)
    have hprβ : prin β ≠ ⊥ := by
      rw [he,pairIdeal]
      exact mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) ht.ne_zero
    have hFc : F.card = 3 := by
      rw [show F = normalizedFactors (prin β) from rfl,he,pairIdeal,
        normalizedFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) ht.ne_zero,
        normalizedFactors_mul hp.ne_zero hq.ne_zero,
        normalizedFactors_irreducible hp.irreducible,normalizedFactors_irreducible hq.irreducible,
        normalizedFactors_irreducible ht.irreducible]
      simp
    have hSub : B ⊆ F.toFinset.product F.toFinset := by
      intro e he
      obtain ⟨h₁,h₂,_,_,_,_⟩ := (mem_paperPairs hx).mp (hpairs he)
      obtain ⟨_,hde,_⟩ := (Finset.mem_filter.mp he).2
      have h1d : e.1 ∣ prin β := dvd_trans ⟨e.2,rfl⟩ hde
      have h2d : e.2 ∣ prin β := dvd_trans ⟨e.1,mul_comm _ _⟩ hde
      refine Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ?_,Multiset.mem_toFinset.mpr ?_⟩
      · exact (Ideal.mem_normalizedFactors_iff hprβ).mpr ⟨Ideal.isPrime_of_prime h₁,Ideal.dvd_iff_le.mp h1d⟩
      · exact (Ideal.mem_normalizedFactors_iff hprβ).mpr ⟨Ideal.isPrime_of_prime h₂,Ideal.dvd_iff_le.mp h2d⟩
    have h3 : F.toFinset.card ≤ 3 := (Multiset.toFinset_card_le F).trans hFc.le
    calc
      _ ≤ (F.toFinset.product F.toFinset).card := Finset.card_le_card hSub
      _ = F.toFinset.card * F.toFinset.card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul h3 h3
  · have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [he]

private theorem smallOmegaBox_card {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z : ℝ} (hz : 1≤z)
    (K : ℕ) (hK : σ r ξ*σ s ξ < (2:ℝ)^K) :
    ((smallOmegaBox htr hnm ξ hr hs z).card:ℝ) ≤ 2*(K:ℝ)*z := by
  let B := smallOmegaBox htr hnm ξ hr hs z
  let E := B.image (fun b => ξ-b)
  have hE : E.card = B.card :=
    Finset.card_image_of_injOn (sub_right_injective (b:=ξ)).injOn
  have hcard :=
    small_norm_box_count htr hnm hr hs (zero_lt_one.trans_le hz) K hK E (by
      intro ω hω
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hω
      obtain ⟨hbB,hbN⟩ := Finset.mem_filter.mp hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm hr hs).mp
        ((complement_mem_strictBox htr hnm hr hs).mpr hbB)
      refine ⟨h1,h2.le,h3,h4.le,?_⟩
      rwa [norm_prin htr hnm h1.le h3.le] at hbN)
  have hcast : (B.card:ℝ) ≤ (K:ℝ)*((⌊z⌋₊:ℝ)+1) := by
    rw [←hE]
    exact_mod_cast hcard
  apply hcast.trans
  have hfloor := Nat.floor_le (zero_le_one.trans hz)
  nlinarith only [mul_le_mul_of_nonneg_left (show (⌊z⌋₊:ℝ)+1 ≤ 2*z by linarith) (Nat.cast_nonneg K)]

private theorem card_filter_indicator {α : Type*} (B : Finset α) (P : α → Prop) :
    ((B.filter P).card:ℝ) = ∑ b∈B, if P b then (1:ℝ) else 0 := by
  rw [←Finset.sum_filter]
  simp



theorem paper_sigma_one_small_omega {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) {z : ℝ} (hz : 1≤z)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ m ∈ paperSigmaOnePairs ξ x, ((smallOmegaRows htr hnm ξ hr hs z m).card:ℝ)) ≤
      18*(3+1/Real.log 2)*(1+Real.log x)*z := by
  let x := σ r ξ*σ s ξ
  let B := smallOmegaBox htr hnm ξ hr hs z
  let P := paperSigmaOnePairs ξ x
  obtain ⟨K,hK,hKL⟩ := choose_dyadic_depth x hx.le
  have hbox : (B.card:ℝ) ≤ 2*(K:ℝ)*z := smallOmegaBox_card htr hnm ξ hr hs hz K hK
  change (∑ m ∈ P, ((B.filter (sigmaOneTripleCondition ξ m)).card:ℝ)) ≤ _
  calc
    _ = ∑ β ∈ B, ((P.filter (fun m => sigmaOneTripleCondition ξ m β)).card:ℝ) := by
      simp only [card_filter_indicator]
      exact Finset.sum_comm
    _ ≤ ∑ _ ∈ B, (9:ℝ) := Finset.sum_le_sum (fun β _ => by
      exact_mod_cast sigmaOne_pair_fiber_card_le (ξ:=ξ) (β:=β) hx)
    _ = 9*(B.card:ℝ) := by simp [mul_comm]
    _ ≤ 9*(2*(K:ℝ)*z) := mul_le_mul_of_nonneg_left hbox (by norm_num)
    _ ≤ _ := by
      have hk : (K:ℝ) ≤ (3+1/Real.log 2)*(1+Real.log x) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hz)]




theorem paper_sigma_one_full_eventual {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ),
      X ≤ σ r ξ*σ s ξ → 1≤z → z≤(σ r ξ*σ s ξ)^(1/3:ℝ) →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      (∑ m ∈ paperSigmaOnePairs ξ x, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤
        (1+2*δ)*(∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β) +
          2*x^(1-δ/4) := by
  obtain ⟨Y,hY,hhigh⟩ := paper_sigma_one_above_bound htr hnm hr1
  obtain ⟨A,hA,habs⟩ := paper_third_absorb_logs
  refine ⟨max Y A,hY.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs z hx hz₀ hz₁
  let x := σ r ξ*σ s ξ
  let δ := paperThirdSlack x
  let M := ∑ β ∈ switchedSet htr hnm ξ hr hs z,paperA₀ ξ x β
  let S := paperSigmaOnePairs ξ x
  let B := ∑ m ∈ S, ((smallOmegaRows htr hnm ξ hr hs z m).card:ℝ)
  let R := ∑ m ∈ S, ((primeTripleRowsAbove htr hnm ξ hr hs z m).card:ℝ)
  have hy : Y≤x := (le_max_left _ _).trans hx
  have hx₁ := hY.trans_le hy
  have hhi : R ≤ (1+2*δ)*M+x^(1-δ/4) := hhigh ξ hr hs z hy
  obtain ⟨hδ₀,hδ₁,habs'⟩ := habs x ((le_max_right _ _).trans hx)
  let H : ℝ := (3+1/Real.log 2)*(1+Real.log x)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx₁.le
  have hH : 1≤H := by
    have hbase : 1 ≤ (3:ℝ)+1/Real.log 2 := by
      linarith [div_nonneg (show (0:ℝ)≤1 by norm_num) hlog₂.le]
    exact one_le_mul_of_one_le_of_one_le hbase (by linarith)
  have hCoef : 18*H ≤ 128*H^3 := by
    have hsq := one_le_pow₀ hH (n:=2)
    nlinarith only [mul_nonneg (zero_le_one.trans hH) (show 0≤128*H^2-18 by linarith)]
  have hz' : z ≤ x^(1-δ/3) := hz₁.trans
    (Real.rpow_le_rpow_of_exponent_le hx₁.le (by linarith))
  have hlo : B ≤ x^(1-δ/4) := calc
    _ ≤ 18*(3+1/Real.log 2)*(1+Real.log x)*z :=
      paper_sigma_one_small_omega htr hnm ξ hr hs hz₀ hx₁
    _ = 18*H*z := by dsimp [H]; ring
    _ ≤ 128*H^3*x^(1-δ/3) := mul_le_mul hCoef hz' (zero_le_one.trans hz₀) (by positivity)
    _ = 128*(3+1/Real.log 2)^3*(1+Real.log x)^3*x^(1-δ/3) := by dsimp [H]; ring
    _ ≤ _ := habs'
  have hsplit : B+R = ∑ m ∈ S, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ) := by
    dsimp only [B,R]
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact_mod_cast sigmaOneRows_partition htr hnm ξ hr hs z m
  change (∑ m ∈ S, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤ (1+2*δ)*M + _
  rw [←hsplit]
  linarith only [hhi,hlo]




theorem paper_sigma_one_optimal_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ), Safe ξ → ∀ z : ℝ,
      X ≤ σ r ξ*σ s ξ → 1≤z → z≤(σ r ξ*σ s ξ)^(1/3:ℝ) →
      (∀ I : Id, normI I ≠ z) →
      let x := σ r ξ*σ s ξ
      let δ := paperThirdSlack x
      let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
      (∑ m ∈ paperSigmaOnePairs ξ x, ((sigmaOneRows htr hnm ξ hr hs m).card:ℝ)) ≤
        (1+2*δ)*(M / paperG ξ ⊤ z +
          ∑ q ∈ selbergBigLevel ξ z, weight 3 q *
            |switchedProgression htr hnm ξ hr hs x q - M / (phi q:ℝ)|) +
          2*x^(1-δ/4) := by
  obtain ⟨X,hX,hbound⟩ := paper_sigma_one_full_eventual htr hnm hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs hSafe z hx hz₀ hz₁ hzN
  apply (hbound ξ hr hs z hx hz₀ hz₁).trans
  have hδ : 0≤paperThirdSlack (σ r ξ*σ s ξ) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hSw := switched_paperRho_optimal_bound htr hnm ξ hr hs hSafe z hz₀ hzN (hX.trans_le hx)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hSw (by positivity)) _


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzDirectEligibleBox
open HinzDirectSquareTail HinzDirectChenExactWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def directComplementSifted {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun β => Prime (prin (ξ-β)) ∧
     ∀ p∈paperSmallPrimes ξ z, ¬p∣prin β)

theorem rough_of_sifted_away_boundary {ξ β : GZ} {z U : ℝ} (hz : 0≤z) (hzU : z≤U)
    (hω : Prime (prin (ξ-β))) (hωN : U≤normI (prin (ξ-β)))
    (hsift : ∀ p∈paperSmallPrimes ξ z, ¬p∣prin β)
    (hborder : ¬∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β) :
    ∀ p : Id,Prime p → p∣prin β → z<normI p := by
  intro p hp hd
  rcases lt_trichotomy (normI p) z with hlt|he|hgt
  · exfalso
    have hξ := avoiding_xi_of_large_omega hω hωN hp hd (hlt.trans_le hzU)
    exact hsift p (Finset.mem_filter.mpr ⟨(mem_lemma2SmallPrimes hz).mpr ⟨hp,hlt⟩,hξ⟩) hd
  · exact False.elim (hborder ⟨p,hp,he,hd⟩)
  · exact hgt

theorem smallNormStrictBox_bound {r s W H z : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) (hx : 1≤W*H) (hz : 1≤z) :
    (((strictBox ht hn hW hH).filter (fun β => normI (prin β)≤z)).card:ℝ)≤
      2*(3+1/Real.log 2)*(1+Real.log (W*H))*z := by
  let S := (strictBox ht hn hW hH).filter (fun β=>normI (prin β)≤z)
  obtain ⟨K,hK,hKL⟩ := choose_dyadic_depth (W*H) hx
  have hh := small_norm_box_count ht hn hW hH (zero_lt_one.trans_le hz) K hK S (by
    intro b hb
    obtain ⟨hB,hN⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hW hH).mp hB
    refine ⟨h1,h2.le,h3,h4.le,?_⟩
    rwa [norm_prin ht hn h1.le h3.le] at hN)
  have hcast : (S.card:ℝ)≤(K:ℝ)*((⌊z⌋₊:ℝ)+1) := by exact_mod_cast hh
  have hK' : (K:ℝ)≤(3+1/Real.log 2)*(1+Real.log (W*H)) := by linarith
  have hz' : (⌊z⌋₊:ℝ)+1 ≤ 2*z := by linarith [Nat.floor_le (zero_le_one.trans hz)]
  exact hcast.trans ((mul_le_mul hK' hz' (by positivity) (Nat.cast_nonneg K |>.trans hK')).trans_eq (by ring))

theorem smallOmegaStrictBox_bound {r s z : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1≤σ r ξ*σ s ξ) (hz : 1≤z) :
    ((smallOmegaBox ht hn ξ hr hs z).card:ℝ)≤
      2*(3+1/Real.log 2)*(1+Real.log (σ r ξ*σ s ξ))*z := by
  let E := (strictBox ht hn hr hs).filter (fun ω=>normI (prin ω)≤z)
  have he : (smallOmegaBox ht hn ξ hr hs z).image (fun β=>ξ-β)=E := by
    ext ω
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨β,hβ,rfl⟩
      have hβ' := Finset.mem_filter.mp hβ
      exact ⟨(complement_mem_strictBox ht hn hr hs).mpr hβ'.1,hβ'.2⟩
    · rintro ⟨hω,hN⟩
      refine ⟨ξ-ω,?_,by ring⟩
      refine Finset.mem_filter.mpr ⟨(complement_mem_strictBox ht hn hr hs).mpr hω,?_⟩
      rwa [show ξ-(ξ-ω)=ω by ring]
  have hcard := Finset.card_image_of_injective (smallOmegaBox ht hn ξ hr hs z)
    (sub_right_injective (b:=ξ))
  rw [←hcard,he]
  exact smallNormStrictBox_bound ht hn hr hs hx hz

noncomputable def directExceptionBudget (x z U : ℝ) : ℝ :=
  2*(3+1/Real.log 2)*(1+Real.log x)*(U+1)+
  2*(x/z+1)+(30*x/Real.sqrt z+3*Real.sqrt x+1)

noncomputable def directGoodComplement {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) : Finset GZ :=
  (strictBox ht hn hr hs).filter (fun β => Prime (prin (ξ-β)) ∧
    1≤(normalizedFactors (prin β)).card ∧ (normalizedFactors (prin β)).card≤2)




theorem direct_box_weighted_bound {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let z := lemma2PaperZ x
    let U := Real.sqrt x
    let S := directComplementSifted ht hn ξ hr hs z
    (S.card:ℝ) - (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ))/2 -
        (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ))/2 -
          directExceptionBudget x z U ≤ (directGoodComplement ht hn ξ hr hs).card := by
  let x := σ r ξ*σ s ξ
  let z := lemma2PaperZ x
  let U := Real.sqrt x
  let S := directComplementSifted ht hn ξ hr hs z
  let B := strictBox ht hn hr hs
  let Bad1 := smallOmegaBox ht hn ξ hr hs U
  let Bad2 := B.filter (fun β => ∃ p : Id,Prime p ∧ normI p=z ∧ p∣prin β)
  let Bad3 := B.filter (fun β => ¬(normalizedFactors (prin β)).Nodup ∧
    ∀ p : Id,Prime p → p∣prin β → z≤normI p)
  let Bad4 := B.filter (fun β => normI (prin β)≤1)
  let E := Bad1∪Bad2∪Bad3∪Bad4
  let T := S\E
  have hz : 1<z := Real.one_lt_rpow hx (by norm_num)
  have hU : 1≤U := by simpa [U] using Real.sqrt_le_sqrt hx.le
  have hzU : z≤U := by
    unfold U z lemma2PaperZ
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hB (β : GZ) (hβ : β∈T) : β∈B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).1
  have hnot (β : GZ) (hβ : β∈T) : β∉Bad1 ∧ β∉Bad2 ∧ β∉Bad3 ∧ β∉Bad4 := by
    have h := (Finset.mem_sdiff.mp hβ).2
    simp only [E,Finset.mem_union,not_or] at h
    tauto
  have hω (β : GZ) (hβ : β∈T) : Prime (prin (ξ-β)) ∧ U≤normI (prin (ξ-β)) := by
    have hp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).2.1
    have hN : ¬normI (prin (ξ-β))≤U :=
      fun h=> (hnot β hβ).1 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩)
    exact ⟨hp,(lt_of_not_ge hN).le⟩
  have hrough (β : GZ) (hβ : β∈T) :
      ∀ p : Id,Prime p → p∣prin β → z<normI p :=
    rough_of_sifted_away_boundary (zero_lt_one.trans hz).le hzU (hω β hβ).1 (hω β hβ).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hβ).1).2.2
      (fun h=> (hnot β hβ).2.1 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩))
  have hsf (β : GZ) (hβ : β∈T) : (normalizedFactors (prin β)).Nodup := by
    by_contra h
    exact (hnot β hβ).2.2.1 (Finset.mem_filter.mpr ⟨hB β hβ,h,
      fun p hp hd=>(hrough β hβ p hp hd).le⟩)
  have hpositive (β : GZ) (hβ : β∈T) : 1≤(normalizedFactors (prin β)).card := by
    obtain ⟨h1,_,h3,_⟩ := (mem_strictBox ht hn hr hs).mp (hB β hβ)
    have h0 : β≠0 := by rintro rfl; simp [σ] at h1
    have hg : ¬normI (prin β)≤1 := fun h => (hnot β hβ).2.2.2 (Finset.mem_filter.mpr ⟨hB β hβ,h⟩)
    by_contra h
    have he : normalizedFactors (prin β)=0 := Multiset.card_eq_zero.mp (by omega)
    have hprod := Ideal.prod_normalizedFactors_eq_self (prin_ne h0)
    rw [he,Multiset.prod_zero] at hprod
    apply hg
    rw [←hprod,Ideal.one_eq_top,HinzMitsuiNormGrouping.normI_eq_absNorm,Ideal.absNorm_top,Nat.cast_one]
  have hcount : ((T.filter fun β => (normalizedFactors (prin β)).card≤2).card:ℝ)≤
      (directGoodComplement ht hn ξ hr hs).card := by
    exact_mod_cast Finset.card_le_card (by
      intro β hβ
      obtain ⟨hT,hC⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_filter.mpr ⟨hB β hT,(hω β hT).1,hpositive β hT,hC⟩)
  have hbound := (direct_weight_sum_box ht hn ξ hr hs T hB hx hω hrough hsf).trans hcount
  have h1 : (Bad1.card:ℝ)≤2*(3+1/Real.log 2)*(1+Real.log x)*U :=
    smallOmegaStrictBox_bound ht hn ξ hr hs hx.le hU
  have h2 : (Bad2.card:ℝ)≤2*(x/z+1) := boundary_norm_box_bound ht hn hr1 hr hs hz
  have h3 : (Bad3.card:ℝ)≤30*x/Real.sqrt z+3*Real.sqrt x+1 :=
    direct_squareful_box_bound ht hn hr1 hr hs hx.le (zero_lt_one.trans hz)
  have h4 : (Bad4.card:ℝ)≤2*(3+1/Real.log 2)*(1+Real.log x)*1 :=
    smallNormStrictBox_bound ht hn hr hs hx.le le_rfl
  have hE : (E.card:ℝ)≤directExceptionBudget x z U := by
    have he : (E.card:ℝ)≤Bad1.card+Bad2.card+Bad3.card+Bad4.card := by
      exact_mod_cast calc
        E.card ≤ (Bad1∪Bad2∪Bad3).card+Bad4.card := Finset.card_union_le (Bad1∪Bad2∪Bad3) Bad4
        _ ≤ (Bad1∪Bad2).card+Bad3.card+Bad4.card :=
          Nat.add_le_add_right (Finset.card_union_le (Bad1∪Bad2) Bad3) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le Bad1 Bad2) _) _
    unfold directExceptionBudget
    nlinarith only [he,h1,h2,h3,h4]
  have hcard : (S.card:ℝ) ≤ (T.card:ℝ)+E.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=S) (t:=E))
  have hsmall : (∑ β∈T,((smallRow ξ x (prin β)).card:ℝ))≤∑ β∈S,((smallRow ξ x (prin β)).card:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  have htriple : (∑ β∈T,((tripleRow ξ x (prin β)).card:ℝ))≤∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  change (S.card:ℝ) - (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ))/2 -
        (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ))/2 -
          directExceptionBudget x z U ≤ _
  linarith only [hbound,hE,hcard,hsmall,htriple]

end RootTwoDot.HinzDirectEligibleBox

end

section
namespace RootTwoDot.HinzDirectSwitchLink
open HinzDirectEligibleBox HinzDirectChenExactWeight HinzRosserPrimeBox
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem directComplement_card_eq_primeBox {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) :
    (directComplementSifted ht hn ξ hr hs z).card =
      ((primeBox ht hn ξ hr hs).filter (fun p => ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))).card := by
  let L := directComplementSifted ht hn ξ hr hs z
  let R := (primeBox ht hn ξ hr hs).filter (fun p => ∀ d∈paperSmallPrimes ξ z,¬d∣prin (ξ-p))
  have he : L.image (fun β=>ξ-β)=R := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨β,hβ,rfl⟩
      obtain ⟨hB,hPrime,hS⟩ := Finset.mem_filter.mp hβ
      have he : ξ-(ξ-β)=β := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(complement_mem_strictBox ht hn hr hs).mpr hB,hPrime⟩,he.symm ▸ hS⟩
    · intro hp
      obtain ⟨hpB,hsf⟩ := Finset.mem_filter.mp hp
      obtain ⟨hB,hP⟩ := Finset.mem_filter.mp hpB
      have he : ξ-(ξ-p)=p := by ring
      refine ⟨ξ-p,Finset.mem_filter.mpr
        ⟨(complement_mem_strictBox ht hn hr hs).mpr hB,he.symm ▸ hP,hsf⟩,he⟩
  change L.card=R.card
  rw [←he,Finset.card_image_of_injective _ (sub_right_injective (b:=ξ))]

theorem small_rows_transpose {ξ : GZ} {x : ℝ} (S : Finset GZ) :
    (∑ β∈S,((smallRow ξ x (prin β)).card:ℝ)) =
      ∑ p∈lemma2PaperPrimes ξ x, (((S.filter (fun β => p∣prin β)).card):ℝ) := by
  unfold smallRow
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem triple_rows_le_sigma_one {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (ξ : GZ)
    (hr : 0<σ r ξ) (hs : 0<σ s ξ) {x z : ℝ} (hx : 1<x) :
    (∑ β∈directComplementSifted ht hn ξ hr hs z,((tripleRow ξ x (prin β)).card:ℝ)) ≤
      ∑ m∈paperSigmaOnePairs ξ x,((sigmaOneRows ht hn ξ hr hs m).card:ℝ) := by
  let S := directComplementSifted ht hn ξ hr hs z
  let P := paperPairs ξ x
  let R (β : GZ) (m : Pair) : Prop := (¬m.1∣prin ξ ∧ ¬m.2∣prin ξ) ∧ ∃ p : Id,Prime p ∧ prin β=pairIdeal m*p
  have hsum : (∑ β∈S,((tripleRow ξ x (prin β)).card:ℝ)) =
      ∑ m∈P,(((S.filter (fun β=>R β m)).card):ℝ) := by
    unfold tripleRow
    simp only [R,P,and_assoc,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact Finset.sum_comm
  rw [hsum]
  have he (m : Pair) : (S.filter (fun β=>R β m)).card =
      (if ¬m.1∣prin ξ ∧ ¬m.2∣prin ξ then (S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p)).card else 0) := by
    by_cases h : m.1∣prin ξ <;> by_cases h' : m.2∣prin ξ <;> simp [R,h,h']
  simp_rw [he,Nat.cast_ite,Nat.cast_zero]
  rw [←Finset.sum_filter]
  change (∑ m∈paperSigmaOnePairs ξ x,(((S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p)).card):ℝ)) ≤
    ∑ m∈paperSigmaOnePairs ξ x,((sigmaOneRows ht hn ξ hr hs m).card:ℝ)
  refine Finset.sum_le_sum ?_
  intro m hm
  have hp : m∈P := (Finset.mem_filter.mp hm).1
  have hsub : S.filter (fun β=>∃ p : Id,Prime p ∧ prin β=pairIdeal m*p) ⊆
      sigmaOneRows ht hn ξ hr hs m := by
    intro β hβ
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hβ
    have hh := (third_prime_iff (β:=β) (pair_norm_lt hx hp).1).mp hf
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2.1,hh.1,hh.2⟩
  exact_mod_cast Finset.card_le_card hsub

end RootTwoDot.HinzDirectSwitchLink

end
