import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part069
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.SwitchBilinear
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.PrimeBoxes

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part071.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem signedStrictBox_closed_cutoff (o : Bool) {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0< W) (hH : 0< H) :
    ∃ u v : ℝ, u≤ W ∧ v≤ H ∧ signedStrictBox o ht hn hW hH=oriented_cutoffPoints o ht hn 0 0 hW hH u v := by
  let S := signedStrictBox o ht hn hW hH
  by_cases hS : S.Nonempty
  · let u := S.sup' hS (σ r)
    let v := S.sup' hS (axis o s)
    obtain ⟨b,hb,hr⟩ := Finset.exists_mem_eq_sup' hS (σ r)
    obtain ⟨c,hc,hs⟩ := Finset.exists_mem_eq_sup' hS (axis o s)
    have hu : u< W := by simpa only [u,hr] using (mem_signedStrictBox o ht hn hW hH |>.mp hb).2.1
    have hv : v< H := by simpa only [v,hs] using (mem_signedStrictBox o ht hn hW hH |>.mp hc).2.2.2
    refine ⟨u,v,hu.le,hv.le,?_⟩
    ext b
    rw [oriented_cutoffPoints,Finset.mem_filter,mem_oriented_cellPoints,oriented_inCell,zero_add,zero_add]
    constructor
    · intro hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_signedStrictBox o ht hn hW hH).mp hb
      exact ⟨⟨h1,h2.le,h3,h4.le⟩, Finset.le_sup' _ hb,Finset.le_sup' _ hb⟩
    · rintro ⟨⟨h1,_,h2,_⟩,h3,h4⟩
      exact (mem_signedStrictBox o ht hn hW hH).mpr ⟨h1,h3.trans_lt hu,h2,h4.trans_lt hv⟩
  · refine ⟨0,0,hW.le,hH.le,?_⟩
    change S=_
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    symm
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun b hb=>?_ )
    have h := (Finset.mem_filter.mp hb)
    have h' := (mem_oriented_cellPoints o ht hn hW hH b).mp h.1
    exact (not_lt_of_ge h.2.1) (by simpa [oriented_inCell] using h'.1)

set_option maxHeartbeats 900000 in
noncomputable def strictBoxLambdaChar (o : Bool) {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0< W) (hH : 0< H) {q : Ideal GI} (χ : Ch q) : ℂ :=
  ∑ β∈signedStrictBox o ht hn hW hH,(lambdaI (prin β):ℂ)*χ (Ideal.Quotient.mk q β)

set_option maxHeartbeats 900000 in
theorem switched_twisted_row_quotient {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (m : Pair) (a : GZ)
    (hI : pairIdeal m≠⊥) (ha : prin a=pairIdeal m) (haR : 0<σ r a) (haS : 0 < |σ s a|)
    {q : Ideal GI} (χ : Ch q) :
    (∑ β∈strictBox ht hn hr hs,(rowWeight x m β:ℂ)*χ (Ideal.Quotient.mk q β)) =
      χ (Ideal.Quotient.mk q a)*
        strictBoxLambdaChar (orient false (σ s a)) ht hn (div_pos hr haR) (div_pos hs haS) χ /
          (Real.log (x/normI (pairIdeal m)):ℂ) := by
  let B := strictBox ht hn hr hs
  let U := quotientBox ht hn hr hs a
  let f (η : GZ) := a*η
  let F (β : GZ) : ℂ := (lambdaI (quotI (prin β) (pairIdeal m))/Real.log (x/normI (pairIdeal m)):ℝ)*
    χ (Ideal.Quotient.mk q β)
  have ha0 : a≠0 := fun h => hI (ha.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hbij : U.image f = B.filter (fun β=> pairIdeal m∣prin β) := by
    ext β
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨η,hη,rfl⟩
      refine ⟨(mem_quotientBox ht hn hr hs haR haS).mp hη,⟨prin η,?_⟩⟩
      rw [show prin (a*η)=prin a*prin η from (Ideal.span_singleton_mul_span_singleton _ _).symm,ha]
    · rintro ⟨hβ,hd⟩
      have hb : β∈prin a := by
        rw [ha]
        exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
      obtain ⟨η,rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨η,(mem_quotientBox ht hn hr hs haR haS).mpr hβ,rfl⟩
  have hInj : Function.Injective f := fun _ _ h=> mul_left_cancel₀ ha0 h
  calc
    _ = ∑ β∈B.filter (fun β=> pairIdeal m∣prin β),F β := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun β _=>?_ )
      by_cases h : pairIdeal m∣prin β <;> simp [rowWeight,F,h]
    _ = ∑ η∈U,F (f η) := by rw [←hbij,Finset.sum_image hInj.injOn]
    _ = _ := by
      have hU : U=signedStrictBox (orient false (σ s a)) ht hn (div_pos hr haR) (div_pos hs haS) := by dsimp only [U]; rw [quotientBox,dite_eq_left haR,dite_eq_left haS]
      rw [strictBoxLambdaChar,←hU,Finset.mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl (fun η _=>?_ )
      have hQ : quotI (prin (f η)) (pairIdeal m)=prin η :=
        (congrArg (quotI (prin (f η))) ha).symm.trans (HinzTypeIIReindex.quotient_prin ha0)
      dsimp only [F]
      rw [hQ,Complex.ofReal_div,show f η=a*η from rfl,map_mul,map_mul]
      ring

set_option maxHeartbeats 900000 in
def SwitchPrimitiveLambdaSW : Prop :=
  ∀ B C : ℕ, ∃ K X : ℝ, 0< K ∧ 1≤ X ∧
    ∀ (o : Bool) {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2), 3<r →
      ∀ (hW : 0< W) (hH : 0< H), X≤ W*H → W+H≤5*Real.sqrt (W*H) →
      ∀ (q : Ideal GI) (χ : Ch q), q≠⊥ → 1< normI q → normI q≤(1+Real.log (W*H))^B →
        GoldenGauss.PrimitiveOnCongruenceKernels χ →
        ‖strictBoxLambdaChar o ht hn hW hH χ‖≤ K*(W*H)/(1+Real.log (W*H))^C

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzBilinearIdeal HinzTypeIIShells HinzTypeIIConductors HinzTypeIILogSaving
open scoped Classical BigOperators

set_option maxHeartbeats 1100000 in
noncomputable def switchPairIdeals (ξ : GZ) (x : ℝ) : Finset Id := (paperPairs ξ x).image pairIdeal

set_option maxHeartbeats 1100000 in
noncomputable def switchPairShell (ξ : GZ) (x : ℝ) (k : ℕ) : Finset Id :=
  (switchPairIdeals ξ x).filter (fun j=> bin j=k)

set_option maxHeartbeats 1100000 in
theorem switchPairIdeals_spec {ξ : GZ} {x : ℝ} (hx : 1< x) {j : Id}
    (hj : j∈switchPairIdeals ξ x) :
    j≠⊥ ∧ x^(13/30:ℝ)≤ normI j ∧ normI j< x^(2/3:ℝ) ∧
      Real.log x/3< Real.log (x/normI j) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨(pair_norm_lt hx hm).1,(paperPair_norm_power_band hx hm).1,
    (paperPair_norm_power_band hx hm).2,paperPair_log_third hx hm⟩

set_option maxHeartbeats 1100000 in
theorem switchPairBlock_whole {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hW : 0<σ r ξ) (hH : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {d : Id} (ψ : MulChar (GI ⧸ d) ℂ) :
    let x := σ r ξ*σ s ξ
    switchedCharSum ht hn ξ hW hH x ψ =
      switchPairBlock ht hn hW hH (switchPairIdeals ξ x) (fun b=>ψ (Ideal.Quotient.mk d b)) := by
  let x := σ r ξ*σ s ξ
  dsimp only
  unfold switchedCharSum switchPairBlock switchPairIdeals paperA₀
  refine Finset.sum_congr rfl (fun b hb=>?_ )
  rw [Finset.sum_image (pairIdeal_injOn hx),Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m hm=>?_ )
  by_cases h : pairIdeal m∣prin b <;> simp [rowWeight,h]

set_option maxHeartbeats 1100000 in
theorem switchPairBlock_split {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hW : 0< W) (hH : 0< H) (hx : 1< W*H)
    (χ : GI→ℂ) {K : ℕ} (hK : W*H<(2:ℝ)^K) :
    switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) χ =
      ∑ k∈Finset.range K,switchPairBlock ht hn hW hH (switchPairShell ξ (W*H) k) χ := by
  have hCover (j : Id) (hj : j∈switchPairIdeals ξ (W*H)) : bin j∈Finset.range K := by
    have h := switchPairIdeals_spec hx hj
    have he : (W*H)^(2/3:ℝ)≤ W*H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (show (2/3:ℝ)≤1 by norm_num)
    apply Finset.mem_range.mpr
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      ((bin_spec h.1).1.trans_lt ((h.2.2.1.trans_le he).trans hK))
  unfold switchPairBlock
  rw [Finset.sum_comm (s:=Finset.range K)]
  refine Finset.sum_congr rfl (fun n _=>?_ )
  exact (Finset.sum_fiberwise_of_maps_to hCover _).symm

set_option maxHeartbeats 1100000 in
noncomputable def switchHighConstant : ℝ := (3+1/Real.log 2)^2*6*HinzTypeIILogSaving.C^6

set_option maxHeartbeats 1100000 in
theorem switch_pair_modulus_block {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H P T : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (ξ : GZ) (hW : 0< W) (hH : 0< H) (hX : 1< W*H) (hLog : 3≤ Real.log (W*H))
    (hCube : 2≤(W*H)^(1/3:ℝ)) (hT : 0< T) (hTband : T^2≤(W*H)^(1/3:ℝ))
    (hPl : T≤ P) (hPh : P≤ Real.sqrt (W*H)/T) (hQ : (F.Q:ℝ)≤2*P)
    (hBand : ∀ i,P≤ HinzBilinearIdeal.absNorm F i) :
    (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) (char F p)‖) ≤
      (3+1/Real.log 2)*6*HinzTypeIILogSaving.C^6*(1+Real.log (W*H))^6*(W*H)/T := by
  let x := W*H
  let L := 1+Real.log x
  let cost := 6*HinzTypeIILogSaving.C^6*L^5*x/T
  have hx0 := zero_lt_one.trans hX
  have hcost : 0≤ cost := by
    have h1 := zero_le_one.trans const_bounds.1
    have h2 := Real.log_nonneg hX.le
    dsimp [cost,L,x]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX.le
  let I (k : ℕ) := switchPairShell ξ x k
  have hShell (k : ℕ) (j : Id) (hj : j∈I k) :
      j≠⊥ ∧ (2:ℝ)^(k+1)/2≤ normI j ∧ normI j≤(2:ℝ)^(k+1) ∧
      x^(13/30:ℝ)≤ normI j ∧ normI j< x^(2/3:ℝ) ∧ 1≤ Real.log (x/normI j) := by
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hj
    have h := switchPairIdeals_spec hX hI
    obtain ⟨hlo,hhi⟩ := bin_spec h.1
    rw [hk] at hlo hhi
    refine ⟨h.1,?_,hhi.le,h.2.1,h.2.2.1,?_⟩
    · rw [pow_succ]
      linarith
    · linarith [h.2.2.2]
  have hsub (k : ℕ) : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (I k) (char F p)‖)≤ cost := by
    by_cases hI : (I k).Nonempty
    · obtain ⟨j,hj⟩ := hI
      let M := (2:ℝ)^(k+1)
      have hM : 1≤ M := one_le_pow₀ (by norm_num)
      have hm := hShell k j hj
      have hMhi : M≤2*x^(2/3:ℝ) := by linarith [hm.2.1,hm.2.2.2.2.1]
      have hMlo : x^(1/3:ℝ)≤ M :=
        ((Real.rpow_le_rpow_of_exponent_le hX.le (show (1/3:ℝ)≤13/30 by norm_num)).trans hm.2.2.2.1).trans hm.2.2.1
      have hpow : x^(2/3:ℝ)*x^(1/3:ℝ)=x := by
        rw [←Real.rpow_add hx0,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
      have hMx : M≤ x := calc
        _ ≤ 2*x^(2/3:ℝ) := hMhi
        _ ≤ _ := ((mul_le_mul_of_nonneg_right hCube (Real.rpow_nonneg hx0.le (2/3:ℝ))).trans_eq
          ((mul_comm _ _).trans hpow))
      have hMT : M*T^2≤2*x := calc
        _ ≤ (2*x^(2/3:ℝ))*x^(1/3:ℝ) := mul_le_mul hMhi hTband (sq_nonneg _) (by positivity)
        _ = _ := by rw [mul_assoc,hpow]
      have hYT : x/M*T^2≤2*x := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (zero_lt_one.trans_le hM)).mpr
        have hh := mul_le_mul_of_nonneg_left (hTband.trans hMlo) hx0.le
        nlinarith
      exact switch_pair_block_high_conductor F ht hn hr hW hH hM hMx hT hPl hPh hQ hMT hYT hBand (I k)
        (fun j hj=> let h:=hShell k j hj;⟨h.1,h.2.1,h.2.2.1⟩)
        (fun j hj=>(hShell k j hj).2.2.2.2.2)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hI,switchPairBlock,Finset.sum_empty,
        Finset.sum_const_zero,norm_zero,mul_zero]
      exact hcost
  calc
    _ ≤ ∑ p : Index F,∑ k∈Finset.range K,(HinzBilinearIdeal.phi F p.1)⁻¹*
        ‖switchPairBlock ht hn hW hH (I k) (char F p)‖ := by
      refine Finset.sum_le_sum (fun p _=>?_ )
      rw [switchPairBlock_split ht hn ξ hW hH hX (char F p) hK,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold HinzBilinearIdeal.phi; positivity)
    _ = ∑ k∈Finset.range K,∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
        ‖switchPairBlock ht hn hW hH (I k) (char F p)‖ := Finset.sum_comm
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=> hsub k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hcost
    _ = _ := by dsimp [L,cost,x]; ring

set_option maxHeartbeats 1100000 in
theorem switch_pair_high_conductor_family {ι : Type*} [Fintype ι] (F : Family ι)
    {r s W H T : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (ξ : GZ) (hW : 0< W) (hH : 0< H) (hX : 1< W*H) (hLog : 3≤ Real.log (W*H))
    (hCube : 2≤(W*H)^(1/3:ℝ)) (hT : 1≤ T) (hTband : T^2≤(W*H)^(1/3:ℝ))
    (hBand : ∀ i,2*T≤ HinzBilinearIdeal.absNorm F i ∧ HinzBilinearIdeal.absNorm F i≤ Real.sqrt (W*H)/T) :
    (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ (W*H)) (char F p)‖) ≤
      switchHighConstant*(1+Real.log (W*H))^7*(W*H)/T := by
  let x := W*H
  let L := 1+Real.log x
  let cost := (3+1/Real.log 2)*6*HinzTypeIILogSaving.C^6*L^6*x/T
  have hT0 := zero_lt_one.trans_le hT
  have hcost : 0≤ cost := by
    have h1 := zero_le_one.trans const_bounds.1
    have h2 := Real.log_nonneg hX.le
    have h3 := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [cost,L,x]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hX.le
  let V (i : ι) := ∑ χ : ↥(F.J i),(HinzBilinearIdeal.phi F i)⁻¹*
      ‖switchPairBlock ht hn hW hH (switchPairIdeals ξ x) (char F ⟨i,χ⟩)‖
  have hsub (k : ℕ) : (∑ i∈qSet F k,V i)≤ cost := by
    by_cases hh : (qSet F k).Nonempty
    · obtain ⟨i,hi⟩ := hh
      let P := (2:ℝ)^k
      have hq {i : ι} (hi : i∈qSet F k) : P≤ HinzBilinearIdeal.absNorm F i ∧
          HinzBilinearIdeal.absNorm F i<2*P := by
        obtain ⟨h1,h2⟩ := qspec F k hi
        have h1' : (2:ℝ)^k≤(qNat F i:ℝ) := by exact_mod_cast h1
        have h2' : (qNat F i:ℝ)<(2:ℝ)^(k+1) := by exact_mod_cast h2
        rw [pow_succ,mul_comm] at h2'
        exact ⟨h1',h2'⟩
      have hp1 : T≤ P := by linarith [(hBand i).1,(hq hi).2]
      have hp2 : P≤ Real.sqrt x/T := (hq hi).1.trans (hBand i).2
      let G := subFamily F k
      have hGB (i : ↥(qSet F k)) : P≤ HinzBilinearIdeal.absNorm G i := (hq i.2).1
      have hQ : (G.Q:ℝ)≤2*P := by dsimp [G,subFamily,P]; push_cast; rw [pow_succ]; linarith
      have hG := switch_pair_modulus_block G ht hn hr ξ hW hH hX hLog hCube hT0 hTband hp1 hp2 hQ hGB
      rw [Fintype.sum_sigma] at hG
      exact (Finset.sum_coe_sort (qSet F k) V).symm.le.trans hG
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty]
      exact hcost
  have hCover (i : ι) (_ : i∈(Finset.univ:Finset ι)) : (qNat F i).log2∈Finset.range K := by
    have h0 : qNat F i≠0 := Int.natAbs_ne_zero.mpr (HinzBridge.norm_ne_zero (F.hd i))
    have hN : (qNat F i:ℝ)≤ x := (hBand i).2.trans ((div_le_self (Real.sqrt_nonneg _) hT).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hX.le)))
    apply Finset.mem_range.mpr
    exact (Nat.log2_lt h0).mpr (by exact_mod_cast hN.trans_lt hK)
  rw [Fintype.sum_sigma]
  change (∑ i,V i)≤_
  rw [←Finset.sum_fiberwise_of_maps_to hCover V]
  calc
    _ ≤ ∑ _k∈Finset.range K,cost := Finset.sum_le_sum (fun k _=> hsub k)
    _ = (K:ℝ)*cost := by simp
    _ ≤ ((3+1/Real.log 2)*L)*cost := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hcost
    _ = _ := by dsimp [cost,L,x,switchHighConstant]; ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open GoldenDirectSieve HinzBilinearIdeal
open GoldenModulus (GMod)
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def switchIdealGenerator (q : Ideal GI) : GI :=
  (inferInstance : q.IsPrincipal).principal.choose

theorem switchIdealGenerator_prin (q : Ideal GI) : prin (switchIdealGenerator q)=q :=
  (inferInstance : q.IsPrincipal).principal.choose_spec.symm

noncomputable def switchPrimitiveFamily (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤ Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) : Family ↥S where
  D q := switchIdealGenerator q
  hd q := by
    intro he
    have h := switchIdealGenerator_prin q
    rw [he] at h
    exact (hS q q.2) (h.symm.trans Ideal.span_singleton_zero)
  hdis q p hne hass := hne (Subtype.ext (by
    have h := Ideal.span_singleton_eq_span_singleton.mpr hass
    exact (switchIdealGenerator_prin q).symm.trans (h.trans (switchIdealGenerator_prin p))))
  Q := Q
  hQ := hQ
  hN q := by
    have h := hN q q.2
    rw [←switchIdealGenerator_prin q] at h
    change (Nat.card (GMod (switchIdealGenerator q)):ℝ)≤(Q:ℝ) at h
    rw [GoldenModulus.golden_quotient_card] at h
    have he : ((QuadraticAlgebra.norm (switchIdealGenerator q)).natAbs:ℚ)≤ Q := by exact_mod_cast h
    simpa only [Nat.cast_natAbs,Int.cast_abs] using he
  J q := prim (prin (switchIdealGenerator q))
  hJ q χ hχ := by
    exact (mem_prim (show prin (switchIdealGenerator q)≠⊥ by rw [switchIdealGenerator_prin]; exact hS q q.2) χ).mp hχ

theorem switchPrimitiveFamily_norm (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤ Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) (q : ↥S) :
    HinzBilinearIdeal.absNorm (switchPrimitiveFamily S hS Q hQ hN) q=normI (q:Ideal GI) := by
  rw [←switchIdealGenerator_prin q]
  change ((QuadraticAlgebra.norm (switchIdealGenerator q)).natAbs:ℝ)=Nat.card (GMod (switchIdealGenerator q))
  rw [GoldenModulus.golden_quotient_card]

theorem switchPrimitiveFamily_phi (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤ Q) (hN : ∀ q∈S,normI q≤(Q:ℝ)) (q : ↥S) :
    HinzBilinearIdeal.phi (switchPrimitiveFamily S hS Q hQ hN) q=(GoldenDirectSieve.phi (q:Ideal GI):ℝ) := by
  rw [←switchIdealGenerator_prin q]
  rfl

theorem switchPrimitiveFamily_sum (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥) (Q : ℚ) (hQ : 1≤ Q) (hN : ∀ q∈S,normI q≤(Q:ℝ))
    (g : ∀ q : Ideal GI,Ch q→ℝ) :
    let F := switchPrimitiveFamily S hS Q hQ hN
    (∑ p : Index F,g (prin (F.D p.1)) p.2.1)=∑ q∈S,∑ χ∈prim q,g q χ := by
  let F := switchPrimitiveFamily S hS Q hQ hN
  change (∑ p : Index F,g (prin (F.D p.1)) p.2.1)=_
  rw [Fintype.sum_sigma,←Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun q _=>?_ )
  change (∑ χ : ↥(prim (prin (switchIdealGenerator q))),g _ χ.1)=_
  rw [Finset.sum_coe_sort]
  exact congrArg (fun I : Ideal GI => ∑ χ∈prim I,g I χ) (switchIdealGenerator_prin q)

theorem switchPrimitive_card_le_phi {q : Ideal GI} (hq : q≠⊥) :
    (prim q).card≤ GoldenDirectSieve.phi q := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (Ch q) := Fintype.ofFinite _
  unfold GoldenDirectSieve.phi
  rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
  exact Finset.card_le_univ _

theorem switchPhi_le_norm {q : Ideal GI} (hq : q≠⊥) :
    (GoldenDirectSieve.phi q:ℝ)≤ normI q := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  unfold GoldenDirectSieve.phi normI
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzBilinearIdeal GoldenDirectSieve Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
theorem switch_pair_high_conductor_ideals {r s T : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤ Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤ T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ 2*T≤ normI q ∧ normI q≤ Real.sqrt (σ r ξ*σ s ξ)/T) :
    let x := σ r ξ*σ s ξ
    (∑ q∈S,(GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖))≤
      switchHighConstant*(1+Real.log x)^7*x/T := by
  let x := σ r ξ*σ s ξ
  let Q := (⌈x⌉₊:ℚ)
  have hQ : 1≤ Q := by dsimp [Q]; exact_mod_cast (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans hx))
  have hNS (q : Ideal GI) (hq : q∈S) : q≠⊥ := (hS q hq).1
  have hN (q : Ideal GI) (hq : q∈S) : normI q≤(Q:ℝ) := by
    exact ((hS q hq).2.2.trans ((div_le_self (Real.sqrt_nonneg _) hT).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx.le)))).trans (by dsimp [Q]; rw [Rat.cast_natCast]; exact Nat.le_ceil x)
  let F := switchPrimitiveFamily S hNS Q hQ hN
  have hB (i : ↥S) : 2*T≤ HinzBilinearIdeal.absNorm F i ∧
      HinzBilinearIdeal.absNorm F i≤ Real.sqrt x/T := by
    rw [switchPrimitiveFamily_norm]
    exact (hS i i.2).2
  have h := switch_pair_high_conductor_family F ht hn hr1 ξ hr hs hx hLog hCube hT hTband hB
  have hEq : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*
      ‖switchPairBlock ht hn hr hs (switchPairIdeals ξ x) (char F p)‖) =
      ∑ q∈S,(GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖) := by
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ p : Index F,(GoldenDirectSieve.phi (prin (F.D p.1)):ℝ)⁻¹*
          ‖switchedCharSum ht hn ξ hr hs x (q:=prin (F.D p.1)) p.2.1‖ := by
        refine Finset.sum_congr rfl (fun p _=>?_ )
        let ψ : Ch (prin (F.D p.1)) := p.2.1
        have hp : switchedCharSum ht hn ξ hr hs x ψ =
            switchPairBlock ht hn hr hs (switchPairIdeals ξ x) (char F p) :=
          switchPairBlock_whole ht hn ξ hr hs hx ψ
        exact congrArg (fun z : ℂ => (HinzBilinearIdeal.phi F p.1)⁻¹*‖z‖) hp.symm
      _ = _ := switchPrimitiveFamily_sum S hNS Q hQ hN
        (fun q ψ=>(GoldenDirectSieve.phi q:ℝ)⁻¹*‖switchedCharSum ht hn ξ hr hs x ψ‖)
  change _≤ switchHighConstant*(1+Real.log x)^7*x/T
  exact hEq ▸ h

set_option maxHeartbeats 1000000 in
theorem switch_pair_high_conductor_weighted_good {r s T V : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤ Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤ T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ 2*T≤ normI q ∧ normI q≤ Real.sqrt (σ r ξ*σ s ξ)/T)
    (hV : 0≤ V) (hWt : ∀ q∈S,GoldenDirectSieve.weight 3 q≤ V) :
    let x := σ r ξ*σ s ξ
    (∑ q∈S,(GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
      (∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖))≤
      V*(switchHighConstant*(1+Real.log x)^7*x/T) := by
  let x := σ r ξ*σ s ξ
  have h := switch_pair_high_conductor_ideals ht hn hr1 ξ hr hs hx hLog hCube hT hTband S hS
  calc
    _ ≤ ∑ q∈S,V*((GoldenDirectSieve.phi q:ℝ)⁻¹*(∑ ψ∈prim q,‖switchedCharSum ht hn ξ hr hs x ψ‖)) := by
      refine Finset.sum_le_sum (fun q hq=>?_ )
      rw [div_eq_mul_inv,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hWt q hq) (by positivity)
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h hV

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switch_row_weight_le_one {ξ b : GZ} {x : ℝ} (hx : 1< x)
    (hb : prin b≠⊥) (hN : normI (prin b)≤ x) {m : Pair} (hm : m∈paperPairs ξ x) :
    rowWeight x m b≤1 := by
  unfold rowWeight
  split_ifs with hd
  · have hL := pair_log_pos hx hm
    have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
    have heN : normI (prin b)=normI (pairIdeal m)*normI (quotI (prin b) (pairIdeal m)) :=
      (congrArg normI he).trans (normI_mul _ _)
    have hq : quotI (prin b) (pairIdeal m)≠⊥ := by
      intro h
      exact hb (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
    have hM := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
    have hB := (le_div_iff₀ hM).mpr (show normI (quotI (prin b) (pairIdeal m))*normI (pairIdeal m)≤ x by
      rw [mul_comm,←heN]; exact hN)
    apply (div_le_one hL).mpr
    exact (le_abs_self _).trans ((abs_lambdaI_le_log hq).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hq)) hB))
  · exact zero_le_one

set_option maxHeartbeats 900000 in
noncomputable def switchA0Max (x : ℝ) : ℝ := (Real.log x/Real.log 2)^2

set_option maxHeartbeats 900000 in
theorem switch_A0_pointwise {ξ b : GZ} {x : ℝ} (hx : 1< x)
    (hb : prin b≠⊥) (hN : normI (prin b)≤ x) :
    0≤ paperA₀ ξ x b ∧ paperA₀ ξ x b≤ switchA0Max x := by
  refine ⟨Finset.sum_nonneg (fun m hm=> rowWeight_nonneg hx hm b),?_⟩
  let A := (paperPairs ξ x).filter (fun m=> pairIdeal m∣prin b)
  let D := (normalizedFactors (prin b)).toFinset
  have hD (p : Id) (hp : Prime p) (hd : p∣prin b) : p∈D :=
    Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hb).mpr
      ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hd⟩)
  have hsub : A⊆D.product D := by
    intro m hm
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp,hq,_⟩ := (mem_paperPairs hx).mp h1
    exact Finset.mem_product.mpr
      ⟨hD _ hp ((dvd_mul_right _ _).trans h2),hD _ hq ((dvd_mul_left _ _).trans h2)⟩
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hCount : (D.card:ℝ)≤ Real.log x/Real.log 2 := by
    apply (le_div_iff₀ hL2).mpr
    calc
      _ = ∑ _p∈D,Real.log 2 := by simp
      _ ≤ ∑ p∈D,Real.log (normI p) := Finset.sum_le_sum (fun p hp=> by
        exact Real.log_le_log (by norm_num) (HinzBadPrimePowers.two_le_prime_norm
          (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp))))
      _ ≤ Real.log (normI (prin b)) := HinzImprimitiveError.prime_log_sum hb
      _ ≤ _ := Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hb)) hN
  have hs : paperA₀ ξ x b=∑ m∈A,rowWeight x m b := by
    unfold paperA₀
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _=>?_ )
    by_cases h : pairIdeal m∣prin b <;> simp [rowWeight,h]
  rw [hs]
  calc
    _ ≤ ∑ _m∈A,(1:ℝ) := Finset.sum_le_sum (fun m hm=> switch_row_weight_le_one hx hb hN (Finset.mem_filter.mp hm).1)
    _ = A.card := by simp
    _ ≤ (D.card:ℝ)^2 := by
      have h := Finset.card_le_card hsub
      change A.card≤(D×ˢD).card at h
      rw [Finset.card_product] at h
      simpa only [pow_two,Nat.cast_mul] using (show (A.card:ℝ)≤(D.card*D.card:ℕ) by exact_mod_cast h)
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hCount 2

set_option maxHeartbeats 900000 in
theorem switch_A0_strictBox_pointwise {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {b : GZ} (hb : b∈strictBox ht hn hr hs) :
    0≤ paperA₀ ξ (σ r ξ*σ s ξ) b ∧ paperA₀ ξ (σ r ξ*σ s ξ) b≤ switchA0Max (σ r ξ*σ s ξ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp hb
  have hb₀ : b≠0 := by rintro rfl; simp [σ] at h1
  have hN : normI (prin b)≤σ r ξ*σ s ξ := by
    rw [norm_prin ht hn h1.le h3.le]
    exact mul_le_mul h2.le h4.le h3.le hr.le
  exact switch_A0_pointwise hx (prin_ne hb₀) hN

set_option maxHeartbeats 900000 in
theorem switch_A0_box_energy {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox ht hn hr hs,(paperA₀ ξ x b)^2)≤(x+1)*(switchA0Max x)^2 := by
  let x := σ r ξ*σ s ξ
  let B := strictBox ht hn hr hs
  have hCard : (B.card:ℝ)≤ x+1 := by
    have h := rectangle_pack (L:=0) (V:=0) ht hn (W:=σ r ξ) (H:=σ s ξ) hr.le hs B (by
      intro b hb
      obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox ht hn hr hs).mp hb
      exact ⟨h1.le,by simpa using h2.le,h3.le,by simpa using h4.le⟩)
    have hh : (B.card:ℝ)≤(⌊x⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith [Nat.floor_le (zero_le_one.trans hx.le)]
  calc
    _ ≤ ∑ _b∈B,(switchA0Max x)^2 := Finset.sum_le_sum (fun b hb=>
      let h := switch_A0_strictBox_pointwise ht hn ξ hr hs hx hb
      pow_le_pow_left₀ h.1 h.2 2)
    _ = (B.card:ℝ)*(switchA0Max x)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)

set_option maxHeartbeats 900000 in
theorem switch_A0_restricted_energy {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz2 : z^2≤σ r ξ*σ s ξ) {e : Id}
    (he : e∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox ht hn hr hs with ¬IsCoprime (prin b) e,(paperA₀ ξ x b)^2)≤
      switchA0Max x*(20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(Real.log x/Real.log 2) := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := (strictBox ht hn hr hs).filter (fun b=>¬IsCoprime (prin b) e)
  have hB (b : GZ) (hb : b∈B) := switch_A0_strictBox_pointwise ht hn ξ hr hs hx (Finset.mem_filter.mp hb).1
  have he' := selberg_big_squarefree he
  have hN := (mem_selbergBigLevel.mp he).2.trans hz2
  have hω := (squarefree_omega_log_le he'.1 he'.2).trans
    (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one he'.1)) hN)
      (Real.log_nonneg (by norm_num)))
  have hM := principalNonunitMass_le ht hn hr1 ξ hr hs hx hz he
  calc
    _ ≤ ∑ b∈B,switchA0Max x*A b := Finset.sum_le_sum (fun b hb=> by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hB b hb).2 (hB b hb).1)
    _ = switchA0Max x*principalNonunitMass ht hn ξ hr hs x e := by
      change _=switchA0Max x*(∑ b∈B,A b)
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have hK : 0≤20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ) := by
        have hL := Real.log_nonneg hx.le
        have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
        positivity
      have hh := hM.trans (mul_le_mul_of_nonneg_left hω hK)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzBilinearIdeal HinzTypeIILogSaving HinzConductorMultiplicity
open scoped Classical BigOperators

set_option maxHeartbeats 1100000 in
noncomputable def switchLinearCharSum (E : Finset GI) (A : GI→ℂ) {q : Ideal GI} (χ : Ch q) : ℂ :=
  ∑ b∈E,A b*χ (Ideal.Quotient.mk q b)

set_option maxHeartbeats 1100000 in
noncomputable def switchWeightedPrimitiveMean (S : Finset (Ideal GI)) (E : Finset GI) (A : GI→ℂ) : ℝ :=
  ∑ q∈S,(GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
    (∑ χ∈prim q,‖switchLinearCharSum E A χ‖)

set_option maxHeartbeats 1100000 in
theorem switch_primitives_weighted_L2_band {r s W H ρ : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0< W) (hH : 0< H) (hx : 1≤ W*H) (hρ : 0≤ρ)
    (k : ℕ) (hP : (2:ℝ)^k≤ Real.sqrt (W*H))
    (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ GoldenDirectSieve.sf q ∧ (2:ℝ)^k≤ normI q ∧
      normI q≤2*(2:ℝ)^k ∧ normI q≤ W*H)
    (hWt : ∀ q∈S,(GoldenDirectSieve.weight 3 q)^2≤ρ*GoldenDirectSieve.weight 27 q)
    (E : Finset GI) (hE : E⊆strictBox ht hn hW hH) (A : GI→ℂ) :
    switchWeightedPrimitiveMean S E A≤
      Real.sqrt (ρ*4000000*(CΦ*(1+Real.log (W*H)))^27*(W*H)*(∑ b∈E,‖A b‖^2)) := by
  let x := W*H
  let P := (2:ℝ)^k
  let Q := (2:ℚ)^(k+1)
  let H0 := (CΦ*(1+Real.log x))^27
  let Wt (q : Ideal GI) := GoldenDirectSieve.weight 3 q
  let Φ (q : Ideal GI) : ℝ := GoldenDirectSieve.phi q
  let hNS (q : Ideal GI) (hq : q∈S) : q≠⊥ := (hS q hq).1
  have hQ : 1≤ Q := one_le_pow₀ (by norm_num)
  have hPQ : (Q:ℝ)=2*P := by dsimp [Q,P]; push_cast; rw [pow_succ,mul_comm]
  have hN (q : Ideal GI) (hq : q∈S) : normI q≤(Q:ℝ) := hPQ.symm ▸ (hS q hq).2.2.2.1
  let F := switchPrimitiveFamily S hNS Q hQ hN
  let B : Support r s :=
    { I := ⊤
      hI := top_ne_bot
      S := E
      hmem := by simp
      X:=W
      Y:=H
      hx:=hW
      hy:=hH
      o:=false
      inside:=by
        intro b hb
        obtain ⟨hr,hbr,hs,hbs⟩ := (mem_strictBox ht hn hW hH).mp (hE hb)
        exact ⟨hr,hs,hbr.le,hbs.le⟩ }
  have hP0 : 0< P := by dsimp [P]; positivity
  have hK : sieveK F B ≤ 2000000*x := by
    have h₂ : P^2≤ x := (Real.le_sqrt hP0.le (show 0≤ x from zero_le_one.trans hx)).mp hP
    have hq : (F.Q:ℝ) = 2*P := hPQ
    have hA : B.I = ⊤ := rfl
    have hB : B.X * B.Y = x := rfl
    have hx' : 1 ≤ x := hx
    have hc := (Nat.ceil_lt_add_one (show 0≤50*x by linarith)).le
    have hmax : (((max 1 ⌈50*x⌉₊:ℕ):ℝ)) ≤ 50*x+1 := by
      rw [Nat.cast_max,Nat.cast_one]
      exact max_le (by linarith) hc
    have hone : (Nat.card (GI ⧸ (⊤:Ideal GI)):ℝ)=1 := by simp
    unfold sieveK
    rw [hA,hone,div_one,mul_assoc 50,hB,hq]
    linarith only [h₂,hmax,hx']
  let Z := S.sigma prim
  let w (p : (q:Ideal GI)×Ch q) := (Φ p.1)⁻¹
  let u (p : (q:Ideal GI)×Ch q) : ℂ := (Wt p.1:ℝ)
  let v (p : (q:Ideal GI)×Ch q) := switchLinearCharSum E A p.2
  let En := ∑ b∈E,‖A b‖^2
  have hNon (p : (q:Ideal GI)×Ch q) : 0≤ w p := by dsimp [w,Φ]; positivity
  have hU : (∑ p∈Z,w p*‖u p‖^2)≤ρ*(2*P)*H0 := by
    have hrow (q : Ideal GI) (hq : q∈S) : (∑ χ∈prim q,(Φ q)⁻¹*‖(Wt q:ℂ)‖^2)≤
        ρ*(2*P)*(GoldenDirectSieve.weight 27 q/(Φ q)) := by
      have hφ : 0<Φ q := by dsimp [Φ]; exact_mod_cast GoldenDirectSieve.phi_pos (hNS q hq)
      have hCard : ((prim q).card:ℝ)≤Φ q := by dsimp [Φ]; exact_mod_cast switchPrimitive_card_le_phi (hNS q hq)
      have hφP : Φ q≤2*P := (switchPhi_le_norm (hNS q hq)).trans (hS q hq).2.2.2.1
      have hWq : 0≤ Wt q := by dsimp [Wt,GoldenDirectSieve.weight]; positivity
      calc
        _ = (prim q).card*((Φ q)⁻¹*(Wt q)^2) := by simp [abs_of_nonneg hWq]
        _ ≤ (Wt q)^2 := by
          have h := mul_le_mul_of_nonneg_right hCard (mul_nonneg (inv_nonneg.mpr hφ.le) (sq_nonneg (Wt q)))
          exact h.trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ hφ.ne',one_mul])
        _ ≤ ρ*GoldenDirectSieve.weight 27 q := hWt q hq
        _ ≤ _ := by
          have hh : GoldenDirectSieve.weight 27 q≤(2*P)*(GoldenDirectSieve.weight 27 q/Φ q) := by
            rw [←mul_div_assoc]
            apply (le_div_iff₀ hφ).mpr
            rw [mul_comm (GoldenDirectSieve.weight 27 q)]
            exact mul_le_mul_of_nonneg_right hφP (by unfold GoldenDirectSieve.weight; positivity)
          exact (mul_le_mul_of_nonneg_left hh hρ).trans_eq (by ring)
    have hSub : S⊆GoldenDirectSieve.sfBounded x := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨(mem_bounded (zero_le_one.trans hx)).mpr
        ⟨hNS q hq,(hS q hq).2.2.2.2⟩,(hS q hq).2.1⟩
    rw [Finset.sum_sigma S prim (fun p=> w p*‖u p‖^2)]
    calc
      _ ≤ ∑ q∈S,ρ*(2*P)*(GoldenDirectSieve.weight 27 q/(Φ q)) := Finset.sum_le_sum hrow
      _ = ρ*(2*P)*(∑ q∈S,GoldenDirectSieve.weight 27 q/(Φ q)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hSub
        (fun q _ _=> by dsimp [Φ,GoldenDirectSieve.weight]; positivity)).trans
        (sf_totient_color_log ht hn hr hx (m:=27) (by norm_num))) (by positivity)
  have hV : (∑ p∈Z,w p*‖v p‖^2)≤(2000000*x)*En/P := by
    have hF := ideal_linear F ht hn hr B A
    have hf (p : Index F) :
        (P*(HinzBilinearIdeal.phi F p.1)⁻¹)*‖∑ b∈B.S,A b*char F p b‖^2 ≤
          HinzBilinearIdeal.weight F p*‖∑ b∈B.S,A b*char F p b‖^2 := by
      have hs : P≤ HinzBilinearIdeal.absNorm F p.1 := by
        rw [switchPrimitiveFamily_norm]
        exact (hS p.1 p.1.2).2.2.1
      unfold HinzBilinearIdeal.weight
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by unfold HinzBilinearIdeal.phi; positivity)) (sq_nonneg _)
    have hform : (∑ p : Index F,(HinzBilinearIdeal.phi F p.1)⁻¹*‖∑ b∈B.S,A b*char F p b‖^2)=
        ∑ p∈Z,w p*‖v p‖^2 := by
      rw [Finset.sum_sigma S prim (fun p=> w p*‖v p‖^2)]
      exact switchPrimitiveFamily_sum S hNS Q hQ hN
        (fun q ψ=>(Φ q)⁻¹*‖switchLinearCharSum E A ψ‖^2)
    rw [←hform]
    apply (le_div_iff₀ hP0).mpr
    calc
      _ = ∑ p : Index F,(P*(HinzBilinearIdeal.phi F p.1)⁻¹)*‖∑ b∈B.S,A b*char F p b‖^2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun p _=> by ring)
      _ ≤ _ := (Finset.sum_le_sum (fun p _=> hf p)).trans
        (hF.trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg (fun b _=> sq_nonneg _))))
  have hCS := HinzBilinearAux.weighted_CS Z w (fun p _=> hNon p) u v hU hV
  have hEq : switchWeightedPrimitiveMean S E A = ∑ p∈Z,w p*‖u p‖*‖v p‖ := by
    rw [Finset.sum_sigma S prim (fun p=> w p*‖u p‖*‖v p‖)]
    unfold switchWeightedPrimitiveMean
    refine Finset.sum_congr rfl (fun q _=>?_ )
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ψ _=>?_ )
    have hWt0 : 0≤ Wt q := by dsimp [Wt,GoldenDirectSieve.weight]; positivity
    dsimp only [w,u,v]
    rw [Complex.norm_of_nonneg hWt0]
    dsimp [Wt,Φ]
    ring
  rw [hEq]
  refine hCS.trans_eq ?_
  have hH : 0≤ H0 := by
    have hL := Real.log_nonneg hx
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [H0,CΦ,x]
    positivity
  rw [←Real.sqrt_mul (by positivity : 0≤ρ*(2*P)*H0)]
  congr 1
  field_simp [hP0.ne']
  ring

set_option maxHeartbeats 1100000 in
theorem switch_primitives_weighted_L2 {r s W H ρ : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hW : 0< W) (hH : 0< H) (hx : 1≤ W*H) (hρ : 0≤ρ)
    (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ GoldenDirectSieve.sf q ∧ normI q≤ Real.sqrt (W*H))
    (hWt : ∀ q∈S,(GoldenDirectSieve.weight 3 q)^2≤ρ*GoldenDirectSieve.weight 27 q)
    (E : Finset GI) (hE : E⊆strictBox ht hn hW hH) (A : GI→ℂ) :
    switchWeightedPrimitiveMean S E A≤
      ((3+1/Real.log 2)*(1+Real.log (W*H)))*
        Real.sqrt (ρ*4000000*(CΦ*(1+Real.log (W*H)))^27*(W*H)*(∑ b∈E,‖A b‖^2)) := by
  let x := W*H
  let L := 1+Real.log x
  let f (q : Ideal GI) := (GoldenDirectSieve.weight 3 q/(GoldenDirectSieve.phi q:ℝ))*
    (∑ χ∈prim q,‖switchLinearCharSum E A χ‖)
  let D (i : ℕ) := S.filter (fun q=> HinzTypeIIShells.bin q=i)
  let C := Real.sqrt (ρ*4000000*(CΦ*L)^27*x*(∑ b∈E,‖A b‖^2))
  have hC : 0≤ C := Real.sqrt_nonneg _
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx
  have hCover (q : Ideal GI) (hq : q∈S) : HinzTypeIIShells.bin q∈Finset.range K := by
    have hh := HinzTypeIIShells.bin_spec (hS q hq).1
    apply Finset.mem_range.mpr
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      (hh.1.trans_lt (((hS q hq).2.2.trans hsqrt).trans_lt hK))
  have hBound (i : ℕ) : ∑ q∈D i,f q≤ C := by
    by_cases h : (D i).Nonempty
    · obtain ⟨q,hq⟩ := h
      obtain ⟨hqS,hbin⟩ := Finset.mem_filter.mp hq
      have hp := (HinzTypeIIShells.bin_spec (hS q hqS).1).1
      rw [hbin] at hp
      have hi (d : Ideal GI) (hd : d∈D i) :
          d≠⊥ ∧ GoldenDirectSieve.sf d ∧ (2:ℝ)^i≤ normI d ∧ normI d≤2*(2:ℝ)^i ∧ normI d≤ x := by
        obtain ⟨hdS,hdBin⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd0,hds,hdN⟩ := hS d hdS
        obtain ⟨hlo,hhi⟩ := HinzTypeIIShells.bin_spec hd0
        rw [hdBin,pow_succ,mul_comm] at hhi
        rw [hdBin] at hlo
        exact ⟨hd0,hds,hlo,hhi.le,hdN.trans hsqrt⟩
      exact switch_primitives_weighted_L2_band ht hn hr hW hH hx hρ i (hp.trans (hS q hqS).2.2)
        (D i) hi (fun q hq=> hWt q (Finset.mem_filter.mp hq).1) E hE A
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      exact hC
  change (∑ q∈S,f q)≤((3+1/Real.log 2)*L)*C
  rw [←Finset.sum_fiberwise_of_maps_to hCover f]
  calc
    _ ≤ ∑ _i∈Finset.range K,C := Finset.sum_le_sum (fun i _=> hBound i)
    _ = (K:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith only [hK']) hC

set_option maxHeartbeats 1100000 in
theorem squared_switch_weight_le_27 (q : Ideal GI) :
    (GoldenDirectSieve.weight 3 q)^2≤ GoldenDirectSieve.weight 27 q := by
  unfold GoldenDirectSieve.weight
  rw [←pow_mul,show GoldenDirectSieve.omegaI q*2 = 2*GoldenDirectSieve.omegaI q by omega, pow_mul]
  norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

set_option maxHeartbeats 1100000 in
theorem squared_switch_weight_truncation {L : ℝ} (hL : 0< L) (B : ℕ) {q : Ideal GI}
    (hq : L^B≤ GoldenDirectSieve.weight 3 q) :
    (GoldenDirectSieve.weight 3 q)^2≤(L^B)⁻¹*GoldenDirectSieve.weight 27 q := by
  have hP := pow_pos hL B
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ hP).mpr
  calc
    _ ≤ (GoldenDirectSieve.weight 3 q)^2*GoldenDirectSieve.weight 3 q :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by
      unfold GoldenDirectSieve.weight
      rw [←pow_succ,←pow_mul,show GoldenDirectSieve.omegaI q*3=3*GoldenDirectSieve.omegaI q by omega,pow_mul]
      norm_num

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzConductorMultiplicity GoldenDirectSieve
open scoped Classical BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
noncomputable def switchL2Envelope (x ρ E : ℝ) : ℝ :=
  ((3+1/Real.log 2)*(1+Real.log x))*Real.sqrt (ρ*4000000*(CΦ*(1+Real.log x))^27*x*E)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
theorem switchL2Envelope_nonneg {x : ℝ} (hx : 1≤ x) (ρ E : ℝ) :
    0≤ switchL2Envelope x ρ E := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hL := Real.log_nonneg hx
  unfold switchL2Envelope
  positivity

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
theorem switchL2Envelope_mono {x ρ E e : ℝ} (hx : 1≤ x) (hρ : 0≤ρ) (he : e≤ E) :
    switchL2Envelope x ρ e≤ switchL2Envelope x ρ E := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hL := Real.log_nonneg hx
  unfold switchL2Envelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  unfold CΦ
  exact mul_le_mul_of_nonneg_left he (by positivity)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
noncomputable def switchedLowPrimitiveMean {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x Q T : ℝ) : ℝ :=
  ∑ d∈((conductors Q).filter sf) with normI d<2*T,
    (weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
noncomputable def switchRestrictedEnergyCap (x : ℝ) : ℝ :=
  switchA0Max x*(20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(Real.log x/Real.log 2)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
theorem switched_sigma_four_low_reduction {r s T : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤ Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤ T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (z : ℝ) (hz : 1≤ z) (hz1 : z≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (hz2 : z^2≤ Real.sqrt (σ r ξ*σ s ξ)/T) (B : ℕ) :
    let x := σ r ξ*σ s ξ
    let L := 1+Real.log x
    let Q := z^2
    let H := (CΦ*(1+Real.log Q))^3
    paperSigmaFourCombined ht hn ξ hr hs x z ≤
      H*(switchedLowPrimitiveMean ht hn ξ hr hs x Q T +
        L^B*(switchHighConstant*L^7*x/T) +
        switchL2Envelope x (L^B)⁻¹ ((x+1)*(switchA0Max x)^2)) +
      H*switchL2Envelope x 1 (switchRestrictedEnergyCap x) := by
  let x := σ r ξ*σ s ξ
  let L := 1+Real.log x
  let Q := z^2
  let H := (CΦ*(1+Real.log Q))^3
  let S := (conductors Q).filter sf
  let low := S.filter (fun d=> normI d<2*T)
  let high := S.filter (fun d=>¬normI d<2*T)
  let good := high.filter (fun d=> weight 3 d≤ L^B)
  let bad := high.filter (fun d=>¬weight 3 d≤ L^B)
  let f (d : Ideal GI) := (weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖)
  let A (β : GI) : ℂ := paperA₀ ξ x β
  let Box := strictBox ht hn hr hs
  have hL : 0< L := by
    dsimp [L]; linarith [Real.log_nonneg hx.le]
  have hLQ : 1≤ Q := one_le_pow₀ hz
  have hQ0 := zero_le_one.trans hLQ
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hx.le)
  have hQ : Q≤ Real.sqrt x := hz2.trans (div_le_self (Real.sqrt_nonneg _) hT)
  have hH : 0≤ H := by
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hLg := Real.log_nonneg hLQ
    dsimp [H,CΦ]
    positivity
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ sf q ∧ normI q≤ Real.sqrt x := by
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨h0,hN⟩ := (mem_bounded hQ0).mp (Finset.mem_filter.mp hd).1
    exact ⟨h0,hs,hN.trans hQ⟩
  have hGood : (∑ q∈good,f q)≤ L^B*(switchHighConstant*L^7*x/T) := by
    apply switch_pair_high_conductor_weighted_good ht hn hr1 ξ hr hs hx hLog hCube hT hTband good
    · intro q hq
      obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hN⟩ := Finset.mem_filter.mp hq
      exact ⟨(hS q hq).1,le_of_not_gt hN,
        (((mem_bounded hQ0).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2).trans hz2⟩
    · exact pow_nonneg hL.le _
    · exact fun q hq=>(Finset.mem_filter.mp hq).2
  have hBad : (∑ q∈bad,f q)≤ switchL2Envelope x (L^B)⁻¹ ((x+1)*(switchA0Max x)^2) := by
    have hB := switch_primitives_weighted_L2 ht hn hr1 hr hs hx.le (inv_nonneg.mpr (pow_nonneg hL.le B)) bad
      (fun q hq=> hS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq=> squared_switch_weight_truncation hL B (le_of_not_ge (Finset.mem_filter.mp hq).2))
      Box (by exact fun _ h=> h) A
    change (∑ q∈bad,f q)≤ switchL2Envelope x (L^B)⁻¹ (∑ b∈Box,‖A b‖^2) at hB
    refine hB.trans (switchL2Envelope_mono hx.le (inv_nonneg.mpr (pow_nonneg hL.le B)) ?_)
    simp only [A,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact switch_A0_box_energy ht hn ξ hr hs hx
  have hMain : switchedPrimitiveMean ht hn ξ hr hs x Q≤
      switchedLowPrimitiveMean ht hn ξ hr hs x Q T +
        L^B*(switchHighConstant*L^7*x/T)+
        switchL2Envelope x (L^B)⁻¹ ((x+1)*(switchA0Max x)^2) := by
    change (∑ q∈S,f q)≤_
    rw [←Finset.sum_filter_add_sum_filter_not S (fun q=> normI q<2*T)]
    change (∑ q∈low,f q)+(∑ q∈high,f q)≤_
    rw [←Finset.sum_filter_add_sum_filter_not high (fun q=> weight 3 q≤ L^B)]
    change (∑ q∈low,f q)+((∑ q∈good,f q)+(∑ q∈bad,f q))≤_
    rw [←add_assoc]
    exact add_le_add (add_le_add le_rfl hGood) hBad
  have hRes (e : HinzDivisorMoment.Id) (he : e∈selbergBigLevel ξ z) :
      switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e≤ switchL2Envelope x 1 (switchRestrictedEnergyCap x) := by
    let E := Box.filter (fun b=>¬IsCoprime (prin b) e)
    have hh := switch_primitives_weighted_L2 ht hn hr1 hr hs hx.le zero_le_one S hS
      (fun q _=> by simpa only [one_mul] using squared_switch_weight_le_27 q) E
      (Finset.filter_subset _ _) A
    change switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e≤ switchL2Envelope x 1 (∑ b∈E,‖A b‖^2) at hh
    refine hh.trans (switchL2Envelope_mono hx.le zero_le_one ?_)
    simp only [E,A,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact switch_A0_restricted_energy ht hn hr1 ξ hr hs hx hz1 (hQ.trans hsqrt) he
  have hSub : selbergBigLevel ξ z ⊆ sfBounded Q := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(mem_bounded hQ0).mpr
      ⟨(selberg_big_squarefree hq).1,(mem_selbergBigLevel.mp hq).2⟩,(selberg_big_squarefree hq).2⟩
  have hSum : (∑ q∈selbergBigLevel ξ z,weight 3 q/(phi q:ℝ))≤ H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _=> by unfold weight; positivity)).trans
      (sf_totient_color_log ht hn hr1 hLQ (m:=3) (by norm_num))
  let R := switchL2Envelope x 1 (switchRestrictedEnergyCap x)
  let w (e : HinzDivisorMoment.Id) := weight 3 e/(phi e:ℝ)
  have hR₀ : (∑ e∈selbergBigLevel ξ z,w e*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e)≤
      (∑ e∈selbergBigLevel ξ z,w e*R) := by
    refine Finset.sum_le_sum fun e he=> mul_le_mul_of_nonneg_left (hRes e he) ?_
    dsimp [w,weight]; positivity
  have hR : (∑ e∈selbergBigLevel ξ z,w e*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e)≤ H*R := by
    rw [←Finset.sum_mul] at hR₀
    exact hR₀.trans (mul_le_mul_of_nonneg_right hSum (switchL2Envelope_nonneg hx.le _ _))
  exact (switched_sigma_four_primitive_reduction ht hn hr1 ξ hr hs z hz).trans
    (add_le_add (mul_le_mul_of_nonneg_left hMain hH) hR)

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzConductorMultiplicity GoldenDirectSieve
open scoped Classical BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
def SwitchLowLambdaInput : Prop :=
  ∃ K X : ℝ, 0< K ∧ 1≤ X ∧
    ∀ (o : Bool) {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2), 3<r →
      ∀ (hW : 0< W) (hH : 0< H), X≤ W*H → W+H≤5*Real.sqrt (W*H) →
      ∀ (q : Ideal GI) (χ : Ch q), q≠⊥ → 1< normI q → normI q≤(1+Real.log (W*H))^65 →
        GoldenGauss.PrimitiveOnCongruenceKernels χ →
        ‖strictBoxLambdaChar o ht hn hW hH χ‖≤ K*(W*H)/(1+Real.log (W*H))^80

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
theorem switchLowLambdaInput_of_SW (h : SwitchPrimitiveLambdaSW) : SwitchLowLambdaInput :=
  h 65 80

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
theorem switch_low_primitive_mean_of_input (sw : SwitchLowLambdaInput)
    {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) :
    ∃ C X : ℝ, 0< C ∧ 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      let L := 1+Real.log x
      X≤ x → ∀ Q : ℝ, 1≤ Q → Q≤ x →
      switchedLowPrimitiveMean ht hn ξ hr hs x Q (L^64)≤ C*x/L^13 := by
  obtain ⟨K,Y₀,hK,hY₀,hSW⟩ := sw
  obtain ⟨B,hB,hPair⟩ := paper_lemma_five_tight ht hn hr1
  let X := max B (max (Y₀^3) (Real.exp (6*(3:ℝ)^64)))
  let C := 2*K*(3:ℝ)^80*CΦ^3
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hC : 0< C := by dsimp [C,CΦ]; positivity
  refine ⟨C,X,hC,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x L hx Q hQ hQx
  have hBX : B≤ X := le_max_left B _
  have hB' : B≤ x := hBX.trans hx
  have hx1 := hB.trans_le hB'
  have hx0 := zero_lt_one.trans hx1
  have hL : 1≤ L := by dsimp [L]; linarith [Real.log_nonneg hx1.le]
  have hL0 := zero_lt_one.trans_le hL
  have hyX : Y₀^3≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hY : Y₀≤ x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hY₀) 3) hyX
      (show 0≤(1:ℝ)/3 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hY₀)] at h
    norm_num [Real.rpow_one] at h
    exact h
  have hLbig : 6*(3:ℝ)^64≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hLog : 1≤ Real.log x := by
    have hh : (1:ℝ)≤3^64 := one_le_pow₀ (by norm_num)
    linarith
  have hpB : paperPairNormSum ξ x≤1 :=
    (hPair x hB' ξ).le.trans (div_le_self (by norm_num) hLog |>.trans (by norm_num))
  let S := ((conductors Q).filter sf).filter (fun d=> normI d<2*L^64)
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ 1< normI q ∧ normI q≤ Q ∧ sf q ∧ normI q<2*L^64 := by
    obtain ⟨hq,hτ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq,hSf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq,hN1⟩ := Finset.mem_filter.mp hq
    obtain ⟨h0,hN⟩ := (mem_bounded (zero_le_one.trans hQ)).mp hq
    exact ⟨h0,hN1,hN,hSf,hτ⟩
  let c := K*(3:ℝ)^80*x/L^80
  have hc : 0≤ c := by dsimp [c]; positivity
  have hRow (q : Ideal GI) (hq : q∈S) (χ : Ch q) (hχ : χ∈prim q) :
      ‖switchedCharSum ht hn ξ hr hs x χ‖≤ c := by
    obtain ⟨hq0,hq1,hqQ,_,hqT⟩ := hS q hq
    have hprim := (mem_prim hq0 χ).mp hχ
    let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq0
    unfold switchedCharSum paperA₀
    simp_rw [Complex.ofReal_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ m∈paperPairs ξ x,K*((3:ℝ)^80)*(x/L^80)*
           (1/(normI m.1*normI m.2*Real.log (x/normI (pairIdeal m)))) := by
        refine Finset.sum_le_sum (fun m hm=>?_ )
        have hi := (pair_norm_lt hx1 hm).1
        obtain ⟨a,ha,hAr,hAs,hArea,hBal⟩ :=
          exists_quotient_balanced_generator ht hn hr1 hr hs (pairIdeal m) hi
        let Y := x/normI (pairIdeal m)
        let LY := 1+Real.log Y
        have hY1 : Y₀≤ Y := hY.trans (paperPair_quotient_area_lower hx1 hm).le
        have hLY0 : 0< LY := by dsimp [LY]; linarith [Real.log_nonneg (hY₀.trans hY1)]
        have hLY : L≤3*LY := by
          dsimp [L,LY,Y]
          linarith [paperPair_log_third hx1 hm]
        have hBig : 2*(3:ℝ)^64≤ LY := by
          dsimp [LY,Y]
          linarith [paperPair_log_third hx1 hm]
        have hQ' : normI q≤ LY^65 := by
          calc
            _ ≤ 2*L^64 := hqT.le
            _ ≤ 2*(3*LY)^64 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hL0.le hLY _) (by norm_num)
            _ = (2*3^64)*LY^64 := by rw [mul_pow,mul_assoc]
            _ ≤ LY^65 := by
              exact (mul_le_mul_of_nonneg_right hBig (pow_nonneg hLY0.le 64)).trans_eq (by
                calc LY*LY^64 = LY^64*LY := mul_comm _ _
                     _ = LY^65 := (pow_succ LY 64).symm)
        have hsw := hSW (orient false (σ s a)) ht hn hr1 (div_pos hr hAr) (div_pos hs hAs) (hArea ▸ hY1) (hArea ▸ hBal)
          q χ hq0 hq1 (hArea ▸ hQ') hprim
        rw [hArea] at hsw
        have hlog := pair_log_pos hx1 hm
        have hPow : L^80≤3^80*LY^80 := (pow_le_pow_left₀ hL0.le hLY _).trans_eq (mul_pow _ _ _)
        have hSW' : ‖strictBoxLambdaChar (orient false (σ s a)) ht hn (div_pos hr hAr) (div_pos hs hAs) χ‖≤ K*(3:ℝ)^80*Y/L^80 := by
          apply hsw.trans
          apply (div_le_div_iff₀ (pow_pos hLY0 _) (pow_pos hL0 _)).mpr
          have he := mul_le_mul_of_nonneg_left hPow (mul_nonneg hK.le (zero_le_one.trans (hY₀.trans hY1)))
          convert he using 1
          ring
        rw [switched_twisted_row_quotient ht hn ξ hr hs x m a hi ha hAr hAs χ]
        rw [norm_div,norm_mul,Complex.norm_of_nonneg hlog.le]
        have hprod : ‖χ (Ideal.Quotient.mk q a)‖*
            ‖strictBoxLambdaChar (orient false (σ s a)) ht hn (div_pos hr hAr) (div_pos hs hAs) χ‖≤ K*(3:ℝ)^80*Y/L^80 :=
          (mul_le_of_le_one_left (norm_nonneg _) (HinzImprimitiveError.norm_char_le_one χ _)).trans hSW'
        refine (div_le_div_of_nonneg_right hprod hlog.le).trans_eq ?_
        dsimp [Y]
        rw [normI_mul]
        ring
      _ = c*paperPairNormSum ξ x := by unfold paperPairNormSum c; rw [Finset.mul_sum]; ring_nf
      _ ≤ _ := mul_le_of_le_one_right hc hpB
  have hTot : (∑ q∈S,weight 3 q)≤(2*L^64)*(CΦ*L)^3 := by
    have hSub : S⊆sfBounded x := by
      intro q hq
      obtain ⟨h0,_,hN,hSf,_⟩ := hS q hq
      exact Finset.mem_filter.mpr ⟨(mem_bounded hx0.le).mpr ⟨h0,hN.trans hQx⟩,hSf⟩
    calc
      _ ≤ ∑ q∈S,(2*L^64)*(weight 3 q/(phi q:ℝ)) := Finset.sum_le_sum (fun q hq=> by
        have hq0 := (hS q hq).1
        have hphi : 0<(phi q:ℝ) := by exact_mod_cast phi_pos hq0
        rw [←mul_div_assoc]
        apply (le_div_iff₀ hphi).mpr
        rw [mul_comm (weight 3 q)]
        exact mul_le_mul_of_nonneg_right ((switchPhi_le_norm hq0).trans (hS q hq).2.2.2.2.le)
          (by unfold weight; positivity))
      _ = (2*L^64)*(∑ q∈S,weight 3 q/(phi q:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _=> by unfold weight; positivity)).trans
          (sf_totient_color_log ht hn hr1 hx1.le (m:=3) (by norm_num))) (by positivity)
  change (∑ q∈S,(weight 3 q/(phi q:ℝ))*(∑ χ∈prim q,‖switchedCharSum ht hn ξ hr hs x χ‖))≤_
  calc
    _ ≤ ∑ q∈S,weight 3 q*c := by
      refine Finset.sum_le_sum (fun q hq=>?_ )
      rw [div_mul_eq_mul_div,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
      have hq0 := (hS q hq).1
      apply (div_le_iff₀ (show 0<(phi q:ℝ) by exact_mod_cast phi_pos hq0)).mpr
      calc
        _ ≤ ∑ χ∈prim q,c := Finset.sum_le_sum (hRow q hq)
        _ = (prim q).card*c := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast switchPrimitive_card_le_phi hq0) hc |>.trans_eq (mul_comm _ _)
    _ = (∑ q∈S,weight 3 q)*c := by rw [Finset.sum_mul]
    _ ≤ ((2*L^64)*(CΦ*L)^3)*c := mul_le_mul_of_nonneg_right hTot hc
    _ = _ := by
      dsimp [C,c]
      have h : L^80=L^64*L^3*L^13 := by rw [←pow_add,←pow_add]
      rw [h]
      field_simp [hL0.ne']

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open HinzConductorMultiplicity
open scoped Classical BigOperators Topology
open Filter

set_option maxHeartbeats 900000 in
noncomputable def switchHeavyConstant : ℝ :=
  (3+1/Real.log 2)*Real.sqrt (8000000*CΦ^27/(Real.log 2)^4)

set_option maxHeartbeats 900000 in
noncomputable def switchDeletedConstant : ℝ :=
  (3+1/Real.log 2)*Real.sqrt (80000000*CΦ^27*(3+1/Real.log 2)/(Real.log 2)^3)

set_option maxHeartbeats 900000 in
theorem switchHeavyConstant_pos : 0< switchHeavyConstant := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold switchHeavyConstant CΦ
  positivity

set_option maxHeartbeats 900000 in
theorem switchDeletedConstant_pos : 0< switchDeletedConstant := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold switchDeletedConstant CΦ
  positivity

set_option maxHeartbeats 900000 in
theorem switch_heavy_L2_budget {x : ℝ} (hx : 1≤ x) :
    let L := 1+Real.log x
    switchL2Envelope x (L^50)⁻¹ ((x+1)*(switchA0Max x)^2)≤ switchHeavyConstant*x/L^8 := by
  let L := 1+Real.log x
  let D := Real.log 2
  let K := 8000000*CΦ^27/D^4
  have hD : 0< D := Real.log_pos (by norm_num)
  have hLog := Real.log_nonneg hx
  have hL : 1≤ L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL
  have hK : 0< K := by dsimp [K,CΦ]; positivity
  have hX := zero_lt_one.trans_le hx
  have hA : (switchA0Max x)^2≤ L^4/D^4 := by
    unfold switchA0Max
    rw [←pow_mul,div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hLog (by dsimp [L]; linarith) _) (pow_nonneg hD.le _)
  have hre : (L^50)⁻¹*4000000*(CΦ*L)^27*x*((x+1)*(switchA0Max x)^2) ≤ K*(x/L^9)^2 := by
    calc
      _ ≤ (L^50)⁻¹*4000000*(CΦ*L)^27*x*((2*x)*(L^4/D^4)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul (by linarith) hA (sq_nonneg _) (by positivity)
        · unfold CΦ; positivity
      _ = K*x^2/L^19 := by
        dsimp [K]
        rw [mul_pow]
        have h : L^50=L^27*L^4*L^19 := by rw [←pow_add,←pow_add]
        rw [h]
        field_simp [hL0.ne',hD.ne']; ring
      _ ≤ K*x^2/L^18 := div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
        (pow_le_pow_right₀ hL (by norm_num))
      _ = _ := by rw [div_pow,←pow_mul]; ring
  have hS : Real.sqrt ((L^50)⁻¹*4000000*(CΦ*L)^27*x*((x+1)*(switchA0Max x)^2))≤
      Real.sqrt K*(x/L^9) := by
    have h := Real.sqrt_le_sqrt hre
    rwa [Real.sqrt_mul hK.le,Real.sqrt_sq (by positivity : 0≤ x/L^9)] at h
  change ((3+1/D)*L)*_ ≤ _
  calc
    _ ≤ ((3+1/D)*L)*(Real.sqrt K*(x/L^9)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
      change _ = ((3+1/D)*Real.sqrt K)*x/L^8
      rw [show (9:ℕ)=8+1 by decide,pow_succ]
      field_simp [hL0.ne']

set_option maxHeartbeats 900000 in
theorem switch_deleted_L2_budget {x : ℝ} (hx : 1≤ x) :
    let L := 1+Real.log x
    switchL2Envelope x 1 (switchRestrictedEnergyCap x)≤ switchDeletedConstant*x^(19/20:ℝ)*L^17 := by
  let L := 1+Real.log x
  let D := Real.log 2
  let K := 80000000*CΦ^27*(3+1/D)/D^3
  have hD : 0< D := Real.log_pos (by norm_num)
  have hLog := Real.log_nonneg hx
  have hL : 1≤ L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL
  have hK : 0< K := by dsimp [K,CΦ]; positivity
  have hX := zero_lt_one.trans_le hx
  have he : switchRestrictedEnergyCap x≤(20*(3+1/D)/D^3)*x^(9/10:ℝ)*L^4 := by
    unfold switchRestrictedEnergyCap switchA0Max
    change (Real.log x/D)^2*(20*(3+1/D)*L*x^(9/10:ℝ))*(Real.log x/D)≤_
    have hA : Real.log x/D≤ L/D := div_le_div_of_nonneg_right (by dsimp [L]; linarith) hD.le
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤ Real.log x/D) hA 2)
        (by positivity : 0≤20*(3+1/D)*L*x^(9/10:ℝ))) hA
      (by positivity : 0≤ Real.log x/D) (by positivity : 0≤(L/D)^2*(20*(3+1/D)*L*x^(9/10:ℝ)))
    exact hh.trans_eq (by field_simp [hD.ne'])
  have hprod : 1*4000000*(CΦ*L)^27*x*switchRestrictedEnergyCap x ≤ K*(x^(19/20:ℝ)*L^16)^2 := by
    calc
      _ ≤ 1*4000000*(CΦ*L)^27*x*((20*(3+1/D)/D^3)*x^(9/10:ℝ)*L^4) := by
        apply mul_le_mul_of_nonneg_left he
        unfold CΦ
        positivity
      _ = K*(x^(19/20:ℝ))^2*L^31 := by
        rw [←Real.rpow_natCast (x^(19/20:ℝ)),←Real.rpow_mul hX.le,
          show (19/20:ℝ)*(↑(2:ℕ):ℝ)=1+9/10 by norm_num,Real.rpow_add hX,Real.rpow_one,mul_pow]
        dsimp [K]
        rw [show L^31=L^27*L^4 by rw [←pow_add]]
        ring
      _ ≤ _ := by
        rw [mul_pow,←pow_mul]
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (show 0≤ K*(x^(19/20:ℝ))^2 by positivity)
        exact pow_le_pow_right₀ hL (by norm_num : (31:ℕ)≤16*2)
  have hS : Real.sqrt (1*4000000*(CΦ*L)^27*x*switchRestrictedEnergyCap x)≤
      Real.sqrt K*(x^(19/20:ℝ)*L^16) := by
    have h := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_mul hK.le,Real.sqrt_sq (by positivity : 0≤ x^(19/20:ℝ)*L^16)] at h
  change ((3+1/D)*L)*_ ≤ _
  calc
    _ ≤ ((3+1/D)*L)*(Real.sqrt K*(x^(19/20:ℝ)*L^16)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
      change _ = ((3+1/D)*Real.sqrt K)*x^(19/20:ℝ)*L^17
      have hPow : L^17=L^16*L := pow_succ _ 16
      rw [hPow]
      ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorMultiplicity
open Filter Asymptotics
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switch_eventually_log_pow_le (n : ℕ) {a : ℝ} (ha : 0< a) :
    ∀ᶠ x : ℝ in atTop,(1+Real.log x)^n≤ x^a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) ha).def
    (show 0<((2:ℝ)^n)⁻¹ by positivity)
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
      eventually_ge_atTop (0:ℝ)] with x hx hlog hx0
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hlog) n),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  calc
    _ ≤ (2*Real.log x)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = (2:ℝ)^n*(Real.log x)^n := mul_pow _ _ _
    _ ≤ (2:ℝ)^n*(((2:ℝ)^n)⁻¹*x^a) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_sigma_four_uniform_log4 (sw : SwitchLowLambdaInput)
    {r s a : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) (ha : 0< a) :
    ∃ C X : ℝ, 0< C ∧ 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ z,1≤ z → z≤ paperSwitchThreshold x a →
      paperSigmaFourCombined ht hn ξ hr hs x z≤ C*x/(1+Real.log x)^4 := by
  obtain ⟨K,Y,hK,hY,hLow⟩ := switch_low_primitive_mean_of_input sw ht hn hr1
  have hP := switch_eventually_log_pow_le 64 ha
  have hB := switch_eventually_log_pow_le 128 (by norm_num : (0:ℝ)<1/3)
  have hD := switch_eventually_log_pow_le 24 (by norm_num : (0:ℝ)<1/20)
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (3:ℝ)
  have hEv : ∀ᶠ x : ℝ in atTop, (1+Real.log x)^64≤ x^a ∧
      (1+Real.log x)^128≤ x^(1/3:ℝ) ∧
      (1+Real.log x)^24≤ x^(1/20:ℝ) ∧ 3≤ Real.log x ∧ Y≤ x := by
    filter_upwards [hP,hB,hD,hL,eventually_ge_atTop Y] with x h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hEv
  let C := CΦ^3*(K+switchHighConstant+switchHeavyConstant+switchDeletedConstant)
  have hΦ : 0< CΦ := by
    unfold CΦ
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hHi : 0≤ switchHighConstant := by
    unfold switchHighConstant
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hHvy := switchHeavyConstant_pos
  have hDel := switchDeletedConstant_pos
  have hC : 0< C := by dsimp [C]; positivity
  refine ⟨C,max X Y,hC,hY.trans_le (le_max_right _ _),?_⟩
  intro ξ hr hs x hx z hz hz'
  obtain ⟨hP',hB',hD',hLog,hY'⟩ := hX x ((le_max_left _ _).trans hx)
  have hx1 := hY.trans_le hY'
  have hx0 := zero_lt_one.trans hx1
  let L := 1+Real.log x
  let T := L^64
  let Q := z^2
  let H := (CΦ*(1+Real.log Q))^3
  have hL1 : 1≤ L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hT : 1≤ T := one_le_pow₀ hL1
  have hTband : T^2≤ x^(1/3:ℝ) := by dsimp [T]; rw [←pow_mul]; exact hB'
  have hCube : 2≤ x^(1/3:ℝ) := by
    have hL2 : 2≤ L := by dsimp [L]; linarith
    exact (hL2.trans (le_self_pow₀ hL1 (by decide : (128:ℕ)≠0))).trans hB'
  have hz1 := hz'.trans (paperSwitchThreshold_lt_cube hx1 ha.le).le
  have hz2 : Q≤ Real.sqrt x/T := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hT)).mpr
    refine (mul_le_mul
      (paperSwitchThreshold_sq_le_sqrt hx1.le ha.le (zero_le_one.trans hz) hz').1
      hP' (by positivity) (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow,show (1/2-a+a:ℝ)=1/2 by ring]
  have hQ : 1≤ Q := one_le_pow₀ hz
  have hQx : Q≤ x :=
    (hz2.trans (div_le_self (Real.sqrt_nonneg _) hT)).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx1.le))
  have hH : H≤ CΦ^3*L^3 := by
    have hQlog := Real.log_le_log (zero_lt_one.trans_le hQ) hQx
    dsimp [H,L]
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hΦ.le (by linarith [Real.log_nonneg hQ]))
      (mul_le_mul_of_nonneg_left (by linarith) hΦ.le) _
  have hLow' := hLow ξ hr hs hY' Q hQ hQx
  have hHigh' : L^50*(switchHighConstant*L^7*x/T)=switchHighConstant*x/L^7 := by
    dsimp [T]
    have he : L^64=L^50*L^7*L^7 := by rw [←pow_add,←pow_add]
    rw [he]
    field_simp [hL0.ne']
  have hHeav' := switch_heavy_L2_budget hx1.le
  have hDel' := switch_deleted_L2_budget hx1.le
  have hSum : switchedLowPrimitiveMean ht hn ξ hr hs x Q T +
      L^50*(switchHighConstant*L^7*x/T) +
      switchL2Envelope x (L^50)⁻¹ ((x+1)*(switchA0Max x)^2)
      ≤ (K+switchHighConstant+switchHeavyConstant)*x/L^7 := by
    rw [hHigh']
    have hk : K*x/L^13≤ K*x/L^7 := div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
      (pow_le_pow_right₀ hL1 (by norm_num))
    have hh : switchHeavyConstant*x/L^8≤ switchHeavyConstant*x/L^7 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
        (pow_le_pow_right₀ hL1 (by norm_num))
    calc
      _ ≤ K*x/L^7 + switchHighConstant*x/L^7 + switchHeavyConstant*x/L^7 :=
        ( add_le_add (add_le_add (hLow'.trans hk) le_rfl) (hHeav'.trans hh))
      _ = _ := by ring
  have hH0 : 0≤ H := by dsimp [H]; positivity [Real.log_nonneg hQ]
  have hEnv₁ : H*((K+switchHighConstant+switchHeavyConstant)*x/L^7)≤
      CΦ^3*(K+switchHighConstant+switchHeavyConstant)*x/L^4 := by
    refine (mul_le_mul_of_nonneg_right hH (by positivity)).trans_eq ?_
    have he : L^7=L^3*L^4 := by rw [←pow_add]
    rw [he]
    field_simp [hL0.ne']
  have hEnv₂ : H*(switchDeletedConstant*x^(19/20:ℝ)*L^17)≤
      CΦ^3*switchDeletedConstant*x/L^4 := by
    refine (mul_le_mul_of_nonneg_right hH (by positivity)).trans ?_
    apply (le_div_iff₀ (pow_pos hL0 4)).mpr
    calc
      _ = CΦ^3*switchDeletedConstant*x^(19/20:ℝ)*L^24 := by ring
      _ ≤ CΦ^3*switchDeletedConstant*x^(19/20:ℝ)*x^(1/20:ℝ) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      _ = _ := by rw [mul_assoc (CΦ^3*switchDeletedConstant),←Real.rpow_add hx0,
                      show (19/20+1/20:ℝ)=1 by norm_num,Real.rpow_one]
  have hA := switched_sigma_four_low_reduction ht hn hr1 ξ hr hs hx1 hLog hCube hT hTband z hz hz1 hz2 50
  refine hA.trans ?_
  change H*(_ + _ + _) + H*switchL2Envelope x 1 (switchRestrictedEnergyCap x)≤_
  calc
    _ ≤ CΦ^3*(K+switchHighConstant+switchHeavyConstant)*x/L^4 +
          CΦ^3*switchDeletedConstant*x/L^4 := add_le_add
          ((mul_le_mul_of_nonneg_left hSum hH0).trans hEnv₁)
          ((mul_le_mul_of_nonneg_left hDel' hH0).trans hEnv₂)
    _ = _ := by dsimp [C]; ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_sigma_four_uniform_small (sw : SwitchLowLambdaInput)
    {r s a ε : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) (ha : 0< a) (hε : 0<ε) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ z,1≤ z → z≤ paperSwitchThreshold x a →
      paperSigmaFourCombined ht hn ξ hr hs x z≤ε*(x/(Real.log x)^2) := by
  obtain ⟨C,Y,hC,hY,h⟩ := switched_sigma_four_uniform_log4 sw ht hn hr1 ha
  let A := max 1 (C/ε)
  let X := max Y (Real.exp A)
  refine ⟨X,hY.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x hx z hz hz'
  have hxY : Y≤ x := (le_max_left _ _).trans hx
  have hLA : A≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_right Y (Real.exp A)).trans hx)
  have hL1 : 1≤ Real.log x := (le_max_left _ _).trans hLA
  have hL0 := zero_lt_one.trans_le hL1
  have hL : Real.log x≤(1+Real.log x)^2 := by nlinarith
  have hE : C≤ε*(1+Real.log x)^2 := by
    have hA := (div_le_iff₀ hε).mp ((le_max_right 1 (C/ε)).trans hLA)
    exact (hA.trans (mul_le_mul_of_nonneg_right hL hε.le)).trans_eq (mul_comm _ _)
  have hx0 : 0≤ x := zero_le_one.trans (hY.le.trans hxY)
  have hLp : 0<1+Real.log x := by linarith
  refine (h ξ hr hs hxY z hz hz').trans ?_
  calc
    _ ≤ (ε*(1+Real.log x)^2)*x/(1+Real.log x)^4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hx0) (by positivity)
    _ = ε*(x/(1+Real.log x)^2) := by field_simp [hLp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx0 (pow_pos hL0 _) (pow_le_pow_left₀ hL0.le (by linarith) _)) hε.le

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzConductorMultiplicity
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_formula_thirteen_uniform {r s a : ℝ}
    (sw : SwitchLowLambdaInput) (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ha : 0< a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0< C ∧ 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ z : ℝ,1≤ z → paperSwitchThreshold x a-1< z →
      z≤ paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4 := by
  obtain ⟨C,X,hC,hX,h4⟩ := switched_sigma_four_uniform_log4 sw ht hn hr1 ha
  obtain ⟨Y,hY,h13⟩ := switched_formula_thirteen_exact_sigma ht hn hr1
  obtain ⟨B,hB⟩ := eventually_atTop.mp (switch_eventually_log_pow_le 9 (by norm_num : (0:ℝ)<1/10))
  let A := paperSigmaThreeConstant
  have hA : 0≤ A := by
    dsimp [A,paperSigmaThreeConstant,CΦ]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine ⟨A+C,max X (max Y B),add_pos_of_nonneg_of_pos hA hC,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs x hx z hz hnear hz' hN
  have hxX : X≤ x := (le_max_left _ _).trans hx
  have hxY : Y≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxB : B≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 := zero_lt_one.trans (hX.trans_le hxX)
  let L := 1+Real.log x
  have hL : 0< L := by dsimp [L]; linarith [Real.log_nonneg (hX.le.trans hxX)]
  have h3 : A*x^(9/10:ℝ)*L^5≤ A*x/L^4 := by
    apply (le_div_iff₀ (pow_pos hL 4)).mpr
    calc
      _ = A*x^(9/10:ℝ)*L^9 := by ring
      _ ≤ A*x^(9/10:ℝ)*x^(1/10:ℝ) := mul_le_mul_of_nonneg_left (hB x hxB) (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hx0,show (9/10+1/10:ℝ)=1 by norm_num,Real.rpow_one]
  have h := h13 ξ hParity hr hs hxY a z ha.le ha' hz hnear hz' hN
  have h' := h4 ξ hr hs hxX z hz hz'
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    switchPrincipalCap r s ξ x + A*x^(9/10:ℝ)*L^5 + paperSigmaFourCombined ht hn ξ hr hs x z at h
  calc
    _ ≤ switchPrincipalCap r s ξ x + A*x/L^4 + C*x/L^4 :=
      h.trans (add_le_add (add_le_add le_rfl h3) h')
    _ = _ := by ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorGrouping
open HinzScalarPrimeInputs
open Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switchLowLambdaInput_of_primeSW : SwitchLowLambdaInput := by
  have hSiegel : ZS3Mitsui.QuadraticSiegelProp :=
    fun _ hε hε1 => ZS3Mitsui.qLFunction_quadratic_siegel hε hε1
  obtain ⟨C,Y,hC,hY,hSW⟩ := signed_lambda_sw hSiegel 65 80
  refine ⟨C,Y,hC,hY,?_⟩
  intro o r s W H ht hn hr1 hW hH hx _ q χ hq0 hq1 hqN hprim
  have hχ : χ≠1 := by
    intro h
    have hq := (HinzConductorCases.primitive_principal_iff_top hprim).mp h
    rw [hq,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one] at hq1
    exact (lt_irrefl _ hq1)
  obtain ⟨u,v,_,_,hUV⟩ := signedStrictBox_closed_cutoff o ht hn hW hH
  rw [strictBoxLambdaChar,hUV]
  exact hSW o ht hn hr1 hW hH hx q χ hq0 hqN hχ (u,v)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_formula_thirteen_of_primeSW {r s a : ℝ}
    (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ha : 0< a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0< C ∧ 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ z : ℝ,1≤ z → paperSwitchThreshold x a-1< z →
      z≤ paperSwitchThreshold x a → (∀ I : HinzDivisorMoment.Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4 :=
  switched_formula_thirteen_uniform switchLowLambdaInput_of_primeSW ht hn hr1 ha ha'

end Zsqrt3Chen.HinzSwitch

end
