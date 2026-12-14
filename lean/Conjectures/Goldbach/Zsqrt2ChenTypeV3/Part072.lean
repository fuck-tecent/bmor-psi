import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part042
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part071
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part070
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace RootTwoDot.HinzSwitch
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
theorem switchL2Envelope_nonneg {x : ℝ} (hx : 1≤x) (ρ E : ℝ) :
    0≤switchL2Envelope x ρ E := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hL := Real.log_nonneg hx
  unfold switchL2Envelope
  positivity

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
set_option synthInstance.maxHeartbeats 4000 in
theorem switchL2Envelope_mono {x ρ E e : ℝ} (hx : 1≤x) (hρ : 0≤ρ) (he : e≤E) :
    switchL2Envelope x ρ e≤switchL2Envelope x ρ E := by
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
noncomputable def switchedLowPrimitiveMean {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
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
theorem switched_sigma_four_low_reduction {r s T : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr1 : 1<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (hLog : 3≤Real.log (σ r ξ*σ s ξ))
    (hCube : 2≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hT : 1≤T) (hTband : T^2≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (z : ℝ) (hz : 1≤z) (hz1 : z≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (hz2 : z^2≤Real.sqrt (σ r ξ*σ s ξ)/T) (B : ℕ) :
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
  let low := S.filter (fun d=>normI d<2*T)
  let high := S.filter (fun d=>¬normI d<2*T)
  let good := high.filter (fun d=>weight 3 d≤L^B)
  let bad := high.filter (fun d=>¬weight 3 d≤L^B)
  let f (d : Ideal GI) := (weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖)
  let A (β : GI) : ℂ := paperA₀ ξ x β
  let Box := strictBox ht hn hr hs
  have hL : 0<L := by
    dsimp [L]; linarith [Real.log_nonneg hx.le]
  have hLQ : 1≤Q := one_le_pow₀ hz
  have hQ0 := zero_le_one.trans hLQ
  have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr hx.le)
  have hQ : Q≤Real.sqrt x := hz2.trans (div_le_self (Real.sqrt_nonneg _) hT)
  have hH : 0≤H := by
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hLg := Real.log_nonneg hLQ
    dsimp [H,CΦ]
    positivity
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ sf q ∧ normI q≤Real.sqrt x := by
    obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨h0,hN⟩ := (mem_bounded hQ0).mp (Finset.mem_filter.mp hd).1
    exact ⟨h0,hs,hN.trans hQ⟩
  have hGood : (∑ q∈good,f q)≤L^B*(switchHighConstant*L^7*x/T) := by
    apply switch_pair_high_conductor_weighted_good ht hn hr1 ξ hr hs hx hLog hCube hT hTband good
    · intro q hq
      obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hN⟩ := Finset.mem_filter.mp hq
      exact ⟨(hS q hq).1,le_of_not_gt hN,
        (((mem_bounded hQ0).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2).trans hz2⟩
    · exact pow_nonneg hL.le _
    · exact fun q hq=>(Finset.mem_filter.mp hq).2
  have hBad : (∑ q∈bad,f q)≤switchL2Envelope x (L^B)⁻¹ ((x+1)*(switchA0Max x)^2) := by
    have hB := switch_primitives_weighted_L2 ht hn hr1 hr hs hx.le (inv_nonneg.mpr (pow_nonneg hL.le B)) bad
      (fun q hq=>hS q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq=>squared_switch_weight_truncation hL B (le_of_not_ge (Finset.mem_filter.mp hq).2))
      Box (by exact fun _ h=>h) A
    change (∑ q∈bad,f q)≤switchL2Envelope x (L^B)⁻¹ (∑ b∈Box,‖A b‖^2) at hB
    refine hB.trans (switchL2Envelope_mono hx.le (inv_nonneg.mpr (pow_nonneg hL.le B)) ?_)
    simp only [A,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact switch_A0_box_energy ht hn ξ hr hs hx
  have hMain : switchedPrimitiveMean ht hn ξ hr hs x Q≤
      switchedLowPrimitiveMean ht hn ξ hr hs x Q T +
        L^B*(switchHighConstant*L^7*x/T)+
        switchL2Envelope x (L^B)⁻¹ ((x+1)*(switchA0Max x)^2) := by
    change (∑ q∈S,f q)≤_
    rw [←Finset.sum_filter_add_sum_filter_not S (fun q=>normI q<2*T)]
    change (∑ q∈low,f q)+(∑ q∈high,f q)≤_
    rw [←Finset.sum_filter_add_sum_filter_not high (fun q=>weight 3 q≤L^B)]
    change (∑ q∈low,f q)+((∑ q∈good,f q)+(∑ q∈bad,f q))≤_
    rw [←add_assoc]
    exact add_le_add (add_le_add le_rfl hGood) hBad
  have hRes (e : HinzDivisorMoment.Id) (he : e∈selbergBigLevel ξ z) :
      switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e≤switchL2Envelope x 1 (switchRestrictedEnergyCap x) := by
    let E := Box.filter (fun b=>¬IsCoprime (prin b) e)
    have hh := switch_primitives_weighted_L2 ht hn hr1 hr hs hx.le zero_le_one S hS
      (fun q _=>by simpa only [one_mul] using squared_switch_weight_le_27 q) E
      (Finset.filter_subset _ _) A
    change switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e≤switchL2Envelope x 1 (∑ b∈E,‖A b‖^2) at hh
    refine hh.trans (switchL2Envelope_mono hx.le zero_le_one ?_)
    simp only [E,A,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact switch_A0_restricted_energy ht hn hr1 ξ hr hs hx hz1 (hQ.trans hsqrt) he
  have hSub : selbergBigLevel ξ z ⊆ sfBounded Q := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(mem_bounded hQ0).mpr
      ⟨(selberg_big_squarefree hq).1,(mem_selbergBigLevel.mp hq).2⟩,(selberg_big_squarefree hq).2⟩
  have hSum : (∑ q∈selbergBigLevel ξ z,weight 3 q/(phi q:ℝ))≤H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _=>by unfold weight; positivity)).trans
      (sf_totient_color_log ht hn hr1 hLQ (m:=3) (by norm_num))
  let R := switchL2Envelope x 1 (switchRestrictedEnergyCap x)
  let w (e : HinzDivisorMoment.Id) := weight 3 e/(phi e:ℝ)
  have hR₀ : (∑ e∈selbergBigLevel ξ z,w e*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e)≤
      (∑ e∈selbergBigLevel ξ z,w e*R) := by
    refine Finset.sum_le_sum fun e he=>mul_le_mul_of_nonneg_left (hRes e he) ?_
    dsimp [w,weight]; positivity
  have hR : (∑ e∈selbergBigLevel ξ z,w e*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e)≤H*R := by
    rw [←Finset.sum_mul] at hR₀
    exact hR₀.trans (mul_le_mul_of_nonneg_right hSum (switchL2Envelope_nonneg hx.le _ _))
  exact (switched_sigma_four_primitive_reduction ht hn hr1 ξ hr hs z hz).trans
    (add_le_add (mul_le_mul_of_nonneg_left hMain hH) hR)

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzConductorGrouping HinzConductorMultiplicity GoldenDirectSieve
open scoped Classical BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
def SwitchLowLambdaInput : Prop :=
  ∃ K X : ℝ, 0<K ∧ 1≤X ∧
    ∀ {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1), 1<r →
      ∀ (hW : 0<W) (hH : 0<H), X≤W*H → W+H≤4*Real.sqrt (W*H) →
      ∀ (q : Ideal GI) (χ : Ch q), q≠⊥ → 1<normI q → normI q≤(1+Real.log (W*H))^65 →
        GoldenGauss.PrimitiveOnCongruenceKernels χ →
        ‖strictBoxLambdaChar ht hn hW hH χ‖≤K*(W*H)/(1+Real.log (W*H))^80

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
theorem switchLowLambdaInput_of_SW (h : SwitchPrimitiveLambdaSW) : SwitchLowLambdaInput :=
  h 65 80

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3500 in
theorem switch_low_primitive_mean_of_input (sw : SwitchLowLambdaInput)
    {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ C X : ℝ, 0<C ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      let L := 1+Real.log x
      X≤x → ∀ Q : ℝ, 1≤Q → Q≤x →
      switchedLowPrimitiveMean ht hn ξ hr hs x Q (L^64)≤C*x/L^13 := by
  obtain ⟨K,Y₀,hK,hY₀,hSW⟩ := sw
  obtain ⟨B,hB,hPair⟩ := paper_lemma_five_tight ht hn hr1
  let X := max B (max (Y₀^3) (Real.exp (6*(3:ℝ)^64)))
  let C := 2*K*(3:ℝ)^80*CΦ^3
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hC : 0<C := by dsimp [C,CΦ]; positivity
  refine ⟨C,X,hC,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x L hx Q hQ hQx
  have hBX : B≤X := le_max_left B _
  have hB' : B≤x := hBX.trans hx
  have hx1 := hB.trans_le hB'
  have hx0 := zero_lt_one.trans hx1
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx1.le]
  have hL0 := zero_lt_one.trans_le hL
  have hyX : Y₀^3≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hY : Y₀≤x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hY₀) 3) hyX
      (show 0≤(1:ℝ)/3 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hY₀)] at h
    norm_num [Real.rpow_one] at h
    exact h
  have hLbig : 6*(3:ℝ)^64≤Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hLog : 1≤Real.log x := by
    have hh : (1:ℝ)≤3^64 := one_le_pow₀ (by norm_num)
    linarith
  have hpB : paperPairNormSum ξ x≤1 :=
    (hPair x hB' ξ).le.trans (div_le_self (by norm_num) hLog |>.trans (by norm_num))
  let S := ((conductors Q).filter sf).filter (fun d=>normI d<2*L^64)
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ 1<normI q ∧ normI q≤Q ∧ sf q ∧ normI q<2*L^64 := by
    obtain ⟨hq,hτ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq,hSf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq,hN1⟩ := Finset.mem_filter.mp hq
    obtain ⟨h0,hN⟩ := (mem_bounded (zero_le_one.trans hQ)).mp hq
    exact ⟨h0,hN1,hN,hSf,hτ⟩
  let c := K*(3:ℝ)^80*x/L^80
  have hc : 0≤c := by dsimp [c]; positivity
  have hRow (q : Ideal GI) (hq : q∈S) (χ : Ch q) (hχ : χ∈prim q) :
      ‖switchedCharSum ht hn ξ hr hs x χ‖≤c := by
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
        have hY1 : Y₀≤Y := hY.trans (paperPair_quotient_area_lower hx1 hm).le
        have hLY0 : 0<LY := by dsimp [LY]; linarith [Real.log_nonneg (hY₀.trans hY1)]
        have hLY : L≤3*LY := by
          dsimp [L,LY,Y]
          linarith [paperPair_log_third hx1 hm]
        have hBig : 2*(3:ℝ)^64≤LY := by
          dsimp [LY,Y]
          linarith [paperPair_log_third hx1 hm]
        have hQ' : normI q≤LY^65 := by
          calc
            _ ≤ 2*L^64 := hqT.le
            _ ≤ 2*(3*LY)^64 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hL0.le hLY _) (by norm_num)
            _ = (2*3^64)*LY^64 := by rw [mul_pow,mul_assoc]
            _ ≤ LY^65 := by
              exact (mul_le_mul_of_nonneg_right hBig (pow_nonneg hLY0.le 64)).trans_eq (by
                calc LY*LY^64 = LY^64*LY := mul_comm _ _
                     _ = LY^65 := (pow_succ LY 64).symm)
        have hsw := hSW ht hn hr1 (div_pos hr hAr) (div_pos hs hAs) (hArea ▸ hY1) (hArea ▸ hBal)
          q χ hq0 hq1 (hArea ▸ hQ') hprim
        rw [hArea] at hsw
        have hlog := pair_log_pos hx1 hm
        have hPow : L^80≤3^80*LY^80 := (pow_le_pow_left₀ hL0.le hLY _).trans_eq (mul_pow _ _ _)
        have hSW' : ‖strictBoxLambdaChar ht hn (div_pos hr hAr) (div_pos hs hAs) χ‖≤K*(3:ℝ)^80*Y/L^80 := by
          apply hsw.trans
          apply (div_le_div_iff₀ (pow_pos hLY0 _) (pow_pos hL0 _)).mpr
          have he := mul_le_mul_of_nonneg_left hPow (mul_nonneg hK.le (zero_le_one.trans (hY₀.trans hY1)))
          convert he using 1
          ring
        rw [switched_twisted_row_quotient ht hn ξ hr hs x m a hi ha hAr hAs χ]
        rw [norm_div,norm_mul,Complex.norm_of_nonneg hlog.le]
        have hprod : ‖χ (Ideal.Quotient.mk q a)‖*
            ‖strictBoxLambdaChar ht hn (div_pos hr hAr) (div_pos hs hAs) χ‖≤K*(3:ℝ)^80*Y/L^80 :=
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
      _ ≤ ∑ q∈S,(2*L^64)*(weight 3 q/(phi q:ℝ)) := Finset.sum_le_sum (fun q hq=>by
        have hq0 := (hS q hq).1
        have hphi : 0<(phi q:ℝ) := by exact_mod_cast phi_pos hq0
        rw [←mul_div_assoc]
        apply (le_div_iff₀ hphi).mpr
        rw [mul_comm (weight 3 q)]
        exact mul_le_mul_of_nonneg_right ((switchPhi_le_norm hq0).trans (hS q hq).2.2.2.2.le)
          (by unfold weight; positivity))
      _ = (2*L^64)*(∑ q∈S,weight 3 q/(phi q:ℝ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _=>by unfold weight; positivity)).trans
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

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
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
theorem switchHeavyConstant_pos : 0<switchHeavyConstant := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold switchHeavyConstant CΦ
  positivity

set_option maxHeartbeats 900000 in
theorem switchDeletedConstant_pos : 0<switchDeletedConstant := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold switchDeletedConstant CΦ
  positivity

set_option maxHeartbeats 900000 in
theorem switch_heavy_L2_budget {x : ℝ} (hx : 1≤x) :
    let L := 1+Real.log x
    switchL2Envelope x (L^50)⁻¹ ((x+1)*(switchA0Max x)^2)≤switchHeavyConstant*x/L^8 := by
  let L := 1+Real.log x
  let D := Real.log 2
  let K := 8000000*CΦ^27/D^4
  have hD : 0<D := Real.log_pos (by norm_num)
  have hLog := Real.log_nonneg hx
  have hL : 1≤L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL
  have hK : 0<K := by dsimp [K,CΦ]; positivity
  have hX := zero_lt_one.trans_le hx
  have hA : (switchA0Max x)^2≤L^4/D^4 := by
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
    rwa [Real.sqrt_mul hK.le,Real.sqrt_sq (by positivity : 0≤x/L^9)] at h
  change ((3+1/D)*L)*_ ≤ _
  calc
    _ ≤ ((3+1/D)*L)*(Real.sqrt K*(x/L^9)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
      change _ = ((3+1/D)*Real.sqrt K)*x/L^8
      rw [show (9:ℕ)=8+1 by decide,pow_succ]
      field_simp [hL0.ne']

set_option maxHeartbeats 900000 in
theorem switch_deleted_L2_budget {x : ℝ} (hx : 1≤x) :
    let L := 1+Real.log x
    switchL2Envelope x 1 (switchRestrictedEnergyCap x)≤switchDeletedConstant*x^(19/20:ℝ)*L^17 := by
  let L := 1+Real.log x
  let D := Real.log 2
  let K := 80000000*CΦ^27*(3+1/D)/D^3
  have hD : 0<D := Real.log_pos (by norm_num)
  have hLog := Real.log_nonneg hx
  have hL : 1≤L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL
  have hK : 0<K := by dsimp [K,CΦ]; positivity
  have hX := zero_lt_one.trans_le hx
  have he : switchRestrictedEnergyCap x≤(20*(3+1/D)/D^3)*x^(9/10:ℝ)*L^4 := by
    unfold switchRestrictedEnergyCap switchA0Max
    change (Real.log x/D)^2*(20*(3+1/D)*L*x^(9/10:ℝ))*(Real.log x/D)≤_
    have hA : Real.log x/D≤L/D := div_le_div_of_nonneg_right (by dsimp [L]; linarith) hD.le
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤Real.log x/D) hA 2)
        (by positivity : 0≤20*(3+1/D)*L*x^(9/10:ℝ))) hA
      (by positivity : 0≤Real.log x/D) (by positivity : 0≤(L/D)^2*(20*(3+1/D)*L*x^(9/10:ℝ)))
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
        apply mul_le_mul_of_nonneg_left _ (show 0≤K*(x^(19/20:ℝ))^2 by positivity)
        exact pow_le_pow_right₀ hL (by norm_num : (31:ℕ)≤16*2)
  have hS : Real.sqrt (1*4000000*(CΦ*L)^27*x*switchRestrictedEnergyCap x)≤
      Real.sqrt K*(x^(19/20:ℝ)*L^16) := by
    have h := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_mul hK.le,Real.sqrt_sq (by positivity : 0≤x^(19/20:ℝ)*L^16)] at h
  change ((3+1/D)*L)*_ ≤ _
  calc
    _ ≤ ((3+1/D)*L)*(Real.sqrt K*(x^(19/20:ℝ)*L^16)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
      change _ = ((3+1/D)*Real.sqrt K)*x^(19/20:ℝ)*L^17
      have hPow : L^17=L^16*L := pow_succ _ 16
      rw [hPow]
      ring

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzConductorMultiplicity
open Filter Asymptotics
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switch_eventually_log_pow_le (n : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ x : ℝ in atTop,(1+Real.log x)^n≤x^a := by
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
    {r s a : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) (ha : 0<a) :
    ∃ C X : ℝ, 0<C ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ z,1≤z → z≤paperSwitchThreshold x a →
      paperSigmaFourCombined ht hn ξ hr hs x z≤C*x/(1+Real.log x)^4 := by
  obtain ⟨K,Y,hK,hY,hLow⟩ := switch_low_primitive_mean_of_input sw ht hn hr1
  have hP := switch_eventually_log_pow_le 64 ha
  have hB := switch_eventually_log_pow_le 128 (by norm_num : (0:ℝ)<1/3)
  have hD := switch_eventually_log_pow_le 24 (by norm_num : (0:ℝ)<1/20)
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (3:ℝ)
  have hEv : ∀ᶠ x : ℝ in atTop, (1+Real.log x)^64≤x^a ∧
      (1+Real.log x)^128≤x^(1/3:ℝ) ∧
      (1+Real.log x)^24≤x^(1/20:ℝ) ∧ 3≤Real.log x ∧ Y≤x := by
    filter_upwards [hP,hB,hD,hL,eventually_ge_atTop Y] with x h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hEv
  let C := CΦ^3*(K+switchHighConstant+switchHeavyConstant+switchDeletedConstant)
  have hΦ : 0<CΦ := by
    unfold CΦ
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hHi : 0≤switchHighConstant := by
    unfold switchHighConstant
    have h := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hHvy := switchHeavyConstant_pos
  have hDel := switchDeletedConstant_pos
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,max X Y,hC,hY.trans_le (le_max_right _ _),?_⟩
  intro ξ hr hs x hx z hz hz'
  obtain ⟨hP',hB',hD',hLog,hY'⟩ := hX x ((le_max_left _ _).trans hx)
  have hx1 := hY.trans_le hY'
  have hx0 := zero_lt_one.trans hx1
  let L := 1+Real.log x
  let T := L^64
  let Q := z^2
  let H := (CΦ*(1+Real.log Q))^3
  have hL1 : 1≤L := by dsimp [L]; linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hT : 1≤T := one_le_pow₀ hL1
  have hTband : T^2≤x^(1/3:ℝ) := by dsimp [T]; rw [←pow_mul]; exact hB'
  have hCube : 2≤x^(1/3:ℝ) := by
    have hL2 : 2≤L := by dsimp [L]; linarith
    exact (hL2.trans (le_self_pow₀ hL1 (by decide : (128:ℕ)≠0))).trans hB'
  have hz1 := hz'.trans (paperSwitchThreshold_lt_cube hx1 ha.le).le
  have hz2 : Q≤Real.sqrt x/T := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hT)).mpr
    refine (mul_le_mul
      (paperSwitchThreshold_sq_le_sqrt hx1.le ha.le (zero_le_one.trans hz) hz').1
      hP' (by positivity) (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    rw [←Real.rpow_add hx0,Real.sqrt_eq_rpow,show (1/2-a+a:ℝ)=1/2 by ring]
  have hQ : 1≤Q := one_le_pow₀ hz
  have hQx : Q≤x :=
    (hz2.trans (div_le_self (Real.sqrt_nonneg _) hT)).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx1.le))
  have hH : H≤CΦ^3*L^3 := by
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
    have hk : K*x/L^13≤K*x/L^7 := div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
      (pow_le_pow_right₀ hL1 (by norm_num))
    have hh : switchHeavyConstant*x/L^8≤switchHeavyConstant*x/L^7 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _)
        (pow_le_pow_right₀ hL1 (by norm_num))
    calc
      _ ≤ K*x/L^7 + switchHighConstant*x/L^7 + switchHeavyConstant*x/L^7 :=
        ( add_le_add (add_le_add (hLow'.trans hk) le_rfl) (hHeav'.trans hh))
      _ = _ := by ring
  have hH0 : 0≤H := by dsimp [H]; positivity [Real.log_nonneg hQ]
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
    {r s a ε : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) (ha : 0<a) (hε : 0<ε) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ z,1≤z → z≤paperSwitchThreshold x a →
      paperSigmaFourCombined ht hn ξ hr hs x z≤ε*(x/(Real.log x)^2) := by
  obtain ⟨C,Y,hC,hY,h⟩ := switched_sigma_four_uniform_log4 sw ht hn hr1 ha
  let A := max 1 (C/ε)
  let X := max Y (Real.exp A)
  refine ⟨X,hY.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x hx z hz hz'
  have hxY : Y≤x := (le_max_left _ _).trans hx
  have hLA : A≤Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((le_max_right Y (Real.exp A)).trans hx)
  have hL1 : 1≤Real.log x := (le_max_left _ _).trans hLA
  have hL0 := zero_lt_one.trans_le hL1
  have hL : Real.log x≤(1+Real.log x)^2 := by nlinarith
  have hE : C≤ε*(1+Real.log x)^2 := by
    have hA := (div_le_iff₀ hε).mp ((le_max_right 1 (C/ε)).trans hLA)
    exact (hA.trans (mul_le_mul_of_nonneg_right hL hε.le)).trans_eq (mul_comm _ _)
  have hx0 : 0≤x := zero_le_one.trans (hY.le.trans hxY)
  have hLp : 0<1+Real.log x := by linarith
  refine (h ξ hr hs hxY z hz hz').trans ?_
  calc
    _ ≤ (ε*(1+Real.log x)^2)*x/(1+Real.log x)^4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hx0) (by positivity)
    _ = ε*(x/(1+Real.log x)^2) := by field_simp [hLp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx0 (pow_pos hL0 _) (pow_le_pow_left₀ hL0.le (by linarith) _)) hε.le


end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzConductorMultiplicity
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3500 in
theorem switched_formula_thirteen_uniform {r s a : ℝ}
    (sw : SwitchLowLambdaInput) (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r)
    (ha : 0<a) (ha' : a≤1/2000) :
    ∃ C X : ℝ, 0<C ∧ 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : Safe ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ z : ℝ,1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + C*x/(1+Real.log x)^4 := by
  obtain ⟨C,X,hC,hX,h4⟩ := switched_sigma_four_uniform_log4 sw ht hn hr1 ha
  obtain ⟨Y,hY,h13⟩ := switched_formula_thirteen_exact_sigma ht hn hr1
  obtain ⟨B,hB⟩ := eventually_atTop.mp (switch_eventually_log_pow_le 9 (by norm_num : (0:ℝ)<1/10))
  let A := paperSigmaThreeConstant
  have hA : 0≤A := by
    dsimp [A,paperSigmaThreeConstant,CΦ]
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine ⟨A+C,max X (max Y B),add_pos_of_nonneg_of_pos hA hC,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs hSafe x hx z hz hnear hz' hN
  have hxX : X≤x := (le_max_left _ _).trans hx
  have hxY : Y≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxB : B≤x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 := zero_lt_one.trans (hX.trans_le hxX)
  let L := 1+Real.log x
  have hL : 0<L := by dsimp [L]; linarith [Real.log_nonneg (hX.le.trans hxX)]
  have h3 : A*x^(9/10:ℝ)*L^5≤A*x/L^4 := by
    apply (le_div_iff₀ (pow_pos hL 4)).mpr
    calc
      _ = A*x^(9/10:ℝ)*L^9 := by ring
      _ ≤ A*x^(9/10:ℝ)*x^(1/10:ℝ) := mul_le_mul_of_nonneg_left (hB x hxB) (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hx0,show (9/10+1/10:ℝ)=1 by norm_num,Real.rpow_one]
  have h := h13 ξ hr hs hSafe hxY a z ha.le ha' hz hnear hz' hN
  have h' := h4 ξ hr hs hxX z hz hz'
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    switchPrincipalCap r s ξ x + A*x^(9/10:ℝ)*L^5 + paperSigmaFourCombined ht hn ξ hr hs x z at h
  calc
    _ ≤ switchPrincipalCap r s ξ x + A*x/L^4 + C*x/L^4 :=
      h.trans (add_le_add (add_le_add le_rfl h3) h')
    _ = _ := by ring

end RootTwoDot.HinzSwitch

end
