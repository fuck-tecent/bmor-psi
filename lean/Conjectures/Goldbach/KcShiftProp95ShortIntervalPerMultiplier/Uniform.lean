import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FarTotal
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FinalCombine
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FinalMarks
namespace KcShift95
open scoped BigOperators
open Finset Filter Classical KcShiftP71 Bilinear KcSec10
noncomputable section

lemma inv_mass_const (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ lam : ℕ → ℝ, 2 ≤ lam 1 → (∀ i, 1 ≤ i → i < k → 7*lam i ≤ lam (i+1)) →
      (∑ a ∈ Aset71 k lam,1/(a:ℝ)) ≤ D := by
  obtain ⟨Cm,hCm,hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨(Real.log 2+2*Cm/Real.log 2)^k,by positivity,?_⟩
  intro lam h1 hsep
  have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith,hsep⟩
  refine (KcShiftP71.TypeI.sum_inv_le_V hadm (Aset71 k lam) (fun a ha => (mem_filter.mp ha).2)).trans
    (Vmass_le Cm hCm hM k lam (fun i => ?_))
  have hi := i.isLt
  by_cases hi0 : i.val=0
  · rw [hi0]; linarith [Real.log_two_lt_d9]
  · have hm := KcShiftP71.TypeI.lam_mono hadm 1 ((i:ℕ)+1) le_rfl (by omega) (by omega)
    linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 4500000 in
theorem uniform_intervals (γ : ℝ) (k : ℕ) (hk : 1 ≤ k) (hγ : 0 < γ)
    (θ ζ ι ϱ C E t A A₁ A₂ B B' : ℝ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζh : 1/2 ≤ ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hθι : θ+ι < ϱ) (hϱ : ϱ < 1-θ) (hC : 0 < C) (hE : 0 < E)
    (hF : 0 < E+4*C-2*ζ) (ht : E+4*C-2*ζ < t)
    (hA : t+(2*γ+1)+3 ≤ A) (ht2 : 2*t+ϱ < ι*k) (htd : t+(2*γ+1)+ϱ < ι*k)
    (hB2 : 2 ≤ B') (hBB' : B' < B)
    (hBbad : 12*(2*(k:ℝ)*ι+(E+(2*γ+1)+3)+4*C+3*A+3) ≤ B')
    (hBG3 : Transfer.g3Budget k ι (2*γ+1) (5*γ+7) (E+(2*γ+1)+1) C A ≤ B')
    (hBA11 : KcSec10.MW.BfunA11 k t A (2*γ+1) ≤ B')
    (hA₁ : 2*A₁ = (E+(2*γ+1)+3)+10*A+1+2*C+2)
    (hA₂ : 2*A₂ = (E+(2*γ+1)+3)+10*A+1+A+4*C+4)
    (hBM : 600*(4*A₂+2*(k:ℝ)+3)/(1/11:ℝ)^3 ≤ B')
    (N : ℤ) (hN : N ≠ 0) (hNe : Even N) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ l : ℝ, 0 < l → l ≤ x → Real.sqrt (x*l) ≤ l*Real.log x^(γ+1/2) →
      ∀ u v : ℕ → ℝ, (∀ a ∈ stdSet k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l) →
        let L := Real.log (analyticH x:ℝ)
        ∑ a ∈ stdSet k B x, |err x N a (u a) (v a)| ≤
          K*(Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2+x*L^(-5*γ-5)) := by
  let d := 2*γ+1
  let G := 5*γ+7
  have hd : 0 < d := by unfold d; linarith
  have hG : 0 < G := by unfold G; linarith
  have hdG : d ≤ G := by unfold d G; linarith
  have hζ : 0 < ζ := by linarith
  obtain ⟨K,hK,h94⟩ := lemma94 N hN θ ζ ι ϱ (1/11) C E d G t A A₁ A₂ B' (G+3) k
    hθ hθ2 hθζ hζh hζ1 hι hθι hϱ (by norm_num) (by norm_num)
    hC hE hd.le hG.le hk (by linarith) hF ht hA ht2 htd hB2 hBbad hBG3 hBA11 hA₁ hA₂ hBM
  obtain ⟨W,hW,hσ⟩ := logWeight_sigma
  obtain ⟨KC,hKC,hCnt⟩ := count_of_typeII N hN hNe θ ζ B' G k hθ hθ2 hθζ hζ1 hB2 hG hk
  obtain ⟨T,hT,hPNT⟩ := PNT.theta_power
  obtain ⟨D,hD,hInv⟩ := inv_mass_const k
  let J := 1/Real.log 2+1
  let R := B*∑ i : Fin k,(7:ℝ)^(i:ℕ)
  let S := 2*R/Real.log 2+1
  let Sp := |Ser N| * 2^k
  let cFar := 2*(2*KC*(12*K*S*J*W+J^2+4)+32*Sp)
  let cNear := 3*D*(4+Sp)
  have hBpos : 0 < B := by linarith
  have hj0 : 0 ≤ J := by unfold J; positivity
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hs0 : 0 ≤ S := by unfold S; positivity
  have hSp : 0 ≤ Sp := by unfold Sp; positivity
  have hFar0 : 0 ≤ cFar := by unfold cFar; positivity
  have hNear0 : 0 ≤ cNear := by unfold cNear; positivity
  refine ⟨1+cNear+2*cFar,by positivity,?_⟩
  have hreal : Tendsto (fun x : ℝ => (analyticH x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp analyticH_tendsto
  have hlog := Real.tendsto_log_atTop.comp hreal
  have hcomp := analyticH_tendsto.eventually
    (h94.and (hσ.and (hCnt.and (small_family_eventually θ (by linarith) k |>.and
      (eventually_residual (G-2) (11/12) (by norm_num)))) ))
  filter_upwards [eventually_ge_atTop (max 4 (Real.exp 2)), hcomp, cutoff_eventually G d hG hd hdG N,
    eventually_family_analytic (by linarith : 0 ≤ B') hBB' hθ k,
    hlog.eventually_ge_atTop (max (Real.exp 20) 110),
    hlog.eventually_gt_atTop (N.natAbs:ℝ),
    ((tendsto_rpow_atTop hζ).comp hlog).eventually_gt_atTop (N.natAbs:ℝ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hreal).eventually_ge_atTop T]
    with x hx hcomp hCut hfam hlarge hNlog hzR hTH
  intro l hl hlx hshort u v huv
  let H := analyticH x
  let L := Real.log (H:ℝ)
  let b := farCut x L G
  let lam := stdLam x B
  let l' := min l (3*x/4)
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hx2 : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨_,hxH,hHx⟩ := analyticH_bounds (by linarith : 2 ≤ x)
  have hH4 : 4 ≤ H := by exact_mod_cast (hx4.trans hxH.le : (4:ℝ) ≤ H)
  have hH0 : (0:ℝ) < H := by linarith
  have hH1 : (1:ℝ) ≤ H := by linarith
  obtain ⟨hL20,hL110⟩ := max_le_iff.mp (show max (Real.exp 20) 110 ≤ L from hlarge)
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 20) hL20
    rw [Real.log_exp] at h
    linarith
  have hxL : 0 < Real.log x := Real.log_pos (by linarith)
  have hPow : ∀ p : ℕ, p.Prime → 2 < p → ¬ p ∣ H :=
    fun p hp hp2 => odd_prime_not_dvd_auxHeight (4*x) hp hp2
  obtain ⟨h94',hσ',hCnt',hsmall,hres⟩ := hcomp
  obtain ⟨hlo,hhi,hb,hNcap,hbhi,hη,hb4⟩ := hCut
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ 4*(H:ℝ)^((3:ℝ)/4)).trans hb
  have hxl' : b ≤ x-l' := by linarith [min_le_right l (3*x/4)]
  have hl' : 0 < l' := lt_min hl (by linarith)
  have hl'le : l' ≤ l := min_le_left _ _
  have hl'X : l' ≤ x := hl'le.trans hlx
  have hNF : |(N:ℝ)| ≤ x := by rw [absN_cast]; linarith [Real.rpow_nonneg hH0.le ((3:ℝ)/4)]
  have hNZ : (N.natAbs:ℝ) < Real.exp (L^ζ) := by
    have e := Real.add_one_le_exp (L^ζ)
    have h : (N.natAbs:ℝ) < L^ζ := hzR
    linarith
  have hLn : Real.log x ≤ L := Real.log_le_log hx0 hxH.le
  have hshort' : x*L^(-d) ≤ l' :=
    le_min ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hxL hLn (by linarith : -d ≤ 0)) hx0.le).trans
      (short_lower hx0.le hl hxL hshort)) hhi
  have hlower : (H:ℝ)^((3:ℝ)/4) ≤ l' := hlo.trans hshort'
  have hA0 := align_marks H N hN k lam B' θ hk hH4 hB2 hθ2 hL20 hfam hNlog hPow hsmall
  obtain ⟨hAeq,hAeq',hVeq,hVeq',ha,hadm⟩ := hA0
  have hSet : stdSet k B x = Aset71 k lam := stdSet_eq hk (by linarith) hx2
  rw [hSet] at huv ⊢
  have hSc : (nScales H k lam:ℝ) ≤ S*Real.log L :=
    nScales_loglog hR0 hLL hadm (stdLam_cost hBpos.le (by linarith) hxH.le)
  have hJ : ((Nat.log 2 H+1:ℕ):ℝ) ≤ J*L := by
    refine (dyadic_length H (by omega)).trans ?_
    unfold J L
    linarith only [show 1 ≤ Real.log (H:ℝ) from hL1,
      show Real.log (H:ℝ)/Real.log 2=(1/Real.log 2)*Real.log (H:ℝ) by ring]
  have hBox : ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l') →
      ∀ Tc : ℕ → ℝ × ℝ, Wide.Born.IsCells x l' Tc → (∀ a, b ≤ (Tc a).1) →
      BoxInput H N k lam x l' (1/11) ζ C E (G+3) K (W*L^(-(1:ℝ)/2)) (logWeight H) u v Tc b := by
    intro u v huv' Tc hTc hTb
    intro M₁ M₂ hM₁ hM₂ hXlo hXhi
    let X := (M₁:ℝ)*M₂
    have hXlo' : (H:ℝ)^((3:ℝ)/4) ≤ X := by
      have h := (le_max_right b (4*(H:ℝ)^((3:ℝ)/4)))
      linarith
    have hX0 : 0 < X := (by positivity : 0 < (H:ℝ)^((3:ℝ)/4)).trans_le hXlo'
    have hbb : x*L^(-G-1) ≤ X := hb4.trans ((div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num : (0:ℝ)≤4)).trans hXlo)
    have hRg : KcShiftTII.Ranges (H:ℝ) (1/11) M₁ M₂ M₁ (2*M₁) M₂ (2*M₂) :=
      ⟨hM₁,hM₂,hXlo',hXhi.trans hxH.le,le_rfl,le_rfl,le_rfl,le_rfl⟩
    have hTN : ∀ a, (N:ℝ) ≤ (Tc a).1 := by
      intro a
      have hn := le_abs_self (N:ℝ)
      rw [absN_cast] at hn
      linarith [hTb a,Real.rpow_nonneg hH0.le ((3:ℝ)/4)]
    have huvH : ∀ a, 0 < u a ∧ u a ≤ v a ∧ v a ≤ H := by
      intro a
      obtain ⟨hu,huv,hv,_⟩ := huv' a
      have hp : 0 < 4*(H:ℝ)^((3:ℝ)/4) := by positivity
      exact ⟨hp.trans_le (hb.trans hu),huv,hv.trans hxH.le⟩
    have hβ := betaR_coeff (N:=N) (M:=M₂)
      (z:=Real.exp (L^ζ)) (V:=(H:ℝ)^((1:ℝ)/10)) (C:=C) hH0.le hL0 rfl
    exact h94' lam hfam hPow M₁ M₂ M₁ (2*M₁) hRg (by omega) x l' hlower hl'X hxH.le hNF
      hbb (mu_budget hx0 hX0 hXhi hL1 hd.le hshort') Tc hTc hTN u v huvH
      _ (fun _ => 1) (KcShiftP71.T2.cP (logWeight H)) hβ.1 hβ.2
      (fun _ => by simp) (cP_norm (k:=k) (lam:=lam) ⟨logWeight_range (by omega),logWeight_mono (by omega),
      fun a _ => ⟨hb.trans (huv' a).1,(huv' a).2.1,(huv' a).2.2.1.trans hxH.le⟩⟩) _ hσ'
  have hfar : ∀ u v : ℕ → ℝ, (∀ a, b ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a-u a ≤ l') →
      ∑ a ∈ Aset71 k lam,|err x N a (u a) (v a)| ≤
        cFar*(Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2+x*L^(2-G)) := by
    intro u v huv'
    have hf := far_total H hH4 N hN k lam x l' b ζ C E G K S J W KC T hx0 hl' hxH.le hHx hxl' hb
      hNcap hL110 hLL hC.le hK.le hs0 hj0 hW.le hKC.le hSc hJ hAeq hAeq' hVeq hVeq' hNZ
      (halfInt_cut _) ha hT hTH hPNT
      (by rw [show 2-G = -(G-2) by ring]; exact hres) hBox (fun u v hw R hr => hCnt' lam hfam _ u v hw R hr)
      u v huv'
    have hf' : ∑ a ∈ Aset71 k lam,|err x N a (u a) (v a)| ≤
        cFar*(Real.sqrt (x*l')*L^(5/2-C-E/2)*(Real.log L)^2+x*L^(2-G)) := by
      convert hf using 1
      unfold cFar Sp
      change _ * _ = _
      ring
    refine hf'.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_left (show
      Real.sqrt (x*l')*L^(5/2-C-E/2)*(Real.log L)^2 ≤ Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2 by
      gcongr) _) hFar0
  have hInv' := hInv lam (show 2 ≤ lam 1 from (show 2 ≤ B'*Real.log L by nlinarith).trans hfam.1) hfam.2.2
  have hlogN : Real.log (x+(N.natAbs:ℝ)) ≤ 2*L := by
    have hNcap' := hNF
    rw [absN_cast] at hNcap'
    have e := Real.log_le_log (show 0 < x+(N.natAbs:ℝ) by positivity)
      (show x+(N.natAbs:ℝ) ≤ 2*(H:ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hH0.ne'] at e
    linarith [Real.log_two_lt_d9]
  have hnear : ∀ u v : ℕ → ℝ, (∀ a ∈ Aset71 k lam, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ b) →
      ∑ a ∈ Aset71 k lam,|err x N a (u a) (v a)| ≤ cNear*x*L^(2-G) := by
    intro u v huv'
    exact near_total (Aset71 k lam) x b L G D Sp N hx0.le hb0 (by linarith) hL1 hη hlogN hD hSp hInv'
      (fun a haa => ⟨(ha a haa).1,local_Sa_abs N (ha a haa).2.2⟩) u v huv'
  obtain ⟨ht1,ht2⟩ := midCut_bounds (by linarith : 2 ≤ x)
  have hfin := split_total (Aset71 k lam) x l b (midCut x) _ _ N hl hx0 hb0 (by linarith)
    ht1 ht2 (halfInt_cut _) (halfInt_cut _) hnear hfar u v huv
  have he : 2-G = -5*γ-5 := by unfold G; ring
  rw [he] at hfin
  refine hfin.trans ?_
  have hT0 : 0 ≤ x*L^(-5*γ-5) := by positivity
  have hR0 : 0 ≤ Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2 := by positivity
  change _ ≤ (1+cNear+2*cFar)*(Real.sqrt (x*l)*L^(5/2-C-E/2)*(Real.log L)^2+x*L^(-5*γ-5))
  nlinarith [mul_nonneg hNear0 hR0]
end
end KcShift95
