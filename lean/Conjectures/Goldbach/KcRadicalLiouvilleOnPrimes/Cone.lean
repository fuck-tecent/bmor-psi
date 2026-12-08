import Mathlib
import Conjectures.Goldbach.KcRadicalLiouvilleOnPrimes.Leaf

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueInterface
open DampedLayers
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
def Blue_kr:Prop:= ∃ N₀:ℕ, ∀ N≥ N₀, ∀ b:Bool,Pass N b (scale N)
end GoldbachOffline.BlueInterface
end

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueMoments
open DampedLayers BlueInterface SparseCutoffInterface ReflectedSieveEndgame SignedWindows
open CenteredMomentBudget
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem blue_of_centered_moment_budget_kr : ∃ A:ℝ,0< A/\
    ((∃ N₀:ℕ, ∀ N≥ N₀,
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
        (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
        ∀ r:ℕ,r< q->Nat.Coprime q r-> ∃ J:ℕ->ℝ,
          (∀ a∈Icc 1 (thinCutoff A N),Nat.Coprime N (d*a)->0< J a)/\
          (∑ a∈(Icc 1 (thinCutoff A N)).filter (fun a=>Nat.Coprime N (d*a)),
            layerMomentCost N l u q r (d*a) (J a))<=scale N/4)->Blue_kr):=by
  classical
  obtain ⟨A,hA,M,hTail⟩ :=eventual_thin_cutoff
  refine ⟨A,hA,?_⟩
  rintro ⟨N₀,hInput⟩
  refine ⟨max M N₀,fun N hN b=> ?_⟩
  obtain ⟨hK,hKN,hKbudget,hS⟩ :=hTail N ((le_max_left M N₀).trans hN)
  let K:=thinCutoff A N
  change 0< K at hK
  change K<=N at hKN
  change (K:ℝ)<=scale N/4 at hKbudget
  have hscale:0<=scale N:=by
    have hK0:0<=(K:ℝ):=Nat.cast_nonneg _
    linarith only [hKbudget,hK0]
  unfold Pass
  intro l u hlu huN q d hq hd hql hdl r hr t ht0 ht1
  have hNonunit:(¬Nat.Coprime N d\/ ¬Nat.Coprime q r)->
      ∀ a∈Icc 1 K, |muLayer N l u q r (d*a) t| ≤ 1:=by
    intro hn a _
    apply muLayer_le_one_of_nonunit ht0 ht1
    rcases hn with hn|hn
    · exact Or.inl (fun h=>hn (Nat.Coprime.of_dvd_right (dvd_mul_right d a) h))
    · exact Or.inr hn
  have hPlain (h : ∀ a∈Icc 1 K, |muLayer N l u q r (d*a) t| ≤ 1) :
      (∑ a∈Icc 1 K, |muLayer N l u q r (d*a) t|)<=scale N/2:=by
    refine (sum_le_sum h).trans ?_
    rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    linarith only [hKbudget,hscale]
  have hMain:(∑ a∈Icc 1 K, |muLayer N l u q r (d*a) t|)<=scale N/2:=by
    by_cases hd' : Nat.Coprime N d
    · by_cases hr' : Nat.Coprime q r
      · obtain ⟨J,hJ,hB⟩ :=hInput N ((le_max_right M N₀).trans hN)
          l u hlu huN q d hq hd hql hdl hd' r hr hr'
        have hEach (a:ℕ) (ha:a∈Icc 1 K) :
            |muLayer N l u q r (d*a) t| <=
              (if Nat.Coprime N (d*a) then layerMomentCost N l u q r (d*a) (J a) else 0)+1:=by
          by_cases hUnit:Nat.Coprime N (d*a)
          · rw [if_pos hUnit]
            exact (muLayer_le_centered_moments (hJ a ha hUnit) ht0 ht1).trans (by linarith)
          · rw [if_neg hUnit,zero_add]
            exact muLayer_le_one_of_nonunit ht0 ht1 (Or.inl hUnit)
        refine (sum_le_sum hEach).trans ?_
        rw [sum_add_distrib, <-sum_filter,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
          nsmul_eq_mul,mul_one]
        linarith only [hB,hKbudget]
      · exact hPlain (hNonunit (Or.inr hr'))
    · exact hPlain (hNonunit (Or.inl hd'))
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    change |lambdaLayer N l u q r d t| <=scale N
    exact (discardedControlsLambda hd hK hKN ht0 ht1).trans
      ((add_le_add hMain (hS l u q r d hd)).trans_eq (by ring))
  · simp only [ite_true]
    change |muLayer N l u q r d t| <=scale N
    have ha:1∈Icc 1 K:=mem_Icc.mpr ⟨le_rfl,hK⟩
    have hOne : |muLayer N l u q r d t| <= ∑ a∈Icc 1 K, |muLayer N l u q r (d*a) t| :=by
      simpa only [mul_one] using
        (single_le_sum (f:=fun a=> |muLayer N l u q r (d*a) t|) (fun a _=>abs_nonneg _) ha)
    exact hOne.trans (hMain.trans (by linarith only [hscale]))
end GoldbachOffline.BlueMoments
end

section
open Finset ArithmeticFunction
namespace GoldbachOffline.BlueAggregateBudget
open DampedLayers BlueInterface ReflectedSieveEndgame BlueMoments CenteredMomentBudget
open FourthMomentOnly AggregateScale TotientBudget
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem blue_of_signed_and_fourth_budget_kr : ∃ A:ℝ,0< A/\
    ((∃ C₀ C₄:ℝ,0≤ C₀/\0≤ C₄/\ ∃ N₀:ℕ, ∀ N≥ N₀,
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
      (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
      ∀ r:ℕ,r< q->Nat.Coprime q r-> ∃ J:ℕ->ℝ,
        (∀ a∈Icc 1 (thinCutoff A N),Nat.Coprime N (d*a)->0< J a)/\
        signedBudget N l u q r d (thinCutoff A N) J<=scale N/8/\
        massBudget N l u q r d (thinCutoff A N)<=C₀*primeCount N/\
        fourthBudget N l u q r d (thinCutoff A N) J<=C₄*primeCount N/(loglog N)^2)->Blue_kr):=by
  obtain ⟨A,hA,hB⟩ :=blue_of_centered_moment_budget_kr
  refine ⟨A,hA,?_⟩
  rintro ⟨C₀,C₄,hC₀,hC₄,N₀,hI⟩
  obtain ⟨T,_,hT⟩ :=exists_threshold_unsignedCost C₀ C₄ (1/8) hC₀ hC₄ (by norm_num)
  obtain ⟨M,hM⟩ :=eventually_loglog_ge T
  apply hB
  refine ⟨max N₀ M,fun N hN l u hlu huN q d hq hd hql hdl hU r hr hrU=> ?_⟩
  obtain ⟨J,hJ,hS,h0,h4⟩ :=hI N ((le_max_left N₀ M).trans hN)
    l u hlu huN q d hq hd hql hdl hU r hr hrU
  refine ⟨J,hJ,?_⟩
  let K:=thinCutoff A N
  have hP:0<=primeCount N:=by unfold primeCount;positivity
  have hUs:=hT (P:=primeCount N) (hM N ((le_max_right N₀ M).trans hN)) hP
    (massBudget_nonneg N l u q r d K) (fourthBudget_nonneg N l u q r d K J) h0 h4
  change (∑ a∈unitLayers N d K,layerMomentCost N l u q r (d*a) (J a))<=scale N/4
  have hscale:primeCount N/loglog N=scale N:=rfl
  rw [hscale] at hUs
  exact (layerCost_sum_le N l u q r d K J).trans (by linarith only [hS,hUs])
end GoldbachOffline.BlueAggregateBudget
end

section
open Finset Filter Real ArithmeticFunction
open scoped Classical
noncomputable section
namespace GoldbachOffline.BlueSignedOnly
open DampedLayers BlueInterface ReflectedSieveEndgame BlueAggregateBudget
open BlueUnsigned RawSigned
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem blue_of_raw_signed_budget_kr : ∃ A:ℝ,0< A/\
    ((∃ N₀:ℕ, ∀ N≥ N₀,
      ∀ l u:ℕ,l≤ u->u≤ N-> ∀ q d:ℕ,0< q->0< d->
        (q:ℝ)<=Real.log ((N:ℝ)+2)->(d:ℝ)<=Real.log ((N:ℝ)+2)->Nat.Coprime N d->
        ∀ r:ℕ,r< q->Nat.Coprime q r->
        remainingSignedBudget N l u q r d (thinCutoff A N)<=scale N/48)->Blue_kr):=by
  obtain ⟨A,hA,hClose⟩ :=blue_of_signed_and_fourth_budget_kr
  refine ⟨A,hA,?_⟩
  rintro ⟨NS,hS⟩
  obtain ⟨C₀,C₄,hC₀,hC₄,hU⟩ :=eventual_unsigned_budgets A
  obtain ⟨NU,hNU⟩ :=eventually_atTop.mp hU
  have hn:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLog:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  obtain ⟨NL,hNL⟩ :=eventually_atTop.mp (hLog.eventually_ge_atTop 1)
  apply hClose
  refine ⟨C₀,C₄,hC₀,hC₄,max NU (max NS NL),?_⟩
  intro N hN l u hlu huN q d hq hd hqs hds hND r hr hrc
  have hL₁:1<=Real.log (Real.log (N:ℝ)):=hNL N (by omega)
  have hL:0< Real.log (Real.log (N:ℝ)):=zero_lt_one.trans_le hL₁
  let K:=thinCutoff A N
  obtain ⟨J,hJ,hMom⟩ :=hNU N (by omega) q d r hq hd hqs hds hND hr hrc
  obtain ⟨hMass,hFourth⟩ :=hMom l u
  have hPos (a:ℕ) (ha:a∈Icc 1 K) (hND' : Nat.Coprime N (d*a)):0< J a:=
    (hJ a (mem_filter.mpr ⟨ha,hND'⟩)).2
  have hBound:signedBudget N l u q r d K J<=6*remainingSignedBudget N l u q r d K:=by
    unfold signedBudget remainingSignedBudget
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    exact centered_cost_le_raw _ _ _ hL (hJ a ha).1
  have hSigned:=hS N (by omega) l u hlu huN q d hq hd hqs hds hND r hr hrc
  exact ⟨J,hPos,by linarith only [hBound,hSigned],hMass,hFourth⟩
end GoldbachOffline.BlueSignedOnly
end
end

section
open Finset Filter Real
open scoped Classical
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open GoldbachOffline
open BlueInterface BlueSignedOnly BlueVMWindows BlueAggregateBudget ReflectedSieveEndgame
open FiniteSignedBudget DyadicBand DebtAbsorb AbsoluteLayers ThinError MassWindows WeightedWindows
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
def DyadicCancellation_kr:Prop:=
  ∃ C c:ℝ,0≤ C/\0< c/\ ∀ᶠ N:ℕ in atTop,
    ∀ q r D j x:ℕ,0< q->r< q->0< D->Nat.Coprime r q->Nat.Coprime N D->
      (q:ℝ)<=Real.log ((N:ℝ)+2)->(D:ℝ)<=4*Real.log ((N:ℝ)+2)^3->j<=2->
      cutoff N<=x->2*x<N->
      |window (lambdaWeight (maskMoment N q r D j (Real.log (Real.log (N:ℝ))))) x (2*x)| <=
        (C/(Real.log (N:ℝ))^c)*(x:ℝ)
theorem blue_of_dyadic_cancellation_kr (hD:DyadicCancellation_kr):Blue_kr:=by
  obtain ⟨C,c,hC,hc,hCancel⟩ :=hD
  obtain ⟨A,hA,hBlue⟩ :=blue_of_raw_signed_budget_kr
  obtain ⟨U,hU,hAbs⟩ :=eventually_abs_mass A
  have hn:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hL:=Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  apply hBlue
  apply eventually_atTop.mp
  filter_upwards [hCancel,hAbs,eventually_band,eventually_thin_error A 0 (by norm_num),
    eventually_less_than_budget A C U hC hU hc (show (0:ℝ)<1/48 by norm_num),
    hL.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hVM hMass hBand hSize hDebt hL1 hN2
  intro l u hlu huN q d hq hd hqs hds hND r hr hrc
  have hlog:0< Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1< N by omega))
  have hγ:0< Real.log (N:ℝ)/2:=by positivity
  have hγA:Real.log (N:ℝ)/2<=Real.log (cutoff N:ℝ):=(hBand.2.2 _ le_rfl).1
  have hη:0<=C/(Real.log (N:ℝ))^c:=by positivity
  have hF:=remainingSignedBudget_le_from_dyadic (K:=thinCutoff A N) (d:=d)
    hlu hBand.1 hN2 hγ hγA hη hL1 (U:=U*primeCount N)
    (fun j hj=>hMass q d r j hq hd hr hrc hqs hds hj) (by
      intro a ha j hj x hx hxn
      obtain ⟨ha',hUnit⟩ :=mem_filter.mp ha
      obtain ⟨ha1,haK⟩ :=mem_Icc.mp ha'
      exact hVM q r (d*a) j x hq hr (Nat.mul_pos hd ha1) hrc.symm hUnit hqs
        (hSize.2.2.2.2 d a hds haK) hj hx hxn)
  exact hF.trans (hDebt.trans_eq (by ring))
end GoldbachOffline.BlueDyadicOnly
end
end

section
open Filter Finset ArithmeticFunction GoldbachQuasiRh GoldbachTypeI GoldbachVaughan
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open BlueVaughan BlueVMWindows WeightedWindows MassWindows SquareMask DyadicBand
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 2000000 in
def GenuineTightPolylogProgressions_kr (c:ℝ) (E k:ℕ):Prop:=
  ∃ C₀:ℝ,0≤ C₀/\ ∃ x₁:ℕ,
    ∀ (x h D R r:ℕ) [NeZero R],
      x₁<=x->2*x<h->(h:ℝ)<=65*(x:ℝ)*(Real.log (x:ℝ))^6->
      0<D->D.Coprime h->PoolAvoids x h D->
      4*R<=x->r.Coprime R->(R:ℝ)<=3*Real.log (x:ℝ)->TightBlockCaps x h D R->
      ∀ J∈(range (q6j x)).powersetCard (3*k),
        ∀ q N1 N2:ℕ,1≤q->(q:ℝ)≤(x:ℝ)^(1/20:ℝ)->
          q.Coprime h->N1<=N2->q*N2<=2*x->
          |∑ m∈Ioc N1 N2,q07 (q1n x) h m *
              bluePatternWeight R r x h k D E J (q*m)| <=
            C₀*(x:ℝ)/((q:ℝ)*(Real.log (x:ℝ))^(2+c))
end GoldbachOffline.BlueDyadicOnly
end
end

section
open Filter Finset ArithmeticFunction GoldbachQuasiRh GoldbachTypeI GoldbachVaughan
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open BlueVaughan BlueVMWindows WeightedWindows MassWindows SquareMask DyadicBand
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 2000000 in
private def TightPolylogVaughanBlockEndpoint_kr (E:ℕ) (δ:ℝ):Prop:=
  ∃ C:ℝ,0≤ C/\ ∃ x₀:ℕ,256≤ x₀/\
    ∀ (x h Ch D R r:ℕ) [NeZero R],
      x₀<=x->1<=Ch->16*Ch+1<=x->(Ch:ℝ)<=65*(Real.log (x:ℝ))^(6:ℝ)->
      2*x<h->h<=Ch*x->0<D->D.Coprime h->PoolAvoids x h D->
      4*R<=x->r.Coprime R->(R:ℝ)<=3*Real.log (x:ℝ)->TightBlockCaps x h D R->
      |∑ n∈Ioc x (2*x),vonMangoldt n*blueWeight R r h D E n| <=
        C*(x:ℝ)*(Real.log (x:ℝ))^(-δ)
set_option maxHeartbeats 2000000 in
private theorem tight_polylog_vaughan_endpoint_of_rows_kr
    (hGRH:q7f (1/2:ℝ)) {c:ℝ} (hc:0<c) (E:ℕ)
    (hRows : ∀ k:ℕ,1≤k->GenuineTightPolylogProgressions_kr c E k) :
    TightPolylogVaughanBlockEndpoint_kr E (min (c/2) (1/640)):=by
  obtain ⟨k,hk,hV⟩ :=signed_dyadic_vaughan_tight_progressions
    (Θ:=(3/4:ℝ)) (by norm_num) (by norm_num) (tight_polylog_grh_of_half hGRH) E hc
  obtain ⟨C₀,hC₀,x₁,hRow⟩ :=hRows k hk
  obtain ⟨C,hC,x₀,hx₀,hVaughan⟩ :=hV hC₀
  refine ⟨C,hC.le,max x₀ x₁,hx₀.trans (le_max_left _ _),?_⟩
  intro x h Ch D R r _ hx hCh hRoom hChLog hLow hHigh hD hDH hPool hR hr hRLog hCaps
  apply hVaughan x h Ch D R r ((le_max_left _ _).trans hx)
    hCh hRoom hChLog hLow hHigh hD hDH hPool hR hr
  intro J hJ q N1 N2 hq hqSize hqH hNN hN₂
  have he:2*q0z (3/4:ℝ)=1/20:=by norm_num [q0z]
  rw [he] at hqSize
  have hhCh:(h:ℝ)<=(Ch:ℝ)*(x:ℝ):=by exact_mod_cast hHigh
  have hhPolylog:(h:ℝ)<=65*(x:ℝ)*(Real.log (x:ℝ))^6:=by
    refine hhCh.trans ((mul_le_mul_of_nonneg_right hChLog (by positivity)).trans_eq ?_)
    rw [Real.rpow_ofNat]
    ring
  exact hRow x h D R r ((le_max_right _ _).trans hx) hLow hhPolylog hD hDH hPool hR hr hRLog hCaps
    J hJ q N1 N2 hq hqSize hqH hNN hN₂
end GoldbachOffline.BlueDyadicOnly
end
end

section
open Filter Finset ArithmeticFunction GoldbachQuasiRh GoldbachTypeI GoldbachVaughan
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open BlueVaughan BlueVMWindows WeightedWindows MassWindows SquareMask DyadicBand
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 2000000 in
private def TightPolylogVaughanBlockEndpointUniform_kr (δ:ℝ):Prop:=
  ∃ C:ℝ,0≤ C/\ ∃ x₀:ℕ,256≤ x₀/\
    ∀ (x h Ch D R r E:ℕ) [NeZero R],
      x₀<=x->1<=Ch->16*Ch+1<=x->(Ch:ℝ)<=65*(Real.log (x:ℝ))^(6:ℝ)->
      2*x<h->h<=Ch*x->0<D->D.Coprime h->PoolAvoids x h D->
      4*R<=x->r.Coprime R->(R:ℝ)<=3*Real.log (x:ℝ)->TightBlockCaps x h D R->E<=2->
      |∑ n∈Ioc x (2*x),vonMangoldt n*blueWeight R r h D E n| <=
        C*(x:ℝ)*(Real.log (x:ℝ))^(-δ)
set_option maxHeartbeats 2000000 in
private theorem tight_polylog_vaughan_uniform_of_each_kr {δ:ℝ}
    (h : ∀ E:ℕ,E≤2->TightPolylogVaughanBlockEndpoint_kr E δ) :
    TightPolylogVaughanBlockEndpointUniform_kr δ:=by
  obtain ⟨C₀,hC₀,x₀,hx₀,h₀⟩ :=h 0 (by norm_num)
  obtain ⟨C₁,hC₁,x₁,_,h₁⟩ :=h 1 (by norm_num)
  obtain ⟨C₂,hC₂,x₂,_,h₂⟩ :=h 2 (by norm_num)
  let C:=C₀+C₁+C₂
  let X:=max x₀ (max x₁ x₂)
  refine ⟨C,by dsimp [C];positivity,X,hx₀.trans (le_max_left _ _),?_⟩
  intro x h Ch D R r E _ hx hCh hRoom hChLog hLow hHigh hD hDH hPool hR hr hRLog hCaps hE
  have hx256:(256:ℝ)<=x:=by exact_mod_cast hx₀.trans ((le_max_left x₀ (max x₁ x₂)).trans hx)
  have hLog:0<=Real.log (x:ℝ):=Real.log_nonneg (by linarith)
  have hScale {Cb:ℝ} (hCb:Cb<=C) :
      Cb*(x:ℝ)*(Real.log (x:ℝ))^(-δ)<=C*(x:ℝ)*(Real.log (x:ℝ))^(-δ):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb (by positivity))
      (Real.rpow_nonneg hLog _)
  interval_cases E
  · exact (h₀ x h Ch D R r ((le_max_left _ _).trans hx) hCh hRoom hChLog hLow hHigh hD hDH
      hPool hR hr hRLog hCaps).trans (hScale (by dsimp [C];linarith))
  · exact (h₁ x h Ch D R r ((le_max_left x₁ x₂).trans ((le_max_right x₀ _).trans hx))
      hCh hRoom hChLog hLow hHigh hD hDH hPool hR hr hRLog hCaps).trans (hScale (by dsimp [C];linarith))
  · exact (h₂ x h Ch D R r ((le_max_right x₁ x₂).trans ((le_max_right x₀ _).trans hx))
      hCh hRoom hChLog hLow hHigh hD hDH hPool hR hr hRLog hCaps).trans (hScale (by dsimp [C];linarith))
end GoldbachOffline.BlueDyadicOnly
end
end

section
open Filter Finset ArithmeticFunction GoldbachQuasiRh GoldbachTypeI GoldbachVaughan
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.BlueDyadicOnly
open BlueVaughan BlueVMWindows WeightedWindows MassWindows SquareMask DyadicBand
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 2000000 in
theorem dyadicCancellation_of_tight_polylog_progressions_kr
    (hGRH:q7f (1/2:ℝ)) {c:ℝ} (hc:0<c)
    (hRows : ∀ E:ℕ,E≤2-> ∀ k:ℕ,1≤k->GenuineTightPolylogProgressions_kr c E k) :
    DyadicCancellation_kr:=by
  let δ:=min (c/2) (1/640)
  have hδ:0<δ:=lt_min (half_pos hc) (by norm_num)
  obtain ⟨C,hC,x₀,hx₀,hBound⟩ :=tight_polylog_vaughan_uniform_of_each_kr (δ:=δ)
    fun E hE ↦ tight_polylog_vaughan_endpoint_of_rows_kr hGRH hc E (hRows E hE)
  refine ⟨C*2^δ,δ,by positivity,hδ,?_⟩
  have hNat:Tendsto (fun n:ℕ ↦ (n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hlog:=Real.tendsto_log_atTop.comp hNat
  have hlogLog:=Real.tendsto_log_atTop.comp hlog
  have hThreshold:=eventually_all_blocks (eventually_ge_atTop x₀)
  filter_upwards [eventually_vaughan_band_geometry,eventually_tightBlockCaps,eventually_blue_residue_log_cap,
    eventually_band,hThreshold,
    hlogLog.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)]
    with N hGeo hTightGeo hLogGeo hBand hLarge hL hN
  intro q r D j x hq hr hD hqr hND hqSize hDSize hj hx hNx
  obtain ⟨Ch,hCh,hRoom,hChL,hNCh,hqRoom,hDPool⟩ :=hGeo x q D hx hqSize hDSize
  have hx₁:1<=x:=by omega
  have hPool:=pool_avoids_of_small (h:=N) hx₁ hD hDPool
  have hCaps:=hTightGeo x D q Ch hx hqSize hDSize hChL hNCh
  have hRLog:=hLogGeo x q hx hqSize
  let:NeZero q:= ⟨hq.ne'⟩
  have hUn:=hBound x N Ch D q r j (hLarge x hx) hCh hRoom hChL hNx hNCh hD hND.symm
    hPool hqRoom hqr hRLog hCaps hj
  have hlogN:0< Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hxlog:=(hBand.2.2 x hx).1
  have hRate:(Real.log (x:ℝ))^(-δ)<=((Real.log (N:ℝ))/2)^(-δ):=
    Real.rpow_le_rpow_of_nonpos (by positivity) hxlog (neg_nonpos.mpr hδ.le)
  change 1<=Real.log (Real.log (N:ℝ)) at hL
  rw [dyadic_maskMoment_eq_vaughan_div hr,abs_div,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) j)]
  calc
    _<= |∑ n∈Ioc x (2*x),vonMangoldt n*blueWeight q r N D j n| :=
      div_le_self (abs_nonneg _) (one_le_pow₀ hL)
    _<=C*(x:ℝ)*(Real.log (x:ℝ))^(-δ):=hUn
    _<=C*(x:ℝ)*((Real.log (N:ℝ))/2)^(-δ):=mul_le_mul_of_nonneg_left hRate (by positivity)
    _=_:=by
      rw [Real.rpow_neg (by positivity:0<=Real.log (N:ℝ)/2),
        Real.div_rpow hlogN.le (by norm_num:0<=(2:ℝ)),inv_div]
      ring
set_option maxHeartbeats 2000000 in
theorem Blue_of_Tight_Polylog_Progressions_kr
    (hGRH:q7f (1/2:ℝ)) {c:ℝ} (hc:0<c)
    (hRows : ∀ E:ℕ,E≤2-> ∀ k:ℕ,1≤k->GenuineTightPolylogProgressions_kr c E k) :
    GoldbachOffline.BlueInterface.Blue_kr:=
  blue_of_dyadic_cancellation_kr (dyadicCancellation_of_tight_polylog_progressions_kr hGRH hc hRows)
end GoldbachOffline.BlueDyadicOnly
end
end

section
open Finset Filter GoldbachQuasiRh GoldbachTypeI
open GoldbachOffline.BlueDyadicOnly GoldbachOffline.PrimePowerMark
open GoldbachOffline.DyadicBand (TightBlockCaps)
open GoldbachOffline.SparseZeroMarker GoldbachOffline.SquareMask
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.SparseMarkedAssembly
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
structure TightGroupContext_kr (K:ℝ) (x H q N1 N2 k D0 R0 a0:ℕ) (J:Finset ℕ)
    (P:Finset (Finset ℕ)) (dt:PatternDivisorData) (b:Finset ℕ->ℕ->ℕ):Prop where
  shift_lo:2*x<H
  shift_log:(H:ℝ)<=65*(x:ℝ)*(Real.log (x:ℝ))^6
  sq_pos:0<D0
  sq_unit:D0.Coprime H
  mod_pos:0<R0
  mod_log:(R0:ℝ)<=3*Real.log (x:ℝ)
  caps:TightBlockCaps x H D0 R0
  vaughan_pos:0<q
  vaughan_cap:(q:ℝ)<=(x:ℝ)^(1/20:ℝ)
  vaughan_unit:q.Coprime H
  window_order:N1<=N2
  window_cap:q*N2<=2*x
  pool_assumption : ∀ i<q6j x,∀ p∈q02 x H i,¬p∣D0*R0
  base_small:a0<groupF D0*groupR D0 R0
  base_unit:a0.Coprime (groupF D0*groupR D0 R0)
  base_mask:a0 ≡ H [MOD groupF D0]
  witness:ExactWitness (3/4:ℝ) 8 K x H q N1 N2 k J P dt
  reduced : ∀ T∈P,∀ e∈dt.D_main,viable H (groupF D0) a0 (groupR D0 R0) q T e->
    (b T e).Coprime ((q*(∏ p∈T,p))*(groupR D0 R0/(((H-a0)/groupF D0).gcd (groupR D0 R0))))
end GoldbachOffline.SparseMarkedAssembly
end
end

section
open Finset Filter GoldbachQuasiRh GoldbachTypeI
open GoldbachOffline.BlueDyadicOnly GoldbachOffline.PrimePowerMark
open GoldbachOffline.DyadicBand (TightBlockCaps)
open GoldbachOffline.SparseZeroMarker GoldbachOffline.SquareMask
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.SparseMarkedAssembly
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
def TightHigherGroup_kr (second:Bool) (j k:ℕ) (K:ℝ):Prop:=
  ∃ C:ℝ,0≤C/\ ∀ᶠ x:ℕ in atTop,
    ∀ (H q N1 N2 D0 R0 a0:ℕ) (J:Finset ℕ) (P:Finset (Finset ℕ))
      (dt:PatternDivisorData) (b:Finset ℕ->ℕ->ℕ),
      TightGroupContext_kr K x H q N1 N2 k D0 R0 a0 J P dt b->
      |higherGroupedValue second H q N1 N2 D0 R0 a0 j P dt b|<=C*tightRate x q
theorem genuine_tight_polylog_of_two_groups_kr {j k:ℕ} (hj:j<=2)
    (hFirst : ∀ K:ℝ,0<K->TightHigherGroup_kr false j k K)
    (hSecond : ∀ K:ℝ,0<K->TightHigherGroup_kr true j k K) :
    GenuineTightPolylogProgressions_kr (1/20:ℝ) j k:=by
  have hGRH:=tight_half_plane_of_pinned_GRH
  obtain ⟨K,hK,xs,hxs,hs⟩ :=exact_marked_source (Θ:=3/4) (by norm_num) (by norm_num)
    (tight_polylog_grh_of_half hGRH) k (8:ℝ)
  obtain ⟨C₁,hC₁,h₁⟩ :=hFirst K hK
  obtain ⟨C₂,hC₂,h₂⟩ :=hSecond K hK
  let A₀:ℝ:=(anchorBound 8 3 1+2)^2
  have hA₀:0<=A₀:=sq_nonneg _
  obtain ⟨C₀,hC₀,xz,hxz,hzero⟩ :=grouped_zero_on_marked_witness (Θ:=3/4) (by norm_num) hA₀
  let C:=64+C₀+C₁+C₂
  have hNat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLL:=((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hNat).eventually_ge_atTop 1
  obtain ⟨x₁,hThreshold⟩ :=Filter.eventually_atTop.mp
    ((eventually_ge_atTop xs).and ((eventually_ge_atTop xz).and
      (hLL.and (eventually_tight_sparse_error.and (eventually_tight_zero_decay.and (h₁.and h₂))))))
  refine ⟨C,by dsimp only [C];positivity,x₁,?_⟩
  intro x H D0 R0 r0 _ hx₁ hLow hHX hD hDH _ hRoom hr0 hRlog hCaps J hJ q N1 N2 hq hQ hqH hN hqN
  obtain ⟨hx,hxz',hLL,hErr,hZRate,h₁,h₂⟩ :=hThreshold x hx₁
  let F:=groupF D0
  let R:=groupR D0 R0
  have hx16:16<=x:=hxs.trans hx
  have hx1:1<=x:=by omega
  have hqp:0<q:=hq
  have hHp:0<H:=by omega
  have hRp:0<R0:=Nat.pos_of_ne_zero (NeZero.ne R0)
  have hR:0<R:=by
    dsimp only [R,groupR]
    exact Nat.div_pos (Nat.le_of_dvd hRp (Nat.gcd_dvd_right ..)) (Nat.gcd_pos_of_pos_right _ hRp)
  have hdvd:D0<=D0^2:=by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right D0 hD
  have hpool:=pool_avoids_of_small (h:=H) hx1 (Nat.mul_pos hD hRp)
    ((Nat.mul_le_mul_right R0 hdvd).trans hCaps.2.2)
  have hAvoid : ∀ i<q6j x,∀ p∈q02 x H i,¬p∣D0*R0:=by
    intro i _ p hp
    exact (q1z hp).coprime_iff_not_dvd.mp (hpool i p hp)
  have hNlt:q*N2<H:=hqN.trans_lt hLow
  have hX1:(1:ℝ)<=x:=by exact_mod_cast hx1
  have hHcap:H<=x^2:=by
    have hb:=hCaps.1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (show (101/100:ℝ)<=2 by norm_num))
    rw [Real.rpow_ofNat] at hb
    exact_mod_cast hb
  have hQ' : (q:ℝ)<=(x:ℝ)^(1/10:ℝ):=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hRnat:R<=R0:=Nat.div_le_self _ _
  have hR' : (R:ℝ)<=x:=by exact_mod_cast (hRnat.trans (show R0<=x by omega))
  have hRlog' : (R:ℝ)<=3*(Real.log (x:ℝ))^(1:ℝ):=by
    rw [Real.rpow_one]
    exact (show (R:ℝ)<=R0 by exact_mod_cast hRnat).trans hRlog
  have htNonneg:0<=tightRate x q:=by
    unfold tightRate
    have hl:0<=Real.log (x:ℝ):=Real.log_nonneg hX1
    positivity
  have hRate:=blueProgression_eq_literal_q07 x H q N1 N2 k R0 r0 D0 j J
  have hFull : |blueProgression x H q N1 N2 k R0 r0 D0 j J|<=C*tightRate x q:=by
    obtain ⟨P,dt,hw⟩ :=hs x H q N1 N2 J hx hLow hHcap hq hqH hN hqN hJ
    rcases blue_progression_same_witness hx16 hHcap hqp hqH hD hDH hRp hr0 hN hNlt hAvoid hw
      with hnone | ⟨a0,ha0,haUnit,haMask,_,b,hb,hDecompose⟩
    · rw [hnone j hj,abs_zero]
      exact mul_nonneg (by dsimp only [C];positivity) htNonneg
    · have hk:TightGroupContext_kr K x H q N1 N2 k D0 R0 a0 J P dt b:=
        ⟨hLow,hHX,hD,hDH,hRp,hRlog,hCaps,hqp,hQ,hqH,hN,hqN,hAvoid,ha0,haUnit,haMask,hw,
          fun T hT e he hV=>(hb T hT e he hV).2⟩
      let g:=((H-a0)/F).gcd R
      obtain ⟨_,hAmp⟩ :=exact_witness_anchor_bounds (F:=F) (a0:=a0) hw hx16 hLL
        (C:=3) (B:=1) (by norm_num) (by norm_num) hR hRlog' hj
      have hAnchor (e:ℕ) (he:e∈dt.D_main) : |anchor0 g j e|<=A₀*(1+Real.log (Real.log (x:ℝ)))^4:=by
        refine (hAmp e he).1.trans ?_
        change A₀*(Real.log (Real.log (x:ℝ)))^4<=A₀*(1+Real.log (Real.log (x:ℝ)))^4
        have hW:0<=Real.log (Real.log (x:ℝ)):=zero_le_one.trans hLL
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW (by linarith only) _) hA₀
      have hz' :=hzero x H F a0 R q N1 N2 hxz' hHp hR hqp hN hHX hR' hQ' P dt
        (anchor0 g j) (viable H F a0 R q) b hw.card hw.coeffMass hw.rough hw.pattern hAnchor
        (fun T hT e he hv=>(hb T hT e he hv).2)
      have hz : |group0 H F a0 R q N1 N2 j P dt b|<=C₀*tightRate x q:=by
        have h' :=mul_le_mul_of_nonneg_left (hZRate q hqp) hC₀.le
        exact hz'.trans (by simpa only [mul_assoc] using h')
      have he : |blueProgression x H q N1 N2 k R0 r0 D0 j J-
          (group0 H F a0 R q N1 N2 j P dt b+group1 H F a0 R q N1 N2 j P dt b+
            group2 H F a0 R q N1 N2 j P dt b)|<=64*tightRate x q:=
        (hDecompose j hj).trans (hErr q j hqp hQ hj)
      have hf : |group1 H F a0 R q N1 N2 j P dt b|<=C₁*tightRate x q:=
        h₁ H q N1 N2 D0 R0 a0 J P dt b hk
      have hd : |group2 H F a0 R q N1 N2 j P dt b|<=C₂*tightRate x q:=
        h₂ H q N1 N2 D0 R0 a0 J P dt b hk
      exact (blue_grouped_triangle he hz hf hd).trans_eq (by dsimp only [C];ring)
  rw [<-hRate]
  refine hFull.trans_eq ?_
  unfold tightRate
  rw [mul_div_assoc]
  norm_num
theorem blue_from_two_tight_groups_kr
    (hFirst : ∀ j≤2,∀ k:ℕ,1≤k-> ∀ K:ℝ,0<K->TightHigherGroup_kr false j k K)
    (hSecond : ∀ j≤2,∀ k:ℕ,1≤k-> ∀ K:ℝ,0<K->TightHigherGroup_kr true j k K) :
    GoldbachOffline.BlueInterface.Blue_kr:=by
  apply Blue_of_Tight_Polylog_Progressions_kr tight_half_plane_of_pinned_GRH (c:=1/20) (by norm_num)
  intro j hj k hk
  exact genuine_tight_polylog_of_two_groups_kr hj (hFirst j hj k hk) (hSecond j hj k hk)
end GoldbachOffline.SparseMarkedAssembly
end
end

section
open Finset GoldbachRoughEuler
open ErdosStraus.PrimeEstimates.Mertens
open scoped Classical BigOperators
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 1000000 in
theorem firstMarkSparsePrincipal_bound_kr {A:ℝ} (hA:0<=A) :
    ∃ C:ℝ,0< C/\ ∀ (x h q F R g:ℕ) (S:Finset ℕ) (c J:ℕ->ℝ) (Δ β B:ℝ),
      0< x->2<=Real.log (x:ℝ)->0< h->
      0< q->0< F->0< R->0< g->g∣R->0<=Δ->0<=β->0<=B->
      (∀ e∈S,0< e)->
      (∀ e∈S,q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h->
        ((h*(F*R*e):ℕ):ℝ)<=(x:ℝ)^A/\
        ((q*(R/g):ℕ):ℝ)<=(x:ℝ)^A/\
        (((e*g*h)*(q*(R/g)):ℕ):ℝ)<=(x:ℝ)^A/\
        |J e| <=β*(Δ/((F*e*g:ℕ):ℝ)))->
      (∑ e∈S, |c e|/(e:ℝ))<=B*(Real.log (x:ℝ))^(1/10:ℝ)->
      |firstMarkSparsePrincipal x h q F R g S c J| <=
        C*β*B*(Δ/((q*F*R:ℕ):ℝ))*(Real.log (Real.log (x:ℝ)))^3/
          (Real.log (x:ℝ))^(1/5:ℝ):=by
  obtain ⟨Cr,hCr,hRough⟩ :=guarded_rounded_cutoff_saving_kr hA
  obtain ⟨Ct,hCt,hTotient⟩ :=nat_totient_ratio_loglog hA
  refine ⟨Cr*Ct*Ct,by positivity,?_⟩
  intro x h q F R g S c J Δ β B hx hxlog hh hq hF hR hg hgR hΔ hβ hB hE hrow hMass
  let a:=Real.log (x:ℝ)
  let l:=Real.log a
  let M:=q*(R/g)
  let W:=Δ/((q*F*R:ℕ):ℝ)
  let U:=Cr*Ct*Ct*β*W*l^3/a^(3/10:ℝ)
  have ha:0< a:=by dsimp [a];linarith
  have hl:0< l:=Real.log_pos (by change 1< Real.log (x:ℝ);linarith)
  have hl3:0<=l^3:=by positivity
  have hAPos:0< a^(3/10:ℝ):=Real.rpow_pos_of_pos ha _
  have hW:0<=W:=by dsimp [W];positivity
  have hU:0<=U:=by dsimp only [U];positivity
  have hM:0< M:=Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd hR hgR) hg)
  have hx' : (0:ℝ)< x:=by exact_mod_cast hx
  have hQR:0< q*F*R:=Nat.mul_pos (Nat.mul_pos hq hF) hR
  have hfiber (e:ℕ) (heS:e∈S) :
      |if q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h then
        c e*J e*firstMarkRoughFactor x h (F*R*e) (e*g*h) M else 0| <=U*(|c e|/(e:ℝ)):=by
    have he:=hE e heS
    split_ifs with hv
    · let E:=e*g*h
      let D:=F*e*g
      have he' : (0:ℝ)<e:=by exact_mod_cast he
      have hE' : 0<E:=Nat.mul_pos (Nat.mul_pos he hg) hh
      have hD:0<D:=Nat.mul_pos (Nat.mul_pos hF he) hg
      obtain ⟨hguard,hMpoly,hEpoly,hJ⟩ :=hrow e heS hv
      have hr:=hRough x h (F*R*e) E M hxlog hx hh (Nat.mul_pos (Nat.mul_pos hF hR) he) hE' hM hguard
      have hr' : |firstMarkRoughFactor x h (F*R*e) E M| <=density E M*(Cr*l/a^(3/10:ℝ)):=hr
      have hT1:=hTotient (x:ℝ) hx' hxlog M hM hMpoly
      have hT2:=hTotient (x:ℝ) hx' hxlog (E*M) (Nat.mul_pos hE' hM) hEpoly
      have hT1n:0<=(M:ℝ)/(M.totient:ℝ):=by positivity
      have hT2n:0<=((E*M:ℕ):ℝ)/((E*M).totient:ℝ):=by positivity
      have hn1:0<=β*(Δ/(D:ℝ)):=by positivity
      have hn2:0<=density E M*(Cr*l/a^(3/10:ℝ)):=by unfold density;positivity
      have hDpos:(0:ℝ)<D:=by exact_mod_cast hD
      have hScale:=width_mul_density_scale (h:=h) hgR hD hM Δ
      have hDenScale:Δ/((q*e*F*R:ℕ):ℝ)=W/(e:ℝ):=by
        have hQr:((q*e*F*R:ℕ):ℝ)=((q*F*R:ℕ):ℝ)*(e:ℝ):=by push_cast;ring
        rw [hQr]
        dsimp [W]
        field_simp
      change (Δ/(D:ℝ))*density E M=(Δ/((q*e*F*R:ℕ):ℝ))*((M:ℝ)/(M.totient:ℝ))*
        (((E*M:ℕ):ℝ)/((E*M).totient:ℝ)) at hScale
      rw [hDenScale] at hScale
      have hb0:(M:ℝ)/(M.totient:ℝ)*(((E*M:ℕ):ℝ)/((E*M).totient:ℝ))<=(Ct*l)*(Ct*l):=
        mul_le_mul hT1 hT2 hT2n (by positivity)
      rw [abs_mul,abs_mul]
      calc
        _<= |c e| * ((β*(Δ/(D:ℝ)))*(density E M*(Cr*l/a^(3/10:ℝ)))):=by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hJ hr' (abs_nonneg _) hn1) (abs_nonneg _)
        _= |c e| * (β*(W/(e:ℝ))*((M:ℝ)/(M.totient:ℝ)*(((E*M:ℕ):ℝ)/((E*M).totient:ℝ)))*(Cr*l/a^(3/10:ℝ))):=by
          rw [show (β*(Δ/(D:ℝ)))*(density E M*(Cr*l/a^(3/10:ℝ)))=
            β*((Δ/(D:ℝ))*density E M)*(Cr*l/a^(3/10:ℝ)) by ring,hScale]
          ring
        _<= |c e| * (β*(W/(e:ℝ))*((Ct*l)*(Ct*l))*(Cr*l/a^(3/10:ℝ))):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb0 (by positivity)) (by positivity)
        _=U*(|c e|/(e:ℝ)):=by dsimp only [U];ring
    · rw [abs_zero]
      positivity
  let T:=firstMarkSparsePrincipal x h q F R g S c J
  calc
    |T| <= ∑ e∈S, |if q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h then
      c e*J e*firstMarkRoughFactor x h (F*R*e) (e*g*h) M else 0| :=abs_sum_le_sum_abs _ _
    _<= ∑ e∈S,U*(|c e|/(e:ℝ)):=Finset.sum_le_sum hfiber
    _=U*(∑ e∈S, |c e|/(e:ℝ)):=by rw [Finset.mul_sum]
    _<=U*(B*a^(1/10:ℝ)):=mul_le_mul_of_nonneg_left hMass hU
    _=_:=by
      have hp:a^(1/10:ℝ)/a^(3/10:ℝ)=(a^(1/5:ℝ))⁻¹:=by
        rw [<-Real.rpow_sub ha,show (1/10:ℝ)-3/10=-(1/5) by norm_num,Real.rpow_neg ha.le]
      change U*(B*a^(1/10:ℝ))=(Cr*Ct*Ct)*β*B*W*l^3/a^(1/5:ℝ)
      dsimp only [U]
      rw [show Cr*Ct*Ct*β*W*l^3/a^(3/10:ℝ)*(B*a^(1/10:ℝ))=
        (Cr*Ct*Ct)*β*B*W*l^3*(a^(1/10:ℝ)/a^(3/10:ℝ)) by ring,hp]
      simp only [div_eq_mul_inv]
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset ArithmeticFunction GoldbachRoughEuler GoldbachOffline.PrimePowerMark
open scoped Classical BigOperators ArithmeticFunction.Moebius
noncomputable section
namespace GoldbachOffline.CoprimeMoebius
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 1000000 in
theorem firstMark_reflected_high_signed_kr {A:ℝ} (hA:0<=A) :
    ∃ C:ℝ,0< C/\ ∀ (x h q F R g P Q:ℕ) (S:Finset ℕ) (c:ℕ->ℝ) (B η:ℝ),
      0< x->2<=Real.log (x:ℝ)->0< h->P<=Q->Q<=h->
      0< q->0< F->0< R->0< g->g∣R->0<=B->0< η->
      (∀ e∈S,0< e)->
      (∀ e∈S,q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h->
        ((h*(F*R*e):ℕ):ℝ)<=(x:ℝ)^A/\
        ((q*(R/g):ℕ):ℝ)<=(x:ℝ)^A/\
        (((e*g*h)*(q*(R/g)):ℕ):ℝ)<=(x:ℝ)^A)->
      (∑ e∈S, |c e|/(e:ℝ))<=B*(Real.log (x:ℝ))^(1/10:ℝ)->
      |firstMarkSparsePrincipal x h q F R g S c (reflectedMarkedHigh h F g P Q ((x:ℝ)^η))| <=
        C*B*(((Q:ℝ)-P)/((q*F*R:ℕ):ℝ))*(Real.log (Real.log (x:ℝ)))^3/
          (η^2*(Real.log (x:ℝ))^(11/5:ℝ)):=by
  obtain ⟨C,hC,hBound⟩ :=firstMarkSparsePrincipal_bound_kr hA
  refine ⟨C,hC,?_⟩
  intro x h q F R g P Q S c B η hx hxlog hh hPQ hQH hq hF hR hg hgR hB hη hE hrow hMass
  let β:=1/(η^2*(Real.log (x:ℝ))^2)
  let Δ:=(Q:ℝ)-P
  let J:=reflectedMarkedHigh h F g P Q ((x:ℝ)^η)
  have hΔ:0<=Δ:=sub_nonneg.mpr (by exact_mod_cast hPQ)
  have hx1:1<(x:ℝ):=by
    by_contra! hn
    have h:=Real.log_nonpos (by positivity:0<=(x:ℝ)) hn
    linarith
  have hlog:0< Real.log (x:ℝ):=by linarith
  have hβ:0<=β:=by dsimp [β];positivity
  have ha (e:ℕ) (he:e∈S) (hc:q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h) :
      ((h*(F*R*e):ℕ):ℝ)<=(x:ℝ)^A/\((q*(R/g):ℕ):ℝ)<=(x:ℝ)^A/\
      (((e*g*h)*(q*(R/g)):ℕ):ℝ)<=(x:ℝ)^A/\ |J e| <=β*(Δ/((F*e*g:ℕ):ℝ)):=by
    obtain ⟨h1,h2,h3⟩ :=hrow e he hc
    exact ⟨h1,h2,h3,(reflectedMarked_exact_split hPQ hQH (Nat.mul_pos (Nat.mul_pos hF (hE e he)) hg) hx1 hη).2.2⟩
  have hh' :=hBound x h q F R g S c J Δ β B hx hxlog hh hq hF hR hg hgR hΔ hβ hB hE ha hMass
  refine hh'.trans_eq ?_
  have hpow:(Real.log (x:ℝ))^2*(Real.log (x:ℝ))^(1/5:ℝ)=(Real.log (x:ℝ))^(11/5:ℝ):=by
    rw [<-Real.rpow_natCast (Real.log (x:ℝ)) 2,<-Real.rpow_add hlog]
    congr 1
    norm_num
  rw [<-hpow]
  dsimp only [β,Δ]
  ring
end GoldbachOffline.CoprimeMoebius
end
end

section
open Finset Filter ArithmeticFunction GoldbachRoughEuler GoldbachTypeI
open GoldbachOffline.CoprimeMoebius
open ErdosStraus.PrimeEstimates.Mertens
open scoped ArithmeticFunction.Moebius Classical Topology
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem eventually_firstMark_actual_sieve_kr (hGRH:GoldbachQuasiRh.q7f (1/2:ℝ))
    {a:ℝ} (ha:0<=a) :
    ∃ C Cₘ Cₐ J D:ℝ,0<C/\0<Cₘ/\0<Cₐ/\0<J/\0<D/\
      ∀ᶠ x:ℕ in atTop,
        ∀ (h q F R g P Q:ℕ) (S:Finset ℕ) (c:ℕ->ℝ) (b:Finset ℕ->ℕ->ℕ) (B:ℝ),
          0<h->0<q->0<F->0<R->0<g->g∣R->P<=Q->Q<=h->0<=B->
          (q:ℝ)<=(x:ℝ)^(1/20:ℝ)->(R:ℝ)<=(x:ℝ)^(1/100:ℝ)->(h:ℝ)<=(x:ℝ)^(101/100:ℝ)->
          (∀ T∈originalRoughFamily x h,0<sourceRoughProduct T/\
            (sourceRoughProduct T:ℝ)<=(x:ℝ)^(1/400:ℝ))->
          (∀ e∈S,0<e/\(e:ℝ)≤(x:ℝ)^(1/400:ℝ))->
          (∀ e∈S,q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h->
            ((h*(F*R*e):ℕ):ℝ)<=(x:ℝ)^a/\((q*(R/g):ℕ):ℝ)<=(x:ℝ)^a/\
            (((e*g*h)*(q*(R/g)):ℕ):ℝ)<=(x:ℝ)^a)->
          (∀ T∈originalRoughFamily x h, ∀ e∈S,sparsePatternGuard q h F R T e->
            (b T e).Coprime ((q*sourceRoughProduct T)*(R/g))/\
            (((e*g*h)*((q*sourceRoughProduct T)*(R/g)):ℕ):ℝ)<=(x:ℝ)^a)->
          ((originalRoughFamily x h).card:ℝ)*(∑ e∈S, |c e|)<=(x:ℝ)^(1/100:ℝ)->
          (∑ e∈S, |c e|/(e:ℝ))<=B*(Real.log (x:ℝ))^(1/10:ℝ)->
          let X:=(x:ℝ)
          let L:=Real.log X
          let y:=X^(101/100:ℝ)
          let L' :=Real.log y
          let W' :=Real.log L'
          let V:=W'^(4*Real.exp 2+2)
          let d:=(Q:ℝ)-P
          let v:=((q*F*R:ℕ):ℝ)
          |firstMarkedSieveSum x h q F R S c (sparseNormalizedFirst h q F R g P Q b)| <=
            C*(X/(q:ℝ))*X^(-(3/100:ℝ)) +
            Cₘ*B*(d/v)*(Real.log L)^3/L^(11/5:ℝ) +
            Cₐ*B*L^(2/5:ℝ)*W' * (d*(J*V/L'^3)+(h:ℝ)*(D*L'^(-(12:ℝ))))/v:=by
  obtain ⟨C,K,J,D,hC,hK,hJ,hD,hline⟩ :=eventually_firstMark_rescaled_remainder hGRH (A:=12) (by norm_num)
  obtain ⟨Cₘ,hCₘ,hm⟩ :=firstMark_reflected_high_signed_kr ha
  obtain ⟨Cₚ,hCₚ,hlo⟩ :=firstMark_reflected_low_grouped ha
  obtain ⟨Cᵣ,hCᵣ,hrmass⟩ :=rough_subsets_abs_harmonic
  refine ⟨C+Cₚ,Cₘ/((3/4:ℝ)^2),Cᵣ*K,J,D,by positivity,by positivity,by positivity,hJ,hD,?_⟩
  have hnat:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hlog:=(Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 2
  have hlog' :=(Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num:(0:ℝ)<101/100)).comp hnat)).eventually_ge_atTop 2
  filter_upwards [hnat.eventually hline,hlog,hlog',eventually_ge_atTop (2:ℕ)] with x hline hL hL' hx
  intro h q F R g P Q S c b B hh hq hF hR hg hgR hPQ hQH hB hQ hRpow hHpow hT hE hPoly hRows hCount hCoeff
  dsimp only
  let X:ℝ:=x
  let L:=Real.log X
  let y:=X^(101/100:ℝ)
  let L' :=Real.log y
  let W' :=Real.log L'
  let V:=W'^(4*Real.exp 2+2)
  let d:=(Q:ℝ)-P
  let v:=((q*F*R:ℕ):ℝ)
  let row:=sparseNormalizedFirst h q F R g P Q b
  let j:ℕ->ℝ:=fun e ↦ (μ (e*g):ℝ)*reflectedLiDifference h (F*e*g) P Q
  let Eabs:=d*(J*V/L'^3)+(h:ℝ)*(D*L'^(-(12:ℝ)))
  let Pabs:=originalRoughFamily x h
  have hx0:0<x:=by omega
  have hx1:1<X:=by
    change 1<(x:ℝ)
    exact_mod_cast (show 1<x by omega)
  have hx0' : 0<X:=by linarith
  change 2<=L at hL
  change 2<=L' at hL'
  have hL0:0<L:=by linarith
  have hL'0:0<L' :=by linarith
  have hW' : 0<=W' :=Real.log_nonneg (by linarith:1<=L')
  have hV0:0<=V:=Real.rpow_nonneg hW' _
  have hd0:0<=d:=sub_nonneg.mpr (by exact_mod_cast hPQ)
  have hEabs:0<=Eabs:=by dsimp only [Eabs];positivity
  have hM {T:Finset ℕ} (hTi:T∈Pabs):0<(q*sourceRoughProduct T)*(R/g):=
    Nat.mul_pos (Nat.mul_pos hq (hT T hTi).1) (Nat.div_pos (Nat.le_of_dvd hR hgR) hg)
  have hDg {e:ℕ} (hEi:e∈S):0<F*e*g:=Nat.mul_pos (Nat.mul_pos hF (hE e hEi).1) hg
  have hEg {e:ℕ} (hEi:e∈S):0<e*g*h:=Nat.mul_pos (Nat.mul_pos (hE e hEi).1 hg) hh
  have hApprox (T:Finset ℕ) (hTi:T∈Pabs) (e:ℕ) (hEi:e∈S)
      (hguard:sparsePatternGuard q h F R T e) :
      |row T e-j e*density (e*g*h) ((q*sourceRoughProduct T)*(R/g))|<=
        C*X^(91/100:ℝ)+(K*W'*Eabs)/((q*sourceRoughProduct T*e*F*R:ℕ):ℝ):=by
    have ha:=hline q (sourceRoughProduct T) e F R g h P Q (b T e) hPQ hQH hgR
      (hDg hEi) (hM hTi) (hEg hEi) hQ (hT T hTi).2 (hE e hEi).2 hRpow hHpow (hRows T hTi e hEi hguard).1
    let D₀:=F*e*g
    let M:=(q*sourceRoughProduct T)*(R/g)
    let E:=e*g*h
    let A:=signedFirstMarkWindow ((h-Q-1)/D₀) ((h-P-1)/D₀) (b T e) M E
    let B₀:=reflectedLiDifference h D₀ P Q*density E M
    have hSame : |A-B₀|<=C*X^(91/100:ℝ)+(K*W'*Eabs)/((q*sourceRoughProduct T*e*F*R:ℕ):ℝ):=by
      change |A-firstMarkDensity E M*reflectedLiDifference h D₀ P Q|<=_ at ha
      simpa only [B₀,show firstMarkDensity E M=density E M from rfl,mul_comm (reflectedLiDifference h D₀ P Q)] using ha
    have hμ : |(μ (e*g):ℝ)|<=1:=by exact_mod_cast abs_moebius_le_one (n:=e*g)
    change |(μ (e*g):ℝ)*A-((μ (e*g):ℝ)*reflectedLiDifference h D₀ P Q)*density E M|<=_
    rw [show (μ (e*g):ℝ)*A-((μ (e*g):ℝ)*reflectedLiDifference h D₀ P Q)*density E M=
      (μ (e*g):ℝ)*(A-B₀) by dsimp only [B₀];ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans (by simpa only [one_mul] using hSame)
  have hAr:(∑ T∈Pabs,(1:ℝ)/(sourceRoughProduct T:ℝ))<=Cᵣ*L^(3/10:ℝ):=
    hrmass x h Pabs hL original_rough_is_powerset
  obtain ⟨hHam,_⟩ :=sparse_product_two_masses Pabs S sourceRoughProduct id c hAr hCoeff
    (fun T hTi=>hT T hTi) (fun e hEi=>hE e hEi)
    (show 0<=X^(1/400:ℝ) by positivity) (by positivity)
  have hHam' : (∑ T∈Pabs, ∑ e∈S, |c e|/((sourceRoughProduct T*e:ℕ):ℝ))<=(Cᵣ*B)*L^(2/5:ℝ):=by
    rw [Finset.sum_comm]
    refine hHam.trans_eq ?_
    rw [show Cᵣ*L^(3/10:ℝ)*(B*L^(1/10:ℝ))=(Cᵣ*B)*(L^(3/10:ℝ)*L^(1/10:ℝ)) by ring,
       <-Real.rpow_add hL0,show (3/10:ℝ)+1/10=2/5 by norm_num]
  have hErr:=firstMarkedSieve_with_remainder x h q F R g S c j row (show 1<=x by omega) hq hQ
    hC.le (by positivity:0<=K*W'*Eabs) ((sparse_count_eq x h S c).trans_le hCount) hHam' hApprox
  have hHigh:=hm x h q F R g P Q S c B (3/4:ℝ) hx0 hL hh hPQ hQH hq hF hR hg hgR hB
    (by norm_num) (fun e he=>(hE e he).1) hPoly hCoeff
  have hLow:=hlo x h q F R g P Q S c hx0 hL hPQ hQH hq hQ hCount (fun T hTi e he hv ↦
    ⟨hDg he,hEg he,hM hTi,(hRows T hTi e he hv).2⟩)
  have hSplit:=firstMark_reflected_sparse_exact_split x h q F R g P Q S c hPQ hQH hF hg
    (fun e he=>(hE e he).1) hx1 (η:=3/4) (by norm_num)
  have hLow' : Cₚ*(X/(q:ℝ))*X^(-(18/100:ℝ))<=Cₚ*(X/(q:ℝ))*X^(-(3/100:ℝ)):=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)) (by positivity)
  have htri : |firstMarkedSieveSum x h q F R S c row|<=
      |firstMarkedSieveSum x h q F R S c row-firstMarkSparsePrincipal x h q F R g S c j|+
      (|firstMarkSparsePrincipal x h q F R g S c (reflectedMarkedLow h F g P Q (X^(3/4:ℝ)))| +
       |firstMarkSparsePrincipal x h q F R g S c (reflectedMarkedHigh h F g P Q (X^(3/4:ℝ)))|):=by
    have ht:firstMarkedSieveSum x h q F R S c row=
        (firstMarkedSieveSum x h q F R S c row-firstMarkSparsePrincipal x h q F R g S c j)+
            firstMarkSparsePrincipal x h q F R g S c j:=by ring
    have hSplit' : firstMarkSparsePrincipal x h q F R g S c j=_:=hSplit
    nth_rw 1 [ht]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [hSplit']
    exact abs_add_le ..
  exact (htri.trans (add_le_add hErr (add_le_add (hLow.trans hLow') hHigh))).trans_eq (by
    change C*(X/(q:ℝ))*X^(-(3/100:ℝ))+(Cᵣ*B)*L^(2/5:ℝ)*(K*W'*Eabs)/v +
      (Cₚ*(X/(q:ℝ))*X^(-(3/100:ℝ))+Cₘ*B*(d/v)*(Real.log L)^3/((3/4:ℝ)^2*L^(11/5:ℝ)))=_
    ring)
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset Filter GoldbachQuasiRh GoldbachTypeI
open GoldbachOffline.PrimePowerMark
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.SparseMarkedAssembly
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem eventually_group1_common_rate_kr (hGRH:q7f (1/2:ℝ)) (A K:ℝ) :
    ∃ C:ℝ,0<C/\ ∀ᶠ x:ℕ in atTop,
      ∀ (H D0 R0 a0 q N1 N2 k j:ℕ) (J:Finset ℕ) (P:Finset (Finset ℕ))
        (dt:PatternDivisorData) (b:Finset ℕ->ℕ->ℕ),
        0<D0->0<R0->0<q->2*x<H->N1<=N2->q*N2<=2*x->j<=2->
        (H:ℝ)<=65*(x:ℝ)*(Real.log (x:ℝ))^6->
        (R0:ℝ)<=3*Real.log (x:ℝ)->
        (((D0^2):ℕ):ℝ)<=(x:ℝ)^(1/20:ℝ)->
        (q:ℝ)<=(x:ℝ)^(1/20:ℝ)->
        ExactWitness (3/4:ℝ) A K x H q N1 N2 k J P dt->
        (∀ i<q6j x,∀ p∈q02 x H i,¬p∣D0*R0)->
        let F:=D0^2
        let R:=R0/(F.gcd R0)
        let g:=((H-a0)/F).gcd R
        a0<F*R->
        (∀ T∈P,∀ e∈dt.D_main,viable H F a0 R q T e->
          (b T e).Coprime ((q*(∏ p∈T,p))*(R/g)))->
        |group1 H F a0 R q N1 N2 j P dt b|<=
          C*(x:ℝ)/((q:ℝ)*(Real.log (x:ℝ))^(41/20:ℝ)):=by
  obtain ⟨C,Cm,Ca,Jc,Dc,hC,hCm,hCa,hJc,hDc,hSieve⟩ :=
    eventually_firstMark_actual_sieve_kr hGRH (a:=11/10) (by norm_num)
  obtain ⟨U,hU,hRaw⟩ :=
    eventual_firstMark_raw_to_common_rate C Cm Ca Jc Dc hC.le hCm.le hCa.le hJc.le hDc.le
  have hAbs:=eventual_anchor_absorb_rate (b:=4) (δ:=1/20) (by norm_num) (by norm_num)
  have hLogLog : ∀ᶠ x:ℕ in atTop,1≤Real.log (Real.log (x:ℝ)):=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  let B:=Real.exp ((2*K)/Real.log 2)
  let α0:=(anchorBound A 3 1+2)^2
  have hB:0<B:=Real.exp_pos _
  have hα0:0<α0:=by
    have hAnch:0<=anchorBound A 3 1:=by
      unfold anchorBound
      have h3:=Real.log_nonneg (by norm_num:(1:ℝ)<=3)
      have h2:=Real.log_pos (by norm_num:(1:ℝ)<2)
      positivity
    dsimp only [α0]
    positivity
  refine ⟨α0*(U*(1+B)),by positivity,?_⟩
  filter_upwards [hSieve,tendsto_natCast_atTop_atTop.eventually hRaw,
    tendsto_natCast_atTop_atTop.eventually hAbs,hLogLog,eventual_first_group_caps,
    eventually_ge_atTop (16:ℕ)] with x hSieveX hRawX hAbsX hLL hCaps hx
  intro H D0 R0 a0 q N1 N2 k j J P dt b hD0 hR0 hq hHlo hN hQx hj hHup hR0up hFx hqx hw ha
  dsimp only
  let X:=(x:ℝ)
  let F:=D0^2
  let R:=R0/(F.gcd R0)
  let g:=((H-a0)/F).gcd R
  intro ha0 hb
  have hx0:0<x:=by omega
  have hx1:1<=x:=by omega
  have hHH:0<H:=by omega
  have hF:0<F:=pow_pos hD0 _
  have hR:0<R:=Nat.div_pos (Nat.le_of_dvd hR0 (Nat.gcd_dvd_right ..))
    (Nat.gcd_pos_of_pos_left _ hF)
  have hg:0<g:=Nat.gcd_pos_of_pos_right _ hR
  have hgR:g∣R:=Nat.gcd_dvd_right _ _
  have hRle:(R:ℝ)<=R0:=by
    have ht:R<=R0:=Nat.div_le_self _ _
    exact_mod_cast ht
  have hRlp:(R:ℝ)<=3*(Real.log X)^(1:ℝ):=by
    rw [Real.rpow_one]
    exact hRle.trans hR0up
  have hRpow:(R:ℝ)<=X^(1/100:ℝ):=(hRle.trans hR0up).trans hCaps.1
  have hHpow:(H:ℝ)<=X^(101/100:ℝ):=hHup.trans hCaps.2
  obtain ⟨hAH,hRough,hPat,hPoly,hRows⟩ :=first_group_actual_geometry hw hx1 (by omega)
    ha hHpow hFx hRpow hqx ha0 b hb
  let Amp:=sharedAnchorAmplitude x A 3 1
  let coeff:=(coeffNormalized dt (rawFirstAnchor g j) Amp).c
  obtain ⟨hAmp,hAmpBound⟩ :=raw_first_anchor_bounds hw hx hLL (C:=3) (B:=1)
    (by norm_num) (by norm_num) (F:=F) (a0:=a0) hR hRlp hj
  obtain ⟨hCount,hRecip⟩ :=
    first_normalized_witness_count_and_reciprocal hw hx0 (g:=g) (j:=j) hAmp hAmpBound
  let P0:=q*N1
  let Q0:=q*N2
  let val:=firstMarkedSieveSum x H q F R dt.D_main coeff
    (sparseNormalizedFirst H q F R g P0 Q0 b)
  have hPQ:P0<=Q0:=Nat.mul_le_mul_left _ hN
  have hQH:Q0<=H:=hQx.trans hHlo.le
  have hQ:(Q0:ℝ)<=2*X:=by dsimp only [Q0,X];exact_mod_cast hQx
  let d:=(Q0:ℝ)-P0
  let v:=((q*F*R:ℕ):ℝ)
  have hd:0<=d:=sub_nonneg.mpr (by exact_mod_cast hPQ)
  have hdX:d<=2*X:=(sub_le_self _ (Nat.cast_nonneg _)).trans hQ
  have hv:(q:ℝ)<=v:=by
    have hn:q<=q*F*R:=by rw [mul_assoc];exact Nat.le_mul_of_pos_right q (Nat.mul_pos hF hR)
    dsimp only [v]
    exact_mod_cast hn
  have hq0:(0:ℝ)<q:=by exact_mod_cast hq
  have hraw:=hSieveX H q F R g P0 Q0 dt.D_main coeff b B hHH hq hF hR hg hgR
    hPQ hQH hB.le hqx hRpow hHpow hRough hPat hPoly hRows hCount hRecip
  have hval:=hRawX (q:ℝ) v d (H:ℝ) B val hq0 hv hd hdX (Nat.cast_nonneg _) hHup hB.le hraw
  have hval' : |val|<=U*(1+B)*(X/(q:ℝ))/(Real.log X)^(2+2*(1/20):ℝ):=by
    norm_num only [show (2:ℝ)+2*(1/20)=21/10 by norm_num]
    exact hval
  have hs:=hAbsX (q:ℝ) α0 (U*(1+B)) val hq0 hα0.le (by positivity) hval'
  have hEq:group1 H F a0 R q N1 N2 j P dt b=Amp*val:=
    group1_eq_actual_first_sieve hw hAH ha b hAmp
  rw [hEq]
  have hAmpEq:Amp=α0*(Real.log (Real.log X))^(4:ℝ):=by
    dsimp only [Amp,α0,sharedAnchorAmplitude,X]
    rw [Real.rpow_ofNat]
  rw [hAmpEq]
  have hbnd:(2:ℝ)+(1/20)=41/20:=by norm_num
  rw [hbnd] at hs
  exact hs.trans_eq (by ring)
end GoldbachOffline.SparseMarkedAssembly
end
end

section
open Finset Filter
open GoldbachOffline.BlueDyadicOnly
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.SparseMarkedAssembly
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem TightGroupContext_kr.square_cap {K:ℝ} {x H q N1 N2 k D0 R0 a0:ℕ} {J:Finset ℕ}
    {P:Finset (Finset ℕ)} {dt:GoldbachTypeI.PatternDivisorData} {b:Finset ℕ->ℕ->ℕ}
    (h:TightGroupContext_kr K x H q N1 N2 k D0 R0 a0 J P dt b) :
    ((D0^2:ℕ):ℝ)<=(x:ℝ)^(1/100:ℝ):=by
  have hh:D0^2<=D0^2*R0:=Nat.le_mul_of_pos_right _ h.mod_pos
  exact (show ((D0^2:ℕ):ℝ)<=((D0^2*R0:ℕ):ℝ) by exact_mod_cast hh).trans h.caps.2.1
theorem tight_first_group_kr {j:ℕ} (hj:j<=2) (k:ℕ) (K:ℝ):TightHigherGroup_kr false j k K:=by
  obtain ⟨C,hC,hgroup⟩ :=eventually_group1_common_rate_kr tight_half_plane_of_pinned_GRH (8:ℝ) K
  refine ⟨C,hC.le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hgroup] with x hx hgroup
  intro H q N1 N2 D0 R0 a0 J P dt b h
  have hxR:(1:ℝ)<=x:=by exact_mod_cast hx
  have hF:((D0^2:ℕ):ℝ)<=(x:ℝ)^(1/20:ℝ):=
    h.square_cap.trans (Real.rpow_le_rpow_of_exponent_le hxR (by norm_num))
  have hb:=hgroup H D0 R0 a0 q N1 N2 k j J P dt b h.sq_pos h.mod_pos h.vaughan_pos
    h.shift_lo h.window_order h.window_cap hj h.shift_log h.mod_log hF
    h.vaughan_cap h.witness h.pool_assumption h.base_small h.reduced
  simpa only [higherGroupedValue,Bool.false_eq_true,ite_false,groupF,groupR,tightRate,mul_div_assoc] using hb
theorem blue_from_tight_second_group_kr
    (hSecond : ∀ j≤2,∀ k:ℕ,1≤k-> ∀ K:ℝ,0<K->TightHigherGroup_kr true j k K) :
    GoldbachOffline.BlueInterface.Blue_kr:=
  blue_from_two_tight_groups_kr (fun _ hj k _ K _=>tight_first_group_kr hj k K) hSecond
end GoldbachOffline.SparseMarkedAssembly
end
end

section
open Finset Nat
open ErdosStraus.PrimeEstimates.Mertens
open scoped Classical
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem guarded_totient_at_rounded_cutoff_kr {C:ℝ} (hC:0<=C) :
    ∃ K:ℝ,0<K/\ ∀ (x h d M:ℕ),2≤Real.log (x:ℝ)->0<x->
      0<h->0<d->0<M->((h*d:ℕ):ℝ)<=(x:ℝ)^C->
      let L:=(Real.log (x:ℝ))^(3/10:ℝ)
      let R:= ⌈10*L⌉₊+1
      let S:=(primesUpTo (GoldbachTypeI.q1n x)).filter (fun p=> ¬p∣h)
      |∑ T∈(range (R+1)).biUnion (fun k=>S.powersetCard k),
        if (∏ p∈T,p).Coprime d then
          (-1:ℝ)^T.card/(((∏ p∈T,p)*M).totient:ℝ) else 0| <=
            (1/(M.totient:ℝ))*(K*Real.log (Real.log (x:ℝ))/L):=by
  obtain ⟨K,hK,h⟩ :=GoldbachRoughEuler.guarded_rounded_cutoff_saving_kr hC
  refine ⟨K,hK,?_⟩
  intro x hShift d M hx hx0 hh hd hM hBd
  let L:=(Real.log (x:ℝ))^(3/10:ℝ)
  let R:= ⌈10*L⌉₊+1
  let S:=(primesUpTo (GoldbachTypeI.q1n x)).filter (fun p=> ¬p∣hShift)
  let E:= ∏ p∈S,p
  let TS:=(range (R+1)).biUnion (fun k=>S.powersetCard k)
  have hSP : ∀ p∈S,p.Prime:=fun p hp=>(mem_primesUpTo.mp ((mem_filter.mp hp).1)).1
  have hE:0<E:=prod_pos (fun p hp=>(hSP p hp).pos)
  have hρ:0<eulerFactor E M:=by
    unfold eulerFactor
    exact div_pos (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hE hM))
  have hBase:GoldbachRoughEuler.density E M=eulerFactor E M*(1/(M.totient:ℝ)):=by
    unfold GoldbachRoughEuler.density eulerFactor
    ring
  have hsum:(∑ T∈TS,if (∏ p∈T,p).Coprime d then
      (-1:ℝ)^T.card*GoldbachRoughEuler.density E ((∏ p∈T,p)*M) else 0)=
      eulerFactor E M*(∑ T∈TS,if (∏ p∈T,p).Coprime d then
        (-1:ℝ)^T.card/(((∏ p∈T,p)*M).totient:ℝ) else 0):=by
    rw [mul_sum]
    refine sum_congr rfl (fun T hT=> ?_)
    have hTS:T⊆S:=by
      obtain ⟨k,_,hk⟩ :=mem_biUnion.mp hT
      exact (mem_powersetCard.mp hk).1
    by_cases hG:(∏ p∈T,p).Coprime d
    · have hEeq:=eulerFactor_mul_prod_of_dvd hE hM T
        (fun p hp=>hSP p (hTS hp)) (fun p hp=>dvd_prod_of_mem _ (hTS hp))
      unfold eulerFactor at hEeq
      rw [ite_eq_left hG,ite_eq_left hG]
      unfold GoldbachRoughEuler.density eulerFactor
      rw [hEeq]
      ring
    · rw [ite_eq_right hG,ite_eq_right hG,mul_zero]
  have hLarge:=h x hShift d E M hx hx0 hh hd hE hM hBd
  change |(∑ T∈TS,if (∏ p∈T,p).Coprime d then
      (-1:ℝ)^T.card*GoldbachRoughEuler.density E ((∏ p∈T,p)*M) else 0)| <=
        GoldbachRoughEuler.density E M*(K*Real.log (Real.log (x:ℝ))/L) at hLarge
  rw [hsum,abs_mul,abs_of_pos hρ,hBase,mul_assoc] at hLarge
  exact le_of_mul_le_mul_left hLarge hρ
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset MeasureTheory
open ErdosStraus.PrimeEstimates.Mertens
open scoped Classical
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem secondBoundary_signed_integral_kr {C₀:ℝ} (hC₀:0<=C₀) :
    ∃ C:ℝ,0< C/\ ∀ (x h d M:ℕ) (S:Finset (ℕ×ℕ)) (w:ℕ×ℕ->ℝ) (J Y l u:ℝ),
      2<=Real.log (x:ℝ)->0< x->0< h->0< d->0< M->
      4<=J->1<=Y->Y^9<=J->l<=u->
      (∀ a∈S,0< a.1/\IsPrimePow a.2/\ |w a| ≤ 1/\((h*(d*a.1*a.2):ℕ):ℝ)≤(x:ℝ)^C₀)->
      |∫ t in Set.Ioc l u, ∑ a∈S,
        (w a*secondBoundaryRoughTotient x h (d*a.1*a.2) M)*
          secondPrincipalBoundary J Y a.1 a.2 t| <=
          ((u-l)/(M.totient:ℝ))*
            (C*Real.log (Real.log (x:ℝ))/(Real.log (x:ℝ))^(3/10:ℝ))*
            ((1+Real.log Y)^2/(Real.log J)^2):=by
  obtain ⟨K,hK,H⟩ :=guarded_totient_at_rounded_cutoff_kr hC₀
  obtain ⟨B,hB,H'⟩ :=secondBoundary_integral_of_coeff_bound
  refine ⟨K*B,by positivity,?_⟩
  intro x h d M S w J Y l u hx hx₀ hh hd hM hJ hY hJY hlu hS
  let W:ℝ:=(1/(M.totient:ℝ))*(K*Real.log (Real.log (x:ℝ))/(Real.log (x:ℝ))^(3/10:ℝ))
  have hW:0<=W:=by
    dsimp [W]
    have hh:0<=Real.log (Real.log (x:ℝ)):=Real.log_nonneg (by linarith)
    positivity
  have hpoint (a:ℕ×ℕ) (ha:a∈S) :
      0< a.1/\IsPrimePow a.2/\ |w a*secondBoundaryRoughTotient x h (d*a.1*a.2) M| <=W:=by
    obtain ⟨hm,hA,hw,hExp⟩ :=hS a ha
    have hd' : 0< d*a.1*a.2:=Nat.mul_pos (Nat.mul_pos hd hm) (Nat.pos_of_ne_zero hA.ne_zero)
    have hs : |secondBoundaryRoughTotient x h (d*a.1*a.2) M| <=W:=
      H x h (d*a.1*a.2) M hx hx₀ hh hd' hM hExp
    refine ⟨hm,hA,?_⟩
    rw [abs_mul]
    exact (mul_le_mul hw hs (abs_nonneg _) (by norm_num)).trans_eq (one_mul W)
  refine (H' S (fun a=>w a*secondBoundaryRoughTotient x h (d*a.1*a.2) M)
    J Y l u W hJ hY hJY hlu hW hpoint).trans_eq ?_
  dsimp [W]
  ring
end GoldbachOffline.PrimePowerMark
end
end

section
noncomputable section
open Finset
namespace GoldbachOffline.BlueRoughAbs
open GoldbachRoughEuler
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets roughDepth)
open GoldbachOffline.PrimePowerMark (eulerFactor_mul_prod_of_dvd)
open ErdosStraus.PrimeEstimates.Mertens
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem unsigned_totient_kr :
    ∃ K:ℝ,0< K/\ ∀ (x h M:ℕ),2≤ Real.log (x:ℝ)->0< M->
      (∑ R∈roughSubsets x h,1/(((∏ p∈R,p)*M).totient:ℝ))<=
        (1/(M.totient:ℝ))*(K*(Real.log (x:ℝ))^(3/10:ℝ)):=by
  obtain ⟨K,hK,hD⟩ :=unsigned_density_kr
  refine ⟨K,hK,?_⟩
  intro x h M hx hM
  let E:= ∏ p∈pool x h,p
  have hE:0<E:=prod_pos (fun p hp=>(pool_prime hp).pos)
  have hp:0<eulerFactor E M:=by
    unfold eulerFactor
    exact div_pos (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hE hM))
  have he (R:Finset ℕ) (hR:R∈roughSubsets x h) :
      density E ((∏ p∈R,p)*M)=
        eulerFactor E M*(1/(((∏ p∈R,p)*M).totient:ℝ)):=by
    have hs:=rough_subset_pool hR
    have hi:eulerFactor E ((∏ p∈R,p)*M)=eulerFactor E M:=
      eulerFactor_mul_prod_of_dvd hE hM R (fun p hp=>pool_prime (hs hp))
      (fun p hp=>dvd_prod_of_mem _ (hs hp))
    change eulerFactor E ((∏ p∈R,p)*M)/(((∏ p∈R,p)*M).totient:ℝ)=_
    rw [hi]
    ring
  have hTot:=hD x h E M hx hE hM
  have hSum:(∑ R∈roughSubsets x h,density E ((∏ p∈R,p)*M))=
       eulerFactor E M*(∑ R∈roughSubsets x h,1/(((∏ p∈R,p)*M).totient:ℝ)):=by
    rw [mul_sum]
    exact sum_congr rfl he
  have hBase:density E M=eulerFactor E M*(1/(M.totient:ℝ)):=by
    unfold density eulerFactor
    ring
  rw [hSum,hBase,mul_assoc] at hTot
  exact le_of_mul_le_mul_left hTot hp
end GoldbachOffline.BlueRoughAbs
end
end

section
noncomputable section
open Finset
namespace GoldbachOffline.BlueSignedBulk
open GoldbachRoughEuler (density guarded_rounded_cutoff_saving_kr)
open GoldbachOffline.BlueRoughAbs (unsigned_totient_kr eulerFactor)
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets signedFactor)
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem bound_bulk_kr {C:ℝ} (hC:0<=C) :
    ∃ Kₛ Kₐ:ℝ,0< Kₛ/\0< Kₐ/\
      ∀ (x h d₀ E M:ℕ),2≤ Real.log (x:ℝ)->0< x->0< h->0< d₀->
      0< E->0< M->
      ∀ (P:Finset ℕ) (ell:ℕ->ℝ) (F:ℕ->Finset ℕ->ℝ) {D ε:ℝ},
      0< D->0<=ε->
      (∀ A∈P,0< A/\D≤ ell A/\((h*(d₀*A):ℕ):ℝ)≤(x:ℝ)^C)->
      (∀ A∈P,∀ R∈roughSubsets x h,(rprod R).Coprime (d₀*A)->
        |F A R+eulerFactor E (rprod R*M)/(ell A)^2| <=ε)->
      |bulkSum x h d₀ M P F| <=
       (density E M*(Kₛ*Real.log (Real.log (x:ℝ))/(Real.log (x:ℝ))^(3/10:ℝ))/(D^2) +
        (1/(M.totient:ℝ))*(Kₐ*(Real.log (x:ℝ))^(3/10:ℝ))*ε) *
          ∑ A∈P,1/(A:ℝ):=by
  obtain ⟨Kₛ,hKₛ,hS⟩ :=guarded_rounded_cutoff_saving_kr hC
  obtain ⟨Kₐ,hKₐ,hA⟩ :=unsigned_totient_kr
  refine ⟨Kₛ,Kₐ,hKₛ,hKₐ,?_⟩
  intro x h d₀ E M hx hx0 hh hd₀ hE hM P ell F D ε hD hε hP hF
  let RSet:=roughSubsets x h
  let Bₛ:=density E M*(Kₛ*Real.log (Real.log (x:ℝ))/(Real.log (x:ℝ))^(3/10:ℝ))
  let Bₐ:=(1/(M.totient:ℝ))*(Kₐ*(Real.log (x:ℝ))^(3/10:ℝ))
  have hBₛ:0<=Bₛ:=by
    have hLL:=Real.log_nonneg (show 1<=Real.log (x:ℝ) by linarith)
    dsimp [Bₛ,density]
    positivity
  have hBₐ:0<=Bₐ:=by dsimp [Bₐ];positivity
  let I A:= ∑ R∈RSet,signedFactor M (d₀*A) R*F A R
  let J A:= ∑ R∈RSet,signedDensity E M (d₀*A) R
  have hAbs:(∑ R∈RSet,1/((rprod R*M).totient:ℝ))<=Bₐ:=hA x h M hx hM
  have hSigned (A:ℕ) (hAp:A∈P) : |J A|<=Bₛ:=
    hS x h (d₀*A) E M hx hx0 hh (Nat.mul_pos hd₀ (hP A hAp).1) hE hM (hP A hAp).2.2
  have hErr (A:ℕ) (hAp:A∈P) :
      |I A+J A/(ell A)^2| <=Bₐ*ε:=by
    have he:I A+J A/(ell A)^2= ∑ R∈RSet,signedFactor M (d₀*A) R*
        (F A R+eulerFactor E (rprod R*M)/(ell A)^2):=by
      dsimp only [I,J]
      rw [sum_div,<-sum_add_distrib]
      apply sum_congr rfl
      intro R hR
      rw [<-signedFactor_euler E M (d₀*A) R]
      ring
    rw [he]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have ht (R:Finset ℕ) (hR:R∈RSet) :
        |signedFactor M (d₀*A) R*(F A R+eulerFactor E (rprod R*M)/(ell A)^2)| <=
          (1/((rprod R*M).totient:ℝ))*ε:=by
      by_cases hg:(rprod R).Coprime (d₀*A)
      · rw [abs_mul]
        exact mul_le_mul (signedFactor_abs_le _ _ _) (hF A hAp R hR hg)
          (abs_nonneg _) (by positivity)
      · simp only [signedFactor,rprod] at hg ⊢
        simp only [ite_eq_right hg,zero_mul,abs_zero]
        positivity
    exact (sum_le_sum ht).trans (by rw [<-sum_mul];exact mul_le_mul_of_nonneg_right hAbs hε)
  have hMarg (A:ℕ) (hAp:A∈P) : |I A|<=Bₛ/(D^2)+Bₐ*ε:=by
    have hEL:0< ell A:=hD.trans_le (hP A hAp).2.1
    have hLL:D^2<=(ell A)^2:=pow_le_pow_left₀ hD.le (hP A hAp).2.1 2
    have hJ : |J A/(ell A)^2|<=Bₛ/(D^2):=by
      rw [abs_div,abs_of_pos (pow_pos hEL _)]
      exact (div_le_div_of_nonneg_right (hSigned A hAp) (by positivity)).trans
        (div_le_div_of_nonneg_left hBₛ (by positivity) hLL)
    calc
      _= |(I A+J A/(ell A)^2)-J A/(ell A)^2| :=by rw [add_sub_cancel_right]
      _<= |I A+J A/(ell A)^2|+|J A/(ell A)^2| :=abs_sub _ _
      _<=_:=(add_le_add (hErr A hAp) hJ).trans_eq (add_comm ..)
  change |∑ A∈P,I A/(A:ℝ)|<=(Bₛ/(D^2)+Bₐ*ε)*(∑ A∈P,1/(A:ℝ))
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro A hAp
  have hAr:0<(A:ℝ):=by exact_mod_cast (hP A hAp).1
  rw [abs_div,abs_of_pos hAr]
  exact (div_le_div_of_nonneg_right (hMarg A hAp) hAr.le).trans_eq (by ring)
end GoldbachOffline.BlueSignedBulk
end
end

section
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets signedFactor)
open GoldbachOffline.BlueSignedBulk (rprod bulkSum bound_bulk_kr)
open GoldbachOffline.BlueRoughAbs (pool_prime rough_subset_pool)
open GoldbachOffline.CoprimeMoebius (restrictedMu)
open GoldbachOffline.D2BulkMoving (eventually_bulk_moving_principal)
open GoldbachRoughEuler (density)
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem eventually_secondBulk_original_integral_kr {C κ η s:ℝ} (hC:0<=C)
    (hκ:0< κ) (hκ₁:κ<1) (hη:0< η) (hs:1<=s) :
    ∃ Kₛ Kₐ Kₘ:ℝ,0< Kₛ/\0< Kₐ/\0≤ Kₘ/\
    ∀ᶠ x:ℕ in atTop, ∀ (h d₀ E M:ℕ) (P:Finset ℕ) {J l u:ℝ},
      16<=(x:ℝ)->2<=Real.log (x:ℝ)->0< h->0< d₀->0< E->0< M->
      4< J->((x:ℝ)^s)^(2*η)<=J->l<=u->u<=(x:ℝ)^s->
      (∀ A∈P,IsPrimePow A/\((h*(d₀*A):ℕ):ℝ)≤(x:ℝ)^C)->
      (∀ A∈P, ∀ T∈roughSubsets x h,(rprod T).Coprime (d₀*A)->
        ((E*(rprod T*M):ℕ):ℝ)<=(x:ℝ)^C)->
      let X:=(x:ℝ)^s
      let Y:=Real.exp ((Real.log X)^κ)
      let L:=Real.log (x:ℝ)
      let L₂:=Real.log L
      let Δ:=η*Real.log X
      let W:=Real.log (Real.log X)
      let ρ:=4*Real.exp 2+2
      |∫ t in Set.Ioc l u,secondBulkOriginal x h d₀ E M P J Y u t| <=
        (u-l)*((density E M*(Kₛ*L₂/L^(3/10:ℝ))/Δ^2 +
          (1/(M.totient:ℝ))*(Kₐ*L^(3/10:ℝ))*W^ρ/Δ^3)*(W+Kₘ)):=by
  obtain ⟨Kₛ,Kₐ,hKₛ,hKₐ,hBound⟩ :=bound_bulk_kr hC
  obtain ⟨D,hD,hMain⟩ :=eventually_bulk_moving_principal hC hκ hκ₁ hη
  obtain ⟨Kₘ,hKₘ,hMark⟩ :=secondBulk_active_mark_harmonic
  refine ⟨Kₛ,Kₐ*D,Kₘ,hKₛ,mul_pos hKₐ hD,hKₘ,?_⟩
  have hxCast:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hXat:Tendsto (fun n:ℕ=>(n:ℝ)^s) atTop atTop:=
    (tendsto_rpow_atTop (zero_lt_one.trans_le hs)).comp hxCast
  filter_upwards [hXat.eventually hMain] with x hMain
  intro h d₀ E M P J l u hx16 hx hh hd hE hM hJ hJx hlu hUx hP hpoly
  let X:=(x:ℝ)^s
  let Y:=Real.exp ((Real.log X)^κ)
  let L:=Real.log (x:ℝ)
  let L₂:=Real.log L
  let W:=Real.log (Real.log X)
  let ρ:=4*Real.exp 2+2
  let Δ:=η*Real.log X
  let ε:=D*W^ρ/Δ^3
  have hx₀:0< x:=by exact_mod_cast (show 0<(x:ℝ) by linarith)
  have hxR:0<(x:ℝ):=by exact_mod_cast hx₀
  have hxX:(x:ℝ)<=X:=by
    exact (Real.rpow_one (x:ℝ)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hs)
  have hXP:0< X:=hxR.trans_le hxX
  have hL:2<=L:=hx
  have hLX:2<=Real.log X:=hL.trans (Real.log_le_log hxR hxX)
  have hY:1<=Y:=Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hΔ:0<Δ:=mul_pos hη (by linarith)
  have hW:0<=W:=Real.log_nonneg (by linarith)
  have hε:0<=ε:=div_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hW _)) (pow_nonneg hΔ.le _)
  have hL₂:0<=L₂:=Real.log_nonneg (by linarith)
  let Bₛ:=density E M*(Kₛ*L₂/L^(3/10:ℝ))/Δ^2
  let Bₐ:=(1/(M.totient:ℝ))*(Kₐ*L^(3/10:ℝ))*ε
  have hBs:0<=Bₛ:=by dsimp [Bₛ,density];positivity
  have hBa:0<=Bₐ:=by dsimp [Bₐ];positivity
  have hPpos (A:ℕ) (hA:A∈P):0< A:=Nat.pos_of_ne_zero (hP A hA).1.ne_zero
  have H : |∫ t in Set.Ioc l u,secondBulkOriginal x h d₀ E M P J Y u t| <=
      (u-l)*((Bₛ+Bₐ)*(W+Kₘ)):=by
    apply secondBulk_integral_from_grouped hlu hPpos
    intro t ht
    let S:=secondBulkMarkSet P J Y t
    let ell:=fun A:ℕ=>Real.log (t/(A:ℝ))
    let FF:=secondBulkNormalizedRow E M J Y u t
    have hAct (A:ℕ) (hA:A∈S) :
        IsPrimePow A/\J*Y<=t/\(A:ℝ)*(A:ℝ)*Y<=t:=by
      obtain ⟨hAp,hAt⟩ :=mem_filter.mp hA
      exact ⟨(hP A hAp).1,hAt⟩
    have htScale (A:ℕ) (hA:A∈S):X^η<=t/(A:ℝ)/\t/(A:ℝ)<=X:=
      secondBulk_div_window hXP hJx hY (hAct A hA).1.pos
        (hAct A hA).2.1 (hAct A hA).2.2 ht.2 hUx
    have hell (A:ℕ) (hA:A∈S):Δ<=ell A:=by
      simpa only [ell,Δ,Real.log_rpow hXP] using
        Real.log_le_log (Real.rpow_pos_of_pos hXP η) (htScale A hA).1
    have hF (A:ℕ) (hA:A∈S) (T:Finset ℕ) (hT:T∈roughSubsets x h)
        (hUnit:(rprod T).Coprime (d₀*A)) :
        |FF A T+eulerFactor E (rprod T*M)/(ell A)^2| <=ε:=by
      let K:=E*(rprod T*M)
      have hRp:0< rprod T:=prod_pos (fun p hp=>
        (pool_prime ((rough_subset_pool hT) hp)).pos)
      have hK:0< K:=Nat.mul_pos hE (Nat.mul_pos hRp hM)
      have hKx:(K:ℝ)<=X^C:=(hpoly A (mem_filter.mp hA).1 T hT hUnit).trans
        (Real.rpow_le_rpow hxR.le hxX hC)
      obtain ⟨hPP,htY,htA⟩ :=hAct A hA
      have hAp:0<(A:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero hPP.ne_zero)
      have hmoving:=hMain K A hK hKx hPP.two_le hJ ht.2 htY htA
        (htScale A hA).1 (htScale A hA).2
      let F₀:= ∑ m∈Icc 1 ⌊u/J⌋₊,
        (restrictedMu K m:ℝ)*secondPrincipalBulk J Y m A t
      let Main:=((K:ℝ)/K.totient)/(ell A)^2
      let Err:=D*W^ρ/(ell A)^3
      rw [mul_div_assoc] at hmoving
      change |F₀+(A:ℝ)⁻¹*Main| <=(A:ℝ)⁻¹*Err at hmoving
      change |(A:ℝ)*F₀+Main| <=ε
      rw [show (A:ℝ)*F₀+Main=(A:ℝ)*(F₀+(A:ℝ)⁻¹*Main) by field_simp]
      rw [abs_mul,abs_of_pos hAp]
      have hScaled:=mul_le_mul_of_nonneg_left hmoving hAp.le
      rw [<-mul_assoc,mul_inv_cancel₀ hAp.ne',one_mul] at hScaled
      exact hScaled.trans (div_le_div_of_nonneg_left (mul_nonneg hD.le (Real.rpow_nonneg hW _))
        (pow_pos hΔ _) (pow_le_pow_left₀ hΔ.le (hell A hA) 3))
    have hGrouped:=hBound x h d₀ E M hx hx₀ hh hd hE hM S ell FF hΔ hε
      (fun A hA=> ⟨hPpos A (mem_filter.mp hA).1,hell A hA,(hP A (mem_filter.mp hA).1).2⟩) hF
    change |bulkSum x h d₀ M S FF| <=_
    refine hGrouped.trans ?_
    have hMass:=hMark P (J:=J) (hx16.trans hxX) (ht.2.trans hUx) hY (fun A hA=>(hP A hA).1)
    exact mul_le_mul_of_nonneg_left hMass (add_nonneg hBs hBa)
  refine H.trans_eq ?_
  dsimp [Bₛ,Bₐ,ε,Δ,L,L₂,ρ,W,X]
  ring
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset Filter MeasureTheory
open scoped Classical ArithmeticFunction.Moebius Topology
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets)
open GoldbachOffline.BlueSignedBulk (rprod)
open GoldbachOffline.CoprimeMoebius (restrictedMu restrictedMu_apply)
open GoldbachRoughEuler (density)
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem secondBoundary_original_bound_kr {C₀:ℝ} (hC₀:0<=C₀) :
    ∃ C:ℝ,0< C/\ ∀ (x h d E M:ℕ) (P:Finset ℕ) (J Y l u:ℝ),
    2<=Real.log (x:ℝ)->0< x->0< h->0< d->0< M->
    4<=J->1<=Y->Y^9<=J->l<=u->
    (∀ A∈P,IsPrimePow A)->
    (∀ A∈P, ∀ m∈Icc 1 ⌊u/J⌋₊,((h*(d*m*A):ℕ):ℝ)≤(x:ℝ)^C₀)->
    |∫ t in Set.Ioc l u,secondPrincipalBoundaryOriginal x h d E M P J Y u t| <=
      ((u-l)/(M.totient:ℝ))*
        (C*Real.log (Real.log (x:ℝ))/(Real.log (x:ℝ))^(3/10:ℝ))*
        ((1+Real.log Y)^2/(Real.log J)^2):=by
  obtain ⟨C,hC,H⟩ :=secondBoundary_signed_integral_kr hC₀
  refine ⟨C,hC,?_⟩
  intro x h d E M P J Y l u hlog hx hh hd hM hJ hY hYJ hlu hP hSz
  refine H x h d M ((Icc 1 ⌊u/J⌋₊) ×ˢ P) (fun a=>(restrictedMu (E*M) a.1:ℝ))
    J Y l u hlog hx hh hd hM hJ hY hYJ hlu ?_
  intro a ha
  obtain ⟨hm,hA⟩ :=mem_product.mp ha
  refine ⟨(mem_Icc.mp hm).1,hP _ hA,?_,hSz _ hA _ hm⟩
  rw [restrictedMu_apply]
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · norm_num
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets)
open GoldbachOffline.BlueSignedBulk (rprod)
open GoldbachRoughEuler (density)
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 1500000 in
theorem eventually_d2_principal_actual_kr {a:ℝ} (ha:0<=a) :
    ∃ Kₛ Kₐ Kₘ Kᵦ:ℝ,0<Kₛ/\0<Kₐ/\0≤Kₘ/\0<Kᵦ/\
    ∀ᶠ x:ℕ in atTop, ∀ (h d E M L U Z:ℕ),
    0<h->0<d->0<E->0<M->L<=U->(U:ℝ)<=d2MacroX x->
    (Z:ℝ)<=(d2MacroX x)^(20/29:ℝ)->
    (Z=U\/(d2MacroX x)^(20/29:ℝ)<=((Z+1:ℕ):ℝ))->
    (∀ T∈roughSubsets x h,0<rprod T*M)->
    (∀ A∈d2MarkAlphabet U E M,((h*(d*A):ℕ):ℝ)≤(x:ℝ)^a)->
    (∀ A∈d2MarkAlphabet U E M, ∀ T∈roughSubsets x h,(rprod T).Coprime (d*A)->
      ((E*(rprod T*M):ℕ):ℝ)<=(x:ℝ)^a)->
    (∀ A∈d2MarkAlphabet U E M, ∀ m∈Icc 1 (U/(Z+1)),((h*(d*m*A):ℕ):ℝ)≤(x:ℝ)^a)->
    secondThreeIntegralBudget x h d E M L U Z (d2SubexpY x)<=
      ((887:ℝ)/Real.log 2)*((roughSubsets x h).card:ℝ)*(x:ℝ)^(469/500:ℝ)+
        (((U:ℝ)-L)/(M.totient:ℝ))*d2PrincipalMultiplier x E M Z Kₛ Kₐ Kₘ Kᵦ:=by
  obtain ⟨Kₛ,Kₐ,Kₘ,hKs,hKa,hKm,hBulk⟩ :=eventually_secondBulk_original_integral_kr
    (C:=a) (κ:=1/20) (η:=1/4) (s:=101/100) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Kᵦ,hKb,hBound⟩ :=secondBoundary_original_bound_kr ha
  refine ⟨Kₛ,Kₐ,Kₘ,Kᵦ,hKs,hKa,hKm,hKb,?_⟩
  have hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hm:Tendsto d2MacroX atTop atTop:=
    (tendsto_rpow_atTop (by norm_num:0<(101/100:ℝ))).comp hn
  have hDepth:=((tendsto_rpow_atTop (by norm_num:0<(20/29:ℝ))).comp hm).eventually_gt_atTop 4
  have hXL:=(Real.tendsto_log_atTop.comp hm).eventually_ge_atTop 2
  have hYL:=hm.eventually (eventually_secondBulk_boundary_scale (κ:=1/20) (η:=1/4) (by norm_num) (by norm_num))
  have hxL:=(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2
  filter_upwards [hBulk,eventually_d2_short_power,hDepth,hXL,hYL,hxL,
    eventually_ge_atTop (16:ℕ),hm.eventually_ge_atTop 1] with x hBulk hShort hDepth hXL hYL hxL hx hX
  intro h d E M L U Z hh hd hE hM hLU hU hZ hCut hPos hAp hEp hMp
  have hx₁:1<=x:=by omega
  have hxp:0<x:=by omega
  have hx16:(16:ℝ)<=x:=by exact_mod_cast hx
  let P:=d2MarkAlphabet U E M
  let X:=d2MacroX x
  let Y:=d2SubexpY x
  let J:=((Z+1:ℕ):ℝ)
  change 2<=Real.log (x:ℝ) at hxL
  change 2<=Real.log X at hXL
  have hLog₀:0<=Real.log (x:ℝ):=by linarith only [hxL]
  have hXL₀:0<=Real.log X:=by linarith only [hXL]
  have hOrd:(L:ℝ)<=U:=by exact_mod_cast hLU
  have hP (A:ℕ) (hA:A∈P):IsPrimePow A:=(mem_filter.mp hA).2.1
  rcases hCut with hEq|hCut
  · subst Z
    rw [d2_three_region_cut_eq_U]
    have hLog₂:0<=Real.log (Real.log (x:ℝ)):=Real.log_nonneg (by linarith only [hxL])
    have hW:0<=Real.log (Real.log (d2MacroX x)):=Real.log_nonneg (by linarith only [hXL])
    have hWidth:0<=(U:ℝ)-L:=sub_nonneg.mpr hOrd
    unfold d2PrincipalMultiplier eulerFactor
    dsimp only
    change 0<=_+(((U:ℝ)-L)/(M.totient:ℝ))*_
    positivity
  have hJ:4<J:=hDepth.trans_le hCut
  have hJS:X^(2*(1/4:ℝ))<=J:=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num:2*(1/4:ℝ)<=20/29)).trans hCut
  have hY9:Y^9<=J:=hYL J hJS
  have hY:1<=Y:=by
    unfold Y d2SubexpY
    exact Real.one_le_exp (Real.rpow_nonneg hXL₀ _)
  have hf : ⌊(U:ℝ)/J⌋₊=U/(Z+1):=by
    have hU' : ((U/(Z+1):ℕ):ℝ)<=(U:ℝ)/J:=Nat.cast_div_le
    have hPos:0<J:=by linarith
    have hlt:(U:ℝ)/J<((U/(Z+1):ℕ):ℝ)+1:=by
      apply (div_lt_iff₀ hPos).mpr
      rw [mul_comm]
      have hn:(U:ℝ)<((Z+1:ℕ):ℝ)*((U/(Z+1)+1:ℕ):ℝ):=by
        exact_mod_cast Nat.lt_mul_div_succ U (Nat.succ_pos Z)
      simpa only [J,Nat.cast_add,Nat.cast_one] using hn
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hU',hlt⟩
  have hBu:=hBulk h d E M P (J:=J) (l:=(L:ℝ)) (u:=(U:ℝ))
    hx16 hxL hh hd hE hM hJ hJS hOrd hU (fun A hA=> ⟨hP A hA,hAp A hA⟩) hEp
  dsimp only at hBu
  have hB:=hBound x h d E M P J Y (L:ℝ) (U:ℝ) hxL hxp hh hd hM hJ.le hY hY9 hOrd hP
    (fun A hA m hm=>hMp A hA m (by rwa [<-hf]))
  have hS:=hShort h d E M L U Z P hLU hU hZ (fun A hA=>(hP A hA).pos) hPos
  have hR:=secondRoundingBudget_power x h d E M U Z hx₁ hU (Or.inr hCut)
  refine (add_le_add (add_le_add (add_le_add hS hBu) hB) hR).trans_eq ?_
  unfold d2PrincipalMultiplier density eulerFactor
  dsimp only [X,Y,J,d2MacroX,d2SubexpY]
  ring
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.PrimePowerMark
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets)
open GoldbachOffline.BlueSignedBulk (rprod)
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
open private eulerFactor from Conjectures.Goldbach.LiouvilleReflectedMoments
set_option maxHeartbeats 1800000 in
theorem eventually_d2_reflected_rate_kr (hGRH:GoldbachQuasiRh.q7f (1/2:ℝ))
    (Klog Kexc a B Ce D:ℝ) (hlog0:0<=Klog) (hexc0:0<=Kexc)
    (ha:0<=a) (hB:0<=B) (hCe:0<=Ce) (hD:0<=D) :
    ∃ C:ℝ,0<C/\ ∀ᶠ x:ℕ in atTop,
      ∀ (h q F R g P Q:ℕ) (S:Finset ℕ) (c:ℕ->ℝ) (b:Finset ℕ->ℕ->ℕ) (A:ℝ),
      0<h->0<q->0<F->0<R->0<g->g∣R->P<=Q->Q<=h->0<=A->
      (q:ℝ)<=(x:ℝ)^(1/20:ℝ)->((Q:ℝ)-P)<=2*(x:ℝ)->(h:ℝ)<=d2MacroX x->
      ((originalRoughFamily x h).card:ℝ)*(∑ e∈S, |c e|)<=(x:ℝ)^(1/100:ℝ)->
      (∑ e∈S, |c e|/(e:ℝ))<=B*(Real.log (x:ℝ))^(1/10:ℝ)->
      (∀ e∈S,0<e/\q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime h)->
      (∀ T∈roughSubsets x h,0<rprod T)->
      let W:=Real.log (Real.log (x:ℝ))
      let E:ℕ->ℕ:=fun e=>e*g*h
      let M:=q*(R/g)
      let L:=d2ReflectedEnd h Q F g
      let U:=d2ReflectedEnd h P F g
      let Z:ℕ->ℕ:=fun e=>d2MacroCut x (U e)
      (∀ e∈S,eulerFactor (E e) M≤Ce*W)->
      (M:ℝ)/(M.totient:ℝ)<=D*W->
      (∀ e∈S, ∀ T∈originalRoughFamily x h,sparsePatternGuard q h F R T e->
        D2RowGeometry (x:ℝ) Klog Kexc (L e) (U e) (Z e) (E e) (rprod T*M) (b T e))->
      (∀ e∈S, ∀ A'∈d2MarkAlphabet (U e) (E e) M,((h*((F*R*e)*A'):ℕ):ℝ)≤(x:ℝ)^a)->
      (∀ e∈S, ∀ A'∈d2MarkAlphabet (U e) (E e) M, ∀ T∈roughSubsets x h,
        (rprod T).Coprime ((F*R*e)*A')->
        (((E e)*(rprod T*M):ℕ):ℝ)<=(x:ℝ)^a)->
      (∀ e∈S, ∀ A'∈d2MarkAlphabet (U e) (E e) M, ∀ m∈Icc 1 (U e/(Z e+1)),
        ((h*((F*R*e)*m*A'):ℕ):ℝ)<=(x:ℝ)^a)->
      |(A*W^4)*firstMarkedSieveSum x h q F R S c (d2GroupedRows L U E (fun _=>M) b)| <=
        A*C*((x:ℝ)/(q:ℝ))/(Real.log (x:ℝ))^(41/20:ℝ):=by
  obtain ⟨Kₛ,Kₐ,Kₘ,Kᵦ,hKs,hKa,hKm,hKb,hPr⟩ :=eventually_d2_principal_actual_kr ha
  obtain ⟨C₀,hC₀,hGroup⟩ :=d2_grouped_endpoint_connector hGRH Klog Kexc hlog0 hexc0
  let K:=secondLogBudgetConstant Ce Kₛ Kₐ Kₘ Kᵦ
  let K₀:ℝ:=887/Real.log 2
  let ρ:=secondMarkRho+3
  let C:=C₀+K₀+K+(2*B*K*D)
  have hK:0<=K:=by dsimp [K,secondLogBudgetConstant];positivity
  have hK₀:0<K₀:=by dsimp [K₀];positivity
  have hρ:0<=ρ:=by dsimp [ρ,secondMarkRho];positivity
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  have hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  filter_upwards [hPr,hn.eventually (eventual_second_rate_from_two_terms hρ),
    hn.eventually (eventual_loglog_absorbed (b:=ρ) (ε:=1) hρ (by norm_num)),
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with x hPr hAbs hSmall hLog hW hx
  intro h q F R g P Q S c b A hh hq hF hR hg hgR hPQ hQh hA hqX hdX hH hCnt hHar hUnit hRpos
    W E M L U Z hEul hTot hGeom hPa hPt hPm
  let lx:=Real.log (x:ℝ)
  change 1<=lx at hLog
  change 1<=W at hW
  have hlx:0<lx:=zero_lt_one.trans_le hLog
  have hx₀:0<x:=by omega
  have hMp:0<M:=Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd hR hgR) hg)
  have hV:(q:ℝ)<=((q*F*R:ℕ):ℝ):=by
    exact_mod_cast (show q<=q*F*R by rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_right q (Nat.mul_pos hF hR))
  have hLUs (e:ℕ):L e<=U e:=by
    have hsub:h-Q-1<=h-P-1:=by omega
    exact Nat.div_le_div_right hsub
  have hUdes (e:ℕ):(U e:ℝ)<=d2MacroX x:=by
    have hU' : U e<=h:=(Nat.div_le_self (h-P-1) _).trans (by omega)
    exact (by exact_mod_cast hU' : (U e:ℝ)<=h).trans hH
  have hSmall' : W^ρ*lx^(-(11/5:ℝ))<=1:=by
    change W^ρ<=lx^(1:ℝ) at hSmall
    refine (mul_le_mul_of_nonneg_right hSmall (by positivity)).trans ?_
    rw [<-Real.rpow_add hlx]
    exact Real.rpow_le_one_of_one_le_of_nonpos hLog (by norm_num)
  have hPrincipal (e:ℕ) (he:e∈S) :
      secondThreeIntegralBudget x h (F*R*e) (E e) M (L e) (U e) (Z e) (d2SubexpY x)<=
        K₀*((originalRoughFamily x h).card:ℝ)*(x:ℝ)^(469/500:ℝ)+
        K*W^ρ*lx^(-(11/5:ℝ))*
          (((((Q:ℝ)-P)/((q*F*R:ℕ):ℝ))/(e:ℝ))*(D*W)+1):=by
    have he₀:0<e:=(hUnit e he).1
    have hE:0<E e:=Nat.mul_pos (Nat.mul_pos he₀ hg) hh
    have hCut:=d2MacroCut_geometry x (U e)
    have hMain:=hPr h (F*R*e) (E e) M (L e) (U e) (Z e) hh
      (Nat.mul_pos (Nat.mul_pos hF hR) he₀) hE hMp (hLUs e) (hUdes e) hCut.2.1 hCut.2.2
      (fun T hT=>Nat.mul_pos (hRpos T hT) hMp) (hPa e he) (hPt e he) (hPm e he)
    exact d2_reflected_term_of_principal (x:=x) (h:=h) (P:=P) (Q:=Q) (q:=q) (F:=F) (R:=R)
      (g:=g) (e:=e) (Z:=Z e) (E:=E e) (Ce:=Ce) (D:=D) (Kₛ:=Kₛ) (Kₐ:=Kₐ) (Kₘ:=Kₘ) (Kᵦ:=Kᵦ)
      hx₀ hLog hW hPQ hQh (Nat.mul_pos (Nat.mul_pos hF he₀) hg) hMp hgR hCe hD
      hKs.le hKa.le hKm hKb.le (hEul e he) hTot hCut.2.2 hMain
  have hG:=hGroup x h q F R S c E (fun _=>M) L U Z b (d2SubexpY x) ((Q:ℝ)-P) B K₀ K D ρ
      hx hq hqX hV hLog hW (sub_nonneg.mpr (by exact_mod_cast hPQ)) hdX hB hK₀.le hK hD hρ
      hCnt hHar hSmall' (fun e he=> ⟨(hUnit e he).2.1,(hUnit e he).2.2.1,(hUnit e he).2.2.2,hLUs e⟩)
      hGeom hPrincipal
  exact hAbs (q:ℝ) A (2*B*K*D) (C₀+K₀+K) _ (by exact_mod_cast hq) hA (by positivity) (by positivity) hG
end GoldbachOffline.PrimePowerMark
end
end

section
open Finset Filter ArithmeticFunction GoldbachTypeI
open GoldbachOffline.PrimePowerMark GoldbachOffline.BlueDyadicOnly
open GoldbachOffline.DyadicBand (TightBlockCaps)
open GoldbachOffline.BlueSignedBulk (rprod)
open GoldbachOffline.BlueD2SignedBoundary (roughSubsets)
open GoldbachOffline.BlueRoughAbs (eulerFactor)
open scoped Classical Topology
noncomputable section
namespace GoldbachOffline.SparseMarkedAssembly
open private muLayer_le_one_of_nonunit width_mul_density_scale sparse_count_eq d2_height_factor_bound second_row_conductor_cast tight_caps_square_mod from Conjectures.Goldbach.LiouvilleReflectedMoments
theorem tight_second_group_kr {j:ℕ} (hj:j<=2) (k:ℕ) (K:ℝ):TightHigherGroup_kr true j k K:=by
  let hGRH:=tight_half_plane_of_pinned_GRH
  obtain ⟨Kφ,hKφ,hφ⟩ :=second_base_totient_pair
  have hExc:0<=secondExcConstant:=by unfold secondExcConstant;positivity
  let α:=(anchorBound 8 3 1+2)^2
  let B:=Real.exp ((2*K)/Real.log 2)
  have hB:0<=B:=(Real.exp_pos _).le
  have hα:0<=α:=sq_nonneg _
  obtain ⟨C,hC,hEndpoint⟩ :=eventually_d2_reflected_rate_kr hGRH 9 secondExcConstant 4 B Kφ Kφ
    (by norm_num) hExc (by norm_num) hB hKφ.le hKφ.le
  let out:=α*C
  refine ⟨out,mul_nonneg hα hC.le,?_⟩
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLL:=((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hNat).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (16:ℕ),second_eventual_log_square_bound,hLL,hEndpoint]
    with x hx hLog hLL hEndpoint
  intro H q N1 N2 D0 R0 a0 J P dt b ctx
  let X:ℝ:=x
  let Lₓ:=Real.log X
  let W:=Real.log Lₓ
  let F:=groupF D0
  let R:=groupR D0 R0
  let g:=((H-a0)/F).gcd R
  let S:=secondPatternUnits q H F R dt
  let M:=q*(R/g)
  let E:ℕ->ℕ:=fun e=>e*g*H
  let L:=secondGroupLower H q F g N2
  let U:=secondGroupUpper H q F g N1
  let Z:=fun e=>d2MacroCut x (U e)
  let Amp:=sharedAnchorAmplitude x 8 3 1
  let c:=(coeffNormalized dt (anchor2 g j) Amp).c
  let d:=((q*N2:ℕ):ℝ)-((q*N1:ℕ):ℝ)
  have hx1:1<=x:=by omega
  have hX1:1<=X:=by dsimp only [X];exact_mod_cast hx1
  have hX2:2<=X:=by dsimp only [X];exact_mod_cast (show 2<=x by omega)
  have hXn:0<x:=by omega
  have hL:1<=Lₓ:=(by norm_num:(1:ℝ)<=2).trans hLog.1
  have hq:=ctx.vaughan_pos
  have hQ:=ctx.vaughan_cap
  have hh:0<H:=by have:=ctx.shift_lo;omega
  have hLH:q*N2<=H:=ctx.window_cap.trans ctx.shift_lo.le
  have hPQ:q*N1<=q*N2:=Nat.mul_le_mul_left _ ctx.window_order
  have hdX:d<=2*X:=by
    have hn:(((q*N2):ℕ):ℝ)<=2*X:=by dsimp only [X];exact_mod_cast ctx.window_cap
    exact (sub_le_self _ (by positivity)).trans hn
  have hF0:0<F:=pow_pos ctx.sq_pos _
  have hR0:0<R:=by
    exact Nat.div_pos (Nat.le_of_dvd ctx.mod_pos (Nat.gcd_dvd_right ..)) (Nat.gcd_pos_of_pos_right _ ctx.mod_pos)
  have hg0:0<g:=Nat.gcd_pos_of_pos_right _ hR0
  have hgR:g∣R:=Nat.gcd_dvd_right _ _
  have hM0:0<M:=Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd hR0 hgR) hg0)
  have hRlog:(R:ℝ)<=3*(Real.log (x:ℝ))^(1:ℝ):=by
    rw [Real.rpow_one]
    exact (show (R:ℝ)<=R0 by exact_mod_cast Nat.div_le_self R0 (F.gcd R0)).trans ctx.mod_log
  have hHup:(H:ℝ)<=X^(101/100:ℝ):=ctx.caps.1
  obtain ⟨hf,hr⟩ :=tight_caps_square_mod ctx.sq_pos ctx.mod_pos ctx.caps
  have hF:(F:ℝ)<=X^(1/20:ℝ):=hf.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hR:(R:ℝ)<=X^(1/100:ℝ):=hr
  have hxH:x<=H:=(Nat.le_mul_of_pos_left x (by norm_num:0<2)).trans ctx.shift_lo.le
  obtain ⟨hAH,hT,hE,hBase,hRows⟩ :=first_group_actual_geometry ctx.witness hx1 hxH ctx.pool_assumption
    hHup hF hR hQ ctx.base_small b ctx.reduced
  obtain ⟨hAmp,hAnchorAll⟩ :=exact_witness_anchor_bounds (F:=F) (a0:=a0) ctx.witness hx hLL
    (C:=3) (B:=1) (by norm_num) (by norm_num) hR0 hRlog hj
  have hAnchor : ∀ e∈dt.D_main, |anchor2 g j e|≤Amp:=fun e he=>(hAnchorAll e he).2.2
  obtain ⟨hCount,hHarm⟩ :=second_normalized_count_and_reciprocal (F:=F) (R:=R) (g:=g) (j:=j) ctx.witness hAmp hAnchor
  have hEUnit (e:ℕ) (he:e∈S) :
      q.Coprime (F*R*e)/\e.Coprime (F*R)/\e.Coprime H:=(mem_filter.mp he).2
  have heS (e:ℕ) (he:e∈S):e∈dt.D_main:=(mem_filter.mp he).1
  have hPosE (e:ℕ) (he:e∈S):0<E e:=Nat.mul_pos (Nat.mul_pos (hE e (heS e he)).1 hg0) hh
  have hUle (e:ℕ):U e<=H:=(Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hUup (e:ℕ):(U e:ℝ)<=X^(101/100:ℝ):=
    (show (U e:ℝ)<=H by exact_mod_cast hUle e).trans hHup
  have hLU (e:ℕ):L e<=U e:=secondGroup_lower_le_upper H q F g ctx.window_order e
  have hUE (e:ℕ) (he:e∈S):U e<=E e:=
    (hUle e).trans (Nat.le_mul_of_pos_left H (Nat.mul_pos (hE e (heS e he)).1 hg0))
  have hBasePoly (e:ℕ) (he:e∈S):((H*(F*R*e):ℕ):ℝ)<=X^(11/10:ℝ)/\
      (((E e*M:ℕ):ℝ))<=X^(11/10:ℝ):=by
    have he' :=hBase e (heS e he) (hEUnit e he)
    exact ⟨he'.1,he'.2.2⟩
  have hRprod (T:Finset ℕ) (hT₀:T∈roughSubsets x H) :
      0<rprod T/\(rprod T:ℝ)<=X^(1/400:ℝ):=by
    have hT₁:T∈originalRoughFamily x H:=by rwa [d2_originalRoughFamily]
    exact hT T hT₁
  have hEMall (e:ℕ) (he:e∈S) (T:Finset ℕ) (hT₀:T∈roughSubsets x H) :
      ((E e*(rprod T*M):ℕ):ℝ)<=X^(11/10:ℝ):=by
    have hc:=(first_group_conductors_110 hX1 (H:=H) (q:=q) (F:=F) (R:=R) (g:=g)
      (e:=e) (rs:=rprod T) hgR hHup hF hR hQ (hE e (heS e he)).2 (hRprod T hT₀).2).2.2.2
    simpa only [E,M,show rprod T*(q*(R/g))=(q*rprod T)*(R/g) by ac_rfl] using hc
  have hRow (e:ℕ) (he:e∈S) (T:Finset ℕ) (hT₀:T∈originalRoughFamily x H)
      (hG:sparsePatternGuard q H F R T e) :
      D2RowGeometry X 9 secondExcConstant (L e) (U e) (Z e) (E e) (rprod T*M) (b T e):=by
    have hT₁:T∈roughSubsets x H:=by rwa [<-d2_originalRoughFamily]
    have huB:=(hRows T hT₀ e (heS e he) hG).1
    change (b T e).Coprime ((q*sourceRoughProduct T)*(R/g)) at huB
    have hb:(b T e).Coprime (rprod T*M):=by
      have hj:rprod T=sourceRoughProduct T:=rfl
      simpa only [M,<-hj,show rprod T*(q*(R/g))=(q*rprod T)*(R/g) by ac_rfl] using huB
    exact second_physical_row_geometry hx1 hL hLog.2 (hLU e)
      (Nat.mul_pos (hRprod T hT₁).1 hM0) hb (hPosE e he) (hUup e) (hUE e he)
      (second_row_conductor_cast hX2 (hEMall e he T hT₁))
  have hMPoly:(M:ℝ)<=X^(11/10:ℝ):=by
    have h₀:=(first_group_conductors_110 hX1 (H:=H) (q:=q) (F:=F) (R:=R) (g:=g)
      (e:=1) (rs:=1) hgR hHup hF hR hQ
      (by simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by norm_num:(0:ℝ)<=1/400))
      (by simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by norm_num:(0:ℝ)<=1/400))).2.1
    simpa only [M,Nat.mul_one] using h₀
  have hTot:(M:ℝ)/(M.totient:ℝ)<=Kφ*W:=
    (hφ x 1 M hXn hLog.1 (by decide) hM0 (by simpa only [one_mul] using hMPoly)).2
  have hEul (e:ℕ) (he:e∈S):GoldbachOffline.BlueRoughAbs.eulerFactor (E e) M<=Kφ*W:=
    (hφ x (E e) M hXn hLog.1 (hPosE e he) hM0 (hBasePoly e he).2).1
  have hAup (e a:ℕ) (ha:a∈d2MarkAlphabet (U e) (E e) M):(a:ℝ)<=X^(101/100:ℝ):=by
    have hau:a<=U e:=((Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2).trans (Nat.sqrt_le_self _)
    exact (show (a:ℝ)<=U e by exact_mod_cast hau).trans (hUup e)
  have hAp (e:ℕ) (he:e∈S) (a:ℕ) (ha:a∈d2MarkAlphabet (U e) (E e) M) :
      ((H*((F*R*e)*a):ℕ):ℝ)<=X^4:=
    (d2_height_factor_bound hX1 (hBasePoly e he).1 (hAup e a ha) (hUup e)).1
  have hMP (e:ℕ) (he:e∈S) (a:ℕ) (ha:a∈d2MarkAlphabet (U e) (E e) M)
      (m:ℕ) (hm:m∈Finset.Icc 1 ((U e)/(Z e+1))):((H*((F*R*e)*m*a):ℕ):ℝ)<=X^4:=by
    have hmU:m<=U e:=((Finset.mem_Icc.mp hm).2).trans (Nat.div_le_self _ _)
    have hmp:(m:ℝ)<=X^(101/100:ℝ):=(show (m:ℝ)<=U e by exact_mod_cast hmU).trans (hUup e)
    exact (d2_height_factor_bound hX1 (hBasePoly e he).1 (hAup e a ha) hmp).2
  have hEP (e:ℕ) (he:e∈S) (a:ℕ) (_:a∈d2MarkAlphabet (U e) (E e) M)
      (T:Finset ℕ) (hT₀:T∈roughSubsets x H) (_:(rprod T).Coprime ((F*R*e)*a)) :
      ((E e*(rprod T*M):ℕ):ℝ)<=X^4:=by
    refine (hEMall e he T hT₀).trans ?_
    rw [<-Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  let Q:=firstMarkedSieveSum x H q F R S c (d2GroupedRows L U E (fun _=>M) b)
  have hQ' :=hEndpoint H q F R g (q*N1) (q*N2) S c b α hh hq hF0 hR0 hg0 hgR hPQ hLH hα
    hQ hdX hHup hCount hHarm (fun e he=> ⟨(hE e (heS e he)).1,hEUnit e he⟩)
    (fun T hT₀=>(hRprod T hT₀).1) hEul hTot hRow
    (by simpa only [Real.rpow_ofNat,U,E,M,X,secondGroupUpper,d2ReflectedEnd] using hAp)
    (by simpa only [Real.rpow_ofNat,U,E,M,X,secondGroupUpper,d2ReflectedEnd] using hEP)
    (by simpa only [Real.rpow_ofNat,U,E,M,Z,X,secondGroupUpper,d2ReflectedEnd] using hMP)
  have hQfinal : |Amp*Q|<=out*tightRate x q:=by
    change |(α*W^4)*Q|<=out*tightRate x q
    refine hQ'.trans_eq ?_
    unfold out tightRate
    rw [<-div_div]
    ring
  have hEq:=group2_eq_actual_second_sieve (D0:=D0) (R0:=R0) (a0:=a0) (j:=j) ctx.witness hAH ctx.pool_assumption b hAmp
  change group2 H F a0 R q N1 N2 j P dt b=Amp*Q at hEq
  change |group2 H F a0 R q N1 N2 j P dt b|<=out*tightRate x q
  rw [hEq]
  exact hQfinal
end GoldbachOffline.SparseMarkedAssembly
end
end

theorem GoldbachOffline.SparseMarkedAssembly.blue_kr_proved : GoldbachOffline.BlueInterface.Blue_kr :=
  GoldbachOffline.SparseMarkedAssembly.blue_from_tight_second_group_kr
    (fun _ hj k _ K _ => GoldbachOffline.SparseMarkedAssembly.tight_second_group_kr hj k K)
