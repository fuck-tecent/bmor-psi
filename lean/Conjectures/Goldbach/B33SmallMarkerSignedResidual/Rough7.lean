import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

section

namespace B33RoughGRHRates

open Finset Filter Real B33FrozenData B33CenteredMixed B33RoughDivisorSource
open B33RoughSourceReduction B33RoughGRHScale
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def nonTop (n : ℕ) : ℂ := divisorSource n (fun q _ => q ≤ topPrimeCut n 100)
def topRough (n : ℕ) : ℂ := divisorSource n (fun q _ => topPrimeCut n 100<q)

theorem complete_partition (n : ℕ) : complete n=nonTop n+topRough n := by
  unfold complete nonTop topRough divisorSource
  simp only [sum_filter,and_true]
  rw [←mul_add,←sum_add_distrib]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  rw [←mul_add,←sum_add_distrib]
  apply congrArg (fun z : ℂ => (ArithmeticFunction.vonMangoldt q:ℂ)*z)
  apply sum_congr rfl
  intro e he
  by_cases hc : e.Coprime n
  · by_cases hq : q ≤ topPrimeCut n 100
    · rw [if_pos hc,if_pos ⟨hc,hq⟩,if_neg (fun h => (not_lt_of_ge hq) h.2),add_zero]
    · have ht := Nat.lt_of_not_ge hq
      rw [if_pos hc,if_neg (fun h => hq h.2),if_pos ⟨hc,ht⟩,zero_add]
  · rw [if_neg hc,if_neg (fun h => hc h.1),if_neg (fun h => hc h.1),add_zero]

theorem rough_partition (n : ℕ) : globalRough n=topRough n+(nonTop n-omitted n) := by
  rw [complete_split,complete_partition]
  ring

theorem approximation_bound (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0 < C ∧ ∀ n : ℕ,256 ≤ n →
      ‖globalRough n-topRough n‖ ≤ C*((n:ℝ)/(L n)^23+
        (n:ℝ)^(7951/8192:ℝ)*(L n)^77) := by
  obtain ⟨K,hK,hb⟩ := B33RoughGRHDeletion.source_bound hGRH
  refine ⟨1296*K,by positivity,?_⟩
  intro n hn
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn₁
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn₁
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL
  have hD : (B33LowConductorSum.cutoff n:ℝ) ≤ Real.sqrt (n:ℝ) := calc
    _ ≤ (n:ℝ)^(29/64:ℝ) := Nat.floor_le (by positivity)
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hsmall := hb n (B33LowConductorSum.cutoff n)
    (fun q e => q*e ≤ B33LowConductorSum.cutoff n) hn hD (fun _ _ _ _ h => h)
  have hsmall₁ : ‖omitted n‖ ≤ (864*K)*(n:ℝ)^(7951/8192:ℝ)*(L n)^77 := by
    apply hsmall.trans
    have hlo : (n:ℝ)^(61/64:ℝ) ≤ (n:ℝ)^(7951/8192:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    calc
      _ ≤ (432*K)*(L n)^77*((n:ℝ)^(61/64:ℝ)+(n:ℝ)^(7951/8192:ℝ)) :=
        mul_le_mul_of_nonneg_left (low_scale n hn₁) (by positivity)
      _ ≤ (432*K)*(L n)^77*(2*(n:ℝ)^(7951/8192:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlo]) (by positivity)
      _ = _ := by ring
  have htopD : (topCut n 100:ℝ) ≤ Real.sqrt (n:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ Real.sqrt (n:ℝ)/(L n)^100)).trans
      (div_le_self (by positivity) (one_le_pow₀ hL))
  have hnonTop := hb n (topCut n 100) (fun q _ => q ≤ topPrimeCut n 100) hn htopD
    (fun q hq e he hsmallq => small_q_conductor n 100 q e hn₁ hsmallq (mem_Ioc.mp he).2)
  have hnonTop₁ : ‖nonTop n‖ ≤ (432*K)*((n:ℝ)/(L n)^23+
      (n:ℝ)^(7951/8192:ℝ)*(L n)^77) := by
    apply hnonTop.trans
    calc
      _ ≤ (432*K)*(L n)^77*((n:ℝ)/(L n)^100+(n:ℝ)^(7951/8192:ℝ)) :=
        mul_le_mul_of_nonneg_left (top_scale n 100 hn₁) (by positivity)
      _ = _ := by
        rw [show (L n)^100=(L n)^77*(L n)^23 by rw [←pow_add]]
        field_simp <;> ring
  rw [rough_partition,add_sub_cancel_left]
  apply (norm_sub_le _ _).trans ((add_le_add hnonTop₁ hsmall₁).trans ?_)
  have hKE : 0 ≤ K*((n:ℝ)/(L n)^23) := mul_nonneg hK.le (by positivity)
  nlinarith only [hKE]

theorem approximation_small (hGRH : TwistedGRH.GRHH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖globalRough n-topRough n‖ ≤ ε*(n:ℝ) := by
  obtain ⟨C,hC,hb⟩ := approximation_bound hGRH
  have hlog : ∀ᶠ n : ℕ in atTop,(C+1)/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((C+1)/ε)
  filter_upwards [eventually_ge_atTop (256:ℕ),hlog,root_term_log_saving 1 C hC] with n hn hl hr
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL
  have hp : L n ≤ (L n)^23 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1:ℕ) ≤ 23)
  have hterm : C*(n:ℝ)/(L n)^23 ≤ C*(n:ℝ)/L n :=
    div_le_div_of_nonneg_left (by positivity) hL₀ hp
  have hbudget : (C+1)*(n:ℝ)/L n ≤ ε*(n:ℝ) := by
    apply (div_le_iff₀ hL₀).mpr
    have hLC : C+1 ≤ ε*L n := by
      have hh : (C+1)/ε ≤ L n := by unfold L; linarith only [hl]
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hh
    nlinarith only [mul_le_mul_of_nonneg_right hLC hn₀.le]
  have hbr := hb n hn
  simp only [pow_one] at hr
  have hsplit : C*((n:ℝ)/(L n)^23+(n:ℝ)^(7951/8192:ℝ)*(L n)^77)=
      C*(n:ℝ)/(L n)^23+C*(n:ℝ)^(7951/8192:ℝ)*(L n)^77 := by ring
  have hbr' := hbr.trans_eq hsplit
  exact hbr'.trans ((add_le_add hterm hr).trans (by
    have he : C*(n:ℝ)/L n+(n:ℝ)/L n=(C+1)*(n:ℝ)/L n := by ring
    exact he.le.trans hbudget))

end
end B33RoughGRHRates

end

section

namespace B33HighPrimeRoughActual

open Finset Filter B33CenteredMixed B33RoughDivisorSource B33RoughSourceReduction
open B33HighPrimeRoughPrincipalSource B33HighPrimeRoughPrincipalDecay
open B33HighPrimeRoughGeometryBound B33RoughGRHRates
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def topQ (n : ℕ) : Finset ℕ :=
  (smallPrimes n).filter (fun q => B33RoughGRHScale.topPrimeCut n 100<q)

theorem topQ_subset (n : ℕ) : topQ n ⊆ smallPrimes n := filter_subset _ _

theorem top_source (n : ℕ) : source n (topQ n)=topRough n := by
  rw [source_divisorSource n (topQ n) (topQ_subset n)]
  unfold topRough divisorSource
  apply congrArg (fun z : ℂ => 2*z)
  apply sum_congr rfl
  intro q hq
  simp only [topQ,mem_filter,hq,true_and]

theorem actual_geometry_small (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖B33RamareSource.roughHigh n-(geometry n (topQ n):ℂ)‖ ≤ ε*(n:ℝ) := by
  filter_upwards [eventual_source_eq,approximation_small hGRH (ε/2) (by positivity),
    source_geometry_small hRH (ε/2) (by positivity)] with n he happrox hprincipal
  have hp := hprincipal (topQ n) (topQ_subset n)
  have hs : B33RamareSource.roughHigh n-(geometry n (topQ n):ℂ)=
      (globalRough n-topRough n)+(source n (topQ n)-(geometry n (topQ n):ℂ)) := by
    rw [he,top_source]
    ring
  rw [hs]
  apply (norm_add_le _ _).trans
  linarith only [happrox,hp]

theorem actual_rough_bound (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖B33RamareSource.roughHigh n‖ ≤ 2*L n*roughMass n (topQ n)+ε*(n:ℝ) := by
  filter_upwards [actual_geometry_small hRH hGRH ε hε,eventually_ge_atTop (1:ℕ)] with n he hn
  have ht := norm_add_le (B33RamareSource.roughHigh n-(geometry n (topQ n):ℂ))
    (geometry n (topQ n):ℂ)
  rw [sub_add_cancel] at ht
  have hg := geometry_complex_bound n (topQ n) hn (topQ_subset n)
  linarith only [ht,he,hg]

end
end B33HighPrimeRoughActual

end

section

namespace B33HighPrimeRoughScales

noncomputable section

def alpha : ℝ := 1/100000
def delta : ℝ := 1/1000
def theta : ℝ := 99/100

def Z (n : ℕ) : ℕ := ⌈Real.exp ((B33RHKernelMain.L n)^alpha)⌉₊

def K (n : ℕ) : ℕ := ⌊Real.exp ((B33RHKernelMain.L n)^theta)⌋₊

def S (n : ℕ) : ℕ := ⌈Real.exp ((B33RHKernelMain.L n)^delta)⌉₊

def B (n q : ℕ) : ℕ := n/q

def D (n d : ℕ) : ℕ := B33RHKernelMain.U n/d

def Bprime (n q s : ℕ) : ℕ := B n q/s

def ratio (n : ℕ) : ℝ := Real.log (K n:ℝ)/Real.log (Z n:ℝ)

end
end B33HighPrimeRoughScales

end

section

namespace B33HighPrimeRoughRounding

noncomputable section

theorem ceil_exp_bounds (t : ℝ) (ht : Real.log (2:ℝ)≤t) :
    0<⌈Real.exp t⌉₊ ∧ t≤Real.log (⌈Real.exp t⌉₊:ℝ) ∧
      Real.log (⌈Real.exp t⌉₊:ℝ)≤2*t ∧ (⌈Real.exp t⌉₊:ℝ)≤Real.exp (2*t) := by
  have htwo : (2:ℝ)≤Real.exp t := by
    have hh := Real.exp_le_exp.mpr ht
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  have hlo : Real.exp t≤(⌈Real.exp t⌉₊:ℝ) := Nat.le_ceil _
  have hpos : (0:ℝ)<(⌈Real.exp t⌉₊:ℝ) := (Real.exp_pos _).trans_le hlo
  have hup : (⌈Real.exp t⌉₊:ℝ)≤2*Real.exp t := by
    have hh := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith only [hh,htwo]
  have hloglo : t≤Real.log (⌈Real.exp t⌉₊:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo
  have hlogup : Real.log (⌈Real.exp t⌉₊:ℝ)≤2*t := by
    have hh := Real.log_le_log hpos hup
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos t).ne',Real.log_exp] at hh
    linarith only [hh,ht]
  refine ⟨by exact_mod_cast hpos,hloglo,hlogup,?_⟩
  calc
    _ ≤ 2*Real.exp t := hup
    _ ≤ Real.exp t*Real.exp t := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [show 2*t=t+t by ring,Real.exp_add]

theorem floor_exp_bounds (t : ℝ) (ht : Real.log (2:ℝ)≤t) :
    0<⌊Real.exp t⌋₊ ∧ t-Real.log 2≤Real.log (⌊Real.exp t⌋₊:ℝ) ∧
      Real.log (⌊Real.exp t⌋₊:ℝ)≤t := by
  have htwo : (2:ℝ)≤Real.exp t := by
    have hh := Real.exp_le_exp.mpr ht
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  have hlo : Real.exp t/2≤(⌊Real.exp t⌋₊:ℝ) := B33ScaleFacts.floor_ge_half htwo
  have hpos : (0:ℝ)<(⌊Real.exp t⌋₊:ℝ) := (by positivity : (0:ℝ)<Real.exp t/2).trans_le hlo
  refine ⟨by exact_mod_cast hpos,?_,?_⟩
  · have hh := Real.log_le_log (by positivity : (0:ℝ)<Real.exp t/2) hlo
    simpa only [Real.log_div (Real.exp_pos t).ne' (by norm_num : (2:ℝ)≠0),Real.log_exp] using hh
  · simpa only [Real.log_exp] using
      Real.log_le_log hpos (Nat.floor_le (Real.exp_pos t).le)

theorem division_half (A d : ℕ) (hd : 0<d) (hAd : d≤A) :
    (A:ℝ)/(2*(d:ℝ))≤((A/d:ℕ):ℝ) := by
  have hk : 0<A/d := Nat.div_pos hAd hd
  have hdk : d≤d*(A/d) := Nat.le_mul_of_pos_right d hk
  have hrem : ((A % d:ℕ):ℝ)≤(d:ℝ)*((A/d:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_lt A hd).le.trans hdk
  have he : (A:ℝ)=((A % d:ℕ):ℝ)+(d:ℝ)*((A/d:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div A d).symm
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(d:ℝ))).mpr
  nlinarith only [he,hrem]

theorem division_exp_lower (A d : ℕ) (hd : 0<d) (t u v : ℝ)
    (hA : Real.exp t≤(A:ℝ)) (hdU : (d:ℝ)≤Real.exp u) (hv : 0≤v)
    (hgap : v+Real.log 2+u≤t) : Real.exp v≤((A/d:ℕ):ℝ) := by
  have hlog2 : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hut : u≤t := by linarith only [hgap,hv,hlog2]
  have hAd : d≤A := by
    exact_mod_cast hdU.trans ((Real.exp_le_exp.mpr hut).trans hA)
  apply le_trans _ (division_half A d hd hAd)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*(d:ℝ))).mpr
  calc
    _ ≤ Real.exp v*(2*Real.exp u) := by gcongr
    _ = Real.exp (v+Real.log 2+u) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ Real.exp t := Real.exp_le_exp.mpr hgap
    _ ≤ _ := hA

end
end B33HighPrimeRoughRounding

end

section

namespace B33HighPrimeRoughGrowth

open Filter B33HighPrimeRoughScales
noncomputable section

theorem eventual_power_compare (a b c : ℝ) (hab : a<b) :
    ∀ᶠ L : ℝ in atTop,c*L^a≤L^b := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop c
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L h hL
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hL.le a)
  rw [←Real.rpow_add hL,sub_add_cancel] at hh
  exact hh

structure Growth (L : ℝ) : Prop where
  large : 4096*(1+Real.log 2)≤L
  alphaLarge : 1000+2*Real.log 2≤L^alpha
  alphaTheta : 4*L^alpha≤L^theta
  deltaLinear : 2048*L^delta≤L
  thetaLinear : 128*L^theta≤L

theorem eventually_growth : ∀ᶠ L : ℝ in atTop,Growth L := by
  have halpha := (tendsto_rpow_atTop (by norm_num [alpha] : (0:ℝ)<alpha)).eventually_ge_atTop
    (1000+2*Real.log 2)
  filter_upwards [eventually_ge_atTop (4096*(1+Real.log (2:ℝ))),halpha,
    eventual_power_compare alpha theta 4 (by norm_num [alpha,theta]),
    eventual_power_compare delta 1 2048 (by norm_num [delta]),
    eventual_power_compare theta 1 128 (by norm_num [theta])]
    with L hL ha hat hd ht
  exact ⟨hL,ha,hat,by simpa only [Real.rpow_one] using hd,by simpa only [Real.rpow_one] using ht⟩

theorem Growth.one_le {L : ℝ} (h : Growth L) : 1≤L := by
  have hh : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [h.large,hh]

theorem Growth.alpha_log_two {L : ℝ} (h : Growth L) : Real.log 2≤L^alpha := by
  have hh : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [h.alphaLarge,hh]

theorem Growth.delta_log_two {L : ℝ} (h : Growth L) : Real.log 2≤L^delta :=
  h.alpha_log_two.trans (Real.rpow_le_rpow_of_exponent_le h.one_le (by norm_num [alpha,delta]))

theorem Growth.theta_log_two {L : ℝ} (h : Growth L) : Real.log 2≤L^theta :=
  h.alpha_log_two.trans (Real.rpow_le_rpow_of_exponent_le h.one_le (by norm_num [alpha,theta]))

theorem Growth.theta_half {L : ℝ} (h : Growth L) : 2*Real.log 2≤L^theta := by
  have ha : L^alpha≤L^theta := Real.rpow_le_rpow_of_exponent_le h.one_le (by norm_num [alpha,theta])
  linarith only [h.alphaLarge,ha]

theorem Growth.alpha_linear {L : ℝ} (h : Growth L) : 2*L^alpha≤L := by
  have ha : L^alpha≤L^delta := Real.rpow_le_rpow_of_exponent_le h.one_le (by norm_num [alpha,delta])
  have hp : 0≤L^delta := Real.rpow_nonneg (zero_le_one.trans h.one_le) _
  linarith only [ha,h.deltaLinear,hp]

end
end B33HighPrimeRoughGrowth

end

section

namespace B33HighPrimeRoughCutoffs

open B33HighPrimeRoughScales B33HighPrimeRoughRounding B33HighPrimeRoughGrowth
open B33RHKernelMain (L U)
noncomputable section

structure Common (n : ℕ) : Prop where
  nPositive : 0<n
  logOne : 1≤L n
  zLarge : 1000≤Z n
  zPositive : 0<Z n
  kPositive : 0<K n
  sPositive : 0<S n
  uPositive : 0<U n
  zToK : Z n≤K n
  kToU : K n≤U n
  sToU : S n≤U n
  logKLower : (L n)^theta/2≤Real.log (K n:ℝ)
  logKUpper : Real.log (K n:ℝ)≤(L n)^theta
  logZLower : (L n)^alpha≤Real.log (Z n:ℝ)
  logZUpper : Real.log (Z n:ℝ)≤2*(L n)^alpha
  zExponent : 2*(L n)^alpha≤L n
  logZTwo : 2≤Real.log (Z n:ℝ)
  logSLower : (L n)^delta≤Real.log (S n:ℝ)
  logSUpper : Real.log (S n:ℝ)≤2*(L n)^delta
  sExpUpper : (S n:ℝ)≤Real.exp (L n/1024)
  logULower : L n/32≤Real.log (U n:ℝ)
  logUUpper : Real.log (U n:ℝ)≤L n/16
  uExpLower : Real.exp (L n/32)≤(U n:ℝ)

theorem u_log_bounds (n : ℕ) (hn : 0<n) (h : Growth (L n)) :
    0<U n ∧ L n/32≤Real.log (U n:ℝ) ∧ Real.log (U n:ℝ)≤L n/16 := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hl2 : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hUeq : U n=⌊Real.exp ((L n-1)/16)⌋₊ := by
    unfold B33RHKernelMain.U
    rw [Real.rpow_def_of_pos hnR]
    congr 2
    unfold L
    ring
  have ht : Real.log 2≤(L n-1)/16 := by linarith only [h.large,hl2]
  have hh := floor_exp_bounds ((L n-1)/16) ht
  rw [←hUeq] at hh
  exact ⟨hh.1,by linarith only [hh.2.1,h.large,hl2],by linarith only [hh.2.2]⟩

theorem common (n : ℕ) (hn : 0<n) (h : Growth (L n)) : Common n := by
  have hZ : 0<Z n ∧ (L n)^alpha≤Real.log (Z n:ℝ) ∧
      Real.log (Z n:ℝ)≤2*(L n)^alpha ∧ (Z n:ℝ)≤Real.exp (2*(L n)^alpha) :=
    ceil_exp_bounds _ h.alpha_log_two
  have hK : 0<K n ∧ (L n)^theta-Real.log 2≤Real.log (K n:ℝ) ∧
      Real.log (K n:ℝ)≤(L n)^theta := floor_exp_bounds _ h.theta_log_two
  have hS : 0<S n ∧ (L n)^delta≤Real.log (S n:ℝ) ∧
      Real.log (S n:ℝ)≤2*(L n)^delta ∧ (S n:ℝ)≤Real.exp (2*(L n)^delta) :=
    ceil_exp_bounds _ h.delta_log_two
  obtain ⟨hU,hUlo,hUhi⟩ := u_log_bounds n hn h
  have hZr : (0:ℝ)<Z n := by exact_mod_cast hZ.1
  have hKr : (0:ℝ)<K n := by exact_mod_cast hK.1
  have hSr : (0:ℝ)<S n := by exact_mod_cast hS.1
  have hUr : (0:ℝ)<U n := by exact_mod_cast hU
  have hL₀ : 0≤L n := zero_le_one.trans h.one_le
  have hl2 : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hkhalf : (L n)^theta/2≤Real.log (K n:ℝ) := by
    linarith only [hK.2.1,h.theta_half]
  have hzk : Real.log (Z n:ℝ)≤Real.log (K n:ℝ) := by
    linarith only [hZ.2.2.1,h.alphaTheta,hkhalf]
  have hku : Real.log (K n:ℝ)≤Real.log (U n:ℝ) := by
    linarith only [hK.2.2,h.thetaLinear,hUlo,hL₀]
  have hsu : Real.log (S n:ℝ)≤Real.log (U n:ℝ) := by
    linarith only [hS.2.2.1,h.deltaLinear,hUlo,hL₀]
  have hsexp : (S n:ℝ)≤Real.exp (L n/1024) := hS.2.2.2.trans
    (Real.exp_le_exp.mpr (by linarith only [h.deltaLinear]))
  have huexp : Real.exp (L n/32)≤(U n:ℝ) := by
    simpa only [Real.exp_log hUr] using Real.exp_le_exp.mpr hUlo
  have hzlarge : 1000≤Z n := by
    have hh : (1000:ℝ)≤(Z n:ℝ) := calc
      _ ≤ (L n)^alpha+1 := by linarith only [h.alphaLarge,hl2]
      _ ≤ Real.exp ((L n)^alpha) := Real.add_one_le_exp _
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hh
  refine ⟨hn,h.one_le,hzlarge,hZ.1,hK.1,hS.1,hU,?_,?_,?_,hkhalf,hK.2.2,
    hZ.2.1,hZ.2.2.1,h.alpha_linear,?_,hS.2.1,hS.2.2.1,hsexp,hUlo,hUhi,huexp⟩
  · exact_mod_cast (Real.log_le_log_iff hZr hKr).mp hzk
  · exact_mod_cast (Real.log_le_log_iff hKr hUr).mp hku
  · exact_mod_cast (Real.log_le_log_iff hSr hUr).mp hsu
  · linarith only [hZ.2.1,h.alphaLarge,hl2]

end
end B33HighPrimeRoughCutoffs

end

section

namespace B33HighPrimeRoughMassAdapter

open Finset ArithmeticFunction B33HighPrimeRoughGeometryBound
open B33RoughSourceReduction B33RoughCommonOne B33AffineFirstMoment
open B33FrozenData (U)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem row_firstMoment (n q : ℕ) (hq : 0<q) :
    (∑ b ∈ (Ioc 0 n).filter (fun b => q*b<n),
      |B33TrueShift.trunc (U n) (b:ℤ)| * indicator n (n-q*b))=
      firstMoment n q (B33RHKernelMain.U n) (n/q) := by
  have hU : U n=B33RHKernelMain.U n := rfl
  rw [←hU]
  have hset : ((Ioc 0 n).filter (fun b => q*b<n)).filter
      (fun b => primeRough (U n) (n-q*b))=
      (Ioc 0 (n/q)).filter (shiftedRough n q (U n)) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,hrough⟩ := mem_filter.mp hb
      obtain ⟨hbN,hqb⟩ := mem_filter.mp hb
      have hbDiv : b≤n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa only [mul_comm] using hqb.le)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hbN).1,hbDiv⟩,hqb,hrough⟩
    · intro hb
      obtain ⟨hbI,hqb,hrough⟩ := mem_filter.mp hb
      have hbN : b≤n := (mem_Ioc.mp hbI).2.trans (Nat.div_le_self _ _)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hbI).1,hbN⟩,hqb⟩,hrough⟩
  calc
    _ = ∑ b ∈ ((Ioc 0 n).filter (fun b => q*b<n)).filter
        (fun b => primeRough (U n) (n-q*b)),|B33TrueShift.trunc (U n) (b:ℤ)| := by
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro b hb
      unfold indicator
      split_ifs <;> simp only [mul_one,mul_zero]
    _ = _ := by rw [hset]; rfl

theorem mass_firstMoment (n : ℕ) (Q : Finset ℕ) (hq : ∀ q ∈ Q,0<q) :
    roughMass n Q=∑ q ∈ Q,vonMangoldt q*firstMoment n q (B33RHKernelMain.U n) (n/q) := by
  unfold roughMass
  apply sum_congr rfl
  intro q hqQ
  rw [row_firstMoment n q (hq q hqQ)]

theorem mass_bound (n : ℕ) (Q : Finset ℕ) (C : ℝ) (hC : 0≤C)
    (hq : ∀ q ∈ Q,0<q)
    (hfirst : ∀ q ∈ Q,firstMoment n q (B33RHKernelMain.U n) (n/q)≤
      C*((n/q:ℕ):ℝ)*(L n)^(-33/32:ℝ)) :
    roughMass n Q≤(C*(n:ℝ)*(L n)^(-33/32:ℝ))*∑ q ∈ Q,vonMangoldt q/(q:ℝ) := by
  have hL : 0≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  rw [mass_firstMoment n Q hq]
  calc
    _ ≤ ∑ q ∈ Q,vonMangoldt q*(C*((n/q:ℕ):ℝ)*(L n)^(-33/32:ℝ)) :=
      sum_le_sum (fun q hqQ => mul_le_mul_of_nonneg_left (hfirst q hqQ) vonMangoldt_nonneg)
    _ ≤ ∑ q ∈ Q,vonMangoldt q*(C*((n:ℝ)/(q:ℝ))*(L n)^(-33/32:ℝ)) := by
      apply sum_le_sum
      intro q hqQ
      gcongr
      exact Nat.cast_div_le
    _ = _ := by
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intros
      ring

end
end B33HighPrimeRoughMassAdapter

end

section

namespace B33HighPrimeRoughQuotients

open Finset B33HighPrimeRoughScales B33HighPrimeRoughRounding B33HighPrimeRoughGrowth
open B33HighPrimeRoughCutoffs
open B33RHKernelMain (L U)
noncomputable section

structure Quotients (n q s d : ℕ) : Prop where
  basePositive : 0<B n q
  baseLower : Real.exp (L n/2)≤(B n q:ℝ)
  baseUpper : B n q≤n
  nExpUpper : (n:ℝ)≤Real.exp (L n)
  dPositive : 0<D n d
  kToD : K n≤D n d
  logDLower : L n/64≤Real.log (D n d:ℝ)
  logDUpper : Real.log (D n d:ℝ)≤L n/16
  logKHalf : Real.log (K n:ℝ)≤Real.log (D n d:ℝ)/2
  shortPositive : 0<Bprime n q s
  shortLower : Real.exp (L n/3)≤(Bprime n q s:ℝ)
  shortUpper : (Bprime n q s:ℝ)≤Real.exp (L n)
  affinePositive : 0<n*(q*s)
  affineLog : Real.log ((n*(q*s):ℕ):ℝ)≤2*L n

theorem quotients (n q s d : ℕ) (h : Growth (L n)) (hc : Common n)
    (hq : 0 < q) (hqu : q ≤ Nat.floor ((n:ℝ)^(7/16:ℝ)))
    (hs : 1 ≤ s) (hsU : s ≤ S n) (hd : d ∈ s.divisors) : Quotients n q s d := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hc.nPositive
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hs₀ : 0<s := by omega
  have hsR : (0:ℝ)<s := by exact_mod_cast hs₀
  have hd₀ : 0<d := Nat.pos_of_mem_divisors hd
  have hds : d ≤ s := Nat.le_of_dvd hs₀ (Nat.dvd_of_mem_divisors hd)
  have hsExp : (s:ℝ)≤Real.exp (L n/1024) := (Nat.cast_le.mpr hsU).trans hc.sExpUpper
  have hdExp : (d:ℝ)≤Real.exp (L n/1024) := (Nat.cast_le.mpr hds).trans hsExp
  have hL₀ : 0≤L n := zero_le_one.trans hc.logOne
  have hl2 : (0:ℝ)≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogn : Real.log (n:ℝ)=L n-1 := by unfold L; ring
  have hnExp : Real.exp (L n-1)=(n:ℝ) := by rw [←hlogn,Real.exp_log hnR]
  have hqExp : (q:ℝ)≤Real.exp ((7/16:ℝ)*(L n-1)) := calc
    _ ≤ (n:ℝ)^(7/16:ℝ) := (Nat.cast_le.mpr hqu).trans (Nat.floor_le (by positivity))
    _ = _ := by rw [Real.rpow_def_of_pos hnR,hlogn]; congr 1; ring
  have hb : Real.exp (L n/2)≤(B n q:ℝ) :=
    division_exp_lower n q hq (L n-1) ((7/16:ℝ)*(L n-1)) (L n/2)
      hnExp.le hqExp (by positivity) (by linarith only [h.large,hl2])
  have hb₀ : 0<B n q := by exact_mod_cast (Real.exp_pos _).trans_le hb
  have hbp : Real.exp (L n/3)≤(Bprime n q s:ℝ) :=
    division_exp_lower (B n q) s hs₀ (L n/2) (L n/1024) (L n/3)
      hb hsExp (by positivity) (by linarith only [h.large,hl2])
  have hbp₀ : 0<Bprime n q s := by exact_mod_cast (Real.exp_pos _).trans_le hbp
  have hdu : Real.exp (L n/64)≤(D n d:ℝ) :=
    division_exp_lower (U n) d hd₀ (L n/32) (L n/1024) (L n/64)
      hc.uExpLower hdExp (by positivity) (by linarith only [h.large,hl2])
  have hdR : (0:ℝ)<D n d := (Real.exp_pos _).trans_le hdu
  have hdpos : 0<D n d := by exact_mod_cast hdR
  have hdlog : L n/64≤Real.log (D n d:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdu
  have hdlogUp : Real.log (D n d:ℝ)≤L n/16 :=
    (Real.log_le_log hdR (Nat.cast_le.mpr (Nat.div_le_self (U n) d))).trans hc.logUUpper
  have hkhalf : Real.log (K n:ℝ)≤Real.log (D n d:ℝ)/2 := by
    linarith only [hc.logKUpper,h.thetaLinear,hdlog]
  have hkdlog : Real.log (K n:ℝ)≤Real.log (D n d:ℝ) := by
    linarith only [hkhalf,hdlog,hL₀]
  have hKr : (0:ℝ)<K n := by exact_mod_cast hc.kPositive
  have hkd : K n≤D n d := by exact_mod_cast (Real.log_le_log_iff hKr hdR).mp hkdlog
  have hnExpU : (n:ℝ)≤Real.exp (L n) := by
    rw [←hnExp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbU : B n q≤n := Nat.div_le_self _ _
  have hbpU : (Bprime n q s:ℝ)≤Real.exp (L n) :=
    (Nat.cast_le.mpr ((Nat.div_le_self (B n q) s).trans hbU)).trans hnExpU
  have hqLog : Real.log (q:ℝ)≤(7/16:ℝ)*(L n-1) := by
    simpa only [Real.log_exp] using Real.log_le_log hqR hqExp
  have hsLog : Real.log (s:ℝ)≤L n/1024 := by
    simpa only [Real.log_exp] using Real.log_le_log hsR hsExp
  have hprod : Real.log ((n*(q*s):ℕ):ℝ)=Real.log (n:ℝ)+Real.log (q:ℝ)+Real.log (s:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul hnR.ne' (mul_ne_zero hqR.ne' hsR.ne'),
      Real.log_mul hqR.ne' hsR.ne']
    ring
  refine ⟨hb₀,hb,hbU,hnExpU,hdpos,hkd,hdlog,hdlogUp,hkhalf,hbp₀,hbp,hbpU,
    Nat.mul_pos hc.nPositive (Nat.mul_pos hq hs₀),?_⟩
  rw [hprod,hlogn]
  linarith only [hqLog,hsLog,hL₀]

end
end B33HighPrimeRoughQuotients

end

section

namespace B33HighPrimeRoughRatio

open B33HighPrimeRoughScales B33HighPrimeRoughCutoffs
open B33RHKernelMain (L)
noncomputable section

structure Ratio (n : ℕ) : Prop where
  one : 1≤ratio n
  upper : ratio n≤L n
  lower : (L n)^(theta-alpha)/4≤ratio n

theorem ratio_bounds (n : ℕ) (h : Common n) : Ratio n := by
  have hL₀ : 0<L n := zero_lt_one.trans_le h.logOne
  have hZ₀ : (0:ℝ)<Z n := by exact_mod_cast h.zPositive
  have hZlog : 0<Real.log (Z n:ℝ) := by linarith only [h.logZTwo]
  have hZKlog : Real.log (Z n:ℝ)≤Real.log (K n:ℝ) :=
    Real.log_le_log hZ₀ (Nat.cast_le.mpr h.zToK)
  have hKlog : 0≤Real.log (K n:ℝ) := (le_of_lt hZlog).trans hZKlog
  constructor
  · exact (one_le_div hZlog).mpr hZKlog
  · exact (div_le_self hKlog (by linarith only [h.logZTwo])).trans
      (h.logKUpper.trans (Real.rpow_le_self_of_one_le h.logOne (by norm_num [theta])))
  · apply (le_div_iff₀ hZlog).mpr
    calc
      _ ≤ ((L n)^(theta-alpha)/4)*(2*(L n)^alpha) :=
        mul_le_mul_of_nonneg_left h.logZUpper (by positivity)
      _ = ((L n)^(theta-alpha)*(L n)^alpha)/2 := by ring
      _ = (L n)^theta/2 := by rw [←Real.rpow_add hL₀,sub_add_cancel]
      _ ≤ _ := h.logKLower

end
end B33HighPrimeRoughRatio

end

section

namespace B33HighPrimeRoughOriginal

open Filter Finset B33HighPrimeRoughScales B33HighPrimeRoughGrowth
open B33HighPrimeRoughCutoffs B33HighPrimeRoughQuotients B33HighPrimeRoughRatio
open B33RHKernelMain (L)
noncomputable section

theorem tendsto_logScale : Tendsto L atTop atTop := by
  change Tendsto (fun n : ℕ => 1+Real.log (n:ℝ)) atTop atTop
  exact tendsto_const_nhds.add_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_geometry : ∀ᶠ n : ℕ in atTop,
    Common n ∧ Ratio n ∧ ∀ (q s d : ℕ),0 < q → q ≤ Nat.floor ((n:ℝ)^(7/16:ℝ)) →
      1 ≤ s → s ≤ S n → d ∈ s.divisors → Quotients n q s d := by
  filter_upwards [tendsto_logScale.eventually eventually_growth,eventually_gt_atTop (0:ℕ)] with n hg hn
  have hc := common n hn hg
  refine ⟨hc,ratio_bounds n hc,?_⟩
  intro q s d hq hqu hs hsu hd
  exact quotients n q s d hg hc hq hqu hs hsu hd

end
end B33HighPrimeRoughOriginal

end

section

namespace B33HighPrimeRoughLoglogBudget

open Filter
noncomputable section

theorem eventual_loglog_cost (K ε : ℝ) (hK : 0≤K) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop,K*(3+100*Real.log x)*x^(-1/32:ℝ)≤ε := by
  have hc : 0<ε/(103*(K+1)) := by positivity
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/32)).bound hc
  filter_upwards [hsmall,eventually_ge_atTop (Real.exp (1:ℝ))] with x hs hx
  have hx₀ : 0<x := (Real.exp_pos _).trans_le hx
  have hlog : 1≤Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hlogs : Real.log x≤(ε/(103*(K+1)))*x^(1/32:ℝ) := by
    simpa only [Real.norm_eq_abs,abs_of_pos (by linarith : 0<Real.log x),
      abs_of_pos (Real.rpow_pos_of_pos hx₀ _)] using hs
  have hKlog : K≤K*Real.log x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hK
  have hfactor : K*(3+100*Real.log x)≤103*(K+1)*Real.log x := by
    nlinarith only [hlog,hK,hKlog]
  calc
    _ ≤ (103*(K+1)*Real.log x)*x^(-1/32:ℝ) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ ≤ (103*(K+1)*((ε/(103*(K+1)))*x^(1/32:ℝ)))*x^(-1/32:ℝ) := by
      gcongr
    _ = ε*(x^(1/32:ℝ)*x^(-1/32:ℝ)) := by field_simp <;> ring
    _ = ε := by rw [←Real.rpow_add hx₀]; norm_num

end
end B33HighPrimeRoughLoglogBudget

end

section

namespace B33InverseSieveError
open Finset B33InverseTiltExpansion B33InverseTiltRankin B33AffineSquare
open scoped Classical
noncomputable section

theorem error_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N q B D k : ℕ)
    {a R E : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (herr : ∀ d : ℕ, 0 < d → d ≤ D →
      progressionError S 1 N q B d k ≤ 2*((B : ℝ)/(d : ℝ))*R+E) :
    (∑ T ∈ S.powerset.filter (fun T => divisor T ≤ D),
      a^T.card*progressionError S 1 N q B (divisor T) k) ≤
        2*(B : ℝ)*R*(∏ p ∈ S, (1+a/(p : ℝ)))+E*(D : ℝ) := by
  let A := S.powerset.filter (fun T => divisor T ≤ D)
  have hmass : (∑ T ∈ A, a^T.card/(divisor T : ℝ)) ≤
      ∏ p ∈ S, (1+a/(p : ℝ)) := by
    have hsub : (∑ T ∈ A, a^T.card/(divisor T : ℝ)) ≤
        ∑ T ∈ S.powerset, a^T.card/(divisor T : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have he := weighted_power_euler S a (-1)
    simp only [Real.rpow_neg_one,← div_eq_mul_inv] at he
    exact hsub.trans_eq he
  have hcount : (∑ T ∈ A, a^T.card) ≤ (D : ℝ) := by
    calc
      _ ≤ ∑ _T ∈ A, (1 : ℝ) := sum_le_sum fun T hT => pow_le_one₀ ha ha1
      _ = (A.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast small_products_card S hS D
  calc
    _ ≤ ∑ T ∈ A, a^T.card*(2*((B : ℝ)/(divisor T : ℝ))*R+E) := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hTS,hTD⟩ := mem_filter.mp hT
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha _)
      exact herr (divisor T) (divisor_pos T (fun p hp => hS p (mem_powerset.mp hTS hp))) hTD
    _ = 2*(B : ℝ)*R*(∑ T ∈ A, a^T.card/(divisor T : ℝ))+E*(∑ T ∈ A, a^T.card) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
      (mul_le_mul_of_nonneg_left hcount hE)

end
end B33InverseSieveError

end

section

namespace B33InverseTailBudget
open Finset Filter B33PrimeMertens B33InverseTiltRankin B33InverseTiltExpansion B33AffineProgression
open scoped Classical
noncomputable section

theorem eventual_exponent {η a C A : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ,
      η*L ≤ u → 0 < v → v ≤ L^(99/100 : ℝ) →
      -u/v+a*Real.exp 1*(Real.log L+C) ≤ -A*Real.log L := by
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).const_mul_left
    (A+a*Real.exp 1)).bound (half_pos hη)
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).eventually_ge_atTop
    (2*a*Real.exp 1*C/η)
  filter_upwards [hsmall,hlarge,eventually_ge_atTop (1 : ℝ)] with L hs hl hL
  intro u v hu hv hvup
  have hL0 : 0 < L := by linarith
  have hsmall' : (A+a*Real.exp 1)*Real.log L ≤ (η/2)*L^(1/100 : ℝ) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _)] using hs
  have hc : a*Real.exp 1*C ≤ (η/2)*L^(1/100 : ℝ) := by
    have hh := (div_le_iff₀ hη).mp hl
    nlinarith only [hh]
  have hm : L^(1/100 : ℝ)*v ≤ L := by
    calc
      _ ≤ L^(1/100 : ℝ)*L^(99/100 : ℝ) :=
        mul_le_mul_of_nonneg_left hvup (by positivity)
      _ = L := by rw [← Real.rpow_add hL0]; norm_num
  have hquot : η*L^(1/100 : ℝ) ≤ u/v :=
    (le_div_iff₀ hv).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hm hη.le,hu])
  rw [neg_div]
  nlinarith only [hsmall',hc,hquot]

theorem actual_tail_log_saving (a η A : ℝ) (ha : 0 ≤ a) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ K D N q B : ℕ,
      2 ≤ K → 0 < D → Real.log K ≤ L^(99/100 : ℝ) → η*L ≤ Real.log D →
      ∀ S ⊆ upto K,
      (∑ T ∈ S.powerset.filter (fun T => D < divisor T), a^T.card*
        (∑ b ∈ (Ioc 0 B).filter (fun b => divisor T ∣ b), weight S 1 N q b)) ≤
          (B : ℝ)*L^(-A) := by
  obtain ⟨C,hC,hgen⟩ := shifted_generator_mass
  filter_upwards [eventual_exponent (η := η) (a := a) (C := C) (A := A) hη,
    eventually_ge_atTop (1 : ℝ)] with L hbudget hL
  intro K D N q B hK hD hKup hDlo S hS
  have hL0 : 0 < L := by linarith
  have hKR : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos hKR
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp (hS hp)).2
  have hβ : 0 ≤ (1 : ℝ)/Real.log K := by positivity
  have hcut : (1 : ℝ)/Real.log K*Real.log K ≤ 1 := by
    rw [div_mul_cancel₀ _ hlogK.ne']
  have hlogKL : Real.log K ≤ L := hKup.trans
    (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hloglog : Real.log (Real.log (K : ℝ)) ≤ Real.log L :=
    Real.log_le_log hlogK hlogKL
  have hgen' : (∑ p ∈ S, (p : ℝ)^(-1+1/Real.log K)) ≤
      Real.exp 1*(Real.log L+C) :=
    (hgen K hK S hS _ hβ hcut).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hloglog]) (Real.exp_pos 1).le)
  calc
    _ ≤ (B : ℝ)*(D : ℝ)^(-(1/Real.log K))*
        Real.exp (a*∑ p ∈ S, (p : ℝ)^(-1+1/Real.log K)) :=
      large_prefix_tail S hprime N q B D hD ha hβ
    _ ≤ (B : ℝ)*(D : ℝ)^(-(1/Real.log K))*
        Real.exp (a*(Real.exp 1*(Real.log L+C))) := by
      gcongr
    _ = (B : ℝ)*Real.exp (-Real.log D/Real.log K+a*Real.exp 1*(Real.log L+C)) := by
      rw [Real.rpow_def_of_pos hDR,mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ (B : ℝ)*Real.exp (-A*Real.log L) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hbudget (Real.log D) (Real.log K) hDlo hlogK hKup))
        (Nat.cast_nonneg B)
    _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 2; ring

end
end B33InverseTailBudget

end

section

namespace B33InverseMomentClosure
open Finset Filter B33InverseTiltExpansion B33InverseTiltMoment B33InverseTiltRankin
  B33AffineProgression B33AffineSquare B33PrimeMertens B33PrimeDensity B33DensityScale
  B33UniformSieveBudget B33InverseSieveError B33InverseTailBudget
open scoped Classical
noncomputable section

theorem moment_of_error_and_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N q B D k : ℕ) {a E T : ℝ} (ha : 0 ≤ a)
    (herr : (∑ V ∈ S.powerset.filter (fun V => divisor V ≤ D),
      a^V.card*progressionError S 1 N q B (divisor V) k) ≤ E)
    (htail : (∑ V ∈ S.powerset.filter (fun V => D < divisor V), a^V.card*
      (∑ b ∈ (Ioc 0 B).filter (fun b => divisor V ∣ b), weight S 1 N q b)) ≤ T) :
    (∑ b ∈ Ioc 0 B, weight S (1+a) N q b) ≤
      (B : ℝ)*(∏ p ∈ S, (mean N q p+a/(p : ℝ)))+E+T := by
  let A := S.powerset.filter (fun V => divisor V ≤ D)
  let Z := S.powerset.filter (fun V => D < divisor V)
  let F := fun V => a^V.card*
    (∑ b ∈ (Ioc 0 B).filter (fun b => divisor V ∣ b), weight S 1 N q b)
  let M := fun V => a^V.card*progressionMain S 1 N q B (divisor V)
  let Err := fun V => a^V.card*progressionError S 1 N q B (divisor V) k
  have hpart : (∑ V ∈ A, F V)+(∑ V ∈ Z, F V) = ∑ V ∈ S.powerset, F V := by
    simpa only [not_le] using
      (sum_filter_add_sum_filter_not S.powerset (fun V => divisor V ≤ D) F)
  have hsmall : (∑ V ∈ A, F V) ≤ (∑ V ∈ A, M V)+(∑ V ∈ A, Err V) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro V hV
    have ht : ∀ p ∈ V, p.Prime := fun p hp => hS p (mem_powerset.mp (mem_filter.mp hV).1 hp)
    have hh := progression_bound S hS (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1) N q B (divisor V) k (divisor_pos V ht)
    have hup : (∑ b ∈ (Ioc 0 B).filter (fun b => divisor V ∣ b), weight S 1 N q b) ≤
        progressionMain S 1 N q B (divisor V)+progressionError S 1 N q B (divisor V) k := by
      have hsub := (abs_le.mp hh).2
      linarith only [hsub]
    simpa only [F,M,Err,mul_add] using mul_le_mul_of_nonneg_left hup (pow_nonneg ha V.card)
  have hmain : (∑ V ∈ A, M V) ≤ (B : ℝ)*∏ p ∈ S, (mean N q p+a/(p : ℝ)) := by
    rw [← full_progression_main S hS a N q B]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun V hV _ =>
      mul_nonneg (pow_nonneg ha _) (main_nonneg S hS N q B (divisor V)))
  have heq := weighted_prefix_expansion S hS (1+a) N q B
  rw [show (1+a)-1 = a by ring] at heq
  rw [heq,← hpart]
  exact (add_le_add hsmall htail).trans (by linarith only [hmain,herr])

theorem ratio_error_bounds {L r : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r) (hrL : r ≤ L) :
    L^(-4 : ℝ)*r^(1/3 : ℝ) ≤ r^(-(2/3) : ℝ) ∧ L^(-4 : ℝ) ≤ r^(-(2/3) : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hprod : L^(-4 : ℝ)*r ≤ 1 := by
    calc
      _ ≤ L^(-4 : ℝ)*L := mul_le_mul_of_nonneg_left hrL (by positivity)
      _ = L^(-4 : ℝ)*L^(1 : ℝ) := by rw [Real.rpow_one]
      _ = L^(-3 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hfirst : L^(-4 : ℝ)*r^(1/3 : ℝ) ≤ r^(-(2/3) : ℝ) := by
    calc
      _ = (L^(-4 : ℝ)*r)*r^(-(2/3) : ℝ) := by
        rw [show (1/3 : ℝ) = 1+(-(2/3)) by norm_num,Real.rpow_add hr0,Real.rpow_one]
        ring
      _ ≤ 1*r^(-(2/3) : ℝ) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := one_mul _
  refine ⟨hfirst,?_⟩
  have hh : L^(-4 : ℝ) ≤ L^(-4 : ℝ)*r^(1/3 : ℝ) :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr (by norm_num)))
  exact hh.trans hfirst

theorem eventual_absolute_error : ∀ᶠ L : ℝ in atTop,
    8*Real.exp (L/32) ≤ Real.exp (L/2)*L^(-4 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1/64)
  filter_upwards [hsmall,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (16*Real.log (8 : ℝ))] with L hs hL hconst
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hs' : Real.log L ≤ L/64 := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos hL0,div_eq_mul_inv,mul_comm,mul_one,one_mul] using hs)
  calc
    _ = Real.exp (Real.log 8+L/32) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
    _ ≤ Real.exp (L/2+Real.log L*(-4)) := Real.exp_le_exp.mpr (by nlinarith only [hs',hconst,hL])
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hL0]

theorem inverse_moment_uniform (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ Z K N q B : ℕ,
      2 ≤ Z → Z ≤ K → 1 ≤ Real.log Z → L^α/2 ≤ Real.log Z →
      Real.log K ≤ L^(99/100 : ℝ) → 0 < N*q → Real.log (N*q : ℕ) ≤ 2*L →
      Real.exp (L/2) ≤ (B : ℝ) →
      (∑ b ∈ Ioc 0 B, weight (band Z K) (4/3) N q b) ≤
        C*(B : ℝ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(-(2/3) : ℝ) := by
  obtain ⟨C₁,hC₁,hden⟩ := band_density_bound
  obtain ⟨C₂,hC₂,hpos⟩ := positive_band_product
  refine ⟨C₁+2*C₂+2,by positivity,?_⟩
  filter_upwards [eventual_progression_error 4 (1/64) (by norm_num) (by norm_num),
    actual_tail_log_saving (1/3) (1/64) 4 (by norm_num) (by norm_num),
    eventual_bad_mass α 2 hα,eventual_absolute_error,eventually_ge_atTop (1 : ℝ)]
      with L horder htail hbad habs hL
  intro Z K N q B hZ hZK hZ1 hZlo hKup hNq hNqlog hB
  let S := band Z K
  let r := Real.log (K : ℝ)/Real.log (Z : ℝ)
  let D : ℕ := ⌈Real.exp (L/64)⌉₊
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hK : 2 ≤ K := hZ.trans hZK
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2
  have hSsub : S ⊆ upto K := by
    intro p hp
    have hh := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hprime p hp).pos,(mem_Ioc.mp hh.1).2⟩,hh.2⟩
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hZKlog : Real.log (Z : ℝ) ≤ Real.log (K : ℝ) :=
    Real.log_le_log hZ0 (by exact_mod_cast hZK)
  have hZlog0 : 0 < Real.log (Z : ℝ) := zero_lt_one.trans_le hZ1
  have hr : 1 ≤ r := (one_le_div hZlog0).mpr hZKlog
  have hrL : r ≤ L := by
    calc
      _ ≤ Real.log (K : ℝ) := (div_le_self (hZlog0.le.trans hZKlog) hZ1)
      _ ≤ L := hKup.trans (Real.rpow_le_self_of_one_le hL (by norm_num))
  have hrel := ratio_error_bounds hL hr hrL
  have hDlower : Real.exp (L/64) ≤ (D : ℝ) := Nat.le_ceil _
  have hD0 : (0 : ℝ) < D := (Real.exp_pos _).trans_le hDlower
  have hDpos : 0 < D := by exact_mod_cast hD0
  have hDlog : (1/64 : ℝ)*L ≤ Real.log (D : ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos _) hDlower
    rw [Real.log_exp] at hh
    linarith only [hh]
  have hexp1 : 1 ≤ Real.exp (L/64) := by
    simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ L/64 by positivity)
  have hDupper : (D : ℝ) ≤ 2*Real.exp (L/64) := by
    have hh : (D : ℝ) < Real.exp (L/64)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith only [hh,hexp1]
  have habsB : 4*Real.exp ((1/64 : ℝ)*L)*(D : ℝ) ≤ (B : ℝ)*L^(-4 : ℝ) := by
    calc
      _ ≤ 4*Real.exp ((1/64 : ℝ)*L)*(2*Real.exp (L/64)) :=
        mul_le_mul_of_nonneg_left hDupper (by positivity)
      _ = 8*Real.exp (L/32) := by
        rw [show L/32 = (1/64 : ℝ)*L+L/64 by ring,Real.exp_add]
        ring
      _ ≤ Real.exp (L/2)*L^(-4 : ℝ) := habs
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  obtain ⟨k,hk⟩ := horder
  have herr (d : ℕ) (hd : 0 < d) (_hdD : d ≤ D) :
      progressionError S 1 N q B d k ≤
        2*((B : ℝ)/(d : ℝ))*L^(-4 : ℝ)+4*Real.exp ((1/64 : ℝ)*L) := by
    have hh := hk K hK hKup S hSsub 1 (by norm_num) (by norm_num) N q B d hd
    simpa only [forced,prod_const_one,one_mul] using hh
  have herrors := error_sum S hprime N q B D k (by norm_num : (0 : ℝ) ≤ 1/3)
    (by norm_num : (1/3 : ℝ) ≤ 1) (by positivity : 0 ≤ L^(-4 : ℝ))
    (by positivity : 0 ≤ 4*Real.exp ((1/64 : ℝ)*L)) herr
  have htail' := htail K D N q B hK hDpos hKup hDlog S hSsub
  have hfinite := moment_of_error_and_tail S hprime N q B D k
    (by norm_num : (0 : ℝ) ≤ 1/3) herrors htail'
  have hmain : (∏ p ∈ S, (mean N q p+(1/3 : ℝ)/(p : ℝ))) ≤ C₁*r^(-(2/3) : ℝ) := by
    have he : (∏ p ∈ S, (mean N q p+(1/3 : ℝ)/(p : ℝ))) =
        ∏ p ∈ S, localDensity (2/3) (N*q) p := by
      apply prod_congr rfl
      intro p hp
      rw [mean,B33ActualAffineWeight.factor_mean (hprime p hp)]
      dsimp only [localDensity]
      split_ifs <;> ring
    rw [he]
    exact hden Z K (N*q) hZ hZK (2/3) (by norm_num) (by norm_num)
      (hbad Z K (N*q) hZ hNq hZlo hNqlog)
  have hpositive := hpos Z K hZ hZK (1/3) (by norm_num) (by norm_num)
  have hsmall : 2*(B : ℝ)*L^(-4 : ℝ)*(C₂*r^(1/3 : ℝ)) ≤
      2*(B : ℝ)*C₂*r^(-(2/3) : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hrel.1 (show 0 ≤ 2*(B : ℝ)*C₂ by positivity)
    nlinarith only [hh]
  have htailR : (B : ℝ)*L^(-4 : ℝ) ≤ (B : ℝ)*r^(-(2/3) : ℝ) :=
    mul_le_mul_of_nonneg_left hrel.2 (Nat.cast_nonneg B)
  calc
    _ ≤ (B : ℝ)*(∏ p ∈ S, (mean N q p+(1/3 : ℝ)/(p : ℝ)))+
        (2*(B : ℝ)*L^(-4 : ℝ)*(∏ p ∈ S, (1+(1/3 : ℝ)/(p : ℝ)))+
          4*Real.exp ((1/64 : ℝ)*L)*(D : ℝ))+(B : ℝ)*L^(-4 : ℝ) := by
      simpa only [show (1 : ℝ)+1/3 = 4/3 by norm_num] using hfinite
    _ ≤ (B : ℝ)*(C₁*r^(-(2/3) : ℝ))+
        (2*(B : ℝ)*L^(-4 : ℝ)*(C₂*r^(1/3 : ℝ))+
          4*Real.exp ((1/64 : ℝ)*L)*(D : ℝ))+(B : ℝ)*L^(-4 : ℝ) := by
      gcongr
    _ ≤ (B : ℝ)*(C₁*r^(-(2/3) : ℝ))+
        (2*(B : ℝ)*C₂*r^(-(2/3) : ℝ)+(B : ℝ)*r^(-(2/3) : ℝ))+
          (B : ℝ)*r^(-(2/3) : ℝ) := add_le_add (add_le_add le_rfl (add_le_add hsmall (habsB.trans htailR))) htailR
    _ = _ := by ring

end
end B33InverseMomentClosure

end

section

namespace B33RoughFirstClosure
open Finset Filter B33AffineTvAssembly B33AffineFirstMoment
  B33ActualAffineWeight B33AffineProgression B33PrimeMertens
noncomputable section

theorem ratio_power_budget {L r : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hlo : L^(98999/100000 : ℝ)/4 ≤ r) :
    L^(401/25000 : ℝ)*r^(-(6497/3000) : ℝ) ≤
      64*L^(-(33/16) : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hrpow : r^(-(6497/3000) : ℝ) ≤
      64*L^(-(98999/100000 : ℝ)*(6497/3000)) := by
    calc
      _ ≤ (L^(98999/100000 : ℝ)/4)^(-(6497/3000) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
      _ = L^(-(98999/100000 : ℝ)*(6497/3000))*(4 : ℝ)^(6497/3000 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num),
          ← Real.rpow_mul hL0.le,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_inv_eq_mul]
        congr 2
        ring
      _ ≤ L^(-(98999/100000 : ℝ)*(6497/3000))*(4 : ℝ)^(3 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
      _ = _ := by norm_num; ring
  calc
    _ ≤ L^(401/25000 : ℝ)*(64*L^(-(98999/100000 : ℝ)*(6497/3000))) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = 64*L^((401/25000 : ℝ)-(98999/100000)*(6497/3000)) := by
      rw [sub_eq_add_neg,Real.rpow_add hL0]
      rw [show -(98999/100000 : ℝ)*(6497/3000) = -((98999/100000)*(6497/3000)) by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)

variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

theorem original_first_uniform : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ Z K S U N q B : ℕ, Geometry L Z K S U N q B →
      firstMoment N q U B ≤ C*(B : ℝ)*L^(-(33/32) : ℝ) := by
  obtain ⟨C₁,hC₁,hTv⟩ := original_tv_uniform
  obtain ⟨C₂,hC₂,hInv⟩ :=
    B33InverseMomentClosure.inverse_moment_uniform (1/100000) (by norm_num)
  refine ⟨8*(C₁+C₂+1),by positivity,?_⟩
  filter_upwards [hTv,hInv,eventually_ge_atTop (1 : ℝ)] with L htv hinv hL
  intro Z K S U N q B g
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let r := Real.log (K : ℝ)/Real.log (Z : ℝ)
  have hr0 : 0 < r := zero_lt_one.trans_le g.ratioOne
  have hinv' := hinv Z K N q B (by have hz := g.zLarge; omega) g.zK
    (by linarith only [g.zLogLarge])
    (by nlinarith only [g.zLower,Real.rpow_nonneg hL0.le (1/100000)])
    g.kUpper g.nqpos g.nqlog g.bLower
  have htv' := htv Z K S U N q B g
  have htv0 : 0 ≤ originalTv Z K U N q B := sum_nonneg fun b hb =>
    mul_nonneg (weight_nonneg (by norm_num) _ _ _ _) (sq_nonneg _)
  have hCprod : C₁*C₂ ≤ (C₁+C₂+1)^2 := by nlinarith [sq_nonneg (C₁-C₂)]
  have hsquare : (firstMoment N q U B)^2 ≤
      (8*(C₁+C₂+1)*(B : ℝ)*L^(-(33/32) : ℝ))^2 := by
    calc
      _ ≤ originalTv Z K U N q B*
          (∑ b ∈ Ioc 0 B, weight (band Z K) (4/3) N q b) :=
        actual_first_cauchy Z K N q U B g.kU
      _ ≤ (C₁*(B : ℝ)*L^(401/25000 : ℝ)*r^(-(1499/1000) : ℝ))*
          (C₂*(B : ℝ)*r^(-(2/3) : ℝ)) :=
        mul_le_mul htv' hinv' (sum_nonneg fun b hb =>
          weight_nonneg (by norm_num) _ _ _ _) (le_trans htv0 htv')
      _ = C₁*C₂*(B : ℝ)^2*
          (L^(401/25000 : ℝ)*r^(-(6497/3000) : ℝ)) := by
        have hp : r^(-(1499/1000) : ℝ)*r^(-(2/3) : ℝ) = r^(-(6497/3000) : ℝ) := by
          rw [← Real.rpow_add hr0]; norm_num
        calc
          _ = C₁*C₂*(B : ℝ)^2*L^(401/25000 : ℝ)*
              (r^(-(1499/1000) : ℝ)*r^(-(2/3) : ℝ)) := by ring
          _ = _ := by rw [hp]; ring
      _ ≤ C₁*C₂*(B : ℝ)^2*(64*L^(-(33/16) : ℝ)) :=
        mul_le_mul_of_nonneg_left (ratio_power_budget hL g.ratioOne g.ratioLo) (by positivity)
      _ ≤ (C₁+C₂+1)^2*(B : ℝ)^2*(64*L^(-(33/16) : ℝ)) := by gcongr
      _ = _ := by
        have hp : (L^(-(33/32) : ℝ))^2 = L^(-(33/16) : ℝ) := by
          rw [← Real.rpow_mul_natCast hL0.le]; norm_num
        rw [mul_pow,mul_pow,hp]
        ring
  exact (sq_le_sq₀ (sum_nonneg fun b hb => abs_nonneg _) (by positivity)).mp hsquare

end
end B33RoughFirstClosure

end

section

namespace B33RoughOriginalInstance
open Filter Finset B33RHKernelMain B33HighPrimeRoughScales
  B33HighPrimeRoughCutoffs B33HighPrimeRoughRatio B33HighPrimeRoughQuotients
  B33AffineTvAssembly B33AffineSmoothSource B33AffineFirstMoment
noncomputable section

theorem original_geometry (n q : ℕ) (hc : Common n) (hr : Ratio n)
    (hq : 0 < q) (hqu : q ≤ Nat.floor ((n : ℝ)^(7/16 : ℝ)))
    (hqs : ∀ s d : ℕ, 1 ≤ s → s ≤ S n → d ∈ s.divisors → Quotients n q s d) :
    Geometry (L n) (Z n) (K n) (S n) (U n) n q (n/q) := by
  have hunit := hqs 1 1 (by omega) hc.sPositive (by simp)
  have huR : (0 : ℝ) < U n := by exact_mod_cast hc.uPositive
  have huexp : (U n : ℝ) ≤ Real.exp (L n/16) := by
    simpa only [Real.exp_log huR] using Real.exp_le_exp.mpr hc.logUUpper
  refine ⟨hc.zLarge,hc.zToK,hc.kToU,hc.logZLower,hc.logZUpper,
    hc.logZTwo,hc.zExponent.trans' hc.logZUpper,hc.logKUpper,
    hc.logSLower,hc.logSUpper,hc.sExpUpper,huexp,
    hunit.baseLower,(Nat.cast_le.mpr hunit.baseUpper).trans hunit.nExpUpper,
    ?_,?_,hr.one,hr.upper,?_,?_⟩
  · simpa only [mul_one] using hunit.affinePositive
  · simpa only [mul_one] using hunit.affineLog
  · simpa only [B33HighPrimeRoughScales.ratio,theta,alpha,show (99/100 : ℝ)-1/100000=98999/100000 by norm_num] using hr.lower
  · intro s hs d hd
    have hsm := mem_Ioc.mp (mem_filter.mp hs).1
    have hh := hqs s d (by omega) hsm.2 hd
    refine ⟨hh.kToD,?_,hh.logKHalf,hh.affinePositive,hh.affineLog⟩
    exact hh.logDUpper.trans (by have hL := hc.logOne; linarith only [hL])

variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

theorem original_first_eventually : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ q : ℕ, 0 < q → q ≤ Nat.floor ((n : ℝ)^(7/16 : ℝ)) →
      firstMoment n q (U n) (n/q) ≤ C*((n/q : ℕ) : ℝ)*(L n)^(-(33/32) : ℝ) := by
  obtain ⟨C,hC,hfirst⟩ := B33RoughFirstClosure.original_first_uniform
  refine ⟨C,hC,?_⟩
  filter_upwards [B33HighPrimeRoughOriginal.eventually_geometry,
    B33HighPrimeRoughOriginal.tendsto_logScale.eventually hfirst]
    with n hn hm
  intro q hq hqu
  exact hm (Z n) (K n) (S n) (U n) n q (n/q)
    (original_geometry n q hn.1 hn.2.1 hq hqu (hn.2.2 q · · hq hqu))

end
end B33RoughOriginalInstance

end

section

namespace B33TopMarkerMass

open Finset Real ArithmeticFunction
open scoped Classical
noncomputable section

def chebyshevConstant : ℝ := Real.log 4+4

def bandMass (a b : ℕ) : ℝ := ∑ q ∈ Ioc a b,vonMangoldt q/(q:ℝ)

private theorem harmonic_interval (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Ioc a b,(k:ℝ)⁻¹)=(harmonic b:ℝ)-(harmonic a:ℝ) := by
  have hd : Disjoint (Icc 1 a) (Ioc a b) := disjoint_left.mpr (by
    intro k hk₁ hk₂
    exact (not_lt_of_ge (mem_Icc.mp hk₁).2) (mem_Ioc.mp hk₂).1)
  have hu : (Icc 1 a) ∪ Ioc a b=Icc 1 b := by
    ext k
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hs := sum_union (f:=fun k : ℕ => (k:ℝ)⁻¹) hd
  rw [hu] at hs
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  linarith only [hs]

theorem band_bound (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    bandMass a b ≤ chebyshevConstant*(3+Real.log (b:ℝ)-Real.log (a+1:ℕ)) := by
  let A := fun k : ℕ => ∑ i ∈ range k,vonMangoldt i
  have hC : 0 ≤ chebyshevConstant := by
    unfold chebyshevConstant
    positivity
  have hA (k : ℕ) : 0 ≤ A k := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have hAc (k : ℕ) : A k ≤ chebyshevConstant*(k:ℝ) := Chebyshev.sum_range_vonMangoldt_le k
  have hb : 1 ≤ b := ha.trans hab.le
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have haR : (0:ℝ) < (a+1:ℕ) := by exact_mod_cast (by omega : 0 < a+1)
  have hrepr : bandMass a b=A (b+1)/(b:ℝ)-A (a+1)/(a+1:ℕ)-
      ∑ k ∈ Ioc a (b-1),(((k+1:ℕ):ℝ)⁻¹-(k:ℝ)⁻¹)*A (k+1) := by
    simpa only [bandMass,A,smul_eq_mul,inv_mul_eq_div] using
      (sum_Ioc_by_parts (fun k : ℕ => (k:ℝ)⁻¹) vonMangoldt hab)
  have hboundary : A (b+1)/(b:ℝ) ≤ 2*chebyshevConstant := calc
    _ ≤ (chebyshevConstant*(b+1:ℕ))/(b:ℝ) := div_le_div_of_nonneg_right (hAc (b+1)) hbR.le
    _ = chebyshevConstant*(1+1/(b:ℝ)) := by push_cast; field_simp <;> ring
    _ ≤ chebyshevConstant*2 := mul_le_mul_of_nonneg_left
      (by have h : (1:ℝ)/(b:ℝ) ≤ 1 := (div_le_one hbR).mpr (by exact_mod_cast hb); linarith) hC
    _ = _ := by ring
  have hnegative : 0 ≤ A (a+1)/(a+1:ℕ) := div_nonneg (hA _) haR.le
  have hsum : -(∑ k ∈ Ioc a (b-1),(((k+1:ℕ):ℝ)⁻¹-(k:ℝ)⁻¹)*A (k+1)) ≤
      chebyshevConstant*∑ k ∈ Ioc a b,(k:ℝ)⁻¹ := by
    rw [←sum_neg_distrib,mul_sum]
    apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc_right (Nat.sub_le b 1)) (by intros; positivity))
    intro k hk
    have hkNat : 0 < k := (Nat.zero_le a).trans_lt (mem_Ioc.mp hk).1
    have hk₀ : (0:ℝ) < k := by exact_mod_cast hkNat
    have hk₁ : (0:ℝ) < (k+1:ℕ) := by positivity
    have hkk : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ k)
    have hdelta : 0 ≤ (k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹ := sub_nonneg.mpr (by
      simpa only [one_div] using one_div_le_one_div_of_le hk₀ hkk)
    calc
      _ = ((k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹)*A (k+1) := by ring
      _ ≤ ((k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹)*(chebyshevConstant*(k+1:ℕ)) :=
        mul_le_mul_of_nonneg_left (hAc _) hdelta
      _ = _ := by push_cast; field_simp <;> ring
  rw [harmonic_interval a b ha hab.le] at hsum
  have hfinite : bandMass a b ≤ chebyshevConstant*(2+(harmonic b:ℝ)-(harmonic a:ℝ)) := by
    nlinarith only [hrepr,hboundary,hnegative,hsum]
  have hHb := harmonic_le_one_add_log b
  have hHa := log_add_one_le_harmonic a
  exact hfinite.trans (mul_le_mul_of_nonneg_left (by linarith only [hHb,hHa]) hC)

theorem subset_band_bound (a b : ℕ) (Q : Finset ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hQ : Q ⊆ Ioc a b) :
    (∑ q ∈ Q,vonMangoldt q/(q:ℝ)) ≤
      chebyshevConstant*(3+Real.log (b:ℝ)-Real.log (a+1:ℕ)) :=
  (sum_le_sum_of_subset_of_nonneg hQ (by intros; positivity)).trans (band_bound a b ha hab)

theorem floor_band_bound (x L : ℝ) (B : ℕ) (hx : 1 ≤ x) (hL : 1 ≤ L)
    (ha : 1 ≤ ⌊x/L^B⌋₊) (Q : Finset ℕ)
    (hQ : Q ⊆ Ioc ⌊x/L^B⌋₊ ⌊x⌋₊) :
    (∑ q ∈ Q,vonMangoldt q/(q:ℝ)) ≤ chebyshevConstant*(3+(B:ℝ)*Real.log L) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hC : 0 ≤ chebyshevConstant := by unfold chebyshevConstant; positivity
  by_cases hab : ⌊x/L^B⌋₊ < ⌊x⌋₊
  · apply (subset_band_bound _ _ Q ha hab hQ).trans
    apply mul_le_mul_of_nonneg_left _ hC
    have hbNat : 0 < ⌊x⌋₊ := (Nat.zero_le ⌊x/L^B⌋₊).trans_lt hab
    have hb₀ : (0:ℝ) < (⌊x⌋₊:ℝ) := by exact_mod_cast hbNat
    have hbLog : Real.log (⌊x⌋₊:ℝ) ≤ Real.log x :=
      Real.log_le_log hb₀ (Nat.floor_le hx₀.le)
    have haLog : Real.log (x/L^B) ≤ Real.log ((⌊x/L^B⌋₊+1:ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.lt_floor_add_one (x/L^B)).le)
    rw [Real.log_div hx₀.ne' (pow_pos hL₀ B).ne',Real.log_pow] at haLog
    linarith only [hbLog,haLog]
  · have hEmpty : Q=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      have hI := mem_Ioc.mp (hQ hq)
      omega)
    rw [hEmpty,sum_empty]
    exact mul_nonneg hC (add_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg B) (Real.log_nonneg hL)))

end
end B33TopMarkerMass

end

section

namespace B33OriginalTopMass

open Finset Filter Real ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33RoughGRHScale B33TopMarkerMass
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

set_option maxRecDepth 2048 in
theorem top_prime_bounds (n q B : ℕ) (hq : q ∈ smallPrimes n) (ht : topPrimeCut n B<q) :
    q.Prime ∧ q.Coprime n ∧ (n:ℝ)^(7/16:ℝ)/(L n)^B<(q:ℝ) ∧ (q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := by
  have hs := small_specs hq
  refine ⟨hs.1,hs.2.2.2,?_,?_⟩
  · have hlo : (n:ℝ)^(7/16:ℝ)/(L n)^B<((topPrimeCut n B+1:ℕ):ℝ) := by
      simpa only [topPrimeCut,Nat.cast_add,Nat.cast_one] using
        Nat.lt_floor_add_one ((n:ℝ)^(7/16:ℝ)/(L n)^B)
    have hsucc : topPrimeCut n B+1 ≤ q := ht
    exact hlo.trans_le (Nat.cast_le.mpr hsucc)
  · exact (by exact_mod_cast hs.2.2.1 : (q:ℝ) ≤ (small n:ℝ)).trans (Nat.floor_le (by positivity))

set_option maxRecDepth 2048 in
theorem eventually_top_mass :
    ∀ᶠ n : ℕ in atTop,∀ Q : Finset ℕ,Q ⊆ smallPrimes n →
      (∀ q ∈ Q,topPrimeCut n 100<q) →
      (∑ q ∈ Q,vonMangoldt q/(q:ℝ)) ≤ chebyshevConstant*(3+100*Real.log (L n)) := by
  filter_upwards [B33LogPower.eventually_log_le_rpow 100 (s:=7/16) (c:=1)
    (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)] with n hpow hn
  intro Q hQ ht
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL
  have hx : (1:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Real.one_le_rpow hnR (by norm_num)
  have ha : 1 ≤ topPrimeCut n 100 := by
    change 1 ≤ ⌊(n:ℝ)^(7/16:ℝ)/(L n)^100⌋₊
    apply Nat.le_floor
    change (1:ℝ) ≤ (n:ℝ)^(7/16:ℝ)/(L n)^100
    apply (one_le_div (pow_pos hL₀ 100)).mpr
    simpa only [one_mul] using hpow
  have hsub : Q ⊆ Ioc (topPrimeCut n 100) (small n) := by
    intro q hq
    exact mem_Ioc.mpr ⟨ht q hq,(small_specs (hQ hq)).2.2.1⟩
  exact floor_band_bound ((n:ℝ)^(7/16:ℝ)) (L n) 100 hx hL ha Q hsub

end
end B33OriginalTopMass

end

section

namespace B33HighPrimeRoughFinish

open Filter Finset ArithmeticFunction B33HighPrimeRoughActual
open B33HighPrimeRoughGeometryBound B33HighPrimeRoughMassAdapter
open B33HighPrimeRoughLoglogBudget B33OriginalTopMass
open B33CenteredMixed B33FrozenGridReduction
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem top_mass_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      roughMass n (topQ n)≤C*(n:ℝ)*(L n)^(-33/32:ℝ)*(3+100*Real.log (L n)) := by
  letI : Fact RiemannHypothesis := ⟨hRH⟩
  obtain ⟨C,hC,hfirst⟩ := B33RoughOriginalInstance.original_first_eventually
  let D : ℝ := C*B33TopMarkerMass.chebyshevConstant
  have hcheb : 0<B33TopMarkerMass.chebyshevConstant := by
    unfold B33TopMarkerMass.chebyshevConstant
    have hh : (0:ℝ)≤Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨D,mul_pos hC hcheb,?_⟩
  filter_upwards [hfirst,eventually_top_mass] with n hf ht
  have hq (q : ℕ) (hq : q ∈ topQ n) : 0<q := (small_specs (topQ_subset n hq)).1.pos
  have hp (q : ℕ) (hqQ : q ∈ topQ n) :
      B33AffineFirstMoment.firstMoment n q (B33RHKernelMain.U n) (n/q)≤
        C*((n/q:ℕ):ℝ)*(L n)^(-33/32:ℝ) := by
    have hqu : q≤Nat.floor ((n:ℝ)^(7/16:ℝ)) := by
      simpa only [B33FrozenData.small] using (small_specs (topQ_subset n hqQ)).2.2.1
    simpa only [neg_div] using hf q (hq q hqQ) hqu
  have hm := B33HighPrimeRoughMassAdapter.mass_bound n (topQ n) C hC.le hq hp
  have hband := ht (topQ n) (topQ_subset n) (fun q hqQ => (mem_filter.mp hqQ).2)
  have hL : 0≤L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  calc
    _ ≤ (C*(n:ℝ)*(L n)^(-33/32:ℝ))*∑ q ∈ topQ n,vonMangoldt q/(q:ℝ) := hm
    _ ≤ (C*(n:ℝ)*(L n)^(-33/32:ℝ))*
        (B33TopMarkerMass.chebyshevConstant*(3+100*Real.log (L n))) :=
      mul_le_mul_of_nonneg_left hband (by positivity)
    _ = _ := by dsimp only [D]; ring

theorem rough_norm_small (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,‖B33RamareSource.roughHigh n‖≤ε*(n:ℝ) := by
  obtain ⟨C,hC,hmass⟩ := top_mass_bound hRH
  have hcost := B33HighPrimeRoughOriginal.tendsto_logScale.eventually
    (eventual_loglog_cost (2*C) (ε/2) (by positivity) (by positivity))
  filter_upwards [hmass,hcost,actual_rough_bound hRH hGRH (ε/2) (by positivity)] with n hm hb hr
  have hL : 0<L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have he : L n*(L n)^(-33/32:ℝ)=(L n)^(-1/32:ℝ) := by
    calc
      _ = (L n)^(1:ℝ)*(L n)^(-33/32:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hL]; norm_num
  have ht : 2*L n*roughMass n (topQ n)≤(ε/2)*(n:ℝ) := by
    calc
      _ ≤ 2*L n*(C*(n:ℝ)*(L n)^(-33/32:ℝ)*(3+100*Real.log (L n))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (n:ℝ)*((2*C)*(3+100*Real.log (L n))*(L n*(L n)^(-33/32:ℝ))) := by ring
      _ = (n:ℝ)*((2*C)*(3+100*Real.log (L n))*(L n)^(-1/32:ℝ)) := by rw [he]
      _ ≤ (n:ℝ)*(ε/2) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
      _ = _ := by ring
  linarith only [hr,ht]

theorem rough_lowerSmall (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    B33TargetBridge.lowerSmall B33RamareSource.roughHigh := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rough_norm_small hRH hGRH ε hε)
  refine ⟨N,?_⟩
  intro n hn _heven
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (hN n hn))).1

end
end B33HighPrimeRoughFinish

end
