import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part049AspectGainShift
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part051AngleWidePhase
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- AspectGainBox
section
open Real Finset MeasureTheory
namespace YoungWu

noncomputable def hurwitzAspectBox (K L:ℕ) (w z:Bool):ℂ:=
  ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),hurwitzFixedPairConstant k l w z

noncomputable def hurwitzAspectSample (K L d e g c:ℕ) (w z:Bool):ℂ:=
  let f:=hurwitzAspectIntegrand (d*e*g) ((L:ℝ)/K) (w.xor z) w z
  hurwitzAspectGrid K (d*g*c) (fun x=>hurwitzAspectGrid L (e*g*c) (f x))

noncomputable def hurwitzAspectCell (q:ℝ) (s w z:Bool) (r:ℕ):ℂ:=
  ∫x in (1:ℝ)..2,∫y in (1:ℝ)..2,hurwitzAspectIntegrand r q s w z x y

private theorem weighted_term {K L d e g c k l:ℕ} (kp:0<K) (lp:0<L)
    (dp:0<d) (ep:0<e) (gp:0<g) (cp:0<c) (k0:0<k) (l0:0<l) (w z:Bool):
    (((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
      hurwitzCenteredChordProgression (d*e*g) ((l:ℝ)/k) (w.xor z) w z))*hurwitzAspectMu c=
    hurwitzAspectCoeff d e g c*
      ((((d*g*c:ℕ):ℝ)/K) • ((((e*g*c:ℕ):ℝ)/L) •
      hurwitzAspectIntegrand (d*e*g) ((L:ℝ)/K) (w.xor z) w z ((k:ℝ)/K) ((l:ℝ)/L))):=by
  have eq:(L:ℝ)/K*((l:ℝ)/L)/((k:ℝ)/K)=(l:ℝ)/k:=by field_simp
  simp only [hurwitzAspectIntegrand,eq,hurwitzAspectCoeff,Complex.real_smul]
  push_cast
  have nz (n:ℕ) (np:0<n):(n:ℂ)≠0:=Nat.cast_ne_zero.mpr np.ne'
  field_simp [nz d dp,nz e ep,nz g gp,nz c cp,nz K kp,nz L lp,nz k k0,nz l l0]

private theorem layer {K L d e g c:ℕ} (kp:0<K) (lp:0<L)
    (dp:0<d) (ep:0<e) (gp:0<g) (cp:0<c) (N:ℕ) (w z:Bool):
    (∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),hurwitzAspectTerm w z N k l d e g c)=
      if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectSample K L d e g c w z else 0:=by
  by_cases h:d*e*g≤N
  · rw [ite_eq_left h]
    simp only [hurwitzAspectSample,hurwitzAspectGrid,sum_filter,smul_sum,mul_sum]
    apply sum_congr rfl;intro k hk
    by_cases m:d*g*c∣k
    · rw [ite_eq_left m,smul_sum,mul_sum]
      apply sum_congr rfl;intro l hl
      by_cases n:e*g*c∣l
      · rw [hurwitzAspectTerm,ite_eq_left ⟨h,m,n⟩,ite_eq_left n]
        exact weighted_term kp lp dp ep gp cp (kp.trans (mem_Ioc.mp hk).1) (lp.trans (mem_Ioc.mp hl).1) w z
      · simp only [hurwitzAspectTerm,n,and_false,ite_false,smul_zero,mul_zero]
    · simp only [hurwitzAspectTerm,m,false_and,and_false,ite_false,smul_zero,mul_zero,sum_const_zero]
  · simp only [hurwitzAspectTerm,h,false_and,ite_false,sum_const_zero]

private theorem swap (M S T:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℂ):
    (∑i∈S,∑j∈T,∑d∈M,∑e∈M,∑g∈M,∑c∈M,f i j d e g c)=
      ∑d∈M,∑e∈M,∑g∈M,∑c∈M,∑i∈S,∑j∈T,f i j d e g c:=by
  simp_rw [sum_comm (s:=T) (t:=M)]
  simp_rw [sum_comm (s:=S) (t:=M)]

theorem hurwitz_aspect_gain_box {K L N:ℕ} (kp:0<K) (lp:0<L) (hn:(2*K)*(2*L)≤N) (w z:Bool):
    hurwitzAspectBox K L w z=
      ∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,
        if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectSample K L d e g c w z else 0:=by
  trans ∑k∈Ioc K (2*K),∑l∈Ioc L (2*L),∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectTerm w z N k l d e g c
  · apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
    obtain ⟨a,b⟩:=mem_Ioc.mp hk;obtain ⟨x,y⟩:=mem_Ioc.mp hl
    exact hurwitz_aspect_gain_sieve (kp.trans a) (lp.trans x) ((Nat.mul_le_mul b y).trans hn) w z
  · rw [swap]
    apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro e he
    apply sum_congr rfl;intro g hg;apply sum_congr rfl;intro c hc
    exact layer kp lp (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1 (mem_Ioc.mp hg).1 (mem_Ioc.mp hc).1 N w z

theorem hurwitz_aspect_gain_sample :
    ∃C:ℝ,0≤C ∧ ∀{K L d e g c:ℕ},0<K→0<L→0<d→0<e→0<g→0<c→∀w z:Bool,
    let r:=d*e*g
    let q:=(L:ℝ)/K
    ‖hurwitzAspectSample K L d e g c w z-hurwitzAspectCell q (w.xor z) w z r‖≤
      C*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ)*
      (((((d*g*c:ℕ):ℝ)/K)^(1/3:ℝ))+(((e*g*c:ℕ):ℝ)/L)^(1/3:ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_regular
  refine ⟨12*C,by positivity,?_⟩
  intro K L d e g c kp lp dp ep gp cp w z r q
  have rp:0<r:=Nat.mul_pos (Nat.mul_pos dp ep) gp
  have qp:0<q:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  have a0:0≤C*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ):=mul_nonneg (mul_nonneg c0 (exp_pos _).le) (by positivity)
  obtain ⟨left,right⟩:=H rp qp (w.xor z) w z
  exact (hurwitz_aspect_grid_rectangle kp lp (Nat.mul_pos (Nat.mul_pos dp gp) cp)
    (Nat.mul_pos (Nat.mul_pos ep gp) cp) a0 _ left right).trans_eq (by ring)

end YoungWu
end

-- AspectGainUniform
section
open Real Finset Filter
namespace YoungWu

private theorem weighted_total (N:ℕ) (F G:ℕ→ℕ→ℕ→ℕ→ℂ) {B:ℝ} (b0:0≤B)
    (bound:∀{d e g c:ℕ},0<d→0<e→0<g→0<c→
      ‖F d e g c-G d e g c‖≤B*(hurwitzAspectPrice d*hurwitzAspectPrice e*hurwitzAspectPrice g*hurwitzAspectPrice c)):
    ‖(∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,F d e g c)-
      (∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,G d e g c)‖≤B*(∑'d:ℕ,hurwitzAspectPrice d)^4:=by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hurwitz_aspect_sum_prices N) b0)
  simp only [←sum_sub_distrib,mul_sum]
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro d hd
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro e he
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro g hg
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro c hc
  exact bound (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1 (mem_Ioc.mp hg).1 (mem_Ioc.mp hc).1

theorem hurwitz_aspect_gain_uniform :
    ∃C:ℝ,0≤C ∧ ∀{K L N:ℕ},0<K→0<L→(2*K)*(2*L)≤N→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectBox K L w z-hurwitzAspectMeanPrefix N (hurwitzAspectCell q (w.xor z) w z)‖≤
      C*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,M⟩:=hurwitz_aspect_gain_sample
  let X:=(∑'d:ℕ,hurwitzAspectPrice d)^4
  have x0:0≤X:=by dsimp only [X];positivity
  refine ⟨C*X,mul_nonneg c0 x0,?_⟩
  intro K L N kp lp hn w z q
  let A:=C*hurwitzAspectGain q
  have a0:0≤A:=mul_nonneg c0 (exp_pos _).le
  let B:=A*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))
  have b0:0≤B:=by dsimp only [B];positivity
  rw [hurwitz_aspect_gain_box kp lp hn,←hurwitz_aspect_gain_collapse,
    show C*X*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))=B*X by dsimp only [B,A];ring]
  apply weighted_total _ _ _ b0
  intro d e g c dp ep gp cp
  by_cases h:d*e*g≤N
  · simp only [ite_eq_left h,←mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left (M kp lp dp ep gp cp w z) (norm_nonneg _)).trans
    exact hurwitz_aspect_gain_price kp lp dp ep gp cp a0
  · rw [ite_eq_right h,ite_eq_right h,sub_self,norm_zero]
    exact mul_nonneg b0 (mul_nonneg (mul_nonneg (mul_nonneg (hurwitz_aspect_price_nonneg d)
      (hurwitz_aspect_price_nonneg e)) (hurwitz_aspect_price_nonneg g)) (hurwitz_aspect_price_nonneg c))

end YoungWu
end

-- AspectGainPartialBox
section
open Real Finset MeasureTheory
namespace YoungWu



noncomputable def hurwitzAspectPartialBox (K U L V:ℕ) (w z:Bool):ℂ:=
  ∑k∈Ioc K U,∑l∈Ioc L V,hurwitzFixedPairConstant k l w z

noncomputable def hurwitzAspectPartialSample (K U L V d e g c:ℕ) (w z:Bool):ℂ:=
  let f:=hurwitzAspectIntegrand (d*e*g) ((L:ℝ)/K) (w.xor z) w z
  hurwitzAspectGridTo K U (d*g*c) (fun x=>hurwitzAspectGridTo L V (e*g*c) (f x))

noncomputable def hurwitzAspectPartialCell (q X Y:ℝ) (s w z:Bool) (r:ℕ):ℂ:=
  ∫x in (1:ℝ)..X,∫y in (1:ℝ)..Y,hurwitzAspectIntegrand r q s w z x y

private theorem partial_layer {K U L V d e g c:ℕ} (kp:0<K) (lp:0<L)
    (dp:0<d) (ep:0<e) (gp:0<g) (cp:0<c) (N:ℕ) (w z:Bool):
    (∑k∈Ioc K U,∑l∈Ioc L V,hurwitzAspectTerm w z N k l d e g c)=
      if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectPartialSample K U L V d e g c w z else 0:=by
  by_cases h:d*e*g≤N
  · rw [ite_eq_left h]
    simp only [hurwitzAspectPartialSample,hurwitzAspectGridTo,sum_filter,smul_sum,mul_sum]
    apply sum_congr rfl;intro k hk
    by_cases m:d*g*c∣k
    · rw [ite_eq_left m,smul_sum,mul_sum]
      apply sum_congr rfl;intro l hl
      by_cases n:e*g*c∣l
      · rw [hurwitzAspectTerm,ite_eq_left ⟨h,m,n⟩,ite_eq_left n]
        exact weighted_term kp lp dp ep gp cp (kp.trans (mem_Ioc.mp hk).1) (lp.trans (mem_Ioc.mp hl).1) w z
      · simp only [hurwitzAspectTerm,n,and_false,ite_false,smul_zero,mul_zero]
    · simp only [hurwitzAspectTerm,m,false_and,and_false,ite_false,smul_zero,mul_zero,sum_const_zero]
  · simp only [hurwitzAspectTerm,h,false_and,ite_false,sum_const_zero]

theorem hurwitz_aspect_gain_partial_box {K U L V N:ℕ} (kp:0<K) (lp:0<L) (hn:U*V≤N) (w z:Bool):
    hurwitzAspectPartialBox K U L V w z=
      ∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,
        if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectPartialSample K U L V d e g c w z else 0:=by
  trans ∑k∈Ioc K U,∑l∈Ioc L V,∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectTerm w z N k l d e g c
  · apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
    obtain ⟨a,b⟩:=mem_Ioc.mp hk;obtain ⟨x,y⟩:=mem_Ioc.mp hl
    exact hurwitz_aspect_gain_sieve (kp.trans a) (lp.trans x) ((Nat.mul_le_mul b y).trans hn) w z
  · rw [swap]
    apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro e he
    apply sum_congr rfl;intro g hg;apply sum_congr rfl;intro c hc
    exact partial_layer kp lp (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1 (mem_Ioc.mp hg).1 (mem_Ioc.mp hc).1 N w z

theorem hurwitz_aspect_gain_partial_sample :
    ∃C:ℝ,0≤C ∧ ∀{K U L V d e g c:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→0<d→0<e→0<g→0<c→∀w z:Bool,
    let r:=d*e*g
    let q:=(L:ℝ)/K
    ‖hurwitzAspectPartialSample K U L V d e g c w z-hurwitzAspectPartialCell q ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z r‖≤
      C*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ)*
      (((((d*g*c:ℕ):ℝ)/K)^(1/3:ℝ))+(((e*g*c:ℕ):ℝ)/L)^(1/3:ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_regular
  refine ⟨12*C,by positivity,?_⟩
  intro K U L V d e g c kp lp ku u2 lv v2 dp ep gp cp w z r q
  have rp:0<r:=Nat.mul_pos (Nat.mul_pos dp ep) gp
  have qp:0<q:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  have a0:0≤C*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ):=mul_nonneg (mul_nonneg c0 (exp_pos _).le) (by positivity)
  obtain ⟨left,right⟩:=H rp qp (w.xor z) w z
  exact (hurwitz_aspect_partial_grid_rectangle kp lp (Nat.mul_pos (Nat.mul_pos dp gp) cp)
    (Nat.mul_pos (Nat.mul_pos ep gp) cp) ku u2 lv v2 a0 _ left right).trans_eq (by ring)

theorem hurwitz_aspect_gain_partial_uniform :
    ∃C:ℝ,0≤C ∧ ∀{K U L V N:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→U*V≤N→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectPartialBox K U L V w z-hurwitzAspectMeanPrefix N (hurwitzAspectPartialCell q ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z)‖≤
      C*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,M⟩:=hurwitz_aspect_gain_partial_sample
  let X:=(∑'d:ℕ,hurwitzAspectPrice d)^4
  have x0:0≤X:=by dsimp only [X];positivity
  refine ⟨C*X,mul_nonneg c0 x0,?_⟩
  intro K U L V N kp lp ku u2 lv v2 hn w z q
  let A:=C*hurwitzAspectGain q
  have a0:0≤A:=mul_nonneg c0 (exp_pos _).le
  let B:=A*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))
  have b0:0≤B:=by dsimp only [B];positivity
  rw [hurwitz_aspect_gain_partial_box kp lp hn,←hurwitz_aspect_gain_collapse,
    show C*X*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))=B*X by dsimp only [B,A];ring]
  apply weighted_total _ _ _ b0
  intro d e g c dp ep gp cp
  by_cases h:d*e*g≤N
  · simp only [ite_eq_left h,←mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left (M kp lp ku u2 lv v2 dp ep gp cp w z) (norm_nonneg _)).trans
    exact hurwitz_aspect_gain_price kp lp dp ep gp cp a0
  · rw [ite_eq_right h,ite_eq_right h,sub_self,norm_zero]
    exact mul_nonneg b0 (mul_nonneg (mul_nonneg (mul_nonneg (hurwitz_aspect_price_nonneg d)
      (hurwitz_aspect_price_nonneg e)) (hurwitz_aspect_price_nonneg g)) (hurwitz_aspect_price_nonneg c))

end YoungWu
end

-- AspectGainIntegration
section
open Real Finset Filter MeasureTheory
open scoped Topology
namespace YoungWu

private theorem mean_cap {B:ℝ} (b0:0≤B) {f:ℕ→ℂ}
    (h:∀{r:ℕ},0<r→‖f r‖≤B*(r:ℝ)^(-(1/2):ℝ)) (N:ℕ):
    ‖hurwitzAspectMeanPrefix N f‖≤(∑'c:ℕ,(1:ℝ)/(c:ℝ)^2)*(B*(∑'r:ℕ,(r:ℝ)^(-(3/2):ℝ))):=by
  have s:=Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ))
  have t:Summable (fun r:ℕ=>(r:ℝ)^(-(3/2):ℝ)):=Real.summable_nat_rpow.mpr (by norm_num)
  have a:‖∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2‖≤∑'c:ℕ,(1:ℝ)/(c:ℝ)^2:=by
    apply (norm_sum_le ..).trans
    apply le_trans _ (s.sum_le_tsum (Ioc 0 N) (fun _ _=>by positivity))
    apply sum_le_sum;intro c _
    rw [norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hurwitz_aspect_mu_bound c) (by positivity)
  rw [hurwitzAspectMeanPrefix,norm_mul]
  apply mul_le_mul a _ (norm_nonneg _) (tsum_nonneg fun _=>by positivity)
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (t.sum_le_tsum (Ioc 0 N) (fun _ _=>by positivity)) b0)
  rw [mul_sum]
  apply sum_le_sum;intro r hr
  have rp:0<r:=(mem_Ioc.mp hr).1
  have rr:=Nat.cast_pos (α:=ℝ).mpr rp
  rw [norm_mul,norm_div,Complex.norm_natCast]
  apply (mul_le_mul (div_le_div_of_nonneg_right (hurwitz_aspect_mu_bound r) rr.le) (h rp) (norm_nonneg _) (by positivity)).trans_eq
  rw [show -(3/2:ℝ)= -(1/2)-1 by norm_num,Real.rpow_sub rr,Real.rpow_one];ring

private theorem unit_limit {B:ℝ} (b0:0≤B) (f:ℕ→ℝ→ℂ)
    (reg:∀{r:ℕ},0<r→HurwitzAspectRegular (B*(r:ℝ)^(-(1/2):ℝ)) (f r))
    (g:ℝ→ℂ) (lim:∀x∈Set.Icc (1:ℝ) 2,
      Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>f r x)) atTop (𝓝 (g x))):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>∫x in (1:ℝ)..2,f r x)) atTop
      (𝓝 (∫x in (1:ℝ)..2,g x)):=by
  let a:=fun (r:ℕ)=>hurwitzAspectMu r/(r:ℂ)
  let b:=fun N:ℕ=>∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2
  let F:=fun (N:ℕ) (x:ℝ)=>hurwitzAspectMeanPrefix N (fun r=>f r x)
  let I:=Set.Ioc (1:ℝ) 2
  let μ:=volume.restrict I
  have fi (r:ℕ) (rp:0<r):Integrable (f r) μ:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(1:ℝ)≤2)).mp (reg rp).integrable
  have ii (N r:ℕ) (hr:r∈Ioc 0 N):Integrable (fun x=>a r*f r x) μ:=
    (fi r (mem_Ioc.mp hr).1).const_mul _
  have me (N:ℕ):Integrable (F N) μ:= (integrable_finsetSum _ (ii N)).const_mul (b N)
  have eq (N:ℕ):(∫x,F N x ∂μ)=hurwitzAspectMeanPrefix N (fun r=>∫x,f r x ∂μ):=by
    change (∫x,b N*(∑r∈Ioc 0 N,a r*f r x) ∂μ)=_
    rw [integral_const_mul,integral_finsetSum _ (ii N)]
    simp only [integral_const_mul];rfl
  simp_rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2)]
  change Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>∫x,f r x ∂μ)) atTop (𝓝 (∫x,g x ∂μ))
  simp_rw [←eq]
  let C:=(∑'c:ℕ,(1:ℝ)/(c:ℝ)^2)*(B*(∑'r:ℕ,(r:ℝ)^(-(3/2):ℝ)))
  apply tendsto_integral_of_dominated_convergence (fun _=>C) (fun N=>(me N).aestronglyMeasurable)
  · exact integrableOn_const (by dsimp [I];rw [Real.volume_Ioc];finiteness)
  · intro N
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioc)] with x hx
    exact mean_cap b0 (fun hr=>(reg hr).cap x (Set.Ioc_subset_Icc_self hx)) N
  · filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioc)] with x hx
    exact lim x (Set.Ioc_subset_Icc_self hx)

private theorem regular_integral {A:ℝ} (f:ℝ→ℝ→ℂ)
    (left:∀y∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y))
    (right:∀x∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):
    HurwitzAspectRegular A (fun x=>∫y in (1:ℝ)..2,f x y):=by
  refine ⟨fun x hx=>(right x hx).integral_cap,?_⟩
  intro x hx u hu
  rw [←intervalIntegral.integral_sub (right x hx).integrable (right u hu).integrable]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A*|x-u|^(1/3:ℝ)) ?_).trans_eq
  · norm_num
  · intro y hy;rw [Set.uIoc_of_le (by norm_num:(1:ℝ)≤2)] at hy
    exact (left y (Set.Ioc_subset_Icc_self hy)).diff x hx u hu

theorem hurwitz_aspect_gain_integrated {q:ℝ} (qp:0<q) (s w z:Bool):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (hurwitzAspectCell q s w z)) atTop
      (𝓝 (hurwitzOwnInfiniteMain q⁻¹ s w z)):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_gain_regular
  let A:=B*hurwitzAspectGain q
  have a0:0≤A:=mul_nonneg b0 (exp_pos _).le
  let F:=fun r:ℕ=>hurwitzAspectIntegrand r q s w z
  let Z:=((6/π^2:ℝ):ℂ)
  let G:=fun x y:ℝ=>x⁻¹ • (y⁻¹ • (Z*hurwitzSignedAspectDensity s w z (q*y/x)))
  have formula:hurwitzOwnInfiniteMain q⁻¹ s w z=∫x in (1:ℝ)..2,∫y in (1:ℝ)..2,G x y:=by
    rw [hurwitz_own_infinite_cell (inv_pos.mpr qp),inv_inv,←hurwitz_cell_const_mul,hurwitzHaarAspectCell]
    apply intervalIntegral.integral_congr;intro x _;dsimp only [G];rw [intervalIntegral.integral_smul]
  rw [formula]
  apply unit_limit a0 (fun r x=>∫y in (1:ℝ)..2,F r x y) (fun hr=>
    regular_integral _ (H hr qp s w z).1 (H hr qp s w z).2)
  intro x hx
  apply unit_limit a0 (fun r=>F r x) (fun hr=>(H hr qp s w z).2 x hx)
  intro y hy
  have rp:0<q*y/x:=div_pos (mul_pos qp (zero_lt_one.trans_le hy.1)) (zero_lt_one.trans_le hx.1)
  apply (((hurwitz_aspect_gain_pointwise rp s w z).const_smul y⁻¹).const_smul x⁻¹).congr
  intro N
  simp only [F,hurwitzAspectIntegrand,hurwitzAspectMeanPrefix,Complex.real_smul,mul_sum]
  apply sum_congr rfl;intro r _;ring

end YoungWu
end

-- AspectGainDensity
section
open Real Finset Filter
open scoped Topology
namespace YoungWu


theorem hurwitz_aspect_gain_arithmetic :
    ∃C:ℝ,0≤C ∧ ∀{K L:ℕ},0<K→0<L→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectBox K L w z-hurwitzOwnInfiniteMain q⁻¹ (w.xor z) w z‖≤
      C*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_uniform
  refine ⟨C,c0,?_⟩
  intro K L kp lp w z q
  have qp:0<q:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  apply le_of_tendsto ((tendsto_const_nhds.sub (hurwitz_aspect_gain_integrated qp (w.xor z) w z)).norm)
  filter_upwards [eventually_ge_atTop ((2*K)*(2*L))] with N hn
  exact H kp lp hn w z

theorem hurwitz_aspect_gain_continuous :
    ∃C:ℝ,0≤C ∧ ∀{q:ℝ},0<q→∀s w z:Bool,‖hurwitzOwnInfiniteMain q⁻¹ s w z‖≤C*hurwitzAspectGain q:=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_gain_regular
  let u:=∑'c:ℕ,(1:ℝ)/(c:ℝ)^2
  let v:=∑'r:ℕ,(r:ℝ)^(-(3/2):ℝ)
  have u0:0≤u:=tsum_nonneg (fun _=>by positivity)
  have v0:0≤v:=tsum_nonneg (fun _=>by positivity)
  refine ⟨u*B*v,by positivity,?_⟩
  intro q qp s w z
  have a0:0≤B*hurwitzAspectGain q:=mul_nonneg b0 (exp_pos _).le
  have cap {r:ℕ} (rp:0<r):‖hurwitzAspectCell q s w z r‖≤B*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ):=by
    obtain ⟨left,right⟩:=H rp qp s w z
    exact (regular_integral _ left right).integral_cap
  apply le_of_tendsto (hurwitz_aspect_gain_integrated qp s w z).norm
  apply Eventually.of_forall;intro N
  exact (mean_cap a0 (f:=hurwitzAspectCell q s w z) (fun rp=>cap rp) N).trans_eq (by dsimp only [u,v];ring)

end YoungWu
end

-- AspectGainPartial
section
open Real Finset Filter MeasureTheory
open scoped Topology
namespace YoungWu


noncomputable def hurwitzAspectPartialMain (q X Y:ℝ) (s w z:Bool):ℂ:=
  ((6/π^2:ℝ):ℂ)*(∫x in (1:ℝ)..X, x⁻¹ • (∫y in (1:ℝ)..Y, y⁻¹ • hurwitzSignedAspectDensity s w z (q*y/x)))

private theorem partial_unit_limit {U:ℝ} (u1:1≤U) (u2:U≤2) {B:ℝ} (b0:0≤B) (f:ℕ→ℝ→ℂ)
    (reg:∀{r:ℕ},0<r→HurwitzAspectRegular (B*(r:ℝ)^(-(1/2):ℝ)) (f r))
    (g:ℝ→ℂ) (lim:∀x∈Set.Icc (1:ℝ) 2,
      Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>f r x)) atTop (𝓝 (g x))):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>∫x in (1:ℝ)..U,f r x)) atTop
      (𝓝 (∫x in (1:ℝ)..U,g x)):=by
  let a:=fun (r:ℕ)=>hurwitzAspectMu r/(r:ℂ)
  let b:=fun N:ℕ=>∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2
  let F:=fun (N:ℕ) (x:ℝ)=>hurwitzAspectMeanPrefix N (fun r=>f r x)
  let I:=Set.Ioc (1:ℝ) U
  let μ:=volume.restrict I
  have fi (r:ℕ) (rp:0<r):Integrable (f r) μ:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le u1).mp (hurwitz_aspect_partial_integrable u1 u2 (reg rp))
  have ii (N r:ℕ) (hr:r∈Ioc 0 N):Integrable (fun x=>a r*f r x) μ:=
    (fi r (mem_Ioc.mp hr).1).const_mul _
  have me (N:ℕ):Integrable (F N) μ:= (integrable_finsetSum _ (ii N)).const_mul (b N)
  have eq (N:ℕ):(∫x,F N x ∂μ)=hurwitzAspectMeanPrefix N (fun r=>∫x,f r x ∂μ):=by
    change (∫x,b N*(∑r∈Ioc 0 N,a r*f r x) ∂μ)=_
    rw [integral_const_mul,integral_finsetSum _ (ii N)]
    simp only [integral_const_mul];rfl
  simp_rw [intervalIntegral.integral_of_le u1]
  change Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>∫x,f r x ∂μ)) atTop (𝓝 (∫x,g x ∂μ))
  simp_rw [←eq]
  let C:=(∑'c:ℕ,(1:ℝ)/(c:ℝ)^2)*(B*(∑'r:ℕ,(r:ℝ)^(-(3/2):ℝ)))
  apply tendsto_integral_of_dominated_convergence (fun _=>C) (fun N=>(me N).aestronglyMeasurable)
  · exact integrableOn_const (by dsimp [I];rw [Real.volume_Ioc];finiteness)
  · intro N
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioc)] with x hx
    exact mean_cap b0 (fun hr=>(reg hr).cap x ⟨hx.1.le,hx.2.trans u2⟩) N
  · filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioc)] with x hx
    exact lim x ⟨hx.1.le,hx.2.trans u2⟩

theorem hurwitz_aspect_gain_partial_integrated {q X Y:ℝ} (qp:0<q)
    (x1:1≤X) (x2:X≤2) (y1:1≤Y) (y2:Y≤2) (s w z:Bool):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (hurwitzAspectPartialCell q X Y s w z)) atTop
      (𝓝 (hurwitzAspectPartialMain q X Y s w z)):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_gain_regular
  let A:=B*hurwitzAspectGain q
  have a0:0≤A:=mul_nonneg b0 (exp_pos _).le
  let F:=fun r:ℕ=>hurwitzAspectIntegrand r q s w z
  let Z:=((6/π^2:ℝ):ℂ)
  let G:=fun x y:ℝ=>x⁻¹ • (y⁻¹ • (Z*hurwitzSignedAspectDensity s w z (q*y/x)))
  have formula:hurwitzAspectPartialMain q X Y s w z=∫x in (1:ℝ)..X,∫y in (1:ℝ)..Y,G x y:=by
    rw [hurwitzAspectPartialMain,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro x _
    dsimp only
    rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro y _
    simp only [G,Z,Complex.real_smul]
    ring
  rw [formula]
  apply partial_unit_limit x1 x2 a0 (fun r x=>∫y in (1:ℝ)..Y,F r x y) (fun hr=>
    hurwitz_aspect_partial_regular (by positivity) y1 y2 _ (H hr qp s w z).1 (H hr qp s w z).2)
  intro x hx
  apply partial_unit_limit y1 y2 a0 (fun r=>F r x) (fun hr=>(H hr qp s w z).2 x hx)
  intro y hy
  have rp:0<q*y/x:=div_pos (mul_pos qp (zero_lt_one.trans_le hy.1)) (zero_lt_one.trans_le hx.1)
  apply (((hurwitz_aspect_gain_pointwise rp s w z).const_smul y⁻¹).const_smul x⁻¹).congr
  intro N
  simp only [F,hurwitzAspectIntegrand,hurwitzAspectMeanPrefix,Complex.real_smul,mul_sum]
  apply sum_congr rfl;intro r _;ring

theorem hurwitz_aspect_gain_partial :
    ∃C:ℝ,0≤C ∧ ∀{K U L V:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectPartialBox K U L V w z-hurwitzAspectPartialMain q ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z‖≤
      C*hurwitzAspectGain q*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_partial_uniform
  refine ⟨C,c0,?_⟩
  intro K U L V kp lp ku u2 lv v2 w z q
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have qp:0<q:=div_pos lr kr
  have X1:1≤(U:ℝ)/K:=(one_le_div kr).mpr (by exact_mod_cast ku)
  have X2:(U:ℝ)/K≤2:=(div_le_iff₀ kr).mpr (by exact_mod_cast u2)
  have Y1:1≤(V:ℝ)/L:=(one_le_div lr).mpr (by exact_mod_cast lv)
  have Y2:(V:ℝ)/L≤2:=(div_le_iff₀ lr).mpr (by exact_mod_cast v2)
  apply le_of_tendsto ((tendsto_const_nhds.sub (hurwitz_aspect_gain_partial_integrated qp X1 X2 Y1 Y2 (w.xor z) w z)).norm)
  filter_upwards [eventually_ge_atTop (U*V)] with N hn
  exact H kp lp ku u2 lv v2 hn w z

end YoungWu
end

-- AspectGainDirectedGrid
section
section

open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu
open private multiples from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
open private moebius_fraction_complex from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

private theorem weighted_height {k l:ℕ} (kp:0<k) (lp:0<l) {f:ℤ→ℂ} (fs:Summable f):
    (∑'n:ℤ,hurwitzFixedChordFactor k l n*f n)=
    ((k:ℂ)*l)⁻¹*∑d∈k.divisors,∑e∈l.divisors,
      let g:=(k/d).gcd (l/e)
      (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g*
        ∑'m:ℤ,f ((d*e*g:ℕ)*m):=by
  let g:=fun (d e:ℕ)=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let c:=fun d e=>(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g d e
  let j:=fun d e (n:ℤ)=>if r d e∣n.natAbs then f n else 0
  let u:=fun d e n=>c d e*j d e n
  have js d e:Summable (j d e):=by
    have eq:j d e=({n:ℤ|r d e∣n.natAbs}).indicator f:=by funext n;by_cases h:r d e∣n.natAbs <;> simp [j,h,Set.indicator]
    rw [eq];exact fs.indicator _
  have us d e:Summable (u d e):=(js d e).mul_left _
  let Q:=((k:ℂ)*l)⁻¹
  have point (n:ℤ):hurwitzFixedChordFactor k l n*f n=Q*∑d∈k.divisors,∑e∈l.divisors,u d e n:=by
    have base:hurwitzFixedChordFactor k l n*f n=Q*((hurwitzDeterminantDensity n.natAbs k l:ℂ)*f n):=by
      simp only [hurwitzFixedChordFactor,Q,div_eq_mul_inv];ring
    rw [base];congr 1
    unfold hurwitzDeterminantDensity
    push_cast
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro d _
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro e _
    by_cases h:r d e∣n.natAbs
    · simp only [u,j,ite_eq_left h,r,g,c] at *
      simp
    · simp only [u,j,ite_eq_right h,mul_zero]
      change ((if d*e*((k/d).gcd (l/e))∣n.natAbs then _ else 0:ℝ):ℂ)*f n=0
      rw [ite_eq_right h,Complex.ofReal_zero,zero_mul]
  simp_rw [point]
  rw [tsum_mul_left,Summable.tsum_finsetSum (fun d _=>summable_sum (fun e _=>us d e))]
  apply congrArg (Q*·);apply Finset.sum_congr rfl;intro d hd
  rw [Summable.tsum_finsetSum (fun e _=>us d e)]
  apply Finset.sum_congr rfl;intro e he
  have rd:0<r d e:=Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he))
    (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)))
  change (∑'n:ℤ,c d e*j d e n)=c d e*∑'m:ℤ,f ((r d e:ℤ)*m)
  rw [tsum_mul_left]
  exact congrArg (c d e*·) (multiples f (r d e) rd)

theorem hurwitz_aspect_directed_progressions {p k l:ℕ} (pp:0<p) (kp:0<k) (lp:0<l) (w z:Bool):
    hurwitzAspectDirectedPair p k l w z=((k:ℂ)*l)⁻¹*∑d∈k.divisors,∑e∈l.divisors,
      let g:=(k/d).gcd (l/e)
      (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g*
        hurwitzAspectDirectedProgression (d*e*g) ((l:ℝ)/k) ((k:ℝ)*l/p) (w.xor z) w z:=by
  let R:=(l:ℝ)/k
  let E:=(k:ℝ)*l/p
  have rp:0<R:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  let f:=fun n:ℤ=>if n=0 then (0:ℂ) else hurwitzAspectDirectedLayer R E n (w.xor z) w z
  have fs:Summable f:=(hurwitz_aspect_directed_summable (E:=E) rp (w.xor z) w z).of_norm
  have eq (n:ℤ):(if n=0 then 0 else hurwitzFixedChordFactor k l n*
      hurwitzAspectDirectedLayer R E n (w.xor z) w z)=hurwitzFixedChordFactor k l n*f n:=by
    by_cases h:n=0 <;> simp [f,h]
  have left:E/R=(k:ℝ)^2/p:=by dsimp only [E,R];field_simp <;> ring
  have right:E*R=(l:ℝ)^2/p:=by dsimp only [E,R];field_simp <;> ring
  let g:=fun (d e:ℕ)=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let c:=fun d e=>(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g d e
  let S:=fun d e=>∑'m:ℤ,f ((r d e:ℤ)*m)
  let W:=hurwitzAspectProfileTail w (E/R)*conj (hurwitzAspectProfileTail z (E*R))
  let Q:=((k:ℂ)*l)⁻¹
  let a:=fun d:ℕ=>(ArithmeticFunction.moebius d:ℂ)/(d:ℂ)
  have div (d e:ℕ) (hd:d∈k.divisors) (he:e∈l.divisors):c d e*(W/(r d e:ℂ))=(a d*a e)*W:=by
    have d0:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have e0:(e:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
    have g0:((g d e:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))).ne'
    dsimp only [a,c,r]
    push_cast
    field_simp
  have ind:(∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)))=
      (((k.totient:ℂ)/k)*((l.totient:ℂ)/l))*W:=by
    rw [←moebius_fraction_complex kp,←moebius_fraction_complex lp]
    change _=((∑d∈k.divisors,a d)*(∑e∈l.divisors,a e))*W
    rw [sum_mul,sum_mul]
    apply sum_congr rfl;intro d hd
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun e he=>div d e hd he
  have bg:((k.totient:ℂ)/(k:ℂ)^2)*((l.totient:ℂ)/(l:ℂ)^2)*W=
      Q*∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)):=by
    rw [ind];dsimp only [Q];ring
  rw [hurwitzAspectDirectedPair,←left,←right]
  change (∑'n:ℤ,if n=0 then 0 else hurwitzFixedChordFactor k l n*
    hurwitzAspectDirectedLayer R E n (w.xor z) w z)-((k.totient:ℂ)/(k:ℂ)^2)*((l.totient:ℂ)/(l:ℂ)^2)*W=_
  simp_rw [eq]
  rw [weighted_height kp lp fs,bg]
  change Q*(∑d∈k.divisors,∑e∈l.divisors,c d e*S d e)-Q*(∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)))=_
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (Q*·);apply sum_congr rfl;intro d hd
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro e he
  have rd:0<r d e:=Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he))
    (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)))
  change c d e*S d e-c d e*(W/(r d e:ℂ))=c d e*hurwitzAspectDirectedProgression (r d e) R E (w.xor z) w z
  rw [←mul_sub,hurwitzAspectDirectedProgression]
  have nz:(r d e:ℤ)≠0:=Nat.cast_ne_zero.mpr rd.ne'
  simp only [S,f,mul_eq_zero,nz,false_or,Int.cast_mul,Int.cast_natCast,W]

noncomputable def hurwitzAspectLocalPrice (k l:ℕ):ℝ:=
  (k:ℝ)⁻¹*(l:ℝ)⁻¹*(∑d∈k.divisors,∑e∈l.divisors,
    let g:=(k/d).gcd (l/e)
    (g:ℝ)*((d*e*g:ℕ):ℝ)^(-(1/2):ℝ))

theorem hurwitz_aspect_price_pos (k l:ℕ):0≤hurwitzAspectLocalPrice k l:=by
  unfold hurwitzAspectLocalPrice
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by dsimp only;positivity)))

theorem hurwitz_aspect_pair_removal :
    ∃C:ℝ,0≤C ∧ ∀{p k l:ℕ},0<p→0<k→0<l→∀w z:Bool,
    ‖hurwitzAspectDirectedPair p k l w z-hurwitzFixedPairConstant k l w z‖≤
      C*hurwitzAspectLocalPrice k l*min (((k:ℝ)^2/p)^(1/5:ℝ)) (((l:ℝ)^2/p)^(1/5:ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_directed_removal
  refine ⟨C,c0,?_⟩
  intro p k l pp kp lp w z
  let R:=(l:ℝ)/k
  let E:=(k:ℝ)*l/p
  have rp:0<R:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  have e0:0≤E:=by dsimp only [E];positivity
  have left:E/R=(k:ℝ)^2/p:=by dsimp only [E,R];field_simp <;> ring
  have right:E*R=(l:ℝ)^2/p:=by dsimp only [E,R];field_simp <;> ring
  let V:=min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ))
  let A:=fun r:ℕ=>hurwitzCenteredChordProgression r R (w.xor z) w z
  let B:=fun r:ℕ=>hurwitzAspectDirectedProgression r R E (w.xor z) w z
  let g:=fun (d e:ℕ)=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let f:=fun d e=>(hurwitzAspectMu d*hurwitzAspectMu e*(g d e:ℂ))*(A (r d e)-B (r d e))
  let t:=fun d e=>(g d e:ℝ)*(r d e:ℝ)^(-(1/2):ℝ)
  have term (d:ℕ) (hd:d∈k.divisors) (e:ℕ) (he:e∈l.divisors):‖f d e‖≤(C*V)*t d e:=by
    have rd:0<r d e:=Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he))
      (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)))
    have a:‖hurwitzAspectMu d*hurwitzAspectMu e‖≤1:=by
      rw [norm_mul]
      exact mul_le_one₀ (hurwitz_aspect_mu_bound d) (norm_nonneg _) (hurwitz_aspect_mu_bound e)
    dsimp only [f];rw [norm_mul,norm_mul,Complex.norm_natCast]
    apply (mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) a) (H rp e0 rd (w.xor z) w z)
      (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
    dsimp only [t,V];ring
  have both:‖∑d∈k.divisors,∑e∈l.divisors,f d e‖≤C*V*(∑d∈k.divisors,∑e∈l.divisors,t d e):=by
    simp_rw [mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum (fun d hd=>(norm_sum_le ..).trans (sum_le_sum (term d hd))))
  rw [norm_sub_rev,hurwitz_fixed_pair_progressions kp lp,hurwitz_aspect_directed_progressions pp kp lp,
    ←mul_sub,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,←mul_sub]
  change ‖((k:ℂ)*l)⁻¹*(∑d∈k.divisors,∑e∈l.divisors,f d e)‖≤_
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_inv_rev,←left,←right]
  apply (mul_le_mul_of_nonneg_left both (by positivity:(0:ℝ)≤(l:ℝ)⁻¹*(k:ℝ)⁻¹)).trans_eq
  change (l:ℝ)⁻¹*(k:ℝ)⁻¹*(C*V*(∑d∈k.divisors,∑e∈l.divisors,t d e))=
      C*((k:ℝ)⁻¹*(l:ℝ)⁻¹*(∑d∈k.divisors,∑e∈l.divisors,t d e))*V
  ring

private theorem harmonic_multiple {m:ℕ} (mp:0< m) (T:ℕ):
    (∑k∈Ioc 0 T,if m∣k then (k:ℝ)⁻¹ else 0)≤(m:ℝ)⁻¹*(1+log T):=by
  rw [←sum_filter,hurwitz_divisor_window mp,Nat.zero_div]
  simp only [Nat.cast_mul,mul_inv_rev,mul_comm _ (m:ℝ)⁻¹]
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (harmonic_sum_bound T)
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_Icc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _)⟩
  · intro n _ _;positivity

private theorem pair_triple {G:ℕ→ℕ→ℕ→ℕ→ℕ→ℝ} (S:Finset ℕ):
    (∑k∈S,∑l∈S,∑d∈S,∑e∈S,∑h∈S,G k l d e h)=
      ∑d∈S,∑e∈S,∑h∈S,∑k∈S,∑l∈S,G k l d e h:=by
  calc
    _=∑a∈S×ˢS,∑b∈S×ˢ(S×ˢS),G a.1 a.2 b.1 b.2.1 b.2.2:=by simp only [sum_product]
    _=_:=by rw [sum_comm];simp only [sum_product]

theorem hurwitz_aspect_local_total (T:ℕ):
    (∑k∈Ioc 0 T,∑l∈Ioc 0 T,hurwitzAspectLocalPrice k l)≤
      (1+log T)^2*(∑'n:ℕ,(n:ℝ)^(-(3/2):ℝ))^3:=by
  let S:=Ioc 0 T
  let U:=fun m k:ℕ=>if m∣k then (k:ℝ)⁻¹ else 0
  let W:=fun d e h:ℕ=>(h:ℝ)*((d*e*h:ℕ):ℝ)^(-(1/2):ℝ)
  let G:=fun k l d e h=>W d e h*U (d*h) k*U (e*h) l
  let v:=fun n:ℕ=>(n:ℝ)^(-(3/2):ℝ)
  let L:=1+log T
  have up (m k:ℕ):0≤U m k:=by dsimp only [U];split <;> positivity
  have wp (d e h:ℕ):0≤W d e h:=by dsimp only [W];positivity
  have gp (k l d e h:ℕ):0≤G k l d e h:=mul_nonneg (mul_nonneg (wp ..) (up ..)) (up ..)
  have sub (k:ℕ) (hk:k∈S):k.divisors⊆S:=by
    intro d hd
    exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd (mem_Ioc.mp hk).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Ioc.mp hk).2⟩
  have point (k:ℕ) (hk:k∈S) (l:ℕ) (hl:l∈S):
      hurwitzAspectLocalPrice k l≤∑d∈S,∑e∈S,∑h∈S,G k l d e h:=by
    rw [hurwitzAspectLocalPrice]
    simp_rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub k hk) (fun _ _ _=>
      sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>gp ..))))
    apply sum_le_sum;intro d hd
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sub l hl) (fun _ _ _=>sum_nonneg (fun _ _=>gp ..)))
    apply sum_le_sum;intro e he
    let h:=(k/d).gcd (l/e)
    have dp:=Nat.dvd_of_mem_divisors hd
    have ep:=Nat.dvd_of_mem_divisors he
    have pp:=Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hk).1 dp) (Nat.pos_of_mem_divisors hd)
    have hi:h∈S:=mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left _ pp,
      ((Nat.gcd_le_left (l/e) pp).trans (Nat.div_le_self k d)).trans (mem_Ioc.mp hk).2⟩
    have a:d*h∣k:=(Nat.dvd_div_iff_mul_dvd dp).mp (Nat.gcd_dvd_left ..)
    have b:e*h∣l:=(Nat.dvd_div_iff_mul_dvd ep).mp (Nat.gcd_dvd_right ..)
    apply le_trans _ (single_le_sum (f:=G k l d e) (fun j _=>gp ..) hi)
    change (k:ℝ)⁻¹*(l:ℝ)⁻¹*W d e h≤W d e h*U (d*h) k*U (e*h) l
    dsimp only [U];rw [ite_eq_left a,ite_eq_left b];exact le_of_eq (by ring)
  have l0:0≤L:=by
    have h:=harmonic_sum_bound T
    exact le_trans (sum_nonneg (fun _ _=>by positivity)) h
  have triple (d:ℕ) (hd:d∈S) (e:ℕ) (he:e∈S) (h:ℕ) (hh:h∈S):
      (∑k∈S,∑l∈S,G k l d e h)≤L^2*(v d*v e*v h):=by
    have dp:0<d:=(mem_Ioc.mp hd).1
    have ep:0<e:=(mem_Ioc.mp he).1
    have hp:0<h:=(mem_Ioc.mp hh).1
    have i:(∑k∈S,U (d*h) k)≤((d*h:ℕ):ℝ)⁻¹*L:=harmonic_multiple (Nat.mul_pos dp hp) T
    have j:(∑l∈S,U (e*h) l)≤((e*h:ℕ):ℝ)⁻¹*L:=harmonic_multiple (Nat.mul_pos ep hp) T
    dsimp only [G]
    simp_rw [←mul_sum]
    rw [←sum_mul,←mul_sum,mul_assoc (W d e h)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul i j (sum_nonneg (fun _ _=>up ..)) (by positivity)) (wp d e h)).trans_eq
    dsimp only [W,v]
    push_cast
    have dr:=Nat.cast_pos (α:=ℝ).mpr dp
    have er:=Nat.cast_pos (α:=ℝ).mpr ep
    have hr:=Nat.cast_pos (α:=ℝ).mpr hp
    rw [Real.mul_rpow (by positivity) hr.le,Real.mul_rpow dr.le er.le,
      show -(3/2:ℝ)= -(1/2)-1 by norm_num,Real.rpow_sub dr,Real.rpow_sub er,Real.rpow_sub hr,
      Real.rpow_one,Real.rpow_one,Real.rpow_one]
    field_simp <;> ring
  apply (sum_le_sum (fun k hk=>sum_le_sum (point k hk))).trans
  rw [pair_triple S]
  apply (sum_le_sum (fun d hd=>sum_le_sum (fun e he=>sum_le_sum (triple d hd e he)))).trans
  have vs:Summable v:=Real.summable_nat_rpow.mpr (by norm_num)
  have cmp:(∑n∈S,v n)≤∑'n:ℕ,v n:=vs.sum_le_tsum S (fun _ _=>by dsimp only [v];positivity)
  have ns:0≤∑n∈S,v n:=sum_nonneg (fun _ _=>by dsimp only [v];positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ns cmp 3) (sq_nonneg L))
  rw [show (∑n∈S,v n)^3=(∑n∈S,v n)*(∑n∈S,v n)*(∑n∈S,v n) by ring]
  apply le_of_eq
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring

theorem hurwitz_aspect_short_total :
    ∃C:ℝ,0≤C ∧ ∀{p K T:ℕ},0<p→∀w z:Bool,
      (∑k∈Ioc 0 T,∑l∈Ioc 0 T,if k≤K ∨ l≤K then
        ‖hurwitzAspectDirectedPair p k l w z-hurwitzFixedPairConstant k l w z‖ else 0)≤
      C*(1+log T)^2*((K:ℝ)^2/p)^(1/5:ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_pair_removal
  let S:=∑'n:ℕ,(n:ℝ)^(-(3/2):ℝ)
  have s0:0≤S:=tsum_nonneg (fun _=>by positivity)
  refine ⟨C*S^3,by positivity,?_⟩
  intro p K T pp w z
  let D:=((K:ℝ)^2/p)^(1/5:ℝ)
  have d0:0≤D:=by dsimp only [D];positivity
  have v (m:ℕ) (h:m≤K):((m:ℝ)^2/p)^(1/5:ℝ)≤D:=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) 2) (by positivity)) (by norm_num)
  have point (k:ℕ) (hk:k∈Ioc 0 T) (l:ℕ) (hl:l∈Ioc 0 T):
      (if k≤K ∨ l≤K then ‖hurwitzAspectDirectedPair p k l w z-hurwitzFixedPairConstant k l w z‖ else 0)≤
        C*D*hurwitzAspectLocalPrice k l:=by
    have h:=hurwitz_aspect_price_pos k l
    split
    · rename_i a
      apply (H pp (mem_Ioc.mp hk).1 (mem_Ioc.mp hl).1 w z).trans
      rw [mul_right_comm C]
      apply mul_le_mul_of_nonneg_right _ h
      apply mul_le_mul_of_nonneg_left _ c0
      exact a.elim (fun x=>(min_le_left ..).trans (v k x)) (fun x=>(min_le_right ..).trans (v l x))
    · exact mul_nonneg (mul_nonneg c0 d0) h
  apply (sum_le_sum (fun k hk=>sum_le_sum (point k hk))).trans
  simp_rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (hurwitz_aspect_local_total T) (mul_nonneg c0 d0)).trans_eq
    (by dsimp only [S,D];ring)

end YoungWu

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate
namespace YoungWu
open private interpolate profile_slope from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part049AspectGainShift

theorem hurwitz_aspect_envelope_inv {x:ℝ} (xp:0<x):hurwitzCompactAreaEnvelope x≤x⁻¹:=by
  rw [hurwitzCompactAreaEnvelope,ite_eq_left xp,←Real.rpow_neg_one]
  rcases le_total x 1 with h|h
  · exact (min_le_left ..).trans (Real.rpow_le_rpow_of_exponent_ge xp h (by norm_num))
  · exact (min_le_right ..).trans (Real.rpow_le_rpow_of_exponent_le h (by norm_num))

private theorem envelope_doubling {x d:ℝ} (xp:0<x) (d1:1≤d) (d2:d≤2):
    hurwitzCompactAreaEnvelope (x/d)≤4*hurwitzCompactAreaEnvelope x:=by
  have dp:=zero_lt_one.trans_le d1
  have d4:d^2≤4:=by nlinarith
  have bound {a:ℝ} (a2:a≤2):(x/d)^(-a)≤4*x^(-a):=by
    rw [Real.div_rpow xp.le dp.le,Real.rpow_neg dp.le,div_inv_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le d1 a2).trans (by rwa [Real.rpow_two])
  rw [hurwitzCompactAreaEnvelope,hurwitzCompactAreaEnvelope,ite_eq_left (div_pos xp dp),ite_eq_left xp,
    mul_min_of_nonneg _ _ (by norm_num)]
  exact min_le_min (bound (by norm_num)) (bound (by norm_num))

private theorem profile_turn :
    ∃B:ℝ,0≤B ∧ ∀w:Bool,∀{x d:ℝ},0<x→1≤d→
    ‖hurwitzNormalizedSignedProfile w (x*d)-hurwitzNormalizedSignedProfile w x‖≤
      B*(d-1)^(1/3:ℝ)*hurwitzCompactAreaEnvelope x:=by
  obtain ⟨L,l0,S⟩:=profile_slope
  obtain ⟨A,a0,H⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(13/16:ℝ))
  obtain ⟨C,c0,G⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(43/16:ℝ))
  let B:=L+2*A+2*C
  have b0:0≤B:=by dsimp only [B];positivity
  refine ⟨B,b0,?_⟩
  intro w x d xp d1
  let M:=‖hurwitzNormalizedSignedProfile w (x*d)-hurwitzNormalizedSignedProfile w x‖
  have m0:0≤M:=norm_nonneg _
  have y:x≤x*d:=le_mul_of_one_le_right xp.le d1
  have s0:=sub_nonneg.mpr d1
  have slope:M≤B*(d-1)*x^(-(5/8):ℝ):=by
    apply (S w xp y).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show L≤B by dsimp only [B];linarith) (Real.rpow_nonneg xp.le (-(13/8):ℝ))) (sub_nonneg.mpr y)).trans_eq
    rw [show -(13/8:ℝ)= -(5/8)-1 by norm_num,Real.rpow_sub xp,Real.rpow_one]
    field_simp <;> ring
  have cap {J β:ℝ} (j0:0≤J) (β0:0≤β) (jb:2*J≤B)
      (b:∀{t:ℝ},0<t→‖hurwitzNormalizedSignedProfile w t‖≤J*t^(-β)):
      M≤B*(d-1)^(1/3:ℝ)*x^(-(5/8)*(1/3)-β*(1-1/3)):=by
    apply interpolate m0 b0 xp s0 (by norm_num) (by norm_num) slope
    have h:‖hurwitzNormalizedSignedProfile w (x*d)‖≤J*x^(-β):=
      (b (xp.trans_le y)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp y (neg_nonpos.mpr β0)) j0)
    apply (norm_sub_le ..).trans
    apply (add_le_add h (b xp)).trans
    rw [←two_mul,←mul_assoc];exact mul_le_mul_of_nonneg_right jb (by positivity)
  have v:=cap a0 (by norm_num:0≤(13/16:ℝ)) (by dsimp only [B];linarith) (fun tp=>H w tp)
  have u:=cap c0 (by norm_num:0≤(43/16:ℝ)) (by dsimp only [B];linarith) (fun tp=>G w tp)
  rw [show -(5/8:ℝ)*(1/3)-(13/16)*(1-1/3)= -(3/4) by norm_num] at v
  rw [show -(5/8:ℝ)*(1/3)-(43/16)*(1-1/3)= -2 by norm_num] at u
  rw [hurwitzCompactAreaEnvelope,ite_eq_left xp,mul_min_of_nonneg _ _ (by positivity)]
  exact le_min v u

private theorem axis_cut_shift :
    ∃C:ℝ,0≤C ∧ ∀{R E r d:ℝ},0<R→0<E→0<r→1≤d→∀s w z:Bool,
    ‖hurwitzAspectAxisSum r R E s w z-hurwitzAspectAxisSum r R (E*d) s w z‖≤C*(d-1)/r:=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  have m0:=hurwitz_aspect_mass_nonneg
  refine ⟨2*A^2*hurwitzAspectEnvelopeMass,by positivity,?_⟩
  intro R E r d rp ep rr d1 s w z
  have ed:E≤E*d:=le_mul_of_one_le_right ep.le d1
  have dp:=zero_lt_one.trans_le d1
  let V:=A^2*R*(d-1)
  have v0:0≤V:=by dsimp only [V];positivity [sub_nonneg.mpr d1]
  have term (y:ℝ) (yp:0<y):
      ‖hurwitzAspectAxis R E y s w z-hurwitzAspectAxis R (E*d) y s w z‖≤
        V*hurwitzCompactAreaEnvelope (R/2*y):=by
    let I:=hurwitzAspectAxisInterval E y s
    let J:=hurwitzAspectAxisInterval (E*d) y s
    let T:=I ∩ Ioc E (E*d)
    let f:=hurwitzAspectAxisTest R y s w z
    have j (a:ℝ):a∈J ↔ a∈I ∧ E*d<a:=by
      cases s
      · change E*d<a ↔ E<a ∧ E*d<a
        exact ⟨fun h=>⟨ed.trans_lt h,h⟩,And.right⟩
      · change E*d<a ∧ a≤y/2 ↔ (E<a ∧ a≤y/2) ∧ E*d<a
        exact ⟨fun h=>⟨⟨ed.trans_lt h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
    have un:I=T ∪ J:=by
      ext a
      constructor
      · intro h
        have a1: E<a:=(hurwitz_aspect_axis_pos ep.le yp.le h).1
        rcases le_or_gt a (E*d) with le|gt
        · exact Or.inl ⟨h,a1,le⟩
        · exact Or.inr ((j a).mpr ⟨h,gt⟩)
      · rintro (h|h)
        · exact h.1
        · exact ((j a).mp h).1
    have dis:Disjoint T J:=disjoint_left.mpr fun a ha hb=>not_lt.mpr ha.2.2 ((j a).mp hb).2
    have fi:IntegrableOn f I:=hurwitz_aspect_axis_integrable rp ep.le yp s w z
    have e:hurwitzAspectAxis R E y s w z-hurwitzAspectAxis R (E*d) y s w z=∫a in T,f a:=by
      change (∫a in I,f a)-(∫a in J,f a)=_
      rw [un] at fi ⊢
      rw [setIntegral_union dis (hurwitz_aspect_axis_meas ..) (fi.mono_set subset_union_left)
        (fi.mono_set subset_union_right),add_sub_cancel_right]
    have each (a:ℝ) (ha:a∈T):‖f a‖≤A^2*(R/E)*hurwitzCompactAreaEnvelope (R/2*y):=by
      obtain ⟨ea,ab⟩:=hurwitz_aspect_axis_pos ep.le yp.le ha.1
      have ap:=ep.trans ea
      have bp:=ap.trans_le ab
      have v:y/2≤hurwitzAspectPartner y s a:=by
        cases s <;> simp only [hurwitzAspectPartner,Bool.false_eq_true,ite_false,ite_true] at ab ⊢ <;> linarith
      have cap₁:hurwitzCompactAreaEnvelope (a/R)≤R/E:=by
        apply (hurwitz_aspect_envelope_anti (div_pos ep rp) (div_le_div_of_nonneg_right ea.le rp.le)).trans
        simpa only [inv_div] using hurwitz_aspect_envelope_inv (div_pos ep rp)
      have cap₂:hurwitzCompactAreaEnvelope (hurwitzAspectPartner y s a*R)≤hurwitzCompactAreaEnvelope (R/2*y):=
        hurwitz_aspect_envelope_anti (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right v rp.le])
      have l:=(H w (div_pos ap rp)).trans (mul_le_mul_of_nonneg_left cap₁ a0)
      have u:=(H z (mul_pos bp rp)).trans (mul_le_mul_of_nonneg_left cap₂ a0)
      dsimp only [f,hurwitzAspectAxisTest]
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul l u (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have sub:T⊆Ioc E (E*d):=inter_subset_right
    have fin:volume T<⊤:=lt_of_le_of_lt (measure_mono sub) measure_Ioc_lt_top
    have vol:volume.real T≤E*d-E:=(measureReal_mono sub measure_Ioc_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ed)])
    rw [e]
    apply (norm_setIntegral_le_of_norm_le_const fin each).trans
    apply (mul_le_mul_of_nonneg_left vol (mul_nonneg (by positivity) (hurwitz_compact_area_envelope_nonneg _))).trans_eq
    dsimp only [V];field_simp <;> ring
  let q:=R/2*r
  have qp:0<q:=by dsimp only [q];positivity
  obtain ⟨sm,bd⟩:=hurwitz_aspect_envelope_mesh qp
  have l:=(hurwitz_aspect_axis_summable rp ep.le rr s w z).of_norm
  have h:=(hurwitz_aspect_axis_summable rp (ep.trans_le ed).le rr s w z).of_norm
  rw [hurwitzAspectAxisSum,hurwitzAspectAxisSum,←l.tsum_sub h]
  have small (n:ℕ):‖hurwitzAspectAxis R E (r*((n:ℝ)+1)) s w z-
      hurwitzAspectAxis R (E*d) (r*((n:ℝ)+1)) s w z‖≤V*hurwitzCompactAreaEnvelope (q*((n:ℝ)+1)):=by
    dsimp only [q];rw [mul_assoc (R/2) r];exact term _ (by positivity)
  have ns:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) small (sm.mul_left V)
  apply (norm_tsum_le_tsum_norm ns).trans
  apply (ns.tsum_le_tsum small (sm.mul_left V)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left bd v0).trans_eq
  dsimp only [q,V];field_simp <;> ring

private theorem axis_estimate {r R E B:ℝ} (rr:0<r) (rp:0<R) (e0:0≤E) (b0:0≤B)
    (s:Bool) (F:ℝ→ℝ→ℂ)
    (bound:∀y:ℝ,0<y→∀a∈hurwitzAspectAxisInterval E y s,
      ‖F y a‖≤B*(hurwitzCompactAreaEnvelope (a/R)*hurwitzCompactAreaEnvelope (hurwitzAspectPartner y s a*R))):
    ‖∑'n:ℕ,∫a in hurwitzAspectAxisInterval E (r*((n:ℝ)+1)) s,F (r*((n:ℝ)+1)) a‖≤
      2*B*hurwitzAspectEnvelopeMass^2/r:=by
  have m0:=hurwitz_aspect_mass_nonneg
  let q:=R/2*r
  have qp:0<q:=by dsimp only [q];positivity
  obtain ⟨sm,bd⟩:=hurwitz_aspect_envelope_mesh qp
  let H:=hurwitzCompactAreaEnvelope
  let V:=B*(R*hurwitzAspectEnvelopeMass)
  have v0:0≤V:=by dsimp only [V];positivity
  have term (n:ℕ):
      ‖∫a in hurwitzAspectAxisInterval E (r*((n:ℝ)+1)) s,F (r*((n:ℝ)+1)) a‖≤V*H (q*((n:ℝ)+1)):=by
    let y:=r*((n:ℝ)+1)
    have yp:0<y:=by dsimp only [y];positivity
    let W:=H (R/2*y)
    have w0:0≤W:=hurwitz_compact_area_envelope_nonneg _
    have p (a:ℝ) (ha:a∈hurwitzAspectAxisInterval E y s):‖F y a‖≤B*W*H (R⁻¹*a):=by
      apply (bound y yp a ha).trans
      obtain ⟨ea,ab⟩:=hurwitz_aspect_axis_pos e0 yp.le ha
      have ap:=e0.trans_lt ea
      have hy:y/2≤hurwitzAspectPartner y s a:=by
        cases s <;> simp only [hurwitzAspectPartner,Bool.false_eq_true,ite_false,ite_true] at ab ⊢ <;> linarith
      rw [div_eq_inv_mul,mul_assoc B W,mul_comm W]
      apply mul_le_mul_of_nonneg_left _ b0
      exact mul_le_mul_of_nonneg_left (hurwitz_aspect_envelope_anti (by positivity:0<R/2*y)
        (by nlinarith only [mul_le_mul_of_nonneg_right hy rp.le])) (hurwitz_compact_area_envelope_nonneg _)
    obtain ⟨fi,fe⟩:=hurwitz_aspect_scalar_mass (inv_pos.mpr rp)
    rw [inv_inv] at fe
    let I:=hurwitzAspectAxisInterval E y s
    have b:∀ᵐ a ∂volume.restrict I,‖F y a‖≤B*W*H (R⁻¹*a):=
      (ae_restrict_mem (hurwitz_aspect_axis_meas ..)).mono p
    apply (norm_integral_le_of_norm_le (fi.const_mul (B*W)).integrableOn b).trans
    rw [MeasureTheory.integral_const_mul]
    have u:=setIntegral_le_integral (s:=I) fi (.of_forall (fun x=>hurwitz_compact_area_envelope_nonneg _))
    rw [fe] at u
    apply (mul_le_mul_of_nonneg_left u (mul_nonneg b0 w0)).trans_eq
    dsimp only [V,W,y,q];rw [mul_assoc (R/2) r];ring
  have ns:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) term (sm.mul_left V)
  apply (norm_tsum_le_tsum_norm ns).trans
  apply (ns.tsum_le_tsum term (sm.mul_left V)).trans
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left bd v0).trans_eq
  dsimp only [q,V];field_simp <;> ring

private theorem axis_turn :
    ∃C:ℝ,0≤C ∧ ∀{R E r d:ℝ},0<R→0≤E→0<r→1≤d→d≤2→∀s w z:Bool,
    ‖hurwitzAspectAxisSum r (R*d) E s w z-hurwitzAspectAxisSum r R E s w z‖≤
      C*(d-1)^(1/3:ℝ)/r:=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  obtain ⟨B,b0,G⟩:=profile_turn
  refine ⟨10*A*B*hurwitzAspectEnvelopeMass^2,by positivity,?_⟩
  intro R E r d rp e0 rr d1 d2 s w z
  have dp:=zero_lt_one.trans_le d1
  have s0:=sub_nonneg.mpr d1
  let t:=(d-1)^(1/3:ℝ)
  have t0:0≤t:=by dsimp only [t];positivity
  let F:=fun y a=>hurwitzAspectAxisTest (R*d) y s w z a-hurwitzAspectAxisTest R y s w z a
  have sub (y:ℝ) (yp:0<y):hurwitzAspectAxis (R*d) E y s w z-hurwitzAspectAxis R E y s w z=
      ∫a in hurwitzAspectAxisInterval E y s,F y a:=
    (integral_sub (hurwitz_aspect_axis_integrable (mul_pos rp dp) e0 yp s w z)
      (hurwitz_aspect_axis_integrable rp e0 yp s w z)).symm
  have l:=(hurwitz_aspect_axis_summable (mul_pos rp dp) e0 rr s w z).of_norm
  have h:=(hurwitz_aspect_axis_summable rp e0 rr s w z).of_norm
  rw [hurwitzAspectAxisSum,hurwitzAspectAxisSum,←l.tsum_sub h,
    tsum_congr (fun n:ℕ=>sub (r*((n:ℝ)+1)) (by positivity))]
  refine (axis_estimate rr rp e0 (by positivity:0≤5*A*B*t) s F ?_).trans_eq (by dsimp only [t];ring)
  intro y yp a ha
  obtain ⟨ea,ab⟩:=hurwitz_aspect_axis_pos e0 yp.le ha
  have ap:=e0.trans_lt ea
  let x:=a/R
  let u:=hurwitzAspectPartner y s a*R
  have xp:0<x:=div_pos ap rp
  have up:0<u:=mul_pos (ap.trans_le ab) rp
  let P:=hurwitzNormalizedSignedProfile
  let V:=hurwitzCompactAreaEnvelope
  have x0:0≤V x:=hurwitz_compact_area_envelope_nonneg _
  have u0:0≤V u:=hurwitz_compact_area_envelope_nonneg _
  have dx:‖P w (x/d)-P w x‖≤B*t*(4*V x):=by
    have b:=G w (div_pos xp dp) d1
    rw [div_mul_cancel₀ x dp.ne',norm_sub_rev] at b
    exact b.trans (mul_le_mul_of_nonneg_left (envelope_doubling xp d1 d2) (by positivity))
  have du:‖P z (u*d)-P z u‖≤B*t*V u:=G z up d1
  have h₁:=H w xp
  have h₂:‖P z (u*d)‖≤A*V u:=(H z (mul_pos up dp)).trans
    (mul_le_mul_of_nonneg_left (hurwitz_aspect_envelope_anti up (le_mul_of_one_le_right up.le d1)) a0)
  have e:F y a=(P w (x/d)-P w x)*conj (P z (u*d))+P w x*conj (P z (u*d)-P z u):=by
    dsimp only [F,hurwitzAspectAxisTest,P,x,u]
    rw [show a/R/d=a/(R*d) by field_simp,mul_assoc (hurwitzAspectPartner y s a) R d,map_sub]
    ring
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  apply (add_le_add (mul_le_mul dx h₂ (norm_nonneg _) (by positivity))
    (mul_le_mul h₁ du (norm_nonneg _) (mul_nonneg a0 x0))).trans_eq
  dsimp only [x,u,V];ring

private theorem axis_size :
    ∃C:ℝ,0≤C ∧ ∀{R E r:ℝ},0<R→0≤E→0<r→∀s w z:Bool,
    ‖hurwitzAspectAxisSum r R E s w z‖≤C/r:=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  refine ⟨2*A^2*hurwitzAspectEnvelopeMass^2,by positivity,?_⟩
  intro R E r rp e0 rr s w z
  apply axis_estimate rr rp e0 (sq_nonneg A) s (fun y=>hurwitzAspectAxisTest R y s w z)
  intro y yp a ha
  obtain ⟨ea,ab⟩:=hurwitz_aspect_axis_pos e0 yp.le ha
  have ap:=e0.trans_lt ea
  rw [hurwitzAspectAxisTest,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (H w (div_pos ap rp)) (H z (mul_pos (ap.trans_le ab) rp))
    (norm_nonneg _) (mul_nonneg a0 (hurwitz_compact_area_envelope_nonneg _))).trans_eq (by ring)

private theorem tail_size :
    ∃C:ℝ,0≤C ∧ ∀{x:ℝ},0≤x→∀w:Bool,‖hurwitzAspectProfileTail w x‖≤C:=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  refine ⟨A*hurwitzAspectEnvelopeMass,mul_nonneg a0 hurwitz_aspect_mass_nonneg,?_⟩
  intro x x0 w
  apply (norm_integral_le_of_norm_le ((hurwitz_compact_area_envelope_integrable.const_mul A).integrableOn)
    ((ae_restrict_mem (μ:=volume) (s:=Ioi x) measurableSet_Ioi).mono (fun u hu=>H w (x0.trans_lt hu)))).trans
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hurwitz_compact_area_envelope_integrable
    (.of_forall hurwitz_compact_area_envelope_nonneg)) a0

private theorem tail_turn :
    ∃C:ℝ,0≤C ∧ ∀{x d:ℝ},0<x→1≤d→d≤2→∀w:Bool,
    ‖hurwitzAspectProfileTail w (x*d^2)-hurwitzAspectProfileTail w x‖≤C*(d-1):=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  refine ⟨3*A,by positivity,?_⟩
  intro x d xp d1 d2 w
  have ed:x≤x*d^2:=le_mul_of_one_le_right xp.le (one_le_pow₀ d1)
  have fi:IntegrableOn (hurwitzNormalizedSignedProfile w) (Ioi x):=
    (hurwitz_signed_profile_positive_L1 w).mono_set (Ioi_subset_Ioi xp.le)
  have l:IntegrableOn (hurwitzNormalizedSignedProfile w) (Ioc x (x*d^2)):=fi.mono_set (fun _ h=>h.1)
  have h:=fi.mono_set (Ioi_subset_Ioi ed)
  rw [norm_sub_rev,hurwitzAspectProfileTail,hurwitzAspectProfileTail,←Ioc_union_Ioi_eq_Ioi ed,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi l h,add_sub_cancel_right]
  have b (u:ℝ) (hu:u∈Ioc x (x*d^2)):‖hurwitzNormalizedSignedProfile w u‖≤A*x⁻¹:=
    (H w (xp.trans hu.1)).trans (mul_le_mul_of_nonneg_left
      ((hurwitz_aspect_envelope_anti xp hu.1.le).trans (hurwitz_aspect_envelope_inv xp)) a0)
  apply (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top b).trans
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ed)]
  have B:d^2-1≤3*(d-1):=by nlinarith
  apply le_trans _ (show A*(3*(d-1))≤3*A*(d-1) from le_of_eq (by ring))
  exact le_trans (by apply le_of_eq;field_simp <;> ring) (mul_le_mul_of_nonneg_left B a0)

theorem hurwitz_aspect_directed_size :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0≤E→∀{r:ℕ},0<r→∀s w z:Bool,
    ‖hurwitzAspectDirectedProgression r R E s w z‖≤C/(r:ℝ):=by
  obtain ⟨A,a0,H⟩:=axis_size
  obtain ⟨B,b0,G⟩:=tail_size
  refine ⟨2*A+B^2,by positivity,?_⟩
  intro R E rp e0 r hr s w z
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  rw [hurwitz_aspect_axis_expansion rp e0 hr]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) (le_refl _)).trans
  rw [Complex.norm_conj,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  apply (add_le_add (add_le_add (H rp e0 rr s w z) (H (inv_pos.mpr rp) e0 rr s z w))
    (div_le_div_of_nonneg_right (mul_le_mul (G (div_nonneg e0 rp.le) w)
      (G (mul_nonneg e0 rp.le) z) (norm_nonneg _) b0) rr.le)).trans_eq
  ring

private theorem turn_pair :
    ∃C:ℝ,0≤C ∧ ∀{R E r d:ℝ},0<R→0<E→0<r→1≤d→d≤2→∀s w z:Bool,
    ‖hurwitzAspectAxisSum r (R*d) (E*d) s w z-hurwitzAspectAxisSum r R E s w z‖≤
      C*(d-1)^(1/3:ℝ)/r ∧
    ‖hurwitzAspectAxisSum r (R/d) (E*d) s w z-hurwitzAspectAxisSum r R E s w z‖≤
      C*(d-1)^(1/3:ℝ)/r:=by
  obtain ⟨A,a0,H⟩:=axis_turn
  obtain ⟨B,b0,G⟩:=axis_cut_shift
  refine ⟨A+B,by positivity,?_⟩
  intro R E r d rp ep rr d1 d2 s w z
  have dp:=zero_lt_one.trans_le d1
  have ed:=mul_pos ep dp
  let t:=(d-1)^(1/3:ℝ)
  have st:d-1≤t:=by
    rcases eq_or_lt_of_le (sub_nonneg.mpr d1) with h|h
    · exact h.ge.trans (Real.rpow_nonneg h.le _)
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge h (by linarith:d-1≤1) (by norm_num:(1/3:ℝ)≤1)
  have cut:‖hurwitzAspectAxisSum r R (E*d) s w z-hurwitzAspectAxisSum r R E s w z‖≤B*t/r:=by
    rw [norm_sub_rev]
    exact (G rp ep rr d1 s w z).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left st b0) rr.le)
  have h {v:ℝ} (bound:‖hurwitzAspectAxisSum r v (E*d) s w z-hurwitzAspectAxisSum r R (E*d) s w z‖≤A*t/r):
      ‖hurwitzAspectAxisSum r v (E*d) s w z-hurwitzAspectAxisSum r R E s w z‖≤(A+B)*t/r:=by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzAspectAxisSum r R (E*d) s w z) _).trans
      ((add_le_add bound cut).trans_eq (by ring))
  refine ⟨h (H rp ed.le rr d1 d2 s w z),h ?_⟩
  have eq:=H (div_pos rp dp) ed.le rr d1 d2 s w z
  rw [div_mul_cancel₀ _ dp.ne',norm_sub_rev] at eq
  exact eq

theorem hurwitz_aspect_directed_turn :
    ∃C:ℝ,0≤C ∧ ∀{R E d:ℝ},0<R→0<E→1≤d→d≤2→∀{r:ℕ},0<r→∀s w z:Bool,
    ‖hurwitzAspectDirectedProgression r (R*d) (E*d) s w z-hurwitzAspectDirectedProgression r R E s w z‖≤
      C*(d-1)^(1/3:ℝ)/(r:ℝ):=by
  obtain ⟨A,a0,H⟩:=turn_pair
  obtain ⟨B,b0,G⟩:=tail_size
  obtain ⟨L,l0,S⟩:=tail_turn
  refine ⟨2*A+B*L,by positivity,?_⟩
  intro R E d rp ep d1 d2 r hr s w z
  have dp:=zero_lt_one.trans_le d1
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let t:=(d-1)^(1/3:ℝ)
  have st:d-1≤t:=by
    rcases eq_or_lt_of_le (sub_nonneg.mpr d1) with h|h
    · exact h.ge.trans (Real.rpow_nonneg h.le _)
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge h (by linarith:d-1≤1) (by norm_num:(1/3:ℝ)≤1)
  have h₁:=(H rp ep rr d1 d2 s w z).1
  have h₂:=(H (inv_pos.mpr rp) ep rr d1 d2 s z w).2
  rw [hurwitz_aspect_axis_expansion (mul_pos rp dp) (mul_pos ep dp).le hr,
    hurwitz_aspect_axis_expansion rp ep.le hr,show (R*d)⁻¹=R⁻¹/d by rw [mul_inv,div_eq_mul_inv],
    show E*d/(R*d)=E/R by field_simp,show E*d*(R*d)=E*R*d^2 by ring]
  rw [show ∀a b c d e f:ℂ,a+b-c-(d+e-f)=(a-d)+(b-e)-(c-f) from fun _ _ _ _ _ _=>by ring,
    ←map_sub,←sub_div,←mul_sub,←map_sub]
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_add_le ..) (le_refl _)).trans
  rw [Complex.norm_conj,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  have v:=(S (mul_pos ep rp) d1 d2 z).trans (mul_le_mul_of_nonneg_left st l0)
  apply (add_le_add (add_le_add h₁ h₂)
    (div_le_div_of_nonneg_right (mul_le_mul (G (div_pos ep rp).le w) v (norm_nonneg _) b0) rr.le)).trans_eq
  dsimp only [t];ring

end YoungWu

open Real MeasureTheory Set
open scoped ComplexConjugate
namespace YoungWu
open private regular_weight from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular

noncomputable def hurwitzAspectDirectedIntegrand (r:ℕ) (q e:ℝ) (s w z:Bool) (x y:ℝ):ℂ:=
  x⁻¹ • (y⁻¹ • hurwitzAspectDirectedProgression r (q*y/x) (e*x*y) s w z)

theorem hurwitz_aspect_recip_half {r:ℕ} (hr:0<r):(r:ℝ)⁻¹≤(r:ℝ)^(-(1/2):ℝ):=by
  have r1:1≤(r:ℝ):=by exact_mod_cast hr
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)

theorem hurwitz_aspect_directed_regular :
    ∃C:ℝ,0≤C ∧ ∀{r:ℕ},0<r→∀{q e:ℝ},0<q→0<e→∀s w z:Bool,
    let A:=C*(r:ℝ)^(-(1/2):ℝ)
    let f:=hurwitzAspectDirectedIntegrand r q e s w z
    (∀y∈Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y)) ∧
    (∀x∈Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_directed_size
  obtain ⟨D,d0,G⟩:=hurwitz_aspect_directed_turn
  refine ⟨B+D,by positivity,?_⟩
  intro r hr q e qp ep s w z A f
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let J:=(r:ℝ)^(-(1/2):ℝ)
  have j0:0≤J:=by dsimp only [J];positivity
  let F:=fun (x y:ℝ)=>hurwitzAspectDirectedProgression r (q*y/x) (e*x*y) s w z
  have cap (x:ℝ) (hx:x∈Icc (1:ℝ) 2) (y:ℝ) (hy:y∈Icc (1:ℝ) 2):‖F x y‖≤B*J:=by
    have xp:=zero_lt_one.trans_le hx.1
    have yp:=zero_lt_one.trans_le hy.1
    apply (H (div_pos (mul_pos qp yp) xp) (mul_pos (mul_pos ep xp) yp).le hr s w z).trans
    rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (hurwitz_aspect_recip_half hr) b0
  have ordered {a b u v:ℝ} (ap:0<a) (bp:0<b) (hu:u∈Icc (1:ℝ) 2)
      (hv:v∈Icc (1:ℝ) 2) (uv:u≤v) (i j:Bool):
      ‖hurwitzAspectDirectedProgression r (a*v) (b*v) s i j-
        hurwitzAspectDirectedProgression r (a*u) (b*u) s i j‖≤D*J*|v-u|^(1/3:ℝ):=by
    have up:=zero_lt_one.trans_le hu.1
    have h1:1≤v/u:=(one_le_div up).mpr uv
    have h2:v/u≤2:=(div_le_iff₀ up).mpr (by linarith [hu.1,hv.2])
    have p:v/u-1≤|v-u|:=by
      rw [show v/u-1=(v-u)/u by field_simp,abs_of_nonneg (sub_nonneg.mpr uv)]
      exact div_le_self (sub_nonneg.mpr uv) hu.1
    have g:=G (mul_pos ap up) (mul_pos bp up) h1 h2 hr s i j
    rw [show a*u*(v/u)=a*v by field_simp,show b*u*(v/u)=b*v by field_simp] at g
    apply g.trans
    rw [div_eq_mul_inv,mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hurwitz_aspect_recip_half hr) d0)
      (Real.rpow_le_rpow (sub_nonneg.mpr h1) p (by norm_num)) (by positivity [sub_nonneg.mpr h1]) (by positivity)
  have osc {a b u v:ℝ} (ap:0<a) (bp:0<b) (hu:u∈Icc (1:ℝ) 2)
      (hv:v∈Icc (1:ℝ) 2) (i j:Bool):
      ‖hurwitzAspectDirectedProgression r (a*v) (b*v) s i j-
        hurwitzAspectDirectedProgression r (a*u) (b*u) s i j‖≤D*J*|v-u|^(1/3:ℝ):=by
    rcases le_total u v with h|h
    · exact ordered ap bp hu hv h i j
    · rw [norm_sub_rev,abs_sub_comm];exact ordered ap bp hv hu h i j
  have inv {y:ℝ} (hy:y∈Icc (1:ℝ) 2):|y⁻¹|≤1:=by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hy.1))]
    exact inv_le_one_of_one_le₀ hy.1
  have eq:A=B*J+D*J:=by dsimp only [A,J];ring
  rw [eq]
  constructor
  · intro y hy
    apply regular_weight (fun x=>F x y) (by positivity) (by positivity) (inv hy) (fun x hx=>cap x hx y hy)
    intro x hx u hu
    have yp:=zero_lt_one.trans_le hy.1
    have rep (v:ℝ) (hv:v∈Icc (1:ℝ) 2):
        F v y=conj (hurwitzAspectDirectedProgression r ((q*y)⁻¹*v) (e*y*v) s z w):=by
      have vp:=zero_lt_one.trans_le hv.1
      dsimp only [F]
      rw [←hurwitz_aspect_directed_swap (div_pos (mul_pos qp yp) vp)
        (mul_pos (mul_pos ep vp) yp).le hr,inv_div,div_eq_inv_mul v (q*y),mul_right_comm e v y]
    rw [rep x hx,rep u hu,←map_sub,Complex.norm_conj]
    exact osc (inv_pos.mpr (mul_pos qp yp)) (mul_pos ep yp) hu hx z w
  · intro x hx
    have swap:f x=(fun y:ℝ=>y⁻¹ • (x⁻¹ • F x y)):=by funext y;exact smul_comm _ _ _
    rw [swap]
    apply regular_weight _ (by positivity) (by positivity) (inv hx) (cap x hx)
    intro y hy v hv
    have xp:=zero_lt_one.trans_le hx.1
    dsimp only [F]
    rw [←div_mul_eq_mul_div,←div_mul_eq_mul_div]
    exact osc (div_pos qp xp) (mul_pos ep xp) hv hy w z

end YoungWu

end

section

open Real Finset MeasureTheory Filter
open scoped Topology
namespace YoungWu
open private masked_divisors weighted_common from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction





noncomputable def hurwitzAspectDirectedTerm (p:ℕ) (w z:Bool) (N k l d e g c:ℕ):ℂ:=
  if d*e*g≤N ∧ d*g*c∣k ∧ e*g*c∣l then
    (((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
      hurwitzAspectDirectedProgression (d*e*g) ((l:ℝ)/k) ((k:ℝ)*l/p) (w.xor z) w z))*hurwitzAspectMu c
  else 0

theorem hurwitz_aspect_directed_sieve {p N k l:ℕ} (kp:0<k) (lp:0<l) (kn:k*l≤N) (pp:0<p) (w z:Bool):
    hurwitzAspectDirectedPair p k l w z=
      ∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectDirectedTerm p w z N k l d e g c:=by
  let F:=fun (d e g:ℕ)=>(((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
    hurwitzAspectDirectedProgression (d*e*g) ((l:ℝ)/k) ((k:ℝ)*l/p) (w.xor z) w z))
  rw [hurwitz_aspect_directed_progressions pp kp lp,mul_sum,
    ←masked_divisors kp ((Nat.le_mul_of_pos_right k lp).trans kn),
    ←masked_divisors lp ((Nat.le_mul_of_pos_left l kp).trans kn),sum_filter]
  apply sum_congr rfl;intro d _
  rw [mul_sum,sum_filter]
  have eq (e:ℕ):(∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectDirectedTerm p w z N k l d e g c)=
      if d∣k ∧ e∣l then F d e ((k/d).gcd (l/e)) else 0:=weighted_common kp lp kn d e (F d e)
  simp_rw [eq]
  by_cases h:d∣k
  · simp only [h,true_and,ite_true];rfl
  · simp only [h,false_and,ite_false,sum_const_zero]

private theorem directed_weighted_term {p K L d e g c k l:ℕ} (kp:0<K) (lp:0<L)
    (dp:0<d) (ep:0<e) (gp:0<g) (cp:0<c) (k0:0<k) (l0:0<l) (pp:0<p) (w z:Bool):
    (((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
      hurwitzAspectDirectedProgression (d*e*g) ((l:ℝ)/k) ((k:ℝ)*l/p) (w.xor z) w z))*hurwitzAspectMu c=
    hurwitzAspectCoeff d e g c*
      ((((d*g*c:ℕ):ℝ)/K) • ((((e*g*c:ℕ):ℝ)/L) •
      hurwitzAspectDirectedIntegrand (d*e*g) ((L:ℝ)/K) ((K:ℝ)*L/p) (w.xor z) w z ((k:ℝ)/K) ((l:ℝ)/L))):=by
  have eq:(L:ℝ)/K*((l:ℝ)/L)/((k:ℝ)/K)=(l:ℝ)/k:=by field_simp
  have he:(K:ℝ)*L/p*((k:ℝ)/K)*((l:ℝ)/L)=(k:ℝ)*l/p:=by field_simp
  simp only [hurwitzAspectDirectedIntegrand,eq,he,hurwitzAspectCoeff,Complex.real_smul]
  push_cast
  have nz (n:ℕ) (np:0<n):(n:ℂ)≠0:=Nat.cast_ne_zero.mpr np.ne'
  field_simp [nz d dp,nz e ep,nz g gp,nz c cp,nz K kp,nz L lp,nz k k0,nz l l0]

noncomputable def hurwitzAspectDirectedBox (p K U L V:ℕ) (w z:Bool):ℂ:=
  ∑k∈Ioc K U,∑l∈Ioc L V,hurwitzAspectDirectedPair p k l w z

noncomputable def hurwitzAspectDirectedSample (p K U L V d e g c:ℕ) (w z:Bool):ℂ:=
  let f:=hurwitzAspectDirectedIntegrand (d*e*g) ((L:ℝ)/K) ((K:ℝ)*L/p) (w.xor z) w z
  hurwitzAspectGridTo K U (d*g*c) (fun x=>hurwitzAspectGridTo L V (e*g*c) (f x))

noncomputable def hurwitzAspectDirectedCell (q e X Y:ℝ) (s w z:Bool) (r:ℕ):ℂ:=
  ∫x in (1:ℝ)..X,∫y in (1:ℝ)..Y,hurwitzAspectDirectedIntegrand r q e s w z x y

private theorem directed_layer_sum {p K U L V d e g c:ℕ} (kp:0<K) (lp:0<L)
    (dp:0<d) (ep:0<e) (gp:0<g) (cp:0<c) (N:ℕ) (pp:0<p) (w z:Bool):
    (∑k∈Ioc K U,∑l∈Ioc L V,hurwitzAspectDirectedTerm p w z N k l d e g c)=
      if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectDirectedSample p K U L V d e g c w z else 0:=by
  by_cases h:d*e*g≤N
  · rw [ite_eq_left h]
    simp only [hurwitzAspectDirectedSample,hurwitzAspectGridTo,sum_filter,smul_sum,mul_sum]
    apply sum_congr rfl;intro k hk
    by_cases m:d*g*c∣k
    · rw [ite_eq_left m,smul_sum,mul_sum]
      apply sum_congr rfl;intro l hl
      by_cases n:e*g*c∣l
      · rw [hurwitzAspectDirectedTerm,ite_eq_left ⟨h,m,n⟩,ite_eq_left n]
        exact directed_weighted_term kp lp dp ep gp cp (kp.trans (mem_Ioc.mp hk).1) (lp.trans (mem_Ioc.mp hl).1) pp w z
      · simp only [hurwitzAspectDirectedTerm,n,and_false,ite_false,smul_zero,mul_zero]
    · simp only [hurwitzAspectDirectedTerm,m,false_and,and_false,ite_false,smul_zero,mul_zero,sum_const_zero]
  · simp only [hurwitzAspectDirectedTerm,h,false_and,ite_false,sum_const_zero]

theorem hurwitz_aspect_directed_box {p K U L V N:ℕ} (kp:0<K) (lp:0<L) (hn:U*V≤N) (pp:0<p) (w z:Bool):
    hurwitzAspectDirectedBox p K U L V w z=
      ∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,
        if d*e*g≤N then hurwitzAspectCoeff d e g c*hurwitzAspectDirectedSample p K U L V d e g c w z else 0:=by
  trans ∑k∈Ioc K U,∑l∈Ioc L V,∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectDirectedTerm p w z N k l d e g c
  · apply sum_congr rfl;intro k hk;apply sum_congr rfl;intro l hl
    obtain ⟨a,b⟩:=mem_Ioc.mp hk;obtain ⟨x,y⟩:=mem_Ioc.mp hl
    exact hurwitz_aspect_directed_sieve (kp.trans a) (lp.trans x) ((Nat.mul_le_mul b y).trans hn) pp w z
  · rw [swap]
    apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro e he
    apply sum_congr rfl;intro g hg;apply sum_congr rfl;intro c hc
    exact directed_layer_sum kp lp (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1 (mem_Ioc.mp hg).1 (mem_Ioc.mp hc).1 N pp w z

theorem hurwitz_aspect_directed_sample :
    ∃C:ℝ,0≤C ∧ ∀{p K U L V d e g c:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→0<d→0<e→0<g→0<c→0<p→∀w z:Bool,
    let r:=d*e*g
    let q:=(L:ℝ)/K
    ‖hurwitzAspectDirectedSample p K U L V d e g c w z-hurwitzAspectDirectedCell q ((K:ℝ)*L/p) ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z r‖≤
      C*(r:ℝ)^(-(1/2):ℝ)*
      (((((d*g*c:ℕ):ℝ)/K)^(1/3:ℝ))+(((e*g*c:ℕ):ℝ)/L)^(1/3:ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_directed_regular
  refine ⟨12*C,by positivity,?_⟩
  intro p K U L V d e g c kp lp ku u2 lv v2 dp ep gp cp pp w z r q
  have rp:0<r:=Nat.mul_pos (Nat.mul_pos dp ep) gp
  have qp:0<q:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  have a0:0≤C*(r:ℝ)^(-(1/2):ℝ):=mul_nonneg c0 (by positivity)
  obtain ⟨left,right⟩:=H rp qp (by positivity:0<(K:ℝ)*L/p) (w.xor z) w z
  exact (hurwitz_aspect_partial_grid_rectangle kp lp (Nat.mul_pos (Nat.mul_pos dp gp) cp)
    (Nat.mul_pos (Nat.mul_pos ep gp) cp) ku u2 lv v2 a0 _ left right).trans_eq (by ring)

theorem hurwitz_aspect_directed_uniform :
    ∃C:ℝ,0≤C ∧ ∀{p K U L V N:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→U*V≤N→0<p→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectDirectedBox p K U L V w z-hurwitzAspectMeanPrefix N (hurwitzAspectDirectedCell q ((K:ℝ)*L/p) ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z)‖≤
      C*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,M⟩:=hurwitz_aspect_directed_sample
  let X:=(∑'d:ℕ,hurwitzAspectPrice d)^4
  have x0:0≤X:=by dsimp only [X];positivity
  refine ⟨C*X,mul_nonneg c0 x0,?_⟩
  intro p K U L V N kp lp ku u2 lv v2 hn pp w z q
  let A:=C
  have a0:0≤A:=c0
  let B:=A*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))
  have b0:0≤B:=by dsimp only [B];positivity
  rw [hurwitz_aspect_directed_box kp lp hn pp,←hurwitz_aspect_gain_collapse,
    show C*X*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))=B*X by dsimp only [B,A];ring]
  apply weighted_total _ _ _ b0
  intro d e g c dp ep gp cp
  by_cases h:d*e*g≤N
  · simp only [ite_eq_left h,←mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left (M kp lp ku u2 lv v2 dp ep gp cp pp w z) (norm_nonneg _)).trans
    exact hurwitz_aspect_gain_price kp lp dp ep gp cp a0
  · rw [ite_eq_right h,ite_eq_right h,sub_self,norm_zero]
    exact mul_nonneg b0 (mul_nonneg (mul_nonneg (mul_nonneg (hurwitz_aspect_price_nonneg d)
      (hurwitz_aspect_price_nonneg e)) (hurwitz_aspect_price_nonneg g)) (hurwitz_aspect_price_nonneg c))

noncomputable def hurwitzAspectDirectedMean (R E:ℝ) (s w z:Bool):ℂ:=
  ((6/π^2:ℝ):ℂ)*(∑'r:ℕ,hurwitzAspectMu r/(r:ℂ)*hurwitzAspectDirectedProgression r R E s w z)

noncomputable def hurwitzAspectMeanMass:ℝ:=
  (∑'c:ℕ,(1:ℝ)/(c:ℝ)^2)*(∑'r:ℕ,(r:ℝ)^(-(3/2):ℝ))

theorem hurwitz_aspect_mean_mass_nonneg:0≤hurwitzAspectMeanMass:=
  mul_nonneg (tsum_nonneg (fun _=>by positivity)) (tsum_nonneg (fun _=>by positivity))

theorem hurwitz_aspect_mean_limit_bound {B:ℝ} (b0:0≤B) {f:ℕ→ℂ} {m:ℂ}
    (h:∀{r:ℕ},0<r→‖f r‖≤B*(r:ℝ)^(-(1/2):ℝ))
    (lim:Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N f) atTop (𝓝 m)):
    ‖m‖≤hurwitzAspectMeanMass*B:=by
  apply le_of_tendsto lim.norm
  exact Eventually.of_forall (fun N=>(mean_cap b0 h N).trans_eq (by dsimp only [hurwitzAspectMeanMass];ring))

theorem hurwitz_aspect_directed_pointwise {R E:ℝ} (rp:0<R) (e0:0≤E) (s w z:Bool):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>hurwitzAspectDirectedProgression r R E s w z))
      atTop (𝓝 (hurwitzAspectDirectedMean R E s w z)):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_size
  let f:=fun r:ℕ=>hurwitzAspectMu r/(r:ℂ)*hurwitzAspectDirectedProgression r R E s w z
  have f0:f 0=0:=by simp [f]
  have t:=Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ))
  have fs:Summable f:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (t.mul_left A)
    intro r
    by_cases h:r=0
    · simp [h,f0]
    have hr:=Nat.pos_of_ne_zero h
    have rr:=Nat.cast_pos (α:=ℝ).mpr hr
    dsimp only [f]
    rw [norm_mul,norm_div,Complex.norm_natCast]
    apply (mul_le_mul (div_le_div_of_nonneg_right (hurwitz_aspect_mu_bound r) rr.le)
      (H rp e0 hr s w z) (norm_nonneg _) (by positivity)).trans_eq
    ring
  apply (hurwitz_aspect_gain_densities.mul (fs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).congr
  intro N
  have e:range (N+1)=insert 0 (Ioc 0 N):=by ext;simp
  dsimp only [Function.comp_def]
  rw [e,sum_insert (by simp),f0,zero_add]
  rfl

theorem hurwitz_aspect_directed_mean_zero {R:ℝ} (rp:0<R) (s w z:Bool):
    hurwitzAspectDirectedMean R 0 s w z=((6/π^2:ℝ):ℂ)*hurwitzSignedAspectDensity s w z R:=by
  apply tendsto_nhds_unique (hurwitz_aspect_directed_pointwise rp (le_refl 0) s w z)
  apply (hurwitz_aspect_gain_pointwise rp s w z).congr
  intro N
  rw [hurwitzAspectMeanPrefix,hurwitzAspectMeanPrefix]
  apply congrArg ((∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2)*·)
  apply sum_congr rfl;intro r hr
  rw [hurwitz_aspect_directed_zero (mem_Ioc.mp hr).1]

theorem hurwitz_aspect_directed_mean_size :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0≤E→∀s w z:Bool,‖hurwitzAspectDirectedMean R E s w z‖≤C:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_size
  refine ⟨hurwitzAspectMeanMass*A,mul_nonneg hurwitz_aspect_mean_mass_nonneg a0,?_⟩
  intro R E rp e0 s w z
  refine hurwitz_aspect_mean_limit_bound a0 ?_ (hurwitz_aspect_directed_pointwise rp e0 s w z)
  intro r hr
  apply (H rp e0 hr s w z).trans
  rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (hurwitz_aspect_recip_half hr) a0

theorem hurwitz_aspect_directed_mean_loss :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0≤E→∀s w z:Bool,
    ‖hurwitzAspectDirectedMean R E s w z-hurwitzAspectDirectedMean R 0 s w z‖≤
      C*min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ)):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_removal
  refine ⟨hurwitzAspectMeanMass*A,mul_nonneg hurwitz_aspect_mean_mass_nonneg a0,?_⟩
  intro R E rp e0 s w z
  let f:=fun r=>hurwitzAspectDirectedProgression r R E s w z-hurwitzCenteredChordProgression r R s w z
  let t:=min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ))
  have t0:0≤t:=by dsimp only [t];positivity
  rw [hurwitz_aspect_directed_mean_zero rp,mul_assoc hurwitzAspectMeanMass]
  apply hurwitz_aspect_mean_limit_bound (f:=f) (mul_nonneg a0 t0)
  · intro r hr
    dsimp only [f];rw [norm_sub_rev,mul_right_comm A t]
    exact H rp e0 hr s w z
  · apply ((hurwitz_aspect_directed_pointwise rp e0 s w z).sub (hurwitz_aspect_gain_pointwise rp s w z)).congr
    intro N
    simp only [f,hurwitzAspectMeanPrefix,mul_sub,sum_sub_distrib]

noncomputable def hurwitzAspectDirectedMain (q e X Y:ℝ) (s w z:Bool):ℂ:=
  ∫x in (1:ℝ)..X,∫y in (1:ℝ)..Y,x⁻¹ • (y⁻¹ • hurwitzAspectDirectedMean (q*y/x) (e*x*y) s w z)

theorem hurwitz_aspect_directed_integrated {q e X Y:ℝ} (qp:0<q) (ep:0<e)
    (x1:1≤X) (x2:X≤2) (y1:1≤Y) (y2:Y≤2) (s w z:Bool):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (hurwitzAspectDirectedCell q e X Y s w z)) atTop
      (𝓝 (hurwitzAspectDirectedMain q e X Y s w z)):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_directed_regular
  let F:=fun r:ℕ=>hurwitzAspectDirectedIntegrand r q e s w z
  rw [hurwitzAspectDirectedMain]
  apply partial_unit_limit x1 x2 b0 (fun r x=>∫y in (1:ℝ)..Y,F r x y) (fun hr=>
    hurwitz_aspect_partial_regular (by positivity) y1 y2 _ (H hr qp ep s w z).1 (H hr qp ep s w z).2)
  intro x hx
  apply partial_unit_limit y1 y2 b0 (fun r=>F r x) (fun hr=>(H hr qp ep s w z).2 x hx)
  intro y hy
  have xp:=zero_lt_one.trans_le hx.1
  have yp:=zero_lt_one.trans_le hy.1
  have rp:=div_pos (mul_pos qp yp) xp
  have e0:=(mul_pos (mul_pos ep xp) yp).le
  apply (((hurwitz_aspect_directed_pointwise rp e0 s w z).const_smul y⁻¹).const_smul x⁻¹).congr
  intro N
  simp only [F,hurwitzAspectDirectedIntegrand,hurwitzAspectMeanPrefix,Complex.real_smul,mul_sum]
  apply sum_congr rfl;intro r _;ring

theorem hurwitz_aspect_directed_partial :
    ∃C:ℝ,0≤C ∧ ∀{p K U L V:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→0<p→∀w z:Bool,
    let q:=(L:ℝ)/K
    ‖hurwitzAspectDirectedBox p K U L V w z-
      hurwitzAspectDirectedMain q ((K:ℝ)*L/p) ((U:ℝ)/K) ((V:ℝ)/L) (w.xor z) w z‖≤
      C*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_directed_uniform
  refine ⟨C,c0,?_⟩
  intro p K U L V kp lp ku u2 lv v2 pp w z q
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have qp:0<q:=div_pos lr kr
  have ep:0<(K:ℝ)*L/p:=by positivity
  have X1:1≤(U:ℝ)/K:=(one_le_div kr).mpr (by exact_mod_cast ku)
  have X2:(U:ℝ)/K≤2:=(div_le_iff₀ kr).mpr (by exact_mod_cast u2)
  have Y1:1≤(V:ℝ)/L:=(one_le_div lr).mpr (by exact_mod_cast lv)
  have Y2:(V:ℝ)/L≤2:=(div_le_iff₀ lr).mpr (by exact_mod_cast v2)
  apply le_of_tendsto ((tendsto_const_nhds.sub (hurwitz_aspect_directed_integrated qp ep X1 X2 Y1 Y2 (w.xor z) w z)).norm)
  filter_upwards [eventually_ge_atTop (U*V)] with N hn
  exact H kp lp ku u2 lv v2 hn pp w z

end YoungWu

end
end

-- AspectGainLog
section
open Real Finset MeasureTheory
namespace YoungWu

private theorem partial_log_change {X:ℝ} (xp:0<X) (F:ℝ→ℂ):
    (∫x in (0:ℝ)..log X,F (Real.exp x))=∫u in (1:ℝ)..X,u⁻¹ • F u:=by
  have h:=intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a:=0) (b:=log X)
    (f:=Real.exp) (f':=Real.exp) (g:=fun u:ℝ=>u⁻¹ • F u)
    Real.continuous_exp.continuousOn (fun x _=>Real.hasDerivAt_exp x) (fun x _=>(Real.exp_pos x).le)
  simpa only [Function.comp_apply,smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul,Real.exp_zero,Real.exp_log xp] using h

private theorem partial_log_shift {K U:ℝ} (kp:0<K) (up:0<U) (g:ℝ→ℂ):
    (∫x in log K..log U,g x)=∫x in (0:ℝ)..log (U/K),g (x+log K):=by
  rw [intervalIntegral.integral_comp_add_right,zero_add,log_div up.ne' kp.ne',sub_add_cancel]

theorem hurwitz_aspect_log_box {K U L V:ℝ} (kp:0<K) (up:0<U) (lp:0<L) (vp:0<V) (w z:Bool):
    hurwitzAspectLogBox (log K) (log U) (log L) (log V) w z=
      hurwitzAspectPartialMain (L/K) (U/K) (V/L) (w.xor z) w z:=by
  let F:=hurwitzSignedAspectDensity (w.xor z) w z
  let q:=L/K
  rw [hurwitzAspectLogBox,hurwitzAspectPartialMain,partial_log_shift kp up]
  apply congrArg (fun z:ℂ=>((6/π^2:ℝ):ℂ)*z)
  calc
    _ = ∫x in (0:ℝ)..log (U/K),∫y in (0:ℝ)..log (V/L),F (q*Real.exp y/Real.exp x):=by
      apply intervalIntegral.integral_congr;intro x _
      dsimp only;rw [partial_log_shift lp vp]
      apply intervalIntegral.integral_congr;intro y _
      dsimp only [hurwitzForwardLogKernel,F,q]
      rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log kp,Real.exp_log lp]
      congr 1
      field_simp
    _ = ∫u in (1:ℝ)..(U/K),u⁻¹ • (∫y in (0:ℝ)..log (V/L),F (q*Real.exp y/u)):=
      partial_log_change (div_pos up kp) (fun u=>∫y in (0:ℝ)..log (V/L),F (q*Real.exp y/u))
    _ = _:=by
      apply intervalIntegral.integral_congr;intro u _
      exact congrArg (fun z:ℂ=>u⁻¹ • z) (partial_log_change (div_pos vp lp) (fun v=>F (q*v/u)))

private theorem log_primitive (u v:ℝ) (w z:Bool):Continuous (fun x=>∫y in u..v,hurwitzForwardLogKernel w z (y-x)):=by
  let f:=hurwitzForwardLogKernel w z
  have fi:Integrable f:=(hurwitz_forward_log_kernel w z).1
  let P:=fun t:ℝ=>∫z in (0:ℝ)..t,f z
  have h:Continuous P:=fi.continuous_primitive _
  have e:(fun x=>∫y in u..v,f (y-x))=fun x=>P (v-x)-P (u-x):=by
    funext x;rw [intervalIntegral.integral_comp_sub_right]
    exact (intervalIntegral.integral_interval_sub_left fi.intervalIntegrable fi.intervalIntegrable).symm
  change Continuous (fun x=>∫y in u..v,f (y-x))
  rw [e];exact (h.comp (continuous_const.sub continuous_id)).sub (h.comp (continuous_const.sub continuous_id))

theorem hurwitz_aspect_log_box_left (a b c u v:ℝ) (w z:Bool):
    hurwitzAspectLogBox a b u v w z+hurwitzAspectLogBox b c u v w z=hurwitzAspectLogBox a c u v w z:=by
  have h:=log_primitive u v w z
  simp only [hurwitzAspectLogBox,←mul_add]
  rw [intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable ..) (h.intervalIntegrable ..)]

theorem hurwitz_aspect_log_box_right (a b c u v:ℝ) (w z:Bool):
    hurwitzAspectLogBox u v a b w z+hurwitzAspectLogBox u v b c w z=hurwitzAspectLogBox u v a c w z:=by
  simp only [hurwitzAspectLogBox,←mul_add]
  rw [←intervalIntegral.integral_add ((log_primitive a b w z).intervalIntegrable ..)
    ((log_primitive b c w z).intervalIntegrable ..)]
  apply congrArg (fun z:ℂ=>((6/π^2:ℝ):ℂ)*z)
  apply intervalIntegral.integral_congr;intro x _
  have h:=(hurwitz_forward_log_kernel w z).1.comp_sub_right x
  exact intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable

noncomputable def hurwitzAspectDifference (K U L V:ℕ) (w z:Bool):ℂ:=
  hurwitzAspectPartialBox K U L V w z-hurwitzAspectLogBox (log K) (log U) (log L) (log V) w z

theorem hurwitz_aspect_diff_left {a b c:ℕ} (ab:a≤b) (bc:b≤c) (u v:ℕ) (w z:Bool):
    hurwitzAspectDifference a b u v w z+hurwitzAspectDifference b c u v w z=hurwitzAspectDifference a c u v w z:=by
  simp only [hurwitzAspectDifference,hurwitzAspectPartialBox]
  rw [sub_add_sub_comm,hurwitz_aspect_log_box_left,sum_Ioc_consecutive _ ab bc]

theorem hurwitz_aspect_diff_right {a b c:ℕ} (ab:a≤b) (bc:b≤c) (u v:ℕ) (w z:Bool):
    hurwitzAspectDifference u v a b w z+hurwitzAspectDifference u v b c w z=hurwitzAspectDifference u v a c w z:=by
  simp only [hurwitzAspectDifference,hurwitzAspectPartialBox]
  rw [sub_add_sub_comm,hurwitz_aspect_log_box_right,←sum_add_distrib]
  simp_rw [sum_Ioc_consecutive _ ab bc]

end YoungWu
end

-- AspectGainDyadic
section
open Real Finset
namespace YoungWu

theorem hurwitz_aspect_gain_separate {x y:ℝ} (xp:0<x) (yp:0<y):
    hurwitzAspectGain (y/x)*(x^(-(1/3):ℝ)+y^(-(1/3):ℝ))≤
      2*y^(-(1/4):ℝ)*x^(-(1/12):ℝ):=by
  rw [hurwitzAspectGain,log_div yp.ne' xp.ne',mul_add,mul_assoc,Real.rpow_def_of_pos xp,
    Real.rpow_def_of_pos yp,Real.rpow_def_of_pos yp,Real.rpow_def_of_pos xp,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,two_mul]
  apply add_le_add <;> rw [Real.exp_le_exp] <;>
    linarith only [le_abs_self (log y-log x),neg_le_abs (log y-log x)]

theorem hurwitz_aspect_gain_flip (x y:ℝ):hurwitzAspectGain (x/y)=hurwitzAspectGain (y/x):=by
  rw [hurwitzAspectGain,hurwitzAspectGain,←inv_div y x,Real.log_inv,abs_neg]

theorem hurwitz_aspect_gain_glue (W:ℕ→ℕ→ℂ)
    (add:∀{a b c:ℕ},a≤b→b≤c→W a b+W b c=W a c)
    {A α:ℝ} (a0:0≤A) (an:α<0)
    (cap:∀{K U:ℕ},0<K→K≤U→U≤2*K→‖W K U‖≤A*(K:ℝ)^α)
    {L V:ℕ} (lp:0<L) (lv:L≤V):
    ‖W L V‖≤A*(L:ℝ)^α*(1-(2:ℝ)^α)⁻¹:=by
  let r:ℝ:=(2:ℝ)^α
  have rp:0<r:=by dsimp only [r];positivity
  have rs:r<1:=by
    dsimp only [r];rw [Real.rpow_def_of_pos (by norm_num),Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) an
  have sp:0<1-r:=sub_pos.mpr rs
  have e:1+r*(1-r)⁻¹=(1-r)⁻¹:=by field_simp;ring
  have below:1≤(1-r)⁻¹:=by rw [←e];exact le_add_of_nonneg_right (by positivity)
  have aux (N:ℕ):∀{K:ℕ},0<K→K≤V→V≤2^N*K→‖W K V‖≤A*(K:ℝ)^α*(1-r)⁻¹:=by
    induction N with
    | zero=>
      intro K kp kv hv
      rw [pow_zero,one_mul] at hv
      apply (cap kp kv (by omega)).trans
      exact le_mul_of_one_le_right (by positivity) below
    | succ n ih=>
      intro K kp kv hv
      by_cases small:V≤2*K
      · exact (cap kp kv small).trans (le_mul_of_one_le_right (by positivity) below)
      have h:K≤2*K:=by omega
      have m:2*K≤V:=le_of_not_ge small
      rw [pow_succ,mul_assoc] at hv
      rw [←add h m]
      apply (norm_add_le ..).trans
      apply (add_le_add (cap kp h le_rfl) (ih (by omega) m hv)).trans_eq
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      change A*(K:ℝ)^α+A*(r*(K:ℝ)^α)*(1-r)⁻¹=_
      linear_combination (A*(K:ℝ)^α)*e
  exact aux V lp lv ((Nat.lt_two_pow_self (n:=V)).le.trans (Nat.le_mul_of_pos_right _ lp))

end YoungWu
end

-- AspectGainColumns
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzAspectSquare (T:ℕ) (w z:Bool):ℂ:=
  ∑k∈Ioc 0 T,∑l∈Ioc 0 T,hurwitzFixedPairConstant k l w z

noncomputable def hurwitzAspectColumn (n m:ℕ) (w z:Bool):ℂ:=
  ∑k∈Ioc 0 (2^m),∑l∈Ioc (2^n) (2*2^n),hurwitzFixedPairConstant k l w z

noncomputable def hurwitzAspectBandCell (d:ℕ) (w z:Bool):ℂ:=
  hurwitzOwnInfiniteMain ((2^d:ℕ):ℝ)⁻¹ (w.xor z) w z

theorem hurwitz_aspect_square_succ (n:ℕ) (w z:Bool):
    hurwitzAspectSquare (2^(n+1)) w z-hurwitzAspectSquare (2^n) w z=
      hurwitzAspectColumn n (n+1) w z+conj (hurwitzAspectColumn n n z w):=by
  let T:ℕ:=2^n
  let f:=fun k l=>hurwitzFixedPairConstant k l w z
  have tn:T≤2*T:=by omega
  have split (k:ℕ):(∑l∈Ioc 0 (2*T),f k l)=(∑l∈Ioc 0 T,f k l)+(∑l∈Ioc T (2*T),f k l):=
    (sum_Ioc_consecutive (f k) (Nat.zero_le _) tn).symm
  have flip:conj (hurwitzAspectColumn n n z w)=∑k∈Ioc T (2*T),∑l∈Ioc 0 T,f k l:=by
    rw [hurwitzAspectColumn,map_sum,sum_comm (s:=Ioc T (2*T))]
    apply sum_congr rfl;intro l hl
    rw [map_sum];apply sum_congr rfl;intro k hk
    exact hurwitz_fixed_pair_constant_swap (mem_Ioc.mp hl).1 ((Nat.two_pow_pos n).trans (mem_Ioc.mp hk).1) z w
  rw [flip,hurwitzAspectColumn,hurwitzAspectSquare,hurwitzAspectSquare,pow_succ',show 2^n=T from rfl]
  change (∑k∈Ioc 0 (2*T),∑l∈Ioc 0 (2*T),f k l)-_=_
  simp_rw [split]
  rw [sum_add_distrib,←sum_Ioc_consecutive (fun k=>∑l∈Ioc 0 T,f k l) (Nat.zero_le _) tn]
  dsimp only [f];abel

theorem hurwitz_aspect_column_expansion (n m:ℕ) (w z:Bool):
    hurwitzAspectColumn n m w z=
      (∑l∈Ioc (2^n) (2*2^n),hurwitzFixedPairConstant 1 l w z)+
        ∑i∈range m,hurwitzAspectBox (2^i) (2^n) w z:=by
  let f:=fun k=>∑l∈Ioc (2^n) (2*2^n),hurwitzFixedPairConstant k l w z
  induction m with
  | zero=>
    rw [hurwitzAspectColumn,pow_zero,show Ioc 0 1=({1}:Finset ℕ) by decide,sum_singleton,sum_range_zero,add_zero]
  | succ m ih=>
    have e:2^m≤2*2^m:=by omega
    rw [hurwitzAspectColumn,pow_succ',←sum_Ioc_consecutive f (Nat.zero_le _) e,sum_range_succ,←add_assoc,←ih]
    rfl

theorem hurwitz_aspect_band_columns (n:ℕ) (w z:Bool):
    hurwitzInfiniteBandMass n w z=
      (∑i∈range (n+1),hurwitzAspectBandCell (n-i) w z)+
      conj (∑i∈range n,hurwitzAspectBandCell (n-i) z w):=by
  have f (j:ℕ) (s t:Bool):∑i∈range j,hurwitzAspectBandCell (n-i) s t=
      ∑i∈range j,hurwitzAspectBandCell (n-(j-1-i)) s t:=(sum_range_reflect _ _).symm
  rw [hurwitzInfiniteBandMass,f,f n,map_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl;intro i hi
    rw [show n-(n+1-1-i)=i by have u:=mem_range.mp hi;omega]
    rfl
  · apply sum_congr rfl;intro i hi
    rw [show n-(n-1-i)=i+1 by have u:=mem_range.mp hi;omega]
    rfl

end YoungWu
end

-- AspectGainSquare
section
open Real Finset Filter
open scoped ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_aspect_gain_dyadic :
    ∃C:ℝ,0≤C ∧ ∀(i n:ℕ),i≤n→∀w z:Bool,
    ‖hurwitzAspectBox (2^i) (2^n) w z-hurwitzAspectBandCell (n-i) w z‖≤
      C*hurwitzAspectStep^n*hurwitzAspectLoss^i:=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_arithmetic
  refine ⟨2*C,by positivity,?_⟩
  intro i n hk w z
  have e:=H (Nat.two_pow_pos i) (Nat.two_pow_pos n) w z
  have ratio:((2^n:ℕ):ℝ)/(2^i:ℕ)=((2^ (n-i):ℕ):ℝ):=by
    push_cast;rw [div_eq_iff (by positivity:(2:ℝ)^i≠0),←pow_add,Nat.sub_add_cancel hk]
  rw [ratio] at e
  apply e.trans
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [hurwitz_aspect_gain_large (one_le_pow₀ (by norm_num)),hurwitz_aspect_step_power]
  have k:((2:ℝ)^n)^(-(1/3):ℝ)≤((2:ℝ)^i)^(-(1/3):ℝ):=
    Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) hk) (by norm_num)
  apply (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) k)
    (mul_nonneg c0 (pow_nonneg hurwitz_aspect_step_pos.le (n-i)))).trans_eq
  rw [hurwitz_aspect_loss_power,show hurwitzAspectStep^n=hurwitzAspectStep^(n-i)*hurwitzAspectStep^i by
    rw [←pow_add,Nat.sub_add_cancel hk]]
  ring

theorem hurwitz_aspect_gain_column_rate :
    ∃C:ℝ,0≤C ∧ ∀(n m:ℕ),m≤n+1→∀w z:Bool,
    ‖hurwitzAspectColumn n m w z-(∑i∈range m,hurwitzAspectBandCell (n-i) w z)‖≤
      C*hurwitzAspectStep^n:=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_dyadic
  obtain ⟨D,d0,J⟩:=hurwitz_aspect_gain_unit
  let v:=hurwitzAspectLoss
  have vp:0<v:=hurwitz_aspect_loss_pos
  have vs:v<1:=hurwitz_aspect_loss_small
  have G:=hasSum_geometric_of_lt_one vp.le vs
  refine ⟨D+C*(1-v)⁻¹,by positivity [sub_pos.mpr vs],?_⟩
  intro n m mn w z
  have unit:=(J (Nat.two_pow_pos n) w z).1
  rw [Nat.cast_pow,Nat.cast_ofNat,hurwitz_aspect_step_power] at unit
  rw [hurwitz_aspect_column_expansion,add_sub_assoc,←sum_sub_distrib]
  apply (norm_add_le ..).trans
  have main:‖∑i∈range m,(hurwitzAspectBox (2^i) (2^n) w z-hurwitzAspectBandCell (n-i) w z)‖≤
      (C*hurwitzAspectStep^n)*(1-v)⁻¹:=by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun i hi=>H i n (by have h:=mem_range.mp hi;omega) w z)).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((G.summable.sum_le_tsum (range m) (fun j _=>pow_nonneg vp.le j)).trans_eq G.tsum_eq)
      (mul_nonneg c0 (pow_nonneg hurwitz_aspect_step_pos.le _))
  exact (add_le_add unit main).trans_eq (by ring)

theorem hurwitz_aspect_band_rate :
    ∃C:ℝ,0≤C ∧ ∀n:ℕ,∀w z:Bool,
    ‖hurwitzInfiniteBandMass n w z-((2*log 2:ℝ):ℂ)*hurwitzTrueForwardSlope w z‖≤C*hurwitzAspectStep^n:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_continuous
  let q:=hurwitzAspectStep
  have qp:0<q:=hurwitz_aspect_step_pos
  have qs:q<1:=hurwitz_aspect_step_small
  have cell (n:ℕ) (w z:Bool):‖hurwitzAspectBandCell n w z‖≤A*q^n:=by
    apply (H (Nat.cast_pos.mpr (Nat.two_pow_pos n)) (w.xor z) w z).trans_eq
    rw [Nat.cast_pow,Nat.cast_ofNat,hurwitz_aspect_gain_large (one_le_pow₀ (by norm_num)),hurwitz_aspect_step_power]
  refine ⟨2*A*q*(1-q)⁻¹,by positivity [sub_pos.mpr qs],?_⟩
  intro n w z
  let f:=fun j:ℕ=>hurwitzInfiniteBandMass j w z
  have diff (j:ℕ):‖f (j+1)-f j‖≤(2*A*q)*q^j:=by
    have e:f (j+1)-f j=hurwitzAspectBandCell (j+1) w z+conj (hurwitzAspectBandCell (j+1) z w):=by
      dsimp only [f,hurwitzInfiniteBandMass,hurwitzAspectBandCell]
      rw [sum_range_succ (n:=j+1),sum_range_succ (n:=j) (f:=fun d=>conj (hurwitzOwnInfiniteMain ((2^(d+1):ℕ):ℝ)⁻¹ (z.xor w) z w))]
      abel
    rw [e]
    apply (norm_add_le ..).trans
    rw [Complex.norm_conj]
    exact (add_le_add (cell _ w z) (cell _ z w)).trans_eq (by rw [pow_succ];ring)
  obtain ⟨_,lim,rate⟩:=hurwitz_aspect_gain_telescope f (by positivity:0≤2*A*q) diff
  let a:ℝ:=2*log 2
  have ap:0<a:=mul_pos (by norm_num) (log_pos (by norm_num))
  have equality:=tendsto_nhds_unique (lim.const_mul (((1/a:ℝ):ℂ))) (hurwitz_infinite_bands_recover_forward w z)
  have eq:((a:ℝ):ℂ)*hurwitzTrueForwardSlope w z=hurwitzAspectSeries f:=by
    rw [←equality,Complex.ofReal_div,Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr ap.ne']
  rw [eq]
  exact rate n

noncomputable def hurwitzAspectRemainder (w z:Bool) (n:ℕ):ℂ:=
  hurwitzAspectSquare (2^n) w z-(n:ℂ)*(((2*log 2:ℝ):ℂ)*hurwitzTrueForwardSlope w z)

noncomputable def hurwitzAspectConstant (w z:Bool):ℂ:=
  hurwitzAspectSeries (hurwitzAspectRemainder w z)

theorem hurwitz_aspect_gain_square :
    ∃C:ℝ,0≤C ∧ ∀w z:Bool,
      Summable (fun n:ℕ=>‖hurwitzAspectRemainder w z (n+1)-hurwitzAspectRemainder w z n‖) ∧
      ∀n:ℕ,‖hurwitzAspectSquare (2^n) w z-((2*log ((2^n:ℕ):ℝ):ℝ):ℂ)*hurwitzTrueForwardSlope w z-
        hurwitzAspectConstant w z‖≤C*((2^n:ℕ):ℝ)^(-(1/4):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_column_rate
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_band_rate
  have q:=hurwitz_aspect_step_small
  refine ⟨(2*A+B)*(1-hurwitzAspectStep)⁻¹,by positivity [sub_pos.mpr q],?_⟩
  intro w z
  have diff (n:ℕ):‖hurwitzAspectRemainder w z (n+1)-hurwitzAspectRemainder w z n‖≤(2*A+B)*hurwitzAspectStep^n:=by
    have left:=H n (n+1) le_rfl w z
    have right:=H n n (Nat.le_succ _) z w
    have cmp:‖hurwitzAspectSquare (2^(n+1)) w z-hurwitzAspectSquare (2^n) w z-
        hurwitzInfiniteBandMass n w z‖≤2*A*hurwitzAspectStep^n:=by
      rw [hurwitz_aspect_square_succ,hurwitz_aspect_band_columns,add_sub_add_comm,←map_sub]
      apply (norm_add_le ..).trans
      rw [Complex.norm_conj]
      exact (add_le_add left right).trans_eq (by ring)
    have d:hurwitzAspectRemainder w z (n+1)-hurwitzAspectRemainder w z n=
        (hurwitzAspectSquare (2^(n+1)) w z-hurwitzAspectSquare (2^n) w z-hurwitzInfiniteBandMass n w z)+
        (hurwitzInfiniteBandMass n w z-((2*log 2:ℝ):ℂ)*hurwitzTrueForwardSlope w z):=by
      rw [hurwitzAspectRemainder,hurwitzAspectRemainder,Nat.cast_add,Nat.cast_one];ring
    rw [d]
    exact (norm_add_le ..).trans ((add_le_add cmp (J n w z)).trans_eq (by ring))
  obtain ⟨su,_,R⟩:=hurwitz_aspect_gain_telescope _ (by positivity:0≤2*A+B) diff
  refine ⟨su,?_⟩
  intro n
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,hurwitz_aspect_step_power]
  have e:((2*((n:ℝ)*log 2):ℝ):ℂ)*hurwitzTrueForwardSlope w z=
      (n:ℂ)*(((2*log 2:ℝ):ℂ)*hurwitzTrueForwardSlope w z):=by push_cast;ring
  rw [e];exact R n

end YoungWu
end

-- AspectGainRange
section
open Real Finset
namespace YoungWu

private theorem partial_diff :
    ∃C:ℝ,0≤C ∧ ∀{K U L V:ℕ},0<K→0<L→K≤U→U≤2*K→L≤V→V≤2*L→∀w z:Bool,
    ‖hurwitzAspectDifference K U L V w z‖≤C*(L:ℝ)^(-(1/4):ℝ)*(K:ℝ)^(-(1/12):ℝ) ∧
    ‖hurwitzAspectDifference L V K U w z‖≤C*(L:ℝ)^(-(1/4):ℝ)*(K:ℝ)^(-(1/12):ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_partial
  refine ⟨2*C,by positivity,?_⟩
  intro K U L V kp lp ku u2 lv v2 w z
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have ur:=Nat.cast_pos (α:=ℝ).mpr (kp.trans_le ku)
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have vr:=Nat.cast_pos (α:=ℝ).mpr (lp.trans_le lv)
  rw [hurwitzAspectDifference,hurwitzAspectDifference,hurwitz_aspect_log_box kr ur lr vr,
    hurwitz_aspect_log_box lr vr kr ur]
  have h:=mul_le_mul_of_nonneg_left (hurwitz_aspect_gain_separate kr lr) c0
  constructor
  · apply (H kp lp ku u2 lv v2 w z).trans
    rw [mul_assoc C]
    exact h.trans_eq (by ring)
  · apply (H lp kp lv v2 ku u2 w z).trans
    rw [hurwitz_aspect_gain_flip,add_comm ((L:ℝ)^(-(1/3):ℝ)),mul_assoc C]
    exact h.trans_eq (by ring)

private theorem from_unit (W:ℕ→ℕ→ℂ)
    (add:∀{a b c:ℕ},a≤b→b≤c→W a b+W b c=W a c)
    {B D:ℝ} (b0:0≤B) (d0:0≤D)
    (unit:‖W 0 1‖≤D)
    (cap:∀{K U:ℕ},0<K→K≤U→U≤2*K→‖W K U‖≤B*(K:ℝ)^(-(1/12):ℝ))
    {K U:ℕ} (ku:K≤U):
    ‖W K U‖≤D+B*(1-(2:ℝ)^(-(1/12):ℝ))⁻¹:=by
  have h:(2:ℝ)^(-(1/12):ℝ)<1:=by
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  have p:0<1-(2:ℝ)^(-(1/12):ℝ):=sub_pos.mpr h
  by_cases kp:0<K
  · apply (hurwitz_aspect_gain_glue (α:= -(1/12:ℝ)) W add b0 (by norm_num) cap kp ku).trans
    apply le_add_of_nonneg_of_le d0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right b0 (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast kp) (by norm_num))
  have eq:K=0:=by omega
  subst K
  by_cases up:0<U
  · have u1:1≤U:=up
    rw [←add (by decide:0≤(1:ℕ)) u1]
    apply (norm_add_le ..).trans
    apply add_le_add unit
    simpa using hurwitz_aspect_gain_glue (α:= -(1/12:ℝ)) W add b0 (by norm_num) cap (by decide:0<(1:ℕ)) u1
  have u0:U=0:=by omega
  subst U
  have e:W 0 0=0:=by
    exact add_left_cancel ((add (le_refl 0) (le_refl 0)).trans (add_zero _).symm)
  rw [e,norm_zero];positivity

private theorem partial_strips :
    ∃C:ℝ,0≤C ∧ ∀{K U L V:ℕ},K≤U→0<L→L≤V→V≤2*L→∀w z:Bool,
    ‖hurwitzAspectDifference K U L V w z‖≤C*(L:ℝ)^(-(1/4):ℝ) ∧
    ‖hurwitzAspectDifference L V K U w z‖≤C*(L:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨A,a0,H⟩:=partial_diff
  obtain ⟨D,d0,J⟩:=hurwitz_aspect_gain_unit_sum
  have h:(2:ℝ)^(-(1/12):ℝ)<1:=by
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨D+A*(1-(2:ℝ)^(-(1/12):ℝ))⁻¹,by positivity [sub_pos.mpr h],?_⟩
  intro K U L V ku lp lv v2 w z
  have a:0≤A*(L:ℝ)^(-(1/4):ℝ):=by positivity
  have d:0≤D*(L:ℝ)^(-(1/4):ℝ):=by positivity
  have left:‖hurwitzAspectDifference 0 1 L V w z‖≤D*(L:ℝ)^(-(1/4):ℝ):=by
    simp only [hurwitzAspectDifference,hurwitzAspectPartialBox,show Ioc 0 1=({1}:Finset ℕ) by decide,
      sum_singleton,hurwitzAspectLogBox,Nat.cast_zero,Nat.cast_one,log_zero,log_one,intervalIntegral.integral_same,mul_zero,sub_zero]
    exact (norm_sum_le ..).trans (J lp v2 w z).1
  have right:‖hurwitzAspectDifference L V 0 1 w z‖≤D*(L:ℝ)^(-(1/4):ℝ):=by
    simp only [hurwitzAspectDifference,hurwitzAspectPartialBox,show Ioc 0 1=({1}:Finset ℕ) by decide,
      sum_singleton,hurwitzAspectLogBox,Nat.cast_zero,Nat.cast_one,log_zero,log_one,intervalIntegral.integral_same,
      intervalIntegral.integral_zero,mul_zero,sub_zero]
    exact (norm_sum_le ..).trans (J lp v2 w z).2
  constructor
  · apply (from_unit (fun k u=>hurwitzAspectDifference k u L V w z)
      (fun ab bc=>hurwitz_aspect_diff_left ab bc L V w z) a d left
      (fun kp ku u2=>(H kp lp ku u2 lv v2 w z).1) ku).trans_eq
    ring
  · apply (from_unit (fun k u=>hurwitzAspectDifference L V k u w z)
      (fun ab bc=>hurwitz_aspect_diff_right ab bc L V w z) a d right
      (fun kp ku u2=>(H kp lp ku u2 lv v2 w z).2) ku).trans_eq
    ring

theorem hurwitz_aspect_gain_strips :
    ∃C:ℝ,0≤C ∧ ∀{K U L V:ℕ},K≤U→0<L→L≤V→∀w z:Bool,
    ‖hurwitzAspectDifference K U L V w z‖≤C*(L:ℝ)^(-(1/4):ℝ) ∧
    ‖hurwitzAspectDifference L V K U w z‖≤C*(L:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨A,a0,H⟩:=partial_strips
  have h:(2:ℝ)^(-(1/4):ℝ)<1:=by
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨A*(1-(2:ℝ)^(-(1/4):ℝ))⁻¹,by positivity [sub_pos.mpr h],?_⟩
  intro K U L V ku lp lv w z
  constructor
  · apply (hurwitz_aspect_gain_glue (α:= -(1/4:ℝ)) (fun l v=>hurwitzAspectDifference K U l v w z)
      (fun ab bc=>hurwitz_aspect_diff_right ab bc K U w z) a0 (by norm_num)
      (fun l0 lv v2=>(H ku l0 lv v2 w z).1) lp lv).trans_eq
    ring
  · apply (hurwitz_aspect_gain_glue (α:= -(1/4:ℝ)) (fun l v=>hurwitzAspectDifference l v K U w z)
      (fun ab bc=>hurwitz_aspect_diff_left ab bc K U w z) a0 (by norm_num)
      (fun l0 lv v2=>(H ku l0 lv v2 w z).2) lp lv).trans_eq
    ring

noncomputable def hurwitzAspectCorrection (w z:Bool):ℂ:=
  hurwitzAspectConstant w z-hurwitzForwardRealBoundary w z

theorem hurwitz_aspect_gain_log_integer :
    ∃C:ℝ,0≤C ∧ ∀{T:ℕ},0<T→∀w z:Bool,
    ‖hurwitzAspectLogBox 0 (log T) 0 (log T) w z-((2*log T:ℝ):ℂ)*hurwitzTrueForwardSlope w z-
      hurwitzForwardRealBoundary w z‖≤C*(T:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_log_square
  refine ⟨C,c0,?_⟩
  intro T tp w z
  apply (H w z (log_nonneg (by exact_mod_cast tp:1≤(T:ℝ)))).trans_eq
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr tp)]
  congr 2;ring

private theorem dyadic_correction :
    ∃C:ℝ,0≤C ∧ ∀n:ℕ,∀w z:Bool,
    ‖hurwitzAspectDifference 0 (2^n) 0 (2^n) w z-hurwitzAspectCorrection w z‖≤
      C*((2^n:ℕ):ℝ)^(-(1/4):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_square
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_gain_log_integer
  refine ⟨A+B,by positivity,?_⟩
  intro n w z
  have e:(hurwitzAspectDifference 0 (2^n) 0 (2^n) w z-hurwitzAspectCorrection w z)=
      (hurwitzAspectSquare (2^n) w z-((2*log ((2^n:ℕ):ℝ):ℝ):ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectConstant w z)-
      (hurwitzAspectLogBox 0 (log ((2^n:ℕ):ℝ)) 0 (log ((2^n:ℕ):ℝ)) w z-
        ((2*log ((2^n:ℕ):ℝ):ℝ):ℂ)*hurwitzTrueForwardSlope w z-hurwitzForwardRealBoundary w z):=by
    simp only [hurwitzAspectDifference,hurwitzAspectPartialBox,hurwitzAspectSquare,hurwitzAspectCorrection,Nat.cast_zero,log_zero]
    abel
  rw [e,add_mul]
  exact (norm_sub_le ..).trans (add_le_add ((H w z).2 n) (J (Nat.two_pow_pos n) w z))

theorem hurwitz_aspect_gain_correction :
    ∃C:ℝ,0≤C ∧ ∀{U V:ℕ},0<U→0<V→∀w z:Bool,
    ‖hurwitzAspectDifference 0 U 0 V w z-hurwitzAspectCorrection w z‖≤
      C*((U:ℝ)^(-(1/4):ℝ)+(V:ℝ)^(-(1/4):ℝ)):=by
  obtain ⟨A,a0,H⟩:=dyadic_correction
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_gain_strips
  refine ⟨A+B,by positivity,?_⟩
  intro U V up vp w z
  let n:=U+V
  let N:ℕ:=2^n
  have large:n≤N:=(Nat.lt_two_pow_self (n:=n)).le
  have u:U≤N:=by dsimp only [n] at large;omega
  have v:V≤N:=by dsimp only [n] at large;omega
  have pow:(N:ℝ)^(-(1/4):ℝ)≤(U:ℝ)^(-(1/4):ℝ):=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr up) (Nat.cast_le.mpr u) (by norm_num)
  have e:hurwitzAspectDifference 0 U 0 V w z-hurwitzAspectCorrection w z=
      (hurwitzAspectDifference 0 N 0 N w z-hurwitzAspectCorrection w z)-
      (hurwitzAspectDifference U N 0 N w z+hurwitzAspectDifference 0 U V N w z):=by
    rw [←hurwitz_aspect_diff_left (Nat.zero_le _) u 0 N w z,←hurwitz_aspect_diff_right (Nat.zero_le _) v 0 U w z]
    abel
  rw [e]
  apply (norm_sub_le ..).trans
  apply (add_le_add ((H n w z).trans (mul_le_mul_of_nonneg_left pow a0))
    ((norm_add_le ..).trans (add_le_add (J (Nat.zero_le N) up u w z).2 (J (Nat.zero_le U) vp v w z).1))).trans
  rw [add_mul,mul_add B]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) a0) le_rfl

end YoungWu
end

-- AngleHeatWide
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

theorem cost_dyadic (kp : 0 < K) (N : ℕ) (x : Vector) :
    (∑ w ∈ weights K, cost (Ioc N (2*N)) w x) = Sieve.trace K N (fun n => (x n : ℂ)) := by
  rw [weights, Sieve.trace]
  refine sum_congr rfl fun w hw => ?_
  rw [cost_pet (on_weights kp hw) _ (fun _ hn => (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1),
    Sieve.body]
  simp [Complex.re_sum]

theorem cost_single (kp : 0 < K) (x : Vector) :
    (∑ w ∈ weights K, cost (Icc 1 1) w x) = Sieve.point K 1 * norm2 (Icc 1 1) x := by
  rw [weights, Sieve.point, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [cost_pet (on_weights kp hw) _ (fun _ hn => (mem_Icc.mp hn).1)]
  simp [norm2]
  ring

theorem norm2_dyadic (N : ℕ) (x : Vector) :
    Sieve.Ltwo N (fun n => (x n : ℂ)) = norm2 (Ioc N (2*N)) x := by
  simp [Sieve.Ltwo, norm2, sq_abs]

theorem join_interval (m : ℕ) (x : Vector) :
    (∑ n ∈ Icc 1 (2*m), x n) =
      (∑ n ∈ Icc 1 m, x n) + ∑ n ∈ Ioc m (2*m), x n := by
  have h : Icc 1 (2*m) = Icc 1 m ∪ Ioc m (2*m) := by
    ext n
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have d : Disjoint (Icc 1 m) (Ioc m (2*m)) :=
    disjoint_left.mpr fun _ ha hb => (not_lt.mpr (mem_Icc.mp ha).2) (mem_Ioc.mp hb).1
  rw [h, sum_union d]

theorem join_cost (K m : ℕ) (x : Vector) (t : ℝ) :
    t * (∑ w ∈ weights K, cost (Icc 1 (2*m)) w x) ≤
      (t+1) * (∑ w ∈ weights K, cost (Icc 1 m) w x) +
      t*(t+1) * (∑ w ∈ weights K, cost (Ioc m (2*m)) w x) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have e (l : Vector) : dot (Icc 1 (2*m)) x l = dot (Icc 1 m) x l + dot (Ioc m (2*m)) x l :=
    join_interval m (fun n => x n * l n)
  simp only [cost, e]
  exact spec_square w t _ _

theorem prefix_cost {B : ℝ} (one : Sieve.point K 1 ≤ B) (kp : 0 < K)
    {N : ℕ} (side : ∀ m : ℕ, 0 < m → m ≤ N → ∀ x : Vector,
      Sieve.trace K m (fun n => (x n : ℂ)) ≤ B * norm2 (Ioc m (2*m)) x)
    (s : ℕ) (sn : 2^s ≤ N) (x : Vector) :
    (∑ w ∈ weights K, cost (Icc 1 (2^s)) w x) ≤
      ((s:ℝ)+1)*B * norm2 (Icc 1 (2^s)) x := by
  induction s with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_add, one_mul, cost_single kp]
    exact mul_le_mul_of_nonneg_right one (norm2_nonneg ..)
  | succ s ih =>
    rw [pow_succ', Nat.cast_succ]
    let t := (s:ℝ)+1
    have tp : 0 < t := by unfold t; positivity
    have sg : 2^s ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ s)).trans sn
    apply (mul_le_mul_iff_right₀ tp).mp
    apply (join_cost K (2^s) x t).trans
    rw [cost_dyadic kp]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih sg) (by positivity : 0 ≤ t+1))
      (mul_le_mul_of_nonneg_left (side (2^s) (by positivity) sg x)
        (by positivity : 0 ≤ t*(t+1)))).trans_eq ?_
    simp only [norm2]
    rw [join_interval (2^s) (fun n => x n ^ 2)]
    unfold t
    ring

theorem log_dyadic {s : ℕ} (np : 0 < N) (ns : N ≤ (2^s)^2) :
    1 + log N ≤ 2 * ((s:ℝ)+1) := by
  have h := Real.log_le_log (show 0 < (N:ℝ) by positivity) (Nat.cast_le.mpr ns)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow] at h
  push_cast at h
  have le : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

theorem fixed_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ {K s : ℕ}, 6 ≤ K → 2^s ≤ 8*K → ∀ x : Vector,
      (∑ w ∈ weights K, cost (Icc 1 ((2^s)^2)) w x) ≤
        (C * (K:ℝ)^2 * ((s:ℝ)+1)^2) * norm2 (Icc 1 ((2^s)^2)) x := by
  obtain ⟨D, dp, hd⟩ := Sieve.point_one
  have sp := Sieve.price_pos
  let C := D + Sieve.sievePrice * 64^3 * 2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨2*C, by positivity, ?_⟩
  intro K s hk hy x
  have kp : 0 < K := by omega
  let B := C * (K:ℝ)^2 * ((s:ℝ)+1)
  have h : Sieve.point K 1 ≤ B := by
    apply (hd (by omega : 4 ≤ K)).trans
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (K:ℝ))).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ C * (K:ℝ)^2) (by simp))
    exact le_add_of_nonneg_right (by positivity)
  have side (m : ℕ) (mp : 0 < m) (mu : m ≤ (2^s)^2) (x : Vector) :
      Sieve.trace K m (fun n => (x n : ℂ)) ≤ B * norm2 (Ioc m (2*m)) x := by
    have bound : (m : ℝ) ≤ (K:ℝ)^2 * 64 := by
      have k : m ≤ K^2 * 64 := by
        apply (mu.trans (Nat.pow_le_pow_left hy 2)).trans_eq
        ring
      exact_mod_cast k
    apply (Sieve.trace_long hk mp (by norm_num : (1:ℝ) ≤ 64) bound _).trans
    rw [norm2_dyadic]
    refine mul_le_mul_of_nonneg_right ?_ (norm2_nonneg ..)
    refine (mul_le_mul_of_nonneg_left (log_dyadic mp mu) (by positivity)).trans ?_
    calc
      _ = Sieve.sievePrice * 64^3 * 2 * (K:ℝ)^2 * ((s:ℝ)+1) := by ring
      _ ≤ B := by unfold B C; gcongr; exact le_add_of_nonneg_left dp.le
  have z := prefix_cost h kp side (s*2) (by rw [pow_mul]) x
  rw [pow_mul] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_right ?_ (norm2_nonneg ..)
  push_cast
  unfold B
  linarith only [show 0 ≤ C * (K:ℝ)^2 * ((s:ℝ)+1) by positivity]

theorem varying_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ {K s : ℕ}, 6 ≤ K → 4*K ≤ 2^s → 2^s ≤ 8*K →
      ∀ f : ℕ → Vector, Monotone f → f 0 = 0 →
      (∑ w ∈ weights K, cost (Icc 1 ((2^s)^2)) w (f w)) ≤
        (C * (K:ℝ)^2 * ((s:ℝ)+1)^4) * norm2 (Icc 1 ((2^s)^2)) (f (2^s)) := by
  obtain ⟨C, cp, h⟩ := fixed_sieve
  refine ⟨C, cp, ?_⟩
  intro K s hk lo hi f hm hz
  refine (monotone_bound (cost_quadratic _) (by positivity) (h hk hi) hm hz s
    (fun w hw => (mem_Icc.mp hw).2.trans lo)).trans_eq ?_
  ring

end YoungWu.Angle.Heat.Hecke
end
