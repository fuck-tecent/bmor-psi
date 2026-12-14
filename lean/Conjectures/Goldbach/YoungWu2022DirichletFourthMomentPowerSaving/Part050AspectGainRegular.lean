import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part046HeckeRegularProfileWindow
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.MeasureTheory.Measure.Stieltjes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part004AngleHeatExtend
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- AspectGainRegular
section
open Real MeasureTheory Set
namespace YoungWu

private theorem log_diff {x y:ℝ} (hx:x∈Icc (1:ℝ) 2) (hy:y∈Icc (1:ℝ) 2):
    |log x-log y|≤|x-y|:=by
  have one {a b:ℝ} (ha:1≤a) (hb:1≤b):log a-log b≤|a-b|:=by
    have pa:=zero_lt_one.trans_le ha;have pb:=zero_lt_one.trans_le hb
    rw [←log_div pa.ne' pb.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos pa pb)).trans
    rw [←div_self pb.ne',←sub_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) pb.le).trans (div_le_self (abs_nonneg _) hb)
  exact abs_sub_le_iff.mpr ⟨one hx.1 hy.1,(one hy.1 hx.1).trans_eq (abs_sub_comm ..)⟩

private theorem inv_diff {x y:ℝ} (hx:x∈Icc (1:ℝ) 2) (hy:y∈Icc (1:ℝ) 2):
    |x⁻¹-y⁻¹|≤|x-y|:=by
  have xp:=zero_lt_one.trans_le hx.1
  have yp:=zero_lt_one.trans_le hy.1
  rw [show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos xp yp),abs_sub_comm y x]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx.1 hy.1)

private theorem regular_weight (f:ℝ→ℂ) {A B c:ℝ} (a0:0≤A) (b0:0≤B) (ca:|c|≤1)
    (cap:∀x∈Icc (1:ℝ) 2,‖f x‖≤A)
    (osc:∀x∈Icc (1:ℝ) 2,∀y∈Icc (1:ℝ) 2,‖f x-f y‖≤B*|x-y|^(1/3:ℝ)):
    HurwitzAspectRegular (A+B) (fun x:ℝ=>x⁻¹ • (c • f x)):=by
  have amp {x:ℝ} (hx:x∈Icc (1:ℝ) 2):|x⁻¹|≤1:=by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hx.1))]
    exact inv_le_one_of_one_le₀ hx.1
  have scaled {x:ℝ} (hx:x∈Icc (1:ℝ) 2):‖c • f x‖≤A:=by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ca).trans (cap _ hx)
  refine ⟨?_,?_⟩
  · intro x hx;rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (amp hx)).trans ((scaled hx).trans (le_add_of_nonneg_right b0))
  · intro x hx y hy
    apply (norm_sub_le_norm_sub_add_norm_sub _ (y⁻¹ • (c • f x)) _).trans
    rw [←sub_smul,←smul_sub,←smul_sub,norm_smul,norm_smul,norm_smul]
    simp only [Real.norm_eq_abs]
    have d:|x-y|≤1:=abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
    have p:|x⁻¹-y⁻¹|≤|x-y|^(1/3:ℝ):=(inv_diff hx hy).trans
      (Real.self_le_rpow_of_le_one (abs_nonneg _) d (by norm_num))
    have v:=mul_le_mul p (scaled hx) (norm_nonneg _) (by positivity)
    rw [norm_smul,Real.norm_eq_abs] at v
    have w:|y⁻¹| * (|c| * ‖f x-f y‖)≤B*|x-y|^(1/3:ℝ):=by
      apply (mul_le_of_le_one_left (by positivity) (amp hy)).trans
      exact (mul_le_of_le_one_left (norm_nonneg _) ca).trans (osc x hx y hy)
    simpa only [add_mul,mul_comm A, norm_smul,Real.norm_eq_abs] using add_le_add v w

noncomputable def hurwitzAspectIntegrand (r:ℕ) (q:ℝ) (s w t:Bool) (x y:ℝ):ℂ:=
  x⁻¹ • (y⁻¹ • hurwitzCenteredChordProgression r (q*y/x) s w t)

theorem hurwitz_aspect_gain_regular :
    ∃C:ℝ,0≤C ∧ ∀{r:ℕ},0<r→∀{q:ℝ},0<q→∀s w t:Bool,
    let A:=C*hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ)
    let f:=hurwitzAspectIntegrand r q s w t
    (∀y∈Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y)) ∧
    (∀x∈Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_gain_progression
  obtain ⟨D,d0,G⟩:=hurwitz_aspect_gain_holder
  refine ⟨B*exp 1+D,by positivity,?_⟩
  intro r hr q qp s w t A f
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let R:=fun (x y:ℝ)=>q*y/x
  let L:=fun (x y:ℝ)=>log (R x y)
  let F:=fun (x y:ℝ)=>hurwitzCenteredChordProgression r (R x y) s w t
  let J:=hurwitzAspectGain q*(r:ℝ)^(-(1/2):ℝ)
  have j0:0≤J:=mul_nonneg (exp_pos _).le (Real.rpow_nonneg rr.le _)
  have rep {x y:ℝ} (hx:x∈Icc (1:ℝ) 2) (hy:y∈Icc (1:ℝ) 2):
      0<R x y ∧ L x y=log q+log y-log x ∧ |L x y-log q|≤2:=by
    have xp:=zero_lt_one.trans_le hx.1
    have yp:=zero_lt_one.trans_le hy.1
    have eq:L x y=log q+log y-log x:=by
      rw [show L x y=log (q*y/x) from rfl,log_div (mul_pos qp yp).ne' xp.ne',log_mul qp.ne' yp.ne']
    refine ⟨div_pos (mul_pos qp yp) xp,eq,?_⟩
    rw [eq,show log q+log y-log x-log q=log y-log x by ring]
    exact (log_diff hy hx).trans (abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩)
  have cap (x:ℝ) (hx:x∈Icc (1:ℝ) 2) (y:ℝ) (hy:y∈Icc (1:ℝ) 2):‖F x y‖≤(B*exp 1)*J:=by
    have e:=rep hx hy
    apply (H e.1 hr s w t).trans
    have p:=hurwitz_aspect_gain_local e.2.2
    rw [hurwitzAspectGain]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p b0) (Real.rpow_nonneg rr.le _)).trans_eq
      (by dsimp only [J,hurwitzAspectGain];ring)
  have osc {x y u v b:ℝ} (hx:x∈Icc (1:ℝ) 2) (hy:y∈Icc (1:ℝ) 2)
      (hu:u∈Icc (1:ℝ) 2) (hv:v∈Icc (1:ℝ) 2) (h:|L x y-L u v|≤b):
      ‖F x y-F u v‖≤D*J*b^(1/3:ℝ):=by
    have e:=rep hx hy;have g:=rep hu hv
    have a:=G hr s w t e.2.2 g.2.2
    rw [show exp (L x y)=R x y from exp_log e.1,show exp (L u v)=R u v from exp_log g.1] at a
    apply a.trans
    rw [show D*exp (-|log q|/4)*(r:ℝ)^(-(1/2):ℝ)=D*J by dsimp only [J,hurwitzAspectGain];ring]
    gcongr
  have inv {y:ℝ} (hy:y∈Icc (1:ℝ) 2):|y⁻¹|≤1:=by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hy.1))]
    exact inv_le_one_of_one_le₀ hy.1
  have eq:A=B*exp 1*J+D*J:=by dsimp only [A,J];ring
  rw [eq]
  constructor
  · intro y hy
    apply regular_weight (fun x=>F x y) (by positivity) (by positivity) (inv hy) (fun x hx=>cap x hx y hy)
    intro x hx u hu
    apply osc hx hy hu hy
    rw [(rep hx hy).2.1,(rep hu hy).2.1,show log q+log y-log x-(log q+log y-log u)=log u-log x by ring,abs_sub_comm (log u)]
    exact log_diff hx hu
  · intro x hx
    have swap:f x=(fun y:ℝ=>y⁻¹ • (x⁻¹ • F x y)):=by funext y;exact smul_comm _ _ _
    rw [swap]
    apply regular_weight _ (by positivity) (by positivity) (inv hx) (cap x hx)
    intro y hy v hv
    apply osc hx hy hx hv
    rw [(rep hx hy).2.1,(rep hx hv).2.1,show log q+log y-log x-(log q+log v-log x)=log y-log v by ring]
    exact log_diff hy hv

end YoungWu
end

-- AspectGainPrice
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzAspectPrice (n:ℕ):ℝ:=(n:ℝ)^(-(7/6):ℝ)

theorem hurwitz_aspect_price_summable : Summable hurwitzAspectPrice:=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem hurwitz_aspect_price_nonneg (n:ℕ):0≤hurwitzAspectPrice n:=Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem mult (m n:ℕ):hurwitzAspectPrice (m*n)=hurwitzAspectPrice m*hurwitzAspectPrice n:=by
  rw [hurwitzAspectPrice,hurwitzAspectPrice,hurwitzAspectPrice,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private theorem exponent {r c:ℝ} (rp:0<r) (cp:1≤c):
    (1/r/c^2)*r^(-(1/2):ℝ)*(r*c)^(1/3:ℝ)≤r^(-(7/6):ℝ)*c^(-(7/6):ℝ):=by
  have pos:=zero_lt_one.trans_le cp
  have h:r^(-(1/2):ℝ)*r^(1/3:ℝ)/r=r^(-(7/6):ℝ):=by
    rw [←Real.rpow_add rp,show -(7/6:ℝ)= -(1/2)+1/3-1 by norm_num,Real.rpow_sub rp,Real.rpow_one]
  have k:c^(1/3:ℝ)/c^2=c^(-(5/3):ℝ):=by
    rw [show -(5/3:ℝ)=1/3-2 by norm_num,Real.rpow_sub pos,Real.rpow_two]
  rw [Real.mul_rpow rp.le pos.le]
  calc
    _=(r^(-(1/2):ℝ)*r^(1/3:ℝ)/r)*(c^(1/3:ℝ)/c^2):=by ring
    _≤_:=by rw [h,k];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le cp (by norm_num)) (by positivity)

theorem hurwitz_aspect_gain_price {K L d e g c:ℕ} (kp:0<K) (lp:0<L) (dp:0<d)
    (ep:0<e) (gp:0<g) (cp:0<c) {A:ℝ} (a0:0≤A):
    let r:=d*e*g
    let m:=d*g*c
    let n:=e*g*c
    let w:=hurwitzAspectMu d*hurwitzAspectMu e*hurwitzAspectMu c/(r:ℂ)/(c:ℂ)^2
    ‖w‖*(A*(r:ℝ)^(-(1/2):ℝ)*(((m:ℝ)/K)^(1/3:ℝ)+((n:ℝ)/L)^(1/3:ℝ)))≤
    A*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ))*
      (hurwitzAspectPrice d*hurwitzAspectPrice e*hurwitzAspectPrice g*hurwitzAspectPrice c):=by
  intro r m n w
  have rp:0<r:=Nat.mul_pos (Nat.mul_pos dp ep) gp
  have rr:=Nat.cast_pos (α:=ℝ).mpr rp
  have cr:1≤(c:ℝ):=by exact_mod_cast cp
  have wm:‖w‖≤1/(r:ℝ)/(c:ℝ)^2:=by
    dsimp only [w]
    rw [norm_div,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,norm_mul,norm_mul]
    gcongr
    exact (mul_le_of_le_one_right (by positivity) (hurwitz_aspect_mu_bound c)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hurwitz_aspect_mu_bound e)).trans (hurwitz_aspect_mu_bound d))
  have mrc:m≤r*c:=by
    dsimp only [m,r]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d ep))
  have nrc:n≤r*c:=by
    dsimp only [n,r]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left e dp))
  have left {u v:ℕ} (p:u≤r*c):
      ((u:ℝ)/v)^(1/3:ℝ)≤((r:ℝ)*c)^(1/3:ℝ)*(v:ℝ)^(-(1/3):ℝ):=by
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv]
    gcongr
    exact_mod_cast p
  have cost:=add_le_add (left (v:=K) mrc) (left (v:=L) nrc)
  rw [←mul_add] at cost
  apply (mul_le_mul wm (mul_le_mul_of_nonneg_left cost (by positivity:0≤A*(r:ℝ)^(-(1/2):ℝ))) (by positivity) (by positivity)).trans
  rw [←mult d e,←mult (d*e) g]
  have v:=mul_le_mul_of_nonneg_left (exponent rr cr)
    (by positivity:0≤A*((K:ℝ)^(-(1/3):ℝ)+(L:ℝ)^(-(1/3):ℝ)))
  apply le_trans _ v
  exact le_of_eq (by ring)

theorem hurwitz_aspect_sum_prices (N:ℕ):
    (∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,
      hurwitzAspectPrice d*hurwitzAspectPrice e*hurwitzAspectPrice g*hurwitzAspectPrice c)≤
      (∑'d:ℕ,hurwitzAspectPrice d)^4:=by
  have p:=hurwitz_aspect_price_summable.sum_le_tsum (Ioc 0 N) (fun n _=>hurwitz_aspect_price_nonneg n)
  have q:=pow_le_pow_left₀ (sum_nonneg (fun n _=>hurwitz_aspect_price_nonneg n)) p 4
  apply le_trans _ q
  rw [show (∑n∈Ioc 0 N,hurwitzAspectPrice n)^4=
    (∑n∈Ioc 0 N,hurwitzAspectPrice n)*(∑n∈Ioc 0 N,hurwitzAspectPrice n)*(∑n∈Ioc 0 N,hurwitzAspectPrice n)*(∑n∈Ioc 0 N,hurwitzAspectPrice n) by ring]
  simp only [sum_mul,mul_sum]
  apply le_of_eq
  apply sum_congr rfl;intro d _;apply sum_congr rfl;intro e _
  apply sum_congr rfl;intro g _;apply sum_congr rfl;intro c _
  ring

end YoungWu
end

-- AspectGainPointwise
section
open Real Finset Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace YoungWu
open private multiples bare_summable from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
open private masked_divisors from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
open private moebius_fraction_complex from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
open private harmonic_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

private theorem aspect_harmonic {N n:ℕ} (np:0<n):
    ‖∑r∈(Ioc 0 N).filter (fun r=>r∣n),hurwitzAspectMu r/(r:ℂ)‖≤3*(n:ℝ)^(1/2:ℝ):=by
  let S:=(Ioc 0 N).filter (fun r=>r∣n)
  have sub:S⊆Icc 1 n:=fun r hr=>mem_Icc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hr).1).1,
    Nat.le_of_dvd np (mem_filter.mp hr).2⟩
  have p (r:ℕ):‖hurwitzAspectMu r/(r:ℂ)‖≤(r:ℝ)⁻¹:=by
    rw [norm_div,Complex.norm_natCast,←one_div]
    exact div_le_div_of_nonneg_right (hurwitz_aspect_mu_bound r) (Nat.cast_nonneg _)
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun r _=>p r)).trans
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans
  apply (harmonic_bound n).trans
  have nr:1≤(n:ℝ):=by exact_mod_cast np
  have a:=Real.one_le_rpow nr (by norm_num:0≤(1/2:ℝ))
  have b:=Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num:0<(1/2:ℝ))
  linarith

private theorem bare_prefix {R:ℝ} (rp:0<R) (s w z:Bool):
    let f:=fun n:ℤ=>hurwitzBareChord R n s w z
    Tendsto (fun N:ℕ=>∑r∈Ioc 0 N,hurwitzAspectMu r/(r:ℂ)*(∑'m:ℤ,f ((r:ℤ)*m))) atTop
      (𝓝 (∑'n:ℤ,((n.natAbs.totient:ℂ)/n.natAbs)*f n)):=by
  intro f
  obtain ⟨B,b0,H⟩:=hurwitz_cross_section_L1 (lt_min rp (inv_pos.mpr rp))
  let a:=fun (r:ℕ)=>hurwitzAspectMu r/(r:ℂ)
  let b:=fun (r:ℕ) (n:ℤ)=>a r*(if r∣n.natAbs then f n else 0)
  let g:=fun (N:ℕ) (n:ℤ)=>∑r∈Ioc 0 N,b r n
  have bs (r:ℕ):Summable (b r):=by
    have eq:b r=(fun n:ℤ=>a r*({i:ℤ|r∣i.natAbs}).indicator f n):=by funext n;by_cases q:r∣n.natAbs <;> simp [b,Set.indicator,q]
    rw [eq];exact ((bare_summable rp s w z).indicator _).mul_left _
  have formula (N:ℕ) (n:ℤ):g N n=(∑r∈(Ioc 0 N).filter (fun r=>r∣n.natAbs),a r)*f n:=by
    simp only [g,b,sum_mul,sum_filter,mul_ite,mul_zero,ite_mul,zero_mul]
  have bound (N:ℕ) (n:ℤ):‖g N n‖≤(3*B)*|(n:ℝ)|^(-(3/2):ℝ):=by
    rw [formula,norm_mul]
    by_cases nz:n=0
    · simp only [nz,f,hurwitzBareChord,ite_true,norm_zero,mul_zero];positivity
    have nr:(n:ℝ)≠0:=by exact_mod_cast nz
    have j:=H (min_le_left ..) (min_le_right ..) nr s w z _ (hurwitz_cross_domain_meas ..) Set.Subset.rfl
    have small:‖f n‖≤B/|(n:ℝ)|^2:=by
      rw [show f n=hurwitzRealBareChord R n s w z from ite_eq_right nz]
      exact (norm_integral_le_integral_norm _).trans j.2
    apply (mul_le_mul (aspect_harmonic (Int.natAbs_pos.mpr nz)) small (norm_nonneg _) (by positivity)).trans_eq
    rw [show (n.natAbs:ℝ)=|(n:ℝ)| by simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x:ℤ=>(x:ℝ)) (Int.natCast_natAbs n),
      show -(3/2:ℝ)=1/2-2 by norm_num,Real.rpow_sub (abs_pos.mpr nr),Real.rpow_two]
    ring
  have limit (n:ℤ):Tendsto (fun N=>g N n) atTop (𝓝 (((n.natAbs.totient:ℂ)/n.natAbs)*f n)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n.natAbs] with N hn
    rw [formula]
    by_cases nz:n=0
    · simp only [nz,f,hurwitzBareChord,ite_true,mul_zero]
    · rw [masked_divisors (Int.natAbs_pos.mpr nz) hn]
      exact congrArg (·*f n) (moebius_fraction_complex (Int.natAbs_pos.mpr nz)).symm
  have S:=tendsto_tsum_of_dominated_convergence
    ((Real.summable_abs_int_rpow (by norm_num:(1:ℝ)<3/2)).mul_left (3*B)) limit (.of_forall bound)
  apply S.congr;intro N
  change (∑'n:ℤ,∑r∈Ioc 0 N,b r n)=_
  rw [Summable.tsum_finsetSum (fun r _=>bs r)]
  apply sum_congr rfl;intro r hr
  dsimp only [b,a]
  rw [tsum_mul_left,multiples f r (mem_Ioc.mp hr).1]

theorem hurwitz_aspect_gain_pointwise {R:ℝ} (rp:0<R) (s w z:Bool):
    Tendsto (fun N:ℕ=>hurwitzAspectMeanPrefix N (fun r=>hurwitzCenteredChordProgression r R s w z))
      atTop (𝓝 ((((6/π^2:ℝ):ℂ))*hurwitzSignedAspectDensity s w z R)):=by
  let W:=hurwitzProfileTransform w 1*conj (hurwitzProfileTransform z 1)
  let Z:=((6/π^2:ℝ):ℂ)
  let f:=fun n:ℤ=>hurwitzBareChord R n s w z
  let h:=fun n:ℤ=>((n.natAbs.totient:ℂ)/n.natAbs)*f n
  have marg (j:Bool):(∫x in Set.Ioi (0:ℝ),hurwitzNormalizedSignedProfile j x)=hurwitzProfileTransform j 1:=by
    simpa only [mellin,sub_self,Complex.cpow_zero,one_smul] using
      (hurwitz_full_signed_profile_mellin j (z:=1) (by norm_num)).2
  have ident:Z*((∑'n:ℤ,h n)-Z*W)=Z*hurwitzSignedAspectDensity s w z R:=by
    rw [←hurwitz_integer_density rp s w z]
    have eq (n:ℤ):Z*h n=hurwitzAspectIntegerTerm s w z n R:=by
      by_cases nz:n=0
      · simp [h,f,nz,hurwitzAspectIntegerTerm,hurwitzMeanDeterminant]
      · simp only [Z,h,f,hurwitzBareChord,ite_eq_right nz,hurwitzAspectIntegerTerm,hurwitzMeanDeterminant,
          Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast];ring
    rw [mul_sub,←tsum_mul_left]
    simp_rw [eq]
    rw [show W=(∫x in Set.Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)*(∫y in Set.Ioi (0:ℝ),hurwitzNormalizedSignedProfile z y) by
      dsimp only [W];rw [←marg,←marg,hurwitz_profile_integral_real]]
    dsimp only [Z];ring
  rw [←ident]
  apply (hurwitz_aspect_gain_densities.mul ((bare_prefix rp s w z).sub (hurwitz_aspect_gain_densities.mul_const W))).congr
  intro N
  rw [hurwitzAspectMeanPrefix]
  apply congrArg (_*·)
  rw [sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro r _
  dsimp only [W,hurwitzCenteredChordProgression];ring

end YoungWu
end

-- FullShortMarginal
section
open Real Finset Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace YoungWu

theorem hurwitz_full_mellin_marginal {k:ℕ} (kp:0<k) (s:Bool) :
    Tendsto (fun p=>hurwitzFullMarginal p k s (hurwitzMellinSignedRayWeight p)) hurwitzPrimeConductorFilter
      (𝓝 (hurwitzFullMarginalMain k s)) := by
  obtain ⟨C,_,E⟩:=hurwitz_full_marginal_window_error kp
  have g:Tendsto (fun p:ℕ=>(p:ℝ)) hurwitzPrimeConductorFilter atTop := tendsto_natCast_atTop_atTop.mono_left inf_le_left
  obtain ⟨c,h,_,model⟩ := hurwitz_radial_exhaustion (fun p=>hurwitzFullMarginal p k s (hurwitzMellinSignedRayWeight p))
    (fun r U p=>hurwitzFixedMarginal p k r U s (hurwitzMellinSignedRayWeight p)) (fun r U=>hurwitzFixedMarginalMain k r U s)
    (C:=C) (R₀:=2) (r₀:=1) zero_lt_one (by
      intro r U rp r1 u2
      obtain ⟨T,D,_,H⟩:=hurwitz_fixed_mellin_marginal kp rp (by linarith : r<U)
      have dec:Tendsto (fun p:ℕ=>D/(p:ℝ)) hurwitzPrimeConductorFilter (𝓝 0) := by
        simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp g).const_mul D
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      filter_upwards [g.eventually_ge_atTop T,(eventually_gt_atTop (0:ℕ)).filter_mono inf_le_left,dec.eventually_lt_const ep] with p t pp sm
      rw [dist_eq_norm];exact (H p t pp s).trans_lt sm) (by
      intro r U rp _ u2;exact ((E rp u2.le).filter_mono inf_le_left).mono (fun p e=>e s))
  rwa [tendsto_nhds_unique model (hurwitz_full_marginal_model kp s)] at h

end YoungWu
end

-- FixedPairConstant
section
open Finset Real Filter
open scoped ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_true_fixed_pair_constant {k l:ℕ} (kp:0<k) (lp:0<l) (w z:Bool) :
    Tendsto (fun p:ℕ=>hurwitzTrueFixedPair p k l w z) hurwitzPrimeConductorFilter
      (𝓝 (hurwitzFixedPairConstant k l w z)) :=
  hurwitz_fixed_pair_limit_of_marginals kp lp w z (hurwitz_full_mellin_marginal kp w) (hurwitz_full_mellin_marginal lp z)

end YoungWu
end

-- FixedPairHermitian
section
open Finset Real Filter
open scoped ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_true_fixed_pair_swap (p k l:ℕ) (w z:Bool) :
    conj (hurwitzTrueFixedPair p k l w z)=hurwitzTrueFixedPair p l k z w := by
  classical
  by_cases hp:p.Prime
  · let _ : Fact p.Prime:=⟨hp⟩
    simp only [hurwitzTrueFixedPair,dite_eq_left hp,hurwitzDistinctPhysicalDiscrepancy,sum_product,map_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro u hu
    have eq : (u≠v ∧ hurwitzSignedRayResidue p (u,w)=hurwitzSignedRayResidue p (v,z)) ↔
        (v≠u ∧ hurwitzSignedRayResidue p (v,z)=hurwitzSignedRayResidue p (u,w)) :=
      and_congr ne_comm eq_comm
    simp only [eq,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  · simp [hurwitzTrueFixedPair,hp]

theorem hurwitz_fixed_pair_constant_swap {k l:ℕ} (kp:0<k) (lp:0<l) (w z:Bool) :
    conj (hurwitzFixedPairConstant k l w z)=hurwitzFixedPairConstant l k z w := by
  let _ : NeBot hurwitzPrimeConductorFilter:=hurwitz_prime_conductor_neBot
  have h:=Complex.continuous_conj.continuousAt.tendsto.comp (hurwitz_true_fixed_pair_constant kp lp w z)
  exact tendsto_nhds_unique (h.congr (fun p=>hurwitz_true_fixed_pair_swap p k l w z))
    (hurwitz_true_fixed_pair_constant lp kp z w)

end YoungWu
end

-- AspectGainUnit
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu
open private masked_divisors from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction

private theorem sum_weights (L:ℕ):
    (∑l∈Ioc L (2*L),∑e∈l.divisors,(e:ℝ)^(-(1/2):ℝ))≤
      2*(L:ℝ)*(∑'e:ℕ,(e:ℝ)^(-(3/2):ℝ)):=by
  let S:=Ioc L (2*L)
  let T:=Ioc 0 (2*L)
  let W:=fun e:ℕ=>(e:ℝ)^(-(1/2):ℝ)
  have eq (l:ℕ) (h:l∈T):(∑e∈l.divisors,W e)=∑e∈T,if e∣l then W e else 0:=by
    obtain ⟨p,q⟩:=mem_Ioc.mp h
    rw [←sum_filter,show T.filter (fun e=>e∣l)=l.divisors from masked_divisors p q]
  have upper (e:ℕ) (h:e∈T):(∑l∈T,if e∣l then W e else 0)≤2*(L:ℝ)*(e:ℝ)^(-(3/2):ℝ):=by
    have ep:0<e:=(mem_Ioc.mp h).1
    have er:=Nat.cast_pos (α:=ℝ).mpr ep
    dsimp only [T]
    rw [←sum_filter,hurwitz_divisor_window ep,Nat.zero_div,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    have h:((2*L/e:ℕ):ℝ)≤2*(L:ℝ)/e:=(le_div_iff₀ er).mpr (by exact_mod_cast Nat.div_mul_le_self (2*L) e)
    apply (mul_le_mul_of_nonneg_right h (show 0≤W e from Real.rpow_nonneg er.le _)).trans_eq
    dsimp only [W]
    rw [show -(3/2:ℝ)= -(1/2)-1 by norm_num,Real.rpow_sub er,Real.rpow_one];ring
  have sub:S⊆T:=fun _ h=>mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩
  have sm:Summable (fun e:ℕ=>(e:ℝ)^(-(3/2):ℝ)):=Real.summable_nat_rpow.mpr (by norm_num)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>sum_nonneg (fun _ _=>by positivity))).trans
  rw [sum_congr rfl eq,sum_comm]
  apply (sum_le_sum upper).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sm.sum_le_tsum T (fun _ _=>by positivity)) (by positivity)

theorem hurwitz_aspect_gain_large {x:ℝ} (h:1≤x):hurwitzAspectGain x=x^(-(1/4):ℝ):=by
  rw [hurwitzAspectGain,abs_of_nonneg (Real.log_nonneg h),Real.rpow_def_of_pos (zero_lt_one.trans_le h)]
  congr 1;ring

theorem hurwitz_aspect_gain_unit_sum :
    ∃C:ℝ,0≤C ∧ ∀{L U:ℕ},0<L→U≤2*L→∀w z:Bool,
    ∑l∈Ioc L U,‖hurwitzFixedPairConstant 1 l w z‖≤C*(L:ℝ)^(-(1/4):ℝ) ∧
    ∑k∈Ioc L U,‖hurwitzFixedPairConstant k 1 w z‖≤C*(L:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_gain_progression
  let V:=∑'e:ℕ,(e:ℝ)^(-(3/2):ℝ)
  have v0:0≤V:=tsum_nonneg (fun _=>by positivity)
  refine ⟨2*B*V,by positivity,?_⟩
  intro L U lp u2 w z
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  let A:=(L:ℝ)⁻¹*B*(L:ℝ)^(-(1/4):ℝ)
  have a0:0≤A:=by dsimp only [A];positivity
  have cap (s t:Bool) (l:ℕ) (hl:l∈Ioc L U):
      ‖hurwitzFixedPairConstant 1 l s t‖≤A*(∑e∈l.divisors,(e:ℝ)^(-(1/2):ℝ)):=by
    have ll:=mem_Ioc.mp hl
    have p:=lp.trans ll.1
    have rr:=Nat.cast_pos (α:=ℝ).mpr p
    have le:1≤(l:ℝ):=by exact_mod_cast p
    have cmp:(L:ℝ)≤l:=Nat.cast_le.mpr ll.1.le
    rw [hurwitz_fixed_pair_progressions (by decide) p]
    simp only [Nat.divisors_one,sum_singleton,Nat.div_one,Nat.gcd_one_left,Nat.cast_one,one_mul,mul_one,
      ArithmeticFunction.moebius_apply_one,Int.cast_one,div_one]
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity:(0:ℝ)≤(l:ℝ)⁻¹)).trans
    rw [mul_sum,mul_sum]
    apply sum_le_sum;intro e he
    have d:=H rr (Nat.pos_of_mem_divisors he) (s.xor t) s t
    rw [hurwitz_aspect_gain_large le] at d
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hurwitz_aspect_mu_bound e)).trans d)
      (by positivity:(0:ℝ)≤(l:ℝ)⁻¹)).trans
    have a: (l:ℝ)⁻¹≤(L:ℝ)⁻¹:=inv_anti₀ lr cmp
    have b:(l:ℝ)^(-(1/4):ℝ)≤(L:ℝ)^(-(1/4):ℝ):=Real.rpow_le_rpow_of_nonpos lr cmp (by norm_num)
    dsimp only [A];simp only [mul_assoc];gcongr
  have left (s t:Bool):∑l∈Ioc L U,‖hurwitzFixedPairConstant 1 l s t‖≤2*B*V*(L:ℝ)^(-(1/4):ℝ):=by
    apply (sum_le_sum (cap s t)).trans
    rw [←mul_sum]
    have sub:Ioc L U⊆Ioc L (2*L):=fun _ h=>mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans u2⟩
    apply (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _=>sum_nonneg (fun _ _=>by positivity))).trans (sum_weights L)) a0).trans_eq
    dsimp only [A,V];field_simp
  refine ⟨left w z,?_⟩
  apply le_trans _ (left z w)
  apply sum_le_sum;intro k hk
  rw [←hurwitz_fixed_pair_constant_swap (by decide) (lp.trans (mem_Ioc.mp hk).1) z w,Complex.norm_conj]

theorem hurwitz_aspect_gain_unit :
    ∃C:ℝ,0≤C ∧ ∀{L:ℕ},0<L→∀w z:Bool,
    ‖∑l∈Ioc L (2*L),hurwitzFixedPairConstant 1 l w z‖≤C*(L:ℝ)^(-(1/4):ℝ) ∧
    ‖∑k∈Ioc L (2*L),hurwitzFixedPairConstant k 1 w z‖≤C*(L:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_unit_sum
  refine ⟨C,c0,?_⟩
  intro L lp w z
  exact ⟨(norm_sum_le ..).trans (H lp le_rfl w z).1,(norm_sum_le ..).trans (H lp le_rfl w z).2⟩

end YoungWu
end

-- HeckeNarrowVariance
section
open Real Matrix MeasureTheory Finset
open scoped Classical ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_hecke_bump_second_finite (p:ℕ) [Fact p.Prime] {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (ah:α≤1/8) (bh:β≤1/8) (eh:η≤1/32) (ab:α*β≤η):
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod (hurwitzPositiveBump α β η))
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤:=by
  intro V
  let f:=hurwitzPositiveBump α β η
  let τ:=hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f
  let G:=fun i:HurwitzHeckeIntegralLayer (p^2) p=>∫⁻x,
    f (hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos) i*x)*f x ∂hurwitzProbabilityHaar
  have fm:Measurable f:=(hurwitz_real_bump_continuous ..).measurable.ennreal_ofReal
  have one: (∫⁻x,f x ∂hurwitzProbabilityHaar)=1:=hurwitz_real_bump_lmass ap bp ep (by linarith) ab
  obtain ⟨K,kn,cap⟩:=hurwitz_bump_uniform_cap ap bp ep (by linarith) ab
  have sp:∀x,f x≠0→HurwitzHeckeEntryWindow α β (4*η) x:=fun _ h=>hurwitz_bump_window ap bp ep (by linarith) ab h
  have fin (g:HurwitzRealSL):(∫⁻x,f (g*x)*f x ∂hurwitzProbabilityHaar)≠⊤:=
    hurwitz_hecke_single_corr_finite fm (one.trans_ne ENNReal.one_ne_top) kn cap g
  have dd:=hurwitz_hecke_diagonal_unfold_small hurwitz_probability_fundamental fm
    (fun x h=>hurwitz_hecke_window_small (sp x h) ah bh (by linarith))
  have di:(∫⁻x in hurwitzFrameDomain,hurwitzSLPeriod f x*hurwitzSLPeriod f x ∂hurwitzProbabilityHaar)≠⊤:=by
    rw [dd];simpa only [one_mul] using fin 1
  have cut:(∑'i,G i)=∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β (4*η),G i:=
    hurwitz_hecke_finite_correlation _ (by linarith) (by linarith:α*β≤4*η) sp _
  have co:(∑'i,G i)≠⊤:=cut.trans_ne (ENNReal.sum_ne_top.mpr (fun i _=>fin _))
  have square:(∫⁻x in hurwitzFrameDomain,τ x*τ x ∂hurwitzProbabilityHaar)≠⊤:=
    (hurwitz_hecke_square_unfold p hurwitz_probability_fundamental fm).trans_ne
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) di,co⟩)
  let c:=((p:ℝ≥0∞)+1)⁻¹
  have ce:c≠⊤:=ENNReal.inv_ne_top.mpr (by positivity)
  have e (x):V x*V x=(c*c)*(τ x*τ x):=by
    have h:V x=τ x*c:=by rw [show V x=_ from hurwitz_hecke_quotient_period p f x,div_eq_mul_inv]
    rw [h];ac_rfl
  simp_rw [e];rw [lintegral_const_mul (f:=fun x=>τ x*τ x) (c*c)
    ((hurwitz_sl_det_measurable _ fm).mul (hurwitz_sl_det_measurable _ fm))]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ce ce) square

theorem hurwitz_hecke_narrow_variance:
    ∃C:ℝ,0≤C ∧ ∀{j p:ℕ} [Fact p.Prime] {B:ℝ} {i:HurwitzFkmGridIndex},
    0≤B→i∈hurwitzNarrowHighCloseGrid j B p→
    let η:=(p:ℝ)^(-(1/2000):ℝ)
    let α:=η*(hurwitzGridShort i.1)^2/p
    let β:=η*(hurwitzGridShort i.2)^2/p
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod (hurwitzPositiveBump α β η))
    η≤1/136→(0<α ∧ 0<β ∧ α≤1/8 ∧ β≤1/8 ∧ α*β≤η) ∧
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ ∧
    hurwitzHeckeFrameVariance p α β η≤C*(p:ℝ)^(-(1/10):ℝ):=by
  obtain ⟨C,c0,est⟩:=hurwitz_hecke_variance_power
  refine ⟨C,c0,?_⟩
  intro j p _ B i b0 hi η α β V sm
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have ep:0<η:=Real.rpow_pos_of_pos pr _
  obtain ⟨_,_,_,_,⟨hk,hu⟩,_⟩:=hurwitz_hecke_narrow_geometry hi
  obtain ⟨_,h1,h2⟩:=mem_filter.mp (mem_filter.mp hi).1
  have one:1≤(1+log (p:ℝ))^B:=Real.one_le_rpow (by linarith only [log_nonneg po]) b0
  have lim (x:ℕ×ℕ) (h:HurwitzNarrowShort p B x):
      η*hurwitzGridShort x^2/p≤η:=by
    have up:hurwitzGridShort x≤√(p:ℝ):=(le_mul_of_one_le_right (by positivity) one).trans h
    apply (div_le_iff₀ pr).mpr
    exact mul_le_mul_of_nonneg_left (((sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr up).trans_eq (sq_sqrt pr.le)) ep.le
  have ap:0<α:=by dsimp only [α];positivity
  have bp:0<β:=by dsimp only [β];positivity
  have ah:α≤1/8:=(lim _ h1).trans (by linarith)
  have bh:β≤1/8:=(lim _ h2).trans (by linarith)
  have ab:α*β≤η:=(mul_le_mul (lim _ h1) (lim _ h2) bp.le ep.le).trans (mul_le_of_le_one_right ep.le (by linarith))
  exact ⟨⟨ap,bp,ah,bh,ab⟩,hurwitz_hecke_bump_second_finite p ap bp ep ah bh (by linarith) ab,est p hk hu sm ah bh ab⟩

end YoungWu
end

-- HeckeNarrowPerturbation
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_hecke_opposite_row_perturbation {p H K V U W η:ℝ}
    (pp:0<p) (kp:0<K) (up:0<U) (kh:K≤H) (uv:U≤V)
    (w1:1≤W) (hk:H*K≤4*W*p) (vu:V*U≤4*W*p) (kk:K^2≤p) (uu:U^2≤p)
    (ep:0<η) (sm:η≤1/2):
    let α:=η*K^2/p
    let β:=η*U^2/p
    let δ:=16*W*η
    let r:=sqrt p
    α*β≤η ∧ ∀g,hurwitzPositiveBump α β η g≠0 →
      HurwitzRowPerturbation (K/r) (2*H/r) δ g ∧ HurwitzRowPerturbation (V/r) (2*U/r) δ g:=by
  intro α β δ r
  have rp:0<r:=sqrt_pos.mpr pp
  have hp:=kp.trans_le kh
  have vp:=up.trans_le uv
  have wp:=zero_lt_one.trans_le w1
  have ax:0<α:=by dsimp only [α];positivity
  have bx:0<β:=by dsimp only [β];positivity
  have aa:α≤η:=by change η*K^2/p≤η;rw [div_le_iff₀ pp];gcongr
  have bb:β≤η:=by change η*U^2/p≤η;rw [div_le_iff₀ pp];gcongr
  have ab:α*β≤η:= (mul_le_mul aa (show β≤1 by linarith) bx.le ep.le).trans_eq (mul_one _)
  have margin : 4*η≤δ:=by dsimp only [δ];nlinarith only [le_mul_of_one_le_left ep.le w1,ep]
  have e1:η≤δ:=by linarith only [margin,ep]
  have e2:2*η≤δ:=by linarith only [margin,ep]
  have long {h k:ℝ} (k0:0<k) (hv:h*k≤4*W*p):
      2*h/r*(η*k^2/p)≤k/r*δ:=by
    apply (mul_le_mul_iff_left₀ (mul_pos rp pp)).mp
    calc
      _=2*(h*k)*η*k:=by field_simp [rp.ne',pp.ne']
      _≤2*(4*W*p)*η*k:=by gcongr
      _≤k/r*δ*(r*p):=by
        dsimp only [δ]
        have e:0≤W*p*η*k:=by positivity
        rw [show k/r*(16*W*η)*(r*p)=16*W*p*η*k by field_simp [rp.ne']]
        linarith only [e]
  have tiny {h k σ:ℝ} (kk:0≤k) (hbig:k≤h) (hp:0≤h) (ss:0≤σ) (sc:σ≤η):
      k/r*σ≤2*h/r*δ ∧ 2*k/r*σ≤h/r*δ:=by
    have zb:0≤δ:=by dsimp [δ];positivity
    have dd:2*η≤δ:=e2
    constructor
    · gcongr
      · linarith
      · exact sc.trans e1
    · calc
        _=(k/r)*(2*σ):=by ring
        _≤(h/r)*δ:=by gcongr;linarith
  refine ⟨ab,fun g ng=>⟨?_,?_⟩⟩
  · exact hurwitz_bump_row_perturbation (by positivity) (by positivity) ax bx ep sm ab margin (long kp hk)
      (tiny kp.le kh hp.le bx.le bb).1 ng
  · apply hurwitz_bump_row_perturbation (by positivity) (by positivity) ax bx ep sm ab margin
      (tiny up.le uv vp.le ax.le aa).2 _ ng
    have zz:=long up vu
    change 2*V/r*β≤U/r*δ at zz
    calc
      V/r*β≤2*V/r*β:=by gcongr;linarith
      _≤U/r*δ:=zz
      _≤2*U/r*δ:=by gcongr;linarith

theorem hurwitz_hecke_narrow_perturbation {j p:ℕ} [Fact p.Prime] {B:ℝ} (b0:0≤B)
    {i:HurwitzFkmGridIndex} (hi:i∈hurwitzNarrowHighCloseGrid j B p) {η:ℝ} (ep:0<η) (eh:η≤1/2):
    let w:=(1+log (p:ℝ))^(2*j)
    let H:=hurwitzGridLong i.1;let K:=hurwitzGridShort i.1
    let V:=hurwitzGridLong i.2;let U:=hurwitzGridShort i.2
    let α:=η*K^2/p;let β:=η*U^2/p;let δ:=16*w*η
    let r:=sqrt (p:ℝ)
    α*β≤η ∧ ∀g,hurwitzPositiveBump α β η g≠0 →
      HurwitzRowPerturbation (K/r) (2*H/r) δ g ∧ HurwitzRowPerturbation (V/r) (2*U/r) δ g:=by
  intro w H K V U α β δ r
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have l1:1≤1+log (p:ℝ):=by linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have w1:1≤w:=one_le_pow₀ l1
  obtain ⟨_,ord,x,y,_,_⟩:=hurwitz_hecke_narrow_geometry hi
  have lt (z:ℕ×ℕ) (l:HurwitzNarrowShort p B z):hurwitzGridShort z^2≤p:=by
    have e:=le_mul_of_one_le_right (show 0≤hurwitzGridShort z by positivity) (one_le_rpow l1 b0)
    have ss:=e.trans l
    exact ((sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mpr ss).trans_eq (sq_sqrt pp.le)
  obtain ⟨_,xcut,ycut⟩:=mem_filter.mp (mem_filter.mp hi).1
  exact hurwitz_hecke_opposite_row_perturbation pp (by positivity) (by positivity)
    (by change ((2^i.1.2:ℕ):ℝ)≤((2^i.1.1:ℕ):ℝ);exact_mod_cast (show (2:ℕ)^i.1.2≤2^i.1.1 by omega))
    (by change ((2^i.2.2:ℕ):ℝ)≤((2^i.2.1:ℕ):ℝ);exact_mod_cast (show (2:ℕ)^i.2.2≤2^i.2.1 by omega))
    w1 ((div_le_iff₀ pp).mp x.2) ((div_le_iff₀ pp).mp y.2) (lt _ xcut) (lt _ ycut) ep eh

end YoungWu
end

-- HeckeNarrowRowMap
section
open Real Set MeasureTheory
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzHeckeCompactRow (B:ℝ) (b t:Bool) (z:ℝ×ℝ):ℂ:=
  let y:=if b then -z.2 else z.2
  if z.1∈Ioc B (2*B) ∧ y∈Ioc 1 2 then conj (hurwitzNormalizedSignedProfile t (z.1*y)) else 0

private theorem interval_scale {s:ℝ} (sp:0<s) (r A:ℝ):
    r*s∈Ioc (A*s) (2*(A*s)) ↔ A<r ∧ r≤2*A:=by
  rw [←mul_assoc];exact and_congr (mul_lt_mul_iff_left₀ sp) (mul_le_mul_iff_left₀ sp)

private theorem interval_unit {s:ℝ} (sp:0<s) (r:ℝ):
    r/s∈Ioc 1 2 ↔ s<r ∧ r≤2*s:=by
  change 1<r/s ∧ r/s≤2 ↔ _
  rw [lt_div_iff₀ sp,div_le_iff₀ sp,one_mul]

theorem hurwitz_hecke_narrow_row_map {p H K V U:ℕ} (pp:0<p) (kp:0<K) (up:0<U) (s t b:Bool):
    let A:=(H:ℝ)*K/p
    let B:=(V:ℝ)*U/p
    let T:=(p:ℝ)/((K:ℝ)*U)
    let d:=(U:ℝ)/sqrt p
    hurwitzHeckeFirstTest p H K s=(hurwitzOppositePlaneRow T A (2*A) (Ioc 1 2) s) ∘ hurwitzHeckePlaneDilation d ∧
    hurwitzHeckeSecondTest p V U b t=(hurwitzHeckeCompactRow B b t) ∘ hurwitzHeckePlaneDilation d:=by
  intro A B T d
  have P:0<(p:ℝ):=by exact_mod_cast pp
  have k:0<(K:ℝ):=by exact_mod_cast kp
  have u:0<(U:ℝ):=by exact_mod_cast up
  let r:=sqrt (p:ℝ)
  have rp:0<r:=sqrt_pos.mpr P
  have rr:r^2=(p:ℝ):=Real.sq_sqrt P.le
  have tpos:0<T:=by dsimp only [T];positivity
  have dx (x:ℝ):T*(x*d)=x*r/K:=by dsimp only [T,d];change (p:ℝ)/((K:ℝ)*U)*(x*((U:ℝ)/r))=x*r/K;field_simp;linear_combination -x*rr
  have dy (y:ℝ):(y/d)/T=(y*r)*((K:ℝ)/p):=by dsimp only [T,d];change (y/((U:ℝ)/r))/((p:ℝ)/((K:ℝ)*U))=(y*r)*((K:ℝ)/p);field_simp
  have ex (x:ℝ):x*d=(x*r)*((U:ℝ)/p):=by change x*((U:ℝ)/r)=(x*r)*((U:ℝ)/p);field_simp;linear_combination -x*rr
  have ey (y:ℝ):y/d=y*r/U:=by change y/((U:ℝ)/r)=y*r/U;field_simp
  have same (x y:ℝ): (y*r)*(x*r)/(p:ℝ)=x*y:=by field_simp;linear_combination (x*y)*rr
  have AA:A=(H:ℝ)*((K:ℝ)/p):=by dsimp only [A];ring
  have BB:B=(V:ℝ)*((U:ℝ)/p):=by dsimp only [B];ring
  constructor
  · funext z
    let x:=z.1;let y:=z.2
    change (if (H:ℝ)<y*r ∧ y*r≤((2*H:ℕ):ℝ) ∧ (K:ℝ)<x*r ∧ x*r≤((2*K:ℕ):ℝ)
      then hurwitzNormalizedSignedProfile s ((y*r)*(x*r)/(p:ℝ)) else 0)=
      (Ioc (1:ℝ) 2).indicator (fun v=>if (y/d)/T∈Ioc A (2*A) then hurwitzNormalizedSignedProfile s (v*((y/d)/T)) else 0) (T*(x*d))
    rw [dx,dy,AA]
    have w:(x*r/K)*((y*r)*((K:ℝ)/p))=x*y:=by field_simp;linear_combination x*y*rr
    push_cast;rw [same]
    by_cases c:x*r/K∈Ioc 1 2
    · rw [indicator_of_mem c,w]
      simp only [interval_scale (div_pos k P)]
      have ci:=(interval_unit k _).mp c
      simp only [ci.1,ci.2,and_self,and_true]
    · rw [indicator_of_notMem c]
      apply ite_eq_right;intro h;exact c ((interval_unit k _).mpr h.2.2)
  · funext z
    let x:=z.1;let y:=if b then -z.2 else z.2
    have sg:(if b then -(z.2/d) else z.2/d)=y/d:=by cases b <;> simp [y,neg_div]
    change (if (U:ℝ)<y*r ∧ y*r≤((2*U:ℕ):ℝ) ∧ (V:ℝ)<x*r ∧ x*r≤((2*V:ℕ):ℝ)
      then conj (hurwitzNormalizedSignedProfile t ((y*r)*(x*r)/(p:ℝ))) else 0)=
      if x*d∈Ioc B (2*B) ∧ (if b then -(z.2/d) else z.2/d)∈Ioc 1 2 then
        conj (hurwitzNormalizedSignedProfile t ((x*d)*(if b then -(z.2/d) else z.2/d))) else 0
    rw [sg,ex,ey,BB,same]
    simp only [interval_scale (div_pos u P),interval_unit u]
    have w: (x*r*((U:ℝ)/p))*(y*r/U)=x*y:=by field_simp;linear_combination x*y*rr
    rw [w];push_cast
    congr 1;apply propext;tauto

theorem hurwitz_hecke_narrow_haar_map {p H K V U:ℕ} (pp:0<p) (kp:0<K) (up:0<U) (s t b:Bool):
    let A:=(H:ℝ)*K/p
    let B:=(V:ℝ)*U/p
    let T:=(p:ℝ)/((K:ℝ)*U)
    hurwitzPrimitiveCovariance (hurwitzHeckeFirstTest p H K s) (hurwitzHeckeSecondTest p V U b t)=
    hurwitzPrimitiveCovariance (hurwitzHeckeCompactRow B b t) (hurwitzOppositePlaneRow T A (2*A) (Ioc 1 2) s):=by
  intro A B T
  obtain ⟨ha,hb⟩:=hurwitz_hecke_narrow_row_map (H:=H) (V:=V) pp kp up s t b
  rw [ha,hb,hurwitz_hecke_covariance_dilation _ _ _ (div_pos (Nat.cast_pos.mpr up) (sqrt_pos.mpr (Nat.cast_pos.mpr pp)))]
  unfold hurwitzPrimitiveCovariance
  congr 1
  · apply integral_congr_ae;exact Filter.Eventually.of_forall (fun _=>mul_comm ..)
  · exact mul_comm ..

end YoungWu
end

-- HeckeNarrowHaar
section
open Real Set MeasureTheory
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzHeckeGridHaar (p:ℕ) (i:HurwitzFkmGridIndex) (s t:Bool):ℂ:=
  hurwitzPrimitiveCovariance (hurwitzHeckeFirstTest p (2^i.1.1) (2^i.1.2) s)
    (hurwitzHeckeSecondTest p (2^i.2.1) (2^i.2.2) (s.xor t) t)

private theorem compact_data {Q B:ℝ} (q2:2≤Q) (bl:1/Q≤B) (bu:2*B≤Q) (b t:Bool):
    Measurable (hurwitzHeckeCompactRow B b t) ∧
    (∀z,hurwitzHeckeCompactRow B b t z≠0→z.1∈Set.Icc (1/Q) Q ∧ |z.2|≤Q) ∧
    ∀{Z:ℝ},0≤Z → (∀{v:ℝ},0<v→‖hurwitzNormalizedSignedProfile t v‖≤Z*v^(-(3/4):ℝ)) →
      ∀z,‖hurwitzHeckeCompactRow B b t z‖≤Z*Q:=by
  let Y:=fun z:ℝ×ℝ=>if b then -z.2 else z.2
  have ym:Measurable Y:=by cases b <;> simp only [Y,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  let S:=(Prod.fst ⁻¹' Ioc B (2*B))∩(Y ⁻¹' Ioc 1 2)
  have sm:MeasurableSet S:=(measurable_fst measurableSet_Ioc).inter (ym measurableSet_Ioc)
  let G:=fun z:ℝ×ℝ=>conj (hurwitzNormalizedSignedProfile t (z.1*Y z))
  have eq:hurwitzHeckeCompactRow B b t=S.indicator G:=by
    funext z;by_cases h:z∈S
    · rw [indicator_of_mem h];exact ite_eq_left h
    · rw [indicator_of_notMem h];exact ite_eq_right h
  have qp:0<Q:=by linarith
  have sup (z) (hs:z∈S):z.1∈Set.Icc (1/Q) Q ∧ |z.2|≤Q:=by
    obtain ⟨a,c⟩:=hs
    change z.1∈Ioc B (2*B) at a;change Y z∈Ioc 1 2 at c
    have e:|z.2|=Y z:=by
      have yp:0<Y z:=zero_lt_one.trans c.1
      rw [←abs_of_pos yp];cases b <;> simp [Y]
    exact ⟨⟨bl.trans a.1.le,a.2.trans bu⟩,e ▸ c.2.trans q2⟩
  rw [eq]
  refine ⟨(Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable t).comp (measurable_fst.mul ym))).indicator sm,
    fun z nz=>sup z (by by_contra out;exact nz (indicator_of_notMem out _)),?_⟩
  intro Z z0 cap z
  by_cases ins:z∈S
  · rw [indicator_of_mem ins,RCLike.norm_conj]
    have sc:=sup z ins
    have yp:1<Y z:=ins.2.1
    have x0:0<z.1:=(one_div_pos.mpr qp).trans_le sc.1.1
    have den:1/Q≤z.1*Y z:=sc.1.1.trans (le_mul_of_one_le_right x0.le yp.le)
    have vol: (z.1*Y z)^(-(3/4):ℝ)≤Q:=by
      apply (rpow_le_rpow_of_nonpos (one_div_pos.mpr qp) den (by norm_num : -(3/4:ℝ)≤0)).trans
      rw [one_div,inv_rpow qp.le,rpow_neg qp.le,inv_inv]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show 1≤Q by linarith) (by norm_num : (3/4:ℝ)≤1)
    exact (cap (mul_pos x0 (zero_lt_one.trans yp))).trans (mul_le_mul_of_nonneg_left vol z0)
  · rw [indicator_of_notMem ins,norm_zero];positivity

theorem hurwitz_hecke_narrow_haar_cell :
    ∃C:ℝ,0≤C ∧ ∀ {p H K V U:ℕ},0<p→0<K→0<U→∀ (Q:ℝ),2≤Q →
    let A:=(H:ℝ)*K/p
    let B:=(V:ℝ)*U/p
    let T:=(p:ℝ)/((K:ℝ)*U)
    1/Q≤A→2*A≤Q→1/Q≤B→2*B≤Q→2*Q^2≤T→∀s t:Bool,
    ‖hurwitzPrimitiveCovariance (hurwitzHeckeFirstTest p H K s) (hurwitzHeckeSecondTest p V U (s.xor t) t)‖≤
      C*Q^10/sqrt T:=by
  obtain ⟨D,d0,Haar⟩:=hurwitz_signed_covariance_polynomial
  obtain ⟨Z,z0,P⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  refine ⟨7*D*Z,by positivity,?_⟩
  intro p H K V U pp kp up Q q2 A B T al ah bl bh big s t
  have qp:0<Q:=by linarith
  have q1:1≤Q:=by linarith
  have tp:0<T:=(show 0<2*Q^2 by positivity).trans_le big
  have t1:1≤T:=by nlinarith only [big,one_le_pow₀ q1 (n:=2)]
  obtain ⟨meas,supp,bnd⟩:=compact_data q2 bl bh (s.xor t) t
  have box:(Ioc (1:ℝ) 2)⊆Icc (1/Q) Q:=fun x h=>⟨((div_le_one qp).mpr q1).trans h.1.le,h.2.trans q2⟩
  let f:=hurwitzHeckeCompactRow B (s.xor t) t
  have eval:=Haar q1 big al (by linarith only [al,one_div_pos.mpr qp]) ah (mul_nonneg z0 qp.le)
    (Ioc 1 2) measurableSet_Ioc box (fun x y=>f (x,y)) meas
    (fun x y=>bnd z0 (fun h=>(P t h).2.1) (x,y)) (fun x y=>supp (x,y)) s false
  rw [hurwitz_hecke_narrow_haar_map pp kp up]
  apply eval.trans
  have rt:0<sqrt T:=sqrt_pos.mpr tp
  have r1:1 ≤ sqrt T:=by simpa using sqrt_le_sqrt t1
  have logb:3+log (2*T*Q^2)≤7*Q*sqrt T:=by
    have h:=log_le_rpow_div (by positivity : 0≤2*T*Q^2) (by norm_num : 0<(1/2:ℝ))
    rw [←sqrt_eq_rpow,sqrt_mul (by positivity),sqrt_mul (by norm_num),sqrt_sq qp.le] at h
    have two:sqrt 2≤2:=by rw [sqrt_le_iff];norm_num
    have qq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right two rt.le) qp.le
    have ge:=one_le_mul_of_one_le_of_one_le q1 r1
    nlinarith only [h,qq,ge]
  change D*(Z*Q)*Q^8*(3+log (2*T*Q^2))/T≤_
  calc
    _ ≤ D*(Z*Q)*Q^8*(7*Q*sqrt T)/T:=by gcongr
    _ = (7*D*Z*Q^10)*(sqrt T/T):=by ring
    _ = _:=by rw [Real.sqrt_div_self];ring

end YoungWu
end

-- HeckeNarrowSummation
section
open Real Finset
open scoped Classical
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

theorem hurwitz_hecke_narrow_haar_grid :
    ∃C:ℝ,0≤C ∧ ∀ (j p:ℕ) [Fact p.Prime] {B:ℝ},(20*j+20:ℕ)≤B →
    ∀ (I:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),I⊆hurwitzNarrowHighCloseGrid j B p →
      ∑i∈I,‖hurwitzHeckeGridHaar p i (s i) (t i)‖≤C:=by
  obtain ⟨C,c0,cell⟩:=hurwitz_hecke_narrow_haar_cell
  let D:=(1+1/log 2)^4
  have d0:0≤D:=by dsimp only [D];positivity
  refine ⟨D*C*16^10,by positivity,?_⟩
  intro j p _ B hb I s t sub
  let L:=1+log (p:ℝ)
  let W:=L^(2*j)
  let Q:=16*W
  have p2:2≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).two_le
  have l0:(3/2:ℝ)≤L:=by
    have h:=Real.log_le_log (show (0:ℝ)<2 by norm_num) p2
    dsimp only [L];linarith only [h,Real.log_two_gt_d9]
  have l1:1≤L:=by linarith
  have lp:0<L:=zero_lt_one.trans_le l1
  have w1:1≤W:=one_le_pow₀ l1
  have q2:2≤Q:=by dsimp only [Q];linarith
  have qp:0<Q:=by linarith
  have base:L^(20*j+20)≤L^B:=by
    rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le l1 hb
  have wide:32*W≤L^B:=by
    have hh:32≤L^20:=by
      exact (by norm_num : (32:ℝ)≤(3/2)^20).trans (pow_le_pow_left₀ (by norm_num) l0 20)
    have ww:W≤L^(20*j):=pow_le_pow_right₀ l1 (by omega)
    apply le_trans _ base
    rw [pow_add]
    exact (mul_le_mul hh ww (by dsimp only [W];positivity) (by positivity)).trans_eq (mul_comm ..)
  have main:L^(4+20*j)≤L^B:=(pow_le_pow_right₀ l1 (show 4+20*j≤20*j+20 by omega)).trans base
  have total (i:HurwitzFkmGridIndex) (hi:i∈I):‖hurwitzHeckeGridHaar p i (s i) (t i)‖≤C*Q^10/(L^B):=by
    obtain ⟨_,_,a,b,_,tt⟩:=hurwitz_hecke_narrow_geometry (sub hi)
    let T:=hurwitzGridFlowTime p i
    have one:0<(L^B):=rpow_pos_of_pos lp _
    have time:(L^B)^2≤T:=by rw [←Real.rpow_mul_natCast lp.le,show B*(2:ℕ)=2*B by ring];exact tt.1
    have big:2*Q^2≤T:=by
      apply le_trans _ time
      have many:=sq_le_sq₀ (show 0≤32*W by positivity) one.le |>.mpr wide
      dsimp only [Q];nlinarith only [many,sq_nonneg W]
    have area (A:ℝ) (al:1/(16*W)≤A) (ah:A≤4*W):1/Q≤A ∧ 2*A≤Q:=by
      exact ⟨al,by dsimp only [Q];linarith⟩
    obtain ⟨a1,a2⟩:=area _ a.1 a.2;obtain ⟨b1,b2⟩:=area _ b.1 b.2
    have cost:=cell (Fact.out:p.Prime).pos (show 0<2^i.1.2 by positivity) (show 0<2^i.2.2 by positivity)
      Q q2 a1 a2 b1 b2 big (s i) (t i)
    exact cost.trans (div_le_div_of_nonneg_left (by positivity) one ((Real.le_sqrt one.le (show 0≤T from (sq_nonneg _).trans time)).mpr time))
  apply (sum_le_sum total).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hurwitz_hecke_narrow_grid_card I sub) (by positivity : 0≤C*Q^10/L^B)).trans
  change D*L^4*(C*(16*L^(2*j))^10/L^B)≤_
  rw [←mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos lp _)]
  calc
    _ = (D*C*16^10)*L^(4+20*j):=by
      rw [mul_pow,←pow_mul,pow_add,show 2*j*10=20*j by omega];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left main (by positivity)

theorem hurwitz_hecke_narrow_grid_loss (A:ℕ) {δ:ℝ} (dp:0<δ):
    ∃D:ℝ,0≤D ∧ ∀ (j p:ℕ) [Fact p.Prime] (B:ℝ) (I:Finset HurwitzFkmGridIndex)
    {C:ℝ},0≤C→I⊆hurwitzNarrowHighCloseGrid j B p→∀f:HurwitzFkmGridIndex→ℂ,
    (∀i∈I,‖f i‖≤C*(1+log (p:ℝ))^A*(p:ℝ)^(-δ)) →
    (∑i∈I,‖f i‖)≤D*C*(p:ℝ)^(-δ/2):=by
  obtain ⟨Z,z0,logb⟩:=polylog_loss (4+A) (show 0<δ/2 by linarith)
  let d:=(1+1/log 2)^4
  have d0:0≤d:=by dsimp only [d];positivity
  refine ⟨d*Z,by positivity,?_⟩
  intro j p _ B I C c0 sub f est
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have l0:0≤1+log (p:ℝ):=by linarith only [log_nonneg p1]
  apply (sum_le_sum est).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hurwitz_hecke_narrow_grid_card I sub) (by positivity : 0≤C*(1+log (p:ℝ))^A*(p:ℝ)^(-δ))).trans
  calc
    _ = d*C*(1+log (p:ℝ))^(4+A)*(p:ℝ)^(-δ):=by dsimp only [d];rw [pow_add];ring
    _ ≤ d*C*(Z*(p:ℝ)^(δ/2))*(p:ℝ)^(-δ):=by gcongr;exact logb p1
    _ = _:=by rw [show -δ/2=δ/2+(-δ) by ring,rpow_add pp];ring

end YoungWu
end

-- HeckeNarrowTransfer
section
open Real Finset Filter
open scoped Classical Topology
namespace YoungWu
open private prime_log prime_event from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

def HurwitzNarrowHeckeCellSaving:Prop:=
  ∀j:ℕ,6≤j →
    let B:ℝ:=((20*j+20:ℕ):ℝ)
    ∃(A:ℕ) (δ C:ℝ) (N:ℕ),0<δ ∧ 0≤C ∧ ∀(p:ℕ) [Fact p.Prime],N≤p →
      ∀i∈hurwitzNarrowHighCloseGrid j B p,∀s t:Bool,
      ‖hurwitzHeckeGridCovariance p i s t-hurwitzHeckeGridHaar p i s t‖≤C*(1+log (p:ℝ))^A*(p:ℝ)^(-δ)

theorem hurwitz_true_opposite_of_hecke_cells (physical:HurwitzNarrowHeckeCellSaving):
    ∃D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] (s t:Bool),
    ‖hurwitzTrueOppositeMass p s t‖≤D*(1+log (p:ℝ))^(3/4:ℝ):=by
  obtain ⟨j,j6,edge⟩:=hurwitz_true_narrow_high_close
  let B:ℝ:=((20*j+20:ℕ):ℝ)
  have bp:0≤B:=by dsimp only [B];positivity
  obtain ⟨E,e0,recon⟩:=edge bp
  obtain ⟨A,δ,C,N,dp,c0,bound⟩:=physical j j6
  obtain ⟨U,u0,finite⟩:=hurwitz_hecke_narrow_covariance_replacement
  obtain ⟨V,v0,haar⟩:=hurwitz_hecke_narrow_haar_grid
  obtain ⟨G,g0,save⟩:=hurwitz_hecke_narrow_grid_loss A dp
  obtain ⟨W,w0,logs⟩:=polylog_loss (4+2*j) (show (0:ℝ)<1/2 by norm_num)
  let small:=∑n∈range N,∑a:Bool,∑b:Bool,‖hurwitzTrueOppositeMass n a b‖
  have small0:0 ≤ small:=by dsimp only [small];positivity
  let D:=E+U*W+G*C+V+small
  have d0:0≤D:=by dsimp only [D];positivity
  refine ⟨D,d0,?_⟩
  intro p _ s t
  let L:=1+log (p:ℝ)
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1:1≤L:=by dsimp only [L];linarith only [log_nonneg p1]
  have power:1≤L^(3/4:ℝ):=one_le_rpow l1 (by norm_num)
  by_cases large:N≤p
  · let I:=hurwitzNarrowHighCloseGrid j B p
    let F:=fun i=>hurwitzFiniteOppositeGridValue p i s t
    let M:=fun i=>hurwitzHeckeGridCovariance p i s t
    let H:=fun i=>hurwitzHeckeGridHaar p i s t
    have m:=finite j p B I (fun _=>s) (fun _=>t) (Subset.rfl)
    have first:∑i∈I,‖F i-M i‖≤U*W:=by
      apply m.trans
      calc
        U*L^(4+2*j)*(p:ℝ)^(-(1/2):ℝ)≤U*(W*(p:ℝ)^(1/2:ℝ))*(p:ℝ)^(-(1/2):ℝ):=by gcongr;exact logs p1
        _ = U*W:=by rw [rpow_neg pp.le];field_simp
    have middle:∑i∈I,‖M i-H i‖≤G*C:=by
      apply (save j p B I c0 (Subset.rfl) (fun i=>M i-H i) (fun i hi=>bound p large i hi s t)).trans
      exact mul_le_of_le_one_right (mul_nonneg g0 c0) (rpow_le_one_of_one_le_of_nonpos p1 (by linarith))
    have last:∑i∈I,‖H i‖≤V:=haar j p (B:=B) le_rfl I (fun _=>s) (fun _=>t) (Subset.rfl)
    have all:‖∑i∈I,F i‖≤U*W+G*C+V:=by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑i∈I,(‖F i-M i‖+‖M i-H i‖+‖H i‖):=by
          apply sum_le_sum;intro i _;conv_lhs => rw [show F i=(F i-M i)+(M i-H i)+H i by abel]
          exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
        _ = _:=by simp only [sum_add_distrib]
        _ ≤ _:=add_le_add (add_le_add first middle) last
    have narrow:‖hurwitzNarrowHighCloseMass j B p s t‖≤U*W+G*C+V:=by
      simpa only [hurwitzNarrowHighCloseMass,dite_eq_left (Fact.out:p.Prime)] using all
    have comb:=norm_add_le (hurwitzTrueOppositeMass p s t-hurwitzNarrowHighCloseMass j B p s t) (hurwitzNarrowHighCloseMass j B p s t)
    rw [sub_add_cancel] at comb
    apply comb.trans ((add_le_add (recon p s t) narrow).trans ?_)
    change E*L^(3/4:ℝ)+(U*W+G*C+V)≤D*L^(3/4:ℝ)
    dsimp only [D]
    nlinarith only [le_mul_of_one_le_right (show 0≤U*W+G*C+V by positivity) power,
      mul_nonneg small0 (zero_le_one.trans power)]
  · have one:‖hurwitzTrueOppositeMass p s t‖ ≤ small:=by
      calc
        _ ≤ ∑b:Bool,‖hurwitzTrueOppositeMass p s b‖:=single_le_sum (fun _ _=>norm_nonneg _) (mem_univ t)
        _ ≤ ∑a:Bool,∑b:Bool,‖hurwitzTrueOppositeMass p a b‖:=single_le_sum (f:=fun a=>∑b:Bool,‖hurwitzTrueOppositeMass p a b‖) (fun _ _=>by positivity) (mem_univ s)
        _ ≤ small:=single_le_sum (f:=fun n=>∑a:Bool,∑b:Bool,‖hurwitzTrueOppositeMass n a b‖) (fun _ _=>by positivity) (mem_range.mpr (lt_of_not_ge large))
    exact one.trans ((by dsimp only [D];nlinarith only [mul_nonneg u0 w0,mul_nonneg g0 c0,e0,v0] : small≤D).trans (le_mul_of_one_le_right d0 power))

theorem hurwitz_wu_linear_of_hecke_cells (physical:HurwitzNarrowHeckeCellSaving):
    (∃D:ℝ,0≤D ∧ ∀ (p:ℕ) [Fact p.Prime] (s t:Bool),
      ‖hurwitzTrueOppositeMass p s t‖≤D*(1+log (p:ℝ))^(3/4:ℝ)) ∧
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re):=by
  have realBound:=hurwitz_true_opposite_of_hecke_cells physical
  refine ⟨realBound,hurwitz_wu_linear_iff_opposite_complex.mpr ?_⟩
  obtain ⟨D,d0,H⟩:=realBound
  have either (s t:Bool):Tendsto (fun p:ℕ=>hurwitzTrueOppositeMass p s t/(log (p:ℝ):ℂ))
      hurwitzPrimeConductorFilter (𝓝 0):=by
    let C:=D*(2:ℝ)^(3/4:ℝ)
    have decay:=(tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp prime_log
    apply squeeze_zero_norm' (a:=fun p:ℕ=>C*(log (p:ℝ))^(-(1/4):ℝ)) _ (by simpa only [Function.comp_def,mul_zero] using decay.const_mul C)
    filter_upwards [prime_event,prime_log.eventually_ge_atTop 1] with p hp lp
    let _ : Fact p.Prime:=⟨hp.1⟩
    have pos:=zero_lt_one.trans_le lp
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    have z:=rpow_le_rpow (show 0≤1+log (p:ℝ) by linarith) (show 1+log (p:ℝ)≤2*log p by linarith) (show (0:ℝ)≤3/4 by norm_num)
    apply (div_le_div_of_nonneg_right ((H p s t).trans (mul_le_mul_of_nonneg_left z d0)) pos.le).trans_eq
    rw [mul_rpow (by norm_num) pos.le,show -(1/4:ℝ)=3/4-1 by norm_num,rpow_sub pos,rpow_one];ring
  have a:=(((either false false).add (either true true)).add (either false true)).add (either true false)
  simp only [add_zero] at a
  apply a.congr;intro p;dsimp only [hurwitzFourSignMass];ring

end YoungWu
end

-- HeckeMarginalCorrection
section
open Real MeasureTheory
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu
open private mean_cap from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial

noncomputable def hurwitzUsualHeckeCovariance (p:ℕ) [Fact p.Prime] (f h:(ℝ×ℝ)→ℂ):ℂ:=
  let F:=hurwitzPrimitiveSiegel f
  let G:=hurwitzPrimitiveSiegel h
  let Q:=fun ψ=>hurwitzHeckeComplexAverage p ψ 1
  Q (fun g=>F g*G g)-Q F*Q G

theorem hurwitz_hecke_marginal_correction (p:ℕ) [Fact p.Prime] (f h:(ℝ×ℝ)→ℂ)
    {A B:ℝ} (a:∀g,‖hurwitzPrimitiveSiegel f g‖≤A) (b:∀g,‖hurwitzPrimitiveSiegel h g‖≤B):
    ‖hurwitzHeckeFiniteCovariance p f h-hurwitzUsualHeckeCovariance p f h‖≤8*A*B/p:=by
  let F:=hurwitzPrimitiveSiegel f
  let G:=hurwitzPrimitiveSiegel h
  let Q:=fun ψ=>hurwitzHeckeComplexAverage p ψ 1
  let z:=Q (fun g=>F g*G g)
  let x:=Q F
  let y:=Q G
  have a0:0≤A:=(norm_nonneg _).trans (a 1)
  have b0:0≤B:=(norm_nonneg _).trans (b 1)
  have xb:‖x‖≤A:=mean_cap p F a
  have yb:‖y‖≤B:=mean_cap p G b
  have zb:‖z‖≤A*B:=mean_cap p _ (fun g=>by rw [norm_mul];exact mul_le_mul (a _) (b _) (norm_nonneg _) a0)
  have p2:2≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).two_le
  have p0:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have pm:(p:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_one)
  let m:ℝ:=(3*(p:ℝ)+1)/((p:ℝ)-1)
  have m0:0 ≤ m:=div_nonneg (by positivity) (by linarith)
  have m7:m≤7:=(div_le_iff₀ (by linarith)).mpr (by linarith)
  have e:hurwitzHeckeFiniteCovariance p f h-hurwitzUsualHeckeCovariance p f h=
      (z-(m:ℂ)*(x*y))/(p:ℂ):=by
    change (((p:ℂ)+1)/p)*(z-(((p:ℂ)+1)/((p:ℂ)-1))*x*y)-(z-x*y)=_
    dsimp only [m];push_cast;field_simp [p0,pm];ring
  rw [e,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  apply (norm_sub_le ..).trans;rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg m0]
  have e':‖x‖*‖y‖≤A*B:=mul_le_mul xb yb (norm_nonneg _) a0
  exact (add_le_add zb (mul_le_mul m7 e' (by positivity) (by norm_num))).trans_eq (by ring)
end YoungWu
end

-- HeckeActualCellSaving
section
open Real Finset MeasureTheory Filter
open scoped Classical ENNReal Topology YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_actual_narrow_cell_saving:HurwitzNarrowHeckeCellSaving:=by
  obtain ⟨C,c0,var⟩:=hurwitz_hecke_narrow_variance
  obtain ⟨D,d0,hard⟩:=hurwitz_hecke_hard_covariance
  obtain ⟨Z,z0,data⟩:=hurwitz_dyadic_comparison
  have lim:= (tendsto_rpow_neg_atTop (show 0<(1/2000:ℝ) by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,n0⟩:=eventually_atTop.mp (lim.eventually_lt_const (show (0:ℝ)<1/136 by norm_num))
  let C':=(8*Z^2+D*(6+sqrt C))*(16:ℝ)^8
  intro j _ B
  refine ⟨16*j,1/4000,C',N,by norm_num,by dsimp only [C'];positivity,?_⟩
  intro p _ pn i hi s t
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1:1≤1+log (p:ℝ):=by linarith only [log_nonneg p1]
  have b0:0≤B:=Nat.cast_nonneg _
  let W:=(1+log (p:ℝ))^(2*j)
  let P:=16*W
  let η:=(p:ℝ)^(-(1/2000):ℝ)
  let ε:=(p:ℝ)^(-(1/4000):ℝ)
  let H:ℕ:=2^i.1.1
  let K:ℕ:=2^i.1.2
  let V:ℕ:=2^i.2.1
  let U:ℕ:=2^i.2.2
  let α:=η*(K:ℝ)^2/p
  let β:=η*(U:ℝ)^2/p
  let κ:=hurwitzPositiveBump α β η
  have ηp:0<η:=rpow_pos_of_pos pp _
  have εp:0<ε:=rpow_pos_of_pos pp _
  have ε1:ε≤1:=rpow_le_one_of_one_le_of_nonpos p1 (by norm_num)
  have sm:η≤1/136:=(n0 p pn).le
  have W1:1≤W:=one_le_pow₀ l1
  have P1:1≤P:=by dsimp only [P];linarith
  have dpos:0≤P*η:=by positivity [P1.trans' zero_le_one]
  obtain ⟨ends,order,first,second,coords,_⟩:=hurwitz_hecke_narrow_geometry hi
  obtain ⟨sizes,v2,vs⟩:=var b0 hi sm
  obtain ⟨ap,bp,_,_,ab⟩:=sizes
  have pv:=hurwitz_hecke_narrow_perturbation b0 hi ηp (by linarith)
  have km:Measurable κ:=(hurwitz_real_bump_continuous ..).measurable.ennreal_ofReal
  have one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1:=hurwitz_real_bump_lmass ap bp ηp (by linarith) ab
  have hr (a b:ℝ) (lo:1/P≤a*b/(p:ℝ)) (up:a*b/(p:ℝ)≤4*W):
      (p:ℝ)/P≤a*b ∧ a*b≤p*P:=by
    constructor
    · calc
        _=(1/P)*(p:ℝ):=by ring
        _≤_ := (le_div_iff₀ pp).mp lo
    · apply ((div_le_iff₀ pp).mp up).trans
      dsimp only [P];nlinarith only [mul_nonneg (zero_le_one.trans W1) pp.le]
  obtain ⟨hl,hh⟩:=hr (H:ℝ) K first.1 first.2
  have y:=hr (V:ℝ) U second.1 second.2
  rw [mul_comm (V:ℝ) (U:ℝ)] at y
  have hp:0<H:=by dsimp only [H];positivity
  have kp:0<K:=by dsimp only [K];positivity
  have up:0<U:=by dsimp only [U];positivity
  have vp:0<V:=by dsimp only [V];positivity
  let f:=hurwitzHeckeDyadicHard p H K false s false
  let h:=hurwitzHeckeDyadicHard p U V (s.xor t) t true
  obtain ⟨a⟩:=data p H K hp kp ends.2.1 P1 εp ε1 hl hh false s false
  obtain ⟨b⟩:=data p U V up vp ends.2.2.1 P1 εp ε1 y.1 y.2 (s.xor t) t true
  have corr:=hurwitz_hecke_marginal_correction p f h a.hardCap b.hardCap
  have near:=hard p H K U V hp kp up vp ends.2.1 ends.2.2.1 P1 εp ε1 dpos hl hh y.1 y.2
    (s.xor t) s t κ km one pv.2 v2
  have ov:‖hurwitzHeckeGridCovariance p i s t-hurwitzHeckeGridHaar p i s t‖≤
      8*(Z*P^3)*(Z*P^3)/p+D*(P^6*(ε+1/(H:ℝ)+1/(K:ℝ)+1/(U:ℝ)+1/(V:ℝ)+sqrt (hurwitzHeckeFrameVariance p α β η))+P^7*(P*η)/ε):=by
    change ‖hurwitzHeckeFiniteCovariance p f h-hurwitzPrimitiveCovariance f h‖≤_
    apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzUsualHeckeCovariance p f h) _).trans
    apply add_le_add corr
    simpa only [hurwitzUsualHeckeCovariance,hurwitzHeckeFrameVariance,f,h,κ,one_div,mul_div_assoc] using near
  have kh:(K:ℝ)≤H:=by exact_mod_cast (show K≤H by have h:2*K≤H:=order.1;omega)
  have uv:(U:ℝ)≤V:=by exact_mod_cast (show U≤V by have h:2*U≤V:=order.2;omega)
  apply ov.trans
  apply (hurwitz_narrow_cost p1 P1 c0 d0 z0 coords.1 coords.2 kh uv vs).trans_eq
  change (8*Z^2+D*(6+sqrt C))*(16*(1+log (p:ℝ))^(2*j))^8*ε=_
  rw [hurwitz_narrow_radial_power];dsimp only [C',ε];ring

end YoungWu
end

-- HeckeConstantCriterion
section
open Real Filter Polynomial
open scoped Topology
namespace YoungWu
open private prime_log prime_event from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition

private theorem upper_four:
    hurwitzExactDiagonalCoefficients 4=1/(2*π^2):=by
  rw [←hurwitz_diagonal_model_four]
  simp [hurwitzExactDiagonalCoefficients,hurwitzDiagonalModelCoeffs,hurwitzExactParityCoefficients,
    hurwitzParityTransitionCoefficients]

private theorem polynomial_lim {Q:ℝ[X]} {c:ℝ}
    (h:Tendsto (fun p:ℕ=>Q.eval (log (p:ℝ))) hurwitzPrimeConductorFilter (𝓝 c)):
    ∀x:ℝ,Q.eval x=c:=by
  let _ : NeBot hurwitzPrimeConductorFilter:=hurwitz_prime_conductor_neBot
  have deg:Q.degree≤0:=by
    by_contra! pos
    have high:=(Q.abs_tendsto_atTop pos).comp prime_log
    exact not_tendsto_atTop_of_tendsto_nhds h.abs high
  have ee:=Q.eq_C_of_degree_le_zero deg
  have constant (x:ℝ):Q.eval x=Q.coeff 0:=by
    calc
      _=(Polynomial.C (Q.coeff 0)).eval x:=congrArg (fun P:ℝ[X]=>P.eval x) ee
      _=_:=Polynomial.eval_C
  have a:Tendsto (fun p:ℕ=>Q.eval (log (p:ℝ))) hurwitzPrimeConductorFilter (𝓝 (Q.coeff 0)):=by
    simpa only [constant] using (tendsto_const_nhds (x:=Q.coeff 0) (f:=hurwitzPrimeConductorFilter))
  exact fun x=>(constant x).trans (tendsto_nhds_unique a h)

noncomputable def hurwitzFourKnownTerms (p:ℕ):ℝ:=
  hurwitzUpperDiagonalPolynomial p+hurwitzWuCandidateLinear.re*log (p:ℝ)

theorem frozen_iff_hurwitz_constant_of_linear
    (linear:Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re)):
    frozen ↔ ∃c:ℝ,HurwitzPrimeError (fun p _=>centralMoment p-(hurwitzFourKnownTerms p+c)):=by
  rw [frozen_iff_central_estimate]
  constructor
  · rintro ⟨a,b,d,c,F⟩
    let Xp:=fun p:ℕ=>log (p:ℝ)
    let Q:ℝ[X]:=Polynomial.C (a-hurwitzExactDiagonalCoefficients 3)*Polynomial.X^2+
      Polynomial.C (b-hurwitzExactDiagonalCoefficients 2)*Polynomial.X+Polynomial.C d
    have algebra (p:ℕ):
        mainTerm a b d c p-hurwitzUpperDiagonalPolynomial p=Q.eval (Xp p)*Xp p+c:=by
      rw [hurwitz_upper_diagonal_polynomial,upper_four]
      simp [Q,mainTerm,Xp];ring
    obtain ⟨M,m0,bd⟩:=hurwitz_prime_error_bounded (F:HurwitzPrimeError (fun p _=>centralMoment p-mainTerm a b d c p))
    have err:Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-mainTerm a b d c p)/Xp p)
        hurwitzPrimeConductorFilter (𝓝 0):=by
      have lim:=(tendsto_inv_atTop_zero.comp prime_log).const_mul M
      apply squeeze_zero_norm' (a:=fun p:ℕ=>M*(Xp p)⁻¹) _ (by simpa only [Xp,Function.comp_def,mul_zero] using lim)
      filter_upwards [prime_event,prime_log.eventually_ge_atTop 1] with p f lp
      let _ : Fact p.Prime:=⟨f.1⟩
      have xp:0<Xp p:=zero_lt_one.trans_le lp
      rw [norm_eq_abs,abs_div,abs_of_pos xp,div_eq_mul_inv,hurwitzConductorMoment,dite_eq_left f.1]
      exact mul_le_mul_of_nonneg_right (bd p f.2) (inv_nonneg.mpr xp.le)
    have cc:Tendsto (fun p:ℕ=>c/Xp p) hurwitzPrimeConductorFilter (𝓝 0):=by
      simpa only [Xp,Function.comp_def,mul_zero,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp prime_log).const_mul c
    have lim:Tendsto (fun p:ℕ=>Q.eval (Xp p)) hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re):=by
      apply (show Tendsto _ _ (𝓝 hurwitzWuCandidateLinear.re) by simpa only [sub_zero] using (linear.sub err).sub cc).congr'
      filter_upwards [prime_log.eventually_ge_atTop 1] with p lp
      have xp:Xp p≠0:=(zero_lt_one.trans_le lp).ne'
      change (_-hurwitzUpperDiagonalPolynomial p)/Xp p-(_-mainTerm a b d c p)/Xp p-c/Xp p=_
      have alg:=algebra p
      field_simp [xp]
      linarith only [alg]
    have close:=polynomial_lim lim
    refine ⟨c,?_⟩
    have same (p:ℕ):mainTerm a b d c p=hurwitzFourKnownTerms p+c:=by
      have z:=algebra p;rw [close] at z;dsimp only [hurwitzFourKnownTerms,Xp] at *;linarith only [z]
    simpa only [HurwitzPrimeError,←same] using F
  · rintro ⟨c,H⟩
    refine ⟨hurwitzExactDiagonalCoefficients 3,hurwitzExactDiagonalCoefficients 2,hurwitzWuCandidateLinear.re,c,?_⟩
    have same (p:ℕ):
        mainTerm (hurwitzExactDiagonalCoefficients 3) (hurwitzExactDiagonalCoefficients 2) hurwitzWuCandidateLinear.re c p=
        hurwitzFourKnownTerms p+c:=by
      rw [hurwitzFourKnownTerms,hurwitz_upper_diagonal_polynomial,upper_four,mainTerm];ring
    simpa only [HurwitzPrimeError,same] using H

end YoungWu
end

-- ActualFourthCoefficient
section
open Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_actual_fourth_coefficient:
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re):=
  (hurwitz_wu_linear_of_hecke_cells hurwitz_actual_narrow_cell_saving).2

end YoungWu
end

-- FourDirectionConstant
section
open Real Filter Finset
open scoped Topology
namespace YoungWu
open private hz_prime_add hz_prime_sub from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzFourDirectionRemainder (p:ℕ):ℝ:=
  2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re+2*(hurwitzFourSignMass hurwitzTrueOppositeMass p).re-
    (hurwitzWuCandidateLinear.re-hurwitzExactDiagonalCoefficients 1)*log (p:ℝ)

theorem hurwitz_four_direction_constant_transfer : HurwitzPrimeError (fun p _=>
    centralMoment p-hurwitzFourKnownTerms p-
    (hurwitzExactDiagonalCoefficients 0+hurwitzFourDirectionRemainder p)):=by
  intro ε ep
  obtain ⟨C,cp,H⟩:=hurwitz_full_four_direction_transfer ε ep
  refine ⟨C,cp,fun p _ hp=>?_⟩
  convert H p hp using 2
  dsimp only [hurwitzFourKnownTerms,hurwitzUpperDiagonalPolynomial,hurwitzFourDirectionRemainder]
  ring

theorem hurwitz_constant_error_iff_directions (c:ℝ):
    HurwitzPrimeError (fun p _=>centralMoment p-(hurwitzFourKnownTerms p+c)) ↔
    HurwitzPrimeError (fun p _=>hurwitzFourDirectionRemainder p-(c-hurwitzExactDiagonalCoefficients 0)):=by
  constructor
  · intro h ε ep
    obtain ⟨C,cp,H⟩:=hz_prime_sub h hurwitz_four_direction_constant_transfer ε ep
    refine ⟨C,cp,fun p _ hp=>?_⟩
    convert H p hp using 2;dsimp only;ring
  · intro h ε ep
    obtain ⟨C,cp,H⟩:=hz_prime_add h hurwitz_four_direction_constant_transfer ε ep
    refine ⟨C,cp,fun p _ hp=>?_⟩
    convert H p hp using 2;dsimp only;ring

theorem frozen_iff_hurwitz_four_direction_constant_of_linear
    (linear:Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re)):
    frozen ↔ ∃c:ℝ,HurwitzPrimeError (fun p _=>hurwitzFourDirectionRemainder p-c):=by
  rw [frozen_iff_hurwitz_constant_of_linear linear]
  constructor
  · rintro ⟨c,H⟩;exact ⟨_,(hurwitz_constant_error_iff_directions c).mp H⟩
  · rintro ⟨c,H⟩;refine ⟨c+hurwitzExactDiagonalCoefficients 0,(hurwitz_constant_error_iff_directions _).mpr ?_⟩
    simpa only [add_sub_cancel_right] using H

end YoungWu
end

-- ActualDirectionConstant
section
namespace YoungWu

theorem hurwitz_frozen_iff_direction_constant :
    frozen ↔ ∃ c : ℝ, HurwitzPrimeError (fun p _ => hurwitzFourDirectionRemainder p - c) :=
  frozen_iff_hurwitz_four_direction_constant_of_linear hurwitz_actual_fourth_coefficient

end YoungWu
end

-- OrbitGainHaar
section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace YoungWu

set_option maxHeartbeats 600000 in
private noncomputable def rise : StieltjesFunction ℝ where
  toFun x := smoothTransition (8*x-9)
  mono' := fun _ _ h => smoothTransition.monotone (by linarith)
  right_continuous' := fun x => (smoothTransition.continuous.comp
    (show Continuous (fun y : ℝ => 8*y-9) by fun_prop)).continuousAt.continuousWithinAt

set_option maxHeartbeats 600000 in
noncomputable def hurwitzOrbitCutMeasure : Measure ℝ := rise.measure

set_option maxHeartbeats 600000 in
instance hurwitz_orbit_cut_probability : IsProbabilityMeasure hurwitzOrbitCutMeasure := by
  have lo : Tendsto rise atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (1:ℝ)] with x hx
    exact (smoothTransition.zero_of_nonpos (show 8*x-9 ≤ 0 by linarith)).symm
  have hi : Tendsto rise atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact (smoothTransition.one_of_one_le (show 1 ≤ 8*x-9 by linarith)).symm
  exact ⟨by rw [hurwitzOrbitCutMeasure,rise.measure_univ lo hi,sub_zero,ENNReal.ofReal_one]⟩

set_option maxHeartbeats 600000 in
noncomputable def hurwitzOrbitCut (x : ℝ) : ℝ := min (5/4) (max (9/8) x)

set_option maxHeartbeats 600000 in
theorem hurwitz_orbit_cut_mem (x : ℝ) : hurwitzOrbitCut x ∈ Icc (9/8:ℝ) (5/4) :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

set_option maxHeartbeats 600000 in
theorem hurwitz_orbit_cut_measurable : Measurable hurwitzOrbitCut := by
  unfold hurwitzOrbitCut; fun_prop

set_option maxHeartbeats 600000 in
private theorem cut_ae : ∀ᵐ x ∂hurwitzOrbitCutMeasure, hurwitzOrbitCut x=x := by
  have q : Ioc (9/8:ℝ) (5/4) ∈ ae hurwitzOrbitCutMeasure := by
    rw [mem_ae_iff_prob_eq_one measurableSet_Ioc,hurwitzOrbitCutMeasure,rise.measure_Ioc]
    change ENNReal.ofReal (smoothTransition (8*(5/4)-9) - smoothTransition (8*(9/8)-9)) = 1
    norm_num
  filter_upwards [q] with x hx
  rw [hurwitzOrbitCut,max_eq_right hx.1.le,min_eq_right hx.2]

set_option maxHeartbeats 600000 in
noncomputable def hurwitzOrbitSharpWindow (x u : ℝ) : ℂ :=
  if x ∈ Ioc (hurwitzOrbitCut u) ((6/5)*hurwitzOrbitCut u) then 1 else 0

set_option maxHeartbeats 600000 in
theorem hurwitz_orbit_window_average (x : ℝ) :
    (∫ u, hurwitzOrbitSharpWindow x u ∂hurwitzOrbitCutMeasure) = (hurwitzOrbitWindow x:ℂ) := by
  let A := Ico (x/(6/5)) x
  have same : hurwitzOrbitSharpWindow x =ᵐ[hurwitzOrbitCutMeasure] A.indicator (fun _ => (1:ℂ)) := by
    filter_upwards [cut_ae] with u hu
    have test : x ∈ Ioc u ((6/5)*u) ↔ u ∈ A := by
      change u<x ∧ x≤(6/5)*u ↔ x/(6/5)≤u ∧ u<x
      rw [div_le_iff₀ (show 0<(6/5:ℝ) by norm_num),mul_comm u (6/5),and_comm]
    rw [hurwitzOrbitSharpWindow,hu]
    by_cases hu' : u ∈ A
    · rw [ite_eq_left (test.mpr hu'),indicator_of_mem hu']
    · rw [ite_eq_right (mt test.mp hu'),indicator_of_notMem hu']
  have co : Continuous rise := smoothTransition.continuous.comp
    (show Continuous (fun y : ℝ => 8*y-9) by fun_prop)
  have eq (r : ℝ) : Function.leftLim rise r = rise r :=
    co.continuousAt.continuousWithinAt.leftLim_eq
  rw [integral_congr_ae same,integral_indicator (show MeasurableSet A from measurableSet_Ico),
    setIntegral_const,Measure.real,hurwitzOrbitCutMeasure,show A=Ico _ _ from rfl,
    rise.measure_Ico,eq,eq]
  change (ENNReal.ofReal (hurwitzOrbitWindow x)).toReal • (1:ℂ) = _
  rw [ENNReal.toReal_ofReal (hurwitz_orbit_window_bounds x).1,Complex.real_smul,mul_one]

end YoungWu

open Real MeasureTheory Set
open scoped Classical ComplexConjugate
namespace YoungWu

set_option maxHeartbeats 600000 in
private theorem packet_dilation {A B u : ℝ} (up : 0 < u) (b s c : Bool) :
    hurwitzOrbitPacket (A/u) (B*u) b s c =
      hurwitzOrbitPacket A B b s c ∘ hurwitzHeckePlaneDilation u := by
  funext z
  have eq : hurwitzOrbitCoordinates (A/u) (B*u) z =
      hurwitzOrbitCoordinates A B (hurwitzHeckePlaneDilation u z) := by
    apply Prod.ext
    · exact div_div_eq_mul_div z.1 A u
    · change z.2/(B*u)=z.2/u/B
      rw [div_div,mul_comm B u]
  simp only [hurwitzOrbitPacket,hurwitzOrbitScaledTest,eq,Function.comp_apply,
    show A/u*(B*u)=A*B by field_simp]

set_option maxHeartbeats 600000 in
private theorem orbit_covariance_comm (f g : HurwitzOrbitPlane → ℂ) :
    hurwitzPrimitiveCovariance f g = hurwitzPrimitiveCovariance g f := by
  unfold hurwitzPrimitiveCovariance
  exact congrArg₂ (·-·) (integral_congr_ae (Filter.Eventually.of_forall (fun _ => mul_comm ..)))
    (mul_comm ..)

set_option maxHeartbeats 600000 in
private theorem sharp_meas : Measurable (Function.uncurry hurwitzOrbitSharpWindow) := by
  have m : Measurable (fun z : ℝ × ℝ => hurwitzOrbitCut z.2) :=
    hurwitz_orbit_cut_measurable.comp measurable_snd
  exact Measurable.ite ((measurableSet_lt m measurable_fst).inter
    (measurableSet_le measurable_fst (m.const_mul (6/5)))) measurable_const measurable_const

end YoungWu

open MeasureTheory Filter
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

variable {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

end YoungWu

open Real Set MeasureTheory Filter
open scoped Classical ComplexConjugate
namespace YoungWu

end YoungWu

namespace YoungWu

end YoungWu
end

-- OrbitFlexSquare
section
open Real MeasureTheory Set Filter
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu
open private mean_cap haar_cap from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
open private diff_mean from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial

noncomputable def hurwitzFlexEnergy (Φ:HurwitzRealSL→ℂ):ℝ:=
  ∫g in hurwitzFrameDomain,‖Φ g‖^2 ∂hurwitzProbabilityHaar

private theorem flex_centered_cost {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsProbabilityMeasure ν]
    (V:X→ℝ≥0∞) (vm:Measurable V) (mass:(∫⁻x,V x ∂ν)≠⊤) (square:(∫⁻x,V x*V x ∂ν)≠⊤)
    (Φ:X→ℂ) (pm:Measurable Φ) {M B E:ℝ} (_m0:0≤M) (bound:∀x,‖Φ x‖≤M)
    (b1:1≤B) (ep:0<E) (l2:(∫x,‖Φ x‖^2 ∂ν)≤B)
    (var:(∫x,((V x).toReal-1)^2 ∂ν)≤E^2):
    ‖(∫x,Φ x ∂ν.withDensity V)-(∫x,Φ x ∂ν)‖≤B*E:=by
  let h:=fun x=>(V x).toReal-1
  let w:=fun x=>(V x).toReal
  have wi:Integrable w ν:=integrable_toReal_of_lintegral_ne_top vm.aemeasurable mass
  have h1:Integrable h ν:=wi.sub (integrable_const 1)
  have h2:Integrable (fun x=>h x^2) ν:=by
    have vv:=integrable_toReal_of_lintegral_ne_top (vm.mul vm).aemeasurable square
    have eq (x):h x^2=(V x*V x).toReal-2*w x+1:=by dsimp only [h,w];rw [ENNReal.toReal_mul];ring
    simp_rw [eq];exact (vv.sub (wi.const_mul 2)).add (integrable_const 1)
  have bi:Integrable Φ ν:=(integrable_const M).mono' pm.aestronglyMeasurable (Eventually.of_forall bound)
  have hi:Integrable (fun x=>h x • Φ x) ν:=
    (h1.abs.const_mul M).mono' ((vm.ennreal_toReal.sub measurable_const).smul pm).aestronglyMeasurable
      (Eventually.of_forall fun x=>by rw [norm_smul,Real.norm_eq_abs,mul_comm];exact mul_le_mul_of_nonneg_right (bound x) (abs_nonneg _))
  have exactdiff:(∫x,Φ x ∂ν.withDensity V)-(∫x,Φ x ∂ν)=∫x,h x • Φ x ∂ν:=by
    rw [integral_withDensity_eq_integral_toReal_smul vm (ae_lt_top vm mass)]
    have eq (x):(V x).toReal • Φ x=h x • Φ x+Φ x:=by dsimp only [h];rw [sub_smul,one_smul,sub_add_cancel]
    simp_rw [eq];rw [integral_add hi bi,add_sub_cancel_right]
  rw [exactdiff]
  apply (norm_integral_le_integral_norm _).trans

  have bi2:Integrable (fun x=>‖Φ x‖^2) ν:=
    (integrable_const (M^2)).mono' (pm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (bound x) 2)
  apply le_of_mul_le_mul_left _ (show 0<2*E by positivity)
  rw [←integral_const_mul]
  calc
    _ ≤ ∫x,E^2*‖Φ x‖^2+h x^2 ∂ν:=by
      apply integral_mono (hi.norm.const_mul (2*E)) ((bi2.const_mul (E^2)).add h2)
      intro x
      change 2*E*‖h x • Φ x‖≤E^2*‖Φ x‖^2+h x^2
      rw [norm_smul,Real.norm_eq_abs]
      nlinarith only [sq_nonneg (E*‖Φ x‖-|h x|),sq_abs (h x)]
    _ ≤ E^2*B+E^2:=by
      rw [integral_add (bi2.const_mul (E^2)) h2,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left l2 (sq_nonneg _)) var
    _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left b1 (sq_nonneg E)]

private theorem flex_smoothing (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1) (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ)
    (inv:∀γ:HurwitzIntSL,∀x,Φ (γ • x)=Φ x) {M E B σ:ℝ} (bound:∀x,‖Φ x‖≤M)
    (b1:1≤B) (sp:0<σ) (l2:hurwitzFlexEnergy Φ≤B)
    (osc:∀x,κ x≠0→‖hurwitzHeckeComplexAverage p Φ x-hurwitzHeckeComplexAverage p Φ 1‖≤E):
    let μ:=hurwitzProbabilityHaar
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂μ)≠⊤ →
    (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂μ)≤σ^2 →
    ‖hurwitzHeckeComplexAverage p Φ 1-(∫x in hurwitzFrameDomain,Φ x ∂μ)‖≤
      E+B*σ:=by
  intro μ V sq var
  let H:=hurwitzHeckeComplexAverage p Φ
  let m:=μ.withDensity κ
  let n:=μ.restrict hurwitzFrameDomain
  have muniv:m Set.univ=1:=by simpa only [m,μ,withDensity_apply κ MeasurableSet.univ,Measure.restrict_univ] using one
  let _ : IsProbabilityMeasure m:=⟨muniv⟩
  let _ : IsProbabilityMeasure n:=⟨by simpa only [n,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  have hi:Integrable H m:=by
    apply Integrable.smul (c:=((p:ℝ)+1)⁻¹)
    apply integrable_finsetSum;intro i _
    exact (integrable_const M).mono' (pm.comp (measurable_const_mul _)).aestronglyMeasurable (Eventually.of_forall (fun x=>bound _))
  have a:‖H 1-(∫x,H x ∂m)‖≤E:=by
    have e:∀ᵐ x ∂m,‖H 1-H x‖≤E:=by
      apply (ae_withDensity_iff km).mpr
      exact Eventually.of_forall (fun x h=>by rw [norm_sub_rev];exact osc x h)
    have j:=norm_integral_le_of_norm_le_const e
    rwa [integral_sub (integrable_const (H 1)) hi,integral_const,probReal_univ,one_smul,mul_one] at j
  have eqn:=hurwitz_hecke_complex_duality p κ km one Φ pm inv bound
  change (∫x,H x ∂m)=∫x,Φ x ∂n.withDensity V at eqn
  have vm:=hurwitz_quotient_average_measurable p (hurwitz_sl_period_measurable km)
  have hp:=hurwitz_hecke_packet_mass p hurwitz_probability_fundamental km
  have oe (x):V x=((p:ℝ≥0∞)+1)⁻¹*hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos κ x:=by
    rw [show V x=_ from hurwitz_hecke_quotient_period p κ x,div_eq_mul_inv,mul_comm]
  have mass:(∫⁻x,V x ∂n)≠⊤:=by
    simp_rw [oe]
    rw [lintegral_const_mul _ (hurwitz_sl_det_measurable _ km),show (∫⁻x,hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos κ x ∂n)=_ from hp,one,mul_one]
    rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness)]
    exact ENNReal.one_ne_top
  have b:=flex_centered_cost n V vm mass sq Φ pm ((norm_nonneg (Φ 1)).trans (bound 1)) bound b1 sp l2 var
  calc
    _≤‖H 1-(∫x,H x ∂m)‖+‖(∫x,H x ∂m)-(∫x,Φ x ∂n)‖:=by
      simpa only [dist_eq_norm] using dist_triangle (H 1) (∫x,H x ∂m) (∫x,Φ x ∂n)
    _≤_:=add_le_add a (eqn ▸ b)

private theorem flex_translate (Φ:HurwitzRealSL→ℂ)
    (inv:∀γ:HurwitzIntSL,∀g,Φ (γ • g)=Φ g) (x:HurwitzRealSL):
    (∫g in hurwitzFrameDomain,‖Φ (g*x)‖^2 ∂hurwitzProbabilityHaar)=hurwitzFlexEnergy Φ:=by
  have e:=hurwitz_orbit_right_mean (fun g=>(↑(‖Φ g‖^2):ℂ))
    (fun γ g=>by rw [inv]) x
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at e
  exact e

private theorem flex_difference (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ)
    (inv:∀γ:HurwitzIntSL,∀g,Φ (γ • g)=Φ g)
    {M B:ℝ} (bd:∀g,‖Φ g‖≤M) (sq:hurwitzFlexEnergy Φ≤B) (x:HurwitzRealSL):
    hurwitzFlexEnergy (hurwitzOrbitDiff x Φ)≤4*B:=by
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  have int {f:HurwitzRealSL→ℂ} (fm:Measurable f) {L:ℝ} (b:∀g,‖f g‖≤L):
      Integrable (fun g=>‖f g‖^2) μ:=
    (integrable_const (L^2)).mono' (fm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun g=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (b g) 2)
  have qm:=pm.comp (measurable_mul_const x)
  have f:=int pm bd
  have h:Integrable (fun g=>‖Φ (g*x)‖^2) μ:=int qm (fun g=>bd (g*x))
  have j:=int (qm.sub pm) (fun g=>(norm_sub_le ..).trans (add_le_add (bd (g*x)) (bd g)))
  calc
    _ ≤ ∫g,2*(‖Φ (g*x)‖^2+‖Φ g‖^2) ∂μ:=by
      apply integral_mono j ((h.add f).const_mul 2)
      intro g
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Φ (g*x)) (Φ g)) 2).trans
      change (‖Φ (g*x)‖+‖Φ g‖)^2≤2*(‖Φ (g*x)‖^2+‖Φ g‖^2)
      nlinarith only [sq_nonneg (‖Φ (g*x)‖-‖Φ g‖)]
    _ = 2*(hurwitzFlexEnergy Φ+hurwitzFlexEnergy Φ):=by
      rw [integral_const_mul,integral_add h f]
      exact congrArg (fun s=>2*(s+hurwitzFlexEnergy Φ)) (flex_translate Φ inv x)
    _ ≤ _:=by linarith

private theorem flex_haar_bound (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ)
    {M B:ℝ} (bd:∀g,‖Φ g‖≤M) (b1:1≤B) (sq:hurwitzFlexEnergy Φ≤B):
    ‖∫g in hurwitzFrameDomain,Φ g ∂hurwitzProbabilityHaar‖≤B:=by
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  have f:Integrable Φ μ:=(integrable_const M).mono' pm.aestronglyMeasurable (Eventually.of_forall bd)
  have f2:Integrable (fun g=>‖Φ g‖^2) μ:=
    (integrable_const (M^2)).mono' (pm.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun g=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (bd g) 2)
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫g,(‖Φ g‖^2+1)/2 ∂μ:=by
      apply integral_mono f.norm ((f2.add (integrable_const 1)).div_const 2)
      intro g
      change ‖Φ g‖≤(‖Φ g‖^2+1)/2
      nlinarith only [sq_nonneg (‖Φ g‖-1)]
    _ ≤ _:=by
      rw [integral_div,integral_add f2 (integrable_const 1),integral_const,probReal_univ,one_smul]
      change (hurwitzFlexEnergy Φ+1)/2≤B
      linarith

theorem hurwitz_orbit_flex_smoothing (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞)
    (km:Measurable κ) (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1)
    {n:ℕ} {M B σ δ:ℝ} (_d0:0≤δ) (b1:1≤B) (sp:0<σ)
    (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ) (inv:∀γ:HurwitzIntSL,∀g,Φ (γ • g)=Φ g)
    (l2:hurwitzFlexEnergy Φ≤B)
    (h:HurwitzOrbitDifferences (Function.support κ) δ n M Φ):
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ →
    (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar)≤σ^2 →
    ‖hurwitzHeckeComplexAverage p Φ 1-(∫g in hurwitzFrameDomain,Φ g ∂hurwitzProbabilityHaar)‖≤
      2*M*δ^n+5^n*B*σ:=by
  intro V vs var
  induction n generalizing Φ B M with
  | zero =>
    have u:=(norm_sub_le ..).trans (add_le_add (mean_cap p Φ h.bound) (haar_cap Φ h.bound))
    rw [pow_zero,pow_zero,one_mul,mul_one,two_mul]
    exact u.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans b1) sp.le))
  | succ n ih =>
    have bd:=h.bound
    rw [HurwitzOrbitDifferences] at h
    have osc (x:HurwitzRealSL) (hx:κ x≠0):
        ‖hurwitzHeckeComplexAverage p Φ x-hurwitzHeckeComplexAverage p Φ 1‖≤
          2*(M*δ)*δ^n+5^n*(4*B)*σ:=by
      have im:Measurable (hurwitzOrbitDiff x Φ):=(pm.comp (measurable_mul_const x)).sub pm
      have iv (γ:HurwitzIntSL) (g):hurwitzOrbitDiff x Φ (γ • g)=hurwitzOrbitDiff x Φ g:=by
        unfold hurwitzOrbitDiff
        rw [show (γ • g)*x=γ • (g*x) from mul_assoc (hurwitzHeckeRealEmbedding γ) g x,inv,inv]
      have e:=ih (by linarith:1≤4*B) _ im iv (flex_difference Φ pm inv bd l2 x) (h.2 x hx)
      rw [diff_mean pm inv bd x,sub_zero] at e
      simpa only [hurwitzHeckeComplexAverage,hurwitzOrbitDiff,mul_one,Finset.sum_sub_distrib,smul_sub] using e
    apply (flex_smoothing p κ km one Φ pm inv bd b1 sp l2 osc vs var).trans
    rw [pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num: (1:ℝ)≤5) (n:=n))
      (mul_nonneg (zero_le_one.trans b1) sp.le)]

end YoungWu

namespace YoungWu

theorem hurwitz_orbit_flex_covariance (p:ℕ) [Fact p.Prime] (n:ℕ)
    {M B σ δ α β η:ℝ} (m1:1≤M) (b1:1≤B) (sp:0<σ) (dp:0≤δ) (ds:δ≤1)
    (ap:0<α) (bp:0<β) (ep:0<η) (ah:α≤1/8) (bh:β≤1/8) (eh:η≤1/136) (ab:α*β≤η)
    (f h:HurwitzOrbitPlane→ℂ) (fm:Measurable f) (hm:Measurable h)
    (F:HurwitzOrbitDifferences (Function.support (hurwitzPositiveBump α β η)) δ n M (hurwitzPrimitiveSiegel f))
    (G:HurwitzOrbitDifferences (Function.support (hurwitzPositiveBump α β η)) δ n M (hurwitzPrimitiveSiegel h))
    (fx:hurwitzFlexEnergy (hurwitzPrimitiveSiegel f)≤B)
    (fy:hurwitzFlexEnergy (hurwitzPrimitiveSiegel h)≤B)
    (fz:hurwitzFlexEnergy (fun g=>hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g)≤B)
    (v:hurwitzHeckeFrameVariance p α β η≤σ^2):
    let E:=2*(3^n*M*M)*δ^n+5^n*B*σ
    ‖hurwitzHeckeFiniteCovariance p f h-hurwitzPrimitiveCovariance f h‖≤
      8*M*M/p+E*(1+2*B+E):=by
  intro E
  let κ:=hurwitzPositiveBump α β η
  let X:=hurwitzPrimitiveSiegel f
  let Y:=hurwitzPrimitiveSiegel h
  let u:=fun g=>X g*Y g
  let Q:=fun φ=>hurwitzHeckeComplexAverage p φ 1
  let R:=fun φ:HurwitzRealSL→ℂ=>∫g in hurwitzFrameDomain,φ g ∂hurwitzProbabilityHaar
  have m:=zero_lt_one.trans_le m1
  have b:=zero_lt_one.trans_le b1
  have e0:0≤E:=by dsimp only [E];positivity
  have km:Measurable κ:=(hurwitz_real_bump_continuous ..).measurable.ennreal_ofReal
  have one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1:=hurwitz_real_bump_lmass ap bp ep (by linarith) ab
  have fin:=hurwitz_hecke_bump_second_finite p ap bp ep ah bh (by linarith) ab
  have im:Measurable X:=hurwitz_primitive_siegel_measurable fm
  have jm:Measurable Y:=hurwitz_primitive_siegel_measurable hm
  have ix:=hurwitz_primitive_siegel_invariant f
  have iy:=hurwitz_primitive_siegel_invariant h
  have inv (γ:HurwitzIntSL) (g:HurwitzRealSL):u (γ • g)=u g:=by
    dsimp only [u,X,Y];rw [ix,iy]
  have mx:M≤3^n*M*M:=by
    exact (le_mul_of_one_le_left m.le (one_le_pow₀ (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) m1)
  have dx:‖Q X-R X‖≤E:=hurwitz_orbit_flex_smoothing p κ km one dp b1 sp X im ix fx (F.mono dp mx) fin v
  have dy:‖Q Y-R Y‖≤E:=hurwitz_orbit_flex_smoothing p κ km one dp b1 sp Y jm iy fy (G.mono dp mx) fin v
  have dz:‖Q u-R u‖≤E:=hurwitz_orbit_flex_smoothing p κ km one dp b1 sp u (im.mul jm) inv fz
    (F.mul G dp ds) fin v
  have rx:‖R X‖≤B:=flex_haar_bound X im F.bound b1 fx
  have ry:‖R Y‖≤B:=flex_haar_bound Y jm G.bound b1 fy
  have qy:‖Q Y‖≤E+B:=by
    have j:=(norm_add_le (Q Y-R Y) (R Y)).trans (add_le_add dy ry)
    rwa [sub_add_cancel] at j
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzUsualHeckeCovariance p f h) _).trans
  apply add_le_add (hurwitz_hecke_marginal_correction p f h F.bound G.bound)
  change ‖(Q u-Q X*Q Y)-(R u-R X*R Y)‖≤_
  rw [show (Q u-Q X*Q Y)-(R u-R X*R Y)=(Q u-R u)-((Q X-R X)*Q Y+R X*(Q Y-R Y)) by ring]
  apply (norm_sub_le ..).trans
  apply (add_le_add dz (norm_add_le ..)).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add_right (add_le_add (mul_le_mul dx qy (norm_nonneg _) e0)
    (mul_le_mul rx dy (norm_nonneg _) b.le)) _).trans_eq (by ring)

end YoungWu
end

-- OrbitFlexEnergy
section
open Real MeasureTheory Set Filter
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

open private row_abs_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump

theorem hurwitz_flex_row_count {A B:ℝ} (ap:0<A) (bp:0<B):
    hurwitzOrbitRowCount A B≤3+8*A*B:=by
  unfold hurwitzOrbitRowCount
  push_cast
  linarith only [Nat.ceil_lt_add_one (show 0≤4*A*B by positivity)]

private noncomputable def flex_abs (f:(ℝ×ℝ)→ℂ) (z:ℝ×ℝ):ℂ:=(‖f z‖:ℂ)
private noncomputable def flex_majorant (f:(ℝ×ℝ)→ℂ) (g:HurwitzRealSL):ℝ:=
  ∑'v:HurwitzPrimitiveVector,‖f (hurwitzModularRow g v.val)‖

private theorem flex_exact (f:(ℝ×ℝ)→ℂ) (g:HurwitzRealSL):
    (flex_majorant f g:ℂ)=hurwitzPrimitiveSiegel (flex_abs f) g:=Complex.ofReal_tsum _

private theorem flex_majorant_meas {f:(ℝ×ℝ)→ℂ} (fm:Measurable f):Measurable (flex_majorant f):=
  Measurable.tsum fun _=>(fm.comp (hurwitz_modular_row_measurable _)).norm

private theorem flex_abs_meas {f:(ℝ×ℝ)→ℂ} (fm:Measurable f):Measurable (flex_abs f):=
  Complex.continuous_ofReal.measurable.comp fm.norm

private theorem flex_abs_bound {M:ℝ} {f:(ℝ×ℝ)→ℂ} (fb:∀z,‖f z‖≤M) (z:ℝ×ℝ):‖flex_abs f z‖≤M:=by
  simpa only [flex_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using fb z

private theorem flex_abs_ne {f:(ℝ×ℝ)→ℂ} {z:ℝ×ℝ} (nz:flex_abs f z≠0):f z≠0:=
  fun e=>nz (by simp [flex_abs,e])

private theorem flex_cap {A B M:ℝ} (ap:0<A) (bp:0<B)
    (f:(ℝ×ℝ)→ℂ) (fb:∀x,‖f x‖≤M) (fs:∀x,f x≠0→x.1∈Set.Icc A (2*A) ∧ |x.2|≤B)
    (g:HurwitzRealSL):
    ‖hurwitzPrimitiveSiegel f g‖≤flex_majorant f g ∧ flex_majorant f g≤(3+8*A*B)*M:=by
  have m0:0≤M:=(norm_nonneg _).trans (fb 0)
  constructor
  · apply norm_tsum_le_tsum_norm (row_abs_sum g f (show 0≤2*A+B by positivity) (fun x nz=>?_))
    obtain ⟨⟨l,h⟩,r⟩:=fs x nz
    rw [abs_of_pos (ap.trans_le l)];constructor <;> linarith
  · have bd:=hurwitz_primitive_siegel_norm (B:=B) ap m0 (flex_abs f) (flex_abs_bound fb)
      (fun x h=>by obtain ⟨⟨l,u⟩,v⟩:=fs _ (flex_abs_ne h);exact ⟨l,u,v⟩) g
    rw [←flex_exact,Complex.norm_real,Real.norm_eq_abs] at bd
    exact ((le_abs_self _).trans bd).trans (mul_le_mul_of_nonneg_right (hurwitz_flex_row_count ap bp) m0)

private theorem flex_dominated (X:HurwitzRealSL→ℂ) (A:HurwitzRealSL→ℝ) {U:ℝ}
    (am:Measurable A) (dom:∀g,‖X g‖≤A g ∧ A g≤U):
    hurwitzFlexEnergy X≤U*‖∫g in hurwitzFrameDomain,(A g:ℂ) ∂hurwitzProbabilityHaar‖:=by
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply_univ] using hurwitz_probability_domain⟩
  have a0 (g):0≤A g:=(norm_nonneg _).trans (dom g).1
  have u0:0≤U:=(a0 1).trans (dom 1).2
  have ai:Integrable A μ:=(integrable_const U).mono' am.aestronglyMeasurable
    (Eventually.of_forall fun g=>by rw [Real.norm_of_nonneg (a0 _)];exact (dom g).2)
  have s0:0≤hurwitzFlexEnergy X:=integral_nonneg fun _=>sq_nonneg _
  have h:‖hurwitzFlexEnergy X‖≤∫g,U*A g ∂μ:=by
    apply norm_integral_le_of_norm_le (ai.const_mul U)
    apply Eventually.of_forall;intro g
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul ((dom g).1.trans (dom g).2) (dom g).1 (norm_nonneg _) u0
  rw [Real.norm_of_nonneg s0,integral_const_mul] at h
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg a0)]
  exact h

theorem hurwitz_flex_single_energy {A B M:ℝ} (ap:0<A) (bp:0<B) (f:(ℝ×ℝ)→ℂ)
    (fm:Measurable f) (fb:∀x,‖f x‖≤M) (fs:∀x,f x≠0→x.1∈Set.Icc A (2*A) ∧ |x.2|≤B):
    hurwitzFlexEnergy (hurwitzPrimitiveSiegel f)≤(3+8*A*B)*M^2*(2*A*B):=by
  have m0:0≤M:=(norm_nonneg _).trans (fb 0)
  apply (flex_dominated _ _ (flex_majorant_meas fm) (flex_cap ap bp f fb fs)).trans
  simp_rw [flex_exact]
  rw [hurwitz_flex_rectangle_mean (v:=2*A) (R:=-B) (S:=B) ap _ (flex_abs_meas fm) (flex_abs_bound fb)
    (fun _ h=>⟨(fs _ (flex_abs_ne h)).1,abs_le.mp (fs _ (flex_abs_ne h)).2⟩),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<6/π^2)]
  have b (d:ℝ) (_:d∈Set.Icc A (2*A)):
      ‖∫c in Set.Icc (-B) B,flex_abs f (d,c)‖≤M*(2*B):=by
    rw [show M*(2*B)=M*volume.real (Set.Icc (-B) B) by rw [Real.volume_real_Icc_of_le (by linarith)];ring]
    exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun _ _=>flex_abs_bound fb _)
  have b':=norm_setIntegral_le_of_norm_le_const (f:=fun d:ℝ=>∫c in Set.Icc (-B) B,flex_abs f (d,c))
    (μ:=volume) measure_Icc_lt_top b
  rw [Real.volume_real_Icc_of_le (by linarith)] at b'
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hurwitz_flex_density_le_one).trans b') (by positivity : 0≤(3+8*A*B)*M)).trans_eq
  ring

theorem hurwitz_flex_dilate_energy (f:(ℝ×ℝ)→ℂ) {T:ℝ} (tp:0<T):
    hurwitzFlexEnergy (hurwitzPrimitiveSiegel (f ∘ hurwitzHeckePlaneDilation T))=
    hurwitzFlexEnergy (hurwitzPrimitiveSiegel f):=by
  unfold hurwitzFlexEnergy
  simp_rw [hurwitz_hecke_siegel_dilation f T tp]
  exact flex_translate _ (hurwitz_primitive_siegel_invariant f) _

theorem hurwitz_flex_pair_energy {T a b L M:ℝ} (tp:0<T) (ap:0<a) (bp:0<b) (gap:16*a*b≤T^2)
    (F G:(ℝ×ℝ)→ℂ) (fm:Measurable F) (gm:Measurable G) (fb:∀x,‖F x‖≤L) (gb:∀x,‖G x‖≤M)
    (fs:∀x,F x≠0→x.1∈Set.Icc 1 2 ∧ |x.2|≤2*b)
    (gs:∀x,G x≠0→x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2):
    let X:=hurwitzPrimitiveSiegel F
    let Y:=hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation T)
    hurwitzFlexEnergy (fun g=>X g*Y g)≤20*(3+16*b)*(3+16*a)*L^2*M^2*a*b:=by
  intro X Y
  let D:=hurwitzHeckeRowDilation T tp
  let A:=fun g=>flex_majorant F g * flex_majorant G (g*D)
  have am:Measurable A:=(flex_majorant_meas fm).mul ((flex_majorant_meas gm).comp (measurable_mul_const _))
  have l0:0≤L:=(norm_nonneg _).trans (fb 0)
  have m0:0≤M:=(norm_nonneg _).trans (gb 0)
  have fs' (x:ℝ×ℝ) (h:F x≠0):x.1∈Set.Icc 1 (2*1) ∧ |x.2|≤2*b:=by simpa only [mul_one] using fs x h
  have gs' (x:ℝ×ℝ) (h:G x≠0):x.1∈Set.Icc a (2*a) ∧ |x.2|≤2:=by
    obtain ⟨v,w,u⟩:=gs _ h;exact ⟨v,by rwa [abs_of_pos (zero_lt_one.trans w)]⟩
  have dom (g:HurwitzRealSL):‖X g*Y g‖≤A g ∧ A g≤((3+16*b)*L)*((3+16*a)*M):=by
    have u:=flex_cap zero_lt_one (by positivity) F fb fs' g
    have v:=flex_cap ap (by norm_num) G gb gs' (g*D)
    have first:0≤flex_majorant F g:=(norm_nonneg _).trans u.1
    have second:0≤flex_majorant G (g*D):=(norm_nonneg _).trans v.1
    rw [norm_mul]
    dsimp only [Y];rw [hurwitz_hecke_siegel_dilation G T tp]
    exact ⟨mul_le_mul u.1 v.1 (norm_nonneg _) first,
      (mul_le_mul u.2 v.2 second (first.trans u.2)).trans_eq (by ring)⟩
  apply (flex_dominated _ _ am dom).trans
  have id (g:HurwitzRealSL):(A g:ℂ)=hurwitzPrimitiveSiegel (flex_abs F) g*
      hurwitzPrimitiveSiegel (flex_abs G ∘ hurwitzHeckePlaneDilation T) g:=by
    dsimp only [A];rw [Complex.ofReal_mul,flex_exact,flex_exact,hurwitz_hecke_siegel_dilation _ _ tp]
  simp_rw [id]
  have h:=hurwitz_flex_pair_mass tp ap bp gap _ _ (flex_abs_meas fm) (flex_abs_meas gm)
    (flex_abs_bound fb) (flex_abs_bound gb) (fun _ nz=>fs _ (flex_abs_ne nz)) (fun _ nz=>gs _ (flex_abs_ne nz))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤((3+16*b)*L)*((3+16*a)*M))).trans_eq (by ring)

end YoungWu
end

-- OrbitFlexPacket
section
open Real MeasureTheory Set Filter
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit ComplexConjugate ContDiff
namespace YoungWu

private theorem flex_packet_support {A B:ℝ} (ap:0<A) (bp:0<B)
    (b s c:Bool) (z:HurwitzOrbitPlane) (h:hurwitzOrbitPacket A (2*B) b s c z≠0):
    z.1∈Set.Icc A (2*A) ∧ hurwitzOrbitOrdinate b z∈Set.Ioc B (2*B):=by
  let y:=hurwitzOrbitOrdinate b z
  rw [hurwitz_orbit_packet_formula ap (by positivity)] at h
  have hx:hurwitzOrbitWindow (z.1/A)≠0:=fun e=>h (by simp [e])
  have hy:hurwitzOrbitWindow (y/B)≠0:=by
    intro e;apply h
    simp only [show 2*(hurwitzOrbitOrdinate b z/(2*B))=y/B by dsimp only [y];ring,e,mul_zero,
      Complex.ofReal_zero,zero_mul]
  obtain ⟨x1,x2⟩:=hurwitz_orbit_window_support hx
  obtain ⟨y1,y2⟩:=hurwitz_orbit_window_support hy
  exact ⟨⟨by linarith [(lt_div_iff₀ ap).mp x1],by linarith [(div_lt_iff₀ ap).mp x2]⟩,
    by change B<y;linarith [(lt_div_iff₀ bp).mp y1],
    by change y≤2*B;linarith [(div_lt_iff₀ bp).mp y2]⟩

private theorem flex_weight (x:ℝ):‖(hurwitzOrbitWindow x:ℂ)‖≤1:=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hurwitz_orbit_window_bounds _).1]
  exact (hurwitz_orbit_window_bounds x).2

theorem hurwitz_flex_packet_bound {σ:ℝ} (sp:1/2<σ) (sl:σ<1):
    ∃Z:ℝ,0≤Z ∧
      (∀{A B:ℝ},0<A→0<B→∀b s c:Bool,∀x,‖hurwitzOrbitPacket A (2*B) b s c x‖≤Z*(A*B)^(-σ)) ∧
      (∀{a:ℝ},0<a→∀s:Bool,∀v∈Set.Icc a (2*a),∀w∈Set.Icc (1:ℝ) 2,
        let g:=fun u:ℝ=>hurwitzOrbitPacket a 2 false s false (v,u)
        DifferentiableAt ℝ g w ∧ ‖deriv g w‖≤Z*a^(-σ)):=by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_profile_derivative sp sl
  have cd:Continuous (deriv hurwitzOrbitWindow):=hurwitz_orbit_window_smooth.continuous_deriv (by simp)
  obtain ⟨D,bd⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn cd.continuousOn
  have d0:0≤D:=(norm_nonneg _).trans (bd 1 ⟨le_rfl,by norm_num⟩)
  have down {u y:ℝ} (up:0<u) (uy:u≤y):C*y^(-σ)≤C*u^(-σ):=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos up uy (by linarith)) c0
  refine ⟨(D+1)*C,by positivity,?_,?_⟩
  · intro A B ap bp b s c x
    by_cases h:hurwitzOrbitPacket A (2*B) b s c x=0
    · rw [h,norm_zero];positivity
    obtain ⟨⟨xl,_⟩,yl,_⟩:=flex_packet_support ap bp b s c x h
    let y:=hurwitzOrbitOrdinate b x
    have xy:A*B≤x.1*y:=mul_le_mul xl yl.le bp.le (ap.trans_le xl).le
    have p:=mul_pos ap bp
    have q:=(H s (p.trans_le xy)).2.1.trans (down p xy)
    rw [hurwitz_orbit_packet_formula ap (by positivity)]
    dsimp only [y] at q
    simp only [Complex.ofReal_mul,norm_mul]
    have j:=(mul_le_of_le_one_left (norm_nonneg _) (flex_weight (x.1/A))).trans (flex_weight (2*(hurwitzOrbitOrdinate b x/(2*B))))
    apply (mul_le_of_le_one_left (norm_nonneg _) j).trans
    have co:C≤(D+1)*C:=le_mul_of_one_le_left c0 (by linarith)
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.norm_conj] <;>
      exact q.trans (mul_le_mul_of_nonneg_right co (by positivity))
  · intro a ap s v hv w hw g
    have vp:=ap.trans_le hv.1
    have wp:=zero_lt_one.trans_le hw.1
    have vw:a≤v*w:=hv.1.trans (le_mul_of_one_le_right vp.le hw.1)
    let f:=hurwitzNormalizedSignedProfile s
    let P:=C*a^(-σ)
    have p0:0≤P:=by dsimp only [P];positivity
    obtain ⟨diff,h,q⟩:=H s (mul_pos vp wp)
    have z:‖f (v*w)‖≤P:=h.trans (down ap vw)
    have dz:‖v • deriv f (v*w)‖≤P:=by
      have k:=q.trans (down ap vw)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos vp wp)] at k
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos vp]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right vp.le hw.1) (norm_nonneg _)).trans k
    have e:g=fun u=>(hurwitzOrbitWindow (v/a):ℂ)*((hurwitzOrbitWindow u:ℂ)*f (v*u)):=by
      funext u;dsimp only [g]
      rw [hurwitz_orbit_packet_formula ap (by norm_num)]
      simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,show 2*(u/2)=u by ring,
        Complex.ofReal_mul,mul_assoc,f]
    have df:HasDerivAt (fun u:ℝ=>f (v*u)) (v • deriv f (v*w)) w:=by
      have vd:HasDerivAt (fun u:ℝ=>v*u) v w:=by simpa using! (hasDerivAt_id w).const_mul v
      exact diff.hasDerivAt.scomp w vd
    have dχ:=((hurwitz_orbit_window_smooth.differentiable (by simp)) w).hasDerivAt.ofReal_comp
    have dg:= (dχ.fun_mul df).const_mul (hurwitzOrbitWindow (v/a):ℂ)
    rw [e]
    refine ⟨dg.differentiableAt,?_⟩
    rw [dg.deriv,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (flex_weight _)).trans
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_real]
    exact (add_le_add (mul_le_mul (bd _ hw) z (norm_nonneg _) d0)
      ((mul_le_of_le_one_left (norm_nonneg _) (flex_weight _)).trans dz)).trans_eq (by dsimp only [P];ring)




noncomputable def hurwitzFlexMoment (Z σ t:ℝ):ℝ:=
  (3+16*t)*(Z*t^(-σ))^2*t

private theorem flex_product_flow (F G:HurwitzOrbitPlane→ℂ) {u:ℝ} (up:0<u):
    hurwitzFlexEnergy (fun g=>hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation u) g*
      hurwitzPrimitiveSiegel (F ∘ hurwitzHeckePlaneDilation u) g)=
    hurwitzFlexEnergy (fun g=>hurwitzPrimitiveSiegel F g*hurwitzPrimitiveSiegel G g):=by
  let X:=fun g=>hurwitzPrimitiveSiegel F g*hurwitzPrimitiveSiegel G g
  have h (g:HurwitzRealSL):hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation u) g*
      hurwitzPrimitiveSiegel (F ∘ hurwitzHeckePlaneDilation u) g=X (g*hurwitzHeckeRowDilation u up):=by
    rw [hurwitz_hecke_siegel_dilation G u up,hurwitz_hecke_siegel_dilation F u up,mul_comm]
  simp_rw [h]
  exact flex_translate X (fun γ g=>by dsimp only [X];rw [hurwitz_primitive_siegel_invariant,hurwitz_primitive_siegel_invariant]) _

theorem hurwitz_flex_packet_mass {σ:ℝ} (sp:1/2<σ) (sl:σ<1):
    ∃Z:ℝ,0≤Z ∧ ∀{p H K V U:ℝ},0<p→0<H→0<K→0<V→0<U→16*K*U≤H*V→∀s t b:Bool,
    let a:=H*K/p
    let d:=V*U/p
    let T:=H*V/p
    let r:=sqrt p
    let f:=hurwitzOrbitPacket (K/r) (2*H/r) false s false
    let g:=hurwitzOrbitPacket (V/r) (2*U/r) b t true
    let X:=hurwitzPrimitiveSiegel f
    let Y:=hurwitzPrimitiveSiegel g
    hurwitzFlexEnergy X≤4*hurwitzFlexMoment Z σ a ∧
    hurwitzFlexEnergy Y≤4*hurwitzFlexMoment Z σ d ∧
    hurwitzFlexEnergy (fun x=>X x*Y x)≤20*hurwitzFlexMoment Z σ a*hurwitzFlexMoment Z σ d ∧
    ‖hurwitzPrimitiveCovariance f g‖≤16*(Z*d^(-σ))*(Z*a^(-σ))*a*d*(3+log (1+5*T))/T:=by
  obtain ⟨Z,z0,bound,der⟩:=hurwitz_flex_packet_bound sp sl
  refine ⟨Z,z0,?_⟩
  intro p H K V U pp hp kp vp up gap s t b a d T r f g X Y
  have rp:0<r:=sqrt_pos.mpr pp
  have rr:r*r=p:=Real.mul_self_sqrt pp.le
  have ap:0<a:=div_pos (mul_pos hp kp) pp
  have dp:0<d:=div_pos (mul_pos vp up) pp
  have tp:0<T:=div_pos (mul_pos hp vp) pp
  have angle:16*a*d≤T^2:=by
    dsimp only [a,d,T];field_simp
    linarith only [gap]
  let u:=r/V
  have pu:0<u:=div_pos rp vp
  let F:=hurwitzOrbitPacket 1 (2*d) b t true
  let G:=hurwitzOrbitPacket a 2 false s false
  let B:=G ∘ hurwitzHeckePlaneDilation T
  have fe:f=B ∘ hurwitzHeckePlaneDilation u:=by
    dsimp only [f,B,G]
    rw [←packet_dilation tp,←packet_dilation pu]
    congr 1
    · dsimp only [a,T,u];field_simp
    · dsimp only [T,u];field_simp;linear_combination -rr
  have ge:g=F ∘ hurwitzHeckePlaneDilation u:=by
    dsimp only [g,F];rw [←packet_dilation pu]
    congr 1
    · dsimp only [u];field_simp
    · dsimp only [d,u];field_simp;linear_combination -rr
  have fm:Measurable F:=hurwitz_orbit_packet_measurable ..
  have gm:Measurable G:=hurwitz_orbit_packet_measurable ..
  have fb (x):‖F x‖≤Z*d^(-σ):=by simpa only [F,one_mul] using bound zero_lt_one dp b t true x
  have gb (x):‖G x‖≤Z*a^(-σ):=by simpa only [G,mul_one] using bound ap zero_lt_one false s false x
  have fs (x) (h:F x≠0):x.1∈Set.Icc 1 2 ∧ |x.2|≤2*d:=by
    obtain ⟨v,l,h⟩:=flex_packet_support zero_lt_one dp b t true x h
    rw [mul_one] at v
    refine ⟨v,?_⟩
    cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] at l h <;>
      apply abs_le.mpr <;> constructor <;> linarith
  have gs (x) (h:G x≠0):x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2:=by
    have e:hurwitzOrbitPacket a (2*1) false s false x≠0:=by simpa only [G,mul_one] using h
    simpa only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,mul_one] using
      flex_packet_support ap zero_lt_one false s false x e
  dsimp only [X,Y]
  rw [fe,ge,hurwitz_flex_dilate_energy _ pu,hurwitz_flex_dilate_energy _ pu,flex_product_flow _ _ pu,
    hurwitz_hecke_covariance_dilation _ _ u pu,orbit_covariance_comm B F]
  refine ⟨?_,?_,?_,hurwitz_flex_covariance_mass tp ap dp angle F G fm gm fb gb fs gs (der ap s)⟩
  · dsimp only [B];rw [hurwitz_flex_dilate_energy _ tp]
    have sup (x) (h:G x≠0):x.1∈Set.Icc a (2*a) ∧ |x.2|≤2:=by
      obtain ⟨v,w,q⟩:=gs x h;exact ⟨v,by rwa [abs_of_pos (zero_lt_one.trans w)]⟩
    apply (hurwitz_flex_single_energy ap (by norm_num) G gm gb sup).trans_eq
    dsimp only [hurwitzFlexMoment];ring
  · have sup (x) (h:F x≠0):x.1∈Set.Icc 1 (2*1) ∧ |x.2|≤2*d:=by simpa only [mul_one] using fs x h
    apply (hurwitz_flex_single_energy zero_lt_one (by positivity) F fm fb sup).trans_eq
    dsimp only [hurwitzFlexMoment];ring
  · apply (hurwitz_flex_pair_energy tp ap dp angle F G fm gm fb gb fs gs).trans_eq
    dsimp only [hurwitzFlexMoment];ring

end YoungWu
end

-- AngleHeatAverageCost
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

noncomputable def spec (w : ℕ) (F : Vector → ℝ) : ℝ :=
  if hw : 2 ≤ w then
    let H := family hw
    ∑ i, 2 * (w:ℝ) * H.omega i * F (H.lam i)
  else 0

noncomputable def dot (I : Finset ℕ) (x l : Vector) : ℝ :=
  ∑ n ∈ I, x n * l n

noncomputable def cost (I : Finset ℕ) (w : ℕ) (x : Vector) : ℝ :=
  spec w fun l => dot I x l ^ 2

noncomputable def weights (K : ℕ) : Finset ℕ := Icc (2*K) (4*K)

theorem on_weights (kp : 0 < K) (hw : w ∈ weights K) : 2 ≤ w := by
  have h := (mem_Icc.mp hw).1
  omega

theorem spec_eq (hw : 2 ≤ w) (F : Vector → ℝ) :
    spec w F = ∑ i, 2 * (w:ℝ) * (family hw).omega i * F ((family hw).lam i) := by
  rw [spec, dite_eq_left hw]

theorem spec_add (w : ℕ) (F G : Vector → ℝ) :
    spec w (fun l => F l + G l) = spec w F + spec w G := by
  unfold spec
  split
  · simp only [mul_add, sum_add_distrib]
  · simp

theorem spec_mul (w : ℕ) (c : ℝ) (F : Vector → ℝ) :
    spec w (fun l => c * F l) = c * spec w F := by
  unfold spec
  split
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp

theorem spec_le {F G : Vector → ℝ} (h : ∀ (H : Family w) i, F (H.lam i) ≤ G (H.lam i)) :
    spec w F ≤ spec w G := by
  by_cases hw : 2 ≤ w
  · rw [spec_eq hw, spec_eq hw]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ i) ?_
    exact mul_nonneg (by positivity) ((family hw).positive i).le
  · simp [spec, hw]

theorem spec_nonneg {F : Vector → ℝ} (h : ∀ l, 0 ≤ F l) : 0 ≤ spec w F := by
  by_cases hw : 2 ≤ w
  · rw [spec_eq hw]
    exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (by positivity) ((family hw).positive i).le) (h _)
  · simp [spec, hw]

theorem weighted_square (t x y : ℝ) :
    t * (x+y)^2 ≤ (t+1) * x^2 + t*(t+1)*y^2 := by
  linarith only [sq_nonneg (x - t*y)]

theorem spec_square (w : ℕ) (t : ℝ) (F G : Vector → ℝ) :
    t * spec w (fun l => (F l + G l)^2) ≤
      (t+1)*spec w (fun l => F l ^ 2) + t*(t+1)*spec w (fun l => G l ^ 2) := by
  rw [← spec_mul, ← spec_mul, ← spec_mul, ← spec_add]
  apply spec_le
  exact fun _ _ => weighted_square ..

theorem cost_quadratic (I : Finset ℕ) : Quadratic (cost I) := by
  constructor
  · intro w
    simp [cost, dot, spec]
  · intro w x
    exact spec_nonneg fun _ => sq_nonneg _
  · intro w x y t _
    have h (l : Vector) : dot I (x+y) l = dot I x l + dot I y l := by
      simp [dot, add_mul, sum_add_distrib]
    simp only [cost, h]
    exact spec_square w t _ _

theorem cost_pet (hw : 2 ≤ w) (I : Finset ℕ) (hi : ∀ n ∈ I, 0 < n) (x : Vector) :
    cost I w x =
      2 * (w:ℝ) * ∑ m ∈ I, ∑ n ∈ I, x m * x n * (pet w m n).re := by
  let H := family hw
  rw [cost, spec_eq hw]
  simp only [dot, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [trace_real H (hi m hm) (hi n hn), mul_sum, mul_sum]
  unfold H
  exact sum_congr rfl fun _ _ => by ring

end YoungWu.Angle.Heat.Hecke
end
