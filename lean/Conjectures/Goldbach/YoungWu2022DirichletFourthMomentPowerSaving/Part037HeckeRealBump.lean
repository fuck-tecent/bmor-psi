import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

-- HeckeRealBump
section
open Real Matrix Set MeasureTheory
open scoped Classical MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu
open private matrix_box from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative

noncomputable def hurwitzUnitCutoff : ℝ→ℝ:=
  (⟨1/2,1,by norm_num,by norm_num⟩:ContDiffBump (0:ℝ)).normed volume

theorem hurwitz_unit_cutoff:ContDiff ℝ ∞ hurwitzUnitCutoff ∧ (∀x,0≤hurwitzUnitCutoff x) ∧
    (∀x,1≤|x|→hurwitzUnitCutoff x=0) ∧ (∫x:ℝ,hurwitzUnitCutoff x)=1:=by
  let φ:ContDiffBump (0:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨φ.contDiff_normed,fun x=>φ.nonneg_normed (μ:=volume) x,?_,φ.integral_normed⟩
  intro x hx;by_contra h
  have hm:x∈Function.support (φ.normed volume):=h
  rw [φ.support_normed_eq] at hm
  have lt:|x|<1:=by simpa [φ,Metric.mem_ball,Real.dist_eq] using hm
  exact hx.not_gt lt

noncomputable def hurwitzRealBump (α β η:ℝ) (g:SL(2,ℝ)):ℝ:=
  hurwitzHeckeChartBump α β η hurwitzUnitCutoff hurwitzUnitCutoff hurwitzUnitCutoff (g 0 1) (g 1 0) (g 1 1)

private theorem entry_cont (i j:Fin 2):Continuous (fun g:SL(2,ℝ)=>g i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem hurwitz_real_bump_continuous (α β η:ℝ):Continuous (hurwitzRealBump α β η):=by
  unfold hurwitzRealBump hurwitzHeckeChartBump
  have f:=hurwitz_unit_cutoff.1.continuous
  have cb:=f.comp ((entry_cont 0 1).div_const α)
  have cc:=f.comp ((entry_cont 1 0).div_const β)
  have cd:=f.comp (((entry_cont 1 1).sub (continuous_const (y:=(1:ℝ)))).div_const η)
  exact (((continuous_const.mul (entry_cont 1 1)).mul cb).mul cc).mul cd

theorem hurwitz_real_bump_support {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η)
    {g:SL(2,ℝ)} (ng:hurwitzRealBump α β η g≠0):
    |g 0 0-1|≤4*η ∧ |g 0 1|≤α ∧ |g 1 0|≤β ∧ |g 1 1-1|≤η:=by
  have zero:=hurwitz_unit_cutoff.2.2.1
  have test (u h:ℝ) (hp:0<h) (n:hurwitzUnitCutoff (u/h)≠0):|u|≤h:=by
    have q:|u/h|<1:=lt_of_not_ge (fun k=>n (zero _ k))
    rw [abs_div,abs_of_pos hp,div_lt_one hp] at q;exact q.le
  have b:|g 0 1|≤α:=test _ _ ap (fun h=>ng (by simp [hurwitzRealBump,hurwitzHeckeChartBump,h]))
  have c:|g 1 0|≤β:=test _ _ bp (fun h=>ng (by simp [hurwitzRealBump,hurwitzHeckeChartBump,h]))
  have d:|g 1 1-1|≤η:=test _ _ ep (fun h=>ng (by simp [hurwitzRealBump,hurwitzHeckeChartBump,h]))
  refine ⟨?_,b,c,d⟩
  have dp:1/2≤g 1 1:=by linarith only [(abs_le.mp d).1,eh]
  have det:g 0 0*g 1 1-g 0 1*g 1 0=1:=by simpa only [Matrix.det_fin_two] using g.property
  have eq:(g 0 0-1)*g 1 1=g 0 1*g 1 0-(g 1 1-1):=by linarith only [det]
  have mag:|g 0 0-1| * g 1 1≤2*η:=by
    rw [←abs_of_nonneg (by linarith only [dp]:0≤g 1 1),←abs_mul,eq]
    refine (abs_sub ..).trans ?_
    rw [abs_mul];linarith only [mul_le_mul b c (abs_nonneg _) ap.le,d,ab]
  nlinarith only [mag,mul_nonneg (abs_nonneg (g 0 0-1)) (sub_nonneg.mpr dp)]

theorem hurwitz_real_bump_nonneg {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η)
    (g:SL(2,ℝ)):0≤hurwitzRealBump α β η g:=by
  by_cases q:hurwitzRealBump α β η g=0
  · rw [q]
  have hd:0≤g 1 1:=by linarith only [(abs_le.mp (hurwitz_real_bump_support ap bp ep eh ab q).2.2.2).1,eh]
  unfold hurwitzRealBump hurwitzHeckeChartBump
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hd) (hurwitz_unit_cutoff.2.1 _)) (hurwitz_unit_cutoff.2.1 _)) (hurwitz_unit_cutoff.2.1 _)

theorem hurwitz_real_bump_compact {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    HasCompactSupport (hurwitzRealBump α β η):=by
  let M:=4+α+β
  apply (matrix_box M).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (matrix_box M).isClosed
  intro g hg i j
  obtain ⟨a,b,c,d⟩:=hurwitz_real_bump_support ap bp ep eh ab hg
  obtain ⟨al,au⟩:=abs_le.mp a;obtain ⟨bl,bu⟩:=abs_le.mp b
  obtain ⟨cl,cu⟩:=abs_le.mp c;obtain ⟨dl,du⟩:=abs_le.mp d
  fin_cases i <;> fin_cases j <;> constructor <;> dsimp [M] <;> linarith

end YoungWu
end

-- HeckeRealBumpMass
section
open Real Matrix Set MeasureTheory
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

private theorem bump_chart_integral {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η)
    (t:ℝ→ℝ) (tz:t 0=0) (hi:Integrable (fun g=>t (hurwitzRealBump α β η g)) hurwitzProbabilityHaar):
    (∫g:SL(2,ℝ),t (hurwitzRealBump α β η g) ∂hurwitzProbabilityHaar)=
      hurwitzHeckeChartIntegral (fun b c d=>t (hurwitzHeckeChartBump β α η hurwitzUnitCutoff hurwitzUnitCutoff hurwitzUnitCutoff b c d)):=by
  let V:=hurwitzRealBump α β η
  have supp (g:SL(2,ℝ)) (hd:g 1 1≤0):t (V g)=0:=by
    suffices e:V g=0 by rw [e,tz]
    by_contra h;have r:=hurwitz_real_bump_support ap bp ep eh ab h;linarith only [(abs_le.mp r.2.2.2).1,eh,hd]
  rw [hurwitz_probability_chart (fun g=>t (V g)) hi supp]
  simp only [smul_eq_mul]
  unfold hurwitzHeckeChartIntegral
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro d hd
  dsimp only
  rw [←integral_const_mul]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro c
  dsimp only
  rw [←mul_assoc,←integral_const_mul]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro b
  dsimp only
  rw [show 6/π^2*d⁻¹=6/π^2/d by ring,hurwitz_matrix_chart_basic b c d (show 0<d from hd).ne']
  apply congrArg (fun z:ℝ=>6/π^2/d*t z)
  dsimp [V,hurwitzRealBump,hurwitzHeckeChartBump,hurwitzHaarRowChart]
  ring

private theorem bump_int {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    Integrable (hurwitzRealBump α β η) hurwitzProbabilityHaar ∧
      Integrable (fun g=>(hurwitzRealBump α β η g)^2) hurwitzProbabilityHaar:=by
  let f:=hurwitzRealBump α β η
  have cont:Continuous f:=hurwitz_real_bump_continuous ..
  have compact:HasCompactSupport f:=hurwitz_real_bump_compact ap bp ep eh ab
  have sq:HasCompactSupport (fun g=>f g^2):=by
    have e:(fun g=>f g^2)=f*f:=by funext g;exact sq (f g)
    rw [e];exact compact.mul_right
  exact ⟨(cont.integrable_of_hasCompactSupport (μ:=hurwitzRealHaar) compact).smul_measure ENNReal.ofReal_ne_top,
    ((cont.pow 2).integrable_of_hasCompactSupport (μ:=hurwitzRealHaar) sq).smul_measure ENNReal.ofReal_ne_top⟩

theorem hurwitz_real_bump_mass {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    (∫g:SL(2,ℝ),hurwitzRealBump α β η g ∂hurwitzProbabilityHaar)=1:=by
  have test:=hurwitz_unit_cutoff
  have left (z:ℝ) (hz:z≤ -1):hurwitzUnitCutoff z=0:=test.2.2.1 z (by rw [abs_of_nonpos (by linarith)];linarith)
  rw [bump_chart_integral ap bp ep eh ab (fun x:ℝ=>x) rfl (bump_int ap bp ep eh ab).1,
    hurwitz_hecke_bump_mass bp ap ep (by linarith) _ _ _ left,test.2.2.2,one_mul,one_mul]

theorem hurwitz_real_bump_square {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    (∫g:SL(2,ℝ),(hurwitzRealBump α β η g)^2 ∂hurwitzProbabilityHaar)=
      (π^2/6)/(α*β*η)*(∫x:ℝ,(hurwitzUnitCutoff x)^2)^2*(∫x:ℝ,(1+η*x)*(hurwitzUnitCutoff x)^2):=by
  have left (z:ℝ) (hz:z≤ -1):hurwitzUnitCutoff z=0:=hurwitz_unit_cutoff.2.2.1 z (by rw [abs_of_nonpos (by linarith)];linarith)
  rw [bump_chart_integral ap bp ep eh ab (fun x:ℝ=>x^2) (by norm_num) (bump_int ap bp ep eh ab).2,
    hurwitz_hecke_bump_square bp ap ep (by linarith) _ _ _ left]
  ring

theorem hurwitz_real_bump_lmass {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    (∫⁻g:SL(2,ℝ),ENNReal.ofReal (hurwitzRealBump α β η g) ∂hurwitzProbabilityHaar)=1:=by
  rw [←ofReal_integral_eq_lintegral_ofReal (bump_int ap bp ep eh ab).1 (Filter.Eventually.of_forall (hurwitz_real_bump_nonneg ap bp ep eh ab)),
    hurwitz_real_bump_mass ap bp ep eh ab,ENNReal.ofReal_one]

end YoungWu
end

-- HeckeVarianceUnfold
section
open Matrix MeasureTheory Real
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

theorem hurwitz_hecke_scalar_unit (p:ℕ) [Fact p.Prime] (γ:HurwitzIntSL):
    hurwitzHeckeUnitMatrix (sq_pos_of_pos (Fact.out:p.Prime).pos) (hurwitzHeckeScaledIntegral p γ)=hurwitzHeckeRealEmbedding γ := by
  apply Subtype.ext
  let f:HurwitzIntMatrix→+*Matrix (Fin 2) (Fin 2) ℝ:=(Int.castRingHom ℝ).mapMatrix
  change (sqrt ((p^2:ℕ):ℝ))⁻¹ • f ((p:ℤ) • γ.val)=f γ.val
  rw [Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _),map_zsmul,Nat.cast_smul_eq_nsmul ℤ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast (Fact.out:p.Prime).ne_zero

theorem hurwitz_hecke_step_square (p:ℕ) [Fact p.Prime] (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL) :
    hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos (hurwitzFiniteStepTest p f) x=
      ((p+1):ℝ≥0∞)*hurwitzSLPeriod f x+
        hurwitzSLDetPacket (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos) f x := by
  let pp:0<p:=(Fact.out:p.Prime).pos
  let hp:0<p^2:=sq_pos_of_pos pp
  let w:=hurwitzHeckeRawTest hp f x
  let a (i:HurwitzHeckeLine p):=hurwitzHeckeFiniteRep i
  let g (A:HurwitzDetFull p) (i:HurwitzHeckeLine p):=f (hurwitzHeckeUnitMatrix pp (a i)*(hurwitzHeckeUnitMatrix pp A*x))
  change (∑'A:HurwitzDetFull p,∑i:HurwitzHeckeLine p,g A i)=_
  calc
    _ = ∑'A:HurwitzDetFull p,∑'i:HurwitzHeckeLine p,g A i :=tsum_congr (fun A=>(tsum_fintype _).symm)
    _ = ∑'i:HurwitzHeckeLine p,∑'A:HurwitzDetFull p,g A i:=tsum_comm
    _ = ∑'i:HurwitzHeckeLine p,∑'A:HurwitzDetFull p,w (hurwitzHeckeBasisMatrix i*A.val):=by
      apply tsum_congr;intro i;apply tsum_congr;intro A
      let B:=hurwitzHeckeIntegralMul (show p*p=p^2 by ring) (a i) A
      change f (_*(_*x))=hurwitzHeckeRawTest hp f x B.val
      rw [hurwitz_hecke_raw_test,show hurwitzHeckeUnitMatrix hp B=
        hurwitzHeckeUnitMatrix pp (a i)*hurwitzHeckeUnitMatrix pp A from hurwitz_hecke_unit_mul ..,mul_assoc]
    _ = _ :=by
      rw [hurwitz_hecke_square_scalar_sum]
      congr 1
      · apply congrArg (fun z:ℝ≥0∞=>((p+1):ℝ≥0∞)*z);apply tsum_congr;intro γ
        change hurwitzHeckeRawTest hp f x (hurwitzHeckeScaledIntegral p γ).val=_
        rw [hurwitz_hecke_raw_test,hurwitz_hecke_scalar_unit];rfl
      · exact tsum_congr (fun A=>hurwitz_hecke_raw_test hp f x A)

local instance : Countable HurwitzIntMatrix:=inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
local instance : Countable HurwitzIntSL:=Subtype.val_injective.countable
private instance measurableGamma:MeasurableConstSMul HurwitzIntSL HurwitzRealSL:=
  ⟨fun γ=>measurable_const_mul (hurwitzHeckeRealEmbedding γ)⟩
private instance invariantGamma (μ:Measure HurwitzRealSL) [μ.IsMulLeftInvariant]:
    SMulInvariantMeasure HurwitzIntSL HurwitzRealSL μ:=
  ⟨fun γ _ hs=>(measurePreserving_mul_left μ (hurwitzHeckeRealEmbedding γ)).measure_preimage hs.nullMeasurableSet⟩

theorem hurwitz_sl_period_measurable {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f):Measurable (hurwitzSLPeriod f):=
  Measurable.tsum (fun γ:HurwitzIntSL=>fm.comp (measurable_const_mul (hurwitzHeckeRealEmbedding γ)))

theorem hurwitz_sl_det_measurable {n q:ℕ} (np:0<n) {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f):
    Measurable (hurwitzSLDetPacket (q:=q) np f):=
  Measurable.tsum (fun A:HurwitzHeckeIntegralLayer n q=>fm.comp (measurable_const_mul (hurwitzHeckeUnitMatrix np A)))

theorem hurwitz_finite_step_measurable (p:ℕ) [Fact p.Prime] {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f):
    Measurable (hurwitzFiniteStepTest p f):=by
  unfold hurwitzFiniteStepTest
  exact Finset.measurable_fun_sum _ (fun _ _=>fm.comp (measurable_const_mul _))

theorem hurwitz_hecke_square_unfold (p:ℕ) [Fact p.Prime] {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ) {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f):
    let P:=hurwitzSLPeriod f
    let T:=hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    (∫⁻x in s,T x*T x ∂μ)=((p+1):ℝ≥0∞)*(∫⁻x in s,P x*P x ∂μ)+
      ∑'i:HurwitzHeckeIntegralLayer (p^2) p,∫⁻x,f (A i*x)*f x ∂μ := by
  intro P T A
  let k:=hurwitzFiniteStepTest p f
  let pp:0<p:=(Fact.out:p.Prime).pos
  let hp:0<p^2:=sq_pos_of_pos pp
  let Q:=hurwitzSLDetPacket (q:=p) hp f
  have pm:=hurwitz_sl_period_measurable fm
  have qm:=hurwitz_sl_det_measurable (q:=p) hp fm
  have kmeas:=hurwitz_finite_step_measurable p fm
  have h:=hurwitz_sl_packet_selfadjoint (q:=0) pp fd fm kmeas
  simp_rw [hurwitz_hecke_step_period,hurwitz_hecke_step_square] at h
  apply h.trans
  change (∫⁻x in s,P x*(((p+1):ℝ≥0∞)*P x+Q x) ∂μ)=_
  simp_rw [mul_add,mul_left_comm (P _) ((p+1):ℝ≥0∞)]
  rw [lintegral_add_left (f:=fun x=>((p+1):ℝ≥0∞)*(P x*P x)) (measurable_const.mul (pm.mul pm)) (fun x=>P x*Q x),
    lintegral_const_mul (f:=fun x=>P x*P x) _ (pm.mul pm)]
  exact congrArg (fun z=>((p+1):ℝ≥0∞)*(∫⁻x in s,P x*P x ∂μ)+z) (hurwitz_sl_packet_unfold hp fd fm fm)

theorem hurwitz_hecke_packet_mass (p:ℕ) [Fact p.Prime] {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ) {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f):
    (∫⁻x in s,hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f x ∂μ)=((p+1):ℝ≥0∞)*(∫⁻x,f x ∂μ) := by
  let k:=hurwitzFiniteStepTest p f
  have e:=hurwitz_hecke_period_unfold fd (hurwitz_finite_step_measurable p fm) measurable_const (fun _ _=>rfl) (w:=fun _=>1)
  simp only [mul_one] at e
  simp_rw [←hurwitz_hecke_step_period]
  apply e.trans
  unfold hurwitzFiniteStepTest
  rw [lintegral_finsetSum (f:=fun (i:HurwitzHeckeLine p) x=>f (hurwitzHeckeUnitMatrix (Fact.out:p.Prime).pos (hurwitzHeckeFiniteRep i)*x)) Finset.univ (fun _ _=>fm.comp (measurable_const_mul _))]
  simp_rw [(measurePreserving_mul_left μ _).lintegral_comp_emb (measurableEmbedding_mulLeft _) f]
  simp [HurwitzHeckeLine,ZMod.card,nsmul_eq_mul]
end YoungWu
end

-- HeckeCenteredVariance
section
open MeasureTheory
open scoped ENNReal Classical
namespace YoungWu
open scoped HurwitzOrbit

private theorem centered_real {X:Type*} [MeasurableSpace X] {ν:Measure X}
    (prob:ν Set.univ=1) {T:X→ℝ≥0∞} (tm:Measurable T) {d:ℝ} (dp:0<d)
    (mass:(∫⁻x,T x ∂ν).toReal=d) (mfin:(∫⁻x,T x ∂ν)≠⊤)
    (sfin:(∫⁻x,T x*T x ∂ν)≠⊤):
    (∫x,( (T x).toReal/d-1)^2 ∂ν)=(∫⁻x,T x*T x ∂ν).toReal/d^2-1 := by
  have : IsFiniteMeasure ν:=⟨by rw [prob];exact ENNReal.one_lt_top⟩
  have int1:=integrable_toReal_of_lintegral_ne_top tm.aemeasurable mfin
  have m2:Measurable (fun x=>T x*T x):=tm.mul tm
  have int2:=integrable_toReal_of_lintegral_ne_top m2.aemeasurable sfin
  have e1:=integral_toReal tm.aemeasurable (ae_lt_top tm mfin)
  have e2:=integral_toReal m2.aemeasurable (ae_lt_top m2 sfin)
  let t:=fun x=>(T x).toReal
  have intt:Integrable t ν:=int1
  have intsq:Integrable (fun x=>t x*t x) ν:=by simpa only [t,ENNReal.toReal_mul] using int2
  have m: (∫x,t x ∂ν)=d:=e1.trans mass
  have sq:(∫x,t x*t x ∂ν)=(∫⁻x,T x*T x ∂ν).toReal:=by simpa only [t,ENNReal.toReal_mul] using e2
  have one:(∫_x:X,(1:ℝ) ∂ν)=1:=by simp [measureReal_def,prob]
  have rewrite (x:X):((T x).toReal/d-1)^2=(t x*t x)/d^2-(2/d)*t x+1:=by dsimp [t];ring
  simp_rw [rewrite]
  rw [integral_add (f:=fun x=>t x*t x/d^2-(2/d)*t x) (g:=fun _=>1) ((intsq.div_const _).sub (intt.const_mul _)) (integrable_const (1:ℝ)),
    integral_sub (f:=fun x=>t x*t x/d^2) (g:=fun x=>(2/d)*t x) (intsq.div_const _) (intt.const_mul _),integral_div _ (fun x=>t x*t x),integral_const_mul _ t,sq,m,one]
  field_simp
  ring

theorem hurwitz_hecke_centered_variance (p:ℕ) [Fact p.Prime] {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ) (prob:μ s=1)
    {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f) (one:(∫⁻x,f x ∂μ)=1):
    let P:=hurwitzSLPeriod f
    let T:=hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    let diag:=∫⁻x in s,P x*P x ∂μ
    let corr:=∑'i:HurwitzHeckeIntegralLayer (p^2) p,∫⁻x,f (A i*x)*f x ∂μ
    diag≠⊤ → corr≠⊤ →
    (∫x in s,((T x).toReal/((p:ℝ)+1)-1)^2 ∂μ)=diag.toReal/((p:ℝ)+1)+
      ((p:ℝ)/(p+1))*(corr.toReal/((p:ℝ)*(p+1)))-1 := by
  intro P T A diag corr df cf
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have prob':μ.restrict s Set.univ=1:=by rwa [Measure.restrict_apply_univ]
  have m:(∫⁻x in s,T x ∂μ)=((p+1):ℝ≥0∞):=by
    simpa only [one,mul_one] using hurwitz_hecke_packet_mass p fd fm
  have sq:(∫⁻x in s,T x*T x ∂μ)=((p+1):ℝ≥0∞)*diag+corr:=hurwitz_hecke_square_unfold p fd fm
  have d0:((p+1):ℝ≥0∞)≠⊤:=by finiteness
  have second:((p+1):ℝ≥0∞)*diag≠⊤:=ENNReal.mul_ne_top d0 df
  have realD:((p+1):ℝ≥0∞).toReal=(p:ℝ)+1:=by rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,ENNReal.toReal_natCast]
  rw [centered_real prob' (hurwitz_sl_det_measurable _ fm) (show 0<(p:ℝ)+1 by positivity) (by rw [m,realD]) (m.trans_ne d0)
    (sq.trans_ne (ENNReal.add_ne_top.mpr ⟨second,cf⟩)),sq,ENNReal.toReal_add second cf,ENNReal.toReal_mul,realD]
  field_simp

end YoungWu
end

-- HeckeQuotientAverage
section
open Matrix MeasureTheory
open scoped ENNReal Classical
namespace YoungWu
open scoped HurwitzOrbit

def hurwitzHeckeTransposeFull (n:ℕ):HurwitzDetFull n≃HurwitzDetFull n where
  toFun A:=⟨A.val.transpose,A.val.det_transpose.trans A.2.1,Or.inl rfl⟩
  invFun A:=⟨A.val.transpose,A.val.det_transpose.trans A.2.1,Or.inl rfl⟩
  left_inv:=fun _=>Subtype.ext (Matrix.transpose_transpose _)
  right_inv:=fun _=>Subtype.ext (Matrix.transpose_transpose _)

noncomputable def hurwitzHeckeRowRepresentative {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p):HurwitzRealSL:=
  hurwitzHeckeUnitMatrix (Fact.out:p.Prime).pos (hurwitzHeckeTransposeFull p (hurwitzHeckeFiniteRep i))

noncomputable def hurwitzHeckeQuotientAverage (p:ℕ) [Fact p.Prime] (F:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL):ℝ≥0∞:=
  (∑i:HurwitzHeckeLine p,F (hurwitzHeckeRowRepresentative i*x))/((p+1):ℝ≥0∞)

theorem hurwitz_hecke_quotient_period (p:ℕ) [Fact p.Prime] (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL):
    hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f) x=hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f x/((p+1):ℝ≥0∞) := by
  let pp:0<p:=(Fact.out:p.Prime).pos
  let tr:=hurwitzHeckeTransposeFull
  let a (i:HurwitzHeckeLine p):=hurwitzHeckeFiniteRep i
  let w (A:HurwitzIntMatrix):=hurwitzHeckeRawTest pp f x A.transpose
  let e:HurwitzIntSL≃HurwitzDetFull 1:=hurwitzHeckeDegreeOne.trans (tr 1)
  have r:=hurwitz_hecke_layer_fiber_sum (show p*1=p from mul_one _) w
  simp_rw [hurwitz_hecke_prime_line_count,one_smul] at r
  unfold hurwitzHeckeQuotientAverage
  apply congrArg (fun z:ℝ≥0∞=>z/((p+1):ℝ≥0∞))
  calc
    _ = ∑'i:HurwitzHeckeLine p,hurwitzSLPeriod f (hurwitzHeckeRowRepresentative i*x):=(tsum_fintype _).symm
    _ = ∑'i:HurwitzHeckeLine p,∑'U:HurwitzDetFull 1,w (hurwitzHeckeBasisMatrix i*U.val) := by
      apply tsum_congr;intro i
      rw [←e.tsum_eq (fun U=>w (hurwitzHeckeBasisMatrix i*U.val))]
      apply tsum_congr;intro γ
      let B:=hurwitzHeckeIntegralMul (show 1*p=p from one_mul _) (hurwitzHeckeDegreeOne γ) (tr p (a i))
      have m:(hurwitzHeckeBasisMatrix i*(e γ).val).transpose=B.val:=by change (_*γ.val.transpose).transpose=γ.val*_;rw [Matrix.transpose_mul,Matrix.transpose_transpose];rfl
      change f (hurwitzHeckeRealEmbedding γ*(hurwitzHeckeRowRepresentative i*x))=hurwitzHeckeRawTest pp f x _
      rw [m,hurwitz_hecke_raw_test,show hurwitzHeckeUnitMatrix pp B=
        hurwitzHeckeUnitMatrix (by decide:0<1) (hurwitzHeckeDegreeOne γ)*hurwitzHeckeUnitMatrix pp (tr p (a i)) from hurwitz_hecke_unit_mul ..,
        hurwitz_hecke_unit_one,mul_assoc];rfl
    _ = _ := by
      apply r.trans
      change (∑'A:HurwitzDetFull p,w A.val)=∑'A:HurwitzDetFull p,f (hurwitzHeckeUnitMatrix pp A*x)
      rw [←(tr p).tsum_eq (fun A=>f (hurwitzHeckeUnitMatrix pp A*x))]
      apply tsum_congr;intro A
      exact hurwitz_hecke_raw_test pp f x (tr p A)

theorem hurwitz_hecke_quotient_invariant_period (p:ℕ) [Fact p.Prime] (f:HurwitzRealSL→ℝ≥0∞)
    (γ:HurwitzIntSL) (x:HurwitzRealSL):
    hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f) (γ • x)=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f) x := by
  rw [hurwitz_hecke_quotient_period,hurwitz_hecke_quotient_period]
  apply congrArg (fun z:ℝ≥0∞=>z/((p+1):ℝ≥0∞))
  let pp:0<p:=(Fact.out:p.Prime).pos
  change (∑'A:HurwitzDetFull p,f (hurwitzHeckeUnitMatrix pp A*(hurwitzHeckeRealEmbedding γ*x)))=_
  simp_rw [←mul_assoc,←hurwitz_hecke_layer_right]
  exact (hurwitzHeckeLayerRightEquiv γ).tsum_eq (fun A:HurwitzDetFull p=>f (hurwitzHeckeUnitMatrix pp A*x))

end YoungWu
end

-- HeckeBumpOverlap
section
open Matrix MeasureTheory Real
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

def HurwitzHeckeSmallFrame (z:HurwitzRealSL):Prop:=
  ∀ i j:Fin 2,|z i j-(1:Matrix (Fin 2) (Fin 2) ℝ) i j|≤1/8

private theorem near_inverse {z:HurwitzRealSL} (small:HurwitzHeckeSmallFrame z):
    HurwitzHeckeSmallFrame z⁻¹:=by
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · simpa using small 1 1
  · simpa using small 0 1
  · simpa using small 1 0
  · simpa using small 0 0

private theorem near_entry {z:HurwitzRealSL} (small:HurwitzHeckeSmallFrame z) (i j:Fin 2):|z i j|≤9/8:=by
  let u:ℝ:=(1:Matrix (Fin 2) (Fin 2) ℝ) i j
  have hu:|u|≤1:=by simp [u,Matrix.one_apply];split <;> norm_num
  simpa only [sub_zero] using (abs_sub_le (z i j) u 0).trans (by simpa only [sub_zero] using
    (show |z i j-u|+|u|≤9/8 from by linarith only [small i j,hu]))

theorem hurwitz_hecke_small_overlap {γ:HurwitzIntSL} {z:HurwitzRealSL} (a:HurwitzHeckeSmallFrame z)
    (b:HurwitzHeckeSmallFrame (γ • z)):γ=1:=by
  let g:=γ • z
  let U:Matrix (Fin 2) (Fin 2) ℝ:=g.val
  let V:Matrix (Fin 2) (Fin 2) ℝ:=(z⁻¹).val
  have close:=near_inverse a
  have eqn:(hurwitzHeckeRealEmbedding γ).val-1=(U-1)*V+(V-1):=by
    have ident:U*V=(hurwitzHeckeRealEmbedding γ).val:=by
      change (↑(hurwitzHeckeRealEmbedding γ*z):Matrix (Fin 2) (Fin 2) ℝ)*(↑(z⁻¹):Matrix (Fin 2) (Fin 2) ℝ)=_
      rw [←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel_right]
    rw [sub_mul,one_mul,ident];abel
  apply Subtype.ext;ext i j
  have terms (k:Fin 2):|(U-1) i k*V k j|≤(1/8:ℝ)*(9/8):=by
    rw [abs_mul];exact mul_le_mul (b i k) (near_entry close k j) (abs_nonneg _) (by norm_num)
  have bound:|((hurwitzHeckeRealEmbedding γ).val-1) i j|<1:=by
    rw [eqn,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
    apply (abs_add_le ..).trans_lt
    have row:= (abs_add_le ((U-1) i 0*V 0 j) ((U-1) i 1*V 1 j)).trans (add_le_add (terms 0) (terms 1))
    change |(U-1) i 0*V 0 j+(U-1) i 1*V 1 j|+ |V i j-(1:Matrix (Fin 2) (Fin 2) ℝ) i j| <1
    linarith only [row,close i j]
  have cast:(((1:HurwitzIntMatrix) i j:ℤ):ℝ)=(1:Matrix (Fin 2) (Fin 2) ℝ) i j:=by simp [Matrix.one_apply]
  change |(γ i j:ℝ)-(1:Matrix (Fin 2) (Fin 2) ℝ) i j|<1 at bound
  rw [←cast] at bound
  have zi:|γ i j-(1:HurwitzIntMatrix) i j|<1:=by exact_mod_cast bound
  change γ i j=(1:HurwitzIntMatrix) i j
  have q:=abs_lt.mp zi;omega

private theorem one_packet (f:HurwitzRealSL→ℝ≥0∞) (x:HurwitzRealSL):
    hurwitzSLDetPacket (q:=0) (by decide:0<1) f x=hurwitzSLPeriod f x := by
  change (∑'A:HurwitzDetFull 1,f (hurwitzHeckeUnitMatrix _ A*x))=_
  rw [←hurwitzHeckeDegreeOne.tsum_eq (fun A=>f (hurwitzHeckeUnitMatrix (by decide:0<1) A*x))]
  simp_rw [hurwitz_hecke_unit_one];rfl

theorem hurwitz_hecke_diagonal_unfold_small {μ:Measure HurwitzRealSL} [μ.IsMulLeftInvariant]
    {s:Set HurwitzRealSL} (fd:IsFundamentalDomain HurwitzIntSL s μ) {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f)
    (small:∀x,f x≠0→HurwitzHeckeSmallFrame x):
    (∫⁻x in s,hurwitzSLPeriod f x*hurwitzSLPeriod f x ∂μ)=∫⁻x,f x*f x ∂μ := by
  have eqn:=hurwitz_sl_packet_unfold (q:=0) (by decide:0<1) fd fm fm
  simp_rw [one_packet] at eqn
  rw [eqn,←hurwitzHeckeDegreeOne.tsum_eq (fun A=>∫⁻x,f (hurwitzHeckeUnitMatrix (by decide:0<1) A*x)*f x ∂μ)]
  simp_rw [hurwitz_hecke_unit_one]
  rw [tsum_eq_single 1]
  · simp
  · intro γ ne
    have zero (x:HurwitzRealSL):f (hurwitzHeckeRealEmbedding γ*x)*f x=0:=by
      by_cases h:f x=0
      · rw [h,mul_zero]
      · have van:f (hurwitzHeckeRealEmbedding γ*x)=0:=by
          by_contra nz;exact ne (hurwitz_hecke_small_overlap (small x h) (small _ nz))
        rw [van,zero_mul]
    simp_rw [zero];simp

end YoungWu
end

-- HeckeCorrelationSupport
section
open Matrix MeasureTheory Real Finset
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

structure HurwitzHeckeEntryWindow (α β η:ℝ) (x:HurwitzRealSL):Prop where
  topLeft : |x 0 0-1|≤η
  upper : |x 0 1|≤α
  lower : |x 1 0|≤β
  botRight : |x 1 1-1|≤η

private theorem mul_price {x y α β:ℝ} (h:|x|≤α) (k:|y|≤β) : |x*y|≤α*β:=by
  rw [abs_mul];exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem unit_price {x η:ℝ} (h:|x-1|≤η) (e:η≤1) : |x|≤2:=by
  have t:=abs_add_le (x-1) 1
  rw [sub_add_cancel,abs_one] at t;linarith

private theorem diag_price {x y η:ℝ} (h:|x-1|≤η) (k:|y-1|≤η) (e:η≤1):
    |x*y-1|≤3*η:=by
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  exact (abs_add_le ..).trans ((add_le_add (mul_price h (unit_price k e)) k).trans_eq (by ring))

theorem hurwitz_hecke_relative_window {α β η:ℝ} (ep:η≤1) (ab:α*β≤η) {g z:HurwitzRealSL}
    (w:HurwitzHeckeEntryWindow α β η g) (u:HurwitzHeckeEntryWindow α β η z):
    HurwitzHeckeEntryWindow (4*α) (4*β) (4*η) (g*z⁻¹) := by
  have prod (i j:Fin 2): (g*z⁻¹) i j=g i 0*(z.val.adjugate) 0 j+g i 1*(z.val.adjugate) 1 j:=by
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · rw [prod,Matrix.adjugate_fin_two];dsimp
    rw [show g 0 0*z 1 1+g 0 1*(-z 1 0)-1=(g 0 0*z 1 1-1)-(g 0 1*z 1 0) by ring]
    exact (abs_sub ..).trans ((add_le_add (diag_price w.topLeft u.botRight ep) ((mul_price w.upper u.lower).trans ab)).trans_eq (by ring))
  · rw [prod,Matrix.adjugate_fin_two];dsimp
    simp only [mul_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg];linarith only [mul_price (unit_price w.topLeft ep) u.upper,mul_price w.upper (unit_price u.topLeft ep)])
  · rw [prod,Matrix.adjugate_fin_two];dsimp
    simp only [mul_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg];linarith only [mul_price w.lower (unit_price u.botRight ep),mul_price (unit_price w.botRight ep) u.lower])
  · rw [prod,Matrix.adjugate_fin_two];dsimp
    rw [show g 1 0*(-z 0 1)+g 1 1*z 0 0-1=(g 1 1*z 0 0-1)-(g 1 0*z 0 1) by ring]
    have lim:=mul_price w.lower u.upper;rw [mul_comm β α] at lim
    exact (abs_sub ..).trans ((add_le_add (diag_price w.botRight u.topLeft ep) (lim.trans ab)).trans_eq (by ring))

theorem hurwitz_hecke_window_small {α β η:ℝ} {x:HurwitzRealSL} (w:HurwitzHeckeEntryWindow α β η x)
    (a:α≤1/8) (b:β≤1/8) (e:η≤1/8):HurwitzHeckeSmallFrame x:=by
  intro i j;fin_cases i <;> fin_cases j
  · simpa using w.topLeft.trans e
  · simpa using w.upper.trans a
  · simpa using w.lower.trans b
  · simpa using w.botRight.trans e

theorem hurwitz_hecke_correlation_support {n q:ℕ} (np:0<n) (A:HurwitzHeckeIntegralLayer n q)
    {α β η:ℝ} (ep:η≤1) (ab:α*β≤η) {f:HurwitzRealSL→ℝ≥0∞}
    (supp:∀x,f x≠0→HurwitzHeckeEntryWindow α β η x) (μ:Measure HurwitzRealSL)
    (corr:(∫⁻x,f (hurwitzHeckeUnitMatrix np A*x)*f x ∂μ)≠0):
    let s:=sqrt (n:ℝ)
    |(A.val 0 0:ℝ)-s|≤4*η*s ∧ |(A.val 0 1:ℝ)|≤4*α*s ∧
    |(A.val 1 0:ℝ)|≤4*β*s ∧ |(A.val 1 1:ℝ)-s|≤4*η*s := by
  intro s
  have existsx:∃x, f (hurwitzHeckeUnitMatrix np A*x)*f x≠0:=by
    by_contra! no;exact corr (by simp [no])
  obtain ⟨x,h⟩:=existsx
  have w:=hurwitz_hecke_relative_window ep ab (supp _ (left_ne_zero_of_mul h)) (supp _ (right_ne_zero_of_mul h))
  rw [mul_inv_cancel_right] at w
  have sp:0<s:=sqrt_pos.mpr (Nat.cast_pos.mpr np)
  have pay {a b t:ℝ} (h:|s⁻¹*a-b|≤t) : |a-b*s|≤t*s:=by
    calc
      _ = |(s⁻¹*a-b)*s| := by congr 1;field_simp
      _ = |s⁻¹*a-b| * s:=by rw [abs_mul,abs_of_pos sp]
      _ ≤ _:=mul_le_mul_of_nonneg_right h sp.le
  have a:=pay (a:=A.val 0 0) (b:=1) w.topLeft
  have b:=pay (a:=A.val 0 1) (b:=0) (t:=4*α) (by rw [sub_zero];exact w.upper)
  have c:=pay (a:=A.val 1 0) (b:=0) (t:=4*β) (by rw [sub_zero];exact w.lower)
  have d:=pay (a:=A.val 1 1) (b:=1) w.botRight
  exact ⟨by simpa using a,by simpa using b,by simpa using c,by simpa using d⟩

end YoungWu
end

-- HeckeProbabilityVariance
section
open MeasureTheory
open scoped ENNReal Classical
namespace YoungWu
open scoped HurwitzOrbit

instance hurwitz_probability_haar_left_invariant : hurwitzProbabilityHaar.IsMulLeftInvariant:=by
  unfold hurwitzProbabilityHaar;infer_instance

theorem hurwitz_hecke_probability_variance (p:ℕ) [Fact p.Prime]
    {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f) (one:(∫⁻x,f x ∂hurwitzProbabilityHaar)=1):
    let P:=hurwitzSLPeriod f
    let H:=hurwitzHeckeQuotientAverage p P
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    let diag:=∫⁻x in hurwitzFrameDomain,P x*P x ∂hurwitzProbabilityHaar
    let corr:=∑'i:HurwitzHeckeIntegralLayer (p^2) p,∫⁻x,f (A i*x)*f x ∂hurwitzProbabilityHaar
    diag≠⊤ → corr≠⊤ →
    (∫x in hurwitzFrameDomain,((H x).toReal-1)^2 ∂hurwitzProbabilityHaar)=
      diag.toReal/((p:ℝ)+1)+((p:ℝ)/(p+1))*(corr.toReal/((p:ℝ)*(p+1)))-1 := by
  intro P H A diag corr df cf
  have core:=hurwitz_hecke_centered_variance p hurwitz_probability_fundamental hurwitz_probability_domain fm one df cf
  have dem:((p+1):ℝ≥0∞).toReal=(p:ℝ)+1:=by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,ENNReal.toReal_natCast]
  have eqn (x:HurwitzRealSL):(H x).toReal=(hurwitzSLDetPacket (q:=0) (Fact.out:p.Prime).pos f x).toReal/((p:ℝ)+1):=by
    change (hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f) x).toReal=_
    rw [hurwitz_hecke_quotient_period,ENNReal.toReal_div,dem]
  simpa only [eqn] using core

end YoungWu
end

-- HeckeFiniteCorrelation
section
open Matrix MeasureTheory Real Finset
open scoped ENNReal Classical
namespace YoungWu
open scoped HurwitzOrbit

noncomputable def hurwitzHeckeCorrelationWindow (n q:ℕ) (α β η:ℝ):Finset (HurwitzHeckeIntegralLayer n q):=
  let s:=sqrt (n:ℝ)
  let row (i j:Fin 2):Finset ℤ:=
    let center:ℝ:=if i=j then s else 0
    let width:ℝ:=if i=j then 4*η*s else if i=0 then 4*α*s else 4*β*s
    Icc ⌈center-width⌉ ⌊center+width⌋
  let matrices:Finset HurwitzIntMatrix:=Fintype.piFinset (fun i=>Fintype.piFinset (row i))
  matrices.preimage Subtype.val Subtype.val_injective.injOn

theorem hurwitz_hecke_window_mem {n q:ℕ} (A:HurwitzHeckeIntegralLayer n q) (α β η:ℝ):
    A∈hurwitzHeckeCorrelationWindow n q α β η ↔
    let s:=sqrt (n:ℝ)
    |(A.val 0 0:ℝ)-s|≤4*η*s ∧ |(A.val 0 1:ℝ)|≤4*α*s ∧
    |(A.val 1 0:ℝ)|≤4*β*s ∧ |(A.val 1 1:ℝ)-s|≤4*η*s := by
  let s:=sqrt (n:ℝ)
  have cut (z:ℤ) (c r:ℝ): z∈Icc ⌈c-r⌉ ⌊c+r⌋ ↔ |(z:ℝ)-c|≤r:=by
    rw [mem_Icc,Int.ceil_le,Int.le_floor,abs_le];constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  unfold hurwitzHeckeCorrelationWindow
  constructor
  · intro h
    have xy:=Finset.mem_preimage.mp h
    have h' (i j:Fin 2):=Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp xy i) j
    exact ⟨by simpa using (cut _ _ _).mp (h' 0 0),by simpa using (cut _ _ _).mp (h' 0 1),
      by simpa using (cut _ _ _).mp (h' 1 0),by simpa using (cut _ _ _).mp (h' 1 1)⟩
  · rintro ⟨a,b,c,d⟩
    apply Finset.mem_preimage.mpr
    apply Fintype.mem_piFinset.mpr;intro i
    apply Fintype.mem_piFinset.mpr;intro j
    apply (cut _ _ _).mpr
    fin_cases i <;> fin_cases j <;> simp_all

theorem hurwitz_hecke_finite_correlation {n q:ℕ} (np:0<n) {α β η:ℝ} (ep:η≤1) (ab:α*β≤η)
    {f:HurwitzRealSL→ℝ≥0∞} (supp:∀x,f x≠0→HurwitzHeckeEntryWindow α β η x) (μ:Measure HurwitzRealSL):
    let G:=fun A:HurwitzHeckeIntegralLayer n q=>∫⁻x,f (hurwitzHeckeUnitMatrix np A*x)*f x ∂μ
    (∑'A,G A)=∑A∈hurwitzHeckeCorrelationWindow n q α β η,G A := by
  intro G;apply tsum_eq_sum;intro A out
  by_contra nz;exact out ((hurwitz_hecke_window_mem A α β η).mpr (hurwitz_hecke_correlation_support np A ep ab supp μ nz))

theorem hurwitz_hecke_single_corr_finite {μ:Measure HurwitzRealSL} {f:HurwitzRealSL→ℝ≥0∞}
    (fm:Measurable f) (mass:(∫⁻x,f x ∂μ)≠⊤) {K:ℝ≥0∞} (kn:K≠⊤) (cap:∀x,f x≤K) (A:HurwitzRealSL):
    (∫⁻x,f (A*x)*f x ∂μ)≠⊤:=by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top kn mass)
  rw [←lintegral_const_mul K fm]
  exact lintegral_mono (fun x=>mul_le_mul_of_nonneg_right (cap _) (bot_le))

theorem hurwitz_hecke_bounded_bump_variance (p:ℕ) [Fact p.Prime]
    {α β η:ℝ} (a:α≤1/8) (b:β≤1/8) (e:η≤1/8) (ab:α*β≤η)
    {f:HurwitzRealSL→ℝ≥0∞} (fm:Measurable f) (one:(∫⁻x,f x ∂hurwitzProbabilityHaar)=1)
    {K:ℝ≥0∞} (kn:K≠⊤) (cap:∀x,f x≤K) (supp:∀x,f x≠0→HurwitzHeckeEntryWindow α β η x):
    let μ:=hurwitzProbabilityHaar
    let H:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f)
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    (∫x in hurwitzFrameDomain,((H x).toReal-1)^2 ∂μ)=
      (∫⁻x,f x*f x ∂μ).toReal/((p:ℝ)+1)+
      ((p:ℝ)/(p+1))*((∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β η,(∫⁻x,f (A i*x)*f x ∂μ).toReal)/((p:ℝ)*(p+1)))-1 := by
  intro μ H A
  let G:=fun i:HurwitzHeckeIntegralLayer (p^2) p=>∫⁻x,f (A i*x)*f x ∂μ
  have dd:=hurwitz_hecke_diagonal_unfold_small hurwitz_probability_fundamental fm (fun x h=>hurwitz_hecke_window_small (supp x h) a b e)
  have fin (k:HurwitzRealSL): (∫⁻x,f (k*x)*f x ∂μ)≠⊤:=hurwitz_hecke_single_corr_finite fm (one.trans_ne ENNReal.one_ne_top) kn cap k
  have dfin:(∫⁻x in hurwitzFrameDomain,hurwitzSLPeriod f x*hurwitzSLPeriod f x ∂μ)≠⊤:=by
    rw [dd];simpa only [one_mul] using fin 1
  have cut:(∑'i,G i)=∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β η,G i:=
    hurwitz_hecke_finite_correlation _ (by linarith) ab supp μ
  have each (i:HurwitzHeckeIntegralLayer (p^2) p):G i≠⊤:=fin (A i)
  have finite:(∑'i,G i)≠⊤:=cut.trans_ne (ENNReal.sum_ne_top.mpr (fun i _=>each i))
  have main:=hurwitz_hecke_probability_variance p fm one dfin finite
  change _=(∫⁻x in hurwitzFrameDomain,hurwitzSLPeriod f x*hurwitzSLPeriod f x ∂μ).toReal/_+_*((∑'i,G i).toReal/_)-1 at main
  rw [dd,cut,ENNReal.toReal_sum (fun i _=>each i)] at main
  exact main

end YoungWu
end

-- HeckeKernelNormalization
section
open Real Matrix Set MeasureTheory Finset
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzPositiveBump (α β η:ℝ) (g:SL(2,ℝ)):ℝ≥0∞:=
  ENNReal.ofReal (hurwitzRealBump α β η g)
noncomputable def hurwitzRealOverlap (α β η:ℝ) (g:SL(2,ℝ)):ℝ:=
  (∫⁻x:SL(2,ℝ),hurwitzPositiveBump α β η (g*x)*hurwitzPositiveBump α β η x ∂hurwitzProbabilityHaar).toReal

theorem hurwitz_probability_haar_right (A:SL(2,ℝ)):MeasurePreserving (fun g:SL(2,ℝ)=>g*A) hurwitzProbabilityHaar hurwitzProbabilityHaar:=by
  have p:=hurwitz_real_haar_right A
  refine ⟨p.measurable,?_⟩
  rw [hurwitzProbabilityHaar,Measure.map_smul,p.map_eq];exact p.measurable.aemeasurable

theorem hurwitz_bump_uniform_cap {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀g:SL(2,ℝ),hurwitzPositiveBump α β η g≤K:=by
  let f:=hurwitzRealBump α β η
  obtain ⟨C,bnd⟩:=(hurwitz_real_bump_compact ap bp ep eh ab).exists_bound_of_continuousOn (hurwitz_real_bump_continuous ..).continuousOn
  refine ⟨ENNReal.ofReal (max C 0),ENNReal.ofReal_ne_top,?_⟩
  intro g;apply ENNReal.ofReal_le_ofReal
  by_cases q:f g=0
  · exact q ▸ le_max_right ..
  · exact (le_abs_self (f g)).trans ((bnd g (subset_closure q)).trans (le_max_left ..))

theorem hurwitz_overlap_integral_eq (α β η:ℝ) (g:SL(2,ℝ)) (pos:∀x,0≤hurwitzRealBump α β η x):
    hurwitzRealOverlap α β η g=∫x:SL(2,ℝ),hurwitzRealBump α β η (g*x)*hurwitzRealBump α β η x ∂hurwitzProbabilityHaar:=by
  have m:Measurable (hurwitzPositiveBump α β η):=(hurwitz_real_bump_continuous α β η).measurable.ennreal_ofReal
  have mg:Measurable (fun x:SL(2,ℝ)=>hurwitzPositiveBump α β η (g*x)*hurwitzPositiveBump α β η x):=(m.comp (measurable_const_mul g)).mul m
  have eq:=integral_toReal (μ:=hurwitzProbabilityHaar) mg.aemeasurable (Filter.Eventually.of_forall (fun _=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  rw [hurwitzRealOverlap,←eq]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro x
  simp only [hurwitzPositiveBump,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pos _)]

theorem hurwitz_overlap_mass {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    (∫g:SL(2,ℝ),hurwitzRealOverlap α β η g ∂hurwitzProbabilityHaar)=1:=by
  let μ:=hurwitzProbabilityHaar
  let f:=hurwitzPositiveBump α β η
  let W:=fun g:SL(2,ℝ)=>∫⁻x,f (g*x)*f x ∂μ
  have mf:Measurable f:=(hurwitz_real_bump_continuous α β η).measurable.ennreal_ofReal
  have one:(∫⁻x,f x ∂μ)=1:=hurwitz_real_bump_lmass ap bp ep eh ab
  have w:Measurable (fun z:SL(2,ℝ)×SL(2,ℝ)=>f (z.1*z.2)*f z.2):=(mf.comp measurable_mul).mul (mf.comp measurable_snd)
  have mw:Measurable W:=w.lintegral_prod_right'
  have mass:(∫⁻g,W g ∂μ)=1:=by
    change (∫⁻g,∫⁻x,f (g*x)*f x ∂μ ∂μ)=_
    rw [←lintegral_prod _ w.aemeasurable,lintegral_prod_symm _ w.aemeasurable]
    have each (x:SL(2,ℝ)):(∫⁻g,f (g*x)*f x ∂μ)=f x:=by
      have h:Measurable (fun g:SL(2,ℝ)=>f (g*x)):=mf.comp (measurable_mul_const x)
      have v:(∫⁻g,f (g*x) ∂μ)=∫⁻g,f g ∂μ:=(hurwitz_probability_haar_right x).lintegral_comp_emb (measurableEmbedding_mulRight _) f
      rw [lintegral_mul_const _ h,v,one,one_mul]
    simpa only [each] using one
  change (∫g,(W g).toReal ∂μ)=1
  rw [integral_toReal mw.aemeasurable (ae_lt_top mw (mass.trans_ne ENNReal.one_ne_top)),mass,ENNReal.toReal_one]

end YoungWu
end

-- HeckeRowOscillation
section
open Matrix Real Set Finset
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

def HurwitzRowPerturbation (A B δ:ℝ) (u:SL(2,ℝ)):Prop:=
  |u 0 0-1|≤δ ∧ |u 1 1-1|≤δ ∧ B*|u 0 1|≤A*δ ∧ A*|u 1 0|≤B*δ

theorem hurwitz_bump_row_perturbation {A B α β η δ:ℝ} (a0:0≤A) (b0:0≤B) (ap:0<α) (bp:0<β)
    (ep:0<η) (eh:η≤1/2) (ab:α*β≤η) (d:4*η≤δ) (ba:B*α≤A*δ) (ca:A*β≤B*δ)
    {g:SL(2,ℝ)} (ng:hurwitzPositiveBump α β η g≠0):HurwitzRowPerturbation A B δ g:=by
  have nz:hurwitzRealBump α β η g≠0:=fun z=>ng (by simp [hurwitzPositiveBump,z])
  obtain ⟨u,v,w,z⟩:=hurwitz_real_bump_support ap bp ep eh ab nz
  exact ⟨u.trans d,z.trans (by linarith only [d,ep]),(mul_le_mul_of_nonneg_left v b0).trans ba,(mul_le_mul_of_nonneg_left w a0).trans ca⟩

private theorem perturb_inv {A B δ:ℝ} {u:SL(2,ℝ)} (hu:HurwitzRowPerturbation A B δ u):HurwitzRowPerturbation A B δ u⁻¹:=by
  change |u⁻¹.val 0 0-1|≤δ ∧ |u⁻¹.val 1 1-1|≤δ ∧ B*|u⁻¹.val 0 1|≤A*δ ∧ A*|u⁻¹.val 1 0|≤B*δ
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two];dsimp
  simpa only [abs_neg] using And.intro hu.2.1 (And.intro hu.1 hu.2.2)

private theorem coord_move {A B δ:ℝ} (ap:0<A) (bp:0<B) (_d0:0≤δ) {u:SL(2,ℝ)} (hu:HurwitzRowPerturbation A B δ u)
    (g:SL(2,ℝ)) (v:HurwitzPrimitiveVector) (hx:|(hurwitzModularRow g v.val).1|≤2*A) (hy:|(hurwitzModularRow g v.val).2|≤B):
    let x:=hurwitzModularRow g v.val
    let y:=hurwitzModularRow (g*u) v.val
    |y.1-x.1|/A+|y.2-x.2|/B≤6*δ:=by
  intro x y
  have e1:y.1-x.1=x.1*(u 1 1-1)+x.2*u 0 1:=by
    dsimp only [x,y,hurwitzModularRow]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have e2:y.2-x.2=x.1*u 1 0+x.2*(u 0 0-1):=by
    dsimp only [x,y,hurwitzModularRow]
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have p:|y.1-x.1|≤3*δ*A:=by
    rw [e1];apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
    have a:=mul_le_mul hx hu.2.1 (abs_nonneg _) (by positivity:0≤2*A)
    have b:=(mul_le_mul_of_nonneg_right hy (abs_nonneg (u 0 1))).trans hu.2.2.1
    linarith only [a,b]
  have q:|y.2-x.2|≤3*δ*B:=by
    rw [e2];apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
    have a:=mul_le_mul_of_nonneg_right hx (abs_nonneg (u 1 0))
    have b:=mul_le_mul hy hu.1 (abs_nonneg _) bp.le
    linarith only [a,b,hu.2.2.2]
  linarith only [(div_le_iff₀ ap).mpr p,(div_le_iff₀ bp).mpr q]

private noncomputable def ids (g:SL(2,ℝ)) {A:ℝ} (ap:0<A) (B:ℝ):Finset HurwitzPrimitiveVector:=
  ((hurwitz_primitive_window_finite g (B:=B) ap).preimage Subtype.val_injective.injOn).toFinset

private theorem ids_iff (g:SL(2,ℝ)) {A:ℝ} (ap:0<A) (B:ℝ) (v:HurwitzPrimitiveVector):
    v∈ids g ap B ↔ v.val∈hurwitzRowWindow g A B:=by simp [ids]

private theorem ids_card (g:SL(2,ℝ)) {A:ℝ} (ap:0<A) (B:ℝ):
    (ids g ap B).card≤2*⌈4*A*B⌉₊+1:=by
  have c:=hurwitz_primitive_window_card g ap ((ids g ap B).image Subtype.val) (fun _ hv=>by
    obtain ⟨v,hw,rfl⟩:=mem_image.mp hv;exact (ids_iff g ap B v).mp hw)
  simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using c

theorem hurwitz_siegel_row_oscillation {A B δ L:ℝ} (ap:0<A) (bp:0<B) (d0:0≤δ) (l0:0≤L)
    (f:(ℝ×ℝ)→ℂ) (scope:∀x,f x≠0→A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B)
    (lip:∀x y,‖f x-f y‖≤L*(|x.1-y.1|/A+|x.2-y.2|/B))
    {u:SL(2,ℝ)} (hu:HurwitzRowPerturbation A B δ u) (g:SL(2,ℝ)):
    ‖hurwitzPrimitiveSiegel f (g*u)-hurwitzPrimitiveSiegel f g‖≤12*((2*⌈4*A*B⌉₊+1:ℕ):ℝ)*L*δ:=by
  let S:=ids g ap B ∪ ids (g*u) ap B
  have eq (z:SL(2,ℝ)) (inc:ids z ap B⊆S):hurwitzPrimitiveSiegel f z=∑v∈S,f (hurwitzModularRow z v.val):=by
    apply tsum_eq_sum;intro v hv;by_contra nz
    exact hv (inc ((ids_iff ..).mpr ⟨v.property,scope _ nz⟩))
  have localbd (z u:SL(2,ℝ)) (hu:HurwitzRowPerturbation A B δ u) (v:HurwitzPrimitiveVector) (hit:v∈ids z ap B):
      ‖f (hurwitzModularRow (z*u) v.val)-f (hurwitzModularRow z v.val)‖≤L*(6*δ):=by
    obtain ⟨_,lo,up,vert⟩:v.val∈hurwitzRowWindow z A B:=(ids_iff ..).mp hit
    apply (lip _ _).trans;apply mul_le_mul_of_nonneg_left _ l0
    exact coord_move ap bp d0 hu z v (by rw [abs_of_pos (ap.trans_le lo)];exact up) vert
  rw [eq (g*u) Finset.subset_union_right,eq g Finset.subset_union_left,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have size:(S.card:ℝ)≤2*((2*⌈4*A*B⌉₊+1:ℕ):ℝ):=by
    have w: S.card≤(2*⌈4*A*B⌉₊+1)+(2*⌈4*A*B⌉₊+1):=(Finset.card_union_le ..).trans (Nat.add_le_add (ids_card g ap B) (ids_card (g*u) ap B))
    have wr: (S.card:ℝ)≤((2*⌈4*A*B⌉₊+1:ℕ):ℝ)+((2*⌈4*A*B⌉₊+1:ℕ):ℝ):=by exact_mod_cast w
    linarith
  calc
    _≤∑_∈S,L*(6*δ):=by
      apply sum_le_sum;intro v hv
      rcases mem_union.mp hv with h|h
      · exact localbd g u hu v h
      · rw [norm_sub_rev];simpa only [mul_inv_cancel_right] using localbd (g*u) u⁻¹ (perturb_inv hu) v h
    _=(S.card:ℝ)*(L*(6*δ)):=by simp
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right size (mul_nonneg l0 (by positivity:0≤6*δ))]

end YoungWu
end

-- OrbitGainProfile
section
open Real MeasureTheory Set
open scoped Classical MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu

def HurwitzOrbitInside (ρ : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ z, f z ≠ 0 → 1+ρ ≤ z.1 ∧ z.1 ≤ 2-ρ ∧ |z.2| ≤ 1-ρ

abbrev HurwitzOrbitPlane := ℝ × ℝ
abbrev HurwitzOrbitStep := ℝ × HurwitzOrbitPlane × HurwitzOrbitPlane

def hurwitzOrbitStepBox : Set HurwitzOrbitStep :=
  Icc (0,(-1,-1),(-1,-1)) (1,(1,1),(1,1))

noncomputable def hurwitzOrbitVelocity (q : HurwitzOrbitStep) (z : HurwitzOrbitPlane) : HurwitzOrbitPlane :=
  (q.2.1.1*z.1+q.2.1.2*z.2,q.2.2.1*z.1+q.2.2.2*z.2)

noncomputable def hurwitzOrbitNext (q : HurwitzOrbitStep) (z : HurwitzOrbitPlane) : HurwitzOrbitPlane :=
  z+q.1 • hurwitzOrbitVelocity q z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def orbitSlopeIntegrand (f : E × HurwitzOrbitPlane → ℂ)
    (w : ((E × HurwitzOrbitStep) × HurwitzOrbitPlane) × ℝ) : ℂ :=
  let v := hurwitzOrbitVelocity w.1.1.2 w.1.2
  fderiv ℝ f (w.1.1.1,w.1.2+(w.2*w.1.1.2.1) • v) (0,v)

noncomputable def hurwitzOrbitSlope (f : E × HurwitzOrbitPlane → ℂ)
    (w : (E × HurwitzOrbitStep) × HurwitzOrbitPlane) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, orbitSlopeIntegrand f (w,t)

private theorem slope_integrand_smooth (f : E × HurwitzOrbitPlane → ℂ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (orbitSlopeIntegrand f) := by
  have df : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold orbitSlopeIntegrand hurwitzOrbitVelocity
  fun_prop

theorem hurwitz_orbit_slope_smooth (f : E × HurwitzOrbitPlane → ℂ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hurwitzOrbitSlope f) := by
  have c : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  exact ContDiff.parametric_integral (𝕜:=ℝ) c (by rfl) c.measure_lt_top.ne (slope_integrand_smooth f hf)

theorem hurwitz_orbit_slope_difference (f : E × HurwitzOrbitPlane → ℂ)
    (hf : ContDiff ℝ ∞ f) (a : E) (q : HurwitzOrbitStep) (z : HurwitzOrbitPlane) :
    f (a,hurwitzOrbitNext q z) - f (a,z) = q.1 • hurwitzOrbitSlope f ((a,q),z) := by
  let v := hurwitzOrbitVelocity q z
  let P := fun t : ℝ => (a,z+(t*q.1) • v)
  let D := fun t : ℝ => orbitSlopeIntegrand f (((a,q),z),t)
  have hD : Continuous D := (slope_integrand_smooth f hf).continuous.comp (continuous_const.prodMk continuous_id)
  have deriv (t : ℝ) : HasDerivAt (fun s => f (P s)) (q.1 • D t) t := by
    have hp : HasDerivAt P (q.1 • (0,v) : E × HurwitzOrbitPlane) t := by
      have hv := (((hasDerivAt_id' t).mul_const q.1).smul_const v).const_add z
      simpa only [P,Prod.smul_mk,smul_zero,one_mul] using (hasDerivAt_const t a).prodMk hv
    have h := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hp
    rw [map_smul] at h
    exact h
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => deriv t) (hD.const_smul q.1 |>.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc, integral_smul] at e
  simpa only [P,one_mul,zero_mul,zero_smul,add_zero,hurwitzOrbitNext,v,D,hurwitzOrbitSlope] using e.symm

private theorem velocity_bound (q : HurwitzOrbitStep) (hq : q ∈ hurwitzOrbitStepBox)
    (z : HurwitzOrbitPlane) :
    |(hurwitzOrbitVelocity q z).1| ≤ |z.1|+|z.2| ∧
    |(hurwitzOrbitVelocity q z).2| ≤ |z.1|+|z.2| := by
  have one {a b : ℝ} (h : |a| ≤ 1) (k : |b| ≤ 1) : |a*z.1+b*z.2| ≤ |z.1|+|z.2| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h) (mul_le_of_le_one_left (abs_nonneg _) k)
  exact ⟨one (abs_le.mpr ⟨hq.1.2.1.1,hq.2.2.1.1⟩) (abs_le.mpr ⟨hq.1.2.1.2,hq.2.2.1.2⟩),
    one (abs_le.mpr ⟨hq.1.2.2.1,hq.2.2.2.1⟩) (abs_le.mpr ⟨hq.1.2.2.2,hq.2.2.2.2⟩)⟩

theorem hurwitz_orbit_slope_inside (f : E × HurwitzOrbitPlane → ℂ)
    (hf : ContDiff ℝ ∞ f) (a : E) (q : HurwitzOrbitStep) (hq : q ∈ hurwitzOrbitStepBox)
    {ρ : ℝ} (r : 0 < ρ) (hp : 0 < q.1) (d : q.1 ≤ 1/4) (s : q.1 ≤ ρ/12)
    (scope : HurwitzOrbitInside ρ (fun z => f (a,z))) :
    HurwitzOrbitInside (ρ/2) (fun z => hurwitzOrbitSlope f ((a,q),z)) := by
  intro z hz
  by_cases h : f (a,z) ≠ 0
  · obtain ⟨l,u,b⟩ := scope z h
    exact ⟨by linarith,by linarith,by linarith⟩
  let y := hurwitzOrbitNext q z
  have hy : f (a,y) ≠ 0 := by
    intro bad
    have eqn := hurwitz_orbit_slope_difference f hf a q z
    change f (a,y)-f (a,z) = _ at eqn
    rw [bad,not_ne_iff.mp h,sub_zero] at eqn
    exact (smul_ne_zero hp.ne' hz) eqn.symm
  obtain ⟨lo,hi,v⟩ := scope y hy
  let Z := |z.1| + |z.2|
  have zp : 0 ≤ Z := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have bd := velocity_bound q hq z
  have dx : |y.1-z.1| ≤ q.1*Z := by
    change |z.1+q.1*(hurwitzOrbitVelocity q z).1-z.1| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left bd.1 hp.le
  have dy : |y.2-z.2| ≤ q.1*Z := by
    change |z.2+q.1*(hurwitzOrbitVelocity q z).2-z.2| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left bd.2 hp.le
  have sx : |z.1| ≤ y.1 + q.1*Z := by
    apply abs_le.mpr
    constructor <;> linarith only [lo,r,(abs_le.mp dx).1,(abs_le.mp dx).2]
  have sy : |z.2| ≤ 1-ρ + q.1*Z := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,(abs_le.mp dy).1,(abs_le.mp dy).2]
  have six : Z ≤ 6 := by
    have t : Z ≤ y.1 + q.1*Z + (1-ρ + q.1*Z) := add_le_add sx sy
    linarith only [r,hi,t,mul_le_mul_of_nonneg_right d zp]
  have small := mul_le_mul s six zp (show 0 ≤ ρ/12 by positivity)
  exact ⟨by linarith only [lo,(abs_le.mp dx).2,small],
    by linarith only [hi,(abs_le.mp dx).1,small],by linarith only [sy,small]⟩

end YoungWu
end

-- OrbitGainPartition
section
open Real Finset Set Filter
open scoped ContDiff ComplexConjugate
namespace YoungWu

noncomputable def hurwitzOrbitWindow (x : ℝ) : ℝ :=
  smoothTransition (8*x-9) - smoothTransition (8*(x/(6/5))-9)

theorem hurwitz_orbit_window_smooth : ContDiff ℝ ∞ hurwitzOrbitWindow :=
  (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 8*x-9))).sub
    (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 8*(x/(6/5))-9)))

theorem hurwitz_orbit_window_bounds (x : ℝ) :
    0 ≤ hurwitzOrbitWindow x ∧ hurwitzOrbitWindow x ≤ 1 := by
  unfold hurwitzOrbitWindow
  refine ⟨?_,(sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)⟩
  apply sub_nonneg.mpr
  by_cases h : 0 ≤ x
  · exact smoothTransition.monotone (by linarith)
  · rw [smoothTransition.zero_of_nonpos (show 8*(x/(6/5))-9 ≤ 0 by linarith)]
    exact smoothTransition.nonneg _

theorem hurwitz_orbit_window_support {x : ℝ} (h : hurwitzOrbitWindow x ≠ 0) :
    9/8 < x ∧ x < 3/2 := by
  unfold hurwitzOrbitWindow at h
  constructor
  · by_contra! e
    exact h (sub_eq_zero.mpr ((smoothTransition.zero_of_nonpos (by linarith)).trans
      (smoothTransition.zero_of_nonpos (by linarith)).symm))
  · by_contra! e
    exact h (sub_eq_zero.mpr ((smoothTransition.one_of_one_le (by linarith)).trans
      (smoothTransition.one_of_one_le (by linarith)).symm))

theorem hurwitz_orbit_window_sum (x : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, hurwitzOrbitWindow (x/(6/5)^i)) =
      smoothTransition (8*x-9) - smoothTransition (8*(x/(6/5)^N)-9) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,hurwitzOrbitWindow,pow_succ,div_div]
    ring_nf

theorem hurwitz_orbit_partition (x : ℝ) (N : ℕ) (lo : 5/4 ≤ x) (hi : x/(6/5)^N ≤ 9/8) :
    (∑ i ∈ Finset.range N, hurwitzOrbitWindow (x/(6/5)^i)) = 1 := by
  rw [hurwitz_orbit_window_sum,smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith),sub_zero]

noncomputable def hurwitzOrbitOrdinate (b : Bool) (z : HurwitzOrbitPlane) : ℝ :=
  if b then -z.2 else z.2

noncomputable def hurwitzOrbitWindowPair (b : Bool) (z : HurwitzOrbitPlane) : ℝ :=
  hurwitzOrbitWindow z.1 * hurwitzOrbitWindow (2*hurwitzOrbitOrdinate b z)

theorem hurwitz_orbit_pair_smooth (b : Bool) :
    ContDiff ℝ ∞ (hurwitzOrbitWindowPair b) := by
  apply (hurwitz_orbit_window_smooth.comp contDiff_fst).mul
  apply hurwitz_orbit_window_smooth.comp
  cases b <;> simp only [hurwitzOrbitOrdinate, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem hurwitz_orbit_pair_support (b : Bool) (z : HurwitzOrbitPlane)
    (h : hurwitzOrbitWindowPair b z ≠ 0) :
    9/8 < z.1 ∧ z.1 < 3/2 ∧ 9/16 < hurwitzOrbitOrdinate b z ∧ hurwitzOrbitOrdinate b z < 3/4 := by
  have hx := hurwitz_orbit_window_support (left_ne_zero_of_mul h)
  have hy := hurwitz_orbit_window_support (right_ne_zero_of_mul h)
  exact ⟨hx.1,hx.2,by linarith [hy.1],by linarith [hy.2]⟩

end YoungWu
end

-- HeckeVarianceCost
section
open Real MeasureTheory Set Filter
open scoped Classical ENNReal
namespace YoungWu

private theorem cost {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsProbabilityMeasure ν] {h:X→ℝ}
    (hi:Integrable h ν) (h2:Integrable (fun x=>h x^2) ν):
    (∫x,|h x| ∂ν)≤Real.sqrt (∫x,h x^2 ∂ν):=by
  let d:=∫x,|h x| ∂ν
  have h1:Integrable (fun x=>|h x|) ν:=hi.abs
  have sq:0≤∫x,(|h x|-d)^2 ∂ν:=integral_nonneg (fun _=>sq_nonneg _)
  have eqn (x):(|h x|-d)^2=h x^2-(2*d)*|h x|+d^2:=by nlinarith only [sq_abs (h x)]
  simp_rw [eqn] at sq
  rw [integral_add (f:=fun x=>h x^2-(2*d)*|h x|) (g:=fun _=>d^2) (h2.sub (h1.const_mul (2*d))) (integrable_const _),
    integral_sub (f:=fun x=>h x^2) (g:=fun x=>(2*d)*|h x|) h2 (h1.const_mul (2*d)),integral_const_mul,integral_const,probReal_univ,one_smul] at sq
  apply Real.le_sqrt_of_sq_le;change d^2≤_
  change 0≤(∫x,h x^2 ∂ν)-(2*d)*d+d^2 at sq
  linarith

theorem hurwitz_probability_centered_cost {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsProbabilityMeasure ν]
    (V:X→ℝ≥0∞) (vm:Measurable V) (mass:(∫⁻x,V x ∂ν)≠⊤) (square:(∫⁻x,V x*V x ∂ν)≠⊤)
    (Φ:X→ℂ) (pm:Measurable Φ) {M:ℝ} (m0:0≤M) (bound:∀x,‖Φ x‖≤M):
    ‖(∫x,Φ x ∂ν.withDensity V)-(∫x,Φ x ∂ν)‖≤M*Real.sqrt (∫x,((V x).toReal-1)^2 ∂ν):=by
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
  calc
    _≤∫x,M*|h x| ∂ν:=by
      apply integral_mono_ae hi.norm (h1.abs.const_mul M)
      exact Eventually.of_forall fun x=>by change ‖h x • Φ x‖≤M*|h x|;rw [norm_smul,Real.norm_eq_abs,mul_comm];exact mul_le_mul_of_nonneg_right (bound x) (abs_nonneg _)
    _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (cost ν h1 h2) m0

end YoungWu
end

-- HeckeBumpDuality
section
open Matrix Real MeasureTheory Set Filter
open scoped Classical ENNReal MatrixGroups Pointwise YoungWu.HurwitzOrbit
namespace YoungWu

local instance : Countable HurwitzIntMatrix:=inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
local instance : Countable HurwitzIntSL:=Subtype.val_injective.countable
private instance gamma_meas:MeasurableConstSMul HurwitzIntSL HurwitzRealSL:=
  ⟨fun γ=>measurable_const_mul (hurwitzHeckeRealEmbedding γ)⟩
private instance gamma_inv:SMulInvariantMeasure HurwitzIntSL HurwitzRealSL hurwitzProbabilityHaar:=
  ⟨fun γ _ hs=>(measurePreserving_mul_left hurwitzProbabilityHaar (hurwitzHeckeRealEmbedding γ)).measure_preimage hs.nullMeasurableSet⟩

private theorem clip_ae {F:HurwitzRealSL→ℝ≥0∞} (inv:∀γ:HurwitzIntSL,∀x,F (γ • x)=F x):
    hurwitzSLPeriod (hurwitzFrameDomain.indicator F)=ᵐ[hurwitzProbabilityHaar] F:=by
  have fd:=hurwitz_probability_fundamental
  have dis (a b:HurwitzIntSL):∀ᵐ x ∂hurwitzProbabilityHaar,a • x∈hurwitzFrameDomain→b • x∈hurwitzFrameDomain→a=b:=by
    by_cases h:a=b
    · exact Eventually.of_forall (fun _ _ _=>h)
    have dj:=fd.aedisjoint (show a⁻¹≠b⁻¹ from fun q=>h (inv_injective q))
    change hurwitzProbabilityHaar ((a⁻¹ • hurwitzFrameDomain)∩(b⁻¹ • hurwitzFrameDomain))=0 at dj
    have out:∀ᵐ x ∂hurwitzProbabilityHaar,x∉(a⁻¹ • hurwitzFrameDomain)∩(b⁻¹ • hurwitzFrameDomain):=by
      rw [ae_iff];simpa only [not_not,Set.ofPred_mem_eq] using dj
    filter_upwards [out] with x hx ha hb
    exact False.elim (hx ⟨by simpa only [mem_smul_set_iff_inv_smul_mem,inv_inv] using ha,by simpa only [mem_smul_set_iff_inv_smul_mem,inv_inv] using hb⟩)
  have all:∀ᵐ x ∂hurwitzProbabilityHaar,∀a b:HurwitzIntSL,a • x∈hurwitzFrameDomain→b • x∈hurwitzFrameDomain→a=b:=
    ae_all_iff.mpr fun a=>ae_all_iff.mpr (dis a)
  filter_upwards [fd.ae_covers,all] with x cover uniq
  obtain ⟨a,ha⟩:=cover
  change (∑'b:HurwitzIntSL,hurwitzFrameDomain.indicator F (b • x))=F x
  rw [tsum_eq_single a (fun b hb=>indicator_of_notMem (fun v=>hb (uniq b a v ha)) _),indicator_of_mem ha,inv]

theorem hurwitz_quotient_average_measurable (p:ℕ) [Fact p.Prime] {F:HurwitzRealSL→ℝ≥0∞} (fm:Measurable F):
    Measurable (hurwitzHeckeQuotientAverage p F):=
  (Finset.measurable_fun_sum _ (fun i _=>fm.comp (measurable_const_mul (hurwitzHeckeRowRepresentative i)))).div_const _

private theorem average_congr_ae (p:ℕ) [Fact p.Prime] {F G:HurwitzRealSL→ℝ≥0∞} (e:F=ᵐ[hurwitzProbabilityHaar] G):
    hurwitzHeckeQuotientAverage p F=ᵐ[hurwitzProbabilityHaar] hurwitzHeckeQuotientAverage p G:=by
  have h (i:HurwitzHeckeLine p):∀ᵐ x ∂hurwitzProbabilityHaar,F (hurwitzHeckeRowRepresentative i*x)=G (hurwitzHeckeRowRepresentative i*x):=
    (measurePreserving_mul_left hurwitzProbabilityHaar (hurwitzHeckeRowRepresentative i)).quasiMeasurePreserving.ae e
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [hurwitzHeckeQuotientAverage,hx]

theorem hurwitz_hecke_bump_duality (p:ℕ) [Fact p.Prime] (κ F:HurwitzRealSL→ℝ≥0∞)
    (km:Measurable κ) (fm:Measurable F) (inv:∀γ:HurwitzIntSL,∀x,F (γ • x)=F x):
    (∫⁻x,κ x*hurwitzHeckeQuotientAverage p F x ∂hurwitzProbabilityHaar)=
      ∫⁻x in hurwitzFrameDomain,F x*hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ) x ∂hurwitzProbabilityHaar:=by
  let D:=hurwitzFrameDomain
  let μ:=hurwitzProbabilityHaar
  let f:=D.indicator F
  let Ψ:=hurwitzSLPeriod f
  let H:=hurwitzHeckeQuotientAverage p Ψ
  let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
  let c:=((p+1):ℝ≥0∞)⁻¹
  have fme:Measurable f:=fm.indicator hurwitz_frame_domain_measurable
  have ae':Ψ=ᵐ[μ] F:=clip_ae inv
  have hme:Measurable H:=hurwitz_quotient_average_measurable p (hurwitz_sl_period_measurable fme)
  have havg:=average_congr_ae p ae'
  have left:(∫⁻x,κ x*hurwitzHeckeQuotientAverage p F x ∂μ)=∫⁻x,κ x*H x ∂μ:=by
    apply lintegral_congr_ae;filter_upwards [havg] with x hx using congrArg (κ x * ·) hx.symm
  have right:(∫⁻x in D,F x*V x ∂μ)=∫⁻x in D,Ψ x*V x ∂μ:=by
    apply lintegral_congr_ae;filter_upwards [ae_restrict_of_ae ae'] with x hx using congrArg (· * V x) hx.symm
  rw [left,right,←hurwitz_hecke_period_unfold hurwitz_probability_fundamental km hme (hurwitz_hecke_quotient_invariant_period p f)]
  have hp:0<p:=(Fact.out:p.Prime).pos
  let P:=hurwitzSLPeriod
  let packet:=hurwitzSLDetPacket (q:=0) hp
  have pull (u v:HurwitzRealSL→ℝ≥0∞) (um:Measurable u) (vm:Measurable v):
      (∫⁻x in D,P u x*hurwitzHeckeQuotientAverage p (P v) x ∂μ)=
        c*(∫⁻x in D,P u x*packet v x ∂μ):=by
    have id (x):P u x*hurwitzHeckeQuotientAverage p (P v) x=c*(P u x*packet v x):=by
      rw [hurwitz_hecke_quotient_period,div_eq_mul_inv];dsimp only [c,P,packet];ac_rfl
    simp_rw [id];exact lintegral_const_mul _ ((hurwitz_sl_period_measurable um).mul (hurwitz_sl_det_measurable _ vm))
  change (∫⁻x in D,P κ x*hurwitzHeckeQuotientAverage p (P f) x ∂μ)=∫⁻x in D,P f x*hurwitzHeckeQuotientAverage p (P κ) x ∂μ
  rw [pull κ f km fme,pull f κ fme km,hurwitz_sl_packet_selfadjoint hp hurwitz_probability_fundamental fme km]

end YoungWu
end

-- HeckeComplexDuality
section
open Real MeasureTheory Set Finset
open scoped Classical ENNReal MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeComplexAverage (p:ℕ) [Fact p.Prime] (Φ:HurwitzRealSL→ℂ) (x:HurwitzRealSL):ℂ:=
  ((p:ℝ)+1)⁻¹ • (∑i:HurwitzHeckeLine p,Φ (hurwitzHeckeRowRepresentative i*x))

private theorem tilt_lintegral (p:ℕ) [Fact p.Prime] (κ F:HurwitzRealSL→ℝ≥0∞)
    (km:Measurable κ) (fm:Measurable F) (inv:∀γ:HurwitzIntSL,∀x,F (γ • x)=F x):
    let μ:=hurwitzProbabilityHaar
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x,hurwitzHeckeQuotientAverage p F x ∂μ.withDensity κ)=∫⁻x,F x ∂(μ.restrict hurwitzFrameDomain).withDensity V:=by
  intro μ V
  rw [lintegral_withDensity_eq_lintegral_mul _ km (hurwitz_quotient_average_measurable p fm),
    lintegral_withDensity_eq_lintegral_mul _ (hurwitz_quotient_average_measurable p (hurwitz_sl_period_measurable km)) fm]
  simpa only [Pi.mul_apply,μ,mul_comm (hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ) _) (F _)] using hurwitz_hecke_bump_duality p κ F km fm inv

theorem hurwitz_hecke_pushforward_duality {Y:Type*} [MeasurableSpace Y]
    (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (Φ:HurwitzRealSL→Y) (pm:Measurable Φ) (inv:∀γ:HurwitzIntSL,∀x,Φ (γ • x)=Φ x):
    let μ:=hurwitzProbabilityHaar
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (((p:ℝ≥0∞)+1)⁻¹ • (∑i:HurwitzHeckeLine p,(μ.withDensity κ).map (fun x=>Φ (hurwitzHeckeRowRepresentative i*x))))=
      ((μ.restrict hurwitzFrameDomain).withDensity V).map Φ:=by
  intro μ V
  let m:=μ.withDensity κ
  let n:=(μ.restrict hurwitzFrameDomain).withDensity V
  let K (i:HurwitzHeckeLine p) (x:HurwitzRealSL):=Φ (hurwitzHeckeRowRepresentative i*x)
  have kme (i:HurwitzHeckeLine p):Measurable (K i):=pm.comp (measurable_const_mul _)
  ext S sm
  let f:=S.indicator (fun _=> (1:ℝ≥0∞))
  have fm:Measurable f:=measurable_const.indicator sm
  have var:=tilt_lintegral p κ (fun x=>f (Φ x)) km (fm.comp pm) (fun γ x=>congrArg f (inv γ x))
  have event (ν:Measure HurwitzRealSL) (G:HurwitzRealSL→Y) (gm:Measurable G):
      (∫⁻x,f (G x) ∂ν)=ν.map G S:=by
    rw [Measure.map_apply gm sm,show (fun x=>f (G x))=(G ⁻¹' S).indicator (fun _=>1) from funext fun x=>by
      by_cases h:G x∈S
      · exact (indicator_of_mem h _).trans (indicator_of_mem (show x∈G ⁻¹' S from h) (fun _=> (1:ℝ≥0∞))).symm
      · exact (indicator_of_notMem h _).trans (indicator_of_notMem (show x∉G ⁻¹' S from h) (fun _=> (1:ℝ≥0∞))).symm,
      lintegral_indicator (sm.preimage gm),lintegral_const,Measure.restrict_apply_univ,one_mul]
  let c:=((p:ℝ≥0∞)+1)⁻¹
  have step (x):hurwitzHeckeQuotientAverage p (fun x=>f (Φ x)) x=c*(∑i:HurwitzHeckeLine p,f (K i x)):=by
    unfold hurwitzHeckeQuotientAverage;rw [div_eq_mul_inv,mul_comm]
  change (∫⁻x,hurwitzHeckeQuotientAverage p (fun x=>f (Φ x)) x ∂m)=∫⁻x,f (Φ x) ∂n at var
  simp_rw [step] at var
  rw [lintegral_const_mul (f:=fun x=>∑i:HurwitzHeckeLine p,f (K i x)) c (Finset.measurable_fun_sum _ (fun i _=>fm.comp (kme i))),
      lintegral_finsetSum (f:=fun (i:HurwitzHeckeLine p) x=>f (K i x)) Finset.univ (fun i _=>fm.comp (kme i)),event n Φ pm] at var
  simp_rw [fun i=>event m (K i) (kme i)] at var
  simpa only [smul_apply,smul_eq_mul,sum_apply] using var

theorem hurwitz_hecke_complex_duality (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1) (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ)
    (inv:∀γ:HurwitzIntSL,∀x,Φ (γ • x)=Φ x) {M:ℝ} (bound:∀x,‖Φ x‖≤M):
    let μ:=hurwitzProbabilityHaar
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫x,hurwitzHeckeComplexAverage p Φ x ∂μ.withDensity κ)=
      ∫x,Φ x ∂(μ.restrict hurwitzFrameDomain).withDensity V:=by
  intro μ V
  let m:=μ.withDensity κ
  let n:=(μ.restrict hurwitzFrameDomain).withDensity V
  let K (i:HurwitzHeckeLine p) (x:HurwitzRealSL):=Φ (hurwitzHeckeRowRepresentative i*x)
  have kme (i:HurwitzHeckeLine p):Measurable (K i):=pm.comp (measurable_const_mul _)
  have m1:m Set.univ=1:=by simpa only [m,μ,withDensity_apply κ MeasurableSet.univ,Measure.restrict_univ] using one
  let _ : IsProbabilityMeasure m:=⟨m1⟩
  have integr (i:HurwitzHeckeLine p):Integrable (K i) m:=(integrable_const M).mono' (kme i).aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>bound _))
  have integr' (i:HurwitzHeckeLine p):Integrable (id:ℂ→ℂ) (m.map (K i)):=
    (integrable_map_measure measurable_id.aestronglyMeasurable (kme i).aemeasurable).mpr (integr i)
  have e:=hurwitz_hecke_pushforward_duality p κ km Φ pm inv
  let c:=((p:ℝ≥0∞)+1)⁻¹
  change (c • ∑i:HurwitzHeckeLine p,m.map (K i))=n.map Φ at e
  have rwc:c.toReal=((p:ℝ)+1)⁻¹:=by dsimp only [c];rw [ENNReal.toReal_inv,ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,ENNReal.toReal_natCast]
  have iden:=congrArg (fun ν:Measure ℂ=>∫z:ℂ,id z ∂ν) e
  rw [integral_smul_measure,rwc,integral_finsetSum_measure (fun i _=>integr' i),integral_map pm.aemeasurable measurable_id.aestronglyMeasurable] at iden
  have eq1 (i:HurwitzHeckeLine p):(∫z:ℂ,id z ∂m.map (K i))=∫x,K i x ∂m:=integral_map (kme i).aemeasurable measurable_id.aestronglyMeasurable
  simp_rw [eq1] at iden
  change (∫x,((p:ℝ)+1)⁻¹ • (∑i:HurwitzHeckeLine p,K i x) ∂m)=∫x,Φ x ∂n
  rw [MeasureTheory.integral_smul,integral_finsetSum _ (fun i _=>integr i)];exact iden

end YoungWu
end

-- HeckeSmoothing
section
open Real MeasureTheory Set Finset Filter
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit ENNReal
namespace YoungWu

theorem hurwitz_hecke_smoothing (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1) (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ)
    (inv:∀γ:HurwitzIntSL,∀x,Φ (γ • x)=Φ x) {M E:ℝ} (bound:∀x,‖Φ x‖≤M)
    (osc:∀x,κ x≠0→‖hurwitzHeckeComplexAverage p Φ x-hurwitzHeckeComplexAverage p Φ 1‖≤E):
    let μ:=hurwitzProbabilityHaar
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂μ)≠⊤ →
    ‖hurwitzHeckeComplexAverage p Φ 1-(∫x in hurwitzFrameDomain,Φ x ∂μ)‖≤
      E+M*Real.sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂μ):=by
  intro μ V sq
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
  have b:=hurwitz_probability_centered_cost n V vm mass sq Φ pm ((norm_nonneg (Φ 1)).trans (bound 1)) bound
  calc
    _≤‖H 1-(∫x,H x ∂m)‖+‖(∫x,H x ∂m)-(∫x,Φ x ∂n)‖:=by
      simpa only [dist_eq_norm] using dist_triangle (H 1) (∫x,H x ∂m) (∫x,Φ x ∂n)
    _≤_:=add_le_add a (eqn ▸ b)

end YoungWu
end

-- HeckeSamplingBasis
section
open Real Matrix
open scoped Classical
namespace YoungWu

abbrev HurwitzPrimitiveRow := {v:HurwitzPlane // IsCoprime v.1 v.2}

private theorem primitive_coord (v:HurwitzPlane) :
    IsCoprime v.1 v.2 ↔ ∀ n:ℕ, 2≤n → ∀ w:HurwitzPlane,n • w≠v := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro cp n hn w e
    have h1:=congrArg Prod.fst e
    have h2:=congrArg Prod.snd e
    change (n:ℤ)*w.1=v.1 at h1
    change (n:ℤ)*w.2=v.2 at h2
    have d:=Int.dvd_coe_gcd (show (n:ℤ)∣v.1 from ⟨_,h1.symm⟩) (show (n:ℤ)∣v.2 from ⟨_,h2.symm⟩)
    rw [cp] at d
    have := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp d)
    omega
  · intro prim
    by_contra gn
    by_cases gz:v.1.gcd v.2=0
    · obtain ⟨x,y⟩:=Int.gcd_eq_zero_iff.mp gz
      exact prim 2 (by decide) 0 (by ext <;> simp [x,y])
    obtain ⟨x,ex⟩:=Int.gcd_dvd_left v.1 v.2
    obtain ⟨y,ey⟩:=Int.gcd_dvd_right v.1 v.2
    exact prim _ (by omega : 2≤v.1.gcd v.2) (x,y) (Prod.ext ex.symm ey.symm)

private theorem primitive_basis_iff {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p) (v:HurwitzPlane):
    HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice i) (hurwitzHeckeBasis i v) ↔ IsCoprime v.1 v.2:=by
  let B:=hurwitzHeckeBasis i
  have mem (z:HurwitzPlane):B z∈hurwitzHeckeOrbitLattice i:=by rw [←hurwitz_hecke_basis_range];exact ⟨z,rfl⟩
  rw [primitive_coord]
  constructor
  · intro pr n hn w e
    apply pr.2 n hn (B w) (mem w)
    rw [←map_nsmul,e]
  · intro pr
    refine ⟨mem _,?_⟩
    intro n hn w hw e
    rw [←hurwitz_hecke_basis_range] at hw
    obtain ⟨z,rfl⟩:=hw
    exact pr n hn z (hurwitz_hecke_basis_injective i (by rw [map_nsmul];exact e))

theorem hurwitz_hecke_row_at_basis {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p) (v:HurwitzPlane):
    hurwitzModularRow (hurwitzHeckeRowRepresentative i) v =
      let z:=hurwitzHeckeBasis i v.swap
      ((z.2:ℝ)/sqrt p,(z.1:ℝ)/sqrt p):=by
  dsimp only
  rw [←hurwitz_hecke_basis_matrix_apply]
  have ent (a b:Fin 2):hurwitzHeckeRowRepresentative i a b=(sqrt (p:ℝ))⁻¹*((hurwitzHeckeBasisMatrix i b a:ℤ):ℝ):=rfl
  unfold hurwitzModularRow
  simp only [ent,Prod.fst_swap,Prod.snd_swap,Int.cast_add,Int.cast_mul,div_eq_mul_inv]
  ext <;> ring

noncomputable def hurwitzPrimitiveBasisEquiv {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p):
    HurwitzPrimitiveRow ≃ {z:HurwitzPlane // HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice i) z}:=by
  let f : HurwitzPrimitiveRow → {z:HurwitzPlane // HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice i) z}:=
    fun v=>⟨hurwitzHeckeBasis i v.val.swap,(primitive_basis_iff i _).mpr v.2.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact Subtype.ext (Prod.swap_injective (hurwitz_hecke_basis_injective i (congrArg Subtype.val h)))
  · rintro ⟨z,hz⟩
    have mem:=hz.1
    rw [←hurwitz_hecke_basis_range] at mem
    obtain ⟨v,h⟩:=mem
    have cp: IsCoprime v.1 v.2:=(primitive_basis_iff i _).mp (h.symm ▸ hz)
    exact ⟨⟨v.swap,cp.symm⟩,Subtype.ext h⟩

theorem hurwitz_hecke_primitive_basis_sample {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p) (F:ℝ×ℝ→ℂ):
    (∑'v:HurwitzPrimitiveRow,F (hurwitzModularRow (hurwitzHeckeRowRepresentative i) v.val))=
    ∑'z:{z:HurwitzPlane // HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice i) z},F ((z.val.2:ℝ)/sqrt p,(z.val.1:ℝ)/sqrt p):=by
  rw [←(hurwitzPrimitiveBasisEquiv i).tsum_eq (fun z=>F ((z.val.2:ℝ)/sqrt p,(z.val.1:ℝ)/sqrt p))]
  apply tsum_congr;intro v
  rw [hurwitz_hecke_row_at_basis];rfl

end YoungWu
end

-- HeckePrimitiveSampling
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

def hurwitzHeckeSignedPoint (neg:Bool) (u:ℕ×ℕ):HurwitzPlane:=(if neg then -(u.1:ℤ) else u.1,u.2)

noncomputable def hurwitzHeckeSignedUnit (p:ℕ) [Fact p.Prime] (neg:Bool):(ZMod p)ˣ:=
  if neg then -1 else 1

private theorem signed_inj (b:Bool):Function.Injective (hurwitzHeckeSignedPoint b):=by
  rintro ⟨x,y⟩ ⟨z,w⟩ e
  cases b <;> simpa [hurwitzHeckeSignedPoint] using e

private theorem incidence (p:ℕ) [Fact p.Prime] (i:HurwitzHeckeLine p) (b:Bool) (u:ℕ×ℕ):
    hurwitzHeckeLineWeight i ((hurwitzHeckeSignedUnit p b:ZMod p)*u.1) u.2=
      if hurwitzHeckeSignedPoint b u∈hurwitzHeckeOrbitLattice i then 1 else 0:=by
  cases i with
  | none =>
    have test:hurwitzHeckeSignedPoint b u∈hurwitzHeckeOrbitLattice (none:HurwitzHeckeLine p) ↔
        (((hurwitzHeckeSignedPoint b u).2:ℤ):ZMod p)=0:=Iff.rfl
    rw [test]
    simp [hurwitzHeckeLineWeight,hurwitzHeckeSignedPoint]
  | some c =>
    rw [hurwitz_hecke_line_integers]
    have test:hurwitzHeckeSignedPoint b u∈hurwitzHeckeLattice c ↔
        (((hurwitzHeckeSignedPoint b u).1:ℤ):ZMod p)=c*((hurwitzHeckeSignedPoint b u).2:ℤ):=Iff.rfl
    rw [test]
    cases b <;> simp [hurwitzHeckeLineWeight,hurwitzHeckeSignedUnit,hurwitzHeckeSignedPoint]

noncomputable def hurwitzHeckeSignedBoxTest (p:ℕ) (neg:Bool) (L U J T:ℕ)
    (W:ℝ×ℝ→ℂ) (v:ℝ×ℝ):ℂ:=
  let x:=(if neg then -v.2 else v.2)*sqrt p
  let y:=v.1*sqrt p
  if (L:ℝ)<x ∧ x≤U ∧ (J:ℝ)<y ∧ y≤T then W (x,y) else 0

private theorem integer_test {p:ℕ} [Fact p.Prime] (b:Bool) (L U J T:ℕ) (W:ℝ×ℝ→ℂ) (z:HurwitzPlane):
    let x:ℤ:=if b then -z.1 else z.1
    let y:=z.2
    hurwitzHeckeSignedBoxTest p b L U J T W ((z.2:ℝ)/sqrt p,(z.1:ℝ)/sqrt p)=
      if (L:ℤ)<x ∧ x≤U ∧ (J:ℤ)<y ∧ y≤T then W ((x:ℝ),(y:ℝ)) else 0:=by
  have sn:sqrt (p:ℝ)≠0:=(sqrt_pos.mpr (by exact_mod_cast (Fact.out:p.Prime).pos)).ne'
  cases b <;> simp [hurwitzHeckeSignedBoxTest,sn,←neg_div]
  all_goals split_ifs with h k k <;> try rfl
  all_goals first | (exfalso;apply k;exact_mod_cast h) | (exfalso;apply h;exact_mod_cast k)

theorem hurwitz_hecke_signed_box_sample {p:ℕ} [Fact p.Prime] (i:HurwitzHeckeLine p)
    (b:Bool) (L U J T:ℕ) (tp:T<p) (W:ℝ×ℝ→ℂ):
    (∑'v:HurwitzPrimitiveRow,hurwitzHeckeSignedBoxTest p b L U J T W
      (hurwitzModularRow (hurwitzHeckeRowRepresentative i) v.val))=
      hurwitzHeckePacket i (hurwitzHeckeSignedUnit p b) (hurwitzHeckePrimitiveBox L U J T)
        (fun z=>W ((z.1:ℝ),(z.2:ℝ))) :=by
  classical
  let S:Finset (ℕ×ℕ):=Ioc L U ×ˢ Ioc J T
  let P:Set HurwitzPlane:={z | HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice i) z}
  let φ (z:HurwitzPlane):=hurwitzHeckeSignedBoxTest p b L U J T W ((z.2:ℝ)/sqrt p,(z.1:ℝ)/sqrt p)
  rw [hurwitz_hecke_primitive_basis_sample]
  change (∑' z:P,φ z.val)=_
  rw [tsum_subtype P φ]
  have support (z:HurwitzPlane) (out:z∉S.image (hurwitzHeckeSignedPoint b)):P.indicator φ z=0:=by
    apply Set.indicator_apply_eq_zero.mpr;intro _
    dsimp only [φ];rw [integer_test];apply ite_eq_right
    rintro ⟨xl,xu,yl,yu⟩
    let a:=if b then -z.1 else z.1
    change (L:ℤ)<a at xl
    change a≤(U:ℤ) at xu
    have az: (a.toNat:ℤ)=a:=Int.toNat_of_nonneg (by omega)
    have yz: (z.2.toNat:ℤ)=z.2:=Int.toNat_of_nonneg (by omega)
    apply out
    apply mem_image.mpr
    refine ⟨(a.toNat,z.2.toNat),mem_product.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,mem_Ioc.mpr ⟨?_,?_⟩⟩,?_⟩
    · change L<a.toNat;omega
    · change a.toNat≤U;omega
    · omega
    · omega
    · cases b <;> simp_all [hurwitzHeckeSignedPoint,a]
  rw [tsum_eq_sum support, sum_image (fun a _ b _ eq=>signed_inj _ eq)]
  unfold hurwitzHeckePacket hurwitzHeckePrimitiveBox
  rw [sum_filter]
  apply sum_congr rfl
  intro u hu
  obtain ⟨xl,xu⟩:=mem_Ioc.mp (mem_product.mp hu).1
  obtain ⟨yl,yu⟩:=mem_Ioc.mp (mem_product.mp hu).2
  have yn:(u.2:ZMod p)≠0:=fun e=>Nat.not_dvd_of_pos_of_lt (by omega) (yu.trans_lt tp) ((ZMod.natCast_eq_zero_iff ..).mp e)
  let z:=hurwitzHeckeSignedPoint b u
  have prim (hz:z∈hurwitzHeckeOrbitLattice i):z∈P ↔ u.1.Coprime u.2:=by
    cases b
    · exact hurwitz_hecke_box_primitivity i _ _ yn hz
    · exact hurwitz_hecke_box_negative_primitivity i _ _ yn hz
  have hit:φ z=W ((u.1:ℝ),(u.2:ℝ)):=by
    unfold φ;rw [integer_test]
    have bounds: (L:ℤ)<u.1 ∧ (u.1:ℤ)≤U ∧ (J:ℤ)<u.2 ∧ (u.2:ℤ)≤T:=by exact_mod_cast And.intro xl (And.intro xu (And.intro yl yu))
    cases b <;> simp [z,hurwitzHeckeSignedPoint,bounds]
  rw [incidence]
  change P.indicator φ z = if u.1.Coprime u.2 then (if z∈hurwitzHeckeOrbitLattice i then 1 else 0)*W ((u.1:ℝ),u.2) else 0
  by_cases hz:z∈hurwitzHeckeOrbitLattice i
  · by_cases cp:u.1.Coprime u.2
    · simpa only [ite_eq_left cp,ite_eq_left hz,one_mul] using (Set.indicator_of_mem ((prim hz).mpr cp) φ).trans hit
    · simpa only [ite_eq_right cp] using Set.indicator_of_notMem (fun h=>(cp ((prim hz).mp h))) φ
  · have np:z∉P:=fun h=>hz h.1
    rw [Set.indicator_of_notMem np,ite_eq_right hz,zero_mul,ite_self]

end YoungWu
end

-- HeckeCellSampling
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzHeckePhysicalAreaProfile (p:ℕ) (s:Bool) (z:ℝ×ℝ):ℂ:=
  hurwitzNormalizedSignedProfile s (z.1*z.2/p)/(sqrt (p:ℝ):ℂ)

end YoungWu
end

-- HeckePrimitiveObservable
section
open Matrix MeasureTheory Real
open scoped MatrixGroups Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit
open private prim_end from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
open private row_basis from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative

private def indexRow (γ:HurwitzIntSL) (v:HurwitzPrimitiveVector):HurwitzPrimitiveVector:=
  ⟨(v.val.1*γ 1 1+v.val.2*γ 0 1,v.val.1*γ 1 0+v.val.2*γ 0 0),prim_end v.property γ⟩

private theorem index_mul (γ δ:HurwitzIntSL) (v:HurwitzPrimitiveVector):
    indexRow δ (indexRow γ v)=indexRow (γ*δ) v:=by
  apply Subtype.ext
  apply Prod.ext <;> dsimp only [indexRow] <;> simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem index_one (v:HurwitzPrimitiveVector):indexRow 1 v=v:=by
  apply Subtype.ext;ext <;> simp [indexRow]

private def indexPerm (γ:HurwitzIntSL):Equiv.Perm HurwitzPrimitiveVector where
  toFun:=indexRow γ
  invFun:=indexRow γ⁻¹
  left_inv:=fun v=>by rw [index_mul,mul_inv_cancel,index_one]
  right_inv:=fun v=>by rw [index_mul,inv_mul_cancel,index_one]

theorem hurwitz_primitive_siegel_invariant (f:ℝ×ℝ→ℂ) (γ:HurwitzIntSL) (g:HurwitzRealSL):
    hurwitzPrimitiveSiegel f (γ • g)=hurwitzPrimitiveSiegel f g:=by
  unfold hurwitzPrimitiveSiegel
  rw [←(indexPerm γ).tsum_eq (fun v=>f (hurwitzModularRow g v.val))]
  exact tsum_congr (fun v=>congrArg f (row_basis γ g v.val.1 v.val.2).symm)

end YoungWu
end

-- HeckeProductSmoothing
section
open Matrix Real MeasureTheory Finset
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_hecke_frame_oscillation (p:ℕ) [Fact p.Prime] (Φ:HurwitzRealSL→ℂ) (x:HurwitzRealSL) {E:ℝ}
    (osc:∀g,‖Φ (g*x)-Φ g‖≤E):‖hurwitzHeckeComplexAverage p Φ x-hurwitzHeckeComplexAverage p Φ 1‖≤E:=by
  unfold hurwitzHeckeComplexAverage
  simp only [mul_one,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤((p:ℝ)+1)⁻¹)]
  calc
    _≤((p:ℝ)+1)⁻¹*(∑_i:HurwitzHeckeLine p,E):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le ..).trans (sum_le_sum (fun i _=>osc _))
    _=E:=by simp [HurwitzHeckeLine,ZMod.card];field_simp

structure HurwitzSmoothRowBox (f:(ℝ×ℝ)→ℂ) where
  A:ℝ
  B:ℝ
  M:ℝ
  L:ℝ
  ap:0<A
  bp:0<B
  m0:0≤M
  l0:0≤L
  measurable:Measurable f
  bound:∀x,‖f x‖≤M
  support:∀x,f x≠0→A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B
  lipschitz:∀x y,‖f x-f y‖≤L*(|x.1-y.1|/A+|x.2-y.2|/B)

noncomputable def HurwitzSmoothRowBox.cap {f:(ℝ×ℝ)→ℂ} (R:HurwitzSmoothRowBox f):ℝ:=
  ((2*⌈4*R.A*R.B⌉₊+1:ℕ):ℝ)*R.M
noncomputable def HurwitzSmoothRowBox.rate {f:(ℝ×ℝ)→ℂ} (R:HurwitzSmoothRowBox f):ℝ:=
  12*((2*⌈4*R.A*R.B⌉₊+1:ℕ):ℝ)*R.L

theorem hurwitz_hecke_product_smoothing (p:ℕ) [Fact p.Prime] (κ:HurwitzRealSL→ℝ≥0∞) (km:Measurable κ)
    (one:(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1) (f h:(ℝ×ℝ)→ℂ) (F:HurwitzSmoothRowBox f) (H:HurwitzSmoothRowBox h)
    {δ:ℝ} (dn:0≤δ) (perturb:∀x,κ x≠0→HurwitzRowPerturbation F.A F.B δ x ∧ HurwitzRowPerturbation H.A H.B δ x):
    let Φ:=fun g=>hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g
    let V:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,V x*V x ∂hurwitzProbabilityHaar)≠⊤ →
    ‖hurwitzHeckeComplexAverage p Φ 1-(∫x in hurwitzFrameDomain,Φ x ∂hurwitzProbabilityHaar)‖≤
      (F.rate*H.cap+F.cap*H.rate)*δ+F.cap*H.cap*Real.sqrt (∫x in hurwitzFrameDomain,((V x).toReal-1)^2 ∂hurwitzProbabilityHaar):=by
  intro Φ V sq
  have cap {φ:(ℝ×ℝ)→ℂ} (R:HurwitzSmoothRowBox φ) (g):‖hurwitzPrimitiveSiegel φ g‖≤R.cap:=
    hurwitz_primitive_siegel_norm R.ap R.m0 φ R.bound R.support g
  have mv {φ:(ℝ×ℝ)→ℂ} (R:HurwitzSmoothRowBox φ) (g x) (pr:HurwitzRowPerturbation R.A R.B δ x):
      ‖hurwitzPrimitiveSiegel φ (g*x)-hurwitzPrimitiveSiegel φ g‖≤R.rate*δ:=
    hurwitz_siegel_row_oscillation R.ap R.bp dn R.l0 φ R.support R.lipschitz pr g
  have fc:0≤F.cap:=(norm_nonneg _).trans (cap F 1)
  have hr:0≤H.rate*δ:=by dsimp only [HurwitzSmoothRowBox.rate];positivity [H.l0]
  apply hurwitz_hecke_smoothing p κ km one Φ ((hurwitz_primitive_siegel_measurable F.measurable).mul (hurwitz_primitive_siegel_measurable H.measurable))
    (fun γ g=>by dsimp only [Φ];rw [hurwitz_primitive_siegel_invariant,hurwitz_primitive_siegel_invariant])
    (M:=F.cap*H.cap) (fun g=>by dsimp only [Φ];rw [norm_mul];exact mul_le_mul (cap F _) (cap H _) (norm_nonneg _) fc) _ sq
  intro x nz
  apply hurwitz_hecke_frame_oscillation;intro g
  have pr:=perturb x nz
  let a:=hurwitzPrimitiveSiegel f (g*x)
  let b:=hurwitzPrimitiveSiegel h (g*x)
  let c:=hurwitzPrimitiveSiegel f g
  let d:=hurwitzPrimitiveSiegel h g
  change ‖a*b-c*d‖≤_
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
  have p1:=mul_le_mul (mv F g x pr.1) (cap H (g*x)) (norm_nonneg _) ((norm_nonneg _).trans (mv F g x pr.1))
  have p2:=mul_le_mul (cap F g) (mv H g x pr.2) (norm_nonneg _) fc
  exact (add_le_add p1 p2).trans_eq (by ring)

end YoungWu
end

-- ProbabilityOppositeBox
section
open Matrix Real MeasureTheory Set Finset
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

private theorem box_compare {E B:ℝ} (A J:Set ℝ) (av:volume A<⊤) (jv:volume J<⊤)
    (am:MeasurableSet A) (jm:MeasurableSet J) (F G:ℝ→ℝ→ℂ)
    (fm:Measurable (Function.uncurry F)) (gm:Measurable (Function.uncurry G))
    (g:∀x∈A,∀y∈J,‖G x y‖≤B) (e:∀x∈A,∀y∈J,‖F x y-G x y‖≤E):
    ‖(∫x in A,∫y in J,F x y)-(∫x in A,∫y in J,G x y)‖≤E*volume.real J*volume.real A:=by
  have bd (x) (hx:x∈A) (y) (hy:y∈J):‖F x y‖≤E+B:=(show ‖F x y‖≤‖F x y-G x y‖+‖G x y‖ by simpa only [sub_add_cancel] using norm_add_le (F x y-G x y) (G x y)).trans (add_le_add (e _ hx _ hy) (g _ hx _ hy))
  have inner (f:ℝ→ℝ→ℂ) (m:Measurable (Function.uncurry f)) (Z:ℝ)
      (v:∀x∈A,∀y∈J,‖f x y‖≤Z) (x) (hx:x∈A):IntegrableOn (f x) J:=by
    apply (integrableOn_const (C:=Z) jv.ne).mono' ((m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) jm] with y hy using v _ hx _ hy
  have outer (f:ℝ→ℝ→ℂ) (m:Measurable (Function.uncurry f)) (Z:ℝ) (v:∀x∈A,∀y∈J,‖f x y‖≤Z):
      IntegrableOn (fun x=>∫y in J,f x y) A:=by
    apply (integrableOn_const (C:=Z*volume.real J) av.ne).mono' (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict J)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) am] with x hx using norm_setIntegral_le_of_norm_le_const jv (v x hx)
  rw [←integral_sub (outer F fm _ bd) (outer G gm _ g)]
  apply norm_setIntegral_le_of_norm_le_const av
  intro x hx
  rw [←integral_sub (inner F fm _ bd x hx) (inner G gm _ g x hx)]
  exact norm_setIntegral_le_of_norm_le_const jv (e x hx)

theorem hurwitz_probability_haar_set_integral (D:Set SL(2,ℝ)) (f:SL(2,ℝ)→ℂ):
    (∫g in D,f g ∂hurwitzProbabilityHaar)=((6/π^2:ℝ):ℂ)*(∫g in D,f g ∂hurwitzRealHaar):=by
  rw [hurwitzProbabilityHaar,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]

private theorem unfolded_meas (N:ℕ) (F:(ℝ×ℝ)→(ℝ×ℝ)→ℂ) (fm:Measurable (Function.uncurry F)):
    Measurable (hurwitzFullUnfoldedTest N F):=by
  have ev (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (show Measurable (fun g:SL(2,ℝ)=>g.1) from measurable_subtype_coe))
  have row (v:ℤ×ℤ):Measurable (fun g:SL(2,ℝ)=>hurwitzModularRow g v):=
    (((ev 1 1).const_mul (v.1:ℝ)).add ((ev 0 1).const_mul (v.2:ℝ))).prodMk
      (((ev 1 0).const_mul (v.1:ℝ)).add ((ev 0 0).const_mul (v.2:ℝ)))
  unfold hurwitzFullUnfoldedTest
  exact Finset.measurable_fun_sum _ (fun n _=>Finset.measurable_fun_sum _ (fun r _=>fm.comp ((row (1,0)).prodMk (row (r,n)))))

theorem hurwitz_probability_opposite_box_uniform :
    ∃D:ℝ,0≤D ∧ ∀K:ℝ,1≤K →
    ∃C:ℝ,0≤C ∧ C≤D*K^5 ∧ ∀ {T a b M:ℝ},2*K^2≤T → 1/K≤a → a≤b → b≤K → 0≤M →
    ∀ S:Set ℝ,MeasurableSet S → S⊆Set.Icc (1/K) K → ∀ ω:ℝ→ℝ→ℂ,Measurable (Function.uncurry ω) →
    (∀d c,‖ω d c‖≤M) → (∀d c,ω d c≠0 → d∈Set.Icc (1/K) K ∧ |c|≤K) → ∀ s:Bool,
    let F:=hurwitzOppositeRayKernel T a b S ω s
    let V:=∫v in S,∫w in a..b,hurwitzNormalizedSignedProfile s (v*w)
    ‖(∫g in hurwitzFrameDomain,∑'z:HurwitzAllPrimitiveColumns,F (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2) ∂hurwitzProbabilityHaar)-
      (∫d in Set.Icc (1/K) K,∫c in Set.Icc (-K) K,ω d c)*((6/π^2:ℝ):ℂ)^2*V‖≤
      M*((6/π^2)*(C*(3+log (2*T*K^2))/T)*volume.real S)*volume.real (Set.Icc (-K) K)*volume.real (Set.Icc (1/K) K):=by
  obtain ⟨D,d0,all⟩:=hurwitz_opposite_haar_radial_box_uniform
  refine ⟨D,d0,?_⟩
  intro K k1
  obtain ⟨C,c0,cost,H⟩:=all K k1
  refine ⟨C,c0,cost,?_⟩
  intro T a b M big al ab bh m0 S sm sub ω om bound support s F V
  let A:=Set.Icc (1/K) K
  let J:=Set.Icc (-K) K
  let N:=⌈2*T*K^2⌉₊
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let Q (d c:ℝ):=η*(d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest N F (hurwitzMatrixChart (c,d) z)))
  let G (d c:ℝ):=ω d c*(η^2*V)
  have kp:=zero_lt_one.trans_le k1
  have pp:0<1/K:=by positivity
  have tp:0<T:=(by positivity:0<2*K^2).trans_le big
  have fm:=hurwitz_opposite_kernel_measurable T a b sm om s
  have hit (x y:ℝ×ℝ) (h:F x y≠0):ω x.1 x.2≠0 ∧ T*y.1∈S ∧ y.2/T∈Set.Ioc a b:=by
    change ω _ _ * _≠0 at h
    obtain ⟨h1,h2⟩:=mul_ne_zero_iff.mp h
    by_cases hz:T*y.1∈S
    · rw [indicator_of_mem hz] at h2
      exact ⟨h1,hz,Classical.byContradiction fun q=>h2 (ite_eq_right q)⟩
    · exact False.elim (h2 (indicator_of_notMem hz _))
  obtain ⟨Z,z0,P⟩:=hurwitz_signed_profile_lipschitz (mul_pos pp pp)
  have fbound (x y:ℝ×ℝ):‖F x y‖≤M*Z:=by
    by_cases h:F x y=0
    · rw [h,norm_zero];positivity
    obtain ⟨_,v,w⟩:=hit x y h
    change ‖ω _ _ * _‖≤_;rw [norm_mul,indicator_of_mem v,ite_eq_left w]
    exact mul_le_mul (bound _ _) ((P s).1 _ (mul_le_mul (sub v).1 (al.trans w.1.le) pp.le (pp.trans_le (sub v).1).le)) (norm_nonneg _) m0
  have sc (x y:ℝ×ℝ) (h:F x y≠0):1/K≤x.1 ∧ x.1≤K ∧ |x.2|≤K ∧ |T*y.1|≤K ∧ 1/K≤y.2/T ∧ y.2/T≤K:=by
    obtain ⟨w,v,z⟩:=hit x y h
    obtain ⟨u,c⟩:=support _ _ w
    rw [abs_of_pos (pp.trans_le (sub v).1)]
    exact ⟨u.1,u.2,c,(sub v).2,al.trans z.1.le,z.2.trans bh⟩
  have rm:=unfolded_meas N F fm
  have cm:Measurable (fun z:(ℝ×ℝ)×ℝ=>hurwitzMatrixChart (z.1.2,z.1.1) z.2):=hurwitz_matrix_chart_measurable.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  have qm:Measurable (Function.uncurry Q):=
    ((measurable_fst.inv).smul ((rm.comp cm).stronglyMeasurable.integral_prod_right').measurable).const_mul η
  have gm:Measurable (Function.uncurry G):=om.mul_const _
  have id (d c:ℝ) (dp:0<d):Q d c=ω d c*hurwitzHaarRadialOrbitSum N T c d a b dp S s:=
    hurwitz_opposite_kernel_matrix k1 tp dp al S sm sub ω s N
  have positive {d:ℝ} (h:d∈A):0<d:=pp.trans_le h.1
  have away {d c:ℝ} (dp:0<d) (h:d∉A ∨ c∉J):Q d c=0:=by
    rw [id _ _ dp,mul_eq_zero];left;by_contra q
    exact h.elim (fun x=>x (support _ _ q).1) (fun x=>x (abs_le.mp (support _ _ q).2))
  rw [hurwitz_probability_haar_set_integral,hurwitz_true_haar_unfold_compact hurwitz_frame_fundamental_domain k1 big F fm fbound sc]
  have chop:(η*(∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫b:ℝ,hurwitzFullUnfoldedTest N F (hurwitzMatrixChart (c,d) b))))=
      ∫d in A,∫c in J,Q d c:=by
    rw [←MeasureTheory.integral_const_mul]
    simp_rw [←MeasureTheory.integral_const_mul (r:=η)]
    change (∫d:ℝ in Ioi 0,∫c:ℝ,Q d c)=_
    have zero (d:ℝ) (h:d∈Set.Ioi 0 \ A):(∫c:ℝ,Q d c)=0:=by
      rw [show Q d=fun _=>0 from funext (fun c=>away (c:=c) h.1 (Or.inl h.2))];simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t:=Set.Ioi (0:ℝ)) measurableSet_Ioi (fun d h=>positive h) zero]
    apply setIntegral_congr_fun measurableSet_Icc;intro d hd
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun c hc=>away (positive hd) (Or.inr hc))).symm
  rw [chop]
  have center:(∫d in A,∫c in J,G d c)=(∫d in A,∫c in J,ω d c)*η^2*V:=by
    simp only [G,MeasureTheory.integral_mul_const];ring
  rw [←center]
  apply box_compare A J measure_Icc_lt_top measure_Icc_lt_top measurableSet_Icc measurableSet_Icc Q G qm gm (B:=M*‖η^2*V‖)
  · intro d _ c _;dsimp only [G];rw [norm_mul];exact mul_le_mul_of_nonneg_right (bound _ _) (norm_nonneg _)
  · intro d hd c hc;dsimp only [G];rw [id _ _ (positive hd),←mul_sub,norm_mul]
    exact mul_le_mul (bound _ _) (H (positive hd) big hd.1 hd.2 (abs_le.mpr hc) al ab bh S sm sub s) (norm_nonneg _) m0

end YoungWu
end

-- PrimitiveSiegelMean
section
open Matrix Real MeasureTheory Set
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu
open private matrix_box from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative

private noncomputable def shift_test (f:(ℝ×ℝ)→ℂ) (g:SL(2,ℝ)):ℂ:=if g 0 1∈Set.Ico 0 (g 1 1) then f (g 1 1,g 1 0) else 0

private theorem row_meas (v:ℤ×ℤ):Measurable (fun g:SL(2,ℝ)=>hurwitzModularRow g v):=by
  have m (i j:Fin 2):Measurable (fun g:SL(2,ℝ)=>g.1 i j):=(measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)
  exact (((m 1 1).const_mul (v.1:ℝ)).add ((m 0 1).const_mul (v.2:ℝ))).prodMk (((m 1 0).const_mul (v.1:ℝ)).add ((m 0 0).const_mul (v.2:ℝ)))

private theorem shift_eq (f:(ℝ×ℝ)→ℂ) (g:SL(2,ℝ)):
    hurwitzSingleSectionTest f (hurwitzModularRow g (1,0)) (hurwitzModularRow g (0,1))=shift_test f g:=by
  simp only [hurwitzSingleSectionTest,hurwitzModularRow,Int.cast_zero,Int.cast_one,one_mul,zero_mul,add_zero,zero_add,shift_test]

private theorem shifts_meas {f:(ℝ×ℝ)→ℂ} (m:Measurable f) (x y:ℤ×ℤ):
    Measurable (fun g:SL(2,ℝ)=>hurwitzSingleSectionTest f (hurwitzModularRow g x) (hurwitzModularRow g y)):=by
  exact Measurable.ite ((measurableSet_le measurable_const (row_meas y).fst).inter
    (measurableSet_lt (row_meas y).fst (row_meas x).fst)) (m.comp (row_meas x)) measurable_const

private theorem shift_integrable {K M:ℝ} (k1:1≤K) (f:(ℝ×ℝ)→ℂ) (fm:Measurable f)
    (bound:∀x,‖f x‖≤M) (support:∀x,f x≠0→x.1∈Set.Icc (1/K) K ∧ |x.2|≤K):Integrable (shift_test f) hurwitzRealHaar:=by
  let _ : BorelSpace SL(2,ℝ):=inferInstanceAs (BorelSpace {A:Matrix (Fin 2) (Fin 2) ℝ // A.det=1})
  let Z:=K*(1+K*K)
  let Q:Set SL(2,ℝ):={g|∀i j:Fin 2,g i j∈Set.Icc (-Z) Z}
  have kp:=zero_lt_one.trans_le k1
  have pp:0<1/K:=by positivity
  have kz:K≤Z:=by dsimp [Z];nlinarith only [mul_nonneg kp.le (mul_nonneg kp.le kp.le)]
  have m:Measurable (shift_test f):=by
    rw [show shift_test f=(fun g=>hurwitzSingleSectionTest f (hurwitzModularRow g (1,0)) (hurwitzModularRow g (0,1))) from funext (fun g=>(shift_eq f g).symm)]
    exact shifts_meas fm _ _
  have norm (g:SL(2,ℝ)):‖shift_test f g‖≤M:=by
    unfold shift_test;split
    · apply bound
    · rw [norm_zero];exact (norm_nonneg _).trans (bound (0,0))
  have comp:IsCompact Q:=matrix_box Z
  have i:IntegrableOn (shift_test f) Q hurwitzRealHaar:=by
    apply (integrableOn_const (C:=M) (comp.measure_lt_top (μ:=hurwitzRealHaar)).ne).mono' m.aestronglyMeasurable
    exact Filter.Eventually.of_forall norm
  apply i.integrable_of_forall_notMem_eq_zero
  intro g out;by_contra hz
  have h:g 0 1∈Set.Ico 0 (g 1 1):=by by_contra p;exact hz (ite_eq_right p)
  have fg:f (g 1 1,g 1 0)≠0:=by simpa only [shift_test,ite_eq_left h] using hz
  obtain ⟨dm,cm⟩:=support _ fg
  have d0:0<g 1 1:=pp.trans_le dm.1
  have d:|g 1 1|≤K:=by rw [abs_of_pos d0];exact dm.2
  have b:|g 0 1|≤K:=by rw [abs_of_nonneg h.1];exact h.2.le.trans dm.2
  have det:g 0 0*g 1 1=1+g 0 1*g 1 0:=by
    have v:=g.property;rw [Matrix.det_fin_two] at v;linarith
  have a:|g 0 0|≤Z:=by
    have q:=abs_add_le (1:ℝ) (g 0 1*g 1 0)
    rw [←det,abs_mul,abs_one,abs_mul,abs_of_pos d0] at q
    have upper:=q.trans (add_le_add le_rfl (mul_le_mul b cm (abs_nonneg _) kp.le))
    have h2:|g 0 0|/K≤1+K*K:=by
      rw [div_eq_mul_one_div];exact (mul_le_mul_of_nonneg_left dm.1 (abs_nonneg _)).trans upper
    dsimp only [Z];rw [mul_comm K];exact (div_le_iff₀ kp).mp h2
  apply out;intro i j;apply abs_le.mp
  fin_cases i <;> fin_cases j
  exact a
  exact b.trans kz
  exact cm.trans kz
  exact d.trans kz

theorem hurwitz_primitive_siegel_mean {K M:ℝ} (k1:1≤K) (f:(ℝ×ℝ)→ℂ) (fm:Measurable f)
    (bound:∀x,‖f x‖≤M) (support:∀x,f x≠0→x.1∈Set.Icc (1/K) K ∧ |x.2|≤K):
    (∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g ∂hurwitzProbabilityHaar)=
      ((6/π^2:ℝ):ℂ)*(∫d in Set.Ioi (0:ℝ),∫c:ℝ,f (d,c)):=by
  have kp:=zero_lt_one.trans_le k1
  have pp:0<1/K:=by positivity
  have pos (x) (h:f x≠0):0<x.1:=pp.trans_le (support x h).1.1
  have hi:=shift_integrable k1 f fm bound support
  have vanish (g:SL(2,ℝ)) (h:g 1 1≤0):shift_test f g=0:=
    ite_eq_right (fun q=>h.not_gt (q.1.trans_lt q.2))
  have uniq (r:HurwitzOrbitResidues 1):r.val=0:=Nat.lt_one_iff.mp r.property.1
  let _ : Unique (HurwitzOrbitResidues 1):=⟨⟨⟨0,by decide,by decide⟩⟩,fun r=>Subtype.ext (uniq r)⟩
  have id (r:HurwitzOrbitResidues 1) (g:SL(2,ℝ)):
      hurwitzSingleSectionTest f (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,(1:ℕ)))=shift_test f g:=by
    rw [uniq r];exact shift_eq f g
  have i (r:HurwitzOrbitResidues 1):Integrable (fun g=>hurwitzSingleSectionTest f (hurwitzModularRow g (1,0)) (hurwitzModularRow g (r.val,(1:ℕ)))) hurwitzRealHaar:=by
    simpa only [id] using hi
  have core:=hurwitz_primitive_orbits_unfold_complex hurwitzRealHaar hurwitz_frame_fundamental_domain (n:=1) (by decide)
    (hurwitzSingleSectionTest f) (fun z=>shifts_meas fm _ _) i
  simp only [hurwitz_single_stabilizer_section _ f pos,id] at core
  rw [hurwitzProbabilityHaar,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
  congr 1
  change (∫g in hurwitzFrameDomain,∑'v:HurwitzPrimitiveVector,f (hurwitzModularRow g v.val) ∂hurwitzRealHaar)=_
  rw [tsum_eq_single (default:HurwitzOrbitResidues 1) (fun r h=>False.elim (h (Subsingleton.elim ..)))] at core
  rw [core,hurwitz_real_haar_integral_pos (shift_test f) hi vanish]
  apply setIntegral_congr_fun measurableSet_Ioi;intro d dp
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro c
  have eq (b:ℝ):shift_test f (hurwitzMatrixChart (c,d) b)=(Set.Ico 0 d).indicator (fun _=>f (d,c)) b:=by
    rw [hurwitz_matrix_chart_basic b c d (ne_of_gt dp)]
    change (if b∈Set.Ico 0 d then f (d,c) else 0)=_
    by_cases h:b∈Set.Ico 0 d <;> simp [h]
  simp only [eq]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,volume_real_Ico_of_le (le_of_lt dp),sub_zero,←mul_smul,inv_mul_cancel₀ (ne_of_gt dp),one_smul]

end YoungWu
end

-- PrimitiveHaarCovariance
section
open Matrix Real MeasureTheory Set
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu
open private bounded_row from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative

private theorem row_abs_sum (g:SL(2,ℝ)) (f:(ℝ×ℝ)→ℂ) {K:ℝ} (kp:0≤K)
    (bd:∀x,f x≠0→|x.1|≤K ∧ |x.2|≤K):Summable (fun v:HurwitzPrimitiveVector=>‖f (hurwitzModularRow g v.val)‖):=by
  obtain ⟨N,h⟩:=bounded_row g kp
  let A:=Set.Icc (-(N:ℤ)) N
  have fi:A.Finite:=Set.finite_Icc ..
  apply summable_of_hasFiniteSupport
  apply ((fi.prod fi).preimage (f:=fun v:HurwitzPrimitiveVector=>v.val) Subtype.val_injective.injOn).subset
  intro v hv
  have nz:f (hurwitzModularRow g v.val)≠0:=by simpa only [Function.mem_support,norm_ne_zero_iff] using hv
  exact h v.val (bd _ nz).1 (bd _ nz).2

theorem hurwitz_siegel_product_rows (g:SL(2,ℝ)) (f h:(ℝ×ℝ)→ℂ) {K L:ℝ} (kp:0≤K) (lp:0≤L)
    (bf:∀x,f x≠0→|x.1|≤K ∧ |x.2|≤K) (bh:∀x,h x≠0→|x.1|≤L ∧ |x.2|≤L):
    hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g=
      ∑'z:HurwitzAllPrimitiveColumns,f (hurwitzModularRow g z.val.1)*h (hurwitzModularRow g z.val.2):=by
  let E:HurwitzPrimitiveVector×HurwitzPrimitiveVector ≃ HurwitzAllPrimitiveColumns:=
    ⟨fun z=>⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩,
      fun z=>(⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩),fun _=>rfl,fun _=>rfl⟩
  unfold hurwitzPrimitiveSiegel
  rw [tsum_mul_tsum_of_summable_norm (row_abs_sum g f kp bf) (row_abs_sum g h lp bh)]
  exact E.tsum_eq (fun z=>f (hurwitzModularRow g z.val.1)*h (hurwitzModularRow g z.val.2))

noncomputable def hurwitzOppositePlaneRow (T a b:ℝ) (S:Set ℝ) (s:Bool) (y:ℝ×ℝ):ℂ:=
  S.indicator (fun v=>if y.2/T∈Set.Ioc a b then hurwitzNormalizedSignedProfile s (v*(y.2/T)) else 0) (T*y.1)

private theorem plane_mass {T K a b:ℝ} (k1:1≤K) (t1:1≤T) (al:1/K≤a) (ab:a≤b) (bh:b≤K)
    (S:Set ℝ) (sm:MeasurableSet S) (sub:S⊆Set.Icc (1/K) K) (s:Bool):
    let G:=hurwitzOppositePlaneRow T a b S s
    (Measurable G) ∧ (∃M:ℝ,∀x,‖G x‖≤M) ∧
    (∀x,G x≠0→x.1∈Set.Icc (1/(K*T)) (K*T) ∧ |x.2|≤K*T) ∧
    (∫d in Set.Ioi (0:ℝ),∫c:ℝ,G (d,c))=∫v in S,∫w in a..b,hurwitzNormalizedSignedProfile s (v*w):=by
  intro G
  have kp:=zero_lt_one.trans_le k1
  have tp:=zero_lt_one.trans_le t1
  have pp:0<1/K:=by positivity
  let E:=hurwitzNormalizedSignedProfile s
  let W:=fun v w:ℝ=>if w∈Set.Ioc a b then E (v*w) else 0
  let B:=fun v:ℝ=>S.indicator (fun u=>∫w:ℝ,W u w) v
  have fm:=hurwitz_opposite_kernel_measurable T a b sm (ω:=fun _ _=>1) measurable_const s
  have gm:Measurable G:=by
    have cm:Measurable (fun z:ℝ×ℝ=>(((0,0):ℝ×ℝ),z)):=measurable_const.prodMk measurable_id
    have q:=fm.comp cm
    change Measurable (fun z:ℝ×ℝ=>1*G z) at q
    simpa only [one_mul] using q
  have hit (x:ℝ×ℝ) (h:G x≠0):T*x.1∈S ∧ x.2/T∈Set.Ioc a b:=by
    by_cases v:T*x.1∈S
    · change S.indicator _ _≠0 at h;rw [indicator_of_mem v] at h
      exact ⟨v,Classical.byContradiction fun q=>h (ite_eq_right q)⟩
    · exact False.elim (h (indicator_of_notMem v _))
  obtain ⟨Z,z0,P⟩:=hurwitz_signed_profile_lipschitz (mul_pos pp pp)
  have scope (x) (h:G x≠0):x.1∈Set.Icc (1/(K*T)) (K*T) ∧ |x.2|≤K*T:=by
    obtain ⟨v,w⟩:=hit x h
    have l:1/K≤x.1*T:=by simpa only [mul_comm] using (sub v).1
    have u:x.1*T≤K:=by simpa only [mul_comm] using (sub v).2
    have dx:0<x.1:=(mul_pos_iff_of_pos_right tp).mp (pp.trans_le l)
    have cy:0<x.2:=(div_pos_iff_of_pos_right tp).mp ((pp.trans_le al).trans w.1)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [←div_div];exact (div_le_iff₀ tp).mpr l
    · exact ((le_mul_of_one_le_right dx.le t1).trans u).trans (le_mul_of_one_le_right kp.le t1)
    · rw [abs_of_pos cy];exact (div_le_iff₀ tp).mp (w.2.trans bh)
  refine ⟨gm,⟨Z,?_⟩,scope,?_⟩
  · intro x;by_cases n:G x=0
    · rw [n,norm_zero];exact z0
    obtain ⟨v,w⟩:=hit x n
    change ‖S.indicator _ _‖≤_;rw [indicator_of_mem v,ite_eq_left w]
    exact (P s).1 _ (mul_le_mul (sub v).1 (al.trans w.1.le) pp.le (pp.trans_le (sub v).1).le)
  have inner (d:ℝ):(∫c:ℝ,G (d,c))=T • B (T*d):=by
    by_cases h:T*d∈S
    · simp only [G,hurwitzOppositePlaneRow,indicator_of_mem h,B]
      exact (Measure.integral_comp_div (W (T*d)) T).trans (by rw [abs_of_pos tp])
    · simp [G,hurwitzOppositePlaneRow,B,indicator_of_notMem h]
  simp_rw [inner]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun d hd=>by
    have db:d≤0:=le_of_not_gt hd
    have no:T*d∉S:=fun v=>(pp.trans_le (sub v).1).not_ge (mul_nonpos_of_nonneg_of_nonpos tp.le db)
    simp [B,indicator_of_notMem no])]
  rw [MeasureTheory.integral_smul,Measure.integral_comp_mul_left B T,abs_of_pos (inv_pos.mpr tp),←mul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  dsimp only [B];rw [integral_indicator sm]
  apply setIntegral_congr_fun sm;intro v _
  change (∫w:ℝ,W v w)=∫w in a..b,E (v*w)
  rw [intervalIntegral.integral_of_le ab,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro w
  by_cases h:w∈Set.Ioc a b
  · exact (ite_eq_left h).trans (indicator_of_mem h (fun w:ℝ=>E (v*w))).symm
  · exact (ite_eq_right h).trans (indicator_of_notMem h (fun w:ℝ=>E (v*w))).symm

theorem hurwitz_opposite_siegel_covariance_uniform :
    ∃D:ℝ,0≤D ∧ ∀K:ℝ,1≤K →
    ∃C:ℝ,0≤C ∧ C≤D*K^5 ∧ ∀{T a b M:ℝ},2*K^2≤T → 1/K≤a → a≤b → b≤K → 0≤M →
    ∀S:Set ℝ,MeasurableSet S → S⊆Set.Icc (1/K) K → ∀ω:ℝ→ℝ→ℂ,Measurable (Function.uncurry ω) →
    (∀d c,‖ω d c‖≤M) → (∀d c,ω d c≠0 → d∈Set.Icc (1/K) K ∧ |c|≤K) → ∀s:Bool,
    let A:=hurwitzPrimitiveSiegel (Function.uncurry ω)
    let B:=hurwitzPrimitiveSiegel (hurwitzOppositePlaneRow T a b S s)
    ‖(∫g in hurwitzFrameDomain,A g*B g ∂hurwitzProbabilityHaar)-
     (∫g in hurwitzFrameDomain,A g ∂hurwitzProbabilityHaar)*(∫g in hurwitzFrameDomain,B g ∂hurwitzProbabilityHaar)‖≤
     M*((6/π^2)*(C*(3+log (2*T*K^2))/T)*volume.real S)*volume.real (Set.Icc (-K) K)*volume.real (Set.Icc (1/K) K):=by
  obtain ⟨D,d0,all⟩:=hurwitz_probability_opposite_box_uniform
  refine ⟨D,d0,?_⟩
  intro K k1
  obtain ⟨C,c0,cost,H⟩:=all K k1
  refine ⟨C,c0,cost,?_⟩
  intro T a b M big al ab bh m0 S sm sub ω om bound supp s A B
  let f:=Function.uncurry ω
  let h:=hurwitzOppositePlaneRow T a b S s
  have kp:=zero_lt_one.trans_le k1
  have pp:0<1/K:=by positivity
  have t1:1≤T:=by linarith only [big,one_le_pow₀ k1 (n:=2)]
  have kt:=one_le_mul_of_one_le_of_one_le k1 t1
  obtain ⟨hm,⟨Z,bz⟩,hs,he⟩:=plane_mass k1 t1 al ab bh S sm sub s
  have fs (x:ℝ×ℝ) (nz:f x≠0):x.1∈Set.Icc (1/K) K ∧ |x.2|≤K:=supp x.1 x.2 nz
  have absb {K:ℝ} (k:1≤K) {x:ℝ×ℝ} (v:x.1∈Set.Icc (1/K) K ∧ |x.2|≤K):|x.1|≤K ∧ |x.2|≤K:=by
    rw [abs_of_pos ((one_div_pos.mpr (zero_lt_one.trans_le k)).trans_le v.1.1)]
    exact ⟨v.1.2,v.2⟩
  have product (g:SL(2,ℝ)):=hurwitz_siegel_product_rows g f h kp.le (zero_le_one.trans kt) (fun x z=>absb k1 (fs x z)) (fun x z=>absb kt (hs x z))
  have first:=hurwitz_primitive_siegel_mean k1 f om (fun x=>bound x.1 x.2) fs
  have second:=hurwitz_primitive_siegel_mean kt h hm bz hs
  have chop:(∫d in Set.Ioi (0:ℝ),∫c:ℝ,f (d,c))=
      ∫d in Set.Icc (1/K) K,∫c in Set.Icc (-K) K,ω d c:=by
    have zero (d:ℝ) (q:d∈Set.Ioi 0 \ Set.Icc (1/K) K):(∫c:ℝ,f (d,c))=0:=by
      have van (c:ℝ):f (d,c)=0:=Classical.byContradiction fun nz=>q.2 (fs _ nz).1
      simp only [van,integral_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t:=Set.Ioi (0:ℝ)) (s:=Set.Icc (1/K) K) measurableSet_Ioi (fun d h=>pp.trans_le h.1) zero]
    apply setIntegral_congr_fun measurableSet_Icc;intro d _
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun c hc=>Classical.byContradiction fun nz=>hc (abs_le.mp (supp d c nz).2))).symm
  dsimp only [A,B]
  change ‖(∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g ∂hurwitzProbabilityHaar)-_‖≤_
  simp_rw [product]
  rw [first,second,he,chop]
  convert H big al ab bh m0 S sm sub ω om bound supp s using 2
  dsimp only [f,h,hurwitzOppositePlaneRow,hurwitzOppositeRayKernel,Function.uncurry]
  ring

end YoungWu
end

-- EndpointLayerPacking
section
open Real Finset
open scoped Classical
namespace YoungWu
open private divisor_layer from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

theorem hurwitz_endpoint_layer_packing {p k l : ℕ} (hp : p.Prime) (kp : 0<k) (lp : 0<l)
    (ku : ¬p∣k) (lu : ¬p∣l) {n : ℤ} (nn : n≠0) (s : Bool) (x X y Y : ℕ) :
    ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)≤
      (n.natAbs:ℝ)*X/k+2 := by
  let f (h j : ℕ) : ℝ := if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then 1 else 0
  have pos (h j : ℕ) : 0≤f h j:=by dsimp [f];split <;> norm_num
  let g:=Nat.gcd k l
  let L:=hurwitzDeterminantLength k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
  have full:=divisor_layer hp ku lu kp lp (one_dvd k) (one_dvd l) n s x X y Y
  simp only [Nat.div_one,one_mul] at full
  change |(∑ h∈Ioc x X,∑ j∈Ioc y Y,f h j)-(if g∣n.natAbs then (g:ℝ)*L/k else 0)|≤2 at full
  have len : L≤X := by
    unfold L hurwitzDeterminantLength hurwitzDeterminantUpper hurwitzDeterminantLower
    apply max_le (Nat.cast_nonneg _) _
    linarith only [min_le_left (X:ℝ) ((↑((p:ℤ)*n)+(if s then -((k:ℝ)*y) else k*Y))/l),
      le_max_left (x:ℝ) ((↑((p:ℤ)*n)+(if s then -((k:ℝ)*Y) else k*y))/l),Nat.cast_nonneg (α:=ℝ) x]
  have price : (if g∣n.natAbs then (g:ℝ)*L/k else 0)≤(n.natAbs:ℝ)*X/k := by
    split_ifs with d
    · have w : (g:ℝ)≤n.natAbs:=by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr nn) d
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc _ ≤ (g:ℝ)*X := mul_le_mul_of_nonneg_left len (Nat.cast_nonneg _)
           _ ≤ _ := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _)
    · positivity
  let A:=(Ioc x X).filter fun h=>h.Coprime k
  let B:=(Ioc y Y).filter fun j=>j.Coprime l
  have count : ((hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y).card:ℝ)=∑ h∈A,∑ j∈B,f h j := by
    rw [←sum_product (f:=fun z:ℕ×ℕ=>f z.1 z.2)]
    dsimp only [f];rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [count]
  calc _ ≤ ∑ h∈A,∑ j∈Ioc y Y,f h j := sum_le_sum (fun h _=>sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _=>pos h j))
       _ ≤ ∑ h∈Ioc x X,∑ j∈Ioc y Y,f h j := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun h _ _=>sum_nonneg (fun j _=>pos h j))
       _ ≤ _ := by linarith only [(abs_le.mp full).2,price]

end YoungWu
end
