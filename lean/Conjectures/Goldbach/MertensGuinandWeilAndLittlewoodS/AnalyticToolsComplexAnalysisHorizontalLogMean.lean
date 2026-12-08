import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisHorizontalLogKernel
import Mathlib.Topology.Order.ProjIcc
-- Ported from AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalLogMean in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Real Set Filter Metric Finset MeasureTheory
open scoped Topology Interval
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem continuousOn_horizontalIntegral {g : ℂ→ℝ} {a b v w : ℝ} (hab : a≤b) (hvw : v≤w)
    {U : Set ℂ} (hg : ContinuousOn g U)
    (hr : ∀ x∈Icc a b, ∀ t∈Icc v w, (x:ℂ)+(t:ℂ)*I∈U) :
    ContinuousOn (fun t : ℝ => ∫ x in a..b, g ((x:ℂ)+(t:ℂ)*I)) (Icc v w) := by
  let X (x : ℝ) : ℝ := (projIcc a b hab x:ℝ)
  let T (t : ℝ) : ℝ := (projIcc v w hvw t:ℝ)
  let F (t x : ℝ) := g ((X x:ℂ)+(T t:ℂ)*I)
  have hX : Continuous X := continuous_subtype_val.comp continuous_projIcc
  have hT : Continuous T := continuous_subtype_val.comp continuous_projIcc
  have hF : Continuous F.uncurry := by
    apply hg.comp_continuous (f:=fun p : ℝ×ℝ => (X p.2:ℂ)+(T p.1:ℂ)*I) (by fun_prop)
    intro p
    exact hr _ (projIcc a b hab p.2).2 _ (projIcc v w hvw p.1).2
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hF a b).continuousOn.congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  simp [F,X,T,projIcc_of_mem hab hx,projIcc_of_mem hvw ht]

set_option maxHeartbeats 800000 in

theorem integral_log_norm_of_factors {f g : ℂ→ℂ} {U : Set ℂ} (Z : Finset ℂ) (m : ℂ→ℕ)
    (hg : ContinuousOn g U) (hn : ∀ z∈U, g z≠0)
    (hfac : ∀ z∈U, z∉Z → Real.log ‖f z‖=(∑ u∈Z,(m u:ℝ)*Real.log ‖z-u‖)+Real.log ‖g z‖)
    {a b t : ℝ} (hab : a≤b) (hr : ∀ x∈Icc a b, (x:ℂ)+(t:ℂ)*I∈U) :
    IntervalIntegrable (fun x : ℝ => Real.log ‖f ((x:ℂ)+(t:ℂ)*I)‖) volume a b ∧
    (∫ x in a..b, Real.log ‖f ((x:ℂ)+(t:ℂ)*I)‖) =
      (∑ u∈Z, (m u:ℝ)*(∫ x in a..b,horizontalLogKernel u t x))+
      ∫ x in a..b, Real.log ‖g ((x:ℂ)+(t:ℂ)*I)‖ := by
  classical
  let p (x : ℝ) := (x:ℂ)+(t:ℂ)*I
  let L (u : ℂ) (x : ℝ) := (m u:ℝ)*horizontalLogKernel u t x
  have hg' : ContinuousOn (fun z => Real.log ‖g z‖) U := hg.norm.log (fun z hz => norm_ne_zero_iff.mpr (hn z hz))
  have hgi : IntervalIntegrable (fun x => Real.log ‖g (p x)‖) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hg'.comp (by dsimp [p];fun_prop) hr
  have hLi (u : ℂ) : IntervalIntegrable (L u) volume a b :=
    (intervalIntegrable_horizontalLogKernel u t a b).const_mul _
  have hsum : IntervalIntegrable (fun x => ∑ u∈Z,L u x) volume a b := by
    rw [show (fun x => ∑ u∈Z,L u x) = (∑ u∈Z,L u) from funext (fun x => (Finset.sum_apply x Z L).symm)]
    exact IntervalIntegrable.sum Z (fun u _ => hLi u)
  have hi := hsum.add hgi
  have hne : ∀ᵐ x : ℝ, ∀ u∈Z, x≠u.re := (Finset.eventually_all Z).mpr (fun u _ => volume.ae_ne _)
  have he : ∀ᵐ x : ℝ, x∈Ι a b → Real.log ‖f (p x)‖=(∑ u∈Z,L u x)+Real.log ‖g (p x)‖ := by
    filter_upwards [hne] with x hx
    intro hmem
    rw [uIoc_of_le hab] at hmem
    apply hfac _ (hr x (Ioc_subset_Icc_self hmem))
    intro hp
    exact hx (p x) hp (by simp [p])
  refine ⟨(intervalIntegrable_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr he)).mpr hi,?_⟩
  rw [intervalIntegral.integral_congr_ae he,
    intervalIntegral.integral_add hsum hgi,
    intervalIntegral.integral_finsetSum (fun u _ => hLi u)]
  simp [L,p,intervalIntegral.integral_const_mul]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end

section


open Complex Real Set Filter Metric Finset MeasureTheory
open scoped Topology Interval
namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

noncomputable def horizontalLogMean (f : ℂ→ℂ) (t : ℝ) : ℝ :=
  ∫ x in (1/2:ℝ)..2, Real.log ‖f ((x:ℂ)+(t:ℂ)*I)‖

private theorem segment_distance {x t T : ℝ} (hx : x∈Set.Icc (1/2:ℝ) 2) :
    ‖((x:ℂ)+(t:ℂ)*I)-(2+(T:ℂ)*I)‖ ≤ 3/2+|t-T| := by
  rw [show ((x:ℂ)+(t:ℂ)*I)-(2+(T:ℂ)*I) = ((x-2:ℝ):ℂ)+((t-T:ℝ):ℂ)*I by push_cast;ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2)]
  linarith [hx.1]

theorem continuousAt_horizontalLogMean {f : ℂ→ℂ} {T M : ℝ} (hM : 0<M)
    (hf : AnalyticOnNhd ℂ f (closedBall (2+(T:ℂ)*I) (7/4)))
    (hc : f (2+(T:ℂ)*I)≠0) (hb : ∀ z∈sphere (2+(T:ℂ)*I) (7/4), ‖f z/f (2+(T:ℂ)*I)‖≤M) :
    ContinuousAt (horizontalLogMean f) T := by
  let c : ℂ := 2+(T:ℂ)*I
  let U := closedBall c (13/8)
  let J := Set.Icc (T-1/16) (T+1/16)
  have hsub : U⊆closedBall c (7/4) := closedBall_subset_closedBall (by norm_num)
  have hrect (x : ℝ) (hx : x∈Set.Icc (1/2:ℝ) 2) (t : ℝ) (ht : t∈J) : (x:ℂ)+(t:ℂ)*I∈U := by
    rw [show U=closedBall c (13/8) by rfl,mem_closedBall,dist_eq_norm]
    apply (segment_distance hx).trans
    have ht' : |t-T|≤1/16 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    linarith only [ht']
  obtain ⟨Z,g,_,_,hg,hn,_,H⟩ := disk_log_norm_factorization (r:=13/8) (by norm_num) (by norm_num) hM hf hc hb
  let m := analyticOrderNatAt f
  have hgc : ContinuousOn g U := (hg.mono hsub).continuousOn
  have hlog := hgc.norm.log (fun z hz => norm_ne_zero_iff.mpr (hn z hz))
  have hJ : J∈𝓝 T := Icc_mem_nhds (by linarith) (by linarith)
  have hreg := (continuousOn_horizontalIntegral (by norm_num : (1/2:ℝ)≤2)
    (by linarith : T-1/16≤T+1/16) hlog hrect).continuousAt hJ
  have hsing : Continuous (fun t : ℝ => ∑ u∈Z,(m u:ℝ)*(∫ x in (1/2:ℝ)..2,horizontalLogKernel u t x)) :=
    continuous_finsetSum _ (fun u _ => continuous_const.mul (continuous_integral_horizontalLogKernel u _ _))
  apply (hsing.continuousAt.add hreg).congr_of_eventuallyEq
  filter_upwards [hJ] with t ht
  exact (integral_log_norm_of_factors Z m hgc hn H (by norm_num) (fun x hx => hrect x hx t ht)).2

theorem abs_horizontalLogMean_le :
    ∃ C : ℝ, 0<C ∧ ∀ {f : ℂ→ℂ} {T M : ℝ}, 1≤M →
      let c : ℂ := 2+(T:ℂ)*I
      AnalyticOnNhd ℂ f (closedBall c (7/4)) → f c≠0 →
      (∀ z∈sphere c (7/4), ‖f z/f c‖≤M) →
      (∀ u∈zeroSet f c (13/8), 1≤‖c-u‖) →
      |horizontalLogMean f T|≤ C*(|Real.log ‖f c‖|+Real.log M) := by
  obtain ⟨K,hK,hkern⟩ := horizontalLogKernel_integral_abs_bound (a:=1/2) (b:=2) (K:=4) (by norm_num) (by norm_num)
  let L := Real.log (14/13)
  have hL : 0<L := Real.log_pos (by norm_num)
  let A := K+3+36*Real.log 13
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨38+A/L,by positivity,?_⟩
  intro f T M hM c hf hc hb hsep
  have hm := zero_lt_one.trans_le hM
  obtain ⟨Z,g,hZ,hN,hg,hn,hgb,H⟩ := disk_log_norm_factorization (r:=13/8) (by norm_num) (by norm_num) hm hf hc hb
  let m := analyticOrderNatAt f
  let N := ∑ u∈Z,m u
  have hN' : (N:ℝ)≤Real.log M/L := by
    dsimp only [N,L,m];push_cast;norm_num at hN ⊢;exact hN
  have hsub : closedBall c (13/8)⊆closedBall c (7/4) := closedBall_subset_closedBall (by norm_num)
  have hz (x : ℝ) (hx : x∈Set.Icc (1/2:ℝ) 2) : (x:ℂ)+(T:ℂ)*I∈closedBall c (3/2) := by
    rw [mem_closedBall,dist_eq_norm]
    simpa only [sub_self,abs_zero,add_zero] using segment_distance (T:=T) (t:=T) hx
  have hsub' : closedBall c (3/2)⊆closedBall c (13/8) := closedBall_subset_closedBall (by norm_num)
  have hrr := integral_log_norm_of_factors Z m (hg.mono hsub).continuousOn hn H (by norm_num : (1/2:ℝ)≤2)
    (fun x hx => hsub' (hz x hx))
  have hmem {u : ℂ} (hu : u∈Z) : u∈zeroSet f c (13/8) := hZ ▸ (show u∈(Z:Set ℂ) from hu)
  have hd {u : ℂ} (hu : u∈Z) : ‖c-u‖≤13/8 := by
    rw [norm_sub_rev,←dist_eq_norm];exact (mem_closedBall.mp (hmem hu).1)
  have hclog : |Real.log ‖g c‖| ≤ |Real.log ‖f c‖|+2*N := by
    have hcn : c∉Z := fun h => hc (hmem h).2
    have he := H c (mem_closedBall_self (by norm_num)) hcn
    have hsum : |∑ u∈Z, (m u:ℝ)*Real.log ‖c-u‖|≤2*N := by
      apply (abs_sum_le_sum_abs ..).trans
      calc _ ≤ ∑ u∈Z,(m u:ℝ)*2 := by
             apply sum_le_sum
             intro u hu
             rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Real.log_nonneg (hsep u (hmem hu)))]
             exact mul_le_mul_of_nonneg_left ((Real.log_le_self (norm_nonneg _)).trans ((hd hu).trans (by norm_num))) (Nat.cast_nonneg _)
           _ = _ := by dsimp [N];push_cast;rw [←sum_mul,mul_comm]
    change Real.log ‖f c‖=(∑ u∈Z,(m u:ℝ)*Real.log ‖c-u‖)+Real.log ‖g c‖ at he
    rw [show Real.log ‖g c‖=Real.log ‖f c‖-∑ u∈Z,(m u:ℝ)*Real.log ‖c-u‖ by linarith only [he] ]
    exact (abs_sub ..).trans (add_le_add le_rfl hsum)
  have hreg : |∫ x in (1/2:ℝ)..2,Real.log ‖g ((x:ℂ)+(T:ℂ)*I)‖| ≤
      (|Real.log ‖f c‖|+2*N+24*(Real.log M+N*Real.log 13))*(3/2) := by
    have Hreg := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x : ℝ => Real.log ‖g ((x:ℂ)+(T:ℂ)*I)‖) (a:=1/2) (b:=2)
      (C:=|Real.log ‖f c‖|+2*N+24*(Real.log M+N*Real.log 13)) (fun x hx => by
        have hx' : x∈Set.Icc (1/2:ℝ) 2 := by rw [uIoc_of_le (by norm_num)] at hx;exact Ioc_subset_Icc_self hx
        have hlog := abs_log_norm_sub_le_of_ne_zero (r:=3/2) (R:=13/8) (M:=M*13^N) (by norm_num) (by norm_num)
          (hg.differentiableOn.mono (ball_subset_closedBall.trans hsub)) (fun u hu => hn u (ball_subset_closedBall hu))
          (fun u hu => (hgb u (hsub (ball_subset_closedBall hu))).trans_eq (by norm_num [N,m])) (hz x hx')
        rw [Real.log_mul hm.ne' (by positivity),Real.log_pow] at hlog
        norm_num at hlog
        rw [Real.norm_eq_abs]
        have htri := abs_sub_le (Real.log ‖g ((x:ℂ)+(T:ℂ)*I)‖) (Real.log ‖g c‖) 0
        simp only [sub_zero] at htri
        linarith only [htri,hlog,hclog])
    norm_num at Hreg ⊢
    exact Hreg
  have hsing : |∑ u∈Z,(m u:ℝ)*(∫ x in (1/2:ℝ)..2,horizontalLogKernel u T x)|≤K*N := by
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ u∈Z,(m u:ℝ)*K := by
           apply sum_le_sum
           intro u hu
           have hu' : ‖u-(T:ℂ)*I‖≤4 := by
             have he : u-(T:ℂ)*I=(u-c)+2 := by dsimp [c];ring
             rw [he];apply (norm_add_le ..).trans
             rw [norm_sub_rev];norm_num;linarith only [hd hu]
           rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
           apply le_trans _ (hkern u T hu')
           simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
             (f:=horizontalLogKernel u T) (μ:=volume) (by norm_num : (1/2:ℝ)≤2)
         _ = _ := by dsimp [N];push_cast;rw [←sum_mul,mul_comm]
  unfold horizontalLogMean
  rw [hrr.2]
  apply (abs_add_le ..).trans ((add_le_add hsing hreg).trans ?_)
  have HN := mul_le_mul_of_nonneg_left hN' hA
  have hb₀ := abs_nonneg (Real.log ‖f c‖)
  have hm₀ := Real.log_nonneg hM
  have hpad := mul_nonneg hb₀ (div_nonneg hA hL.le)
  dsimp only [A] at HN hpad ⊢
  simp only [div_eq_mul_inv] at HN hpad ⊢
  linarith only [HN,hb₀,hm₀,hpad]

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis


end
