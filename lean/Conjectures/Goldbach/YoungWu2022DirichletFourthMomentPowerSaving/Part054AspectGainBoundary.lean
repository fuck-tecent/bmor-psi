import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part053AspectGainBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part049AspectGainShift
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part042HeckeBoundaryMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

-- AspectGainBoundary
section
section

open Real MeasureTheory Set
open scoped ComplexConjugate Classical
namespace YoungWu
open private partial_log_change partial_log_shift from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part053AspectGainBox

private theorem moving_integral {α:Type*} [MeasurableSpace α]
    (f:α×ℝ→ℂ) (fm:Measurable f) (D:α→Set ℝ)
    (hd:MeasurableSet {v:α×ℝ|v.2∈D v.1}) (dm:∀x,MeasurableSet (D x)):
    Measurable (fun x:α=>∫t in D x,f (x,t)):=by
  let S:={v:α×ℝ|v.2∈D v.1}
  have e:(fun x:α=>∫t in D x,f (x,t))=fun x:α=>∫t:ℝ,S.indicator f (x,t):=by
    funext x
    rw [←integral_indicator (dm x)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun a=>by simp only [indicator,S,mem_ofPred_eq])
  rw [e]
  exact ((fm.indicator hd).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem hurwitz_aspect_directed_mean_meas {α:Type*} [MeasurableSpace α] {R E:α→ℝ}
    (rm:Measurable R) (em:Measurable E) (s w z:Bool):
    Measurable (fun x:α=>hurwitzAspectDirectedMean (R x) (E x) s w z):=by
  have tail (i:Bool) {V:α→ℝ} (vm:Measurable V):Measurable (fun x=>hurwitzAspectProfileTail i (V x)):=
    moving_integral (fun v=>hurwitzNormalizedSignedProfile i v.2)
      ((hurwitz_signed_profile_measurable i).comp measurable_snd) (fun x=>Ioi (V x))
      (measurableSet_lt (vm.comp measurable_fst) measurable_snd) (fun _=>measurableSet_Ioi)
  have layer (m:ℝ):Measurable (fun x:α=>hurwitzAspectDirectedLayer (R x) (E x) m s w z):=by
    have bm:Measurable (hurwitzCrossPartner m s):=by
      cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
    let f:=fun v:α×ℝ=>hurwitzCrossChordTest (R v.1) m v.2 s w z
    have fm:Measurable f:=
      ((hurwitz_signed_profile_measurable w).comp (measurable_snd.div (rm.comp measurable_fst))).mul
        (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp
          ((bm.comp measurable_snd).mul (rm.comp measurable_fst))))
    have dm:MeasurableSet {v:α×ℝ|v.2∈hurwitzAspectDirectedDomain (E v.1) m s}:=
      ((hurwitz_cross_domain_meas m s).preimage measurable_snd).inter
        ((measurableSet_lt (em.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt (em.comp measurable_fst) (bm.comp measurable_snd)))
    exact moving_integral f fm (fun x=>hurwitzAspectDirectedDomain (E x) m s) dm
      (fun x=>hurwitz_aspect_directed_meas (E x) m s)
  unfold hurwitzAspectDirectedMean hurwitzAspectDirectedProgression
  apply Measurable.const_mul
  apply Measurable.tsum
  intro r
  apply Measurable.const_mul
  apply Measurable.sub
  · apply Measurable.tsum
    intro n
    by_cases h:n=0
    · simp only [h,ite_true];exact measurable_const
    · simp only [ite_eq_right h];exact layer _
  · exact ((tail w (em.div rm)).mul (Complex.continuous_conj.measurable.comp (tail z (em.mul rm)))).div measurable_const

noncomputable def hurwitzAspectWindow (F:ℝ×ℝ→ℂ) (a b c d:ℝ):ℂ:=
  ∫x in a..b,∫y in c..d,F (x,y)

structure HurwitzAspectWindowRegular (F:ℝ×ℝ→ℂ):Prop where
  meas:Measurable F
  cap:∃C:ℝ,0≤C ∧ ∀v,‖F v‖≤C

namespace HurwitzAspectWindowRegular
variable {F G:ℝ×ℝ→ℂ}

private theorem ii {f:ℝ→ℂ} (fm:Measurable f) {C:ℝ} (cap:∀t,‖f t‖≤C) (a b:ℝ):
    IntervalIntegrable f volume a b:=by
  constructor <;> exact (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono' fm.aestronglyMeasurable
    (.of_forall cap)

theorem inner (h:HurwitzAspectWindowRegular F) (x c d:ℝ):
    IntervalIntegrable (fun y=>F (x,y)) volume c d:=by
  obtain ⟨C,_,cap⟩:=h.cap
  exact ii (h.meas.comp (measurable_const.prodMk measurable_id)) (fun y=>cap _) _ _

theorem outer (h:HurwitzAspectWindowRegular F) (a b c d:ℝ):
    IntervalIntegrable (fun x=>∫y in c..d,F (x,y)) volume a b:=by
  obtain ⟨C,_,cap⟩:=h.cap
  have m:Measurable (fun x=>∫y in c..d,F (x,y)):=
    (h.meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc c d))).measurable.sub
      (h.meas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc d c))).measurable
  exact ii m (C:=C*|d-c|) (fun x=>intervalIntegral.norm_integral_le_of_norm_le_const (fun y _=>cap _)) _ _

theorem left (h:HurwitzAspectWindowRegular F) (a b c u v:ℝ):
    hurwitzAspectWindow F a b u v+hurwitzAspectWindow F b c u v=hurwitzAspectWindow F a c u v:=
  intervalIntegral.integral_add_adjacent_intervals (h.outer ..) (h.outer ..)

theorem right (h:HurwitzAspectWindowRegular F) (a b c u v:ℝ):
    hurwitzAspectWindow F u v a b+hurwitzAspectWindow F u v b c=hurwitzAspectWindow F u v a c:=by
  unfold hurwitzAspectWindow
  rw [←intervalIntegral.integral_add (h.outer ..) (h.outer ..)]
  apply intervalIntegral.integral_congr;intro x _
  exact intervalIntegral.integral_add_adjacent_intervals (h.inner ..) (h.inner ..)

theorem sub (h:HurwitzAspectWindowRegular F) (j:HurwitzAspectWindowRegular G) (a b c d:ℝ):
    hurwitzAspectWindow F a b c d-hurwitzAspectWindow G a b c d=
      hurwitzAspectWindow (fun v=>F v-G v) a b c d:=by
  unfold hurwitzAspectWindow
  rw [←intervalIntegral.integral_sub (h.outer ..) (j.outer ..)]
  apply intervalIntegral.integral_congr;intro x _
  exact (intervalIntegral.integral_sub (h.inner ..) (j.inner ..)).symm

end HurwitzAspectWindowRegular

theorem hurwitz_aspect_window_norm {F:ℝ×ℝ→ℂ} {a b c d A:ℝ} (ab:a≤b) (cd:c≤d)
    (cap:∀x∈Ioc a b,∀y∈Ioc c d,‖F (x,y)‖≤A):
    ‖hurwitzAspectWindow F a b c d‖≤A*(d-c)*(b-a):=by
  rw [hurwitzAspectWindow,intervalIntegral.integral_of_le ab]
  have ib (x:ℝ) (hx:x∈Ioc a b):‖∫y in c..d,F (x,y)‖≤A*(d-c):=by
    rw [intervalIntegral.integral_of_le cd]
    simpa only [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr cd)] using
      norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioc_lt_top (cap x hx)
  simpa only [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr ab)] using
    norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioc_lt_top ib

theorem hurwitz_aspect_window_shift (F:ℝ×ℝ→ℂ) (a b c d t:ℝ):
    hurwitzAspectWindow (fun v=>F (v.1-t,v.2-t)) a b c d=
      hurwitzAspectWindow F (a-t) (b-t) (c-t) (d-t):=by
  unfold hurwitzAspectWindow
  have h (x:ℝ):(∫y in c..d,F (x-t,y-t))=∫y in (c-t)..(d-t),F (x-t,y):=
    intervalIntegral.integral_comp_sub_right (fun y=>F (x-t,y)) t
  simp_rw [h]
  exact intervalIntegral.integral_comp_sub_right (fun x=>∫y in (c-t)..(d-t),F (x,y)) t

noncomputable def hurwitzAspectDirectedKernel (p:ℕ) (w z:Bool) (v:ℝ×ℝ):ℂ:=
  hurwitzAspectDirectedMean (Real.exp (v.2-v.1)) (Real.exp (v.1+v.2)/p) (w.xor z) w z

theorem hurwitz_aspect_kernel_regular (p:ℕ) (w z:Bool):
    HurwitzAspectWindowRegular (hurwitzAspectDirectedKernel p w z):=by
  refine ⟨hurwitz_aspect_directed_mean_meas (R:=fun v:ℝ×ℝ=>Real.exp (v.2-v.1))
    (E:=fun v:ℝ×ℝ=>Real.exp (v.1+v.2)/p) (by fun_prop) (by fun_prop) (w.xor z) w z,?_⟩
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_directed_mean_size
  exact ⟨C,c0,fun v=>H (exp_pos _) (by positivity) (w.xor z) w z⟩

theorem hurwitz_aspect_window_zero (a b c d:ℝ) (w z:Bool):
    hurwitzAspectWindow (hurwitzAspectDirectedKernel 0 w z) a b c d=hurwitzAspectLogBox a b c d w z:=by
  rw [hurwitzAspectWindow,hurwitzAspectLogBox,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro x _
  dsimp only
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro y _
  simp only [hurwitzAspectDirectedKernel,Nat.cast_zero,div_zero,hurwitz_aspect_directed_mean_zero (exp_pos _),
    hurwitzForwardLogKernel]

theorem hurwitz_aspect_directed_log_box (p:ℕ) {K U L V:ℝ} (kp:0<K) (up:0<U) (lp:0<L) (vp:0<V) (w z:Bool):
    hurwitzAspectWindow (hurwitzAspectDirectedKernel p w z) (log K) (log U) (log L) (log V)=
      hurwitzAspectDirectedMain (L/K) (K*L/p) (U/K) (V/L) (w.xor z) w z:=by
  let F:=fun u v:ℝ=>hurwitzAspectDirectedMean (L/K*v/u) (K*L/p*u*v) (w.xor z) w z
  rw [hurwitzAspectWindow,hurwitzAspectDirectedMain,partial_log_shift kp up]
  calc
    _ = ∫x in (0:ℝ)..log (U/K),∫y in (0:ℝ)..log (V/L),F (Real.exp x) (Real.exp y):=by
      apply intervalIntegral.integral_congr;intro x _
      dsimp only;rw [partial_log_shift lp vp]
      apply intervalIntegral.integral_congr;intro y _
      dsimp only [hurwitzAspectDirectedKernel,F]
      simp only [Real.exp_sub,Real.exp_add,Real.exp_log kp,Real.exp_log lp]
      congr 1
      · field_simp
      · ring
    _ = ∫u in (1:ℝ)..(U/K),u⁻¹ • (∫y in (0:ℝ)..log (V/L),F u (Real.exp y)):=
      partial_log_change (div_pos up kp) (fun u=>∫y in (0:ℝ)..log (V/L),F u (Real.exp y))
    _ = _:=by
      apply intervalIntegral.integral_congr;intro u _
      dsimp only
      rw [intervalIntegral.integral_smul]
      exact congrArg (fun z:ℂ=>u⁻¹ • z) (partial_log_change (div_pos vp lp) (F u))

noncomputable def hurwitzAspectDirectedDifference (p K U L V:ℕ) (w z:Bool):ℂ:=
  hurwitzAspectDirectedBox p K U L V w z-
    hurwitzAspectWindow (hurwitzAspectDirectedKernel p w z) (log K) (log U) (log L) (log V)

theorem hurwitz_aspect_directed_diff_left {a b c:ℕ} (ab:a≤b) (bc:b≤c) (p i j:ℕ) (w z:Bool):
    hurwitzAspectDirectedDifference p a b i j w z+
      hurwitzAspectDirectedDifference p b c i j w z=hurwitzAspectDirectedDifference p a c i j w z:=by
  simp only [hurwitzAspectDirectedDifference,hurwitzAspectDirectedBox]
  rw [sub_add_sub_comm,(hurwitz_aspect_kernel_regular p w z).left,Finset.sum_Ioc_consecutive _ ab bc]

theorem hurwitz_aspect_directed_diff_right {a b c:ℕ} (ab:a≤b) (bc:b≤c) (p i j:ℕ) (w z:Bool):
    hurwitzAspectDirectedDifference p i j a b w z+
      hurwitzAspectDirectedDifference p i j b c w z=hurwitzAspectDirectedDifference p i j a c w z:=by
  simp only [hurwitzAspectDirectedDifference,hurwitzAspectDirectedBox]
  rw [sub_add_sub_comm,(hurwitz_aspect_kernel_regular p w z).right,←Finset.sum_add_distrib]
  simp_rw [Finset.sum_Ioc_consecutive _ ab bc]

private theorem glue_count (W:ℕ→ℕ→ℂ)
    (add:∀{a b c:ℕ},a≤b→b≤c→W a b+W b c=W a c)
    {A:ℝ} (a0:0≤A) {L V:ℕ} (lp:0<L) (lv:L≤V)
    (cap:∀{K U:ℕ},L≤K→K≤U→U≤2*K→‖W K U‖≤A):
    ‖W L V‖≤A*(2*(1+log V)):=by
  have two:1≤2*log 2:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have aux (N:ℕ):∀{K:ℕ},L≤K→K≤V→V≤2^N*K→‖W K V‖≤A*(1+2*(log V-log K)):=by
    induction N with
    | zero=>
      intro K lk kv hv
      rw [pow_zero,one_mul] at hv
      apply (cap lk kv (by omega)).trans
      have le:=Real.log_le_log (Nat.cast_pos.mpr (lp.trans_le lk)) (Nat.cast_le.mpr kv)
      exact le_mul_of_one_le_right a0 (by linarith)
    | succ n ih=>
      intro K lk kv hv
      have kp:=lp.trans_le lk
      by_cases small:V≤2*K
      · apply (cap lk kv small).trans
        have le:=Real.log_le_log (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr kv)
        exact le_mul_of_one_le_right a0 (by linarith)
      have h:K≤2*K:=by omega
      have m:2*K≤V:=le_of_not_ge small
      rw [pow_succ,mul_assoc] at hv
      rw [←add h m]
      apply (norm_add_le ..).trans
      apply (add_le_add (cap lk h le_rfl) (ih (lk.trans h) m hv)).trans
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (Nat.cast_pos.mpr kp).ne']
      nlinarith only [mul_le_mul_of_nonneg_left two a0]
  apply (aux V (le_refl L) lv ((Nat.lt_two_pow_self (n:=V)).le.trans (Nat.le_mul_of_pos_right _ lp))).trans
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg (show 1≤(L:ℝ) by exact_mod_cast lp)]) a0

theorem hurwitz_aspect_directed_large :
    ∃C:ℝ,0≤C ∧ ∀{p L T:ℕ},0<p→0<L→L≤T→∀w z:Bool,
    ‖hurwitzAspectDirectedDifference p L T L T w z‖≤C*(L:ℝ)^(-(1/3):ℝ)*(1+log T)^2:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_partial
  refine ⟨8*A,by positivity,?_⟩
  intro p L T pp lp lt w z
  let B:=2*A*(L:ℝ)^(-(1/3):ℝ)
  let V:=2*(1+log T)
  have b0:0≤B:=by dsimp only [B];positivity
  have v0:0≤V:=by dsimp only [V];positivity [Real.log_nonneg (show 1≤(T:ℝ) by exact_mod_cast lp.trans_le lt)]
  have cap {K U J Y:ℕ} (lk:L≤K) (ku:K≤U) (uk:U≤2*K) (lj:L≤J) (jy:J≤Y) (yj:Y≤2*J):
      ‖hurwitzAspectDirectedDifference p K U J Y w z‖≤B:=by
    have kp:=lp.trans_le lk
    have jp:=lp.trans_le lj
    rw [hurwitzAspectDirectedDifference,hurwitz_aspect_directed_log_box p
      (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr (kp.trans_le ku))
      (Nat.cast_pos.mpr jp) (Nat.cast_pos.mpr (jp.trans_le jy))]
    apply (H kp jp ku uk jy yj pp w z).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr lk) (by norm_num:-(1/3:ℝ)≤0))
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr lj) (by norm_num:-(1/3:ℝ)≤0))) a0).trans_eq
    dsimp only [B];ring
  have row {K U:ℕ} (lk:L≤K) (ku:K≤U) (uk:U≤2*K):
      ‖hurwitzAspectDirectedDifference p K U L T w z‖≤B*V:=
    glue_count (fun a b=>hurwitzAspectDirectedDifference p K U a b w z)
      (fun ab bc=>hurwitz_aspect_directed_diff_right ab bc p K U w z) b0 lp lt
      (fun lj jy yj=>cap lk ku uk lj jy yj)
  apply (glue_count (fun a b=>hurwitzAspectDirectedDifference p a b L T w z)
    (fun ab bc=>hurwitz_aspect_directed_diff_left ab bc p L T w z) (mul_nonneg b0 v0) lp lt
    (fun lk ku uk=>row lk ku uk)).trans_eq
  dsimp only [B,V];ring

end YoungWu

end

section

open Real MeasureTheory Finset
namespace YoungWu

private theorem short_discrete :
    ∃C:ℝ,0≤C ∧ ∀{p K T:ℕ},0<p→∀w z:Bool,
    ‖hurwitzAspectDirectedBox p 0 T 0 T w z-hurwitzAspectDirectedBox p K T K T w z-
      (hurwitzAspectPartialBox 0 T 0 T w z-hurwitzAspectPartialBox K T K T w z)‖≤
      C*(1+log T)^2*((K:ℝ)^2/p)^(1/5:ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_short_total
  refine ⟨C,c0,?_⟩
  intro p K T pp w z
  let F:=fun k l=>hurwitzAspectDirectedPair p k l w z-hurwitzFixedPairConstant k l w z
  have filter_id:{k∈Ioc 0 T|K<k}=Ioc K T:=by ext k;simp;omega
  have e (k l:ℕ):(if k≤K ∨ l≤K then F k l else 0)=F k l-
      (if K<k then (if K<l then F k l else 0) else 0):=by
    by_cases h:k≤K
    · simp [h,not_lt.mpr h]
    · by_cases u:l≤K
      · simp [u,not_lt.mpr u]
      · simp [h,u,lt_of_not_ge h,lt_of_not_ge u]
  have inner (k:ℕ):
      (∑l∈Ioc 0 T,if K<k then (if K<l then F k l else 0) else 0)=
      if K<k then ∑l∈Ioc K T,F k l else 0:=by
    by_cases h:K<k
    · rw [ite_eq_left h]
      simp only [ite_eq_left h,←sum_filter,filter_id]
    · simp [h]
  have eq:(∑k∈Ioc 0 T,∑l∈Ioc 0 T,if k≤K ∨ l≤K then F k l else 0)=
      hurwitzAspectDirectedBox p 0 T 0 T w z-hurwitzAspectDirectedBox p K T K T w z-
        (hurwitzAspectPartialBox 0 T 0 T w z-hurwitzAspectPartialBox K T K T w z):=by
    simp_rw [e,sum_sub_distrib,inner]
    rw [←sum_filter,filter_id]
    simp only [F,hurwitzAspectDirectedBox,hurwitzAspectPartialBox,sum_sub_distrib];ring
  rw [←eq]
  apply (norm_sum_le ..).trans
  apply le_trans _ (H (K:=K) (T:=T) pp w z)
  apply sum_le_sum;intro k _
  apply (norm_sum_le ..).trans
  apply sum_le_sum;intro l _
  by_cases a:k≤K ∨ l≤K <;> simp [a,F]

private theorem short_window :
    ∃C:ℝ,0≤C ∧ ∀{p K T:ℕ},0<p→0<K→K≤T→∀w z:Bool,
    let F:=hurwitzAspectDirectedKernel p w z
    let G:=hurwitzAspectDirectedKernel 0 w z
    ‖hurwitzAspectWindow F 0 (log T) 0 (log T)-hurwitzAspectWindow F (log K) (log T) (log K) (log T)-
      (hurwitzAspectWindow G 0 (log T) 0 (log T)-hurwitzAspectWindow G (log K) (log T) (log K) (log T))‖≤
      C*(1+log T)^2*((K:ℝ)^2/p)^(1/5:ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_directed_mean_loss
  refine ⟨2*C,by positivity,?_⟩
  intro p K T pp kp kt w z F G
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have k0:=Real.log_nonneg (show 1≤(K:ℝ) by exact_mod_cast kp)
  have kt':=Real.log_le_log kr (Nat.cast_le.mpr kt)
  have t0:=k0.trans kt'
  let U:=fun v=>F v-G v
  let D:=((K:ℝ)^2/p)^(1/5:ℝ)
  have d0:0≤D:=by dsimp only [D];positivity
  have cap (x y:ℝ) (small:x≤log K ∨ y≤log K):‖U (x,y)‖≤C*D:=by
    let R:=Real.exp (y-x)
    let E:=Real.exp (x+y)/p
    have rp:0<R:=Real.exp_pos _
    have ep:0<E:=div_pos (Real.exp_pos _) pr
    have bound {t:ℝ} (ht:t≤log K):((Real.exp t)^2/p)^(1/5:ℝ)≤D:=by
      have h:Real.exp t≤K:=(Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log kr)
      dsimp only [D];gcongr
    dsimp only [U,F,G,hurwitzAspectDirectedKernel];rw [Nat.cast_zero,div_zero]
    apply (H rp ep.le (w.xor z) w z).trans
    apply mul_le_mul_of_nonneg_left _ c0
    rcases small with a|a
    · apply (min_le_left ..).trans
      rw [show E/R=(Real.exp x)^2/p by
        dsimp only [E,R];rw [Real.exp_add,Real.exp_sub];field_simp]
      exact bound a
    · apply (min_le_right ..).trans
      rw [show E*R=(Real.exp y)^2/p by
        dsimp only [E,R];rw [Real.exp_add,Real.exp_sub];field_simp]
      exact bound a
  have hf:HurwitzAspectWindowRegular F:=hurwitz_aspect_kernel_regular ..
  have hg:HurwitzAspectWindowRegular G:=hurwitz_aspect_kernel_regular ..
  have side {Q:ℝ×ℝ→ℂ} (h:HurwitzAspectWindowRegular Q):
      hurwitzAspectWindow Q 0 (log T) 0 (log T)-hurwitzAspectWindow Q (log K) (log T) (log K) (log T)=
      hurwitzAspectWindow Q 0 (log K) 0 (log T)+hurwitzAspectWindow Q (log K) (log T) 0 (log K):=by
    rw [←h.left 0 (log K) (log T),←h.right 0 (log K) (log T) (log K) (log T)];ring
  rw [side hf,side hg,add_sub_add_comm,hf.sub hg,hf.sub hg]
  apply (norm_add_le ..).trans
  have l:=hurwitz_aspect_window_norm (F:=U) k0 t0 (fun x hx y _=>cap x y (Or.inl hx.2))
  have r:=hurwitz_aspect_window_norm (F:=U) kt' k0 (fun x _ y hy=>cap x y (Or.inr hy.2))
  apply (add_le_add l r).trans
  have h:log T-0≤1+log T:=by linarith
  have v:log K-0≤1+log T:=by linarith
  have t:log T-log K≤1+log T:=by linarith
  apply le_trans (b:=C*D*(1+log T)*(1+log T)+C*D*(1+log T)*(1+log T))
  · exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) v (by linarith) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left v (by positivity)) t (by linarith) (by positivity))
  · dsimp only [D];exact le_of_eq (by ring)

private theorem correction_stage :
    ∃C:ℝ,0≤C ∧ ∀{p K T:ℕ},0<p→0<K→K≤T→∀w z:Bool,
    ‖hurwitzAspectDirectedDifference p 0 T 0 T w z-hurwitzAspectCorrection w z‖≤
      C*(1+log T)^2*((K:ℝ)^(-(1/4):ℝ)+((K:ℝ)^2/p)^(1/5:ℝ)):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_large
  obtain ⟨B,b0,G⟩:=hurwitz_aspect_gain_correction
  obtain ⟨C,c0,L⟩:=hurwitz_aspect_gain_strips
  obtain ⟨P,p0,M⟩:=short_discrete
  obtain ⟨Q,q0,S⟩:=short_window
  refine ⟨A+2*B+C+P+Q,by positivity,?_⟩
  intro p K T pp kp kt w z
  let X:=((K:ℝ)^2/p)^(1/5:ℝ)
  let Y:=(K:ℝ)^(-(1/4):ℝ)
  let Z:=(1+log T)^2
  let J:=Z*(Y+X)
  have x0:0≤X:=by dsimp only [X];positivity
  have y0:0≤Y:=by dsimp only [Y];positivity
  have t0:=Real.log_nonneg (show 1≤(T:ℝ) by exact_mod_cast kp.trans_le kt)
  have z1:1≤Z:=one_le_pow₀ (le_add_of_nonneg_right t0)
  have z0:=zero_le_one.trans z1
  have lT:(T:ℝ)^(-(1/4):ℝ)≤Y:=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr kt) (by norm_num)
  have lK:(K:ℝ)^(-(1/3):ℝ)≤Y:=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast kp:1≤(K:ℝ)) (by norm_num)
  have yj:Y≤J:=(le_add_of_nonneg_right x0).trans (le_mul_of_one_le_left (add_nonneg y0 x0) z1)
  have xj:Z*X≤J:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left y0) z0
  let f:=hurwitzAspectDirectedDifference p K T K T w z
  let g:=hurwitzAspectDifference 0 T 0 T w z-hurwitzAspectCorrection w z
  let h:=hurwitzAspectDifference K T K T w z
  let m:=hurwitzAspectDirectedBox p 0 T 0 T w z-hurwitzAspectDirectedBox p K T K T w z-
      (hurwitzAspectPartialBox 0 T 0 T w z-hurwitzAspectPartialBox K T K T w z)
  let U:=hurwitzAspectDirectedKernel p w z
  let V:=hurwitzAspectDirectedKernel 0 w z
  let n:=hurwitzAspectWindow U 0 (log T) 0 (log T)-hurwitzAspectWindow U (log K) (log T) (log K) (log T)-
      (hurwitzAspectWindow V 0 (log T) 0 (log T)-hurwitzAspectWindow V (log K) (log T) (log K) (log T))
  have ef:‖f‖≤A*J:=by
    apply (H pp kp kt w z).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (lK.trans (le_add_of_nonneg_right x0)) a0) z0).trans_eq (by dsimp only [J,Z];ring)
  have eg:‖g‖≤2*B*J:=by
    apply (G (kp.trans_le kt) (kp.trans_le kt) w z).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add (lT.trans yj) (lT.trans yj)) b0).trans_eq (by ring)
  have eh:‖h‖≤C*J:=(L kt kp kt w z).1.trans (mul_le_mul_of_nonneg_left yj c0)
  have em:‖m‖≤P*J:=by
    apply (M (K:=K) (T:=T) pp w z).trans
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left xj p0
  have en:‖n‖≤Q*J:=by
    apply (S pp kp kt w z).trans
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left xj q0
  have eq:hurwitzAspectDirectedDifference p 0 T 0 T w z-hurwitzAspectCorrection w z=f+g-h+m-n:=by
    simp only [f,g,h,m,n,U,V,hurwitzAspectDifference,hurwitzAspectDirectedDifference,
      Nat.cast_zero,Real.log_zero,hurwitz_aspect_window_zero];ring
  rw [eq]
  have fg:=(norm_add_le f g).trans (add_le_add ef eg)
  have fgh:=(norm_sub_le (f+g) h).trans (add_le_add fg eh)
  have fghm:=(norm_add_le (f+g-h) m).trans (add_le_add fgh em)
  exact (norm_sub_le ..).trans ((add_le_add fghm en).trans_eq (by dsimp only [J,X,Y,Z];ring))

private theorem threshold {p T:ℕ} (p4:4≤p) (lt:(p:ℝ)/2≤T) (ut:T≤p):
    ∃K:ℕ,0<K ∧ K≤T ∧ (1+log T)^2*((K:ℝ)^(-(1/4):ℝ)+((K:ℝ)^2/p)^(1/5:ℝ))
      ≤(561^2*3:ℝ)*(p:ℝ)^(-(1/14):ℝ):=by
  have pr:4≤(p:ℝ):=by exact_mod_cast p4
  have pp:0<(p:ℝ):=by linarith
  have p1:1≤(p:ℝ):=by linarith
  let X:=(p:ℝ)^(3/10:ℝ)
  have x1:1≤X:=Real.one_le_rpow p1 (by norm_num)
  have xp:=zero_lt_one.trans_le x1
  have xt:X≤(p:ℝ)/2:=by
    have u:X^2≤(p:ℝ):=by
      dsimp only [X];rw [←Real.rpow_mul_natCast pp.le]
      simpa using Real.rpow_le_rpow_of_exponent_le p1 (by norm_num:(3/10:ℝ)*(2:ℕ)≤1)
    nlinarith
  let K:=⌊X⌋₊
  have k1:1≤K:=Nat.le_floor (by simpa using x1)
  have kr:1≤(K:ℝ):=by exact_mod_cast k1
  have xpK:(K:ℝ)≤X:=Nat.floor_le xp.le
  have kt:K≤T:=by exact_mod_cast xpK.trans (xt.trans lt)
  have low:X/2≤K:=by
    have h:X<(K:ℝ)+1:=Nat.lt_floor_add_one X
    linarith
  refine ⟨K,k1,kt,?_⟩
  have kprice:(K:ℝ)^(-(1/4):ℝ)≤2*(p:ℝ)^(-(3/40):ℝ):=by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) low (by norm_num)).trans
    rw [Real.div_rpow xp.le (by norm_num),Real.rpow_neg (by norm_num:0≤(2:ℝ)),div_inv_eq_mul]
    have e:X^(-(1/4):ℝ)=(p:ℝ)^(-(3/40):ℝ):=by
      dsimp only [X];rw [←Real.rpow_mul pp.le];norm_num
    rw [e,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:(1/4:ℝ)≤1)
  have sprice:((K:ℝ)^2/p)^(1/5:ℝ)≤(p:ℝ)^(-(3/40):ℝ):=by
    have h:((K:ℝ)^2/p)^(1/5:ℝ)≤(X^2/p)^(1/5:ℝ):=by gcongr
    apply h.trans
    dsimp only [X]
    rw [←Real.rpow_mul_natCast pp.le,show (p:ℝ)^((3/10:ℝ)*(2:ℕ))/p=(p:ℝ)^((3/10:ℝ)*(2:ℕ)-1) by rw [Real.rpow_sub pp,Real.rpow_one],←Real.rpow_mul pp.le]
    exact Real.rpow_le_rpow_of_exponent_le p1 (by norm_num)
  have price:(1+log T)^2≤561^2*(p:ℝ)^(1/280:ℝ):=by
    have h:=Real.log_le_rpow_div pp.le (by norm_num:0<(1/560:ℝ))
    have m:=Real.log_le_log (show 0<(T:ℝ) by linarith) (Nat.cast_le.mpr ut)
    have ge:=Real.one_le_rpow p1 (by norm_num:0≤(1/560:ℝ))
    have b:1+log T≤561*(p:ℝ)^(1/560:ℝ):=by linarith
    have t0:=Real.log_nonneg (show 1≤(T:ℝ) by linarith)
    apply (pow_le_pow_left₀ (by positivity) b 2).trans_eq
    rw [mul_pow,←Real.rpow_mul_natCast pp.le];norm_num
  apply (mul_le_mul price (add_le_add kprice sprice) (by positivity) (by positivity)).trans_eq
  have h:(p:ℝ)^(1/280:ℝ)*(p:ℝ)^(-(3/40):ℝ)=(p:ℝ)^(-(1/14):ℝ):=by
    rw [←Real.rpow_add pp];norm_num
  rw [←h];ring

theorem hurwitz_aspect_directed_correction :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},4≤p→(p:ℝ)/2≤T→T≤p→∀w z:Bool,
    ‖hurwitzAspectDirectedDifference p 0 T 0 T w z-hurwitzAspectCorrection w z‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,H⟩:=correction_stage
  refine ⟨C*(561^2*3),by positivity,?_⟩
  intro p T p4 lt ut w z
  obtain ⟨K,kp,kt,B⟩:=threshold p4 lt ut
  apply (H (by omega:0<p) kp kt w z).trans
  rw [mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left B c0

end YoungWu

end

section

open Real MeasureTheory Set
open scoped ComplexConjugate Classical
namespace YoungWu
open private directed_tail_one from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part049AspectGainShift

noncomputable def hurwitzAspectBoundaryKernel (w z:Bool) (v:ℝ×ℝ):ℂ:=
  hurwitzAspectDirectedKernel 1 w z v-
    if v.1≤0 ∧ v.2≤0 then hurwitzAspectDirectedKernel 0 w z v else 0

noncomputable def hurwitzAspectBoundary (w z:Bool):ℂ:=
  ∫v:ℝ×ℝ,hurwitzAspectBoundaryKernel w z v

theorem hurwitz_aspect_boundary_meas (w z:Bool):Measurable (hurwitzAspectBoundaryKernel w z):=
  (hurwitz_aspect_kernel_regular 1 w z).meas.sub
    (Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_const))
      (hurwitz_aspect_kernel_regular 0 w z).meas measurable_const)

private theorem mean_far :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0<E→∀s w z:Bool,‖hurwitzAspectDirectedMean R E s w z‖≤
      C*min ((E/R)^(-(1/5):ℝ)) ((E*R)^(-(1/5):ℝ)):=by
  obtain ⟨C,c0,H⟩:=directed_tail_one
  have m0:=hurwitz_aspect_mean_mass_nonneg
  refine ⟨hurwitzAspectMeanMass*C,by positivity,?_⟩
  intro R E rp ep s w z
  let d:=min ((E/R)^(-(1/5):ℝ)) ((E*R)^(-(1/5):ℝ))
  have d0:0≤d:=by dsimp only [d];positivity
  rw [mul_assoc hurwitzAspectMeanMass]
  refine hurwitz_aspect_mean_limit_bound (mul_nonneg c0 d0) ?_ (hurwitz_aspect_directed_pointwise rp ep.le s w z)
  intro r hr
  apply le_trans _ (mul_le_mul_of_nonneg_left (hurwitz_aspect_recip_half hr) (mul_nonneg c0 d0))
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  dsimp only [d];rw [mul_min_of_nonneg _ _ c0]
  apply le_min
  · have h:=H (inv_pos.mpr rp) ep hr s z w
    rw [←hurwitz_aspect_directed_swap rp ep.le hr,Complex.norm_conj,div_eq_mul_inv E R]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mp h
  · exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mp (H rp ep hr s w z)

private theorem mean_gap :
    ∃C:ℝ,0≤C ∧ ∀{R:ℝ},0<R→∀s w z:Bool,
    ‖hurwitzAspectDirectedMean R 0 s w z‖≤C*hurwitzAspectGain R:=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_gain_progression
  have m0:=hurwitz_aspect_mean_mass_nonneg
  refine ⟨hurwitzAspectMeanMass*C,by positivity,?_⟩
  intro R rp s w z
  rw [hurwitz_aspect_directed_mean_zero rp,mul_assoc hurwitzAspectMeanMass]
  exact hurwitz_aspect_mean_limit_bound (mul_nonneg c0 (Real.exp_pos _).le)
    (fun hr=>H rp hr s w z) (hurwitz_aspect_gain_pointwise rp s w z)

private theorem edge_inequality {x y A B C:ℝ} (a0:0≤A) (b0:0≤B) (c0:0≤C) {F G:ℂ}
    (near:‖F-G‖≤A*min (Real.exp (2*x/5)) (Real.exp (2*y/5)))
    (far:‖F‖≤B*min (Real.exp (-2*x/5)) (Real.exp (-2*y/5)))
    (gap:‖G‖≤C*Real.exp (-|y-x|/4)):
    ‖F-(if x≤0 ∧ y≤0 then G else 0)‖≤(A+B+C)*Real.exp (-max |x| |y|/4):=by
  let m:=max |x| |y|
  have m0:0≤ m:=(abs_nonneg x).trans (le_max_left ..)
  have alt:m≤x ∨ m≤y ∨ m≤ -x ∨ m≤ -y:=by
    dsimp only [m]
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h]
      rcases le_total 0 y with k|k
      · exact Or.inr (Or.inl (abs_of_nonneg k).le)
      · exact Or.inr (Or.inr (Or.inr (abs_of_nonpos k).le))
    · rw [max_eq_left h]
      rcases le_total 0 x with k|k
      · exact Or.inl (abs_of_nonneg k).le
      · exact Or.inr (Or.inr (Or.inl (abs_of_nonpos k).le))
  have small (h:m≤ -x ∨ m≤ -y):‖F-G‖≤A*Real.exp (-m/4):=by
    apply near.trans
    apply mul_le_mul_of_nonneg_left _ a0
    rcases h with h|h
    · exact (min_le_left ..).trans (Real.exp_le_exp.mpr (by linarith))
    · exact (min_le_right ..).trans (Real.exp_le_exp.mpr (by linarith))
  have large (h:m≤x ∨ m≤y):‖F‖≤B*Real.exp (-m/4):=by
    apply far.trans
    apply mul_le_mul_of_nonneg_left _ b0
    rcases h with h|h
    · exact (min_le_left ..).trans (Real.exp_le_exp.mpr (by linarith))
    · exact (min_le_right ..).trans (Real.exp_le_exp.mpr (by linarith))
  by_cases neg:x≤0 ∧ y≤0
  · rw [ite_eq_left neg]
    have h:m≤ -x ∨ m≤ -y:=by
      dsimp only [m];rw [abs_of_nonpos neg.1,abs_of_nonpos neg.2]
      rcases le_total (-x) (-y) with h|h
      · exact Or.inr (max_eq_right h).le
      · exact Or.inl (max_eq_left h).le
    exact (small h).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  rw [ite_eq_right neg,sub_zero]
  rcases alt with h|h|h
  · exact (large (Or.inl h)).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact (large (Or.inr h)).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have cost:m≤|y-x|:=by
    rcases h with h|h
    · have yp:0<y:=lt_of_not_ge (fun y0=>neg ⟨by linarith,y0⟩)
      exact le_trans (by linarith:m≤y-x) (le_abs_self _)
    · have xp:0<x:=lt_of_not_ge (fun x0=>neg ⟨x0,by linarith⟩)
      exact le_trans (by linarith:m≤ -(y-x)) (neg_le_abs _)
  have g:‖G‖≤C*Real.exp (-m/4):=gap.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) c0)
  apply (norm_le_norm_sub_add F G).trans
  apply (add_le_add (small h) g).trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem hurwitz_aspect_boundary_decay :
    ∃C:ℝ,0≤C ∧ ∀w z:Bool,∀v:ℝ×ℝ,‖hurwitzAspectBoundaryKernel w z v‖≤
      C*Real.exp (-max |v.1| |v.2|/4):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_mean_loss
  obtain ⟨B,b0,P⟩:=mean_far
  obtain ⟨C,c0,Q⟩:=mean_gap
  refine ⟨A+B+C,by positivity,?_⟩
  intro w z v
  rcases v with ⟨x,y⟩
  let R:=Real.exp (y-x)
  let E:=Real.exp (x+y)
  have rp:0<R:=Real.exp_pos _
  have ep:0<E:=Real.exp_pos _
  have left:E/R=Real.exp (2*x):=by dsimp only [R,E];rw [←Real.exp_sub];congr 1;ring
  have right:E*R=Real.exp (2*y):=by dsimp only [R,E];rw [←Real.exp_add];congr 1;ring
  simp only [hurwitzAspectBoundaryKernel,hurwitzAspectDirectedKernel,Nat.cast_one,Nat.cast_zero,div_one,div_zero]
  apply edge_inequality a0 b0 c0
  · apply (H rp ep.le (w.xor z) w z).trans_eq
    rw [left,right,Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp]
    rw [show 2*x*(1/5)=2*x/5 by ring,show 2*y*(1/5)=2*y/5 by ring]
  · apply (P rp ep (w.xor z) w z).trans_eq
    rw [left,right,Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp]
    rw [show 2*x*(-(1/5))= -2*x/5 by ring,show 2*y*(-(1/5))= -2*y/5 by ring]
  · simpa only [hurwitzAspectGain,R,Real.log_exp] using Q rp (w.xor z) w z

private noncomputable def edge_weight (x:ℝ):ℝ:=Real.exp (-|x|/24)

private theorem edge_weight_integrable:Integrable edge_weight:=by
  have lo:IntegrableOn edge_weight (Iic 0):=by
    apply (integrableOn_exp_mul_Iic (a:=1/24) (by norm_num) 0).congr_fun _ measurableSet_Iic
    intro x (hx:x≤0);dsimp only [edge_weight];rw [abs_of_nonpos hx];congr 1;ring
  have hi:IntegrableOn edge_weight (Ioi 0):=by
    apply (integrableOn_exp_mul_Ioi (a:=-(1/24)) (by norm_num) 0).congr_fun _ measurableSet_Ioi
    intro x (hx:0<x);dsimp only [edge_weight];rw [abs_of_pos hx];congr 1;ring
  simpa only [Iic_union_Ioi,integrableOn_univ] using lo.union hi

private noncomputable def edge_plane (v:ℝ×ℝ):ℝ:=edge_weight v.1*edge_weight v.2

private theorem edge_plane_integrable:Integrable edge_plane:=
  edge_weight_integrable.mul_prod edge_weight_integrable

private theorem edge_plane_nonneg (v:ℝ×ℝ):0≤edge_plane v:=
  mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private theorem edge_factor {a:ℝ} {v:ℝ×ℝ} (h:a≤ max |v.1| |v.2|):
    Real.exp (-max |v.1| |v.2|/4)≤Real.exp (-a/6)*edge_plane v:=by
  dsimp only [edge_plane,edge_weight]
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [h,le_max_left |v.1| |v.2|,le_max_right |v.1| |v.2|]

theorem hurwitz_aspect_boundary_integrable (w z:Bool):Integrable (hurwitzAspectBoundaryKernel w z):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_boundary_decay
  apply (edge_plane_integrable.const_mul C).mono' (hurwitz_aspect_boundary_meas w z).aestronglyMeasurable
  filter_upwards with v
  apply (H w z v).trans
  have b:=edge_factor (v:=v) (a:=0) ((abs_nonneg _).trans (le_max_left ..))
  rw [neg_zero,zero_div,Real.exp_zero,one_mul] at b
  exact mul_le_mul_of_nonneg_left b c0

theorem hurwitz_aspect_boundary_tail :
    ∃C:ℝ,0≤C ∧ ∀{a b t:ℝ},a≤b→a≤ -t→t≤b→∀w z:Bool,
    ‖hurwitzAspectWindow (hurwitzAspectBoundaryKernel w z) a b a b-hurwitzAspectBoundary w z‖≤
      C*Real.exp (-t/6):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_boundary_decay
  let M:=∫v:ℝ×ℝ,edge_plane v
  have m0:0≤M:=integral_nonneg edge_plane_nonneg
  refine ⟨C*M,by positivity,?_⟩
  intro a b t ab at' tb w z
  let D:=hurwitzAspectBoundaryKernel w z
  let S:=Ioc a b ×ˢ Ioc a b
  have sm:MeasurableSet S:=measurableSet_Ioc.prod measurableSet_Ioc
  have di:Integrable D:=hurwitz_aspect_boundary_integrable w z
  have eq:hurwitzAspectWindow D a b a b=∫v in S,D v:=by
    rw [hurwitzAspectWindow]
    simp_rw [intervalIntegral.integral_of_le ab]
    exact (setIntegral_prod D di.integrableOn).symm
  have large (v:ℝ×ℝ) (hv:v∈Sᶜ):t≤ max |v.1| |v.2|:=by
    by_contra! h
    obtain ⟨l,r⟩:=max_lt_iff.mp h
    obtain ⟨x₁,x₂⟩:=abs_lt.mp l
    obtain ⟨y₁,y₂⟩:=abs_lt.mp r
    exact hv ⟨⟨at'.trans_lt x₁,x₂.le.trans tb⟩,⟨at'.trans_lt y₁,y₂.le.trans tb⟩⟩
  let A:=C*Real.exp (-t/6)
  have a0:0≤A:=by dsimp only [A];positivity
  have cap:∀ᵐ v ∂volume.restrict Sᶜ,‖D v‖≤A*edge_plane v:=
    (ae_restrict_mem sm.compl).mono fun v hv=>
      (H w z v).trans ((mul_le_mul_of_nonneg_left (edge_factor (large v hv)) c0).trans_eq (mul_assoc _ _ _).symm)
  change ‖hurwitzAspectWindow D a b a b-(∫v,D v)‖≤_
  rw [eq,←integral_add_compl sm di,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  apply (norm_integral_le_of_norm_le (edge_plane_integrable.const_mul A).integrableOn cap).trans
  rw [MeasureTheory.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral edge_plane_integrable (.of_forall edge_plane_nonneg)) a0).trans_eq
  dsimp only [M,A];ring

private theorem window_zero_on {F:ℝ×ℝ→ℂ} {a b c d:ℝ} (ab:a≤b) (cd:c≤d)
    (h:∀x∈Ioc a b,∀y∈Ioc c d,F (x,y)=0):hurwitzAspectWindow F a b c d=0:=by
  apply norm_le_zero_iff.mp
  simpa only [zero_mul] using hurwitz_aspect_window_norm (F:=F) (A:=0) ab cd
    (fun x hx y hy=>le_of_eq (by rw [h x hx y hy,norm_zero]))

private noncomputable def edge_reference (w z:Bool) (v:ℝ×ℝ):ℂ:=
  if v.1≤0 ∧ v.2≤0 then hurwitzAspectDirectedKernel 0 w z v else 0

private theorem edge_reference_regular (w z:Bool):HurwitzAspectWindowRegular (edge_reference w z):=by
  have h:=hurwitz_aspect_kernel_regular 0 w z
  obtain ⟨C,c0,H⟩:=h.cap
  refine ⟨Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)) h.meas measurable_const,C,c0,?_⟩
  intro v
  dsimp only [edge_reference];split
  · exact H _
  · simpa only [norm_zero] using c0

private theorem reference_cut {a b:ℝ} (a0:a≤0) (b0:0≤b) (w z:Bool):
    hurwitzAspectWindow (edge_reference w z) a b a b=
      hurwitzAspectWindow (hurwitzAspectDirectedKernel 0 w z) a 0 a 0:=by
  let G:=edge_reference w z
  have h:=edge_reference_regular w z
  have l:hurwitzAspectWindow G 0 b a b=0:=by
    apply window_zero_on b0 (a0.trans b0)
    intro x hx y _
    exact ite_eq_right (fun t=>not_le.mpr hx.1 t.1)
  have r:hurwitzAspectWindow G a 0 0 b=0:=by
    apply window_zero_on a0 b0
    intro x _ y hy
    exact ite_eq_right (fun t=>not_le.mpr hy.1 t.2)
  rw [←h.left a 0 b a b,l,add_zero,←h.right a 0 b a 0,r,add_zero]
  rw [hurwitzAspectWindow,hurwitzAspectWindow]
  apply intervalIntegral.integral_congr;intro x hx
  apply intervalIntegral.integral_congr;intro y hy
  rw [uIcc_of_le a0] at hx hy
  exact ite_eq_left ⟨hx.2,hy.2⟩

theorem hurwitz_aspect_directed_window {p:ℕ} (pp:0<p) {b:ℝ} (lo:log p/2≤b) (w z:Bool):
    let L:=log p/2
    hurwitzAspectWindow (hurwitzAspectDirectedKernel p w z) 0 b 0 b=
      hurwitzAspectLogBox 0 L 0 L w z+
      hurwitzAspectWindow (hurwitzAspectBoundaryKernel w z) (-L) (b-L) (-L) (b-L):=by
  intro L
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have l0:0≤L:=div_nonneg (Real.log_nonneg (by exact_mod_cast pp)) (by norm_num)
  let F:=hurwitzAspectDirectedKernel 1 w z
  let G:=hurwitzAspectDirectedKernel 0 w z
  have eq:hurwitzAspectDirectedKernel p w z=fun v=>F (v.1-L,v.2-L):=by
    funext v
    dsimp only [F,hurwitzAspectDirectedKernel]
    rw [Nat.cast_one,div_one,show v.2-L-(v.1-L)=v.2-v.1 by ring,
      show v.1-L+(v.2-L)=v.1+v.2-log p by dsimp only [L];ring,Real.exp_sub (v.1+v.2),Real.exp_log pr]
  have e0:(fun v:ℝ×ℝ=>G (v.1-L,v.2-L))=G:=by
    funext v
    simp only [G,hurwitzAspectDirectedKernel,Nat.cast_zero,div_zero,show v.2-L-(v.1-L)=v.2-v.1 by ring]
  have frame:hurwitzAspectWindow G (-L) 0 (-L) 0=hurwitzAspectLogBox 0 L 0 L w z:=by
    have h:=hurwitz_aspect_window_shift G 0 L 0 L L
    rw [e0,zero_sub,sub_self] at h
    exact h.symm.trans (hurwitz_aspect_window_zero ..)
  have edge:hurwitzAspectWindow F (-L) (b-L) (-L) (b-L)-hurwitzAspectLogBox 0 L 0 L w z=
      hurwitzAspectWindow (hurwitzAspectBoundaryKernel w z) (-L) (b-L) (-L) (b-L):=by
    rw [←frame,←reference_cut (neg_nonpos.mpr l0) (sub_nonneg.mpr lo)]
    exact (hurwitz_aspect_kernel_regular 1 w z).sub (edge_reference_regular w z) ..
  rw [eq,hurwitz_aspect_window_shift,zero_sub]
  exact sub_eq_iff_eq_add'.mp edge

theorem hurwitz_aspect_directed_integral :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},4≤p→(p:ℝ)/2≤T→∀w z:Bool,
    ‖hurwitzAspectWindow (hurwitzAspectDirectedKernel p w z) 0 (log T) 0 (log T)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-(hurwitzForwardRealBoundary w z+hurwitzAspectBoundary w z)‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_log_square
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_boundary_tail
  refine ⟨A+B*Real.exp (log 2/6),by positivity,?_⟩
  intro p T p4 lt w z
  have pp:0<p:=by omega
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  let L:=log p/2
  let t:=L-log 2
  have l0:0≤L:=div_nonneg (Real.log_nonneg (by exact_mod_cast pp)) (by norm_num)
  have t0:0≤t:=by
    have h:=Real.log_le_log (by norm_num:0<(2:ℝ)*2)
      (show (2:ℝ)*2≤p by norm_num;exact_mod_cast p4)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    dsimp only [t,L];linarith
  have v:t≤log T-L:=by
    have h:=Real.log_le_log (by positivity) lt
    rw [Real.log_div pr.ne' (by norm_num)] at h
    dsimp only [t,L];linarith
  have le:L≤log T:=by linarith
  have hi:-L≤ -t:=by dsimp only [t];linarith [Real.log_nonneg (by norm_num:1≤(2:ℝ))]
  have e:=J (by linarith:-L≤log T-L) hi v w z
  have d:=H w z l0
  rw [show 2*L=log p by dsimp only [L];ring] at d
  have lp:=Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp)
  have big:Real.exp (-L/4)≤(p:ℝ)^(-(1/14):ℝ):=by
    rw [Real.rpow_def_of_pos pr,Real.exp_le_exp];dsimp only [L];linarith
  have endcap:Real.exp (-t/6)≤Real.exp (log 2/6)*(p:ℝ)^(-(1/14):ℝ):=by
    rw [Real.rpow_def_of_pos pr,←Real.exp_add,Real.exp_le_exp];dsimp only [t,L];linarith
  rw [hurwitz_aspect_directed_window pp le]
  have eq:∀a b c d e:ℂ,a+b-c-(d+e)=(a-c-d)+(b-e):=fun _ _ _ _ _=>by ring
  rw [eq]
  apply (norm_add_le ..).trans
  apply (add_le_add (d.trans (mul_le_mul_of_nonneg_left big a0))
    (e.trans (mul_le_mul_of_nonneg_left endcap b0))).trans_eq
  ring

noncomputable def hurwitzAspectDirectedConstant (w z:Bool):ℂ:=
  hurwitzAspectConstant w z+hurwitzAspectBoundary w z

theorem hurwitz_aspect_directed_asymptotic :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},4≤p→(p:ℝ)/2≤T→T≤p→∀w z:Bool,
    ‖(∑k∈Finset.Ioc 0 T,∑l∈Finset.Ioc 0 T,hurwitzAspectDirectedPair p k l w z)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_correction
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_directed_integral
  refine ⟨A+B,by positivity,?_⟩
  intro p T p4 lt ut w z
  let U:=hurwitzAspectDirectedDifference p 0 T 0 T w z-hurwitzAspectCorrection w z
  let V:=hurwitzAspectWindow (hurwitzAspectDirectedKernel p w z) 0 (log T) 0 (log T)-
    (log p:ℂ)*hurwitzTrueForwardSlope w z-(hurwitzForwardRealBoundary w z+hurwitzAspectBoundary w z)
  have eq:hurwitzAspectDirectedBox p 0 T 0 T w z-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z=U+V:=by
    simp only [U,V,hurwitzAspectDirectedConstant,hurwitzAspectDirectedDifference,Nat.cast_zero,
      Real.log_zero,hurwitzAspectCorrection];ring
  change ‖hurwitzAspectDirectedBox p 0 T 0 T w z-_-_‖≤_
  rw [eq,add_mul]
  exact (norm_add_le U V).trans (add_le_add (H p4 lt ut w z) (J p4 lt w z))

end YoungWu

end

section

open Real Finset
namespace YoungWu

private theorem stair_power {p T:ℕ} (pp:0<p) (tp:0<T) (ut:T≤p):
    (p:ℝ)^(-(1/8):ℝ)*(1+log T)^4≤80^4*(p:ℝ)^(-(1/14):ℝ):=by
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have tr:=Nat.cast_pos (α:=ℝ).mpr tp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have t0:=Real.log_nonneg (show 1≤(T:ℝ) by exact_mod_cast tp)
  have h:=Real.log_le_rpow_div pr.le (by norm_num:0<(3/224:ℝ))
  have m:=Real.log_le_log tr (Nat.cast_le.mpr ut)
  have ge:=Real.one_le_rpow p1 (by norm_num:0≤(3/224:ℝ))
  have b:1+log T≤80*(p:ℝ)^(3/224:ℝ):=by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 4) (by positivity)).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast pr.le,mul_left_comm,←Real.rpow_add pr]
  norm_num

theorem hurwitz_aspect_stair_asymptotic :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},4≤p→(p:ℝ)/2≤T→T≤p→∀w z:Bool,
    ‖(∑k∈Ioc 0 T,∑l∈Ioc 0 T,hurwitzAspectStairPair p k l w z)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_directed_asymptotic
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_stair_pair_total
  refine ⟨B*80^4+A,by positivity,?_⟩
  intro p T p4 lt ut w z
  have pp:0<p:=by omega
  have tp:0<T:=(Nat.cast_pos (α:=ℝ)).mp ((by positivity:0<(p:ℝ)/2).trans_le lt)
  let X:=∑k∈Ioc 0 T,∑l∈Ioc 0 T,hurwitzAspectStairPair p k l w z
  let Y:=∑k∈Ioc 0 T,∑l∈Ioc 0 T,hurwitzAspectDirectedPair p k l w z
  have e:‖X-Y‖≤B*80^4*(p:ℝ)^(-(1/14):ℝ):=by
    dsimp only [X,Y]
    simp_rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun _ _=>norm_sum_le ..)).trans
    apply (J (by omega:2≤p) ut w z).trans
    rw [mul_assoc B,mul_assoc B]
    exact mul_le_mul_of_nonneg_left (stair_power pp tp ut) b0
  have id:∀a b:ℂ,X-a-b=(X-Y)+(Y-a-b):=fun a b=>by ring
  change ‖X-_-_‖≤_
  rw [id,add_mul]
  exact (norm_add_le ..).trans (add_le_add e (H p4 lt ut w z))

theorem hurwitz_aspect_stair_predecessor :
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},4≤p→∀w z:Bool,
    ‖(∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairPair p k l w z)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_stair_asymptotic
  refine ⟨C,c0,?_⟩
  intro p p4 w z
  apply H p4 _ (Nat.sub_le ..)
  rw [Nat.cast_sub (by omega:1≤p),Nat.cast_one]
  linarith only [show (4:ℝ)≤p by exact_mod_cast p4]

theorem hurwitz_aspect_stair_conductor :
    ∃C:ℝ,0<C ∧ ∀{p:ℕ},3≤p→∀w z:Bool,
    ‖(∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairPair p k l w z)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z‖≤
      C*(p:ℝ)^(-(1/14):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_stair_predecessor
  let R:=fun (p:ℕ) (w z:Bool)=>
    ‖(∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairPair p k l w z)-
      (log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z‖
  let s:=((3:ℕ):ℝ)^(-(1/14):ℝ)
  have sp:0<s:=by dsimp only [s];positivity
  let B:=∑w:Bool,∑z:Bool,R 3 w z
  have b0:0≤B:=sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>norm_nonneg _))
  refine ⟨A+1+B/s,by positivity,?_⟩
  intro p h w z
  rcases eq_or_lt_of_le h with e|t
  · subst p
    change R 3 w z≤(A+1+B/s)*s
    have l:R 3 w z≤B:=le_trans
      (single_le_sum (f:=fun i:Bool=>R 3 w i) (fun _ _=>norm_nonneg _) (mem_univ z))
      (single_le_sum (f:=fun i:Bool=>∑j:Bool,R 3 i j)
        (fun _ _=>sum_nonneg (fun _ _=>norm_nonneg _)) (mem_univ w))
    rw [add_mul,div_mul_cancel₀ _ sp.ne']
    exact l.trans (le_add_of_nonneg_left (by positivity))
  · apply (H t w z).trans
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right (by positivity))) (by positivity)

end YoungWu

end
end

-- ModularMass
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu

set_option maxHeartbeats 950000 in
def hurwitzModularDepth (p:ℕ):ℕ:=Nat.log 2 (p^2)+1

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_split {p T:ℕ} (tp:T≤p^2) (F:ℕ→ℕ→ℂ)
    (add:∀a b c:ℕ,a≤b→b≤c→F a b+F b c=F a c)
    {D:ℝ} (d0:0≤D) (bd:∀a b:ℕ,a<b→b≤T→b≤2*(a+1)→‖F a b‖≤D):
    ‖F 0 T‖≤(hurwitzModularDepth p:ℝ)*D:=by
  let A (n:ℕ):=min T (2^n-1)
  have zero (a:ℕ):F a a=0:=by
    have w:=add a a a le_rfl le_rfl
    exact add_left_cancel (w.trans (add_zero _).symm)
  have step (n:ℕ):A n≤A (n+1) ∧ A (n+1)≤T ∧ A (n+1)≤2*(A n+1):=by
    dsimp only [A];rw [pow_succ];omega
  have go (n:ℕ):‖F 0 (A n)‖≤(n:ℝ)*D:=by
    induction n with
    | zero=>simp [A,zero]
    | succ n ih =>
      obtain ⟨a,b,c⟩:=step n
      rw [←add 0 (A n) _ (Nat.zero_le _) a,Nat.cast_succ,add_mul,one_mul]
      apply (norm_add_le ..).trans
      apply add_le_add ih
      rcases a.eq_or_lt with e|u
      · rw [e,zero,norm_zero];exact d0
      · exact bd _ _ u b c
  have cap:p^2<2^hurwitzModularDepth p:=Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have fin:A (hurwitzModularDepth p)=T:=min_eq_left (by omega)
  simpa only [fin] using go (hurwitzModularDepth p)

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_depth {η:ℝ} (ep:0<η):
    ∃E:ℝ,0≤E ∧ ∀{p:ℕ},0<p→(hurwitzModularDepth p:ℝ)≤E*(p:ℝ)^η:=by
  obtain ⟨D,d0,h⟩:=hurwitz_modular_log_budget ep
  have l:0<log 2:=log_pos (by norm_num)
  refine ⟨(1+2/log 2)*D,by positivity,?_⟩
  intro p pp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have pow:(2:ℝ)^(Nat.log 2 (p^2))≤(p:ℝ)^2:=by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 2 pp.ne')
  have a:=log_le_log (by positivity) pow
  rw [log_pow,log_pow,Nat.cast_ofNat] at a
  have b:((Nat.log 2 (p^2)):ℝ)≤2*log (p:ℝ)/log 2:=(le_div_iff₀ l).mpr a
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h pp).1 (show 0≤1+2/log 2 by positivity))
  unfold hurwitzModularDepth
  push_cast
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b,log_nonneg p1,inv_pos.mpr l]

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_split_four {p K H:ℕ} (kp:K≤p^2) (hp:H≤p^2) (f:ℕ→ℕ→ℕ→ℕ→ℂ)
    {D:ℝ} (d0:0≤D)
    (bd:∀a b A B x X y Y:ℕ,a<b→b≤K→b≤2*(a+1)→A<B→B≤K→B≤2*(A+1)→
      x<X→X≤H→X≤2*(x+1)→y<Y→Y≤H→Y≤2*(y+1)→
      ‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,f k l h j‖≤D):
    ‖∑k∈Ioc 0 K,∑l∈Ioc 0 K,∑h∈Ioc 0 H,∑j∈Ioc 0 H,f k l h j‖≤
      (hurwitzModularDepth p:ℝ)^4*D:=by
  let R (a b A B x X y Y:ℕ):=∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,f k l h j
  let N:ℝ:=hurwitzModularDepth p
  have n0:0≤N:=Nat.cast_nonneg _
  rw [show (hurwitzModularDepth p:ℝ)^4*D=N*(N*(N*(N*D))) by dsimp only [N];ring]
  refine hurwitz_modular_split kp (fun a b=>R a b 0 K 0 H 0 H) ?_ (by positivity) ?_
  · intro a b c ab bc;exact sum_Ioc_consecutive _ ab bc
  intro a b ab bk da
  refine hurwitz_modular_split kp (fun A B=>R a b A B 0 H 0 H) ?_ (by positivity) ?_
  · intro i j t ij jt
    dsimp only [R];rw [←sum_add_distrib]
    apply sum_congr rfl;intro k _;exact sum_Ioc_consecutive _ ij jt
  intro A B AB BK dA
  refine hurwitz_modular_split hp (fun x X=>R a b A B x X 0 H) ?_ (by positivity) ?_
  · intro i j t ij jt
    dsimp only [R];simp_rw [←sum_add_distrib]
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _
    exact sum_Ioc_consecutive _ ij jt
  intro x X xX XH dx
  refine hurwitz_modular_split hp (R a b A B x X) ?_ d0 ?_
  · intro i j t ij jt
    dsimp only [R];simp_rw [←sum_add_distrib]
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;apply sum_congr rfl;intro h _
    exact sum_Ioc_consecutive _ ij jt
  intro y Y yY YH dy
  exact bd a b A B x X y Y ab bk da AB BK dA xX XH dx yY YH dy

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularValue (p:ℕ) (s w z:Bool) (k l h j:ℕ):ℂ:=
  hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    (hurwitzModularAtom p s k l h j:ℂ)

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_weighted {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {K H:ℕ},K<p→H≤p^2→∀s w z:Bool,
      ‖∑k∈Ioc 0 K,∑l∈Ioc 0 K,∑h∈Ioc 0 H,∑j∈Ioc 0 H,hurwitzModularValue p s w z k l h j‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  let η:=min (ε/8) (1/4)
  have et:0<η:=by dsimp only [η];positivity
  have es:η<1/2:=lt_of_le_of_lt (min_le_right ..) (by norm_num)
  let α:=ε-6*η
  have ap:0<α:=by dsimp only [α];linarith only [ep,show η≤ε/8 from min_le_left ..]
  obtain ⟨D,d0,depth⟩:=hurwitz_modular_depth et
  obtain ⟨E,e0,pref⟩:=hurwitz_modular_prefix ap
  obtain ⟨W,w0,weight⟩:=hurwitz_modular_weighted_axes et es
  refine ⟨D^4*(W*E),by positivity,?_⟩
  intro p _ K H kb hb s w z
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have kp:K≤p^2:=kb.le.trans (by rw [sq];exact Nat.le_mul_of_pos_right _ pp)
  let F:=E*(p:ℝ)^(-(1/14)+α:ℝ)
  have f0:0≤F:=by dsimp only [F];positivity
  have box (a b A B x X y Y:ℕ) (ab:a<b) (bk:b≤K) (da:b≤2*(a+1))
      (AB:A<B) (BK:B≤K) (dA:B≤2*(A+1)) (xX:x<X) (XH:X≤H) (dx:X≤2*(x+1))
      (yY:y<Y) (YH:Y≤H) (dy:Y≤2*(y+1)):
      ‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzModularValue p s w z k l h j‖≤
        W*F*(p:ℝ)^(2*η):=by
    refine weight pp ab da xX dx AB dA yY dy (fun k l h j=>(hurwitzModularAtom p s k l h j:ℂ))
      f0 ?_ w z
    let U:ℝ:=(X:ℝ)*b
    let V:ℝ:=(Y:ℝ)*B
    let R:=hurwitzModularRadius p U*hurwitzModularRadius p V
    intro i hi m hm r hr t ht
    obtain ⟨ai,ib⟩:=mem_Ioc.mp hi
    obtain ⟨Am,mB⟩:=mem_Ioc.mp hm
    obtain ⟨xr,rX⟩:=mem_Ioc.mp hr
    obtain ⟨yt,tY⟩:=mem_Ioc.mp ht
    have id:(∑k∈Ioc a i,∑l∈Ioc A m,∑h∈Ioc x r,∑j∈Ioc y t,(hurwitzModularAtom p s k l h j:ℂ))=
        (hurwitzModularSum p s a i A m x r y t (p^3):ℂ):=by
      simp only [←Complex.ofReal_sum]
      unfold hurwitzModularSum
      apply congrArg Complex.ofReal
      apply sum_congr rfl;intro k hk
      apply sum_congr rfl;intro l hl
      exact hurwitz_modular_atom_prefix (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1)
        (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1) p s x r y t
    rw [id,Complex.norm_real,Real.norm_eq_abs]
    have u0:0≤U:=by dsimp only [U];positivity
    have v0:0≤V:=by dsimp only [V];positivity
    obtain ⟨u1,ub⟩:=hurwitz_modular_radius (U:=U) pr
    obtain ⟨v1,vb⟩:=hurwitz_modular_radius (U:=V) pr
    have r1:1≤R:=one_le_mul_of_one_le_of_one_le u1 v1
    have ru:U≤R*p:=ub.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans u1) v1) pr.le)
    have rv:V≤R*p:=vb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans v1) u1) pr.le)
    have ur:(r:ℝ)*i≤U:=by dsimp only [U];gcongr
    have vt:(t:ℝ)*m≤V:=by dsimp only [V];gcongr
    have area:(r:ℝ)*i*((t:ℝ)*m) ≤ sqrt (U*V)^2:=by
      rw [sq_sqrt (mul_nonneg u0 v0)]
      exact mul_le_mul ur vt (by positivity) u0
    apply (pref p s a i A m x r y t (ib.trans_lt (bk.trans_lt kb)) (mB.trans_lt (BK.trans_lt kb))
      (ib.trans da) (mB.trans dA) (rX.trans dx) (tY.trans dy) xr.le yt.le
      (rX.trans (XH.trans hb)) (tY.trans (YH.trans hb)) r1 (sqrt_nonneg _) area (ur.trans ru) (vt.trans rv)).trans_eq
    dsimp only [F];ring
  apply (hurwitz_modular_split_four kp hb (hurwitzModularValue p s w z) (by positivity) box).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (depth pp) 4)
    (show 0≤W*F*(p:ℝ)^(2*η) by positivity)).trans_eq
  dsimp only [F]
  rw [mul_pow,←rpow_mul_natCast pr.le,
    show (-(1/14)+ε:ℝ)=η*(↑(4:ℕ):ℝ)+(-(1/14)+α)+2*η by dsimp only [α];push_cast;ring,
    rpow_add pr _ (2*η),rpow_add pr (η*(↑(4:ℕ):ℝ))]
  ring

end YoungWu

open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

set_option maxHeartbeats 600000 in
def hurwitzModularFrame (p:ℕ):Finset (ℕ×ℕ):=
  ((Ioc 0 (p^2))×ˢ(Ioc 0 (p-1))).filter (fun v=>v.2<v.1 ∧ v.1.Coprime v.2)

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_frame_mem {p h k:ℕ}:
    (h,k)∈hurwitzModularFrame p ↔ 0<k ∧ k<p ∧ k<h ∧ h≤p^2 ∧ h.Coprime k:=by
  simp only [hurwitzModularFrame,mem_filter,mem_product,mem_Ioc];omega

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_forward_frame (p:ℕ):
    hurwitzForwardRays p=(hurwitzModularFrame p).filter (fun v=>v.1*v.2≤p^2 ∧ ¬p∣v.1):=by
  ext ⟨h,k⟩
  simp only [hurwitzForwardRays,hurwitzUnitRays,mem_filter,hurwitz_second_rays_iff,
    hurwitz_modular_frame_mem,ne_eq,ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨hp,kp,c,t⟩,nh,nk⟩,kh⟩
    have small:k<p:=by
      by_contra! e
      have h1:p<h:=e.trans_lt kh
      have w:p^2<h*k:=by
        rw [sq];exact (Nat.mul_le_mul_left p e).trans_lt (Nat.mul_lt_mul_of_pos_right h1 kp)
      omega
    exact ⟨⟨kp,small,kh,(Nat.le_mul_of_pos_right _ kp).trans t,c⟩,t,nh⟩
  · rintro ⟨⟨kp,small,kh,_,c⟩,t,nh⟩
    exact ⟨⟨⟨kp.trans kh,kp,c,t⟩,nh,Nat.not_dvd_of_pos_of_lt kp small⟩,kh⟩

set_option maxHeartbeats 600000 in
private theorem harmonic_box {p:ℕ} (_pp:0<p) {S:Finset (ℕ×ℕ)}
    (mem:∀v∈S,0<v.1 ∧ v.1≤p^2 ∧ 0<v.2 ∧ v.2≤p^2):
    ∑v∈S,((v.1:ℝ)*v.2)⁻¹≤(2*(1+log (p:ℝ)))^2:=by
  let I:=Icc 1 (p^2)
  have sub:S⊆I×ˢI:=by
    intro v hv;obtain ⟨a,b,c,d⟩:=mem v hv
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩⟩
  have h:(∑n∈I,(n:ℝ)⁻¹)=(harmonic (p^2):ℝ):=by rw [harmonic_eq_sum_Icc];push_cast;rfl
  calc
    _ ≤ ∑v∈I×ˢI,((v.1:ℝ)*v.2)⁻¹:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
    _ = (harmonic (p^2):ℝ)^2:=by rw [←h,pow_two,sum_mul_sum];simp only [sum_product,mul_inv_rev,mul_comm]
    _ ≤ _ :=by
      apply pow_le_pow_left₀ (by rw [←h];exact sum_nonneg (fun _ _=>by positivity))
      apply (harmonic_le_one_add_log _).trans
      rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
      linarith

set_option maxHeartbeats 600000 in
private theorem core {p q:ℝ} (p1:1≤p) (q1:1≤q):
    hurwitzSieveRadialEnvelope 3 p q≤(1+log p)*sqrt p*q⁻¹ ∧
    (p^2≤q→hurwitzSieveRadialEnvelope 3 p q≤(1+log p)*sqrt p*q⁻¹/p^2):=by
  have pp:=zero_lt_one.trans_le p1
  have qp:=zero_lt_one.trans_le q1
  have lp:=log_nonneg p1
  have cmp:1+max 0 (log (p/q))≤1+log p:= add_le_add le_rfl (max_le lp (log_le_log (div_pos pp qp) (div_le_self pp.le q1)))
  have ident:sqrt (p/q)/sqrt q=sqrt p*q⁻¹:=by
    rw [sqrt_div pp.le,div_div,show sqrt q*sqrt q=q from mul_self_sqrt qp.le]
    ring
  have cube:(p/q)^(3:ℝ)=(p/q)^3:=by exact_mod_cast rpow_natCast (p/q) 3
  have easy:p/q≤1→p/q ≤ sqrt (p/q):=by
    intro h
    exact (le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [div_pos pp qp])
  have ppq:0<p/q:=div_pos pp qp
  have lim:min 1 ((p/q)^(3:ℝ)) ≤ sqrt (p/q):=by
    rcases le_total (p/q) 1 with lt|ge
    · rw [cube]
      apply (min_le_right ..).trans
      rw [pow_succ]
      exact (mul_le_of_le_one_left ppq.le (pow_le_one₀ ppq.le lt)).trans (easy lt)
    · exact (min_le_left ..).trans (one_le_sqrt.mpr ge)
  have d:=div_le_div_of_nonneg_right cmp (sqrt_nonneg q)
  have dn:0≤1+max 0 (log (p/q)):=by linarith [le_max_left (0:ℝ) (log (p/q))]
  have e0:0 ≤ min 1 ((p/q)^(3:ℝ)):=le_min zero_le_one (by positivity)
  constructor
  · apply (mul_le_mul d lim e0 (by positivity)).trans_eq
    rw [show (1+log p)/sqrt q*sqrt (p/q)=(1+log p)*(sqrt (p/q)/sqrt q) by ring,ident]
    ring
  intro big
  have sub:p/q≤1/p:=(div_le_div_iff₀ qp pp).mpr (by rw [one_mul,←sq];exact big)
  have le:p/q≤1:=sub.trans ((one_div_le_one_div_of_le zero_lt_one p1).trans_eq (div_one (1:ℝ)))
  have extra:min 1 ((p/q)^(3:ℝ)) ≤ sqrt (p/q)/p^2:=by
    rw [cube]
    apply (min_le_right ..).trans
    rw [pow_succ',show sqrt (p/q)/p^2=sqrt (p/q)*(1/p)^2 by ring]
    exact mul_le_mul (easy le) (pow_le_pow_left₀ ppq.le sub 2) (by positivity) (by positivity)
  apply (mul_le_mul d extra e0 (by positivity)).trans_eq
  rw [show (1+log p)/sqrt q*(sqrt (p/q)/p^2)=(1+log p)*(sqrt (p/q)/sqrt q)/p^2 by ring,ident]
  ring

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_envelope :
    ∃C:ℝ,0≤C ∧ ∀{p h k:ℕ},0<p → 0<h → 0<k → ∀w:Bool,
      ‖hurwitzMellinSignedRayWeight p ((h,k),w)‖≤C*(1+log (p:ℝ))*sqrt p*((h:ℝ)*k)⁻¹ ∧
      (p^2≤h*k → ‖hurwitzMellinSignedRayWeight p ((h,k),w)‖≤
        C*(1+log (p:ℝ))*sqrt p*((h:ℝ)*k)⁻¹/(p:ℝ)^2):=by
  obtain ⟨C,c0,bd⟩:=hurwitz_mellin_signed_envelope_variation (A:=3) (by norm_num)
  refine ⟨C,c0,?_⟩
  intro p h k pp hp kp w
  have a:=bd (k:=k) pp kp le_rfl hp le_rfl (by omega) w
  have b:‖hurwitzMellinSignedRayWeight p ((h,k),w)‖≤
      C*hurwitzSieveRadialEnvelope 3 p ((h:ℝ)*k):=by
    apply le_trans _ a
    exact le_add_of_nonneg_right (sum_nonneg fun _ _=>norm_nonneg _)
  obtain ⟨u,v⟩:=core (p:=(p:ℝ)) (q:=(h:ℝ)*k) (by exact_mod_cast pp)
    (by exact_mod_cast Nat.mul_pos hp kp)
  exact ⟨b.trans ((mul_le_mul_of_nonneg_left u c0).trans_eq (by ring)),fun e=>
    b.trans ((mul_le_mul_of_nonneg_left (v (by exact_mod_cast e)) c0).trans_eq (by ring))⟩

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_frame_box {p:ℕ} {v:ℕ×ℕ} (hv:v∈hurwitzModularFrame p):
    0<v.1 ∧ v.1≤p^2 ∧ 0<v.2 ∧ v.2≤p^2:=by
  obtain ⟨a,b,c,d,_⟩:=hurwitz_modular_frame_mem.mp hv
  exact ⟨a.trans c,d,a,c.le.trans d⟩

set_option maxHeartbeats 600000 in
private theorem axis_harmonic {p:ℕ} (pp:0<p) {S:Finset (ℕ×ℕ)}
    (mem:S⊆hurwitzModularFrame p) (bad:∀v∈S,p∣v.1):
    ∑v∈S,((v.1:ℝ)*v.2)⁻¹≤(2*(1+log (p:ℝ)))^2/p:=by
  let f (v:ℕ×ℕ):ℕ×ℕ:=(v.1/p,v.2)
  have recov (v:ℕ×ℕ) (hv:v∈S):(f v).1*p=v.1:=Nat.div_mul_cancel (bad v hv)
  have inj:Set.InjOn f S:=by
    intro v hv w hw eq
    have snd:(f v).2=(f w).2:=congrArg Prod.snd eq
    refine Prod.ext ?_ snd
    exact (recov v hv).symm.trans ((congrArg (fun x:ℕ×ℕ=>x.1*p) eq).trans (recov w hw))
  have small:∀v∈S.image f,0<v.1 ∧ v.1≤p^2 ∧ 0<v.2 ∧ v.2≤p^2:=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    obtain ⟨a,b,c,d⟩:=hurwitz_modular_frame_box (mem hv)
    exact ⟨Nat.div_pos (Nat.le_of_dvd a (bad v hv)) pp,(Nat.div_le_self ..).trans b,c,d⟩
  apply le_trans _ (div_le_div_of_nonneg_right (harmonic_box pp small) (Nat.cast_nonneg _))
  rw [sum_image inj,Finset.sum_div]
  apply sum_le_sum;intro v hv
  have eq:(v.1:ℝ)=((f v).1:ℝ)*p:=by exact_mod_cast (recov v hv).symm
  rw [eq,show (f v).2=v.2 from rfl]
  apply le_of_eq;rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,div_eq_mul_inv];ring

set_option maxHeartbeats 600000 in
noncomputable def hurwitzModularNorm (p:ℕ) (w:Bool) (v:ℕ×ℕ):ℝ:=
  ‖hurwitzMellinSignedRayWeight p (v,w)‖

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_tail_mass {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},0<p→∀w:Bool,
      let D:=C*sqrt p*(p:ℝ)^ε
      (∑v∈hurwitzModularFrame p,hurwitzModularNorm p w v)≤D ∧
      (∑v∈(hurwitzModularFrame p).filter (fun v=>p∣v.1),hurwitzModularNorm p w v)≤D/p ∧
      (∑v∈(hurwitzModularFrame p).filter (fun v=>p^2<v.1*v.2),hurwitzModularNorm p w v)≤D/(p:ℝ)^2:=by
  obtain ⟨A,a0,env⟩:=hurwitz_modular_envelope
  obtain ⟨B,b0,logb⟩:=hurwitz_modular_log_budget (show 0<ε/3 by positivity)
  refine ⟨4*A*B^3,by positivity,?_⟩
  intro p pp w D
  let S:=hurwitzModularFrame p
  let L:=1+log (p:ℝ)
  let U:=A*L*sqrt p
  let b (v:ℕ×ℕ):=((v.1:ℝ)*v.2)⁻¹
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have ln:0≤L:=add_nonneg zero_le_one (log_nonneg (by exact_mod_cast pp))
  have u0:0≤U:=by dsimp only [U];positivity
  have budget:U*(2*L)^2≤D:=by
    calc
      _ = 4*A*sqrt p*L^3:=by dsimp only [U];ring
      _ ≤ 4*A*sqrt p*(B*(p:ℝ)^(ε/3))^3:=by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln (logb pp).1 3) (by positivity)
      _ = D:=by
        rw [mul_pow,←rpow_mul_natCast pr.le,show ε/3*(↑(3:ℕ):ℝ)=ε by push_cast;ring]
        dsimp only [D];ring
  have lim (T:Finset (ℕ×ℕ)) (sub:T⊆S):
      ∑v∈T,hurwitzModularNorm p w v≤U*∑v∈T,b v:=by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    obtain ⟨h,_,k,_⟩:=hurwitz_modular_frame_box (sub hv)
    exact (env pp h k w).1
  refine ⟨(lim S (Subset.rfl)).trans ((mul_le_mul_of_nonneg_left
    (harmonic_box (S:=S) pp (fun _ hv=>hurwitz_modular_frame_box hv)) u0).trans budget),?_,?_⟩
  · let T:=S.filter (fun v=>p∣v.1)
    have ax:=axis_harmonic (S:=T) pp (filter_subset ..) (fun _ h=>(mem_filter.mp h).2)
    apply (lim T (filter_subset ..)).trans
    apply (mul_le_mul_of_nonneg_left ax u0).trans
    rw [←mul_div_assoc];exact div_le_div_of_nonneg_right budget pr.le
  · let T:=S.filter (fun v=>p^2<v.1*v.2)
    have h:∑v∈T,hurwitzModularNorm p w v≤U*(∑v∈T,b v)/(p:ℝ)^2:=by
      rw [mul_sum,Finset.sum_div]
      apply sum_le_sum;intro v hv
      obtain ⟨q,big⟩:=mem_filter.mp hv
      obtain ⟨h,_,k,_⟩:=hurwitz_modular_frame_box q
      exact (env pp h k w).2 big.le
    exact h.trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (harmonic_box (S:=T) pp (fun _ hv=>hurwitz_modular_frame_box (mem_filter.mp hv).1)) u0).trans budget)
      (sq_nonneg _))

end YoungWu

open Real Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YoungWu
open private domain_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_stair_sample {p:ℕ} (pp:0<p) (k:ℕ) (w:Bool) {u:ℝ} (h:u≤(p:ℝ)^2):
    hurwitzAspectStairProfile p k w u=
      (sqrt p:ℂ)*hurwitzMellinAreaWeight p w (⌈u⌉₊*k):=by
  rw [hurwitzAspectStairProfile,ite_eq_left h,mul_comm (k:ℝ)]
  exact (hurwitz_signed_profile_exact p pp ⌈u⌉₊ k w).symm

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_stair_chord {p k l:ℕ} (pp:0<p) (kp:0<k) (lp:0<l) (n:ℤ) (s w z:Bool):
    (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k*
      hurwitzWeightedChord k l ((p:ℤ)*n) s k (p^2) l (p^2)
        (fun h=>hurwitzMellinAreaWeight p w (h*k)) (fun j=>conj (hurwitzMellinAreaWeight p z (j*l)))=
    hurwitzFixedChordFactor k l n*hurwitzAspectStairLayer p k l n s w z:=by
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have lr:0<(l:ℝ):=by exact_mod_cast lp
  let q:ℝ:=(l:ℝ)/p
  have qp:0<q:=div_pos lr pr
  let M:ℝ:=(p:ℝ)*n
  let P:=hurwitzChordPartner k l M s
  let C:=hurwitzCrossPartner (n:ℝ) s
  let E:=hurwitzChordDomain k l M s k ((p:ℝ)^2) l ((p:ℝ)^2)
  let d:ℝ:=(k:ℝ)*l/p
  let D:=hurwitzAspectDirectedDomain d n s
  let G (h:ℝ):=hurwitzMellinAreaWeight p w (⌈h⌉₊*k)*conj (hurwitzMellinAreaWeight p z (⌈P h⌉₊*l))
  let F (a:ℝ):=hurwitzAspectStairProfile p k w ((p:ℝ)*a/l)*
    conj (hurwitzAspectStairProfile p l z ((p:ℝ)*C a/k))
  have rel (h:ℝ):(p:ℝ)*C (q*h)/k=P h:=by
    cases s <;> simp only [P,C,hurwitzChordPartner,hurwitzCrossPartner,M,q,Bool.false_eq_true,ite_false,ite_true] <;>
      field_simp
  have coord (h:ℝ):(p:ℝ)*(q*h)/l=h:=by dsimp only [q];field_simp
  have dom (h:ℝ):q*h∈D ↔ (k:ℝ)<h ∧ (l:ℝ)<P h:=by
    have a:d<q*h ↔ (k:ℝ)<h:=by
      rw [show d=q*(k:ℝ) by dsimp only [d,q];ring,mul_lt_mul_iff_right₀ qp]
    have b:d<C (q*h) ↔ (l:ℝ)<P h:=by
      rw [←rel,lt_div_iff₀ kr,show (l:ℝ)*k=(p:ℝ)*d by dsimp only [d];field_simp,mul_lt_mul_iff_right₀ pr]
    have dp:0<d:=by dsimp only [d];positivity
    change ((0<q*h ∧ 0<C (q*h)) ∧ d<q*h ∧ d<C (q*h)) ↔ _
    exact ⟨fun t=>⟨a.mp t.2.1,b.mp t.2.2⟩,fun t=>⟨⟨dp.trans (a.mpr t.1),dp.trans (b.mpr t.2)⟩,
      a.mpr t.1,b.mpr t.2⟩⟩
  have ind (h:ℝ):D.indicator F (q*h)=(p:ℂ)*E.indicator G h:=by
    by_cases mem:h∈E
    · have h1:(k:ℝ)<h:=mem.1.1
      have h2:h≤(p:ℝ)^2:=mem.1.2
      have h3:(l:ℝ)<P h:=mem.2.1
      have h4:P h≤(p:ℝ)^2:=mem.2.2
      rw [Set.indicator_of_mem ((dom h).mpr ⟨h1,h3⟩),Set.indicator_of_mem mem]
      dsimp only [F,G]
      rw [coord,rel,hurwitz_modular_stair_sample pp k w h2,hurwitz_modular_stair_sample pp l z h4,
        map_mul,Complex.conj_ofReal]
      have sq:(sqrt p:ℂ)*(sqrt p:ℂ)=(p:ℂ):=by
        rw [←Complex.ofReal_mul,mul_self_sqrt pr.le,Complex.ofReal_natCast]
      linear_combination (hurwitzMellinAreaWeight p w (⌈h⌉₊*k)*conj (hurwitzMellinAreaWeight p z (⌈P h⌉₊*l)))*sq
    rw [Set.indicator_of_notMem mem,mul_zero]
    by_cases m:q*h∈D
    · rw [Set.indicator_of_mem m]
      obtain ⟨h1,h3⟩:=(dom h).mp m
      dsimp only [F]
      rw [coord,rel]
      by_cases h2:h≤(p:ℝ)^2
      · have h4:¬P h≤(p:ℝ)^2:=fun e=>mem ⟨⟨h1,h2⟩,h3,e⟩
        simp only [hurwitzAspectStairProfile,ite_eq_right h4,map_zero,mul_zero]
      · simp only [hurwitzAspectStairProfile,ite_eq_right h2,zero_mul]
    exact Set.indicator_of_notMem m _
  have eq:(∫a in D,F a)=(l:ℂ)*∫h in E,G h:=by
    have dm:MeasurableSet D:=hurwitz_aspect_directed_meas ..
    have em:MeasurableSet E:=domain_meas ..
    have e:(∫h:ℝ,D.indicator F (q*h))=∫h:ℝ,(p:ℂ)*E.indicator G h:=by
      exact integral_congr_ae (.of_forall ind)
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr qp),Complex.real_smul,Complex.ofReal_inv,
      integral_indicator dm,integral_const_mul,integral_indicator em] at e
    have qz:(q:ℂ)≠0:=Complex.ofReal_ne_zero.mpr qp.ne'
    have e2:=congrArg ((q:ℂ)*·) e
    rw [mul_inv_cancel_left₀ qz] at e2
    rw [e2,←mul_assoc,show (q:ℂ)*(p:ℂ)=(l:ℂ) by
      dsimp only [q];push_cast;exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr pp.ne')]
  rw [hurwitz_weighted_chord_step_integral kp lp,Int.cast_mul,Int.cast_natCast,Nat.cast_pow]
  change _*(∫h in E,G h)=hurwitzFixedChordFactor k l n*(∫a in D,F a)
  rw [eq,hurwitzFixedChordFactor]
  field_simp [show (l:ℂ)≠0 from Nat.cast_ne_zero.mpr lp.ne']

end YoungWu

namespace YoungWu
open private unit_interval from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

set_option maxHeartbeats 550000 in
noncomputable def hurwitzModularMean (p k:ℕ) (w:Bool):ℂ:=
  ((k.totient:ℂ)/k)*∑h∈Ioc k (p^2),hurwitzMellinAreaWeight p w (h*k)

set_option maxHeartbeats 550000 in
private theorem stair_sum {p k:ℕ} (pp:0<p) (kp:k≤p^2) (w:Bool):
    hurwitzAspectStairIntegral p k w=(sqrt p:ℂ)*∑h∈Ioc k (p^2),hurwitzMellinAreaWeight p w (h*k):=by
  let f:=hurwitzAspectStairProfile p k w
  let v (h:ℕ):=(sqrt p:ℂ)*hurwitzMellinAreaWeight p w (h*k)
  have cell {h:ℕ} (cap:h+1≤p^2):
      Set.EqOn f (fun _=>v (h+1)) (Set.Ioc (h:ℝ) ((h+1:ℕ):ℝ)):=by
    intro u hu
    have up:u≤(p:ℝ)^2:=hu.2.trans (by exact_mod_cast cap)
    have ce:⌈u⌉₊=h+1:=le_antisymm (Nat.ceil_le.mpr hu.2) (Nat.lt_ceil.mpr hu.1)
    dsimp only [f,v];rw [hurwitz_modular_stair_sample pp k w up,ce]
  have induct (N:ℕ) (kn:k≤N) (np:N≤p^2):
      IntervalIntegrable f volume (k:ℝ) (N:ℝ) ∧
      (∫h in (k:ℝ)..(N:ℝ),f h)=∑h∈Ioc k N,v h:=by
    induction N,kn using Nat.le_induction with
    | base => simp [Finset.Ioc_eq_empty_of_le le_rfl]
    | succ N h ih =>
      obtain ⟨a,b⟩:=ih (by omega)
      have le:(N:ℝ)≤(↑(N+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ N
      have int:IntervalIntegrable f volume (N:ℝ) ((N+1:ℕ):ℝ):=by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
        exact (integrableOn_const (C:=v (N+1)) (measure_Ioc_lt_top.ne)).congr_fun
          (cell np).symm measurableSet_Ioc
      refine ⟨a.trans int,?_⟩
      rw [←intervalIntegral.integral_add_adjacent_intervals a int,b,sum_Ioc_succ_top h,
          intervalIntegral.integral_of_le le,setIntegral_congr_fun measurableSet_Ioc (cell np)]
      rw [setIntegral_const,Real.volume_real_Ioc_of_le le]
      simp [Nat.cast_add, Nat.cast_one]
  rw [hurwitzAspectStairIntegral,←Nat.cast_pow,←intervalIntegral.integral_of_le (Nat.cast_le.mpr kp),
    (induct (p^2) kp le_rfl).2,mul_sum]

set_option maxHeartbeats 550000 in
theorem hurwitz_modular_stair_independent {p k l:ℕ} (pp:0<p) (kp:k≤p^2) (lp:l≤p^2) (w z:Bool):
    hurwitzAspectStairIndependent p k l w z=
      hurwitzModularMean p k w*conj (hurwitzModularMean p l z)/(p:ℂ) := by
  rw [hurwitzAspectStairIndependent,stair_sum pp kp,stair_sum pp lp]
  unfold hurwitzModularMean
  simp only [map_mul,map_div₀,Complex.conj_ofReal,map_natCast]
  have sq:(sqrt p:ℂ)*(sqrt p:ℂ)=(p:ℂ):=by
    rw [←Complex.ofReal_mul,mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have nz:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr pp.ne'
  rw [div_eq_div_iff (pow_ne_zero 2 nz) nz]
  conv_lhs => rw [show ∀a b c d:ℂ,a*b*((sqrt p:ℂ)*c*((sqrt p:ℂ)*d))*(p:ℂ)=
      a*b*(c*d)*((sqrt p:ℂ)*(sqrt p:ℂ))*(p:ℂ) from fun _ _ _ _=>by ring,sq]
  ring

set_option maxHeartbeats 550000 in
theorem hurwitz_modular_row_mean :
    ∃C:ℝ,0≤C ∧ ∀{p k:ℕ},0<p→0<k→k≤p^2→∀w:Bool,
    ‖(∑h∈hurwitzModularUnits k k (p^2),hurwitzMellinAreaWeight p w (h*k))-hurwitzModularMean p k w‖≤
      ((Nat.log 2 (p^2)+1:ℕ):ℝ)*(2*(k.divisors.card:ℝ))*(C*(1+log (p:ℝ))/k):=by
  obtain ⟨C,c0,bd⟩:=hurwitz_mellin_signed_envelope_variation (A:=0) le_rfl
  refine ⟨C,c0,?_⟩
  intro p k pp kp kt w
  let g (h:ℕ):ℂ:=hurwitzMellinAreaWeight p w (h*k)
  let c (h:ℕ):ℝ:=(if h.Coprime k then 1 else 0)-(k.totient:ℝ)/k
  let f (h:ℕ):ℂ:=g h*(c h:ℂ)
  let D:ℝ:=2*(k.divisors.card:ℝ)*(C*(1+log (p:ℝ))/k)
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have k1:1≤(k:ℝ):=by exact_mod_cast kp
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have row {a b:ℕ} (ka:k≤a) (ab:a≤b) (da:b≤2*a):
      ‖∑h∈Ioc a b,f h‖≤D:=by
    have pref (i:ℕ) (hi:i∈Ioc a b):‖∑h∈Ioc a i,(c h:ℂ)‖≤2*(k.divisors.card:ℝ):=by
      rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
      exact unit_interval k a i kp (mem_Ioc.mp hi).1.le
    apply (hurwitz_window_abel a b g (fun h=>(c h:ℂ)) (by positivity) pref).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (bd (k:=k) pp kp le_rfl (kp.trans_le ka) ab da w).trans
    have e:=hurwitz_sieve_radial_envelope_antitone (A:=0) le_rfl pr (mul_pos kr kr)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ka) kr.le)
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ c0
    apply e.trans
    unfold hurwitzSieveRadialEnvelope
    rw [rpow_zero,min_self,mul_one,sqrt_mul_self kr.le]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (max_le (log_nonneg p1)
      (log_le_log (by positivity) (div_le_self pr.le (one_le_mul_of_one_le_of_one_le k1 k1))))) kr.le
  let A (n:ℕ):=min (p^2) (k*2^n)
  have first:A 0=k:=by simp [A,kt]
  have last:A (Nat.log 2 (p^2)+1)=p^2:=by
    exact min_eq_left ((Nat.lt_pow_succ_log_self (b:=2) (by decide) (p^2)).le.trans
      (Nat.le_mul_of_pos_left _ kp))
  have steps (n:ℕ):k≤A n ∧ A n≤A (n+1) ∧ A (n+1)≤2*A n:=by
    have kn:k≤k*2^n:=Nat.le_mul_of_pos_right _ (by positivity)
    dsimp only [A];rw [pow_succ (2:ℕ) n,←mul_assoc k];omega
  have go (n:ℕ):‖∑h∈Ioc k (A n),f h‖≤(n:ℝ)*D:=by
    induction n with
    | zero=>simp [first,Finset.Ioc_eq_empty_of_le le_rfl]
    | succ n ih =>
      obtain ⟨ka,ab,da⟩:=steps n
      rw [←sum_Ioc_consecutive f ka ab,Nat.cast_succ,add_mul,one_mul]
      exact (norm_add_le ..).trans (add_le_add ih (row ka ab da))
  have eq:(∑h∈hurwitzModularUnits k k (p^2),g h)-hurwitzModularMean p k w=∑h∈Ioc k (p^2),f h:=by
    unfold hurwitzModularUnits hurwitzModularMean
    rw [sum_filter,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro h _
    dsimp only [f,c,g];split_ifs <;> push_cast <;> ring
  have q:=go (Nat.log 2 (p^2)+1)
  rw [last] at q
  change ‖(∑h∈hurwitzModularUnits k k (p^2),g h)-hurwitzModularMean p k w‖≤_
  rw [eq, mul_assoc]
  exact q

end YoungWu

open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu
open private sign_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private cross_ne from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
open private detect detect_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

set_option maxHeartbeats 700000 in
def HurwitzModularHit (p:ℕ) (s:Bool) (u v:ℕ×ℕ):Prop:=
  hurwitzDeterminantForm u.2 v.2 s u.1 v.1≠0 ∧
    (p:ℤ)∣hurwitzDeterminantForm u.2 v.2 s u.1 v.1

set_option maxHeartbeats 700000 in
noncomputable def hurwitzModularMatch (p:ℕ) (s w z:Bool) (u v:ℕ×ℕ):ℂ:=
  if HurwitzModularHit p s u v then
    hurwitzMellinSignedRayWeight p (u,w)*conj (hurwitzMellinSignedRayWeight p (v,z)) else 0

set_option maxHeartbeats 700000 in
noncomputable def hurwitzModularCollision (p:ℕ) (S:Finset (ℕ×ℕ)) (s w z:Bool):ℂ:=
  ∑a∈S×ˢS,hurwitzModularMatch p s w z a.1 a.2

set_option maxHeartbeats 700000 in
noncomputable def hurwitzModularTotal (p:ℕ) (S:Finset (ℕ×ℕ)) (w:Bool):ℂ:=
  ∑u∈S,hurwitzMellinSignedRayWeight p (u,w)

set_option maxHeartbeats 700000 in
noncomputable def hurwitzModularIndependent (p:ℕ) (w:Bool):ℂ:=
  ∑k∈Ioc 0 (p-1),hurwitzModularMean p k w

set_option maxHeartbeats 700000 in
theorem hurwitz_modular_frame_sum (p:ℕ) (f:ℕ×ℕ→ℂ):
    (∑u∈hurwitzModularFrame p,f u)=
      ∑k∈Ioc 0 (p-1),∑h∈hurwitzModularUnits k k (p^2),f (h,k):=by
  rw [hurwitzModularFrame,sum_filter,sum_product,sum_comm]
  apply sum_congr rfl;intro k _
  rw [←sum_filter (p:=fun h=>k<h ∧ h.Coprime k) (f:=fun h=>f (h,k))]
  apply sum_congr _ (fun _ _=>rfl)
  ext h
  simp only [hurwitzModularUnits,mem_filter,mem_Ioc]
  omega

set_option maxHeartbeats 700000 in
private theorem hit_iff {p:ℕ} [Fact p.Prime] (p3:3≤p) {u v:ℕ×ℕ}
    (hu:u∈hurwitzForwardRays p) (hv:v∈hurwitzForwardRays p) (w z:Bool):
    (u≠v ∧ hurwitzSignedRayResidue p (u,w)=hurwitzSignedRayResidue p (v,z)) ↔
      HurwitzModularHit p (w.xor z) u v:=by
  obtain ⟨h,k⟩:=u;obtain ⟨j,l⟩:=v
  rw [hurwitz_modular_forward_frame] at hu hv
  obtain ⟨fu,_,uh⟩:=mem_filter.mp hu;obtain ⟨fv,_,uj⟩:=mem_filter.mp hv
  obtain ⟨kp,_,kh,_,c⟩:=hurwitz_modular_frame_mem.mp fu
  obtain ⟨lp,ll,_,_,d⟩:=hurwitz_modular_frame_mem.mp fv
  have hp:=kp.trans kh
  have un (n:ℕ) (a:¬p∣n):(n:ZMod p)≠0:=fun e=>a ((ZMod.natCast_eq_zero_iff ..).mp e)
  have sign:hurwitzSignedRayResidue p ((h,k),w)=hurwitzSignedRayResidue p ((j,l),z) ↔
      ((h*l:ℕ):ZMod p)=(if w.xor z then -((j*k:ℕ):ZMod p) else ((j*k:ℕ):ZMod p)):=by
    rw [sign_iff p w z (un h uh) (un j uj),Nat.cast_mul,Nat.cast_mul,
      mul_comm (h:ZMod p),mul_comm (j:ZMod p),neg_mul]
  rw [cross_ne hp c d,sign]
  exact detect_congruence (by omega) hp lp uh (Nat.not_dvd_of_pos_of_lt lp ll) _

set_option maxHeartbeats 700000 in
private theorem fiber_hit {p k l:ℕ} (p2:2≤p) (kb:k<p) (lb:l<p) (s w z:Bool):
    (∑h∈hurwitzModularUnits k k (p^2),∑j∈hurwitzModularUnits l l (p^2),
      hurwitzModularMatch p s w z (h,k) (j,l))=
      ∑n∈hurwitzCompactLevels (p^3),∑u∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s k (p^2) l (p^2),
        hurwitzMellinAreaWeight p w (u.1*k)*conj (hurwitzMellinAreaWeight p z (u.2*l)):=by
  let H:=hurwitzModularUnits k k (p^2);let J:=hurwitzModularUnits l l (p^2)
  let F:=hurwitzDeterminantForm k l s
  let W (h j:ℕ):=hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))
  let S:=hurwitzCompactLevels (p^3)
  have row (h:ℕ) (hh:h∈H) (j:ℕ) (hj:j∈J):
      hurwitzModularMatch p s w z (h,k) (j,l)=
        ∑n∈S,if F h j=(p:ℤ)*n then W h j else 0:=by
    have h2:= (mem_Ioc.mp (mem_filter.mp hh).1).2
    have j2:= (mem_Ioc.mp (mem_filter.mp hj).1).2
    have cap:l*h+k*j ≤ p*p^3:=by
      calc
        _ ≤ p*p^2+p*p^2:=add_le_add (Nat.mul_le_mul lb.le h2) (Nat.mul_le_mul kb.le j2)
        _ = 2*p^3:=by ring
        _ ≤ p*p^3:=Nat.mul_le_mul_right _ p2
    have c:|F h j|≤(p:ℤ)*(p^3:ℕ):=by
      apply (abs_add_le ..).trans
      cases s <;> simpa [hurwitzDetSign,abs_mul] using (show (l:ℤ)*h+k*j≤(p:ℤ)*(p^3:ℕ) by exact_mod_cast cap)
    have pt:=congrArg (fun x:ℝ=>(x:ℂ)*W h j) (detect (by omega:0<p) c)
    rw [Complex.ofReal_sum,sum_mul] at pt
    refine Eq.trans ?_ (Eq.trans pt ?_)
    · unfold hurwitzModularMatch
      split
      · next hit =>
          change F h j ≠ 0 ∧ (p:ℤ)∣F h j at hit
          rw [ite_eq_left hit,Complex.ofReal_one,one_mul]
          rfl
      · next nhit =>
          change ¬(F h j ≠ 0 ∧ (p:ℤ)∣F h j) at nhit
          rw [ite_eq_right nhit,Complex.ofReal_zero,zero_mul]
    · apply sum_congr rfl;intro n _
      split <;> simp
  calc
    _ = ∑h∈H,∑j∈J,∑n∈S,if F h j=(p:ℤ)*n then W h j else 0:=
      sum_congr rfl (fun h hh=>sum_congr rfl (row h hh))
    _ = _ :=by
      simp_rw [sum_comm (s:=J) (t:=S)]
      rw [sum_comm]
      apply sum_congr rfl;intro n _
      rw [←sum_product (f:=fun a:ℕ×ℕ=>if F a.1 a.2=(p:ℤ)*n then W a.1 a.2 else 0),←sum_filter]
      rfl

set_option maxHeartbeats 700000 in
private theorem collision_sum {p:ℕ} (p2:2≤p) (s w z:Bool):
    hurwitzModularCollision p (hurwitzModularFrame p) s w z=
      ∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),∑n∈hurwitzCompactLevels (p^3),
        ∑u∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s k (p^2) l (p^2),
          hurwitzMellinAreaWeight p w (u.1*k)*conj (hurwitzMellinAreaWeight p z (u.2*l)):=by
  rw [hurwitzModularCollision,sum_product,hurwitz_modular_frame_sum]
  apply sum_congr rfl;intro k hk
  simp_rw [hurwitz_modular_frame_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro l hl
  exact fiber_hit p2 (by have := mem_Ioc.mp hk;omega) (by have := mem_Ioc.mp hl;omega) s w z

set_option maxHeartbeats 700000 in
theorem hurwitz_modular_stair_transfer {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (w z:Bool),
      ‖(hurwitzModularCollision p (hurwitzModularFrame p) (w.xor z) w z-
          hurwitzModularIndependent p w*conj (hurwitzModularIndependent p z)/(p:ℂ))-
        (∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairPair p k l w z)‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,m⟩:=hurwitz_modular_weighted ep
  refine ⟨C,c0,?_⟩
  intro p _ w z
  have p2:2≤p:=(Fact.out:p.Prime).two_le
  have pp:0<p:=(Fact.out:p.Prime).pos
  have bound (a:ℕ) (ha:a∈Ioc 0 (p-1)):0<a ∧ a≤p^2:=by
    have :=mem_Ioc.mp ha
    exact ⟨this.1,(show a≤p by omega).trans (by rw [sq];exact Nat.le_mul_of_pos_right p pp)⟩
  have bg:hurwitzModularIndependent p w*conj (hurwitzModularIndependent p z)/(p:ℂ)=
      ∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairIndependent p k l w z:=by
    unfold hurwitzModularIndependent
    rw [map_sum,sum_mul,Finset.sum_div]
    apply sum_congr rfl;intro k hk
    rw [mul_sum,Finset.sum_div]
    exact sum_congr rfl (fun l hl=>(hurwitz_modular_stair_independent pp (bound k hk).2 (bound l hl).2 w z).symm)
  rw [bg,collision_sum p2,←sum_sub_distrib,←sum_sub_distrib]
  let F:=hurwitzModularValue p (w.xor z) w z
  have eq (k:ℕ) (hk:k∈Ioc 0 (p-1)) (l:ℕ) (hl:l∈Ioc 0 (p-1)):
      ((∑n∈hurwitzCompactLevels (p^3),∑u∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) (w.xor z) k (p^2) l (p^2),
          hurwitzMellinAreaWeight p w (u.1*k)*conj (hurwitzMellinAreaWeight p z (u.2*l)))-
        hurwitzAspectStairIndependent p k l w z)-hurwitzAspectStairPair p k l w z=
        ∑h∈Ioc 0 (p^2),∑j∈Ioc 0 (p^2),F k l h j:=by
    have kp:=(bound k hk).1
    have lp:=(bound l hl).1
    rw [hurwitzAspectStairPair,sub_sub_sub_cancel_right,←sum_sub_distrib]
    unfold F hurwitzModularValue
    rw [hurwitz_modular_atom_weight p kp lp (w.xor z) (p^2) (p^2)
      (fun h=>hurwitzMellinAreaWeight p w (h*k)) (fun j=>conj (hurwitzMellinAreaWeight p z (j*l)))]
    simp_rw [hurwitz_modular_stair_chord pp kp lp]
  apply le_trans _ (m p (Nat.sub_lt pp (by decide:0<1)) le_rfl (w.xor z) w z)
  apply le_of_eq
  apply congrArg (fun x:ℂ=>‖x‖)
  apply sum_congr rfl;intro k hk
  rw [←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl (eq k hk)

end YoungWu

namespace YoungWu
open scoped ComplexConjugate Classical

set_option maxHeartbeats 750000 in
private theorem physical_split {p:ℕ} [Fact p.Prime] (p3:3≤p) (w z:Bool) (W:HurwitzSignedRay→ℂ):
    let S:=hurwitzForwardRays p
    hurwitzDistinctPhysicalDiscrepancy p (S×ˢS) w z W=
      (∑u∈(S×ˢS).filter (fun u=>HurwitzModularHit p (w.xor z) u.1 u.2),W (u.1,w)*conj (W (u.2,z)))-
      (∑u∈S×ˢS,W (u.1,w)*conj (W (u.2,z)))/(p:ℂ):=by
  intro S
  rw [hurwitzDistinctPhysicalDiscrepancy,sum_filter,Finset.sum_div,←sum_sub_distrib]
  apply sum_congr rfl;intro u hu
  obtain ⟨a,b⟩:=mem_product.mp hu
  rw [if_congr (hit_iff p3 a b w z) rfl rfl]
  split <;> push_cast <;> ring

set_option maxHeartbeats 750000 in
theorem hurwitz_modular_physical :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime],3≤p→∀w z:Bool,
    let S:=hurwitzForwardRays p
    ‖hurwitzTrueForwardMass p w z-
      (hurwitzModularCollision p S (w.xor z) w z-
       hurwitzModularTotal p S w*conj (hurwitzModularTotal p S z)/(p:ℂ))‖≤C*(p:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨D,d0,h⟩:=hurwitz_mellin_signed_pair_replacement (B:=1/4) (by norm_num)
  refine ⟨2*D,by positivity,?_⟩
  intro p _ p3 w z S
  have hp:=(Fact.out:p.Prime)
  have sub:S⊆hurwitzUnitRays p (p^2):=filter_subset ..
  have st:S×ˢS⊆hurwitzRayPairs p (p^2):=product_subset_product sub sub
  let T:=(S×ˢS).filter (fun u=>HurwitzModularHit p (w.xor z) u.1 u.2)
  let A (W:HurwitzSignedRay→ℂ) (R:Finset ((ℕ×ℕ)×(ℕ×ℕ))):=∑u∈R,W (u.1,w)*conj (W (u.2,z))
  let W:=hurwitzSignedRayWeight p (p^2);let V:=hurwitzMellinSignedRayWeight p
  have eq:hurwitzTrueForwardMass p w z=A W T-A W (S×ˢS)/(p:ℂ):=by
    rw [hurwitzTrueForwardMass,dite_eq_left hp];exact physical_split p3 w z W
  have one:hurwitzModularCollision p S (w.xor z) w z=A V T:=by
    dsimp only [A,T,V]
    rw [sum_filter];rfl
  have two:hurwitzModularTotal p S w*conj (hurwitzModularTotal p S z)=A V (S×ˢS):=by
    unfold hurwitzModularTotal
    rw [map_sum,sum_mul_sum]
    dsimp only [A,V];rw [sum_product]
  rw [eq,one,two,sub_sub_sub_comm,←sub_div]
  apply (norm_sub_le ..).trans
  rw [norm_div,Complex.norm_natCast]
  apply (add_le_add (h p T ((filter_subset ..).trans st) w z)
    ((div_le_self (norm_nonneg _) (show (1:ℝ)≤p by exact_mod_cast hp.one_le)).trans
      (h p (S×ˢS) st w z))).trans_eq
  ring

set_option maxHeartbeats 750000 in
private theorem subframe (p:ℕ):hurwitzForwardRays p⊆hurwitzModularFrame p:=by
  rw [hurwitz_modular_forward_frame];exact filter_subset ..

set_option maxHeartbeats 750000 in
private theorem hit_axis {p:ℕ} [Fact p.Prime] {u v:ℕ×ℕ} {s:Bool}
    (a:u∈hurwitzModularFrame p) (b:v∈hurwitzModularFrame p)
    (e:HurwitzModularHit p s u v):
    p∣u.1 ↔ p∣v.1:=by
  obtain ⟨kp,kb,_⟩:=hurwitz_modular_frame_mem.mp a
  obtain ⟨lp,lb,_⟩:=hurwitz_modular_frame_mem.mp b
  have kn:(u.2:ZMod p)≠0:=fun w=>Nat.not_dvd_of_pos_of_lt kp kb ((ZMod.natCast_eq_zero_iff ..).mp w)
  have ln:(v.2:ZMod p)≠0:=fun w=>Nat.not_dvd_of_pos_of_lt lp lb ((ZMod.natCast_eq_zero_iff ..).mp w)
  have g:((hurwitzDeterminantForm u.2 v.2 s u.1 v.1:ℤ):ZMod p)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr e.2
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    cases s <;> simpa [hurwitzDeterminantForm,hurwitzDetSign,h,kn] using g
  · intro h
    cases s <;> simpa [hurwitzDeterminantForm,hurwitzDetSign,h,ln] using g

set_option maxHeartbeats 750000 in
private theorem union_sum {α:Type*} [DecidableEq α] (A B:Finset α) (f:α→ℝ) (nn:∀a,0≤f a):
    ∑a∈A∪B,f a≤(∑a∈A,f a)+(∑a∈B,f a):=by
  exact (le_add_of_nonneg_right (sum_nonneg (s:=A∩B) fun a _=>nn a)).trans_eq (sum_union_inter ..)

set_option maxHeartbeats 750000 in
private theorem pair_factor (p:ℕ) (w z:Bool) (A B:Finset (ℕ×ℕ)):
    (∑a∈A×ˢB,hurwitzModularNorm p w a.1*hurwitzModularNorm p z a.2)=
      (∑u∈A,hurwitzModularNorm p w u)*(∑v∈B,hurwitzModularNorm p z v):=by
  rw [sum_product,sum_mul_sum]

set_option maxHeartbeats 750000 in
private theorem norm_pos (p:ℕ) (w:Bool) (S:Finset (ℕ×ℕ)):
    0≤∑v∈S,hurwitzModularNorm p w v:=sum_nonneg fun _ _=>norm_nonneg _

set_option maxHeartbeats 750000 in
private theorem cut_budgets {p:ℕ} [Fact p.Prime] {D:ℝ} (dp:0≤D)
    (all:∀w:Bool,(∑v∈hurwitzModularFrame p,hurwitzModularNorm p w v)≤D)
    (axis:∀w:Bool,(∑v∈(hurwitzModularFrame p).filter (fun v=>p∣v.1),hurwitzModularNorm p w v)≤D/p)
    (tail:∀w:Bool,(∑v∈(hurwitzModularFrame p).filter (fun v=>p^2<v.1*v.2),hurwitzModularNorm p w v)≤D/(p:ℝ)^2)
    (s w z:Bool):
    let S:=hurwitzModularFrame p
    let T:=hurwitzForwardRays p
    ‖hurwitzModularTotal p T w‖≤D ∧
    ‖hurwitzModularTotal p T w-hurwitzModularTotal p S w‖≤2*D/p ∧
    ‖hurwitzModularCollision p T s w z-hurwitzModularCollision p S s w z‖≤3*D^2/(p:ℝ)^2:=by
  intro S T
  have pp:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have pr:0<(p:ℝ):=zero_lt_one.trans_le pp
  let A:=S.filter (fun v=>p∣v.1)
  let B:=S.filter (fun v=>p^2<v.1*v.2)
  let M:=hurwitzModularNorm p w
  let N:=hurwitzModularNorm p z
  have st:T⊆S:=subframe p
  have diff:S \ T⊆A∪B:=by
    intro v hv
    obtain ⟨a,b⟩:=mem_sdiff.mp hv
    rw [show T=(S.filter (fun u=>u.1*u.2≤p^2 ∧ ¬p∣u.1)) from hurwitz_modular_forward_frame p,mem_filter] at b
    by_cases u:p∣v.1
    · exact mem_union_left _ (mem_filter.mpr ⟨a,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a,lt_of_not_ge (fun t=>b ⟨a,t,u⟩)⟩)
  have mono (a:ℕ×ℕ):0≤M a:=norm_nonneg _
  have sn:0≤D/p:=by positivity
  refine ⟨(norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg st (fun _ _ _=>mono _)).trans (all w)),?_,?_⟩
  · rw [norm_sub_rev,hurwitzModularTotal,hurwitzModularTotal,←sum_sdiff_eq_sub st]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum_of_subset_of_nonneg diff (fun _ _ _=>mono _)).trans
    apply (union_sum A B M mono).trans
    have e:D/(p:ℝ)^2≤D/p:=div_le_div_of_nonneg_left dp pr (by rw [sq];exact le_mul_of_one_le_left pr.le pp)
    exact (add_le_add (axis w) ((tail w).trans e)).trans_eq (by ring)
  let U:=((S×ˢS) \ (T×ˢT)).filter (fun a=>HurwitzModularHit p s a.1 a.2)
  let R:=(B×ˢS)∪(S×ˢB)
  let Y (a:(ℕ×ℕ)×(ℕ×ℕ)):=M a.1*N a.2
  have y0:∀a,0≤Y a:=fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have cover:U⊆R∪(A×ˢA):=by
    rintro ⟨u,v⟩ huv
    obtain ⟨mem,e⟩:=mem_filter.mp huv
    obtain ⟨pos,bad⟩:=mem_sdiff.mp mem
    obtain ⟨a,b⟩:=mem_product.mp pos
    by_cases m:u∈B
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨m,b⟩))
    by_cases n:v∈B
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨a,n⟩))
    have same:p∣u.1 ↔ p∣v.1:=hit_axis a b e
    have au:p∣u.1:=by
      by_contra nu
      have tu:u∈T:=by
        by_contra nt
        exact nu (mem_filter.mp ((mem_union.mp (diff (mem_sdiff.mpr ⟨a,nt⟩))).resolve_right m)).2
      have tv:v∈T:=by
        by_contra nt
        exact nu (same.mpr (mem_filter.mp ((mem_union.mp (diff (mem_sdiff.mpr ⟨b,nt⟩))).resolve_right n)).2)
      exact bad (mem_product.mpr ⟨tu,tv⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,au⟩,mem_filter.mpr ⟨b,same.mp au⟩⟩)
  rw [norm_sub_rev,hurwitzModularCollision,hurwitzModularCollision,←sum_sdiff_eq_sub (product_subset_product st st)]
  unfold hurwitzModularMatch
  rw [←sum_filter]
  apply (norm_sum_le ..).trans
  simp only [norm_mul,Complex.norm_conj]
  apply (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _=>y0 _)).trans
  apply (union_sum R (A×ˢA) Y y0).trans
  apply (add_le_add (union_sum (B×ˢS) (S×ˢB) Y y0) le_rfl).trans
  dsimp only [Y,M,N];rw [pair_factor,pair_factor,pair_factor]
  apply (add_le_add (add_le_add (mul_le_mul (tail w) (all z) (norm_pos ..) (by positivity))
    (mul_le_mul (all w) (tail z) (norm_pos ..) dp)) (mul_le_mul (axis w) (axis z) (norm_pos ..) sn)).trans_eq
  ring

end YoungWu

namespace YoungWu
open scoped ComplexConjugate Classical

open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_mean_error {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀{p:ℕ},0<p→∀w:Bool,
    ‖hurwitzModularTotal p (hurwitzModularFrame p) w-hurwitzModularIndependent p w‖≤C*(p:ℝ)^ε:=by
  obtain ⟨A,a0,row⟩:=hurwitz_modular_row_mean
  let t:=ε/4
  have tp:0<t:=by dsimp only [t];positivity
  obtain ⟨B,b0,d⟩:=hurwitz_modular_log_budget tp
  obtain ⟨D,d0,h⟩:=hurwitz_modular_depth tp
  refine ⟨2*A*D*B^3,by positivity,?_⟩
  intro p pp w
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have lp:0≤log (p:ℝ):=log_nonneg (by exact_mod_cast pp)
  let L:=1+log (p:ℝ)
  let T:=(p:ℝ)^t
  let E:=D*T*(2*(B*T))*(A*L)
  have l0:0≤L:=add_nonneg zero_le_one lp
  have e0:0≤E:=by dsimp only [E,T];positivity
  have l:L≤B*T:=(d pp).1
  have one (k:ℕ) (hk:k∈Ioc 0 (p-1)):
      ‖(∑j∈hurwitzModularUnits k k (p^2),hurwitzMellinAreaWeight p w (j*k))-hurwitzModularMean p k w‖≤
        E*(k:ℝ)⁻¹:=by
    obtain ⟨kp,kb⟩:=mem_Ioc.mp hk
    have le:k≤p:=by omega
    have sq:k≤p^2:=le.trans (by rw [sq];exact Nat.le_mul_of_pos_right p pp)
    apply (row pp kp sq w).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (h pp)
      (mul_le_mul_of_nonneg_left ((d pp).2 k kp le) (by norm_num)) (by positivity)
      (by positivity)) (show 0≤A*(1+log (p:ℝ))/k by positivity)).trans_eq
    dsimp only [E,T,L];ring
  rw [hurwitzModularTotal,hurwitz_modular_frame_sum,hurwitzModularIndependent,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum one).trans
  rw [←mul_sum]
  have harmonic:(∑k∈Ioc 0 (p-1),(k:ℝ)⁻¹)≤L:=by
    have sub:Ioc 0 (p-1)⊆Icc 1 p:=fun _ a=>by obtain ⟨u,v⟩:=mem_Ioc.mp a;exact mem_Icc.mpr ⟨u,by omega⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans (harmonic_sum_bound p)
  apply (mul_le_mul_of_nonneg_left (harmonic.trans l) e0).trans
  calc
    _ = (2*A*D*B^2*T^3)*L:=by dsimp only [E];ring
    _ ≤ (2*A*D*B^2*T^3)*(B*T):=mul_le_mul_of_nonneg_left l (by dsimp only [T];positivity)
    _ = 2*A*D*B^3*(p:ℝ)^ε:=by
      have eq:T^4=(p:ℝ)^ε:=by
        dsimp only [T,t]
        rw [←rpow_mul_natCast pr.le,show ε/4*(↑(4:ℕ):ℝ)=ε by push_cast;ring]
      rw [←eq];ring

set_option maxHeartbeats 650000 in
private theorem product_error {x y u v:ℂ} {A E:ℝ}
    (a0:0≤A) (e0:0≤E) (hx:‖x‖≤A) (hy:‖y‖≤A) (hu:‖x-u‖≤E) (hv:‖y-v‖≤E):
    ‖x*conj y-u*conj v‖≤E*(2*A+E):=by
  have up:‖u‖≤A+E:=by
    rw [show u=x-(x-u) by ring]
    exact (norm_sub_le ..).trans (add_le_add hx hu)
  rw [show x*conj y-u*conj v=(x-u)*conj y+u*conj (y-v) by rw [map_sub];ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul hu hy (norm_nonneg _) e0)
    (mul_le_mul up hv (norm_nonneg _) (by positivity))).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_cuts :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (w z:Bool),
      let S:=hurwitzModularFrame p
      let T:=hurwitzForwardRays p
      ‖(hurwitzModularCollision p T (w.xor z) w z-
          hurwitzModularTotal p T w*conj (hurwitzModularTotal p T z)/(p:ℂ))-
        (hurwitzModularCollision p S (w.xor z) w z-
          hurwitzModularIndependent p w*conj (hurwitzModularIndependent p z)/(p:ℂ))‖≤
       C*(p:ℝ)^(-(1/4):ℝ):=by
  obtain ⟨A,a0,tail⟩:=hurwitz_modular_tail_mass (ε:=1/8) (by norm_num)
  obtain ⟨B,b0,mean⟩:=hurwitz_modular_mean_error (ε:=1/8) (by norm_num)
  let G:=2*A+B
  have g0:0≤G:=by dsimp only [G];positivity
  refine ⟨3*A^2+G*(2*A+G),by positivity,?_⟩
  intro p _ w z S T
  let K:=(p:ℝ)^(1/8:ℝ)
  let D:=A*sqrt p*K
  let J:=hurwitzModularIndependent p
  let M:=hurwitzModularTotal p T
  have pp:0<p:=(Fact.out:p.Prime).pos
  have p1:(1:ℝ)≤p:=by exact_mod_cast pp
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have k0:0≤K:=by dsimp only [K];positivity
  have d0:0≤D:=by dsimp only [D];positivity
  have ge:1 ≤ sqrt (p:ℝ):=one_le_sqrt.mpr p1
  have le:sqrt (p:ℝ)≤p:=(sqrt_le_left pr.le).mpr (by rw [sq];exact le_mul_of_one_le_left pr.le p1)
  have q (w z:Bool):‖M w‖≤D ∧ ‖M w-hurwitzModularTotal p S w‖≤2*D/p ∧
      ‖hurwitzModularCollision p T (w.xor z) w z-hurwitzModularCollision p S (w.xor z) w z‖≤3*D^2/(p:ℝ)^2:=
    cut_budgets d0 (fun b=>(tail pp b).1) (fun b=>(tail pp b).2.1) (fun b=>(tail pp b).2.2) _ w z
  have small:2*D/p≤2*A*K:=by
    apply (div_le_iff₀ pr).mpr
    dsimp only [D]
    calc
      _ = 2*A*K*sqrt p:=by ring
      _ ≤ 2*A*K*p:=mul_le_mul_of_nonneg_left le (by positivity)
  have err (b:Bool):‖M b-J b‖≤G*K:=by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzModularTotal p S b) _).trans
    exact (add_le_add ((q b b).2.1.trans small) (mean pp b)).trans_eq (by dsimp only [G,K];ring)
  have e1:3*D^2/(p:ℝ)^2≤3*A^2*(p:ℝ)^(-(1/4):ℝ):=by
    have id:3*D^2/(p:ℝ)^2=3*A^2*(p:ℝ)^(-(3/4):ℝ):=by
      dsimp only [D,K]
      rw [mul_pow,mul_pow,sq_sqrt pr.le,←rpow_mul_natCast pr.le,
        show (-(3/4):ℝ)=(1/8)*(↑(2:ℕ):ℝ)-1 by norm_num,rpow_sub pr,rpow_one]
      field_simp
    rw [id]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by norm_num)) (by positivity)
  have e2:G*K*(2*D+G*K)/(p:ℝ)≤G*(2*A+G)*(p:ℝ)^(-(1/4):ℝ):=by
    have m:G*K≤G*sqrt p*K:=mul_le_mul_of_nonneg_right (le_mul_of_one_le_right g0 ge) k0
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl m)
      (show 0≤G*K by positivity)) pr.le).trans_eq
    calc
      _ = G*(2*A+G)*(sqrt p*K^2/(p:ℝ)):=by dsimp only [D];ring
      _ = _ :=by
        dsimp only [K]
        rw [sqrt_eq_rpow,←rpow_mul_natCast pr.le,←rpow_add pr,
          show (-(1/4):ℝ)=1/2+(1/8)*(↑(2:ℕ):ℝ)-1 by norm_num,rpow_sub pr,rpow_one]
  rw [sub_sub_sub_comm,←sub_div]
  apply (norm_sub_le ..).trans
  rw [norm_div,Complex.norm_natCast]
  exact (add_le_add ((q w z).2.2.trans e1) ((div_le_div_of_nonneg_right
    (product_error d0 (show 0≤G*K by positivity) (q w w).1 (q z z).1 (err w) (err z)) pr.le).trans e2)).trans_eq
    (by ring)

set_option maxHeartbeats 650000 in
theorem hurwitz_modular_forward_stair {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime],3≤p→∀w z:Bool,
      ‖hurwitzTrueForwardMass p w z-
        ∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p-1),hurwitzAspectStairPair p k l w z‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨A,a0,f⟩:=hurwitz_modular_physical
  obtain ⟨B,b0,g⟩:=hurwitz_modular_cuts
  obtain ⟨D,d0,h⟩:=hurwitz_modular_stair_transfer ep
  refine ⟨A+B+D,by positivity,?_⟩
  intro p _ p3 w z
  have p1:(1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  have r:(p:ℝ)^(-(1/4):ℝ)≤(p:ℝ)^(-(1/14)+ε:ℝ):=rpow_le_rpow_of_exponent_le p1 (by linarith)
  have a:=(f p p3 w z).trans (mul_le_mul_of_nonneg_left r a0)
  have b:=(g p w z).trans (mul_le_mul_of_nonneg_left r b0)
  rw [add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a b)) (h p w z))

end YoungWu
namespace YoungWu
open Real

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_forward_asymptotic {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀(p:ℕ) [Fact p.Prime],3≤p→∀w z:Bool,
      ‖hurwitzTrueForwardMass p w z-(log p:ℂ)*hurwitzTrueForwardSlope w z-
        hurwitzAspectDirectedConstant w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨A,a0,f⟩:=hurwitz_modular_forward_stair ep
  obtain ⟨B,b0,g⟩:=hurwitz_aspect_stair_conductor
  refine ⟨A+B,by positivity,?_⟩
  intro p _ hp w z
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have h:=(g hp w z).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1
    (show -(1/14:ℝ)≤ -(1/14)+ε from le_add_of_nonneg_right ep.le)) b0.le)
  rw [add_mul]
  let S:=∑k∈Finset.Ioc 0 (p-1),∑l∈Finset.Ioc 0 (p-1),hurwitzAspectStairPair p k l w z
  rw [show hurwitzTrueForwardMass p w z-(log p:ℂ)*hurwitzTrueForwardSlope w z-
      hurwitzAspectDirectedConstant w z=hurwitzTrueForwardMass p w z-S+
      (S-(log p:ℂ)*hurwitzTrueForwardSlope w z-hurwitzAspectDirectedConstant w z) by ring]
  exact (norm_add_le ..).trans (add_le_add (f p hp w z) h)

set_option maxHeartbeats 600000 in
noncomputable def hurwitzModularForwardConstant:ℝ:=
  2*(hurwitzAspectDirectedConstant false false+hurwitzAspectDirectedConstant true true+
    hurwitzAspectDirectedConstant false true+hurwitzAspectDirectedConstant true false).re

set_option maxHeartbeats 600000 in
theorem hurwitz_modular_forward_error : HurwitzPrimeError (fun p _=>
    2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re-
    (hurwitzWuCandidateLinear.re-hurwitzExactDiagonalCoefficients 1)*log (p:ℝ)-
    hurwitzModularForwardConstant):=by
  intro ε ep
  obtain ⟨C,c0,H⟩:=hurwitz_modular_forward_asymptotic ep
  refine ⟨8*C,by positivity,?_⟩
  intro p _ hp
  let S (w z:Bool):=hurwitzTrueForwardSlope w z
  let U (w z:Bool):=(hurwitzTrueForwardMass p w z).re-log (p:ℝ)*(S w z).re-
    (hurwitzAspectDirectedConstant w z).re
  let Y:=C*(p:ℝ)^(-(1/14)+ε:ℝ)
  have b (w z:Bool):|U w z|≤Y:=by
    have h:=(Complex.abs_re_le_norm _).trans (H p hp w z)
    simpa only [U,S,Y,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using h
  have hs:=congrArg Complex.re hurwitz_computed_forward_total
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.sub_re,
    Complex.ofReal_re,zero_mul,sub_zero,Complex.add_re] at hs
  have e:2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re-
      (hurwitzWuCandidateLinear.re-hurwitzExactDiagonalCoefficients 1)*log (p:ℝ)-
      hurwitzModularForwardConstant=2*(U false false+U true true+U false true+U true false):=by
    rw [←hs]
    simp only [U,S,hurwitzFourSignMass,hurwitzModularForwardConstant,Complex.add_re];ring
  dsimp only
  rw [e,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h:|U false false+U true true+U false true+U true false|≤Y+Y+Y+Y:=
    (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (b false false) (b true true))) (b false true))) (b true false))
  exact (mul_le_mul_of_nonneg_left h (by norm_num: (0:ℝ)≤2)).trans_eq (by dsimp only [Y];ring)

end YoungWu
end

-- CrossWindow
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem slice_opp {E:Type*} [AddCommMonoid E] (k l x X y Y:ℕ) (f:ℕ→ℕ→E):
    (∑h∈Ioc x X,∑j∈Ioc y Y,if k<h ∧ j<l then f h j else 0)=
      ∑h∈Ioc (max x k) X,∑j∈Ioc y (min Y (l-1)),f h j:=by
  have first: (Ioc x X).filter (fun h=>k<h)=Ioc (max x k) X:=by
    ext h;simp only [mem_filter,mem_Ioc,max_lt_iff];tauto
  have second: (Ioc y Y).filter (fun j=>j<l)=Ioc y (min Y (l-1)):=by
    ext j;simp only [mem_filter,mem_Ioc,le_min_iff];omega
  rw [←first,←second,sum_filter]
  apply sum_congr rfl;intro h _
  by_cases kh:k<h
  · simp only [kh,true_and,ite_true,sum_filter]
  · simp only [kh,false_and,ite_false,sum_const_zero]

end YoungWu
end

-- CrossLongWeight
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

set_option maxHeartbeats 800000 in
noncomputable def hurwitzCrossLongMask (p:ℕ) [Fact p.Prime] (s:Bool) (T k l h j:ℕ):ℂ:=
  if p≤h ∧ l≤T then hurwitzCrossLongTest (hurwitzModularSign p s) k l h j else 0

set_option maxHeartbeats 800000 in
private theorem mask_box (p:ℕ) [Fact p.Prime] (s:Bool) (T a b A B x X y Y:ℕ):
    (∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossLongMask p s T k l h j)=
      hurwitzCrossLongBox (hurwitzModularSign p s) a b A (min B T) (max x (p-1)) X y Y:=by
  have e:Ioc A (min B T)=(Ioc A B).filter (fun l=>l≤T):=by
    ext l;simp only [mem_Ioc,mem_filter];omega
  have f:Ioc (max x (p-1)) X=(Ioc x X).filter (fun h=>p≤h):=by
    ext h;simp only [mem_Ioc,mem_filter];omega
  unfold hurwitzCrossLongBox
  rw [e,f]
  simp only [sum_filter,ite_sum_zero]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro l _
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro j _
  unfold hurwitzCrossLongMask
  split_ifs <;>grind

set_option maxHeartbeats 800000 in
noncomputable def hurwitzCrossLongValue (p:ℕ) [Fact p.Prime] (s w z:Bool) (T k l h j:ℕ):ℂ:=
  hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
    hurwitzCrossLongMask p s T k l h j

set_option maxHeartbeats 800000 in
private theorem shuffle (S U V W:Finset ℕ) (f:ℕ→ℕ→ℕ→ℕ→ℂ):
    (∑k∈S,∑j∈W,∑h∈V,∑l∈U,f k l h j)=∑k∈S,∑l∈U,∑h∈V,∑j∈W,f k l h j:=by
  apply sum_congr rfl;intro k _
  simp_rw [sum_comm (s:=V) (t:=U)]
  rw [sum_comm]
  simp_rw [sum_comm (s:=W) (t:=V)]

set_option maxHeartbeats 800000 in
theorem hurwitz_cross_long_weighted:
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (s w z:Bool) (T:ℕ),
    ‖∑k∈Ioc 0 (p-1),∑l∈Ioc 0 (p^2),∑h∈Ioc 0 (p^2),∑j∈Ioc 0 (p-1),
      hurwitzCrossLongValue p s w z T k l h j‖≤C*(p:ℝ)^(-(1/14):ℝ):=by
  let η:ℝ:=5/252
  have et:0<η:=by norm_num [η]
  have es:η<1/2:=by norm_num [η]
  let α:ℝ:=3*η-1/4
  obtain ⟨D,d0,depth⟩:=hurwitz_modular_depth et
  obtain ⟨E,e0,pref⟩:=hurwitz_cross_long_hard et
  obtain ⟨W,w0,weight⟩:=hurwitz_modular_weighted_axes et es
  refine ⟨D^4*(W*E),by positivity,?_⟩
  intro p _ s w z T
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have kp:p-1≤p^2:=(Nat.sub_le _ _).trans (by rw [sq];exact Nat.le_mul_of_pos_right _ pp)
  let F:=E*(p:ℝ)^α
  have f0:0≤F:=by dsimp only [F];positivity
  have box (a b y Y x X A B:ℕ) (ab:a<b) (bk:b≤p-1) (da:b≤2*(a+1))
      (yY:y<Y) (Yk:Y≤p-1) (dy:Y≤2*(y+1)) (xX:x<X) (_XH:X≤p^2) (dx:X≤2*(x+1))
      (AB:A<B) (_BH:B≤p^2) (dA:B≤2*(A+1)):
      ‖∑k∈Ioc a b,∑j∈Ioc y Y,∑h∈Ioc x X,∑l∈Ioc A B,hurwitzCrossLongValue p s w z T k l h j‖≤
        W*F*(p:ℝ)^(2*η):=by
    rw [shuffle _ _ _ _ (hurwitzCrossLongValue p s w z T)]
    refine weight pp ab da xX dx AB dA yY dy (hurwitzCrossLongMask p s T) f0 ?_ w z
    let U:ℝ:=(X:ℝ)*b
    let V:ℝ:=(Y:ℝ)*B
    let R:=hurwitzModularRadius p U*hurwitzModularRadius p V
    intro i hi m hm r hr t ht
    obtain ⟨ai,ib⟩:=mem_Ioc.mp hi
    obtain ⟨Am,mB⟩:=mem_Ioc.mp hm
    obtain ⟨xr,rX⟩:=mem_Ioc.mp hr
    obtain ⟨yt,tY⟩:=mem_Ioc.mp ht
    rw [mask_box]
    by_cases rp:p≤r
    · have u0:0≤U:=by dsimp only [U];positivity
      have v0:0≤V:=by dsimp only [V];positivity
      obtain ⟨u1,ub⟩:=hurwitz_modular_radius (U:=U) pr
      obtain ⟨v1,vb⟩:=hurwitz_modular_radius (U:=V) pr
      have r1:1≤R:=one_le_mul_of_one_le_of_one_le u1 v1
      have r0:=zero_le_one.trans r1
      have ru:U≤R*p:=ub.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (zero_le_one.trans u1) v1) pr.le)
      have rv:V≤R*p:=vb.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (zero_le_one.trans v1) u1) pr.le)
      have xu:(X:ℝ)≤U:=le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Nat.zero_lt_of_lt ab)
      have bv:(B:ℝ)≤V:=le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.zero_lt_of_lt yY)
      have px:(p:ℝ)≤X:=Nat.cast_le.mpr (rp.trans rX)
      have ib':(i:ℝ)≤R:=(Nat.cast_le.mpr ib).trans ((mul_le_mul_iff_left₀ pr).mp
        ((mul_le_mul_of_nonneg_left px (Nat.cast_nonneg b)).trans ((mul_comm (b:ℝ) (X:ℝ)).le.trans ru)))
      have mb: min m T≤B:=(min_le_left ..).trans mB
      have vt:(t:ℝ)*(min m T)≤V:=by dsimp only [V];gcongr
      apply (pref p (hurwitzModularSign p s) a i A (min m T) (max x (p-1)) r y t (by omega) (by omega)
        r1 ((Nat.cast_le.mpr rX).trans (xu.trans ru)) ((Nat.cast_le.mpr mb).trans (bv.trans rv))
        (vt.trans rv)).trans
      calc
        _ ≤ E*(p:ℝ)^(3*η)*R^3*R*(p:ℝ)^(1/4:ℝ)*sqrt V:=by gcongr
        _ = F*R^4*(sqrt p*sqrt V):=by
          dsimp only [F]
          rw [Real.sqrt_eq_rpow (p:ℝ),show 3*η=α+1/4 by dsimp only [α];ring,
            rpow_add pr α,show (1/2:ℝ)=1/4+1/4 by ring,rpow_add pr (1/4)]
          ring
        _ ≤ F*R^4*sqrt (U*V):=by rw [Real.sqrt_mul u0];gcongr;exact px.trans xu
    · have empty:Ioc (max x (p-1)) r=∅:=by ext h;simp only [mem_Ioc,notMem_empty,iff_false];omega
      simp only [hurwitzCrossLongBox,empty,sum_empty,sum_const_zero,norm_zero]
      positivity
  rw [←shuffle _ _ _ _ (hurwitzCrossLongValue p s w z T)]
  apply (hurwitz_modular_split_four kp le_rfl (fun k j h l=>hurwitzCrossLongValue p s w z T k l h j)
    (by positivity) box).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (depth pp) 4)
    (show 0≤W*F*(p:ℝ)^(2*η) by positivity)).trans_eq
  dsimp only [F]
  rw [mul_pow,←rpow_mul_natCast pr.le,
    show (-(1/14):ℝ)=η*(↑(4:ℕ):ℝ)+α+2*η by norm_num [α,η],
    rpow_add pr _ (2*η),rpow_add pr (η*(↑(4:ℕ):ℝ))]
  ring

end YoungWu
end
