import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- AspectGainShift
section
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzAspectDirectedDomain (E m:ℝ) (s:Bool):Set ℝ:=
  hurwitzCrossDomain m s ∩ {a | E<a ∧ E<hurwitzCrossPartner m s a}

noncomputable def hurwitzAspectDirectedLayer (R E m:ℝ) (s w z:Bool):ℂ:=
  ∫a in hurwitzAspectDirectedDomain E m s,hurwitzCrossChordTest R m a s w z

noncomputable def hurwitzAspectProfileTail (w:Bool) (x:ℝ):ℂ:=
  ∫a in Ioi x,hurwitzNormalizedSignedProfile w a

noncomputable def hurwitzAspectDirectedProgression (r:ℕ) (R E:ℝ) (s w z:Bool):ℂ:=
  (∑'m:ℤ,if m=0 then 0 else hurwitzAspectDirectedLayer R E ((r:ℝ)*m) s w z)-
    hurwitzAspectProfileTail w (E/R)*conj (hurwitzAspectProfileTail z (E*R))/(r:ℂ)

noncomputable def hurwitzAspectDirectedPair (p k l:ℕ) (w z:Bool):ℂ:=
  (∑'n:ℤ,if n=0 then 0 else hurwitzFixedChordFactor k l n*
    hurwitzAspectDirectedLayer ((l:ℝ)/k) ((k:ℝ)*l/p) n (w.xor z) w z)-
  ((k.totient:ℂ)/(k:ℂ)^2)*((l.totient:ℂ)/(l:ℂ)^2)*
    (hurwitzAspectProfileTail w ((k:ℝ)^2/p)*conj (hurwitzAspectProfileTail z ((l:ℝ)^2/p)))

theorem hurwitz_aspect_directed_meas (E m:ℝ) (s:Bool):MeasurableSet (hurwitzAspectDirectedDomain E m s):=by
  apply (hurwitz_cross_domain_meas ..).inter
  change MeasurableSet (Ioi E ∩ {a|E<hurwitzCrossPartner m s a})
  apply MeasurableSet.inter measurableSet_Ioi
  exact measurableSet_lt measurable_const (by cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop)

theorem hurwitz_aspect_profile_zero (w:Bool):hurwitzAspectProfileTail w 0=hurwitzProfileTransform w 1:=by
  simpa only [hurwitzAspectProfileTail,mellin,sub_self,Complex.cpow_zero,one_smul] using
    (hurwitz_full_signed_profile_mellin w (z:=1) (by norm_num)).2

theorem hurwitz_aspect_directed_zero {r:ℕ} (rp:0<r) (R:ℝ) (s w z:Bool):
    hurwitzAspectDirectedProgression r R 0 s w z=hurwitzCenteredChordProgression r R s w z:=by
  have e (m:ℝ):hurwitzAspectDirectedDomain 0 m s=hurwitzCrossDomain m s:=by
    ext a;simp [hurwitzAspectDirectedDomain,hurwitzCrossDomain]
  rw [hurwitzAspectDirectedProgression,hurwitzCenteredChordProgression,zero_div,zero_mul,
    hurwitz_aspect_profile_zero,hurwitz_aspect_profile_zero]
  congr 1
  apply tsum_congr;intro m
  by_cases mr:m=0
  · simp [mr,hurwitzBareChord]
  have r0:=rp.ne'
  have ne:(r:ℤ)*m≠0:=mul_ne_zero (by exact_mod_cast r0) mr
  simp only [ite_eq_right mr,hurwitzBareChord,ite_eq_right ne,hurwitzAspectDirectedLayer,e,Int.cast_mul,Int.cast_natCast]

private theorem shifted_unit:∃C:ℝ,0≤C ∧ ∀(f:ℝ→ℂ) {B δ:ℝ},0≤B→|δ|≤1/2→
    IntegrableOn f (Ioi 0)→Summable (fun n:ℕ=>f ((n:ℝ)+1+δ))→
    (∀{x:ℝ},0<x→DifferentiableAt ℝ f x ∧ ‖f x‖≤B*x^(-(3/5):ℝ) ∧ ‖deriv f x‖≤B*x^(-(8/5):ℝ))→
    ‖(∑'n:ℕ,f ((n:ℝ)+1+δ))-∫x in Ioi (0:ℝ),f x‖≤C*B:=by
  let v:=fun n:ℕ=>(if n=0 then (5:ℝ) else 0)+2*(n:ℝ)^(-(8/5):ℝ)
  have finite:Summable (fun n:ℕ=>if n=0 then (5:ℝ) else 0):=summable_of_ne_finset_zero (s:={0}) (fun n hn=>ite_eq_right (by simpa using hn))
  have vs:Summable v:=finite.add ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2)
  have v0 (n:ℕ):0≤v n:=by dsimp only [v];split <;> positivity
  let C:=∑'n:ℕ,v n
  refine ⟨C,tsum_nonneg v0,?_⟩
  intro f B δ b0 d fi fs bound
  obtain ⟨dl,du⟩:=abs_le.mp d
  let I:=fun n:ℕ=>∫x in (n:ℝ)..((n:ℝ)+1),f x
  have ii (n:ℕ):IntervalIntegrable f volume (n:ℝ) ((n:ℝ)+1):=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    exact fi.mono_set (fun x h=>(Nat.cast_nonneg n).trans_lt h.1)
  have step (n:ℕ):‖f ((n:ℝ)+1+δ)-I n‖≤B*v n:=by
    rcases Nat.eq_zero_or_pos n with rfl|np
    · have b:‖f (1+δ)‖≤2*B:=by
        apply (bound (by linarith:0<1+δ)).2.1.trans
        have p:(1:ℝ)/2≤1+δ:=by linarith
        rw [mul_comm 2]
        apply mul_le_mul_of_nonneg_left _ b0
        apply (Real.rpow_le_rpow_of_nonpos (by norm_num) p (by norm_num)).trans
        apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num:-(1:ℝ)≤ -(3/5:ℝ))).trans_eq
        rw [Real.rpow_neg_one];norm_num
      have cap:‖∫x in Ioc (0:ℝ) 1,f x‖≤3*B:=by
        have p:IntegrableOn (fun x:ℝ=>x^(-(3/5):ℝ)) (Ioc 0 1):=(intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)< -(3/5:ℝ))).1
        have q:=norm_integral_le_of_norm_le (p.const_mul B) ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun x hx=>(bound hx.1).2.1))
        rw [MeasureTheory.integral_const_mul,←intervalIntegral.integral_of_le (f:=fun x:ℝ=>x^(-(3/5):ℝ)) zero_le_one,integral_rpow (Or.inl (by norm_num:(-1:ℝ)< -(3/5:ℝ)))] at q
        norm_num at q;linarith
      simp only [v,I,Nat.cast_zero,zero_add,ite_true,Real.zero_rpow (by norm_num:-(8/5:ℝ)≠0),mul_zero,add_zero,intervalIntegral.integral_of_le zero_le_one]
      exact (norm_sub_le ..).trans (by linarith)
    · let a:ℝ:=n
      have ap:0<a:=Nat.cast_pos.mpr np
      let D:=B*a^(-(8/5):ℝ)
      have d0:0≤D:=mul_nonneg b0 (Real.rpow_nonneg ap.le _)
      have osc {x:ℝ} (hx:x∈Ioc a (a+1)):‖f (a+1+δ)-f x‖≤2*D:=by
        have dr (u:ℝ) (hu:u∈Ici a):‖deriv f u‖≤D:=
          (bound (ap.trans_le hu)).2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ap hu (by norm_num)) b0)
        have mv:=(convex_Ici a).norm_image_sub_le_of_norm_deriv_le (f:=f) (𝕜:=ℝ) (C:=D)
          (fun y hy=>(bound (ap.trans_le hy)).1) dr (show x∈Ici a from hx.1.le)
          (show a+1+δ∈Ici a by apply mem_Ici.mpr;linarith)
        have b:|a+1+δ-x|≤2:=abs_le.mpr (by constructor <;> linarith only [dl,du,hx.1,hx.2])
        rw [Real.norm_eq_abs] at mv
        exact mv.trans ((mul_le_mul_of_nonneg_left b d0).trans_eq (mul_comm _ _))
      have e:(∫x in a..a+1,f (a+1+δ)-f x)=f (a+1+δ)-I n:=by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (ii n),intervalIntegral.integral_const]
        simp only [add_sub_cancel_left,one_smul];rfl
      have q:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+1) (f:=fun x=>f (a+1+δ)-f x) (C:=2*D) (fun x hx=>osc (by simpa only [uIoc_of_le (by linarith:a≤a+1)] using hx))
      rw [e,add_sub_cancel_left,abs_one,mul_one] at q
      simp only [v,ite_eq_right np.ne',zero_add]
      exact q.trans_eq (by dsimp only [D,a];ring)
  let A (n:ℕ):=Ioc (0:ℝ) (n:ℝ)
  have un:(⋃n:ℕ,A n)=Ioi 0:=by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,hx⟩;exact hx.1
    · intro hx;obtain ⟨n,hn⟩:=exists_nat_ge x;exact mem_iUnion.mpr ⟨n,hx,hn⟩
  have cv:=tendsto_setIntegral_of_monotone (f:=f) (s:=A) (fun _=>measurableSet_Ioc) (fun n m le=>Ioc_subset_Ioc_right (Nat.cast_le.mpr le)) (un.symm ▸ fi)
  rw [un] at cv
  apply le_of_tendsto ((fs.hasSum.tendsto_sum_nat.sub cv).norm)
  apply Filter.Eventually.of_forall;intro N
  have glue:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun n:ℕ=>(n:ℝ)) (n:=N) (fun n _=>by simpa only [Nat.cast_add,Nat.cast_one] using ii n)
  change ‖(∑n∈Finset.range N,f ((n:ℝ)+1+δ))-(∫x in Ioc (0:ℝ) N,f x)‖≤_
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at glue
  rw [←intervalIntegral.integral_of_le (Nat.cast_nonneg N),←glue,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun n _=>step n)).trans
  rw [←Finset.mul_sum,mul_comm C B]
  exact mul_le_mul_of_nonneg_left (vs.sum_le_tsum _ (fun n _=>v0 n)) b0

noncomputable def hurwitzAspectShiftSample (w:Bool) (q δ:ℝ) (n:ℕ):ℂ:=
  hurwitzNormalizedSignedProfile w (((n:ℝ)+1+δ)/q)

private theorem shift_majorant :
    ∃v:ℕ→ℝ, Summable v ∧ (∀n,0≤v n) ∧ ∀{q δ:ℝ},0<q→|δ|≤1/2→∀w:Bool,∀n:ℕ,
      ‖hurwitzAspectShiftSample w q δ n‖≤q^2*v n:=by
  obtain ⟨B,b0,H⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(2:ℝ))
  let v:=fun n:ℕ=>((n+1:ℕ):ℝ)^(-(2:ℝ))
  have vs:Summable v:=(summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  refine ⟨fun n=>(4*B)*v n,vs.mul_left _,fun n=>by dsimp only [v];positivity,?_⟩
  intro q δ qp h w n
  let x:ℝ:=n
  have x0:0≤x:=Nat.cast_nonneg _
  have e:(x+1)/(2*q)≤(x+1+δ)/q:=by
    rw [div_le_div_iff₀ (by positivity) qp]
    nlinarith only [mul_le_mul_of_nonneg_right (show x+1≤2*(x+1+δ) by linarith [(abs_le.mp h).1]) qp.le]
  have p:0<(x+1)/(2*q):=by positivity
  apply (H w (p.trans_le e)).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p e (by norm_num:-(2:ℝ)≤0)) b0).trans_eq
  dsimp only [v];rw [Nat.cast_add,Nat.cast_one]
  change B*((x+1)/(2*q))^(-(2:ℝ))=q^2*(4*B*(x+1)^(-(2:ℝ)))
  rw [Real.rpow_neg p.le,Real.rpow_neg (by positivity:0≤x+1),Real.rpow_two,Real.rpow_two]
  field_simp
  ring

theorem hurwitz_aspect_gain_shift :
    ∃C:ℝ,0≤C ∧ ∀{q δ:ℝ},0<q→|δ|≤1/2→∀w:Bool,
    Summable (fun n=>‖hurwitzAspectShiftSample w q δ n‖) ∧
    ‖(∑'n:ℕ,hurwitzAspectShiftSample w q δ n)-(q:ℂ)*hurwitzAspectProfileTail w 0‖≤
      C*min (q^(3/5:ℝ)) q:=by
  obtain ⟨A,a0,H⟩:=shifted_unit
  obtain ⟨B,b0,G⟩:=hurwitz_signed_profile_derivative (by norm_num:1/2<(3/5:ℝ)) (by norm_num)
  obtain ⟨v,vs,v0,M⟩:=shift_majorant
  let V:=∑'n:ℕ,v n
  have vp:0≤V:=tsum_nonneg v0
  let D:=‖hurwitzAspectProfileTail false 0‖+‖hurwitzAspectProfileTail true 0‖
  have dp:0≤D:=by dsimp only [D];positivity
  refine ⟨A*B+V+D,by positivity,?_⟩
  intro q δ qp h w
  have ns:Summable (fun n=>‖hurwitzAspectShiftSample w q δ n‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (M qp h w) (vs.mul_left (q^2))
  refine ⟨ns,?_⟩
  rcases le_total q 1 with small|big
  · have hq:q≤q^(3/5:ℝ):=by simpa using (Real.rpow_le_rpow_of_exponent_ge qp small (by norm_num:(3/5:ℝ)≤1))
    rw [min_eq_right hq]
    have t:‖∑'n:ℕ,hurwitzAspectShiftSample w q δ n‖≤q*V:=by
      apply (norm_tsum_le_tsum_norm ns).trans
      apply (ns.tsum_le_tsum (M qp h w) (vs.mul_left (q^2))).trans
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_right (show q^2≤q by rw [pow_two];exact mul_le_of_le_one_right qp.le small) vp
    have m:‖hurwitzAspectProfileTail w 0‖≤D:=by
      cases w
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos qp]
    apply (add_le_add t (mul_le_mul_of_nonneg_left m qp.le)).trans
    nlinarith only [mul_nonneg (mul_nonneg a0 b0) qp.le]
  · have hq:q^(3/5:ℝ)≤q:=by simpa using (Real.rpow_le_rpow_of_exponent_le big (by norm_num:(3/5:ℝ)≤1))
    rw [min_eq_left hq]
    let F:=hurwitzNormalizedSignedProfile w
    let f:=fun x:ℝ=>F (x/q)
    have qi:=inv_pos.mpr qp
    have fi:IntegrableOn f (Ioi 0):=by
      simp only [f,div_eq_inv_mul]
      apply (integrableOn_Ioi_comp_mul_left_iff F 0 qi).mpr
      simpa only [mul_zero] using hurwitz_signed_profile_positive_L1 w
    have ee:(∫x in Ioi (0:ℝ),f x)=(q:ℂ)*hurwitzAspectProfileTail w 0:=by
      dsimp only [f];simp_rw [div_eq_inv_mul]
      rw [integral_comp_mul_left_Ioi _ 0 qi,mul_zero,inv_inv,Complex.real_smul];rfl
    have bound {x:ℝ} (xp:0<x):DifferentiableAt ℝ f x ∧
        ‖f x‖≤B*q^(3/5:ℝ)*x^(-(3/5):ℝ) ∧ ‖deriv f x‖≤B*q^(3/5:ℝ)*x^(-(8/5):ℝ):=by
      have u:=div_pos xp qp
      obtain ⟨fd,bd,bd'⟩:=G w u
      have gd:HasDerivAt f (q⁻¹ • deriv F (x/q)) x:=by
        simpa only [f,Function.comp_def,one_div,F] using fd.hasDerivAt.scomp x ((hasDerivAt_id' x).div_const q)
      have eq:B*(x/q)^(-(3/5):ℝ)=B*q^(3/5:ℝ)*x^(-(3/5):ℝ):=by
        rw [Real.div_rpow xp.le qp.le,Real.rpow_neg qp.le,div_inv_eq_mul];ring
      refine ⟨gd.differentiableAt,bd.trans_eq eq,?_⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u,eq] at bd'
      rw [gd.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos qi]
      have dd:‖deriv F (x/q)‖≤B*q^(3/5:ℝ)*x^(-(3/5):ℝ)/(x/q):=by
        rw [le_div_iff₀ u,mul_comm];exact bd'
      apply (mul_le_mul_of_nonneg_left dd qi.le).trans_eq
      rw [show -(8/5:ℝ)= -(3/5:ℝ)-1 by norm_num,Real.rpow_sub xp,Real.rpow_one]
      field_simp
    rw [←ee]
    apply (H f (by positivity:0≤B*q^(3/5:ℝ)) h fi ns.of_norm (fun xp=>bound xp)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YoungWu

open Real MeasureTheory Set
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzAspectStairProfile (p k:ℕ) (w:Bool) (u:ℝ):ℂ:=
  if u≤(p:ℝ)^2 then hurwitzNormalizedSignedProfile w ((k:ℝ)*⌈u⌉₊/p) else 0

noncomputable def hurwitzAspectStairLayer (p k l:ℕ) (n:ℤ) (s w z:Bool):ℂ:=
  ∫a in hurwitzAspectDirectedDomain ((k:ℝ)*l/p) n s,
    hurwitzAspectStairProfile p k w ((p:ℝ)*a/l)*
      conj (hurwitzAspectStairProfile p l z ((p:ℝ)*hurwitzCrossPartner n s a/k))

theorem hurwitz_aspect_stair_meas (p k:ℕ) (w:Bool):Measurable (hurwitzAspectStairProfile p k w):=by
  unfold hurwitzAspectStairProfile
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) _ measurable_const
  exact (hurwitz_signed_profile_measurable w).comp (by fun_prop)

private theorem interpolate {a B x d θ β:ℝ} (a0:0≤a) (b0:0≤B) (xp:0<x) (d0:0≤d)
    (t0:0≤θ) (t1:θ≤1)
    (m:a≤B*d*x^(-(5/8):ℝ)) (v:a≤B*x^(-β)):
    a≤B*d^θ*x^(-(5/8)*θ-β*(1-θ)):=by
  have s0:0≤1-θ:=sub_nonneg.mpr t1
  calc
    a=a^θ*a^(1-θ):=by rw [←Real.rpow_add_of_nonneg a0 t0 s0,show θ+(1-θ)=1 by ring,Real.rpow_one]
    _≤(B*d*x^(-(5/8):ℝ))^θ*(B*x^(-β))^(1-θ):=by
      exact mul_le_mul (Real.rpow_le_rpow a0 m t0) (Real.rpow_le_rpow a0 v s0) (by positivity) (by positivity)
    _=B*d^θ*x^(-(5/8)*θ-β*(1-θ)):=by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow b0 d0,Real.mul_rpow b0 (by positivity),
        ←Real.rpow_mul xp.le,←Real.rpow_mul xp.le]
      have h:B^θ*B^(1-θ)=B:=by rw [←Real.rpow_add_of_nonneg b0 t0 s0,show θ+(1-θ)=1 by ring,Real.rpow_one]
      rw [show -(5/8:ℝ)*θ-β*(1-θ)= -(5/8)*θ+ -β*(1-θ) by ring,Real.rpow_add xp]
      linear_combination (d^θ*x^(-(5/8)*θ)*x^(-β*(1-θ)))*h

private theorem profile_slope :
    ∃B:ℝ,0≤B ∧ ∀w:Bool,∀{x y:ℝ},0<x→x≤y→
    ‖hurwitzNormalizedSignedProfile w y-hurwitzNormalizedSignedProfile w x‖≤B*x^(-(13/8):ℝ)*(y-x):=by
  obtain ⟨B,b0,H⟩:=hurwitz_signed_profile_derivative (by norm_num:1/2<(5/8:ℝ)) (by norm_num)
  refine ⟨B,b0,?_⟩
  intro w x y xp xy
  have h:=(convex_Ici x).norm_image_sub_le_of_norm_deriv_le
    (f:=hurwitzNormalizedSignedProfile w) (𝕜:=ℝ) (C:=B*x^(-(13/8):ℝ))
    (fun t ht=>(H w (xp.trans_le ht)).1) (fun t ht=>by
      have tp:=xp.trans_le ht
      have d:=(H w tp).2.2
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp] at d
      calc
        _ ≤ B*t^(-(5/8):ℝ)/t:=by rw [le_div_iff₀ tp,mul_comm];exact d
        _ = B*t^(-(13/8):ℝ):=by rw [show -(13/8:ℝ)= -(5/8)-1 by norm_num,Real.rpow_sub tp,Real.rpow_one,mul_div_assoc]
        _ ≤ _:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp ht (by norm_num)) b0)
    (show x∈Ici x from mem_Ici.mpr le_rfl) (show y∈Ici x from xy)
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr xy)] at h

private theorem stair_shift {x t:ℝ} (xp:0<x) (tp:0<t) (xt:x≤t^2):
    t⁻¹≤x^(-(1/2):ℝ):=by
  have h:=Real.rpow_le_rpow_of_nonpos xp xt (by norm_num:-(1/2:ℝ)≤0)
  rw [←Real.rpow_natCast_mul tp.le,show (2:ℕ)*(-(1/2):ℝ)= -1 by norm_num,Real.rpow_neg_one] at h
  exact h

private theorem stair_interpolate {a B p x β:ℝ} (a0:0≤a) (b0:0≤B) (pp:0<p) (xp:0<x)
    (m:a≤B*(p*x)^(-(1/2):ℝ)*x^(-(5/8):ℝ)) (v:a≤B*x^(-β)):
    a≤B*p^(-(1/8):ℝ)*x^(-(9/32)-β*(3/4)):=by
  have h:=interpolate a0 b0 xp (by positivity:0≤(p*x)^(-(1/2):ℝ)) (by norm_num:0≤(1/4:ℝ)) (by norm_num) m v
  apply h.trans_eq
  rw [←Real.rpow_mul (by positivity:0≤p*x),Real.mul_rpow pp.le xp.le,
    show -(1/2:ℝ)*(1/4)= -(1/8:ℝ) by norm_num,←mul_assoc,mul_assoc (B*p^(-(1/8):ℝ)),←Real.rpow_add xp]
  congr 2;ring

theorem hurwitz_aspect_stair_profile :
    ∃C:ℝ,0≤C ∧ ∀{p k:ℕ},0<p→0<k→∀w:Bool,∀{u:ℝ},(k:ℝ)<u→
    let x:=(k:ℝ)*u/p
    ‖hurwitzAspectStairProfile p k w u‖≤C*hurwitzCompactAreaEnvelope x ∧
    ‖hurwitzNormalizedSignedProfile w x‖≤C*hurwitzCompactAreaEnvelope x ∧
    ‖hurwitzAspectStairProfile p k w u-hurwitzNormalizedSignedProfile w x‖≤
      C*(p:ℝ)^(-(1/8):ℝ)*hurwitzCompactAreaEnvelope x:=by
  obtain ⟨A,a0,H⟩:=profile_slope
  obtain ⟨B,b0,G⟩:=hurwitz_signed_profile_derivative (by norm_num:1/2<(5/8:ℝ)) (by norm_num)
  obtain ⟨D,d0,J⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(55/24:ℝ))
  obtain ⟨F,f0,M⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(13/8:ℝ))
  obtain ⟨P,p0,S⟩:=hurwitz_signed_chord_envelope
  let C:=A+2*B+2*D+F+P
  have ca:A≤C:=by dsimp only [C];linarith
  have cf:F≤C:=by dsimp only [C];linarith
  have cd:2*D≤C:=by dsimp only [C];linarith
  have cb:2*B≤C:=by dsimp only [C];linarith
  have cp:P≤C:=by dsimp only [C];linarith
  have c0:=a0.trans ca
  refine ⟨C,c0,?_⟩
  intro p k pp kp w u ku x
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have up:=kr.trans ku
  have xp:0<x:=div_pos (mul_pos kr up) pr
  let y:ℝ:=(k:ℝ)*⌈u⌉₊/(p:ℝ)
  have xy:x≤y:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil u) kr.le) pr.le
  have yp:=xp.trans_le xy
  let W:=hurwitzAspectStairProfile p k w u
  let g:=hurwitzNormalizedSignedProfile w
  have each {Z β:ℝ} (z0:0≤Z) (b:0≤β) (bound:∀{t:ℝ},0<t→‖g t‖≤Z*t^(-β)):
      ‖W‖≤Z*x^(-β):=by
    dsimp only [W,hurwitzAspectStairProfile]
    split
    · exact (bound yp).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xp xy (neg_nonpos.mpr b)) z0)
    · rw [norm_zero];positivity
  have s:‖g x‖≤C*hurwitzCompactAreaEnvelope x:=
    (S w xp).trans (mul_le_mul_of_nonneg_right cp (hurwitz_compact_area_envelope_nonneg _))
  have l:‖W‖≤C*hurwitzCompactAreaEnvelope x:=by
    dsimp only [W,hurwitzAspectStairProfile]
    split
    · apply (S w yp).trans
      apply mul_le_mul cp _ (hurwitz_compact_area_envelope_nonneg _) c0
      rw [hurwitzCompactAreaEnvelope,hurwitzCompactAreaEnvelope,ite_eq_left yp,ite_eq_left xp]
      exact min_le_min (Real.rpow_le_rpow_of_nonpos xp xy (by norm_num)) (Real.rpow_le_rpow_of_nonpos xp xy (by norm_num))
    · rw [norm_zero];exact mul_nonneg c0 (hurwitz_compact_area_envelope_nonneg _)
  refine ⟨l,s,?_⟩
  have px:(p:ℝ)*x=k*u:=by dsimp only [x];field_simp
  have small:‖W-g x‖≤C*((p:ℝ)*x)^(-(1/2):ℝ)*x^(-(5/8):ℝ):=by
    have eq:C*x^(-(13/8):ℝ)*x=C*x^(-(5/8):ℝ):=by
      rw [show -(13/8:ℝ)= -(5/8)-1 by norm_num,Real.rpow_sub xp,Real.rpow_one];field_simp
    rw [mul_right_comm C]
    dsimp only [W,hurwitzAspectStairProfile]
    split
    · have cap:y-x≤x*u⁻¹:=by
        have h:(⌈u⌉₊:ℝ)≤u+1:=(Nat.ceil_lt_add_one up.le).le
        calc
          _≤(k:ℝ)*(u+1)/p-x:=sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h kr.le) pr.le) le_rfl
          _=x*u⁻¹:=by dsimp only [x];field_simp;ring
      have e:=stair_shift (mul_pos pr xp) up (by rw [px,pow_two];exact mul_le_mul_of_nonneg_right ku.le up.le)
      apply (H w xp xy).trans
      apply (mul_le_mul (mul_le_mul_of_nonneg_right ca (Real.rpow_nonneg xp.le (-(13/8):ℝ))) (cap.trans (mul_le_mul_of_nonneg_left e xp.le))
        (sub_nonneg.mpr xy) (by positivity)).trans_eq
      rw [←mul_assoc,eq]
    · rename_i high
      have p_le:(p:ℝ)≤x:=by
        rw [show x=(k:ℝ)*u/p by rfl,le_div_iff₀ pr,←pow_two]
        exact (le_of_not_ge high).trans (le_mul_of_one_le_left up.le (by exact_mod_cast kp))
      have e:=stair_shift (mul_pos pr xp) xp (by rw [pow_two];exact mul_le_mul_of_nonneg_right p_le xp.le)
      rw [zero_sub,norm_neg]
      apply (M w xp).trans
      apply (mul_le_mul_of_nonneg_right cf (by positivity:x^(-(13/8):ℝ)≥0)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity:0≤C*x^(-(5/8):ℝ)))
      rw [←eq,mul_assoc (C*x^(-(13/8):ℝ)),mul_inv_cancel₀ xp.ne',mul_one]
  have bd {Z β:ℝ} (z0:0≤Z) (b:0≤β) (le:2*Z≤C) (bound:∀{t:ℝ},0<t→‖g t‖≤Z*t^(-β)):
      ‖W-g x‖≤C*x^(-β):=by
    apply (norm_sub_le ..).trans
    apply (add_le_add (each z0 b bound) (bound xp)).trans
    rw [←two_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  have low:=stair_interpolate (norm_nonneg _) c0 pr xp small
    (bd b0 (by norm_num:0≤(5/8:ℝ)) cb (fun tp=>(G w tp).2.1))
  have high:=stair_interpolate (norm_nonneg _) c0 pr xp small
    (bd d0 (by norm_num:0≤(55/24:ℝ)) cd (fun tp=>J w tp))
  rw [show -(9/32:ℝ)-(5/8)*(3/4)= -(3/4:ℝ) by norm_num] at low
  rw [show -(9/32:ℝ)-(55/24)*(3/4)= -(2:ℝ) by norm_num] at high
  rw [hurwitzCompactAreaEnvelope,ite_eq_left xp,mul_min_of_nonneg _ _ (by positivity)]
  exact le_min low high

end YoungWu

open Real MeasureTheory Set Filter
open scoped ComplexConjugate Topology Classical
namespace YoungWu

noncomputable def hurwitzAspectEnvelopeMass:ℝ:=∫x:ℝ,hurwitzCompactAreaEnvelope x

theorem hurwitz_aspect_mass_nonneg:0≤hurwitzAspectEnvelopeMass:=
  integral_nonneg hurwitz_compact_area_envelope_nonneg

noncomputable def hurwitzAspectEnvelope (R m:ℝ):ℝ:=
  (R*hurwitzAspectEnvelopeMass)*hurwitzCompactAreaEnvelope ((R/2)*|m|)+
  (R⁻¹*hurwitzAspectEnvelopeMass)*hurwitzCompactAreaEnvelope ((R⁻¹/2)*|m|)

theorem hurwitz_aspect_envelope_zero (R:ℝ):hurwitzAspectEnvelope R 0=0:=by
  simp [hurwitzAspectEnvelope,hurwitzCompactAreaEnvelope]

theorem hurwitz_aspect_envelope_nonneg {R:ℝ} (rp:0<R) (m:ℝ):
    0≤hurwitzAspectEnvelope R m:=by
  unfold hurwitzAspectEnvelope
  exact add_nonneg (mul_nonneg (mul_nonneg rp.le hurwitz_aspect_mass_nonneg)
    (hurwitz_compact_area_envelope_nonneg _))
    (mul_nonneg (mul_nonneg (inv_pos.mpr rp).le hurwitz_aspect_mass_nonneg)
    (hurwitz_compact_area_envelope_nonneg _))

theorem hurwitz_aspect_envelope_anti {a b:ℝ} (ap:0<a) (ab:a≤b):
    hurwitzCompactAreaEnvelope b≤hurwitzCompactAreaEnvelope a:=by
  have bp:=ap.trans_le ab
  rw [hurwitzCompactAreaEnvelope,hurwitzCompactAreaEnvelope,ite_eq_left bp,ite_eq_left ap]
  exact min_le_min (Real.rpow_le_rpow_of_nonpos ap ab (by norm_num))
    (Real.rpow_le_rpow_of_nonpos ap ab (by norm_num))

theorem hurwitz_aspect_scalar_mass {q:ℝ} (qp:0<q):
    Integrable (fun x=>hurwitzCompactAreaEnvelope (q*x)) ∧
    (∫x:ℝ,hurwitzCompactAreaEnvelope (q*x))=q⁻¹*hurwitzAspectEnvelopeMass:=by
  refine ⟨(integrable_comp_mul_left_iff hurwitzCompactAreaEnvelope qp.ne').mpr
    hurwitz_compact_area_envelope_integrable,?_⟩
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr qp),smul_eq_mul];rfl

theorem hurwitz_aspect_envelope_layer {R m B:ℝ} (rp:0<R) (mn:m≠0) (b0:0≤B)
    (s:Bool) {D:Set ℝ} (dm:MeasurableSet D) (sub:D⊆hurwitzCrossDomain m s)
    {f:ℝ→ℂ} (fm:Measurable f)
    (bd:∀a∈D,‖f a‖≤B*(hurwitzCompactAreaEnvelope (a/R)*
      hurwitzCompactAreaEnvelope (hurwitzCrossPartner m s a*R))):
    IntegrableOn f D ∧ ‖∫a in D,f a‖≤B*hurwitzAspectEnvelope R m:=by
  let H:=hurwitzCompactAreaEnvelope
  let u:=H ((R/2)*|m|)
  let v:=H ((R⁻¹/2)*|m|)
  let F:=fun a:ℝ=>H (R⁻¹*a)
  let G:=fun a:ℝ=>H (R*hurwitzCrossPartner m s a)
  let P:=fun a:ℝ=>F a*u+G a*v
  have nn:=hurwitz_compact_area_envelope_nonneg
  have p0 (a:ℝ):0≤P a:=add_nonneg (mul_nonneg (nn _) (nn _)) (mul_nonneg (nn _) (nn _))
  have fi:Integrable F:=(hurwitz_aspect_scalar_mass (inv_pos.mpr rp)).1
  have fe:(∫a,F a)=R*hurwitzAspectEnvelopeMass:=by
    simpa only [inv_inv] using (hurwitz_aspect_scalar_mass (inv_pos.mpr rp)).2
  have gg:=hurwitz_aspect_scalar_mass rp
  have ge:Integrable G ∧ (∫a,G a)=R⁻¹*hurwitzAspectEnvelopeMass:=by
    let g:=fun x=>H (R*x)
    cases s
    · exact ⟨gg.1.comp_sub_right m,(integral_sub_right_eq_self g m).trans gg.2⟩
    · exact ⟨gg.1.comp_sub_left m,(integral_sub_left_eq_self g volume m).trans gg.2⟩
  have pi:Integrable P:=(fi.mul_const u).add (ge.1.mul_const v)
  have pe:(∫a,P a)=hurwitzAspectEnvelope R m:=by
    dsimp only [P]
    rw [integral_add (fi.mul_const u) (ge.1.mul_const v),integral_mul_const,integral_mul_const,fe,ge.2]
    rfl
  have cap (a:ℝ) (ha:a∈D):‖f a‖≤B*P a:=by
    apply (bd a ha).trans
    apply mul_le_mul_of_nonneg_left _ b0
    let b:=hurwitzCrossPartner m s a
    obtain ⟨ap,bp⟩:=sub ha
    have mb:|m|≤a+b:=by
      rw [abs_le]
      cases s <;> simp only [b,hurwitzCrossPartner,Bool.false_eq_true,ite_false,ite_true] at bp ⊢ <;> constructor <;> linarith
    have mp:=abs_pos.mpr mn
    rw [div_eq_inv_mul,mul_comm (hurwitzCrossPartner ..)]
    change F a*G a≤F a*u+G a*v
    rcases le_total (|m|/2) b with l|l
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (nn _) (nn _))
      apply mul_le_mul_of_nonneg_left _ (nn _)
      exact hurwitz_aspect_envelope_anti (by positivity) (show R/2*|m|≤R*b by nlinarith)
    · have a1:|m|/2≤a:=by linarith
      apply le_add_of_nonneg_of_le (mul_nonneg (nn _) (nn _))
      rw [mul_comm (F a)]
      apply mul_le_mul_of_nonneg_left _ (nn _)
      have ir:=inv_pos.mpr rp
      exact hurwitz_aspect_envelope_anti (by positivity) (show R⁻¹/2*|m|≤R⁻¹*a by nlinarith)
  have bound:∀ᵐ a:ℝ ∂volume.restrict D,‖f a‖≤B*P a:=(ae_restrict_mem dm).mono cap
  refine ⟨(pi.const_mul B).integrableOn.mono' fm.aestronglyMeasurable bound,?_⟩
  apply (norm_integral_le_of_norm_le (pi.const_mul B).integrableOn bound).trans
  rw [MeasureTheory.integral_const_mul,←pe]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral pi (.of_forall p0)) b0

theorem hurwitz_aspect_envelope_mesh {q:ℝ} (qp:0<q):
    Summable (fun n:ℕ=>hurwitzCompactAreaEnvelope (q*((n:ℝ)+1))) ∧
    (∑'n:ℕ,hurwitzCompactAreaEnvelope (q*((n:ℝ)+1)))≤q⁻¹*hurwitzAspectEnvelopeMass:=by
  let F:=fun x:ℝ=>hurwitzCompactAreaEnvelope (q*x)
  let v:=fun n:ℕ=>F ((n:ℝ)+1)
  have vs:Summable v:=by
    have a:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2):=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ)))
    apply Summable.of_nonneg_of_le (fun _=>hurwitz_compact_area_envelope_nonneg _) _
      (a.mul_left (1/q^2))
    intro n
    have p:0<q*((n:ℝ)+1):=by positivity
    rw [hurwitzCompactAreaEnvelope,ite_eq_left p]
    apply (min_le_right ..).trans_eq
    rw [Real.rpow_neg p.le,Real.rpow_two,mul_pow,Nat.cast_add,Nat.cast_one,div_mul_div_comm,one_mul,one_div]
  obtain ⟨fi,eq⟩:=hurwitz_aspect_scalar_mass qp
  have step (n:ℕ):v n≤∫x in (n:ℝ)..((n:ℝ)+1),F x:=by
    have e:v n=∫_x in (n:ℝ)..((n:ℝ)+1),v n:=by
      rw [intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
    nth_rw 1 [e]
    rw [intervalIntegral.integral_of_le (by linarith:(n:ℝ)≤n+1),
      intervalIntegral.integral_of_le (by linarith:(n:ℝ)≤n+1)]
    apply integral_mono_ae (integrableOn_const (by rw [Real.volume_Ioc];finiteness)) fi.integrableOn
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact hurwitz_aspect_envelope_anti (mul_pos qp ((Nat.cast_nonneg _).trans_lt hx.1))
      (mul_le_mul_of_nonneg_left hx.2 qp.le)
  refine ⟨vs,?_⟩
  apply le_of_tendsto vs.hasSum.tendsto_sum_nat
  apply Eventually.of_forall;intro N
  apply (Finset.sum_le_sum (fun i _=>step i)).trans
  have glue:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun n:ℕ=>(n:ℝ))
    (f:=F) (n:=N) (fun _ _=>fi.intervalIntegrable)
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at glue
  rw [glue,intervalIntegral.integral_of_le (Nat.cast_nonneg _),←eq]
  exact setIntegral_le_integral fi (.of_forall (fun _=>hurwitz_compact_area_envelope_nonneg _))

theorem hurwitz_aspect_envelope_int {q:ℝ} (qp:0<q):
    Summable (fun n:ℤ=>hurwitzCompactAreaEnvelope (q*|(n:ℝ)|)) ∧
    (∑'n:ℤ,hurwitzCompactAreaEnvelope (q*|(n:ℝ)|))≤2*(q⁻¹*hurwitzAspectEnvelopeMass):=by
  let F:=fun n:ℤ=>hurwitzCompactAreaEnvelope (q*|(n:ℝ)|)
  obtain ⟨sm,bd⟩:=hurwitz_aspect_envelope_mesh qp
  have aa (n:ℕ):|(n:ℝ)+1|=(n:ℝ)+1:=abs_of_pos (by positivity)
  have p:Summable (fun n:ℕ=>F ((n:ℤ)+1)):=by
    simpa only [F,Int.cast_add,Int.cast_natCast,Int.cast_one,aa] using sm
  have m:Summable (fun n:ℕ=>F (-((n:ℤ)+1))):=by simpa only [F,Int.cast_neg,abs_neg] using p
  have fs:Summable F:=by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · exact (summable_nat_add_iff 1).mp (by simpa using p)
    · exact (summable_nat_add_iff 1).mp (by simpa using m)
  refine ⟨fs,?_⟩
  change (∑'n:ℤ,F n)≤_
  rw [tsum_of_add_one_of_neg_add_one p m,show F 0=0 by simp [F,hurwitzCompactAreaEnvelope],add_zero,two_mul]
  apply add_le_add
  · simpa only [F,Int.cast_add,Int.cast_natCast,Int.cast_one,aa] using bd
  · simpa only [F,Int.cast_neg,abs_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,aa] using bd

theorem hurwitz_aspect_envelope_progression {R r:ℝ} (rp:0<R) (rr:0<r):
    Summable (fun n:ℤ=>hurwitzAspectEnvelope R (r*n)) ∧
    (∑'n:ℤ,hurwitzAspectEnvelope R (r*n))≤8*hurwitzAspectEnvelopeMass^2/r:=by
  let A:=hurwitzAspectEnvelopeMass
  let q:=R/2*r
  let t:=R⁻¹/2*r
  have qp:0<q:=by dsimp only [q];positivity
  have tp:0<t:=by dsimp only [t];positivity
  have a0:0≤A:=hurwitz_aspect_mass_nonneg
  obtain ⟨s,h⟩:=hurwitz_aspect_envelope_int qp
  obtain ⟨v,k⟩:=hurwitz_aspect_envelope_int tp
  let f:=fun n:ℤ=>hurwitzCompactAreaEnvelope (q*|(n:ℝ)|)
  let g:=fun n:ℤ=>hurwitzCompactAreaEnvelope (t*|(n:ℝ)|)
  have e (n:ℤ):hurwitzAspectEnvelope R (r*n)=(R*A)*f n+(R⁻¹*A)*g n:=by
    simp only [hurwitzAspectEnvelope,abs_mul,abs_of_pos rr,A,f,g,q,t,mul_assoc]
  simp_rw [e]
  have sf:Summable (fun n:ℤ=>(R*A)*f n):=s.mul_left _
  have sg:Summable (fun n:ℤ=>(R⁻¹*A)*g n):=v.mul_left _
  refine ⟨sf.add sg,?_⟩
  rw [sf.tsum_add sg,tsum_mul_left,tsum_mul_left]
  apply (add_le_add (mul_le_mul_of_nonneg_left h (by positivity:0≤R*A))
    (mul_le_mul_of_nonneg_left k (by positivity:0≤R⁻¹*A))).trans_eq
  dsimp only [A,q,t]
  field_simp;ring

open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

private theorem envelope_multiples (f:ℤ→ℝ) (r:ℕ) (rp:0<r):
    (∑'n:ℤ,if r∣n.natAbs then f n else 0)=∑'m:ℤ,f ((r:ℤ)*m):=by
  let h:=fun n:ℤ=>if r∣n.natAbs then f n else 0
  have inj:Function.Injective (fun m:ℤ=>(r:ℤ)*m):=fun a b eq=>mul_left_cancel₀ (Nat.cast_ne_zero.mpr rp.ne') eq
  have sub:Function.support h⊆range (fun m:ℤ=>(r:ℤ)*m):=by
    intro n hn
    by_contra bad
    have no:¬r∣n.natAbs:=fun u=>bad (by obtain ⟨m,eq⟩:=Int.natCast_dvd.mpr u;exact ⟨m,eq.symm⟩)
    exact hn (ite_eq_right no)
  rw [←show (∑'m:ℤ,h ((r:ℤ)*m))=∑'n:ℤ,h n from inj.tsum_eq sub]
  apply tsum_congr;intro m
  exact ite_eq_left (Int.natCast_dvd.mp (dvd_mul_right (r:ℤ) m))

private theorem divisor_harmonic {k T:ℕ} (kp:0<k) (kt:k≤T):
    (∑d∈k.divisors,(d:ℝ)⁻¹)≤1+log T:=by
  have sub:k.divisors⊆Finset.Icc 1 T:=by
    intro d hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)).trans kt⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans (harmonic_sum_bound T)

private theorem density_envelope {R:ℝ} (rp:0<R) {k l T:ℕ} (kp:0<k) (lp:0<l) (kt:k≤T) (lt:l≤T):
    let v:=fun n:ℤ=>hurwitzDeterminantDensity n.natAbs k l*hurwitzAspectEnvelope R n
    Summable v ∧ (∑'n:ℤ,v n)≤8*hurwitzAspectEnvelopeMass^2*(1+log T)^2:=by
  intro v
  let f:=fun n:ℤ=>hurwitzAspectEnvelope R n
  have fs:Summable f:=by simpa only [f,one_mul] using (hurwitz_aspect_envelope_progression rp zero_lt_one).1
  let g:=fun d e:ℕ=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let j:=fun d e (n:ℤ)=>if r d e∣n.natAbs then f n else 0
  let u:=fun d e n=>(g d e:ℝ)*j d e n
  have us (d e:ℕ):Summable (u d e):=by
    have h:j d e=({n:ℤ|r d e∣n.natAbs}).indicator f:=by
      funext n;by_cases a:r d e∣n.natAbs <;> simp [j,a,Set.indicator]
    have js:Summable (j d e):=by rw [h];exact fs.indicator _
    exact js.mul_left _
  let a:=fun n:ℤ=>∑d∈k.divisors,∑e∈l.divisors,u d e n
  have su:Summable a:=summable_sum (fun d _=>summable_sum (fun e _=>us d e))
  have mu (d:ℕ):|(ArithmeticFunction.moebius d:ℝ)|≤1:=by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have vu (n:ℤ):v n≤a n:=by
    dsimp only [v,a,hurwitzDeterminantDensity]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro d _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro e _
    change (if r d e∣n.natAbs then (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*(g d e:ℝ) else 0)*f n≤_
    by_cases div:r d e∣n.natAbs
    · simp only [u,j,ite_eq_left div]
      have q:(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)≤1:=by
        apply (le_abs_self _).trans;rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mu d)).trans (mu e)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) q)
        (hurwitz_aspect_envelope_nonneg rp _)
    · simp only [u,j,ite_eq_right div,zero_mul,mul_zero,le_refl]
  have sv:Summable v:=Summable.of_nonneg_of_le
    (fun n=>mul_nonneg (hurwitz_determinant_density_nonneg ..) (hurwitz_aspect_envelope_nonneg rp _)) vu su
  refine ⟨sv,(sv.tsum_le_tsum vu su).trans ?_⟩
  let A:=8*hurwitzAspectEnvelopeMass^2
  have a0:0≤A:=by dsimp only [A];positivity
  have block (d:ℕ) (hd:d∈k.divisors) (e:ℕ) (he:e∈l.divisors):
      (∑'n:ℤ,u d e n)≤A*(d:ℝ)⁻¹*(e:ℝ)⁻¹:=by
    have dp:=Nat.pos_of_mem_divisors hd
    have ep:=Nat.pos_of_mem_divisors he
    have gp:0<g d e:=Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) dp)
    have rd:0<r d e:=Nat.mul_pos (Nat.mul_pos dp ep) gp
    dsimp only [u,j]
    rw [tsum_mul_left,envelope_multiples f _ rd]
    simp only [f,Int.cast_mul,Int.cast_natCast]
    apply (mul_le_mul_of_nonneg_left (hurwitz_aspect_envelope_progression rp (Nat.cast_pos.mpr rd)).2
      (Nat.cast_nonneg (g d e))).trans_eq
    dsimp only [A,r]
    push_cast;field_simp
  dsimp only [a]
  rw [Summable.tsum_finsetSum (fun d _=>summable_sum (fun e _=>us d e))]
  have layer (d:ℕ) (hd:d∈k.divisors):
      (∑'n:ℤ,∑e∈l.divisors,u d e n)≤A*(d:ℝ)⁻¹*(∑e∈l.divisors,(e:ℝ)⁻¹):=by
    rw [Summable.tsum_finsetSum (fun e _=>us d e),Finset.mul_sum]
    exact Finset.sum_le_sum (block d hd)
  apply (Finset.sum_le_sum layer).trans
  rw [←Finset.sum_mul,←Finset.mul_sum,mul_assoc,pow_two (1+log T)]
  apply mul_le_mul_of_nonneg_left _ a0
  exact mul_le_mul (divisor_harmonic kp kt) (divisor_harmonic lp lt) (Finset.sum_nonneg (fun _ _=>by positivity))
    (le_trans (Finset.sum_nonneg (fun _ _=>by positivity)) (divisor_harmonic kp kt))

theorem hurwitz_aspect_envelope_fixed {R:ℝ} (rp:0<R) {k l T:ℕ} (kp:0<k) (lp:0<l) (kt:k≤T) (lt:l≤T):
    let f:=fun n:ℤ=>‖hurwitzFixedChordFactor k l n‖*hurwitzAspectEnvelope R n
    Summable f ∧ (∑'n:ℤ,f n)≤8*hurwitzAspectEnvelopeMass^2*(1+log T)^2*(k:ℝ)⁻¹*(l:ℝ)⁻¹:=by
  intro f
  obtain ⟨hs,bd⟩:=density_envelope rp kp lp kt lt
  let v:=fun n:ℤ=>hurwitzDeterminantDensity n.natAbs k l*hurwitzAspectEnvelope R n
  have e:f=fun n:ℤ=>v n*((k:ℝ)⁻¹*(l:ℝ)⁻¹):=by
    funext n
    dsimp only [f,v,hurwitzFixedChordFactor]
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hurwitz_determinant_density_nonneg ..),div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e]
  refine ⟨hs.mul_right _,?_⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right bd (by positivity:0≤(k:ℝ)⁻¹*(l:ℝ)⁻¹)).trans_eq (by ring)

theorem hurwitz_aspect_envelope_total {T:ℕ} :
    (∑k∈Finset.Ioc 0 T,∑l∈Finset.Ioc 0 T,∑'n:ℤ,‖hurwitzFixedChordFactor k l n‖*
      hurwitzAspectEnvelope ((l:ℝ)/k) n)≤8*hurwitzAspectEnvelopeMass^2*(1+log T)^4:=by
  let M:=8*hurwitzAspectEnvelopeMass^2
  let L:=1+log T
  have m0:0≤M:=by dsimp only [M];positivity
  have harm:(∑k∈Finset.Ioc 0 T,(k:ℝ)⁻¹)≤L:=by
    rw [show Finset.Ioc 0 T=Finset.Icc 1 T by ext i;rw [Finset.mem_Ioc,Finset.mem_Icc];omega]
    exact harmonic_sum_bound T
  have h0:0≤L:=(Finset.sum_nonneg (fun _ _=>by positivity)).trans harm
  have b (k:ℕ) (hk:k∈Finset.Ioc 0 T) (l:ℕ) (hl:l∈Finset.Ioc 0 T):
      (∑'n:ℤ,‖hurwitzFixedChordFactor k l n‖*hurwitzAspectEnvelope ((l:ℝ)/k) n)≤M*L^2*(k:ℝ)⁻¹*(l:ℝ)⁻¹:=by
    obtain ⟨kp,kt⟩:=Finset.mem_Ioc.mp hk
    obtain ⟨lp,lt⟩:=Finset.mem_Ioc.mp hl
    exact (hurwitz_aspect_envelope_fixed (div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)) kp lp kt lt).2
  apply (Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (b k hk))).trans
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,←Finset.mul_sum,mul_assoc (M*L^2)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul harm harm (Finset.sum_nonneg (fun _ _=>by positivity)) h0)
    (by positivity:0≤M*L^2)).trans_eq
  change M*L^2*(L*L)=M*L^4
  ring

theorem hurwitz_aspect_stair_layers :
    ∃B:ℝ,0≤B ∧ ∀{p k l:ℕ},0<p→0<k→0<l→∀{n:ℤ},n≠0→∀s w z:Bool,
    let R:=(l:ℝ)/k
    let E:=(k:ℝ)*l/p
    let W:=fun a:ℝ=>hurwitzAspectStairProfile p k w ((p:ℝ)*a/l)*
      conj (hurwitzAspectStairProfile p l z ((p:ℝ)*hurwitzCrossPartner n s a/k))
    IntegrableOn W (hurwitzAspectDirectedDomain E n s) ∧
    ‖hurwitzAspectStairLayer p k l n s w z‖≤B*hurwitzAspectEnvelope R n ∧
    ‖hurwitzAspectDirectedLayer R E n s w z‖≤B*hurwitzAspectEnvelope R n ∧
    ‖hurwitzAspectStairLayer p k l n s w z-hurwitzAspectDirectedLayer R E n s w z‖≤
      2*B*(p:ℝ)^(-(1/8):ℝ)*hurwitzAspectEnvelope R n:=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_stair_profile
  refine ⟨C*C,by positivity,?_⟩
  intro p k l pp kp lp n nz s w z R E W
  let D:=hurwitzAspectDirectedDomain E n s
  let b:=hurwitzCrossPartner n s
  let g:=fun a=>hurwitzCrossChordTest R n a s w z
  let q:=(p:ℝ)^(-(1/8):ℝ)
  let V:=fun a=>hurwitzCompactAreaEnvelope (a/R)*hurwitzCompactAreaEnvelope (b a*R)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have nr:(n:ℝ)≠0:=by exact_mod_cast nz
  have rp:0<R:=div_pos lr kr
  have dm:MeasurableSet D:=hurwitz_aspect_directed_meas ..
  have sub:D⊆hurwitzCrossDomain n s:=inter_subset_left
  have bm:Measurable b:=by
    dsimp only [b];cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  have wm:Measurable W:=by
    let left:=hurwitz_aspect_stair_meas p k w
    let right:=hurwitz_aspect_stair_meas p l z
    exact (left.comp (by fun_prop:Measurable (fun a:ℝ=>(p:ℝ)*a/l))).mul
      (Complex.continuous_conj.measurable.comp (right.comp (by fun_prop:Measurable (fun a:ℝ=>(p:ℝ)*b a/k))))
  have gm:Measurable g:=by
    exact ((hurwitz_signed_profile_measurable w).comp (by fun_prop:Measurable (fun a:ℝ=>a/R))).mul
      (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp
        (by fun_prop:Measurable (fun a:ℝ=>b a*R))))
  have bd (a:ℝ) (ha:a∈D):
      ‖W a‖≤C*C*V a ∧ ‖g a‖≤C*C*V a ∧ ‖W a-g a‖≤2*(C*C)*q*V a:=by
    let u:=(p:ℝ)*a/l
    let v:=(p:ℝ)*b a/k
    let x:=a/R
    let y:=b a*R
    have ku:(k:ℝ)<u:=by
      have h:=(div_lt_iff₀ pr).mp (show (k:ℝ)*l/p<a from ha.2.1)
      exact (lt_div_iff₀ lr).mpr (by linarith)
    have lv:(l:ℝ)<v:=by
      have h:=(div_lt_iff₀ pr).mp (show (k:ℝ)*l/p<b a from ha.2.2)
      exact (lt_div_iff₀ kr).mpr (by linarith)
    have xu:(k:ℝ)*u/p=x:=by dsimp only [u,x,R];field_simp <;> ring
    have yv:(l:ℝ)*v/p=y:=by dsimp only [v,y,R];field_simp <;> ring
    obtain ⟨s1,t1,d1⟩:=H pp kp w ku
    obtain ⟨s2,t2,d2⟩:=H pp lp z lv
    rw [xu] at s1 t1 d1
    rw [yv] at s2 t2 d2
    have hx:=hurwitz_compact_area_envelope_nonneg x
    have hy:=hurwitz_compact_area_envelope_nonneg y
    let f₁:=hurwitzAspectStairProfile p k w u
    let f₂:=hurwitzAspectStairProfile p l z v
    let g₁:=hurwitzNormalizedSignedProfile w x
    let g₂:=hurwitzNormalizedSignedProfile z y
    change ‖f₁*conj f₂‖≤C*C*V a ∧ ‖g₁*conj g₂‖≤C*C*V a ∧ ‖f₁*conj f₂-g₁*conj g₂‖≤2*(C*C)*q*V a
    have ve:V a=hurwitzCompactAreaEnvelope x*hurwitzCompactAreaEnvelope y:=rfl
    rw [ve,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    refine ⟨(mul_le_mul s1 s2 (norm_nonneg _) (by positivity)).trans_eq (by ring),
      (mul_le_mul t1 t2 (norm_nonneg _) (by positivity)).trans_eq (by ring),?_⟩
    rw [show f₁*conj f₂-g₁*conj g₂=(f₁-g₁)*conj f₂+g₁*conj (f₂-g₂) by rw [map_sub];ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact (add_le_add (mul_le_mul d1 s2 (norm_nonneg _) (by positivity))
      (mul_le_mul t1 d2 (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [q];ring)
  obtain ⟨wi,wc⟩:=hurwitz_aspect_envelope_layer rp nr (by positivity:0≤C*C) s dm sub wm (fun a ha=>(bd a ha).1)
  obtain ⟨gi,gc⟩:=hurwitz_aspect_envelope_layer rp nr (by positivity:0≤C*C) s dm sub gm (fun a ha=>(bd a ha).2.1)
  refine ⟨wi,wc,gc,?_⟩
  change ‖(∫a in D,W a)-(∫a in D,g a)‖≤_
  rw [←integral_sub wi gi]
  exact (hurwitz_aspect_envelope_layer rp nr (by dsimp only [q];positivity:0≤2*(C*C)*q)
    s dm sub (wm.sub gm) (fun a ha=>(bd a ha).2.2)).2

noncomputable def hurwitzAspectStairError (p k l:ℕ) (n:ℤ) (s w z:Bool):ℂ:=
  if n=0 then 0 else hurwitzFixedChordFactor k l n*
    (hurwitzAspectStairLayer p k l n s w z-
      hurwitzAspectDirectedLayer ((l:ℝ)/k) ((k:ℝ)*l/p) n s w z)

theorem hurwitz_aspect_stair_summable {p k l:ℕ} (pp:0<p) (kp:0<k) (lp:0<l) (s w z:Bool):
    Summable (fun n:ℤ=>‖if n=0 then 0 else hurwitzFixedChordFactor k l n*hurwitzAspectStairLayer p k l n s w z‖) ∧
    Summable (fun n:ℤ=>‖if n=0 then 0 else hurwitzFixedChordFactor k l n*
      hurwitzAspectDirectedLayer ((l:ℝ)/k) ((k:ℝ)*l/p) n s w z‖):=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_stair_layers
  let R:=(l:ℝ)/k
  let E:=(k:ℝ)*l/p
  have rp:0<R:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
  have su:=(hurwitz_aspect_envelope_fixed rp kp lp (le_max_left k l) (le_max_right k l)).1
  have bound (f:ℤ→ℂ) (h:∀{n:ℤ},n≠0→‖f n‖≤B*hurwitzAspectEnvelope R n):
      Summable (fun n:ℤ=>‖if n=0 then 0 else hurwitzFixedChordFactor k l n*f n‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (su.mul_left B)
    intro n;by_cases nz:n=0
    · simp [nz,hurwitz_aspect_envelope_zero]
    rw [ite_eq_right nz,norm_mul]
    exact (mul_le_mul_of_nonneg_left (h nz) (norm_nonneg _)).trans_eq (by ring)
  exact ⟨bound (fun n=>hurwitzAspectStairLayer p k l n s w z) (fun nz=>(H pp kp lp nz s w z).2.1),
    bound (fun n=>hurwitzAspectDirectedLayer R E n s w z) (fun nz=>(H pp kp lp nz s w z).2.2.1)⟩

theorem hurwitz_aspect_stair_total :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},0<p→∀s w z:Bool,
    (∑k∈Finset.Ioc 0 T,∑l∈Finset.Ioc 0 T,∑'n:ℤ,‖hurwitzAspectStairError p k l n s w z‖)≤
      C*(p:ℝ)^(-(1/8):ℝ)*(1+log T)^4:=by
  obtain ⟨B,b0,H⟩:=hurwitz_aspect_stair_layers
  let M:=8*hurwitzAspectEnvelopeMass^2
  have mp:0≤M:=by dsimp only [M];positivity
  refine ⟨2*B*M,by positivity,?_⟩
  intro p T pp s w z
  let A:=2*B*(p:ℝ)^(-(1/8):ℝ)
  have a0:0≤A:=by dsimp only [A];positivity
  have est (k:ℕ) (hk:k∈Finset.Ioc 0 T) (l:ℕ) (hl:l∈Finset.Ioc 0 T):
      (∑'n:ℤ,‖hurwitzAspectStairError p k l n s w z‖)≤
      A*(∑'n:ℤ,‖hurwitzFixedChordFactor k l n‖*hurwitzAspectEnvelope ((l:ℝ)/k) n):=by
    obtain ⟨kp,kt⟩:=Finset.mem_Ioc.mp hk
    obtain ⟨lp,lt⟩:=Finset.mem_Ioc.mp hl
    have rp:0<(l:ℝ)/k:=div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)
    have su:=(hurwitz_aspect_envelope_fixed rp kp lp kt lt).1
    have bd (n:ℤ):‖hurwitzAspectStairError p k l n s w z‖≤
        A*(‖hurwitzFixedChordFactor k l n‖*hurwitzAspectEnvelope ((l:ℝ)/k) n):=by
      by_cases nz:n=0
      · simp [hurwitzAspectStairError,nz,hurwitz_aspect_envelope_zero]
      rw [hurwitzAspectStairError,ite_eq_right nz,norm_mul]
      exact (mul_le_mul_of_nonneg_left (H pp kp lp nz s w z).2.2.2 (norm_nonneg _)).trans_eq
        (by dsimp only [A];ring)
    have t:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) bd (su.mul_left A)
    rw [←tsum_mul_left]
    exact t.tsum_le_tsum bd (su.mul_left A)
  apply (Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (est k hk))).trans
  simp_rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hurwitz_aspect_envelope_total (T:=T)) a0).trans_eq
    (by dsimp only [A,M];ring)

end YoungWu

open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzAspectAxisInterval (E y:ℝ) (s:Bool):Set ℝ:=
  if s then Ioc E (y/2) else Ioi E

noncomputable def hurwitzAspectPartner (y:ℝ) (s:Bool) (a:ℝ):ℝ:=
  if s then y-a else y+a

noncomputable def hurwitzAspectAxisTest (R y:ℝ) (s w z:Bool) (a:ℝ):ℂ:=
  hurwitzNormalizedSignedProfile w (a/R)*conj (hurwitzNormalizedSignedProfile z (hurwitzAspectPartner y s a*R))

noncomputable def hurwitzAspectAxis (R E y:ℝ) (s w z:Bool):ℂ:=
  ∫a in hurwitzAspectAxisInterval E y s,hurwitzAspectAxisTest R y s w z a

theorem hurwitz_aspect_axis_meas (E y:ℝ) (s:Bool):MeasurableSet (hurwitzAspectAxisInterval E y s):=by
  cases s
  · exact measurableSet_Ioi
  · exact measurableSet_Ioc

theorem hurwitz_aspect_axis_pos {E y a:ℝ} {s:Bool} (_e0:0≤E) (y0:0≤y) (ha:a∈hurwitzAspectAxisInterval E y s):
    E<a ∧ a≤hurwitzAspectPartner y s a:=by
  cases s
  · change E<a at ha
    exact ⟨ha,by change a≤y+a;linarith⟩
  · obtain ⟨l,h⟩:a∈Ioc E (y/2):=ha
    exact ⟨l,by change a≤y-a;linarith⟩

private theorem axis_data {R:ℝ} (rp:0<R) :
    ∃C:ℝ,0≤C ∧ ∀{E y:ℝ},0≤E→0<y→∀s w z:Bool,
    IntegrableOn (hurwitzAspectAxisTest R y s w z) (hurwitzAspectAxisInterval E y s) ∧
    (∫a in hurwitzAspectAxisInterval E y s,‖hurwitzAspectAxisTest R y s w z a‖)≤C/y^2:=by
  obtain ⟨C,c0,H⟩:=hurwitz_cross_section_L1 (lt_min rp (inv_pos.mpr rp))
  refine ⟨C,c0,?_⟩
  intro E y e0 yp s w z
  let m:=if s then y else -y
  have ma:|m|=y:=by dsimp only [m];split <;> simp [abs_of_pos yp]
  have mn:m≠0:=abs_pos.mp (ma.symm ▸ yp)
  have e (a:ℝ):hurwitzCrossPartner m s a=hurwitzAspectPartner y s a:=by
    cases s <;> simp [m,hurwitzCrossPartner,hurwitzAspectPartner,add_comm]
  have sub:hurwitzAspectAxisInterval E y s⊆hurwitzCrossDomain m s:=by
    intro a h
    obtain ⟨l,u⟩:=hurwitz_aspect_axis_pos e0 yp.le h
    exact ⟨e0.trans_lt l,(e a).symm ▸ (e0.trans_lt l).trans_le u⟩
  have hz:=H (min_le_left ..) (min_le_right ..) mn s w z _ (hurwitz_aspect_axis_meas ..) sub
  simp only [hurwitzCrossChordTest,e,ma] at hz
  exact hz

theorem hurwitz_aspect_axis_integrable {R E y:ℝ} (rp:0<R) (e0:0≤E) (yp:0<y) (s w z:Bool):
    IntegrableOn (hurwitzAspectAxisTest R y s w z) (hurwitzAspectAxisInterval E y s):=by
  obtain ⟨_,_,H⟩:=axis_data rp
  exact (H e0 yp s w z).1

theorem hurwitz_aspect_axis_summable {R E r:ℝ} (rp:0<R) (e0:0≤E) (rr:0<r) (s w z:Bool):
    Summable (fun n:ℕ=>‖hurwitzAspectAxis R E (r*((n:ℝ)+1)) s w z‖):=by
  obtain ⟨C,c0,H⟩:=axis_data rp
  have u:Summable (fun n:ℕ=>1/((n+1:ℕ):ℝ)^2):=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num:1<(2:ℕ)))
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (u.mul_left (C/r^2))
  intro n
  apply (norm_integral_le_integral_norm _).trans
  apply (H e0 (by positivity:0<r*((n:ℝ)+1)) s w z).2.trans_eq
  rw [mul_pow,Nat.cast_add,Nat.cast_one,div_mul_div_comm,mul_one]

theorem hurwitz_aspect_directed_summable {R E:ℝ} (rp:0<R) (s w z:Bool):
    Summable (fun n:ℤ=>‖if n=0 then (0:ℂ) else hurwitzAspectDirectedLayer R E n s w z‖):=by
  obtain ⟨C,_,H⟩:=hurwitz_cross_section_L1 (lt_min rp (inv_pos.mpr rp))
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _
    ((Real.summable_one_div_int_pow.mpr (by norm_num:1<(2:ℕ))).mul_left C)
  intro n
  by_cases n0:n=0
  · simp [n0]
  rw [ite_eq_right n0]
  apply (norm_integral_le_integral_norm _).trans
  have h:=H (min_le_left ..) (min_le_right ..) (by exact_mod_cast n0:(n:ℝ)≠0) s w z
    _ (hurwitz_aspect_directed_meas E n s) inter_subset_left
  simpa only [sq_abs,mul_one_div] using h.2

private theorem axis_reflect {R y E:ℝ} (s w z:Bool):
    (∫a in (if s then Ioo (y/2) (y-E) else Ioi (y+E)),hurwitzCrossChordTest R y a s w z)=
      conj (hurwitzAspectAxis R⁻¹ E y s z w):=by
  let f:=fun a=>hurwitzCrossChordTest R y a s w z
  let g:=fun a=>conj (hurwitzAspectAxisTest R⁻¹ y s z w a)
  let I:=if s then Ioo (y/2) (y-E) else Ioi (y+E)
  let J:=if s then Ioo E (y/2) else Ioi E
  have im:MeasurableSet I:=by dsimp only [I];split <;> measurability
  have jm:MeasurableSet J:=by dsimp only [J];split <;> measurability
  have eq (x:ℝ):x∈J ↔ hurwitzAspectPartner y s x∈I:=by
    cases s <;> simp only [J,I,hurwitzAspectPartner,Bool.false_eq_true,ite_true,ite_false,mem_Ioi,mem_Ioo] <;> constructor
    · intro h;linarith
    · intro h;linarith
    · rintro ⟨a,b⟩;constructor <;> linarith
    · rintro ⟨a,b⟩;constructor <;> linarith
  have pt (x:ℝ):g x=f (hurwitzAspectPartner y s x):=by
    have inv:hurwitzCrossPartner y s (hurwitzAspectPartner y s x)=x:=by
      cases s <;> simp [hurwitzCrossPartner,hurwitzAspectPartner]
    simp only [g,f,hurwitzAspectAxisTest,hurwitzCrossChordTest,inv,map_mul,starRingEnd_self_apply,
      div_eq_mul_inv,inv_inv]
    ring
  have tr:(∫a,I.indicator f a)=(∫x,I.indicator f (hurwitzAspectPartner y s x)):=by
    cases s
    · change (∫a,I.indicator f a)=(∫x,I.indicator f (y+x))
      simp_rw [add_comm y]
      exact (integral_add_right_eq_self (I.indicator f) y).symm
    · exact (integral_sub_left_eq_self (I.indicator f) volume y).symm
  have jj:conj (hurwitzAspectAxis R⁻¹ E y s z w)=∫x in J,g x:=by
    rw [hurwitzAspectAxis,←integral_conj]
    cases s
    · rfl
    · exact integral_Ioc_eq_integral_Ioo
  rw [jj]
  change (∫a in I,f a)=_
  rw [←integral_indicator im,←integral_indicator jm,tr]
  apply integral_congr_ae;filter_upwards with x
  by_cases hx:x∈J
  · rw [indicator_of_mem hx,indicator_of_mem ((eq x).mp hx),pt]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt (eq x).mpr hx)]

set_option maxHeartbeats 600000 in
theorem hurwitz_aspect_directed_branches {R E y:ℝ} (rp:0<R) (e0:0≤E) (yp:0<y) (s w z:Bool):
    hurwitzAspectDirectedLayer R E y s w z+hurwitzAspectDirectedLayer R E (-y) s w z=
      hurwitzAspectAxis R E y s w z+conj (hurwitzAspectAxis R⁻¹ E y s z w):=by
  cases s
  · have p:hurwitzAspectDirectedDomain E y false=Ioi (y+E):=by
      ext a
      change ((0<a ∧ 0<a-y) ∧ E<a ∧ E<a-y) ↔ y+E<a
      constructor
      · rintro ⟨_,_,v⟩;linarith
      · intro h;exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    have m:hurwitzAspectDirectedDomain E (-y) false=Ioi E:=by
      ext a
      change ((0<a ∧ 0<a- -y) ∧ E<a ∧ E<a- -y) ↔ E<a
      constructor
      · rintro ⟨_,v,_⟩;exact v
      · intro h;exact ⟨⟨by linarith,by linarith⟩,h,by linarith⟩
    rw [hurwitzAspectDirectedLayer,hurwitzAspectDirectedLayer,p,m,add_comm]
    refine congrArg₂ (·+·) ?_ ?_
    · change (∫a in Ioi E,hurwitzCrossChordTest R (-y) a false w z)=(∫a in Ioi E,hurwitzAspectAxisTest R y false w z a)
      apply setIntegral_congr_fun measurableSet_Ioi;intro a _
      simp only [hurwitzCrossChordTest,hurwitzAspectAxisTest,hurwitzCrossPartner,hurwitzAspectPartner,
        Bool.false_eq_true,ite_false,sub_neg_eq_add,add_comm a y]
    · exact axis_reflect false w z
  · have p:hurwitzAspectDirectedDomain E y true=Ioo E (y-E):=by
      ext a
      change ((0<a ∧ 0<y-a) ∧ E<a ∧ E<y-a) ↔ (E<a ∧ a<y-E)
      constructor
      · rintro ⟨_,u,v⟩;exact ⟨u,by linarith⟩
      · rintro ⟨u,v⟩;exact ⟨⟨by linarith,by linarith⟩,u,by linarith⟩
    have m:hurwitzAspectDirectedDomain E (-y) true=∅:=by
      ext a
      change ((0<a ∧ 0< -y-a) ∧ E<a ∧ E< -y-a) ↔ False
      constructor
      · rintro ⟨⟨u,v⟩,_⟩;linarith
      · intro h;exact h.elim
    rw [hurwitzAspectDirectedLayer,hurwitzAspectDirectedLayer,p,m,setIntegral_empty,add_zero]
    by_cases lo:E<y/2
    · have sep:Disjoint (Ioc E (y/2)) (Ioo (y/2) (y-E)):=by
        exact disjoint_left.mpr fun _ hx hy=>not_lt.mpr hx.2 hy.1
      have un:Ioo E (y-E)=Ioc E (y/2) ∪ Ioo (y/2) (y-E):=by
        ext a;simp only [mem_Ioo,mem_union,mem_Ioc]
        constructor
        · rintro ⟨u,v⟩
          rcases le_or_gt a (y/2) with h|h
          · exact Or.inl ⟨u,h⟩
          · exact Or.inr ⟨h,v⟩
        · rintro (⟨u,v⟩|⟨u,v⟩) <;> exact ⟨by linarith,by linarith⟩
      obtain ⟨_,_,H⟩:=hurwitz_cross_section_L1 (lt_min rp (inv_pos.mpr rp))
      have fi:IntegrableOn (fun a=>hurwitzCrossChordTest R y a true w z) (Ioo E (y-E)):=
        (H (min_le_left ..) (min_le_right ..) yp.ne' true w z _ measurableSet_Ioo (by
          intro a ha;exact ⟨e0.trans_lt ha.1,by change 0<y-a;linarith [ha.2]⟩)).1
      rw [un] at fi ⊢
      rw [setIntegral_union sep measurableSet_Ioo (fi.mono_set subset_union_left) (fi.mono_set subset_union_right)]
      exact congrArg ((∫a in Ioc E (y/2),hurwitzCrossChordTest R y a true w z)+·) (axis_reflect (R:=R) (E:=E) (y:=y) true w z)
    · have h:y-E≤E:=by linarith
      simp only [Ioo_eq_empty_of_le h,setIntegral_empty,hurwitzAspectAxis,hurwitzAspectAxisInterval,ite_true,
        Ioc_eq_empty_of_le (le_of_not_gt lo),map_zero,add_zero]

end YoungWu
end

-- AspectGainStairBase
section
open Real MeasureTheory Set
open scoped ComplexConjugate Classical
namespace YoungWu
open private harmonic_sum_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzAspectStairIntegral (p k:ℕ) (w:Bool):ℂ:=
  ∫h in Ioc (k:ℝ) ((p:ℝ)^2),hurwitzAspectStairProfile p k w h

noncomputable def hurwitzAspectStairIndependent (p k l:ℕ) (w z:Bool):ℂ:=
  ((k.totient:ℂ)/k)*((l.totient:ℂ)/l)*
    (hurwitzAspectStairIntegral p k w*conj (hurwitzAspectStairIntegral p l z))/(p:ℂ)^2

noncomputable def hurwitzAspectStairPair (p k l:ℕ) (w z:Bool):ℂ:=
  (∑n∈hurwitzCompactLevels (p^3),hurwitzFixedChordFactor k l n*
    hurwitzAspectStairLayer p k l n (w.xor z) w z)-hurwitzAspectStairIndependent p k l w z

theorem hurwitz_aspect_stair_integral_open (p k:ℕ) (w:Bool):
    hurwitzAspectStairIntegral p k w=∫h in Ioi (k:ℝ),hurwitzAspectStairProfile p k w h:=by
  rw [hurwitzAspectStairIntegral,←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae;filter_upwards with h
  by_cases s:(k:ℝ)<h
  · by_cases t:h≤(p:ℝ)^2
    · rw [indicator_of_mem (show h∈Ioc (k:ℝ) ((p:ℝ)^2) from ⟨s,t⟩),
        indicator_of_mem (show h∈Ioi (k:ℝ) from s)]
    · rw [indicator_of_notMem (show h∉Ioc (k:ℝ) ((p:ℝ)^2) from fun a=>t a.2),
        indicator_of_mem (show h∈Ioi (k:ℝ) from s),hurwitzAspectStairProfile,ite_eq_right t]
  · rw [indicator_of_notMem (show h∉Ioc (k:ℝ) ((p:ℝ)^2) from fun a=>s a.1),
      indicator_of_notMem (show h∉Ioi (k:ℝ) from s)]

noncomputable def hurwitzAspectScaledStair (p k:ℕ) (w:Bool):ℂ:=
  ((k:ℂ)/p)*hurwitzAspectStairIntegral p k w

theorem hurwitz_aspect_stair_integral_control :
    ∃C:ℝ,0≤C ∧ ∀{p k:ℕ},0<p→0<k→∀w:Bool,
    IntegrableOn (hurwitzAspectStairProfile p k w) (Ioi (k:ℝ)) ∧
    ‖hurwitzAspectScaledStair p k w‖≤C ∧ ‖hurwitzAspectProfileTail w ((k:ℝ)^2/p)‖≤C ∧
    ‖hurwitzAspectScaledStair p k w-hurwitzAspectProfileTail w ((k:ℝ)^2/p)‖≤C*(p:ℝ)^(-(1/8):ℝ):=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_stair_profile
  refine ⟨C*hurwitzAspectEnvelopeMass,mul_nonneg c0 hurwitz_aspect_mass_nonneg,?_⟩
  intro p k pp kp w
  let q:=(k:ℝ)/p
  have qp:0<q:=div_pos (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr pp)
  let I:=Ioi (k:ℝ)
  let f:=hurwitzAspectStairProfile p k w
  let g:=fun h:ℝ=>hurwitzNormalizedSignedProfile w (q*h)
  let v:=fun h:ℝ=>hurwitzCompactAreaEnvelope (q*h)
  have fm:Measurable f:=hurwitz_aspect_stair_meas p k w
  have gm:Measurable g:=(hurwitz_signed_profile_measurable w).comp (by fun_prop)
  obtain ⟨vi,ve⟩:=hurwitz_aspect_scalar_mass qp
  have est {B:ℝ} (b0:0≤B) {F:ℝ→ℂ} (me:Measurable F)
      (cap:∀h∈I,‖F h‖≤B*v h):
      IntegrableOn F I ∧ ‖(q:ℂ)*(∫h in I,F h)‖≤B*hurwitzAspectEnvelopeMass:=by
    have bd:∀ᵐ h ∂volume.restrict I,‖F h‖≤B*v h:=(ae_restrict_mem measurableSet_Ioi).mono cap
    refine ⟨(vi.const_mul B).integrableOn.mono' me.aestronglyMeasurable bd,?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos qp]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (vi.const_mul B).integrableOn bd) qp.le).trans
    rw [MeasureTheory.integral_const_mul]
    have l:=setIntegral_le_integral (s:=I) vi (.of_forall (fun _=>hurwitz_compact_area_envelope_nonneg _))
    rw [ve] at l
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l b0) qp.le).trans_eq
    field_simp
  have cost (h:ℝ) (hh:h∈I):‖f h‖≤C*v h ∧ ‖g h‖≤C*v h ∧
      ‖f h-g h‖≤C*(p:ℝ)^(-(1/8):ℝ)*v h:=by
    dsimp only [g,v,q];rw [div_mul_eq_mul_div];exact H pp kp w hh
  obtain ⟨fi,fb⟩:=est c0 fm (fun h hh=>(cost h hh).1)
  obtain ⟨gi,gb⟩:=est c0 gm (fun h hh=>(cost h hh).2.1)
  have ei:=est (by positivity:0≤C*(p:ℝ)^(-(1/8):ℝ)) (fm.sub gm) (fun h hh=>(cost h hh).2.2)
  have fe:hurwitzAspectScaledStair p k w=(q:ℂ)*(∫h in I,f h):=by
    rw [hurwitzAspectScaledStair,hurwitz_aspect_stair_integral_open]
    dsimp only [q];rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have ge:hurwitzAspectProfileTail w ((k:ℝ)^2/p)=(q:ℂ)*(∫h in I,g h):=by
    dsimp only [I,g]
    rw [integral_comp_mul_left_Ioi _ (k:ℝ) qp,Complex.real_smul,
      show q*(k:ℝ)=(k:ℝ)^2/p by dsimp only [q];ring,Complex.ofReal_inv,←mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast qp.ne':(q:ℂ)≠0),one_mul]
    rfl
  rw [fe,ge,←mul_sub,←integral_sub fi gi]
  exact ⟨fi,fb,gb,ei.2.trans_eq (by ring)⟩

noncomputable def hurwitzAspectIndependent (p k l:ℕ) (w z:Bool):ℂ:=
  ((k.totient:ℂ)/(k:ℂ)^2)*((l.totient:ℂ)/(l:ℂ)^2)*
    (hurwitzAspectProfileTail w ((k:ℝ)^2/p)*conj (hurwitzAspectProfileTail z ((l:ℝ)^2/p)))

theorem hurwitz_aspect_stair_independent_pair :
    ∃C:ℝ,0≤C ∧ ∀{p k l:ℕ},0<p→0<k→0<l→∀w z:Bool,
    ‖hurwitzAspectStairIndependent p k l w z-hurwitzAspectIndependent p k l w z‖≤
      C*(p:ℝ)^(-(1/8):ℝ)*(k:ℝ)⁻¹*(l:ℝ)⁻¹:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_stair_integral_control
  refine ⟨2*A^2,by positivity,?_⟩
  intro p k l pp kp lp w z
  let P:=fun k:ℕ=>(k.totient:ℂ)/(k:ℂ)^2
  let S:=hurwitzAspectScaledStair p k w
  let U:=hurwitzAspectScaledStair p l z
  let M:=hurwitzAspectProfileTail w ((k:ℝ)^2/p)
  let N:=hurwitzAspectProfileTail z ((l:ℝ)^2/p)
  let q:=(p:ℝ)^(-(1/8):ℝ)
  have q0:0≤q:=by dsimp only [q];positivity
  obtain ⟨_,_,m,h⟩:=H pp kp w
  obtain ⟨_,u,_,j⟩:=H pp lp z
  have bg:hurwitzAspectStairIndependent p k l w z=P k*P l*(S*conj U):=by
    dsimp only [hurwitzAspectStairIndependent,P,S,U,hurwitzAspectScaledStair]
    rw [map_mul,map_div₀,map_natCast,map_natCast]
    have nk:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr kp.ne'
    have nl:(l:ℂ)≠0:=Nat.cast_ne_zero.mpr lp.ne'
    have np:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr pp.ne'
    field_simp
  have pb {k:ℕ} (kp:0<k):‖P k‖≤(k:ℝ)⁻¹:=by
    have kr:=Nat.cast_pos (α:=ℝ).mpr kp
    dsimp only [P]
    rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr (Nat.totient_le k)) (by positivity)).trans_eq
    field_simp
  have bd:‖S*conj U-M*conj N‖≤2*A^2*q:=by
    rw [show S*conj U-M*conj N=(S-M)*conj U+M*conj (U-N) by rw [map_sub];ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact (add_le_add (mul_le_mul h u (norm_nonneg _) (by positivity))
      (mul_le_mul m j (norm_nonneg _) a0)).trans_eq (by dsimp only [q];ring)
  rw [bg]
  change ‖P k*P l*(S*conj U)-P k*P l*(M*conj N)‖≤_
  rw [←mul_sub,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul (pb kp) (pb lp) (norm_nonneg _) (by positivity))
    bd (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [q];ring)

theorem hurwitz_aspect_stair_independent_total :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},0<p→∀w z:Bool,
    (∑k∈Finset.Ioc 0 T,∑l∈Finset.Ioc 0 T,
      ‖hurwitzAspectStairIndependent p k l w z-hurwitzAspectIndependent p k l w z‖)≤
      C*(p:ℝ)^(-(1/8):ℝ)*(1+log T)^2:=by
  obtain ⟨C,c0,H⟩:=hurwitz_aspect_stair_independent_pair
  refine ⟨C,c0,?_⟩
  intro p T pp w z
  have harm:(∑k∈Finset.Ioc 0 T,(k:ℝ)⁻¹)≤1+log T:=by
    rw [show Finset.Ioc 0 T=Finset.Icc 1 T by ext i;rw [Finset.mem_Ioc,Finset.mem_Icc];omega]
    exact harmonic_sum_bound T
  apply (Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (fun l hl=>
    H pp (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hl).1 w z))).trans
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul,←Finset.mul_sum,mul_assoc (C*(p:ℝ)^(-(1/8):ℝ)),←pow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>by positivity)) harm 2)
    (by positivity)

theorem hurwitz_aspect_stair_support {p k l:ℕ} (p2:2≤p) (kp:0<k) (lp:0<l) (kt:k≤p) (lt:l≤p)
    {n:ℤ} (nz:n≠0) (out:n∉hurwitzCompactLevels (p^3)) (s w z:Bool):
    hurwitzAspectStairLayer p k l n s w z=0:=by
  have pp:0<p:=by omega
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have tr:2≤(p:ℝ):=by exact_mod_cast p2
  let I:=hurwitzAspectDirectedDomain ((k:ℝ)*l/p) n s
  let b:=hurwitzCrossPartner n s
  have cap {a:ℝ} {l:ℕ} (lr:0<(l:ℝ)) (lt:l≤p) (h:(p:ℝ)*a/l≤(p:ℝ)^2):a≤(p:ℝ)^2:=by
    have u:=(div_le_iff₀ lr).mp h
    apply le_of_mul_le_mul_left _ pr
    apply u.trans
    rw [mul_comm (p:ℝ) ((p:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lt) (by positivity)
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a ha
  by_cases x:(p:ℝ)*a/l≤(p:ℝ)^2
  · by_cases y:(p:ℝ)*b a/k≤(p:ℝ)^2
    · have bound:|(n:ℝ)|≤a+b a:=by
        obtain ⟨u,v⟩:=ha.1
        rw [abs_le]
        cases s <;> simp only [b,hurwitzCrossPartner,Bool.false_eq_true,ite_false,ite_true] at v ⊢ <;>
          constructor <;> linarith
      have big:|(n:ℝ)|≤(p:ℝ)^3:=by
        apply bound.trans
        apply (add_le_add (cap lr lt x) (cap kr kt y)).trans
        nlinarith only [mul_le_mul_of_nonneg_left tr (sq_nonneg (p:ℝ))]
      have nle:|n|≤((p^3:ℕ):ℤ):=by exact_mod_cast big
      exact False.elim (out (Finset.mem_erase.mpr ⟨nz,Finset.mem_Icc.mpr (abs_le.mp nle)⟩))
    · change _*conj (hurwitzAspectStairProfile p l z ((p:ℝ)*b a/k))=0
      rw [show hurwitzAspectStairProfile p l z ((p:ℝ)*b a/k)=0 from ite_eq_right y,map_zero,mul_zero]
  · rw [show hurwitzAspectStairProfile p k w ((p:ℝ)*a/l)=0 from ite_eq_right x,zero_mul]

theorem hurwitz_aspect_stair_compact {p k l:ℕ} (p2:2≤p) (kp:0<k) (lp:0<l) (kt:k≤p) (lt:l≤p) (s w z:Bool):
    (∑n∈hurwitzCompactLevels (p^3),hurwitzFixedChordFactor k l n*hurwitzAspectStairLayer p k l n s w z)=
    ∑'n:ℤ,if n=0 then 0 else hurwitzFixedChordFactor k l n*hurwitzAspectStairLayer p k l n s w z:=by
  rw [tsum_eq_sum (s:=hurwitzCompactLevels (p^3)) (fun n out=>by
    by_cases h:n=0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,hurwitz_aspect_stair_support p2 kp lp kt lt h out,mul_zero])]
  apply Finset.sum_congr rfl
  intro n hn
  exact (ite_eq_right (Finset.mem_erase.mp hn).1).symm

theorem hurwitz_aspect_stair_pair_total :
    ∃C:ℝ,0≤C ∧ ∀{p T:ℕ},2≤p→T≤p→∀w z:Bool,
    (∑k∈Finset.Ioc 0 T,∑l∈Finset.Ioc 0 T,‖hurwitzAspectStairPair p k l w z-hurwitzAspectDirectedPair p k l w z‖)≤
      C*(p:ℝ)^(-(1/8):ℝ)*(1+log T)^4:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_stair_total
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_stair_independent_total
  refine ⟨A+B,by positivity,?_⟩
  intro p T p2 tp w z
  have pp:0<p:=by omega
  let E:=fun k l=>∑'n:ℤ,‖hurwitzAspectStairError p k l n (w.xor z) w z‖
  let F:=fun k l=>‖hurwitzAspectStairIndependent p k l w z-hurwitzAspectIndependent p k l w z‖
  have term (k:ℕ) (hk:k∈Finset.Ioc 0 T) (l:ℕ) (hl:l∈Finset.Ioc 0 T):
      ‖hurwitzAspectStairPair p k l w z-hurwitzAspectDirectedPair p k l w z‖≤E k l+F k l:=by
    obtain ⟨kp,kt⟩:=Finset.mem_Ioc.mp hk
    obtain ⟨lp,lt⟩:=Finset.mem_Ioc.mp hl
    let s:=w.xor z
    let f:=fun n:ℤ=>if n=0 then (0:ℂ) else hurwitzFixedChordFactor k l n*hurwitzAspectStairLayer p k l n s w z
    let g:=fun n:ℤ=>if n=0 then (0:ℂ) else hurwitzFixedChordFactor k l n*
      hurwitzAspectDirectedLayer ((l:ℝ)/k) ((k:ℝ)*l/p) n s w z
    have ef (n:ℤ):f n-g n=hurwitzAspectStairError p k l n s w z:=by
      by_cases h:n=0 <;> simp [h,f,g,hurwitzAspectStairError,mul_sub]
    obtain ⟨fs,gs⟩:=hurwitz_aspect_stair_summable pp kp lp s w z
    rw [hurwitzAspectStairPair,hurwitzAspectDirectedPair,hurwitz_aspect_stair_compact p2 kp lp (kt.trans tp) (lt.trans tp),
      sub_sub_sub_comm]
    apply (norm_sub_le ..).trans
    apply add_le_add _ (le_refl _)
    change ‖(∑'n:ℤ,f n)-(∑'n:ℤ,g n)‖≤E k l
    have u:Summable f:=fs.of_norm
    have v:Summable g:=gs.of_norm
    rw [←u.tsum_sub v]
    apply (norm_tsum_le_tsum_norm (u.sub v).norm).trans_eq
    exact tsum_congr (fun n=>congrArg norm (ef n))
  apply (Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (term k hk))).trans
  simp_rw [Finset.sum_add_distrib]
  apply (add_le_add (H (T:=T) pp (w.xor z) w z) (J (T:=T) pp w z)).trans
  have h:1≤1+log T:=by
    rcases Nat.eq_zero_or_pos T with h|h
    · simp [h]
    · exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast h))
  rw [add_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by norm_num:2≤(4:ℕ))) (by positivity))

end YoungWu
end

-- AspectGainRemoval
section
open Real MeasureTheory Set Filter
open scoped ComplexConjugate Topology Classical
namespace YoungWu


noncomputable def hurwitzAspectInitial (w:Bool) (u:ℝ):ℂ:=
  hurwitzAspectProfileTail w 0-hurwitzAspectProfileTail w u

noncomputable def hurwitzAspectAxisSum (r R E:ℝ) (s w z:Bool):ℂ:=
  ∑'n:ℕ,hurwitzAspectAxis R E (r*((n:ℝ)+1)) s w z

noncomputable def hurwitzAspectAxisLoss (r R E:ℝ) (s w z:Bool):ℂ:=
  hurwitzAspectAxisSum r R 0 s w z-hurwitzAspectAxisSum r R E s w z-
    hurwitzAspectInitial w (E/R)*conj (hurwitzAspectProfileTail z 0)/(r:ℂ)

theorem hurwitz_aspect_initial {u:ℝ} (u0:0≤u) (w:Bool):
    hurwitzAspectInitial w u=∫x in Ioc (0:ℝ) u,hurwitzNormalizedSignedProfile w x:=by
  have fi:=hurwitz_signed_profile_positive_L1 w
  have a:IntegrableOn (hurwitzNormalizedSignedProfile w) (Ioc 0 u):=
    fi.mono_set (fun _ h=>h.1)
  have b:IntegrableOn (hurwitzNormalizedSignedProfile w) (Ioi u):=
    fi.mono_set (Ioi_subset_Ioi u0)
  rw [hurwitzAspectInitial,hurwitzAspectProfileTail,hurwitzAspectProfileTail,
    ←Ioc_union_Ioi_eq_Ioi u0,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a b,add_sub_cancel_right]

theorem hurwitz_aspect_initial_mass :
    ∃C:ℝ,0≤C ∧ ∀{u:ℝ},0≤u→∀w:Bool,
    (∫x in Ioc (0:ℝ) u,‖hurwitzNormalizedSignedProfile w x‖)≤C*min 1 (u^(2/5:ℝ)):=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_profile_derivative (by norm_num:1/2<(3/5:ℝ)) (by norm_num)
  let M:=fun w:Bool=>∫x in Ioi (0:ℝ),‖hurwitzNormalizedSignedProfile w x‖
  have m0 (w:Bool):0≤M w:=integral_nonneg (fun _=>norm_nonneg _)
  let B:=M false+M true
  have b0:0≤B:=add_nonneg (m0 _) (m0 _)
  let C:=B+A*(5/2)
  have c0:0≤C:=by dsimp only [C];positivity
  refine ⟨C,c0,?_⟩
  intro u u0 w
  rw [mul_min_of_nonneg _ _ c0,mul_one]
  apply le_min
  · have g:M w≤B:=by
      cases w
      · exact le_add_of_nonneg_right (m0 _)
      · exact le_add_of_nonneg_left (m0 _)
    apply le_trans _ (g.trans (le_add_of_nonneg_right (by positivity)))
    let f:=hurwitzNormalizedSignedProfile w
    have fi:=hurwitz_signed_profile_positive_L1 w
    have a:IntegrableOn (fun x=>‖f x‖) (Ioc 0 u):=(fi.mono_set (show Ioc 0 u⊆Ioi 0 from fun _ h=>h.1)).norm
    have b:IntegrableOn (fun x=>‖f x‖) (Ioi u):=(fi.mono_set (Ioi_subset_Ioi u0)).norm
    change (∫x in Ioc (0:ℝ) u,‖f x‖)≤∫x in Ioi (0:ℝ),‖f x‖
    rw [←Ioc_union_Ioi_eq_Ioi u0,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a b]
    exact le_add_of_nonneg_right (integral_nonneg (fun _=>norm_nonneg _))
  · have p:IntegrableOn (fun x:ℝ=>x^(-(3/5):ℝ)) (Ioc 0 u):=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)< -(3/5:ℝ))).1
    have fi:IntegrableOn (fun x=>‖hurwitzNormalizedSignedProfile w x‖) (Ioc 0 u):=
      ((hurwitz_signed_profile_positive_L1 w).mono_set (show Ioc 0 u⊆Ioi 0 from fun _ h=>h.1)).norm
    have h:=integral_mono_ae fi (p.const_mul A)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun x hx=>(H w hx.1).2.1))
    rw [MeasureTheory.integral_const_mul,←intervalIntegral.integral_of_le (f:=fun x:ℝ=>x^(-(3/5):ℝ)) u0,
      integral_rpow (Or.inl (by norm_num:(-1:ℝ)< -(3/5:ℝ))),show -(3/5:ℝ)+1=2/5 by norm_num,
      Real.zero_rpow (by norm_num:(2/5:ℝ)≠0),sub_zero] at h
    apply h.trans
    have cc:A*(5/2)≤C:=le_add_of_nonneg_left b0
    apply le_trans _ (mul_le_mul_of_nonneg_right cc (by positivity))
    exact le_of_eq (by ring)

theorem hurwitz_aspect_rescale {α:Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α]
    {R:ℝ} (rp:0<R) (E:ℝ) (f:ℝ→α):
    (∫x in Ioc (0:ℝ) E,f (x/R))=R • (∫x in Ioc (0:ℝ) (E/R),f x):=by
  let g:=(Ioc (0:ℝ) (E/R)).indicator f
  have eq (x:ℝ):(Ioc (0:ℝ) E).indicator (fun t=>f (t/R)) x=g (x/R):=by
    have e:x∈Ioc 0 E ↔ x/R∈Ioc 0 (E/R):=by
      simp only [mem_Ioc,div_le_div_iff_of_pos_right rp,div_pos_iff_of_pos_right rp]
    dsimp only [g]
    by_cases hx:x∈Ioc 0 E
    · rw [indicator_of_mem hx,indicator_of_mem (e.mp hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (mt e.mpr hx)]
  rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
  simp_rw [eq]
  rw [Measure.integral_comp_div,abs_of_pos rp]

private theorem axis_diff {R E y:ℝ} (rp:0<R) (e0:0≤E) (yp:0<y) (ey:E≤y/2) (s w z:Bool):
    hurwitzAspectAxis R 0 y s w z-hurwitzAspectAxis R E y s w z=
      ∫a in Ioc (0:ℝ) E,hurwitzAspectAxisTest R y s w z a:=by
  have fi:=hurwitz_aspect_axis_integrable rp (le_refl 0) yp s w z
  have u:hurwitzAspectAxisInterval 0 y s=Ioc 0 E ∪ hurwitzAspectAxisInterval E y s:=by
    cases s
    · exact (Ioc_union_Ioi_eq_Ioi e0).symm
    · exact (Ioc_union_Ioc_eq_Ioc e0 ey).symm
  have d:Disjoint (Ioc 0 E) (hurwitzAspectAxisInterval E y s):=by
    cases s
    · exact Ioc_disjoint_Ioi_same
    · exact Ioc_disjoint_Ioc_of_le le_rfl
  rw [u] at fi
  rw [hurwitzAspectAxis,hurwitzAspectAxis,u,setIntegral_union d (hurwitz_aspect_axis_meas ..)
    (fi.mono_set subset_union_left) (fi.mono_set subset_union_right),add_sub_cancel_right]

private theorem sum_conj {f:ℕ→ℂ} (h:Summable f):
    HasSum (fun n=>conj (f n)) (conj (∑'n,f n)):=by
  exact h.hasSum.map (conj:ℂ→+*ℂ) Complex.continuous_conj

private theorem samples {R r E:ℝ} (rp:0<R) (rr:0<r) (e0:0≤E) (er:E≤r/2) (s w z:Bool):
    let μ:=volume.restrict (Ioc (0:ℝ) E)
    let q:=(r*R)⁻¹
    let δ:=fun x:ℝ=>(if s then -x else x)/r
    let F:=fun x:ℝ=>hurwitzNormalizedSignedProfile w (x/R)
    let G:=fun x:ℝ=>F x*conj (∑'n:ℕ,hurwitzAspectShiftSample z q (δ x) n)
    Integrable F μ ∧ Integrable G μ ∧
    hurwitzAspectAxisSum r R 0 s w z-hurwitzAspectAxisSum r R E s w z=∫x,G x ∂μ:=by
  intro μ q δ F G
  have qp:0<q:=by dsimp only [q];positivity
  let y:=fun n:ℕ=>r*((n:ℝ)+1)
  let f:=fun (n:ℕ) (x:ℝ)=>hurwitzAspectAxisTest R (y n) s w z x
  have e (n:ℕ) (x:ℝ):f n x=F x*conj (hurwitzAspectShiftSample z q (δ x) n):=by
    dsimp only [f,F,hurwitzAspectAxisTest,hurwitzAspectShiftSample,y,q,δ,hurwitzAspectPartner]
    apply congrArg (hurwitzNormalizedSignedProfile w (x/R)*·);apply congrArg (conj:ℂ→ℂ);apply congrArg (hurwitzNormalizedSignedProfile z)
    cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,div_inv_eq_mul] <;> field_simp <;> ring
  have d (x:ℝ) (hx:x∈Ioc (0:ℝ) E):|δ x|≤1/2:=by
    dsimp only [δ];rw [abs_div,abs_of_pos rr,div_le_iff₀ rr]
    cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,abs_neg,abs_of_pos hx.1] <;> linarith [hx.2]
  have fp:IntegrableOn F (Ioi 0):=by
    simp only [F,div_eq_inv_mul]
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 (inv_pos.mpr rp)).mpr
    simpa only [mul_zero] using hurwitz_signed_profile_positive_L1 w
  have fi:Integrable F μ:=fp.mono_set (fun _ h=>h.1)
  have fm (n:ℕ):Measurable (f n):=by
    have t:Measurable δ:=by dsimp only [δ];cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
    have j:Measurable (fun x=>hurwitzAspectShiftSample z q (δ x) n):=
      (hurwitz_signed_profile_measurable z).comp (by fun_prop:Measurable (fun x:ℝ=>((n:ℝ)+1+δ x)/q))
    simp_rw [show f n=fun x=>F x*conj (hurwitzAspectShiftSample z q (δ x) n) from funext (e n)]
    exact ((hurwitz_signed_profile_measurable w).comp (by fun_prop:Measurable (fun x:ℝ=>x/R))).mul
      (Complex.continuous_conj.measurable.comp j)
  obtain ⟨v,vs,v0,V⟩:=shift_majorant
  let B:=fun n:ℕ=>q^2*v n
  have bs:Summable B:=vs.mul_left _
  have bound (n:ℕ) (x:ℝ) (hx:x∈Ioc 0 E):‖f n x‖≤B n*‖F x‖:=by
    rw [e,norm_mul,Complex.norm_conj,mul_comm]
    exact mul_le_mul_of_nonneg_right (V qp (d x hx) z n) (norm_nonneg _)
  have sz (x:ℝ) (hx:x∈Ioc 0 E):Summable (fun n=>‖f n x‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>bound n x hx) (bs.mul_right _)
  have g (x:ℝ) (hx:x∈Ioc 0 E):HasSum (fun n=>f n x) (G x):=by
    have a:Summable (hurwitzAspectShiftSample z q (δ x)):=
      bs.of_norm_bounded (fun n=>V qp (d x hx) z n)
    exact ((sum_conj a).mul_left (F x)).congr_fun (fun n=>e n x)
  have hx:∀ᵐ x:ℝ ∂μ,x∈Ioc (0:ℝ) E:=ae_restrict_mem measurableSet_Ioc
  have gi:Integrable G μ:=by
    have a:Integrable (fun x=>∑'n:ℕ,f n x) μ:=by
      apply (fi.norm.const_mul (∑'n,B n)).mono' (Measurable.tsum fm).aestronglyMeasurable
      filter_upwards [hx] with x px
      apply (norm_tsum_le_tsum_norm (sz x px)).trans
      exact ((sz x px).tsum_le_tsum (fun n=>bound n x px) (bs.mul_right _)).trans_eq (tsum_mul_right ..)
    exact a.congr (hx.mono (fun x px=>(g x px).tsum_eq))
  have ih:HasSum (fun n=>∫x,f n x ∂μ) (∫x,G x ∂μ):=by
    apply hasSum_integral_of_dominated_convergence (fun n x=>B n*‖F x‖)
      (fun n=>(fm n).aestronglyMeasurable) (fun n=>hx.mono (bound n))
      (.of_forall (fun x=>bs.mul_right ‖F x‖)) _ (hx.mono g)
    exact (fi.norm.const_mul (∑'n,B n)).congr (.of_forall (fun x=>(tsum_mul_right ..).symm))
  refine ⟨fi,gi,?_⟩
  have h0:=(hurwitz_aspect_axis_summable rp (le_refl 0) rr s w z).of_norm
  have h1:=(hurwitz_aspect_axis_summable rp e0 rr s w z).of_norm
  rw [hurwitzAspectAxisSum,hurwitzAspectAxisSum,←h0.tsum_sub h1,←ih.tsum_eq]
  apply tsum_congr;intro n
  have hy:r≤y n:=le_mul_of_one_le_right rr.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  exact axis_diff rp e0 (rr.trans_le hy) (by linarith) s w z

private theorem axis_error :
    ∃C:ℝ,0≤C ∧ ∀{R r E:ℝ},0<R→0<r→0≤E→E≤r/2→∀s w z:Bool,
    let q:=(r*R)⁻¹
    ‖hurwitzAspectAxisLoss r R E s w z‖≤C*(R*min 1 ((E/R)^(2/5:ℝ)))*min (q^(3/5:ℝ)) q:=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_shift
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_initial_mass
  refine ⟨A*B,by positivity,?_⟩
  intro R r E rp rr e0 er s w z q
  obtain ⟨fi,gi,e⟩:=samples rp rr e0 er s w z
  let μ:=volume.restrict (Ioc (0:ℝ) E)
  let F:=fun t:ℝ=>hurwitzNormalizedSignedProfile w (t/R)
  let δ:=fun t:ℝ=>(if s then -t else t)/r
  let G:=fun t:ℝ=>F t*conj (∑'n:ℕ,hurwitzAspectShiftSample z q (δ t) n)
  let P:=(q:ℂ)*hurwitzAspectProfileTail z 0
  let U:=min (q^(3/5:ℝ)) q
  have qp:0<q:=by dsimp only [q];positivity
  have u0:0≤U:=by dsimp only [U];positivity
  have eq:(∫x,F x*conj P ∂μ)=hurwitzAspectInitial w (E/R)*conj (hurwitzAspectProfileTail z 0)/(r:ℂ):=by
    rw [integral_mul_const,hurwitz_aspect_initial (div_nonneg e0 rp.le)]
    dsimp only [P,F,μ,q]
    rw [hurwitz_aspect_rescale rp E (hurwitzNormalizedSignedProfile w),Complex.real_smul,map_mul,Complex.conj_ofReal]
    push_cast;field_simp [show (R:ℂ)≠0 by exact_mod_cast rp.ne',show (r:ℂ)≠0 by exact_mod_cast rr.ne'] <;> ring
  rw [hurwitzAspectAxisLoss,e,←eq,←integral_sub gi (fi.mul_const _)]
  have bound:∀ᵐ x:ℝ ∂μ,‖G x-F x*conj P‖≤(A*U)*‖F x‖:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (Ioc (0:ℝ) E) from measurableSet_Ioc)] with x hx
    have d:|δ x|≤1/2:=by
      dsimp only [δ];rw [abs_div,abs_of_pos rr,div_le_iff₀ rr]
      cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,abs_neg,abs_of_pos hx.1] <;> linarith [hx.2]
    dsimp only [G];rw [←mul_sub,←map_sub,norm_mul,Complex.norm_conj,mul_comm]
    exact mul_le_mul_of_nonneg_right (H qp d z).2 (norm_nonneg _)
  apply (norm_integral_le_of_norm_le (fi.norm.const_mul (A*U)) bound).trans
  rw [MeasureTheory.integral_const_mul]
  have mass:(∫x,‖F x‖ ∂μ)≤R*(B*min 1 ((E/R)^(2/5:ℝ))):=by
    have sc:=hurwitz_aspect_rescale rp E (fun x=>‖hurwitzNormalizedSignedProfile w x‖)
    rw [smul_eq_mul] at sc
    exact sc.trans_le (mul_le_mul_of_nonneg_left (J (div_nonneg e0 rp.le) w) rp.le)
  exact (mul_le_mul_of_nonneg_left mass (mul_nonneg a0 u0)).trans_eq (by dsimp only [U];ring)

private theorem trim {x:ℝ} (x0:0≤x):min 1 (x^(2/5:ℝ))≤x^(1/5:ℝ):=by
  rcases le_total 1 x with h|h
  · exact (min_le_left ..).trans (Real.one_le_rpow h (by norm_num))
  · exact (min_le_right ..).trans (Real.rpow_le_rpow_of_exponent_ge' x0 h (by norm_num) (by norm_num))

private theorem axial_price {R r E:ℝ} (rp:0<R) (r1:1≤r) (e0:0≤E):
    let q:=(r*R)⁻¹
    R*min 1 ((E/R)^(2/5:ℝ))*min (q^(3/5:ℝ)) q≤
      r^(-(1/2):ℝ)*min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ)):=by
  intro q
  have rr:=zero_lt_one.trans_le r1
  have qp:0<q:=by dsimp only [q];positivity
  have ir:r⁻¹≤r^(-(1/2):ℝ):=by
    rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have a:R*min (q^(3/5:ℝ)) q≤r^(-(1/2):ℝ):=by
    apply (mul_le_mul_of_nonneg_left (min_le_right ..) rp.le).trans
    exact (show R*q=r⁻¹ by dsimp only [q];field_simp).trans_le ir
  have b:R*min (q^(3/5:ℝ)) q≤r^(-(1/2):ℝ)*R^(2/5:ℝ):=by
    apply (mul_le_mul_of_nonneg_left (min_le_left ..) rp.le).trans
    have e:R*q^(3/5:ℝ)=r^(-(3/5):ℝ)*R^(2/5:ℝ):=by
      dsimp only [q]
      rw [Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),Real.mul_rpow rr.le rp.le]
      rw [mul_left_comm,show (2/5:ℝ)=1+ -(3/5) by norm_num,Real.rpow_add rp,Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)) (by positivity)
  rw [mul_right_comm,mul_min_of_nonneg _ _ (Real.rpow_nonneg rr.le (-(1/2):ℝ))]
  have u:=trim (div_nonneg e0 rp.le)
  have nn:0≤ min 1 ((E/R)^(2/5:ℝ)):=by positivity
  refine le_min (mul_le_mul a u nn (by positivity)) ?_
  apply (mul_le_mul b u nn (by positivity)).trans_eq
  rw [mul_assoc,Real.div_rpow e0 rp.le,Real.mul_rpow e0 rp.le,
    show (2/5:ℝ)=1/5+1/5 by norm_num,Real.rpow_add rp]
  field_simp

private theorem axis_short :
    ∃C:ℝ,0≤C ∧ ∀{R r E:ℝ},0<R→1≤r→0≤E→E≤r/2→∀s w z:Bool,
    ‖hurwitzAspectAxisLoss r R E s w z‖≤
      C*r^(-(1/2):ℝ)*min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ)):=by
  obtain ⟨C,c0,H⟩:=axis_error
  refine ⟨C,c0,?_⟩
  intro R r E rp r1 e0 er s w z
  apply (H rp (zero_lt_one.trans_le r1) e0 er s w z).trans
  rw [mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (axial_price rp r1 e0) c0

theorem hurwitz_aspect_axis_expansion {R E:ℝ} (rp:0<R) (e0:0≤E) {r:ℕ} (hr:0<r) (s w z:Bool):
    hurwitzAspectDirectedProgression r R E s w z=hurwitzAspectAxisSum r R E s w z+
      conj (hurwitzAspectAxisSum r R⁻¹ E s z w)-
        hurwitzAspectProfileTail w (E/R)*conj (hurwitzAspectProfileTail z (E*R))/(r:ℂ):=by
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let u:=fun n:ℤ=>if n=0 then 0 else hurwitzAspectDirectedLayer R E ((r:ℝ)*n) s w z
  have us:Summable u:=by
    have inj:Function.Injective (fun m:ℤ=>(r:ℤ)*m):=fun a b eq=>mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne') eq
    have h:=(hurwitz_aspect_directed_summable (E:=E) rp s w z).of_norm.comp_injective inj
    simpa only [u,Function.comp_def,mul_eq_zero,Nat.cast_eq_zero,hr.ne',false_or,Int.cast_mul,Int.cast_natCast] using h
  have p:Summable (fun n:ℕ=>u ((n:ℤ)+1)):=us.comp_injective (i:=fun n:ℕ=>(n:ℤ)+1) (fun i j e=>by simpa using e)
  have m:Summable (fun n:ℕ=>u (-((n:ℤ)+1))):=us.comp_injective (i:=fun n:ℕ=>-((n:ℤ)+1)) (fun i j e=>by simpa using e)
  let Y:=fun n:ℕ=>(r:ℝ)*((n:ℝ)+1)
  have both (n:ℕ):u ((n:ℤ)+1)+u (-((n:ℤ)+1))=
      hurwitzAspectAxis R E (Y n) s w z+conj (hurwitzAspectAxis R⁻¹ E (Y n) s z w):=by
    have a:(n:ℤ)+1≠0:=by positivity
    simp only [u,ite_eq_right a,ite_eq_right (neg_ne_zero.mpr a),Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_neg,mul_neg]
    exact hurwitz_aspect_directed_branches rp e0 (by dsimp only [Y];positivity:0<Y n) s w z
  rw [hurwitzAspectDirectedProgression]
  apply congrArg (·-_)
  change (∑'n:ℤ,u n)=_
  rw [tsum_of_add_one_of_neg_add_one p m,show u 0=0 by simp [u],add_zero,←p.tsum_add m]
  simp_rw [both]
  have l:=(hurwitz_aspect_axis_summable rp e0 rr s w z).of_norm
  have t:=(hurwitz_aspect_axis_summable (inv_pos.mpr rp) e0 rr s z w).of_norm
  exact (l.hasSum.add (sum_conj t)).tsum_eq

theorem hurwitz_aspect_loss_identity {R E:ℝ} (rp:0<R) (e0:0≤E) {r:ℕ} (hr:0<r) (s w z:Bool):
    hurwitzCenteredChordProgression r R s w z-hurwitzAspectDirectedProgression r R E s w z=
      (hurwitzAspectAxisLoss r R E s w z+conj (hurwitzAspectAxisLoss r R⁻¹ E s z w))+
        hurwitzAspectInitial w (E/R)*conj (hurwitzAspectInitial z (E*R))/(r:ℂ):=by
  rw [←hurwitz_aspect_directed_zero hr,hurwitz_aspect_axis_expansion rp (le_refl 0) hr,
    hurwitz_aspect_axis_expansion rp e0 hr]
  simp only [hurwitzAspectAxisLoss,hurwitzAspectInitial,zero_div,zero_mul,div_inv_eq_mul,map_sub,map_mul,
    map_div₀,Complex.ofReal_natCast,map_natCast,starRingEnd_self_apply]
  ring

theorem hurwitz_aspect_short_progression :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0≤E→∀{r:ℕ},0<r→E≤(r:ℝ)/2→∀s w z:Bool,
    ‖hurwitzCenteredChordProgression r R s w z-hurwitzAspectDirectedProgression r R E s w z‖≤
      C*(r:ℝ)^(-(1/2):ℝ)*min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ)):=by
  obtain ⟨A,a0,H⟩:=axis_short
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_initial_mass
  refine ⟨2*A+B^2,by positivity,?_⟩
  intro R E rp e0 r hr er s w z
  have r1:1≤(r:ℝ):=by exact_mod_cast hr
  have m {u:ℝ} (u0:0≤u) (w:Bool):‖hurwitzAspectInitial w u‖≤B ∧ ‖hurwitzAspectInitial w u‖≤B*u^(1/5:ℝ):=by
    rw [hurwitz_aspect_initial u0]
    have b:=(norm_integral_le_integral_norm _).trans (J u0 w)
    exact ⟨b.trans (mul_le_of_le_one_right b0 (min_le_left ..)),b.trans (mul_le_mul_of_nonneg_left (trim u0) b0)⟩
  let V:=min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ))
  have v0:0≤V:=by dsimp only [V];positivity
  have h:=H rp r1 e0 er s w z
  have j:=H (inv_pos.mpr rp) r1 e0 er s z w
  rw [div_inv_eq_mul,←div_eq_mul_inv,min_comm] at j
  have g:‖hurwitzAspectInitial w (E/R)*conj (hurwitzAspectInitial z (E*R))‖≤B^2*V:=by
    rw [norm_mul,Complex.norm_conj]
    obtain ⟨l,t⟩:=m (div_nonneg e0 rp.le) w
    obtain ⟨u,v⟩:=m (mul_nonneg e0 rp.le) z
    dsimp only [V];rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min ((mul_le_mul t u (norm_nonneg _) (by positivity)).trans_eq (by ring))
      ((mul_le_mul l v (norm_nonneg _) b0).trans_eq (by ring))
  have ir:(r:ℝ)⁻¹≤(r:ℝ)^(-(1/2):ℝ):=by
    rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have pair:‖hurwitzAspectAxisLoss r R E s w z+conj (hurwitzAspectAxisLoss r R⁻¹ E s z w)‖≤
      A*(r:ℝ)^(-(1/2):ℝ)*V+A*(r:ℝ)^(-(1/2):ℝ)*V:=by
    apply (norm_add_le ..).trans
    rw [Complex.norm_conj];exact add_le_add h j
  rw [hurwitz_aspect_loss_identity rp e0 hr]
  apply (norm_add_le ..).trans
  rw [norm_div,Complex.norm_natCast,div_eq_mul_inv _ (r:ℝ)]
  apply (add_le_add pair (mul_le_mul g ir (by positivity) (by positivity))).trans_eq
  dsimp only [V];ring

private theorem gain_tail_weight :
    ∃C:ℝ,0≤C ∧ ∀ w:Bool,∀{x:ℝ},0<x→
      ‖hurwitzNormalizedSignedProfile w x‖≤C*hurwitzCompactAreaEnvelope x ∧
      ‖hurwitzNormalizedSignedProfile w x‖≤C*x^(-(1/5):ℝ)*hurwitzCompactAreaEnvelope x:=by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_chord_envelope
  obtain ⟨B,b0,J⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(19/20:ℝ))
  obtain ⟨D,d0,K⟩:=hurwitz_height_profile_power (by norm_num:3/4≤(11/5:ℝ))
  let C:=A+B+D
  have c0:0≤C:=by dsimp only [C];positivity
  refine ⟨C,c0,?_⟩
  intro w x xp
  refine ⟨(H w xp).trans (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (hurwitz_compact_area_envelope_nonneg x)),?_⟩
  rw [hurwitzCompactAreaEnvelope,ite_eq_left xp,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [mul_assoc,←Real.rpow_add xp,show -(1/5:ℝ)+ -(3/4)= -(19/20:ℝ) by norm_num]
    exact (J w xp).trans (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (by positivity))
  · rw [mul_assoc,←Real.rpow_add xp,show -(1/5:ℝ)+ -(2:ℝ)= -(11/5:ℝ) by norm_num]
    exact (K w xp).trans (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (by positivity))

private theorem directed_tail_one :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0<E→∀{r:ℕ},0<r→∀s w z:Bool,
    ‖hurwitzAspectDirectedProgression r R E s w z‖≤C*(E*R)^(-(1/5):ℝ)/(r:ℝ):=by
  obtain ⟨B,b0,H⟩:=gain_tail_weight
  let A:=hurwitzAspectEnvelopeMass
  have a0:0≤A:=hurwitz_aspect_mass_nonneg
  refine ⟨9*B^2*A^2,by positivity,?_⟩
  intro R E rp ep r hr s w z
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let q:=(E*R)^(-(1/5):ℝ)
  have q0:0≤q:=by dsimp only [q];positivity
  have tail (f:Bool) {u W:ℝ} (w0:0≤W)
      (bound:∀{x:ℝ},u<x→‖hurwitzNormalizedSignedProfile f x‖≤W*hurwitzCompactAreaEnvelope x):
      ‖hurwitzAspectProfileTail f u‖≤W*A:=by
    apply (norm_integral_le_of_norm_le ((hurwitz_compact_area_envelope_integrable.const_mul W).integrableOn)
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono (fun x hx=>bound hx))).trans
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hurwitz_compact_area_envelope_integrable
      (.of_forall hurwitz_compact_area_envelope_nonneg)) w0
  have left:‖hurwitzAspectProfileTail w (E/R)‖≤B*A:=
    tail w b0 (fun ux=>(H w ((div_pos ep rp).trans ux)).1)
  have big {x:ℝ} (h:E*R<x):‖hurwitzNormalizedSignedProfile z x‖≤B*q*hurwitzCompactAreaEnvelope x:=by
    have er:=mul_pos ep rp
    apply (H z (er.trans h)).2.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos er h.le (by norm_num)) b0)
      (hurwitz_compact_area_envelope_nonneg x)
  have right:‖hurwitzAspectProfileTail z (E*R)‖≤B*q*A:=tail z (mul_nonneg b0 q0) (fun h=>big h)
  have layer (m:ℝ) (mn:m≠0):‖hurwitzAspectDirectedLayer R E m s w z‖≤B^2*q*hurwitzAspectEnvelope R m:=by
    let g:=fun a=>hurwitzCrossChordTest R m a s w z
    have pm:Measurable (hurwitzCrossPartner m s):=by
      cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
    have gm:Measurable g:=((hurwitz_signed_profile_measurable w).comp (by fun_prop:Measurable (fun a:ℝ=>a/R))).mul
      (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp
        (by fun_prop:Measurable (fun a:ℝ=>hurwitzCrossPartner m s a*R))))
    apply (hurwitz_aspect_envelope_layer rp mn (by positivity:0≤B^2*q) s
      (hurwitz_aspect_directed_meas E m s) inter_subset_left gm ?_).2
    intro a ha
    dsimp only [g,hurwitzCrossChordTest];rw [norm_mul,Complex.norm_conj]
    have x:=div_pos ha.1.1 rp
    have y:=mul_lt_mul_of_pos_right ha.2.2 rp
    apply (mul_le_mul (H w x).1 (big y) (norm_nonneg _) (mul_nonneg b0 (hurwitz_compact_area_envelope_nonneg _))).trans_eq
    ring
  let f:=fun n:ℤ=>if n=0 then (0:ℂ) else hurwitzAspectDirectedLayer R E ((r:ℝ)*n) s w z
  have bd (n:ℤ):‖f n‖≤B^2*q*hurwitzAspectEnvelope R ((r:ℝ)*n):=by
    by_cases ne:n=0
    · simp [f,ne,hurwitz_aspect_envelope_zero]
    · simp only [f,ite_eq_right ne]
      exact layer _ (mul_ne_zero rr.ne' (by exact_mod_cast ne))
  obtain ⟨hs,he⟩:=hurwitz_aspect_envelope_progression rp rr
  have fs:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) bd (hs.mul_left (B^2*q))
  have main:‖∑'n:ℤ,f n‖≤B^2*q*(8*A^2/r):=by
    apply (norm_tsum_le_tsum_norm fs).trans
    apply (fs.tsum_le_tsum bd (hs.mul_left _)).trans
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rw [hurwitzAspectDirectedProgression]
  apply (norm_sub_le ..).trans
  rw [norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  apply (add_le_add main (div_le_div_of_nonneg_right (mul_le_mul left right (norm_nonneg _) (by positivity)) rr.le)).trans_eq
  change B^2*q*(8*A^2/r)+B*A*(B*q*A)/r=9*B^2*A^2*q/r
  ring

theorem hurwitz_aspect_directed_swap {R E:ℝ} (rp:0<R) (e0:0≤E) {r:ℕ} (hr:0<r) (s w z:Bool):
    conj (hurwitzAspectDirectedProgression r R⁻¹ E s z w)=hurwitzAspectDirectedProgression r R E s w z:=by
  rw [hurwitz_aspect_axis_expansion (inv_pos.mpr rp) e0 hr,hurwitz_aspect_axis_expansion rp e0 hr]
  simp only [map_add,map_sub,map_mul,map_natCast,map_inv₀,starRingEnd_self_apply,div_eq_mul_inv,inv_inv]
  ring

private theorem price_gain {R E:ℝ} (rp:0<R) (e1:1/2≤E):
    hurwitzAspectGain R≤2*(E/R)^(1/5:ℝ) ∧
    (E*R)^(-(1/5):ℝ)≤2*(E/R)^(1/5:ℝ):=by
  have ep:0<E:=by linarith
  have t:1≤2*E^(1/5:ℝ):=by
    rcases le_total E 1 with h|h
    · have b:E≤E^(1/5:ℝ):=by simpa using Real.rpow_le_rpow_of_exponent_ge ep h (by norm_num:(1/5:ℝ)≤1)
      linarith
    · linarith only [Real.one_le_rpow h (by norm_num:0≤(1/5:ℝ))]
  have u:E^(-(1/5):ℝ)≤2*E^(1/5:ℝ):=by
    have b:1≤2*E^(2/5:ℝ):=by
      rcases le_total E 1 with h|h
      · have v:E≤E^(2/5:ℝ):=by simpa using Real.rpow_le_rpow_of_exponent_ge ep h (by norm_num:(2/5:ℝ)≤1)
        linarith
      · linarith only [Real.one_le_rpow h (by norm_num:0≤(2/5:ℝ))]
    rw [Real.rpow_neg ep.le,inv_eq_one_div,div_le_iff₀ (by positivity),mul_assoc,←Real.rpow_add ep]
    rw [show (1/5:ℝ)+1/5=2/5 by norm_num];exact b
  rw [Real.div_rpow ep.le rp.le,div_eq_mul_inv (E^(1/5:ℝ)),←Real.rpow_neg rp.le,←mul_assoc 2]
  constructor
  · apply le_trans _ (le_mul_of_one_le_left (by positivity) t)
    rw [hurwitzAspectGain,Real.rpow_def_of_pos rp,Real.exp_le_exp]
    linarith [le_abs_self (log R),abs_nonneg (log R)]
  · rw [Real.mul_rpow ep.le rp.le]
    exact mul_le_mul_of_nonneg_right u (by positivity)

theorem hurwitz_aspect_directed_removal :
    ∃C:ℝ,0≤C ∧ ∀{R E:ℝ},0<R→0≤E→∀{r:ℕ},0<r→∀s w z:Bool,
    ‖hurwitzCenteredChordProgression r R s w z-hurwitzAspectDirectedProgression r R E s w z‖≤
      C*(r:ℝ)^(-(1/2):ℝ)*min ((E/R)^(1/5:ℝ)) ((E*R)^(1/5:ℝ)):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_short_progression
  obtain ⟨B,b0,J⟩:=hurwitz_aspect_gain_progression
  obtain ⟨D,d0,K⟩:=directed_tail_one
  let C:=A+2*(B+D)
  have ca:A≤C:=by dsimp only [C];linarith
  have cb:2*(B+D)≤C:=by dsimp only [C];linarith
  have c0:=a0.trans ca
  refine ⟨C,c0,?_⟩
  intro R E rp e0 r hr s w z
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  have r1:1≤(r:ℝ):=by exact_mod_cast hr
  by_cases small:E≤(r:ℝ)/2
  · exact (H rp e0 hr small s w z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ca (by positivity)) (by positivity))
  have e1:1/2≤E:=by linarith
  have ep:0<E:=by linarith
  let x:=(E/R)^(1/5:ℝ)
  let y:=(E*R)^(1/5:ℝ)
  have l:=price_gain rp e1
  have u:=price_gain (inv_pos.mpr rp) e1
  rw [hurwitz_aspect_gain_inv,div_inv_eq_mul] at u
  have a:hurwitzAspectGain R≤2*min x y:=by
    rw [mul_min_of_nonneg _ _ (by norm_num)];exact le_min l.1 u.1
  have b:‖hurwitzAspectDirectedProgression r R E s w z‖≤D*(2*min x y)/r:=by
    have q:=K rp ep hr s w z
    have t:=K (inv_pos.mpr rp) ep hr s z w
    have p:‖hurwitzAspectDirectedProgression r R E s w z‖≤D*(E*R⁻¹)^(-(1/5):ℝ)/r:=by
      rw [←hurwitz_aspect_directed_swap rp e0 hr,Complex.norm_conj];exact t
    rw [mul_min_of_nonneg _ _ (by norm_num),mul_min_of_nonneg _ _ d0,div_eq_mul_inv _ (r:ℝ),
      min_mul_of_nonneg _ _ (by positivity)]
    apply le_min
    · rw [←div_eq_mul_inv]
      exact q.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l.2 d0) rr.le)
    · rw [←div_eq_mul_inv]
      exact p.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u.2 d0) rr.le)
  have ir:(r:ℝ)⁻¹≤(r:ℝ)^(-(1/2):ℝ):=by
    rw [←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have nn:0≤ min x y:=by dsimp only [x,y];positivity
  rw [div_eq_mul_inv _ (r:ℝ)] at b
  apply (norm_sub_le ..).trans
  apply (add_le_add ((J rp hr s w z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a b0) (by positivity))) (b.trans (mul_le_mul_of_nonneg_left ir (by positivity)))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (by positivity)) nn)
  exact le_of_eq (by ring)

end YoungWu
end

-- AspectGainPartialGrid
section
open Real Finset MeasureTheory
namespace YoungWu

theorem hurwitz_aspect_partial_integrable {A U:ℝ} (u1:1≤U) (u2:U≤2) {f:ℝ→ℂ}
    (h:HurwitzAspectRegular A f):IntervalIntegrable f volume 1 U:=
  (h.cont.mono (Set.Icc_subset_Icc_right u2)).intervalIntegrable_of_Icc u1

theorem hurwitz_aspect_partial_integral {A U:ℝ} (a0:0≤A) (u1:1≤U) (u2:U≤2) {f:ℝ→ℂ}
    (h:∀x∈Set.Icc (1:ℝ) 2,‖f x‖≤A):‖∫x in (1:ℝ)..U,f x‖≤A:=by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr u1)];exact mul_le_of_le_one_right a0 (by linarith)
  · intro x hx;rw [Set.uIoc_of_le u1] at hx
    exact h x ⟨hx.1.le,hx.2.trans u2⟩

theorem hurwitz_aspect_partial_regular {A U:ℝ} (a0:0≤A) (u1:1≤U) (u2:U≤2) (f:ℝ→ℝ→ℂ)
    (left:∀y∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y))
    (right:∀x∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):
    HurwitzAspectRegular A (fun x=>∫y in (1:ℝ)..U,f x y):=by
  refine ⟨fun x hx=>hurwitz_aspect_partial_integral a0 u1 u2 (right x hx).cap,?_⟩
  intro x hx u hu
  rw [←intervalIntegral.integral_sub (hurwitz_aspect_partial_integrable u1 u2 (right x hx))
    (hurwitz_aspect_partial_integrable u1 u2 (right u hu))]
  exact hurwitz_aspect_partial_integral (by positivity) u1 u2 (fun y hy=>(left y hy).diff x hx u hu)

noncomputable def hurwitzAspectGridTo (K U m:ℕ) (f:ℝ→ℂ):ℂ:=
  ((m:ℝ)/K) • ∑k∈(Ioc K U).filter (fun k=>m∣k),f ((k:ℝ)/K)

theorem hurwitz_aspect_partial_grid_mass {K U m:ℕ} (kp:0<K) (mp:0 < m) (u2:U≤2*K):
    ((m:ℝ)/K)*(((Ioc K U).filter (fun k=>m∣k)).card:ℝ)≤2:=by
  have b:=hurwitz_divisor_window mp K U (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc] at b
  rw [b,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr kp)]
  exact_mod_cast (show m*(U/m-K/m)≤2*K from (Nat.mul_le_mul_left m (Nat.sub_le ..)).trans (by rw [mul_comm];exact (Nat.div_mul_le_self ..).trans u2))

theorem hurwitz_aspect_partial_grid_error {K U m:ℕ} (kp:0<K) (mp:0 < m) (ku:K≤U) (u2:U≤2*K) {A:ℝ} (a0:0≤A)
    (f:ℝ→ℂ) (h:HurwitzAspectRegular A f):
    ‖hurwitzAspectGridTo K U m f-(∫x in (1:ℝ)..((U:ℝ)/K),f x)‖≤6*A*((m:ℝ)/K)^(1/3:ℝ):=by
  let q:ℝ:=m/(K:ℝ)
  let a:=K/m;let b:=U/m
  let t:=fun i:ℕ=>q*i
  let g:=fun x:ℝ=>f (max x 1)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have qp:0<q:=div_pos (Nat.cast_pos.mpr mp) kr
  have ab:a≤b:=Nat.div_le_div_right ku
  have mono:Monotone t:=fun _ _ e=>mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) qp.le
  have dist (i:ℕ):t (i+1)-t i=q:=by simp only [t,Nat.cast_add,Nat.cast_one];ring
  have cap (n:ℕ):t (n/m)≤(n:ℝ)/K ∧ (n:ℝ)/K<t (n/m)+q:=by
    dsimp only [t,q]
    rw [div_mul_eq_mul_div,←add_div,div_le_div_iff_of_pos_right kr,div_lt_div_iff_of_pos_right kr,mul_comm (m:ℝ)]
    exact_mod_cast (show n/m*m≤n ∧ n<n/m*m+m from ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add mp⟩)
  have lo:t a≤1 ∧ 1<t a+q:=by simpa only [div_self kr.ne'] using cap K
  let X:ℝ:=U/(K:ℝ)
  have xu:1≤X:=(one_le_div kr).mpr (Nat.cast_le.mpr ku)
  have x2:X≤2:=(div_le_iff₀ kr).mpr (by exact_mod_cast u2)
  have hi:t b≤X ∧ X<t b+q:=cap U
  have tb:t b≤2:=hi.1.trans x2
  have ta:0≤t a:=mul_nonneg qp.le (Nat.cast_nonneg _)
  have gc:ContinuousOn g (Set.Iic 2):=h.cont.comp ((continuous_id.max continuous_const).continuousOn)
    (fun x hx=>⟨le_max_right ..,max_le hx (by norm_num)⟩)
  have gi {x y:ℝ} (xy:x≤y) (y2:y≤2):IntervalIntegrable g volume x y:=
    (gc.mono (fun _ h=>h.2.trans y2:Set.Icc x y ⊆ Set.Iic 2)).intervalIntegrable_of_Icc xy
  have cost (x y:ℝ) (xy:x≤y) (y2:y≤2) (gap:y-x≤q) (x0:0≤x):
      ‖∫u in x..y,g u‖≤2*A*q^(1/3:ℝ):=by
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y) (f:=g) (C:=A)
      (fun u hu=>h.cap _ ⟨le_max_right ..,max_le (by rw [Set.uIoc_of_le xy] at hu;exact hu.2.trans y2) (by norm_num)⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr xy)] at v
    have e:y-x≤2*q^(1/3:ℝ):=by
      by_cases hq:q≤1
      · have p:=Real.self_le_rpow_of_le_one qp.le hq (by norm_num:(1/3:ℝ)≤1)
        linarith
      · have p:=Real.one_le_rpow (le_of_not_ge hq) (by norm_num:0≤(1/3:ℝ))
        linarith
    exact v.trans ((mul_le_mul_of_nonneg_left e a0).trans_eq (by ring))
  have I (i:ℕ) (hi':i∈Ico a b):IntervalIntegrable g volume (t i) (t (i+1)):=
    gi (mono (Nat.le_succ _)) ((mono (mem_Ico.mp hi').2).trans tb)
  have sample (i:ℕ) (hi':i∈Ico a b):1≤t (i+1):=by
    have d:=dist a
    exact (show 1≤t (a+1) by linarith only [lo.2,d]).trans (mono (Nat.add_le_add_right (mem_Ico.mp hi').1 _))
  have step {i:ℕ} (hi':i∈Ico a b):
      ‖q • f (t (i+1))-(∫x in t i..t (i+1),g x)‖≤A*q^(1/3:ℝ)*q:=by
    have order:=mono (Nat.le_succ i)
    have right:t (i+1)∈Set.Icc (1:ℝ) 2:=⟨sample _ hi',(mono (mem_Ico.mp hi').2).trans tb⟩
    have eq:=intervalIntegral.integral_const (a:=t i) (b:=t (i+1)) (f (t (i+1)))
    rw [dist] at eq
    rw [←eq,←intervalIntegral.integral_sub intervalIntegrable_const (I i hi')]
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=A*q^(1/3:ℝ))
      (a:=t i) (b:=t (i+1)) (f:=fun x=>f (t (i+1))-g x) (fun x hx=>by
        rw [Set.uIoc_of_le order] at hx
        have e:max x 1≤t (i+1):=max_le hx.2 right.1
        apply (h.diff _ right (max x 1) ⟨le_max_right ..,e.trans right.2⟩).trans
        apply mul_le_mul_of_nonneg_left _ a0
        apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
        rw [abs_of_nonneg (sub_nonneg.mpr e),←dist i]
        exact sub_le_sub_left (hx.1.le.trans (le_max_left ..)) _)
    simpa only [dist,abs_of_pos qp] using v
  have glue:=intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=t) ab (fun i m=>I i (mem_Ico.mpr m))
  have grid:hurwitzAspectGridTo K U m f=q • ∑i∈Ico a b,f (t (i+1)):=by
    rw [hurwitzAspectGridTo,hurwitz_divisor_window mp]
    change q • (∑i∈Ioc a b,f (((m*i:ℕ):ℝ)/K))=_
    apply congrArg (q • ·);symm;apply sum_bij (fun i _=>i+1)
    · intro i h;obtain ⟨l,r⟩:=mem_Ico.mp h;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e;omega
    · intro k hk
      obtain ⟨l,r⟩:=mem_Ioc.mp hk
      cases k with
      | zero => exact (Nat.not_lt_zero _ l).elim
      | succ j => exact ⟨j,mem_Ico.mpr ⟨Nat.le_of_lt_succ l,r⟩,rfl⟩
    · intro i _;apply congrArg f;dsimp only [t,q];push_cast;ring
  have main:‖hurwitzAspectGridTo K U m f-(∫x in t a..t b,g x)‖≤2*A*q^(1/3:ℝ):=by
    rw [grid,←glue,smul_sum,←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun i mi=>step mi)).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ab]
    have len:((b:ℝ)-a)*q≤2:=by rw [sub_mul,mul_comm _ q,mul_comm (a:ℝ) q];exact (sub_le_self _ ta).trans tb
    exact (show ((b:ℝ)-a)*(A*q^(1/3:ℝ)*q)=((b:ℝ)-a)*q*(A*q^(1/3:ℝ)) by ring).le.trans
      ((mul_le_mul_of_nonneg_right len (by positivity)).trans_eq (by ring))
  have e:(∫x in (1:ℝ)..((U:ℝ)/K),f x)=(∫x in t a..t b,g x)+(∫x in t b..X,g x)-(∫x in t a..1,g x):=by
    rw [intervalIntegral.integral_add_adjacent_intervals (gi (mono ab) tb) (gi hi.1 x2),
      intervalIntegral.integral_interval_sub_left (gi (lo.1.trans xu) x2) (gi lo.1 (by norm_num))]
    apply intervalIntegral.integral_congr;intro x hx
    rw [Set.uIcc_of_le xu] at hx;dsimp only [g];rw [max_eq_left hx.1]
  rw [e,show ∀w x y z:ℂ,w-(x+y-z)=(w-x+z)-y from fun _ _ _ _=>by abel]
  have l:=cost (t a) 1 lo.1 (by norm_num) (by linarith only [lo.2]) ta
  have r:=cost (t b) X hi.1 x2 (by linarith only [hi.2]) (ta.trans (mono ab))
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add main l)) r).trans_eq (by ring))

theorem hurwitz_aspect_partial_grid_rectangle {K U L V m n:ℕ} (kp:0<K) (lp:0<L) (mp:0 < m) (np:0<n)
    (ku:K≤U) (u2:U≤2*K) (lv:L≤V) (v2:V≤2*L)
    {A:ℝ} (a0:0≤A) (f:ℝ→ℝ→ℂ)
    (left:∀y∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y))
    (right:∀x∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):
    ‖hurwitzAspectGridTo K U m (fun x=>hurwitzAspectGridTo L V n (f x))-
      (∫x in (1:ℝ)..((U:ℝ)/K),∫y in (1:ℝ)..((V:ℝ)/L),f x y)‖≤
      12*A*(((m:ℝ)/K)^(1/3:ℝ)+((n:ℝ)/L)^(1/3:ℝ)):=by
  let g:=fun x:ℝ=>∫y in (1:ℝ)..((V:ℝ)/L),f x y
  let F:=fun x:ℝ=>hurwitzAspectGridTo L V n (f x)
  let S:=(Ioc K U).filter (fun k=>m∣k)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have h:HurwitzAspectRegular A g:=hurwitz_aspect_partial_regular a0
    ((one_le_div lr).mpr (Nat.cast_le.mpr lv)) ((div_le_iff₀ lr).mpr (by exact_mod_cast v2)) f left right
  have loc (k:ℕ) (hk:k∈S):‖F ((k:ℝ)/K)-g ((k:ℝ)/K)‖≤6*A*((n:ℝ)/L)^(1/3:ℝ):=by
    have p:=mem_Ioc.mp (mem_filter.mp hk).1
    have pos:(k:ℝ)/K∈Set.Icc (1:ℝ) 2:=⟨(one_le_div kr).mpr (Nat.cast_le.mpr p.1.le),
      (div_le_iff₀ kr).mpr (by exact_mod_cast p.2.trans u2)⟩
    exact hurwitz_aspect_partial_grid_error lp np lv v2 a0 _ (right _ pos)
  have comp:‖hurwitzAspectGridTo K U m F-hurwitzAspectGridTo K U m g‖≤2*(6*A*((n:ℝ)/L)^(1/3:ℝ)):=by
    rw [hurwitzAspectGridTo,hurwitzAspectGridTo,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤ m/(K:ℝ))]
    apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum loc)) (by positivity:(0:ℝ)≤ m/(K:ℝ))).trans
    rw [sum_const,nsmul_eq_mul,←mul_assoc];exact mul_le_mul_of_nonneg_right (hurwitz_aspect_partial_grid_mass kp mp u2) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzAspectGridTo K U m g) _).trans
  apply (add_le_add comp (hurwitz_aspect_partial_grid_error kp mp ku u2 a0 g h)).trans
  linarith only [mul_nonneg a0 (Real.rpow_nonneg (show (0:ℝ)≤ m/(K:ℝ) by positivity) (1/3:ℝ))]

end YoungWu
end

-- AspectGainRectangle
section
open Real MeasureTheory Finset
namespace YoungWu

theorem hurwitz_aspect_grid_rectangle {K L m n:ℕ} (kp:0<K) (lp:0<L) (mp:0 < m) (np:0<n)
    {A:ℝ} (a0:0≤A) (f:ℝ→ℝ→ℂ)
    (left:∀y∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (fun x=>f x y))
    (right:∀x∈Set.Icc (1:ℝ) 2,HurwitzAspectRegular A (f x)):
    ‖hurwitzAspectGrid K m (fun x=>hurwitzAspectGrid L n (f x))-
      (∫x in (1:ℝ)..2,∫y in (1:ℝ)..2,f x y)‖≤
      12*A*(((m:ℝ)/K)^(1/3:ℝ)+((n:ℝ)/L)^(1/3:ℝ)):=by
  let g:=fun x:ℝ=>∫y in (1:ℝ)..2,f x y
  let F:=fun x:ℝ=>hurwitzAspectGrid L n (f x)
  let S:=(Ioc K (2*K)).filter (fun k=>m∣k)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have h:HurwitzAspectRegular A g:=by
    refine ⟨fun x hx=>(right x hx).integral_cap,?_⟩
    intro x hx u hu
    dsimp only [g]
    rw [←intervalIntegral.integral_sub (right x hx).integrable (right u hu).integrable]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A*|x-u|^(1/3:ℝ)) ?_).trans_eq
    · norm_num
    · intro y hy;rw [Set.uIoc_of_le (by norm_num:(1:ℝ)≤2)] at hy
      exact (left y (Set.Ioc_subset_Icc_self hy)).diff x hx u hu
  have loc (k:ℕ) (hk:k∈S):‖F ((k:ℝ)/K)-g ((k:ℝ)/K)‖≤6*A*((n:ℝ)/L)^(1/3:ℝ):=by
    have p:=mem_Ioc.mp (mem_filter.mp hk).1
    have pos:(k:ℝ)/K∈Set.Icc (1:ℝ) 2:=⟨(one_le_div kr).mpr (Nat.cast_le.mpr p.1.le),
      (div_le_iff₀ kr).mpr (by exact_mod_cast p.2)⟩
    exact hurwitz_aspect_grid_error lp np a0 _ (right _ pos)
  have comp:‖hurwitzAspectGrid K m F-hurwitzAspectGrid K m g‖≤2*(6*A*((n:ℝ)/L)^(1/3:ℝ)):=by
    rw [hurwitzAspectGrid,hurwitzAspectGrid,←smul_sub,←sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤ m/(K:ℝ))]
    apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum loc)) (by positivity:(0:ℝ)≤ m/(K:ℝ))).trans
    rw [sum_const,nsmul_eq_mul,←mul_assoc];exact mul_le_mul_of_nonneg_right (hurwitz_aspect_grid_mass kp mp) (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzAspectGrid K m g) _).trans
  apply (add_le_add comp (hurwitz_aspect_grid_error kp mp a0 g h)).trans
  linarith only [mul_nonneg a0 (Real.rpow_nonneg (show (0:ℝ)≤ m/(K:ℝ) by positivity) (1/3:ℝ))]

end YoungWu
end

-- AspectGainGeometric
section
open Real Filter Finset
open scoped Topology
namespace YoungWu

noncomputable def hurwitzAspectStep:ℝ:=Real.exp (-(log 2)/4)
noncomputable def hurwitzAspectLoss:ℝ:=Real.exp (-(log 2)/12)

theorem hurwitz_aspect_step_pos:0<hurwitzAspectStep:=exp_pos _
theorem hurwitz_aspect_loss_pos:0<hurwitzAspectLoss:=exp_pos _
theorem hurwitz_aspect_step_small:hurwitzAspectStep<1:=exp_lt_one_iff.mpr (by
  have h:0<log 2:=log_pos (by norm_num);linarith)
theorem hurwitz_aspect_loss_small:hurwitzAspectLoss<1:=exp_lt_one_iff.mpr (by
  have h:0<log 2:=log_pos (by norm_num);linarith)

theorem hurwitz_aspect_step_power (n:ℕ):
    ((2:ℝ)^n)^(-(1/4):ℝ)=hurwitzAspectStep^n:=by
  rw [hurwitzAspectStep,←Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity),log_pow]
  congr 1;ring

theorem hurwitz_aspect_loss_power (n:ℕ):
    ((2:ℝ)^n)^(-(1/3):ℝ)=hurwitzAspectStep^n*hurwitzAspectLoss^n:=by
  rw [hurwitzAspectStep,hurwitzAspectLoss,←Real.exp_nat_mul,←Real.exp_nat_mul,
    ←Real.exp_add,Real.rpow_def_of_pos (by positivity),log_pow]
  congr 1;ring

noncomputable def hurwitzAspectSeries (f:ℕ→ℂ):ℂ:=f 0+∑'n:ℕ,(f (n+1)-f n)

theorem hurwitz_aspect_gain_telescope (f:ℕ→ℂ) {B:ℝ} (_b0:0≤B)
    (h:∀n:ℕ,‖f (n+1)-f n‖≤B*hurwitzAspectStep^n):
    Summable (fun n:ℕ=>‖f (n+1)-f n‖) ∧ Tendsto f atTop (𝓝 (hurwitzAspectSeries f)) ∧
    ∀n:ℕ,‖f n-hurwitzAspectSeries f‖≤(B*(1-hurwitzAspectStep)⁻¹)*hurwitzAspectStep^n:=by
  let r:=hurwitzAspectStep
  have G:=hasSum_geometric_of_lt_one hurwitz_aspect_step_pos.le hurwitz_aspect_step_small
  let D:=fun n:ℕ=>f (n+1)-f n
  have su:Summable (fun n=>‖D n‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h (G.summable.mul_left B)
  have eq (N:ℕ):(∑n∈range N,D n)=f N-f 0:=sum_range_sub f N
  refine ⟨su,?_,?_⟩
  · apply (su.of_norm.hasSum.tendsto_sum_nat.const_add (f 0)).congr
    intro N;rw [eq];abel
  · intro N
    have a:=su.of_norm.sum_add_tsum_nat_add N
    rw [eq] at a
    have delta:f N-hurwitzAspectSeries f= -(∑'n:ℕ,D (n+N)):=by
      change f N-(f 0+∑'n:ℕ,D n)=_
      rw [←a];abel
    have tail (n:ℕ):‖D (n+N)‖≤(B*r^N)*r^n:=(h _).trans_eq (by dsimp only [r];rw [pow_add];ring)
    rw [delta,norm_neg]
    exact (tsum_of_norm_bounded (G.mul_left (B*r^N)) tail).trans_eq (by dsimp only [r];ring)

end YoungWu
end
