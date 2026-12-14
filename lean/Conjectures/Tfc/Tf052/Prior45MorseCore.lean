import Conjectures.Tfc.Tf052.Prior45MorseBase

-- Local version of Tf011SmoothTests, N11.Morse (Goldbach Proofs, Apache-2.0).
-- The bounded wave test below replaces global comparison by local optimality.
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 Filter Set Topology N11 N11.Morse
open MeasureTheory renaming volume → dv
namespace LocalMorse
open Spectral079
variable {B:R}
variable {P:Parameters} {U:Profile P.N} {w:R→R} {T:Op P.N}
 {r f:H P.N} {h:Profile P.N}

structure LocalGround (P : Parameters) (U : Profile P.N) : Prop where
 isAdmissible : P.IsAdmissible
 isSolution : IsSolution P U
 isPohozaevCompetitor : IsPohozaevCompetitor P U
 first : ∀ {h : Profile P.N} {B c d : ℝ},
   AEMeasurable h dv → 0 ≤ B → (∀ᵐ x ∂dv, |h x| ≤ B) →
   Tendsto (fun t => (localEnergy P (wave P U h (Real.sqrt t))-localEnergy P U)/t)
     (𝓝[>] (0:ℝ)) (𝓝 c) →
   Tendsto (fun t => (interaction P (wave P U h (Real.sqrt t))-interaction P U)/t)
     (𝓝[>] (0:ℝ)) (𝓝 d) → 0 ≤ c - d/(2*P.p)

structure Law (P:Parameters) (U:Profile P.N) (w:R→R)
  (T:Op P.N) (r:H P.N):Prop where
 hg:LocalGround P U
 ht:Acts P.alpha w T
 dens:∀ᵐ x∂dv, |U x|^P.p=√(w ‖x‖)*r.val x
 lin:∀ᵐ x∂dv,r.val x*(T r).val x=absPow 2 U x+absPow P.q U x
 sqr:∀ᵐ x∂dv,r.val x^2=
  (2/P.p-1)*absPow 2 U x+(P.q/P.p-1)*absPow P.q U x
lemma local_d (s:Law P U w T r) (H:AEMeasurable h dv)
  (hB:0≤B) (hb:∀ᵐ x∂dv, |h x| ≤B)
  (E:∀ᵐ x∂dv,f.val x=r.val x*h x)
  (ht:inner R f (T r)=0):
  HasDerivWithinAt (fun t=>cost dv P.p P.q (absPow 2 U) (absPow P.q U) h
   (√t)) (‖f‖^2/(2*P.p)) (Ioi 0) 0:=by
 have a:=s.hg.isAdmissible
 have i:=s.hg.isSolution.1
 have ha:Integrable (absPow 2 U) dv:=i.absPow_integrable_between a le_rfl a.q_gt_two.le
 have C:Integrable (absPow P.q U) dv:=i.localLq_integrable a.q_pos
 let p:=P.p
 let q:=P.q
 let A:=absPow 2 U
 let D:=absPow P.q U
 have hp:0<p:=a.p_pos
 have Q:0<q:=a.q_pos
 have non (k:R) (x:X P.N):0≤absPow k U x:=rn (absN _) _
 obtain ⟨ua,va⟩:=power ha (non _) H hB hb (2/p)
 obtain ⟨uc,vc⟩:=power C (non _) H hB hb (q/p)
 let F t:=(J dv A h (2/p) t+J dv D h (q/p) t)/p
 have hd:∀ᶠ t in 𝓝 (0:R),HasDerivAt (cost dv p q A D h) (F t) t:=by
  filter_upwards[ua,uc]with t h1 h₂
  exact ((h1.div_const 2).add (h₂.div_const q)).congr_deriv (by unfold F A D;field_simp)
 have e:F 0=0:=by
  simp only[F,J,zm,aZ,Real.one_rpow,om,div_eq_zero_iff,hp.ne',or_false]
  have hb':∀ᵐ x∂dv,‖h x‖≤B:=by simpa only[nabs]
  unfold A D
  rw[←integral_add (ha.mul_bdd H.aestronglyMeasurable hb')
   (C.mul_bdd H.aestronglyMeasurable hb'),←ht]
  change _=inner R f.val (T r).val
  rw[iL2]
  apply ic
  filter_upwards[s.lin,E]with x hx Y
  rw[ia,Y,←add_mul,←hx]
  ring
 apply (sqrt_parameter e hd ((va.add vc).div_const p)).congr_deriv
 have h2:(2/p-1)*(∫x,A x*h x^2)+(q/p-1)*(∫x,D x*h x^2)=‖f‖^2:=by
  have hb':∀ᵐ x∂dv,‖h x^2‖≤B^2:=by
   filter_upwards[hb]with x hx
   simpa only[norm_pow,nabs]using pow_le_pow_left₀ (absN _) hx 2
  have M:AEStronglyMeasurable (fun x=>h x^2) dv:=(H.pow_const _).aestronglyMeasurable
  unfold A D
  rw[←imul,←imul,←integral_add ((ha.mul_bdd M hb').const_mul _)
   ((C.mul_bdd M hb').const_mul _),show ‖f‖=‖f.val‖ from rfl,norm_sq_integral]
  apply ic
  filter_upwards[s.sqr,E]with x hx Y
  rw[Y,mul_pow,hx]
  unfold p q
  ring
 rw[←h2]
 unfold p q A D
 ring
lemma tangent (s:Law P U w T r) (hh:AEMeasurable h dv)
  (hB:0≤B) (hb:∀ᵐ x∂dv, |h x| ≤B)
  (E:∀ᵐ x∂dv,f.val x=r.val x*h x)
  (ht:inner R f (T r)=0):
  0≤ inner R f ((ContinuousLinearMap.id R (H P.N)-T) f):=by
 let C t:=cost dv P.p P.q (absPow 2 U) (absPow P.q U) h (√t)
 let z t:=wave P U h (√t)
 have a:=s.hg.isAdmissible
 have u:=s.hg.isPohozaevCompetitor
 have et:∀ᶠ t in 𝓝[>] (0:R), |√t| <1/(2*(B+1)):=
  ((Real.continuous_sqrt.abs.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
   (gnh (by rw[Real.sqrt_zero,abs_zero];positivity))
 have e:=et.mono fun t h'=>trial a.p_pos u.1 u.2.1 hh hB hb h'
 have hc:=(hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)).mp
  (local_d s hh hB hb E ht)
 change Tendsto (fun t=> slope C 0 t) _ _ at hc
 simp only[slope_def_field,sZ]at hc
 have h0:C 0=localEnergy P U:=by
  simp only[C,cost,I,Real.sqrt_zero,zm,aZ,Real.one_rpow,mO,
   absPow,Real.rpow_two,localEnergy,massL2,localLq,lebesgue]
 have H:0≤‖f‖^2/(2*P.p)-inner R f (T f)/(2*P.p):=by
  refine s.hg.first hh hB hb
   (hc.congr' (e.mono fun t X=>by dsimp;rw[X.2.1,←h0])) ?_
  apply tc.congr'
  filter_upwards[e,self_mem_nhdsWithin]with t h' ht0
  have eq:interaction P (z t)=inner R (r+√t•f) (T (r+√t•f)):=by
   apply pay s.ht
   filter_upwards[h'.2.2,s.dens,E,Lp.coeFn_add r.val (√t•f.val),
    lps (√t) f.val]with x X Y hy' h1 h2
   change |wave P U h (√t) x|^P.p=_*(r.val+√t•f.val) x
   rw[X,Y,h1,Pi.add_apply,h2,psm,smm,hy']
   ring
  have h0':=mem_Ioi.mp ht0
  rw[eq,symmetric_expand T s.ht.sym,ht,pay s.ht s.dens,sqt h0'.le]
  simp[h0'.ne']
 rw[←sub_div,le_div_iff₀ (mP two_pos a.p_pos),zm]at H
 simpa only[sub_apply,ContinuousLinearMap.id_apply,isr,real_inner_self_eq_norm_sq]
  using H
lemma all_tangent (s:Law P U w T r) (hr:∀ᵐ x∂dv,0<r.val x)
  (ht:inner R f (T r)=0):
  0≤ inner R f ((ContinuousLinearMap.id R (H P.N)-T) f):=by
 have hn:0< inner R r (T r):=by
  rw[←pay s.ht s.dens]
  exact s.hg.isPohozaevCompetitor.interaction_pos s.hg.isAdmissible
 obtain ⟨g,G,hb⟩:=dense r f
 let c k:=inner R (g k) (T r)/inner R r (T r)
 let v k:=g k-c k•r
 have V:Tendsto v atTop (𝓝 f):=by
  have h:Tendsto c atTop (𝓝 0):=by
   simpa only[ht,zero_div,c] using
    (G.inner (tc (x:=T r))).div_const (inner R r (T r))
  simpa only[v,zero_smul,sZ]using G.sub (h.smul (tc (x:=r)))
 let L:=ContinuousLinearMap.id R (H P.N)-T
 refine ge_of_tendsto (V.inner (L.continuous.continuousAt.tendsto.comp V)) ?_
 filter_upwards with k
 let h x:=(g k).val x/r.val x-c k
 refine tangent (f:=v k) (h:=h) (B:=(k:R)+|c k|) s
  (((lpm _).aemeasurable.div (lpm _).aemeasurable).sub aemeasurable_const)
  (by positivity) ?_ ?_ ?_
 ·filter_upwards[hb k]with x X using
   (abs_sub _ _).trans (add_le_add_left X _)
 ·filter_upwards[hr,Lp.coeFn_sub (g k).val (c k•r.val),lps (c k) r.val]
   with x X h1 h2
  change ((g k).val-c k•r.val) x=_
  rw[h1,psb,h2,psm,smm]
  unfold h
  field_simp
 ·rw[show v k=g k-c k•r from rfl,inner_sub_left]
  exact sub_eq_zero.mpr ((real_inner_smul_left r (T r) (c k)).trans (dm _ hn.ne')).symm
lemma build {u v:R→R} (hp:P.p<2) (U:Slide015.Full P u v)
  (G:LocalGround P (fun x=>u ‖x‖))
  (hw:Wt P.N P.alpha (wt P.p P.q u)) (ht:Acts P.alpha (wt P.p P.q u) T):
  ∃r,Law P (fun x=>u ‖x‖) (wt P.p P.q u) T r∧
   (∀ᵐ x∂dv,0<r.val x)∧
   ∀ᵐ x∂dv,r.val x=
    (2/P.p-1)*co P u (2-P.p) x+(P.q/P.p-1)*co P u (P.q-P.p) x∧
    (T r).val x=co P u (2-P.p) x+co P u (P.q-P.p) x:=by
 let V (x:X P.N):=u ‖x‖
 let s (x:X P.N):=√(wt P.p P.q u ‖x‖)
 let W x:=V x^P.p/s x
 let a:=co P u (2-P.p)
 let b:=co P u (P.q-P.p)
 have pu (x:X P.N):0<V x:=U.pos _ (nN x)
 have ps (x:X P.N):0< s x:=rtP (hw.pos _ (nN x))
 have C:=G.isAdmissible
 have eq (x):W x=(2/P.p-1)*a x+(P.q/P.p-1)*b x∧
   W x*a x=absPow 2 V x∧W x*b x=absPow P.q V x:=by
  simp only[absPow,absP (pu x)]
  exact scalar C.p_pos hp C.q_gt_p (pu x) (ps x) (sqt (hw.pos _ (nN x)).le)
 have e (x):W x^2=(2/P.p-1)*absPow 2 V x+(P.q/P.p-1)*absPow P.q V x:=by
  rw[←(eq x).2.1,←(eq x).2.2]
  linear_combination W x*(eq x).1
 have hR:MemLp W 2 dv:=by
  have M:Measurable W:=((U.bounded.comp measurable_norm).pow_const _).div (C11.measurable hw).sqrt
  apply (memLp_two_iff_integrable_sq M.aestronglyMeasurable).mpr
  simp_rw[e]
  have h:=G.isSolution.1
  exact ((h.absPow_integrable_between C le_rfl C.q_gt_two.le).const_mul _).add
   ((h.localLq_integrable C.q_pos).const_mul _)
 let r:H P.N:=⟨hR.toLp W,fun y=>u y^P.p/√(wt P.p P.q u y),hR.coeFn_toLp⟩
 have hr:∀ᵐ x∂dv,r.val x=W x:=hR.coeFn_toLp
 have h0:∀ᵐ x∂dv,V x^P.p=s x*r.val x:=by
  filter_upwards[hr]with x hx
  rw[hx,show W x=V x^P.p/s x from rfl,md _ (ps x).ne']
 have h1:∀ᵐ x∂dv,(T r).val x=a x+b x:=by
  filter_upwards[ht.act r]with x hx
  have hi:(∫y,rieszKernel P.N P.alpha (x-y)*s y*r.val y)=v ‖x‖:=by
   rw[U.potential]
   apply ic
   filter_upwards[h0]with y Y
   rw[mA,←Y]
  rw[hx,hi,U.law _ (nN x)]
  unfold a b co
  ring
 refine ⟨r,⟨G,ht,?_,?_,?_⟩,?_,?_⟩
 ·filter_upwards[h0]with x hx
  rw[absP (pu x)]
  exact hx
 ·filter_upwards[hr,h1]with x hx Y
  rw[hx,Y,mul_add,(eq x).2.1,(eq x).2.2]
 ·filter_upwards[hr]with x hx using (congrArg (·^(2:ℕ)) hx).trans (e x)
 ·filter_upwards[hr]with x hx
  rw[hx]
  exact dP (rP (pu _) _) (ps _)
 ·filter_upwards[hr,h1]with x hx Y using ⟨hx.trans (eq x).1,Y⟩
lemma conclude {a b:Profile P.N} (Q:P.q≤2*P.p)
  (s:Law P U w T r) (hr:∀ᵐ x∂dv,0<r.val x)
  (ha:Measurable a) (hb:Measurable b) (pa:∀x,0<a x) (pb:∀x,0<b x)
  (E:∀ᵐ x∂dv,r.val x=(2/P.p-1)*a x+(P.q/P.p-1)*b x∧
   (T r).val x=a x+b x):
  Neg T∧∀f:H P.N,T f=f→
   (Integrable (fun x=>a x*f.val x) dv∧(∫x,a x*f.val x)=0)∧
   (Integrable (fun x=>b x*f.val x) dv∧(∫x,b x*f.val x)=0):=by
 have h (x):=(pa x).trans (lt_add_of_pos_right (a x) (pb x))
 have ma:MemLp a 2 dv:=by
  apply (lpm (T r).val).mono ha.aestronglyMeasurable
  filter_upwards[E]with x X
  rw[X.2,n0 (pa x).le,n0 (h x).le]
  exact aR (pb x).le
 have mb:MemLp b 2 dv:=by
  apply (lpm (T r).val).mono hb.aestronglyMeasurable
  filter_upwards[E]with x X
  rw[X.2,n0 (pb x).le,n0 (h x).le]
  exact le_add_of_nonneg_left (pa x).le
 let A:=moment (H P.N) a ma
 let B:=moment (H P.N) b mb
 let L:=ContinuousLinearMap.id R (H P.N)-T
 have S:L.toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub s.ht.sym
 have ec (x:H P.N):inner R x (T r)=(A+B) x:=by
  have ht:=pairing_of_ae (H P.N) ma mb 1 1 (T r)
   (E.mono fun y Y=>by simpa only[om]using Y.2) x
  simpa only[om,lad,A,B]using ht
 have eh (x:H P.N):inner R x (L r)=(2/P.p-2)*A x+(P.q/P.p-2)*B x:=by
  have e:inner R x r=(2/P.p-1)*A x+(P.q/P.p-1)*B x:=
   pairing_of_ae (H P.N) ma mb _ _ r (E.mono fun _ Y=>Y.1) x
  change inner R x (r-T r)=_
  rw[isr,e,ec,lad]
  ring
 have C:=s.hg.isAdmissible
 have hp:=C.p_pos
 have hn:inner R r (L r)<0:=by
  have fa:0<A r:=moment_pos _ (NeZero.ne _) a ma (aa _ pa) r hr
  have fb:0<B r:=moment_pos _ (NeZero.ne _) b mb (aa _ pb) r hr
  rw[eh]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
   (sub_neg.mpr ((divLT hp).mpr (by linarith [C.p_gt_one]))) fa)
   (mul_nonpos_of_nonpos_of_nonneg (snp ((div_le_iff₀ hp).mpr Q)) fb.le)
 have htan (x:H P.N) (X:(A+B) x=0):0≤ inner R x (L x):=
  all_tangent s hr ((ec x).trans X)
 refine ⟨Gal.of_index (L:=L) S ⟨r,hn⟩ (negative_rank_one _ _ htan),?_⟩
 intro x X
 have hne:=(div_lt_div_of_pos_right C.q_gt_two hp).ne
 have Z:L.toLinearMap x=0:=sub_eq_zero.mpr X.symm
 obtain ⟨e1,e2⟩:=two_null_moments hne A B L.toLinearMap S htan r hn eh x Z
 exact ⟨⟨ma.integrable_mul (lpm _),(moment_apply _ _ ma x).symm.trans e1⟩,
  ⟨mb.integrable_mul (lpm _),(moment_apply _ _ mb x).symm.trans e2⟩⟩
end LocalMorse
lemma morseCore {P:Parameters} {u v:R→R} (hp:P.p<2) (Q:P.q≤2*P.p)
  (U:Slide015.Full P u v) (G:LocalMorse.LocalGround P (fun x=>u ‖x‖))
  {T:Op P.N} (hw:Wt P.N P.alpha (wt P.p P.q u))
  (ht:Acts P.alpha (wt P.p P.q u) T):
  Neg T∧∀f:H P.N,T f=f→
   Moment P.p P.q u f (2-P.p)∧Moment P.p P.q u f (P.q-P.p):=by
 obtain ⟨r,s,hr,E⟩:=LocalMorse.build hp U G hw ht
 have M (k):Measurable (Morse.co P u k):=
  ((U.bounded.comp measurable_norm).pow_const k).mul
   ((hw.cont.comp_continuous continuous_norm fun x:X P.N=>nN x).sqrt.measurable)
 have h (k) (x:X P.N):0<Morse.co P u k x:=
  mP (rP (U.pos _ (nN x)) _)
   (rtP (hw.pos _ (nN x)))
 exact LocalMorse.conclude Q s hr (M _) (M _) (h _) (h _) E
end TF45
