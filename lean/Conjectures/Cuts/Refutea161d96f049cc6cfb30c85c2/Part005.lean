import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part004

section
namespace GS
structure RB where
 d:ℕ
 positive:0<d
abbrev tF[cfg:Inhabited RB]:ℕ:=cfg.default.d
theorem tp[cfg:Inhabited RB]:0<tF:=
 cfg.default.positive
theorem fp[Inhabited RB]:(0:ℝ)<tF:=by
 exact_mod_cast tp
end GS
section
open GS
section
namespace GS.Pr
noncomputable section
def L[Inhabited RB]:ℕ:=gp.degree tF
def el[Inhabited RB]:ℕ:=16*L*(L+1)
theorem eL[Inhabited RB]:2<=el:=by
 have h:=(gp.dg tF).1
 change 2<=16*gp.degree tF*(gp.degree tF+1)
 nlinarith
theorem ca [Inhabited RB]:(el:ℝ)=gp.el (L:ℝ):=by
 simp [el,gp.el]
theorem pG [Inhabited RB]:gp.PG (L:ℝ):=
 gp.bG tF
def alpha[Inhabited RB]:ℝ:=1/((2:ℝ)^20*(L:ℝ)^4)
def delta[Inhabited RB]:ℝ:=8*(L:ℝ)*((L:ℝ)+1)*alpha
def E1[Inhabited RB]:ℝ:=2*delta
def et[Inhabited RB]:ℝ:=1/(8*(el:ℝ))
def rP[Inhabited RB]:ℝ:=1-delta+alpha
def th[Inhabited RB](k:ℕ):ℝ:=(k:ℝ)^(-E1)
def N[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^(2-delta)⌋₊
def nS[Inhabited RB](k:ℕ):ℕ:=N k/2
def R[Inhabited RB](k:ℕ):ℝ:=(k:ℝ)^delta
def M1[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^alpha/2⌋₊
def rh[Inhabited RB](k:ℕ):ℕ:=
 ⌊(nS k:ℝ)*(M1 k:ℝ)/((16*(tF:ℝ))*(el:ℝ)*(k:ℝ))⌋₊
theorem ep [Inhabited RB]:0<el:=lt_of_lt_of_le (by decide:0<2) eL
theorem aP[Inhabited RB]:0<alpha:=pG.aP
theorem Dp[Inhabited RB]:0<delta:=pG.aP.trans pG.da
theorem dt[Inhabited RB]:delta<2:=by
 have h:2*delta<3/8:=pG.rH
 linarith
theorem Ep[Inhabited RB]:0<E1:=by unfold E1;linarith[Dp]
theorem eP[Inhabited RB]:0<et:=by rw[et,ca];exact pG.rmp
theorem eA[Inhabited RB]:(el:ℝ)*alpha=2*delta:=by rw[ca];exact pG.ea
theorem rbp [Inhabited RB]:0<rP:=lt_trans (by norm_num:(0:ℝ)<5/8) pG.RD
theorem rBG[Inhabited RB]:1-E1<rP:=pG.rds
theorem rbg[Inhabited RB]:(5/8:ℝ)<rP:=pG.RD
theorem rcp[Inhabited RB]:-3/8+delta-alpha<(0:ℝ):=pG.rrc
theorem Rn[Inhabited RB]:-3/8+delta<(0:ℝ):=pG.rbt
end
end GS.Pr
end
section
namespace GS.Asymptotics
open Filter Topology
open Pr
noncomputable section
theorem nf:Tendsto (fun x:ℝ=>⌊x⌋₊) atTop atTop:=
 tendsto_nat_floor_atTop
theorem lz {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>Real.log (k:ℝ)/(k:ℝ)^a) atTop (𝓝 0):=
 (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
  tendsto_natCast_atTop_atTop
theorem rnm {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^(-a)*Real.log (k:ℝ)) atTop (𝓝 0):=by
 apply (lz ha).congr
 intro k
 rw [Real.rpow_neg (Nat.cast_nonneg k)]
 ring
theorem rml {a:ℝ}(ha:a<0):
  Tendsto (fun k:ℕ=>(k:ℝ)^a*Real.log (k:ℝ)) atTop (𝓝 0):=by
 simpa only [neg_neg] using rnm (neg_pos.mpr ha)
theorem Na [Inhabited RB]:Tendsto N atTop atTop:=
 nf.comp (nt (sub_pos.mpr dt))
theorem nA [Inhabited RB]:Tendsto nS atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [Na.eventually_ge_atTop (2*b)] with k hk
 dsimp [nS]
 omega
theorem MT [Inhabited RB]:Tendsto M1 atTop atTop:=
 nf.comp
  ((nt aP).atTop_div_const (by norm_num:(0:ℝ)<2))
theorem ee[Inhabited RB]:∀ᶠ k in atTop,el<=M1 k:=
 MT.eventually_ge_atTop el
theorem Nq [Inhabited RB]:
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(N k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(2-delta)):=
 Asymptotics.isEquivalent_nat_floor.comp_tendsto
  (nt (sub_pos.mpr dt))
theorem eQ [Inhabited RB]:
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(nS k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(2-delta)/2):=by
 have he:=Asymptotics.isEquivalent_nat_floor.comp_tendsto
  ((nt (sub_pos.mpr dt)).atTop_div_const
   (by norm_num:(0:ℝ)<2))
 simpa only [Function.comp_def,Nat.floor_div_ofNat,nS,N] using he
theorem Me [Inhabited RB]:
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(M1 k:ℝ))
   (fun k:ℕ=>(k:ℝ)^alpha/2):=
 Asymptotics.isEquivalent_nat_floor.comp_tendsto
  ((nt aP).atTop_div_const (by norm_num:(0:ℝ)<2))
theorem RR [Inhabited RB]:
  Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(nS k:ℝ)*M1 k/(16*tF*el*(k:ℝ)))
   (fun k:ℕ=>(k:ℝ)^rP/(64*tF*el)):=by
 apply ((eQ.mul Me).div Asymptotics.IsEquivalent.refl).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have hp:(0:ℝ)<k:=by exact_mod_cast hk
 change ((k:ℝ)^(2-delta)/2)*((k:ℝ)^alpha/2)/_=_
 rw [show rP=(2-delta+alpha)-1 by unfold rP;ring,
  Real.rpow_sub hp (2-delta+alpha) 1,Real.rpow_add hp (2-delta) alpha,Real.rpow_one]
 dsimp
 have hl:(0:ℝ)<el:=by exact_mod_cast ep
 field_simp [fp.ne',hl.ne',hp.ne']
 ring
theorem rA [Inhabited RB]:
  Tendsto (fun k:ℕ=>(nS k:ℝ)*(M1 k:ℝ)/
   ((16*(tF:ℝ))*(el:ℝ)*(k:ℝ))) atTop atTop:=by
 apply RR.symm.tendsto_atTop
 exact (nt rbp).atTop_div_const
  (mul_pos (mul_pos (by norm_num) fp) (by exact_mod_cast ep))
theorem rg [Inhabited RB]:
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(rh k:ℝ))
   (fun k:ℕ=>(k:ℝ)^rP/(64*tF*el)):=by
 apply Asymptotics.IsEquivalent.trans _ RR
 exact Asymptotics.isEquivalent_nat_floor.comp_tendsto rA
theorem Ra[Inhabited RB]:Tendsto rh atTop atTop:=
 nf.comp rA
theorem mH {m r:ℕ} (hr:2<=r) (hm:r<=m):
  ((m:ℝ)/2)*((m - 2).choose (r - 2):ℝ)/(m.choose r:ℝ)=
   (r:ℝ)*((r:ℝ) - 1)/(2*((m:ℝ) - 1)):=by
 have hc:(m.choose r:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos hm).ne'
 have hm2:(2:ℝ)<=m:=by exact_mod_cast hr.trans hm
 have hm1:(m:ℝ) - 1≠0:=by linarith
 have he:(m.choose r:ℝ)*(r.choose 2:ℝ)=
   (m.choose 2:ℝ)*((m - 2).choose (r - 2):ℝ):=by
  exact_mod_cast (Nat.choose_mul (n:=m) (k:=r) (s:=2) hr)
 rw [Nat.cast_choose_two ℝ r,Nat.cast_choose_two ℝ m] at he
 field_simp at he
 field_simp [hc,hm1]
 nlinarith [he]
theorem Hf{x:ℝ}(hx:2<=x):x/2<=(⌊x⌋₊:ℝ):=by
 have hf:=Nat.lt_floor_add_one x
 linarith
theorem Hd{b d:ℕ}(hd:0<d)(HB:2*d<=b):
  (b:ℝ)/(2*(d:ℝ))<=((b/d:ℕ):ℝ):=by
 have hd0:(0:ℝ)<d:=by exact_mod_cast hd
 have Hh0:2*(d:ℝ)<=b:=by exact_mod_cast HB
 have hx:(2:ℝ)<=(b:ℝ)/(d:ℝ):=(le_div_iff₀ hd0).mpr Hh0
 have h:=Hf hx
 rw[Nat.floor_div_eq_div] at h
 simpa only[div_div,mul_comm] using h
theorem eJ:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=10001*Real.log (p:ℝ):=by
 have hLO:Tendsto (fun p:ℕ=>Real.log (p:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have Hlo:Tendsto (fun p:ℕ=>Real.log (Real.log (p:ℝ))) atTop atTop:=
  Real.tendsto_log_atTop.comp hLO
 filter_upwards [hLO.eventually_ge_atTop 1,Hlo.eventually_ge_atTop 1]
  with p hp hpp
 have HN:0<=10000*Real.log (p:ℝ):=by positivity
 have Hn:0<Real.log (Real.log (p:ℝ)):=by linarith
 have hdiv:10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))<=
   10000*Real.log (p:ℝ):=by
  apply (div_le_iff₀ Hn).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpp HN
 have hc:=Nat.ceil_lt_add_one (div_nonneg HN (le_of_lt Hn))
 change (⌈10000*Real.log (p:ℝ)/Real.log (Real.log (p:ℝ))⌉₊:ℝ)<=_
 linarith
theorem lP {p:ℕ}(hp:2<=Nat.sqrt p):p<=(Nat.sqrt p)^4:=by
 have Hq:Nat.sqrt p+1<=Nat.sqrt p*Nat.sqrt p:=by
  have hm:=Nat.mul_le_mul_right (Nat.sqrt p) hp
  omega
 calc
  p<=(Nat.sqrt p+1)^2:=(Nat.lt_succ_sqrt' p).le
  _<=(Nat.sqrt p*Nat.sqrt p)^2:=Nat.pow_le_pow_left Hq _
  _=Nat.sqrt p^4:=by ring
theorem ej:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=40004*Real.log (Nat.sqrt p:ℝ):=by
 filter_upwards [eJ,nT.eventually_ge_atTop 2,
  eventually_ge_atTop (1:ℕ)] with p hJ hk hp
 have hp0:(0:ℝ)<p:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
 have hpow:(p:ℝ)<=(Nat.sqrt p:ℝ)^(4:ℕ):=by
  exact_mod_cast lP hk
 have hLO:=Real.log_le_log hp0 hpow
 rw [Real.log_pow] at hLO
 norm_num only [Nat.cast_ofNat] at hLO
 linarith
theorem Jz {a:ℝ} (ha:a<0):
   Tendsto (fun p:ℕ=>(J p:ℝ)*(Nat.sqrt p:ℝ)^a) atTop (𝓝 0):=by
 have hu:Tendsto (fun p:ℕ=>40004*
     ((Nat.sqrt p:ℝ)^a*Real.log (Nat.sqrt p:ℝ))) atTop (𝓝 0):=by
   simpa only [mul_zero,Function.comp_def] using
     ((rml ha).comp nT).const_mul 40004
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
 · exact Eventually.of_forall fun p=>
     mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
 · filter_upwards [ej] with p hp
   have hh:=mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) a)
   simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
theorem JZ {a:ℝ}(ha:a<0):
  Tendsto (fun p:ℕ=>((J p:ℝ)+1)*(Nat.sqrt p:ℝ)^a) atTop (𝓝 0):=by
 simpa only [add_mul,one_mul,zero_add,Function.comp_def] using
  (Jz ha).add
   ((nZ ha).comp nT)
theorem ez {f:ℕ->ℝ}(hf:Tendsto f atTop atTop)
  {c:ℝ}(hc:0<c):
  Tendsto (fun k=>Real.exp (-c*f k)) atTop (𝓝 0):=by
 have hpo:=hf.const_mul_atTop hc
 have Hn:=tendsto_neg_atTop_atBot.comp hpo
 simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp Hn
end
end GS.Asymptotics
end
end
section
open GS
section
noncomputable section
namespace GS.RA
open Filter Topology
open scoped BigOperators
open Pr GS.Asymptotics
def cH(r:ℕ):ℝ:=1/((2:ℝ)^r*(r.factorial:ℝ))
def sS[Inhabited RB](k:ℕ):ℝ:=(nS k:ℝ)*((M1 k).choose el:ℝ)
theorem c1 [Inhabited RB](r:ℕ):
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>((M1 k).choose r:ℝ))
   (fun k:ℕ=>cH r*(k:ℝ)^(alpha*(r:ℝ))):=by
 have h:=(isEquivalent_choose r).comp_tendsto MT
 apply (h.trans ((Me.pow r).div Asymptotics.IsEquivalent.refl)).congr_right
 exact Eventually.of_forall fun k=>by
  change ((k:ℝ)^alpha/2)^r/(r.factorial:ℝ)=_
  rw [div_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg k)]
  unfold cH
  ring
theorem sSe [Inhabited RB]:
  Asymptotics.IsEquivalent atTop sS
   (fun k:ℕ=>(cH el/2)*
    (k:ℝ)^(2-delta+alpha*(el:ℝ))):=by
 apply (eQ.mul (c1 el)).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 change (k:ℝ)^(2-delta)/2*
   (cH el*(k:ℝ)^(alpha*(el:ℝ)))=_
 rw [Real.rpow_add Hk]
 ring
theorem rE {f g:ℕ->ℝ}{a b c d:ℝ}
  (hf:Asymptotics.IsEquivalent atTop f (fun k:ℕ=>c*(k:ℝ)^a))
  (hg:Asymptotics.IsEquivalent atTop g (fun k:ℕ=>d*(k:ℝ)^b))(u:ℝ):
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(k:ℝ)^u*f k/g k)
   (fun k:ℕ=>(c/d)*(k:ℝ)^(u+a-b)):=by
 have he:Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(k:ℝ)^u*f k/g k)
   (fun k:ℕ=>(k:ℝ)^u*(c*(k:ℝ)^a)/(d*(k:ℝ)^b)):=
  (Asymptotics.IsEquivalent.refl.mul hf).div hg
 apply he.congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 rw [Real.rpow_sub Hk,Real.rpow_add Hk]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring
theorem te {f:ℕ->ℝ}{c a:ℝ}
  (hf:Asymptotics.IsEquivalent atTop f (fun k=>c*(k:ℝ)^a))
  (ha:a<0):Tendsto f atTop (𝓝 0):=by
 apply hf.symm.tendsto_nhds
 simpa only [mul_zero] using (nZ ha).const_mul c
theorem esS [Inhabited RB]:∀ᶠ k in atTop,0<sS k:=by
 filter_upwards [nA.eventually_ge_atTop 1,ee]
  with k hn hM
 exact mul_pos (by exact_mod_cast Nat.zero_lt_one.trans_le hn)
  (by exact_mod_cast Nat.choose_pos hM)
end GS.RA
end
end
end
section
open GS
section
namespace GS.RT
open Filter Topology
open Pr GS.Asymptotics RA
noncomputable section
def mC[Inhabited RB]:ℝ:=((4*(tF:ℝ)):ℝ)^el/(el.factorial:ℝ)
def sO[Inhabited RB](k:ℕ):ℕ:=⌊(2*(tF:ℝ))*(k:ℝ)*th k⌋₊
def dO[Inhabited RB](k:ℕ):ℕ:=rh k/el
def dE[Inhabited RB](k:ℕ):ℕ:=122*H k+12*sO k
def dF[Inhabited RB](k:ℕ):ℝ:=(4*(k:ℝ)^2)^dE k
def dL [Inhabited RB](k:ℕ):ℝ:=
 (dE k:ℝ)*Real.log (4*(k:ℝ)^2)
def dB[Inhabited RB](k:ℕ):ℝ:=16*(k:ℝ)^2*mC/sS k
def Rt[Inhabited RB](k:ℕ):ℝ:=
 dF k*dB k^dO k
theorem mN [Inhabited RB] : 0 < mC := by
 exact div_pos (pow_pos (mul_pos (by norm_num) fp : (0 : ℝ) < (4 * (tF : ℝ))) _)
  (by exact_mod_cast Nat.factorial_pos el)
theorem sn[Inhabited RB](k:ℕ):0<=sS k:=by
 unfold sS
 positivity
theorem dN [Inhabited RB] (k:ℕ):0<=dB k:=by
 exact div_nonneg
  (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) mN.le)
  (sn k)
theorem Dn[Inhabited RB](k:ℕ):0<=dF k:=by
 unfold dF
 positivity
theorem Rg [Inhabited RB] (k:ℕ):0<=Rt k:=
 mul_nonneg (Dn k) (pow_nonneg (dN k) _)
theorem dz [Inhabited RB]:Tendsto dB atTop (𝓝 0):=by
 have hc:Asymptotics.IsEquivalent atTop
   (fun _:ℕ=>16*mC)
   (fun k:ℕ=>(16*mC)*(k:ℝ)^(0:ℝ)):=by
  simpa only [Real.rpow_zero,mul_one] using
   (Asymptotics.IsEquivalent.refl (u:=fun _:ℕ=>16*mC))
 have he:=rE hc sSe (2:ℝ)
 have Hx:(2:ℝ)+0 - (2-delta+alpha*(el:ℝ))<0:=by
  nlinarith [eA,Dp]
 apply (te he Hx).congr
 intro k
 unfold dB
 rw [Real.rpow_two]
 ring
theorem fb [Inhabited RB]{p k:ℕ}(hp:p<=4*k^2):
  2*(p:ℝ)*mC/(sS k/2)<=dB k:=by
 have hp':(p:ℝ)<=4*(k:ℝ)^2:=by exact_mod_cast hp
 unfold dB
 rw [div_div_eq_mul_div]
 apply div_le_div_of_nonneg_right _ (sn k)
 calc
  2*(p:ℝ)*mC*2=4*(p:ℝ)*mC:=by ring
  _<=4*(4*(k:ℝ)^2)*mC:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' (by norm_num)) mN.le
  _=_:=by ring
theorem fx [Inhabited RB] {p k:ℕ} (hp:p<=4*k^2):
  (2*(p:ℝ)*mC/(sS k/2))^dO k<=
   dB k^dO k:=by
 apply pow_le_pow_left₀ _ (fb hp)
 exact div_nonneg
  (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg p)) mN.le)
  (div_nonneg (sn k) (by norm_num))
theorem sCC[Inhabited RB](k:ℕ):
  (sO k:ℝ)<=(2*(tF:ℝ))*(k:ℝ)*th k:=by
 apply Nat.floor_le
 unfold th
 positivity
theorem dT [Inhabited RB]:Tendsto dO atTop atTop:=by
 apply tendsto_atTop.2
 intro n
 filter_upwards [Ra.eventually_ge_atTop (n*el)] with k hk
 exact (Nat.le_div_iff_mul_le ep).2 hk
theorem Ed [Inhabited RB]:∀ᶠ k:ℕ in atTop,
  dL k<=(dO k:ℝ):=by
 let d:ℝ:=tF
 let l:ℝ:=el
 let c:ℝ:=1/(512*d*l^2)
 have hd:0<d:=fp
 have hl:0<l:=by dsimp [l];exact_mod_cast ep
 have hc:0<c:=by dsimp [c];positivity
 obtain ⟨f,hf,he⟩:=rg.exists_eq_mul
 filter_upwards [gs.lS rbg hc 488,
  gs.lS rBG hc (96*d),
  hf.eventually_const_lt (by norm_num:(1/2:ℝ)<1),he,eventually_ge_atTop (2:ℕ),
  Ra.eventually_ge_atTop (2*el)] with k hH hS hf he hk hb
 have HK:(2:ℝ)<=k:=by exact_mod_cast hk
 have Hk:(0:ℝ)<k:=by linarith
 have hLO:Real.log (4*(k:ℝ)^2)<=4*Real.log k:=by
  suffices Real.log (4*(k:ℝ)^2)<=Real.log ((k:ℝ)^4) by simpa only [Real.log_pow,Nat.cast_ofNat] using this
  apply Real.log_le_log (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (show 0<=(k:ℝ)^2-4 by nlinarith)]
 have Hr:=sCC k
 change (sO k:ℝ)<=(2*d)*(k:ℝ)*(k:ℝ)^(-E1) at Hr
 rw [Real.rpow_sub Hk,Real.rpow_one] at hS
 rw [Real.rpow_neg Hk.le] at Hr
 have Hh0:0<=Real.log k:=Real.log_nonneg (by linarith)
 have hh:(H k:ℝ)<=(k:ℝ)^(5/8:ℝ):=Nat.floor_le (by positivity)
 have cOS:dL k<=2*c*(k:ℝ)^rP:=by
  calc
   _<=(dE k:ℝ)*(4*Real.log k):=mul_le_mul_of_nonneg_left hLO (Nat.cast_nonneg _)
   _<=((122*(k:ℝ)^(5/8:ℝ))+12*((2*d)*(k:ℝ)*((k:ℝ)^E1)⁻¹))*(4*Real.log k):=by
    unfold dE
    push_cast
    gcongr
   _<=_:=by simp only [div_eq_mul_inv] at hS;linarith only [hH,hS]
 apply cOS.trans ((le_trans ?_ (Hd ep hb)):_<=(dO k:ℝ))
 change (rh k:ℝ)=f k*((k:ℝ)^rP/(64*d*l)) at he
 rw [he]
 change 2*c*(k:ℝ)^rP<=_/(2*l)
 dsimp only [c]
 field_simp
 nlinarith [mul_nonneg (by linarith:0<=f k - 1/2)
  (Real.rpow_nonneg (Nat.cast_nonneg k) rP)]
theorem Df [Inhabited RB]{k:ℕ}(hk:0<k):
  dF k=Real.exp (dL k):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hb:0<4*(k:ℝ)^2:=by positivity
 unfold dF dL
 rw [←Real.log_pow]
 exact (Real.exp_log (pow_pos hb _)).symm
theorem EH [Inhabited RB]:∀ᶠ k:ℕ in atTop,
  Rt k<=Real.exp (-(dO k:ℝ)):=by
 filter_upwards [Ed,
  dz.eventually_lt_const (Real.exp_pos (-2)),
  eventually_ge_atTop (1:ℕ)] with k Ht HB hk
 have Hk:0<k:=Nat.zero_lt_one.trans_le hk
 calc
  Rt k<=dF k*Real.exp (-2)^dO k:=
   mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (dN k) HB.le _) (Dn k)
  _=Real.exp (dL k+(dO k:ℝ)*(-2)):=by
   rw [Df Hk,← Real.exp_nat_mul,← Real.exp_add]
  _<=Real.exp (-(dO k:ℝ)):=by
   apply Real.exp_le_exp.mpr
   linarith
theorem Rz [Inhabited RB]:Tendsto Rt atTop (𝓝 0):=by
 have hr:Tendsto (fun k:ℕ=>(dO k:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp dT
 have hu:Tendsto (fun k:ℕ=>Real.exp (-(dO k:ℝ))) atTop (𝓝 0):=by
  simpa only [neg_one_mul] using
   ez hr (by norm_num:(0:ℝ)<1)
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  (Eventually.of_forall Rg) EH
theorem PZ [Inhabited RB]:
  Tendsto (fun p:{p:ℕ//p.Prime}=>Rt (Nat.sqrt p.val))
   atTop (𝓝 0):=
 Rz.comp ps
end
end GS.RT
end
end
end

