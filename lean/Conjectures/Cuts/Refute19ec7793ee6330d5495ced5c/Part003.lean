import Conjectures.Cuts.Refute19ec7793ee6330d5495ced5c.Part002

section
namespace gs
open Filter Topology gp
noncomputable section
def theta(L k:ℕ):ℝ:=(k:ℝ)^(-es L)
def Ss(L k:ℕ):ℝ:=(k:ℝ)^(1-es L)
def cP(d L k:ℕ):ℕ:=⌊2*(d:ℝ)*Ss L k⌋₊
def cN(k:ℕ):ℕ:=⌊(k:ℝ)^(5/8:ℝ)⌋₊
def M(L k:ℕ):ℕ:=⌈2*(k:ℝ)^alpha L⌉₊
def Bd(L k:ℕ):ℕ:=⌊(k:ℝ)/(M L k:ℝ)^(2*L+2)⌋₊
def order(L k:ℕ):ℕ:=Bd L k/L
def blocks(L:ℕ):ℕ:=(L+1)^2
def mB(L:ℕ)(C:ℝ)(p k:ℕ):ℝ:=C*p*(M L k:ℝ)^(L+1)
def oB(L:ℕ)(C:ℝ)(k:ℕ):ℝ:=
 C*(k:ℝ)^3*(M L k:ℝ)^(2*L+1)
def err(β:ℝ)(p:ℕ):ℝ:=β*p/32
def bE(L:ℕ)(β:ℝ)(p:ℕ):ℝ:=β*p/(64*blocks L)
def pO (L:ℕ)(β Cδ:ℝ)(p k:ℕ):ℝ:=
 (blocks L:ℝ)*((k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ)*
  Real.exp (-(bE L β p)^2/(2*oB L Cδ k)))
def ng (L:ℕ)(β Cμ:ℝ)(p k:ℕ):ℝ:=
 Real.exp (-(order L k:ℝ)*err β p/(mB L Cμ p k+err β p))
def ct(d L p k:ℕ):ℝ:=(p:ℝ)^(122*cN k+12*cP d L k)
def pc(L:ℕ)(β Cδ:ℝ):ℝ:=
 (β^2/(8192*(blocks L:ℝ)^2*Cδ))/3^(2*L+1)
def nc(L:ℕ)(β Cμ:ℝ):ℝ:=
 ((β/32)/(4*L*(Cμ+β/32)))/3^(3*L+3)
theorem Se {k:ℕ}(hk:0<k)(L:ℕ):
  Ss L k=k*theta L k:=by
 rw [Ss,sub_eq_add_neg,Real.rpow_add (Nat.cast_pos.mpr hk),Real.rpow_one,theta]
theorem Nt {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop atTop:=
 (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
theorem gT {L:ℕ}(hL:2<=L):PG (L:ℝ):=
 dG (by exact_mod_cast hL)
theorem Mb {L k:ℕ} (hL:2<=L) (hk:1<=k):
  (k:ℝ)^alpha L<=M L k/\(M L k:ℝ)<=3*(k:ℝ)^alpha L:=by
 have hx:=Real.one_le_rpow (show (1:ℝ)<=k by exact_mod_cast hk) (gT hL).aP.le
 have hlo:2*(k:ℝ)^alpha L<=M L k:=Nat.le_ceil _
 have hhi:=Nat.ceil_lt_add_one (show 0<=2*(k:ℝ)^alpha L by positivity)
 exact ⟨by linarith,by unfold M;linarith⟩
theorem Mo {L k:ℕ} (hL:2<=L) (hk:1<=k):(1:ℝ)<=M L k:=
 (Real.one_le_rpow (by exact_mod_cast hk) (gT hL).aP.le).trans (Mb hL hk).1
theorem TO {L:ℕ}(hL:2<=L):Tendsto (fun k=>(M L k:ℝ)) atTop atTop:=
 tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop 1] with k hk using (Mb hL hk).1)
  (Nt (gT hL).aP)
theorem qb {L k:ℕ} (hL:2<=L) (hk:1<=k) (q:ℕ):
   (k:ℝ)^(1 - (q:ℝ)*alpha L)/(3:ℝ)^q<=(k:ℝ)/(M L k:ℝ)^q/\
   (k:ℝ)/(M L k:ℝ)^q<=(k:ℝ)^(1 - (q:ℝ)*alpha L):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hx:=Real.rpow_pos_of_pos Hk (alpha L)
 obtain ⟨hlo,hhi⟩:=Mb hL hk
 rw [Real.rpow_sub Hk,Real.rpow_one,mul_comm (q:ℝ) _,Real.rpow_mul Hk.le,
   Real.rpow_natCast,div_div]
 constructor
 · apply div_le_div_of_nonneg_left Hk.le (pow_pos (hx.trans_le hlo) q)
   simpa only [mul_pow,mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg _) hhi q
 · exact div_le_div_of_nonneg_left Hk.le (pow_pos hx q) (pow_le_pow_left₀ hx.le hlo q)
theorem bb {L k:ℕ}(hL:2<=L)(hk:1<=k):
  (Bd L k:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2)/\
  (Bd L k:ℝ)<=(k:ℝ)^dP L:=by
 have hn:(Bd L k:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2):=
  Nat.floor_le (by positivity)
 refine ⟨hn,hn.trans ?_⟩
 simpa only [dP,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
  (qb hL hk (2*L+2)).2
theorem Ee {L:ℕ}(hL:2<=L):∀ᶠ k:ℕ in atTop,
  (k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2))<=(order L k:ℝ):=by
 have g:=gT hL
 have hb:0<dP L:=by linarith [g.SS,g.ra]
 have Ht:=(Nt hb).atTop_div_const (by positivity:0<(3:ℝ)^(2*L+2))
 filter_upwards [Ht.eventually_ge_atTop (4*(L:ℝ)),eventually_ge_atTop 1] with k HB hk
 have hL0:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
 have h:=(qb hL hk (2*L+2)).1
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
 have Hr:4*(L:ℝ)<=(k:ℝ)/(M L k:ℝ)^(2*L+2):=HB.trans h
 have hf:(k:ℝ)/(M L k:ℝ)^(2*L+2)<(Bd L k:ℝ)+1:=
  Nat.lt_floor_add_one _
 have hdiv:(Bd L k:ℝ)/L<(order L k:ℝ)+1:=by
  simpa only [order,Nat.floor_div_eq_div,Nat.floor_natCast] using
   Nat.lt_floor_add_one ((Bd L k:ℝ)/(L:ℝ))
 rw [div_lt_iff₀ hL0] at hdiv
 rw [show (k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2))=
  ((k:ℝ)/(M L k:ℝ)^(2*L+2))/(4*L) by rw [div_div,mul_comm]]
 apply (div_le_iff₀ (by positivity)).mpr
 have hL1:(2:ℝ)<=L:=by exact_mod_cast hL
 nlinarith only [Hr,hf,hdiv,hL1]
theorem ccl (k:ℕ):(cN k:ℝ)<=(k:ℝ)^(5/8:ℝ):=
 Nat.floor_le (by positivity)
theorem Cl (d L k:ℕ):(cP d L k:ℝ)<=2*d*Ss L k:=
 Nat.floor_le (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
theorem lS {x y c:ℝ}(Hx:x<y)(hc:0<c)(C:ℝ):
  ∀ᶠ k:ℕ in atTop,C*((k:ℝ)^x*Real.log k)<=c*(k:ℝ)^y:=by
 have h:=((isLittleO_log_rpow_atTop (sub_pos.mpr Hx)).tendsto_div_nhds_zero.comp
  (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
 rw [mul_zero] at h
 filter_upwards [h.eventually_le_const hc,eventually_ge_atTop (1:ℕ)] with k hk Hk
 have hpo:(0:ℝ)<k:=by exact_mod_cast Hk
 change C*(Real.log k/(k:ℝ)^(y-x))<=c at hk
 rw [Real.rpow_sub hpo,div_div_eq_mul_div] at hk
 have H:=(div_le_iff₀ (Real.rpow_pos_of_pos hpo y)).mp
  (show C*(Real.log k*(k:ℝ)^x)/(k:ℝ)^y<=c by simpa only [mul_div_assoc] using hk)
 linarith only [show C*((k:ℝ)^x*Real.log k)=C*(Real.log k*(k:ℝ)^x) by ring,H]
end
end gs
end

section
namespace gs
open Filter Topology gp
noncomputable section
def dL(d L k:ℕ):ℝ:=
 488*((k:ℝ)^(5/8:ℝ)*Real.log k)+96*d*(Ss L k*Real.log k)
theorem CX {k p:ℕ}(hp:0<p)(Hk:p<=k^4)(d L:ℕ):
  ct d L p k<=Real.exp (dL d L k):=by
 have hp0:(0:ℝ)<p:=by exact_mod_cast hp
 have HK:(p:ℝ)<=(k:ℝ)^(4:ℕ):=by exact_mod_cast Hk
 have hLO:Real.log (p:ℝ)<=4*Real.log k:=by
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hp0 HK
 rw [ct,←Real.exp_log hp0,←Real.exp_nat_mul]
 apply Real.exp_le_exp.mpr
 calc
  _<=((122*cN k+12*cP d L k:ℕ):ℝ)*(4*Real.log k):=
   mul_le_mul_of_nonneg_left hLO (Nat.cast_nonneg _)
  _<=(122*(k:ℝ)^(5/8:ℝ)+12*(2*d*Ss L k))*
    (4*Real.log k):=by
   push_cast
   gcongr
   · exact ccl k
   · exact Cl d L k
  _=_:=by unfold dL;ring
theorem Dl {L k p:ℕ} (hL:2<=L) (hk:2<=k)
  (hB:blocks L<=k) (HK:p<=k^4):
  (blocks L:ℝ)*(k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ)<=
   Real.exp (7*((k:ℝ)^dP L*Real.log k)):=by
 have h4:1<=k^4:=one_le_pow₀ (by omega:1<=k)
 have hp:p+1<=k^5:=by
  calc
   _<=k^4+k^4:=Nat.add_le_add HK h4
   _=2*k^4:=by ring
   _<=k*k^4:=Nat.mul_le_mul_right _ hk
   _=_:=by ring
 have h:=Nat.mul_le_mul (Nat.mul_le_mul hB (Nat.choose_le_pow k (Bd L k))) hp
 have he:k*k^Bd L k*k^5=k^(Bd L k+6):=by
  rw [show Bd L k+6=(Bd L k+5)+1 by omega,pow_succ,pow_add];ring
 rw [he] at h
 have Hk:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
 have g:=gT hL
 have hb:0<=dP L:=by linarith [g.SS,g.ra]
 have Hw:=Real.one_le_rpow (show (1:ℝ)<=k by exact_mod_cast (show 1<=k by omega)) hb
 calc
  _<=(k:ℝ)^(Bd L k+6):=by exact_mod_cast h
  _=Real.exp (((Bd L k:ℝ)+6)*Real.log k):=by
   simpa only [Nat.cast_add,Nat.cast_ofNat,Real.exp_log Hk] using
    (Real.exp_nat_mul (Real.log k) (Bd L k+6)).symm
  _<=_:=by
   apply Real.exp_le_exp.mpr
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (by linarith [(bb hL (by omega:1<=k)).2])
    (Real.log_natCast_nonneg _)
theorem PE{L:ℕ}{β Cδ:ℝ}(hβ:0<β)(hδ:0<Cδ):
 0<pc L β Cδ:=by unfold pc blocks;positivity
theorem Nc{L:ℕ}{β Cμ:ℝ}(hL:2<=L)(hβ:0<β)(Hu:0<=Cμ):
  0<nc L β Cμ:=by
 have h:(0:ℝ)<L:=by exact_mod_cast(show 0<L by omega)
 unfold nc
 positivity
theorem px {L k p:ℕ} {β Cδ:ℝ} (hL:2<=L) (hk:1<=k)
  (Hk:k^2<=p) (hβ:0<β) (hδ:0<Cδ):
  pc L β Cδ*(k:ℝ)^Pp L<=
   (bE L β p)^2/(2*oB L Cδ k):=by
 let C:ℝ:=β^2/(8192*(blocks L:ℝ)^2*Cδ)
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have hC:0<=C:=by dsimp [C];positivity
 have HK:(0:ℝ)<k:=by exact_mod_cast hk
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 have hpow:(k:ℝ)^(4:ℕ)<=(p:ℝ)^(2:ℕ):=by
  calc
   _=((k:ℝ)^(2:ℕ))^(2:ℕ):=by ring
   _<=_:=pow_le_pow_left₀ (sq_nonneg _) (by exact_mod_cast Hk) _
 have hq:(k:ℝ)^Pp L/3^(2*L+1)<=
   (k:ℝ)/(M L k:ℝ)^(2*L+1):=by
  simpa only [Pp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
   (qb hL hk (2*L+1)).1
 calc
  _=C*((k:ℝ)^Pp L/3^(2*L+1)):=by unfold pc;dsimp [C];ring
  _<=C*((k:ℝ)/(M L k:ℝ)^(2*L+1)):=mul_le_mul_of_nonneg_left hq hC
  _=(C/((k:ℝ)^3*(M L k:ℝ)^(2*L+1)))*(k:ℝ)^4:=by
   field_simp
  _<=(C/((k:ℝ)^3*(M L k:ℝ)^(2*L+1)))*(p:ℝ)^2:=
   mul_le_mul_of_nonneg_left hpow (by positivity)
  _=_:=by
   unfold bE oB
   dsimp [C]
   field_simp;ring
theorem eE {L:ℕ} {β Cμ:ℝ} (hL:2<=L) (hβ:0<β) (Hu:0<=Cμ):
  ∀ᶠ k:ℕ in atTop,∀ p:ℕ,0<p->
   nc L β Cμ*(k:ℝ)^nP L<=
    (order L k:ℝ)*err β p/(mB L Cμ p k+err β p):=by
 let a:=β/32
 let C:ℝ:=a/(4*L*(Cμ+a))
 have ha:0<a:=by dsimp [a];positivity
 have hL0:(0:ℝ)<L:=by exact_mod_cast (show 0<L by omega)
 have hCa:0<Cμ+a:=add_pos_of_nonneg_of_pos Hu ha
 have hC:0<=C:=by dsimp [C];positivity
 filter_upwards [Ee hL,eventually_ge_atTop (1:ℕ)] with k hr hk
 intro p hp
 have hp0:(0:ℝ)<p:=by exact_mod_cast hp
 have hM1:=Mo hL hk
 have hM:=zero_lt_one.trans_le hM1
 have hq:(k:ℝ)^nP L/3^(3*L+3)<=
   (k:ℝ)/(M L k:ℝ)^(3*L+3):=by
  simpa only [nP,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
   (qb hL hk (3*L+3)).1
 have Hn:0<Cμ*(M L k:ℝ)^(L+1)+a:=by positivity
 have Hr:a/((Cμ+a)*(M L k:ℝ)^(L+1))<=a/(Cμ*(M L k:ℝ)^(L+1)+a):=by
  apply div_le_div_of_nonneg_left ha.le Hn
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hM1 (n:=L+1)) ha.le]
 calc
  _=C*((k:ℝ)^nP L/3^(3*L+3)):=by unfold nc;dsimp [C,a];ring
  _<=C*((k:ℝ)/(M L k:ℝ)^(3*L+3)):=mul_le_mul_of_nonneg_left hq hC
  _=((k:ℝ)/(4*(L:ℝ)*(M L k:ℝ)^(2*L+2)))*
     (a/((Cμ+a)*(M L k:ℝ)^(L+1))):=by
   dsimp [C]
   rw [show 3*L+3=(2*L+2)+(L+1) by omega,pow_add]
   field_simp [hL0.ne',hM.ne',hCa.ne']
  _<=(order L k:ℝ)*(a/(Cμ*(M L k:ℝ)^(L+1)+a)):=
   mul_le_mul hr Hr (by positivity) (Nat.cast_nonneg _)
  _=_:=by
   unfold mB err
   dsimp [a]
   rw [mul_div_assoc]
   congr 1
   field_simp
theorem Ey (d:ℕ) {L:ℕ} (hL:2<=L) {cp cn:ℝ}
  (hp:0<cp) (hm:0<cn):∀ᶠ k:ℕ in atTop,
  dL d L k+7*((k:ℝ)^dP L*Real.log k)<=
   (cp/2)*(k:ℝ)^Pp L/\
  dL d L k<=(cn/2)*(k:ℝ)^nP L:=by
 have g:=gT hL
 have Hn:=g.ra.trans g.Po
 filter_upwards [
  lS (g.SS.trans Hn) (show 0<cp/6 by positivity) 488,
  lS (g.sds.trans Hn) (show 0<cp/6 by positivity) (96*d),
  lS g.Po (show 0<cp/6 by positivity) 7,
  lS g.SS (show 0<cn/4 by positivity) 488,
  lS g.sds (show 0<cn/4 by positivity) (96*d)]
   with k h1 h2 h3 h4 h5
 unfold dL Ss
 constructor<;>linarith
theorem EY (d:ℕ) {L:ℕ} {β Cμ Cδ:ℝ}
   (hL:2<=L) (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ):
   ∀ᶠ k:ℕ in atTop,∀ p:ℕ,k^2<=p->p<=k^4->
     ct d L p k*pO L β Cδ p k<=
       Real.exp (-(pc L β Cδ/2)*(k:ℝ)^Pp L)/\
     ct d L p k*ng L β Cμ p k<=
       Real.exp (-(nc L β Cμ/2)*(k:ℝ)^nP L):=by
 filter_upwards [Ey d hL (PE (L:=L) hβ hδ) (Nc hL hβ Hu),
   eE hL hβ Hu,eventually_ge_atTop (blocks L),eventually_ge_atTop 2]
   with k hc hn hB hk
 intro p Hk HK
 have hp:0<p:=lt_of_lt_of_le (pow_pos (by omega:0<k) _) Hk
 have Hn:=CX hp HK d L
 have he:=px hL (by omega:1<=k) Hk hβ hδ
 have HN:=hn p hp
 constructor
 · have hf:=Dl hL hk hB HK
   have Ht:pO L β Cδ p k=
       ((blocks L:ℝ)*(k.choose (Bd L k):ℝ)*((p+1:ℕ):ℝ))*
         Real.exp (-(bE L β p)^2/(2*oB L Cδ k)):=by unfold pO;ring
   rw [Ht,← mul_assoc]
   calc
     _<=(Real.exp (dL d L k)*Real.exp (7*((k:ℝ)^dP L*Real.log k)))*
         Real.exp (-(bE L β p)^2/(2*oB L Cδ k)):=by gcongr
     _<=_:=by rw [← Real.exp_add,← Real.exp_add,neg_div];apply Real.exp_le_exp.mpr;linarith only [hc.1,he]
 · unfold ng
   calc
     _<=Real.exp (dL d L k)*
         Real.exp (-(order L k:ℝ)*err β p/(mB L Cμ p k+err β p)):=
       mul_le_mul_of_nonneg_right Hn (Real.exp_nonneg _)
     _<=_:=by rw [← Real.exp_add,neg_mul,neg_div];apply Real.exp_le_exp.mpr;linarith only [hc.2,HN]
theorem eZ {c h:ℝ}(hc:0<c)(hh:0<h):
  Tendsto (fun k:ℕ=>Real.exp (-c*(k:ℝ)^h)) atTop (𝓝 0):=by
 simpa only [Function.comp_def,Pi.neg_apply,neg_mul] using
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((Nt hh).const_mul_atTop hc))
end
end gs
end

section
namespace gs
open Filter Topology gp GS
open GS.DP GS.DC
open GS.SM GS.Ct
open GS.So
noncomputable section
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
structure Sa (d L k:ℕ) (a:ℕ->ℝ) (β Cμ Cδ:ℝ)
  (A X D EE0 S:Finset G):Prop where
 cT:D.card<=cN k
 En:EE0⊆A
 eec:EE0.card<=30*cN k
 multiplicity:∀ x:G,rC (A \ EE0) D x<=5
 sca:S.card<=cP d L k
 sSU:(S.card:ℝ)<=d*Ss L k+(d*Ss L k)^(3/4:ℝ)
 ppm:β*Fintype.card G/4<=uM
  (sP k (D,EE0,pI A EE0 S D,S))
  (mP a L (theta L k) (PS.iB a L (theta L k))
   (D,EE0,pI A EE0 S D,S) X)
 OL:oG a k L (theta L k) (mB L Cμ (Fintype.card G) k)
  (oB L Cδ k) (D,EE0,pI A EE0 S D,S) X
 ssu:∀ E⊆A \ pI A EE0 S D,E.card<=Bd L k->
  PS.fS a L (theta L k) ((A \ EE0) \ E) S<=β*Fintype.card G/16
def CP (G:Type u)[AddCommGroup G][DecidableEq G][Fintype G]
  (d L k N J:ℕ)(threshold γ:ℝ)(a:ℕ->ℝ)(β Cμ Cδ:ℝ):Prop:=
 ∀ A:Finset G,A.card=k->Cg A J (cN k)->
  ∀ T:Finset G,T.card<=d*k->∀ X:Finset G,X.card<=N->
  (∀ x:G,x∉X->(rC A T x:ℝ)<=threshold)->
  ((Hs A T).card:ℝ)<γ*Fintype.card G->
  ∃ D EE0 S:Finset G,Sa d L k a β Cμ Cδ A X D EE0 S
theorem PC {x c:ℝ}(hx:x<1)(hc:0<c)(C:ℝ):
  ∀ᶠ k:ℕ in atTop,C*(k:ℝ)^x<=c*k:=by
 have h:=(tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
 have h':=h.const_mul C
 rw [mul_zero] at h'
 filter_upwards [h'.eventually_le_const hc,eventually_ge_atTop (1:ℕ)] with k hk HK
 have Hk:(0:ℝ)<k:=by exact_mod_cast HK
 change C*(k:ℝ)^(-(1-x))<=c at hk
 rw [neg_sub,Real.rpow_sub Hk,Real.rpow_one,←mul_div_assoc] at hk
 exact (div_le_iff₀ Hk).mp hk
theorem epc (d:ℕ) {L:ℕ} (hL:2<=L):
  ∀ᶠ k:ℕ in atTop,2*(30*cN k+5*cP d L k)<=k:=by
 have hs:1 - es L<1:=sub_lt_self _ (gT hL).sT
 filter_upwards [PC (by norm_num:(5/8:ℝ)<1) (by norm_num:0<(1/4:ℝ)) 30,
  PC hs (by norm_num:0<(1/4:ℝ)) (10*d)] with k hH hS
 change 10*(d:ℝ)*Ss L k<=1/4*(k:ℝ) at hS
 have h:2*(30*(cN k:ℝ)+5*(cP d L k:ℝ))<=k:=by
  linarith only [ccl k,Cl d L k,hH,hS]
 exact_mod_cast h
theorem Dr {L:ℕ}{β Cμ:ℝ}(hL:2<=L)(hβ:0<β)(Hu:0<=Cμ):
  ∀ᶠ k:ℕ in atTop,∀ n p:ℕ,(k:ℝ)/2<=n->
   0<n/\Bd L k<=n/\
   ((L:ℝ)*Bd L k/n)*mB L Cμ p k+
    ((pB L).card:ℝ)*bE L β p<=err β p:=by
 have g:=gT hL
 have HT:=PC (g.Po.trans g.srs)
  (by norm_num:0<(1/2:ℝ)) 1
 have Ht:=(tendsto_pow_atTop (by omega:L+1≠0)).comp (TO hL)
 have hli:=Ht.inv_tendsto_atTop.const_mul (2*(L:ℝ)*Cμ)
 rw [mul_zero] at hli
 filter_upwards [hli.eventually_le_const (show 0<β/64 by positivity),HT,
  eventually_ge_atTop (1:ℕ)] with k hsm hb hk
 intro n p hn
 have HK:(0:ℝ)<k:=by exact_mod_cast hk
 have Hn:(0:ℝ)<n:=by linarith
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 obtain ⟨Hr,Hw⟩:=bb hL hk
 have HN:(Bd L k:ℝ)<=n:=by linarith
 refine ⟨by exact_mod_cast Hn,by exact_mod_cast HN,?_⟩
 change 2*(L:ℝ)*Cμ*((M L k:ℝ)^(L+1))⁻¹<=β/64 at hsm
 have Hq:0<(M L k:ℝ)^(2*L+2):=by positivity
 have hra:(Bd L k:ℝ)/n<=2/(M L k:ℝ)^(2*L+2):=
  (div_le_div_iff₀ Hn Hq).mpr (by linarith [(le_div_iff₀ Hq).mp Hr])
 have hpo:0<=(L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1):=by positivity
 have HR:((L:ℝ)*Bd L k/n)*mB L Cμ p k<=β/64*p:=by
  calc
   _=((Bd L k:ℝ)/n)*((L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1)):=by unfold mB;ring
   _<=(2/(M L k:ℝ)^(2*L+2))*((L:ℝ)*Cμ*p*(M L k:ℝ)^(L+1)):=
    mul_le_mul_of_nonneg_right hra hpo
   _=(2*(L:ℝ)*Cμ*((M L k:ℝ)^(L+1))⁻¹)*p:=by
    rw [show 2*L+2=(L+1)+(L+1) by omega,pow_add];field_simp
   _<=_:=mul_le_mul_of_nonneg_right hsm (Nat.cast_nonneg _)
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have Hk:((pB L).card:ℝ)<=blocks L:=by exact_mod_cast pl L
 have HB:((pB L).card:ℝ)*bE L β p<=β*p/64:=by
  calc
   _<=(blocks L:ℝ)*bE L β p:=mul_le_mul_of_nonneg_right Hk (by unfold bE;positivity)
   _=_:=by unfold bE;field_simp
 unfold err
 linarith only [HR,HB]
theorem tR {d L k N J:ℕ} {threshold γ β Cμ Cδ:ℝ} {a:ℕ->ℝ}
  (hp:2<=Fintype.card G) (hL:2<=L) (hk:1<=k) (hβ:0<β) (hδ:0<Cδ)
  (HT:2*(30*cN k+5*cP d L k)<=k)
  (Hn:∀ n p:ℕ,(k:ℝ)/2<=n->
   0<n/\Bd L k<=n/\
   ((L:ℝ)*Bd L k/n)*mB L Cμ p k+
    ((pB L).card:ℝ)*bE L β p<=err β p)
  (hSC:∀ c n:ℕ,PS.sI a L (theta L k) c n<=
   PS.Cn a L (theta L k) (c+n))
  (hso:CP G d L k N J threshold γ a β Cμ Cδ):
  uP (eS Finset.univ k)
    (fun A:Finset G=>¬ Integration.SO A (d*k) threshold N γ)<=
   uP (eS Finset.univ k) (fun A:Finset G=>¬ Cg A J (cN k))+
    ct d L (Fintype.card G) k*
     (pO L β Cδ (Fintype.card G) k+ng L β Cμ (Fintype.card G) k):=by
 let p:=Fintype.card G
 let family:=pF (Finset.univ:Finset G) (cN k) (cP d L k)
 have hp0:(0:ℝ)<p:=by exact_mod_cast (show 0<Fintype.card G by omega)
 have hM:=zero_lt_one.trans_le (Mo hL hk)
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hB:(0:ℝ)<blocks L:=by unfold blocks;positivity
 have Ht:=Om (G:=G) a k L N (Bd L k) (order L k)
  (theta L k) (PS.iB a L (theta L k))
  (β*p/4) (mB L Cμ p k) (oB L Cδ k) (bE L β p)
  (err β p) (err β p) (β*p/16) family (fun A=>Cg A J (cN k))
  (fun A=>¬ Integration.SO A (d*k) threshold N γ)
  le_rfl hSC (Nat.mul_div_le (Bd L k) L)
  (by unfold oB;positivity) (by unfold bE;positivity) (by unfold err;positivity)
  (by unfold err;nlinarith only [mul_pos hβ hp0])
  (by
   rintro ⟨D,EE0,P,S⟩ hme _
   have h:=(md Finset.univ D EE0 P S (cN k) (30*cN k)
    (30*cN k+5*cP d L k) (cP d L k)).mp hme
   have hP:=h.2.2.1.2
   have hre:k<=2*(k-P.card):=by omega
   have hRE:(k:ℝ)<=2*((k-P.card:ℕ):ℝ):=by exact_mod_cast hre
   exact Hn (k-P.card) p (by linarith))
  (by
   intro A hA gate bd
   have Hr:=(Ms.mp hA).2
   obtain ⟨T,hT,X,hX,HR,hho⟩:=(nI ..).mp bd
   obtain ⟨D,EE0,S,h⟩:=hso A Hr gate T hT X hX HR hho
   exact ⟨_,aT A EE0 S D _ _ h.cT h.eec
    h.multiplicity h.sca,
    X,IN _ _ _ _ _ Hr h.En,hX,
    ⟨h.ppm,aA _ _ _ _ _ Hr h.En,h.OL⟩,
    h.ssu⟩)
 have Hr:(family.card:ℝ)<=ct d L p k:=by
  have h:=Pd (Finset.univ:Finset G)
   (cN k) (cP d L k) (by simpa only [Finset.card_univ] using hp)
  simpa only [family,ct,Finset.card_univ,Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).mpr h
 apply Ht.trans
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right Hr
  (add_nonneg (UN ..) (Real.exp_nonneg _)))
def failure (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ) (γ:ℝ)
  (p:PI):ℝ:=
 uP (eS (Finset.univ:Finset (ZMod (p:ℕ))) (Nat.sqrt (p:ℕ)))
  (fun A=>¬ Integration.SO A (d*Nat.sqrt (p:ℕ)) (threshold p) (N p) γ)
theorem epe (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ)
  (γ:ℝ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ} (ha:a (degree d)<0)
  (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d)
   (Nat.sqrt (p:ℕ)) (N p) (Pr.J p) (threshold p) γ a β Cμ Cδ):
  ∀ᶠ p:PI in atTop,failure d threshold N γ p<=
   CT.Pf p+
    (Real.exp (-(pc (degree d) β Cδ/2)*((Nat.sqrt (p:ℕ):ℝ)^Pp (degree d)))+
     Real.exp (-(nc (degree d) β Cμ/2)*((Nat.sqrt (p:ℕ):ℝ)^nP (degree d)))):=by
 let L:=degree d
 have hL:2<=L:=(dg d).1
 have Ht:=GS.Asymptotics.ps
 obtain ⟨r,hr,Hr⟩:=PS.esI a L ha
 have hli:Tendsto (theta L) atTop (𝓝 0):=
  (tendsto_rpow_neg_atTop (gT hL).sT).comp tendsto_natCast_atTop_atTop
 filter_upwards [hs,Ht.eventually (EY d hL hβ Hu hδ),
  Ht.eventually (epc d hL),Ht.eventually (Dr hL hβ Hu),
  Ht.eventually (hli.eventually_le_const hr),Ht.eventually_ge_atTop 2]
   with p HR ht hP HN hsm hk
 let k:=Nat.sqrt (p:ℕ)
 have HK:(0:ℝ)<k:=by exact_mod_cast (show 0<k by dsimp [k];omega)
 have Hk:2<=k:=hk
 have hkp:k^2<=(p:ℕ):=Nat.sqrt_le' _
 have hpk:(p:ℕ)<=k^4:=by
  have h₁:(p:ℕ)<(k+1)^2:=Nat.lt_succ_sqrt' _
  have h₂:k+1<=k^2:=by nlinarith only [Hk,Nat.mul_le_mul_left k Hk]
  exact h₁.le.trans (by simpa only [← pow_mul] using pow_le_pow_left' h₂ 2)
 obtain ⟨hpo,hNE⟩:=ht (p:ℕ) hkp hpk
 have Hn:=tR (G:=ZMod (p:ℕ))
  (by simpa only [ZMod.card] using p.property.two_le) hL (by omega:1<=k)
  hβ hδ hP HN (Hr _ (Real.rpow_pos_of_pos HK _) hsm) HR
 simp only [ZMod.card] at Hn
 exact Hn.trans (add_le_add le_rfl (by rw [mul_add];exact add_le_add hpo hNE))
theorem fe (d:ℕ) (threshold:PI->ℝ) (N:PI->ℕ)
  (γ:ℝ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ} (ha:a (degree d)<0)
  (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d)
   (Nat.sqrt (p:ℕ)) (N p) (Pr.J p) (threshold p) γ a β Cμ Cδ):
  Tendsto (failure d threshold N γ) atTop (𝓝 0):=by
 have g:=bG d
 have Ht:=GS.Asymptotics.ps
 have hpo:=eZ (half_pos (PE (L:=degree d) hβ hδ))
  (show 0<Pp (degree d) by linarith [g.SS,g.ra,g.Po])
 have Hn:=eZ (half_pos (Nc (dg d).1 hβ Hu))
  (show 0<nP (degree d) by linarith [g.SS])
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  (show Tendsto _ atTop (𝓝 (0:ℝ)) from by
   simpa only [Function.comp_def,zero_add] using
    CT.pz.add ((hpo.comp Ht).add (Hn.comp Ht)))
  (Eventually.of_forall fun _=>uN _ _)
  (epe d threshold N γ ha hβ Hu hδ hs)
def pr(L k:ℕ):ℝ:=(k:ℝ)^alpha L
def mA(L k:ℕ):ℕ:=⌊(k:ℝ)^(2-delta L)⌋₊
def OB (d:ℕ) (a:ℕ->ℝ) (β Cμ Cδ:ℝ):Prop:=
 ∀ᶠ p:PI in atTop,CP (ZMod (p:ℕ)) d (degree d) (Nat.sqrt p)
  (mA (degree d) (Nat.sqrt p)) (Pr.J p)
  (pr (degree d) (Nat.sqrt p)) (β/128) a β Cμ Cδ
theorem Li (d:ℕ) {a:ℕ->ℝ} {β Cμ Cδ:ℝ}
  (ha:a (degree d)<0) (hβ:0<β) (Hu:0<=Cμ) (hδ:0<Cδ)
  (hs:OB d a β Cμ Cδ):
  Tendsto (failure d (fun p=>pr (degree d) (Nat.sqrt p))
   (fun p=>mA (degree d) (Nat.sqrt p)) (β/128)) atTop (𝓝 0):=
 fe d _ _ _ ha hβ Hu hδ hs
end
end gs
end

