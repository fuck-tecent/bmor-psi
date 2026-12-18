import Mathlib

open Filter Topology
open scoped Pointwise

namespace Green39

def proportionCoverable (p k c : ℕ) : ℚ :=
  if h : p = 0 then 0
  else if k > p then 0
  else
    have : NeZero p := ⟨h⟩
    let S : Finset (Finset (ZMod p)) := Finset.powersetCard k Finset.univ
    let coverable := S.filter (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ A + T = Finset.univ)
    (coverable.card : ℚ) / (S.card : ℚ)

def VariantTheta : Prop :=
  ∀ (θ : ℝ), 0 < θ → θ ≤ 1/2 →
  ∃ C > 1, Tendsto
    (fun p : {q : ℕ // q.Prime} ↦
      let k := ⌊(p : ℝ) ^ θ⌋₊
      let c := ⌊C * (p : ℝ) ^ (1 - θ)⌋₊
      (proportionCoverable p k c : ℝ))
    atTop (𝓝 1)

theorem proportion_eq_frozen (p k c : ℕ) [NeZero p] :
    (proportionCoverable p k c : ℝ) =
    (((Finset.univ : Finset (ZMod p)).powersetCard k).filter
      (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ ∀ x : ZMod p,
        ∃ y ∈ A, ∃ t ∈ T, y+t=x)).card /
      (((Finset.univ : Finset (ZMod p)).powersetCard k).card : ℝ) := by
  classical
  rw [proportionCoverable, dif_neg (NeZero.ne p)]
  split_ifs with hk
  · have hU : (Finset.univ : Finset (ZMod p)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hk)
    simp only [hU, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Rat.cast_zero, div_zero]
  · push_cast
    congr 2
    apply congrArg Finset.card
    ext A
    simp only [Finset.mem_filter, Finset.eq_univ_iff_forall, Finset.mem_add]

end Green39








section
namespace gp
def degree(d:ℕ):ℕ:=2*(d+1)^2+1
theorem dg (d:ℕ):
  2<=degree d/\Odd (degree d)/\(d+1)^2<degree d:=by
 have h:0<(d+1)^2:=by positivity
 exact ⟨by unfold degree;omega,⟨(d+1)^2,rfl⟩,by unfold degree;omega⟩
noncomputable section
def el(L:ℝ):ℝ:=16*L*(L+1)
def alpha(L:ℝ):ℝ:=1/(2^20*L^4)
def delta(L:ℝ):ℝ:=8*L*(L+1)*alpha L
def eR(L:ℝ):ℝ:=2*delta L
def es(L:ℝ):ℝ:=6*(L+1)*alpha L
def Er(L:ℝ):ℝ:=1/(8*el L)
def Et(L:ℝ):ℝ:=1/(4*L)
def Rp(L:ℝ):ℝ:=1-delta L+alpha L
def Pp(L:ℝ):ℝ:=1 -(2*L+1)*alpha L
def dP(L:ℝ):ℝ:=1 -(2*L+2)*alpha L
def nP(L:ℝ):ℝ:=1 -(3*L+3)*alpha L
structure PG(L:ℝ):Prop where
 aP:0<alpha L
 da:alpha L<delta L
 Eo:es L<eR L
 sT:0<es L
 rH:eR L<3/8
 ea:el L*alpha L=2*delta L
 rrs:el L*eR L<1/1024
 rmp:0<Er L
 smp:0<Et L
 mmo:Er L<Et L
 rbs:Rp L<1
 RD:5/8<Rp L
 rds:1-eR L<Rp L
 rrc:-3/8+delta L-alpha L<0
 rbt:-3/8+delta L<0
 rvf:-1+eR L+delta L-alpha L<0
 rve:-2+delta L+el L*(eR L-alpha L)<0
 rrf:Er L+eR L-1/4-alpha L<0
 rre:el L*(Er L+eR L)<1
 sRF:Et L+es L-1/4-alpha L<0
 sre:L*(Et L+es L)<3/8
 ssv:-1+(2*L-1)*es L<0
 sCO:-1+2*L*es L<0
 scl:-3/8+(L-1)*es L<0
 ssa:-3/8+L*es L<0
 SK:-delta L+L*es L<0
 sse:-es L+(L-1)*alpha L<0
 GA:nP L -(1-es L)=3*(L+1)*alpha L
 SS:5/8<nP L
 sds:1-es L<nP L
 ra:nP L<dP L
 Po:dP L<Pp L
 Ga:Pp L-dP L=alpha L
 srs:Pp L<1
theorem dG{L:ℝ}(hL:2<=L):PG L:=by
 obtain⟨x,hx,rfl⟩:∃ x:ℝ,0<=x/\L=x+2:=
   ⟨L-2,by linarith,by ring⟩
 constructor<;>
   simp only[Rp,Pp,dP,nP,
     Er,Et,eR,es,delta,alpha,el]
 all_goals
   first
   | apply sub_pos.mp
     field_simp
     ring_nf
     positivity
   | field_simp
     ring
theorem bG (d:ℕ):PG (degree d:ℝ):=
 dG (by exact_mod_cast (dg d).1)
end
end gp
end

section
open Finset(mul_sum range)
section
noncomputable section
open scoped BigOperators
namespace GS.Scalar
def normalizer (L d:ℕ):ℝ:=((L+d).choose (d+1):ℝ)
def cW (L d j:ℕ):ℝ:=
 ((L+d-j).choose (d+1):ℝ)+
  (j:ℝ)*((L+d-j).choose d:ℝ)
def nC(L d j:ℕ):ℝ:=
 if j<=L then(-1:ℝ)^j*cW L d j/normalizer L d else 0
def pS (L d c:ℕ)(t:ℝ):ℝ:=
 ∑i∈range (L-c+1),
  nC L d (c+i)*t^i/(i.factorial:ℝ)
theorem np {L d:ℕ}(hL:0<L):0<normalizer L d:=by
 unfold normalizer
 exact_mod_cast (Nat.choose_pos (show d+1<=L+d by omega))
theorem CZ(L d:ℕ):
  cW L d 0=normalizer L d:=by
 simp[cW,normalizer]
theorem WE(L d j:ℕ):0<=cW L d j:=by
 unfold cW
 positivity
theorem cw {L d j:ℕ}(hj:j<=L):
  cW L d j=
   (((L:ℝ)+(d:ℝ)*(j:ℝ))*((L+d-j).choose d:ℝ))/
    ((d:ℝ)+1):=by
 have hd:(d:ℝ)+1≠0:=by positivity
 have HB:L+d-j-d=L-j:=by omega
 have hCH:=Nat.choose_succ_right_eq (L+d-j) d
 rw [HB] at hCH
 have Hch:
   ((L+d-j).choose (d+1):ℝ)*((d:ℝ)+1)=
    ((L+d-j).choose d:ℝ)*((L:ℝ) - (j:ℝ)):=by
  have hcast:=congrArg (fun n:ℕ=>(n:ℝ)) hCH
  push_cast at hcast
  rw [Nat.cast_sub hj] at hcast
  exact hcast
 apply (eq_div_iff hd).2
 unfold cW
 nlinarith [Hch]
theorem cWt(L d:ℕ):cW L d L=(L:ℝ):=by
 have HB:L+d-L=d:=by omega
 simp[cW,HB]
theorem wE {L d j:ℕ}(hj:j<=L):
  cW L d j=
   (L:ℝ)*((L+d-j).choose d:ℝ) -
    (d:ℝ)*((L+d-j).choose (d+1):ℝ):=by
 have hCH:=Nat.choose_succ_right_eq (L+d-j) d
 rw [show L+d-j-d=L-j by omega] at hCH
 have hcast:=congrArg (fun n:ℕ=>(n:ℝ)) hCH
 push_cast at hcast
 rw [Nat.cast_sub hj] at hcast
 unfold cW
 nlinarith [hcast]
theorem cWs {L d j:ℕ} (hj:j<L):
  cW L (d+1) j=cW L (d+1) (j+1)+
   (j:ℝ)*((L+(d+1) - (j+1)).choose d:ℝ):=by
 have HB:L+(d+1) - j=(L+(d+1) - (j+1))+1:=by omega
 unfold cW
 rw [HB]
 simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.cast_one]
 ring
theorem cWS {L d j:ℕ}(hj:j<L):
  cW L d (j+1)<=cW L d j:=by
 cases d with
 | zero=>
   rw [cw (show j+1<=L by omega),
    cw (Nat.le_of_lt hj)]
   simp
 | succ d=>
   rw [cWs (d:=d) hj]
   have h:0<=(j:ℝ)*((L+(d+1) - (j+1)).choose d:ℝ):=by
    positivity
   linarith
theorem We {L d j:ℕ}(hj:j<=L):
  cW L d j<=normalizer L d:=by
 induction j with
 | zero=>simp [CZ]
 | succ j ih=>
   exact (cWS (show j<L by omega)).trans
    (ih (show j<=L by omega))
theorem Nz {L d:ℕ}(hL:0<L):nC L d 0=1:=by
 rw [nC,if_pos (Nat.zero_le _),pow_zero,one_mul,CZ]
 exact div_self (ne_of_gt (np hL))
theorem NZ{L d j:ℕ}(hj:L<j):nC L d j=0:=by
 simp[nC,Nat.not_le.mpr hj]
theorem NW(L d:ℕ):
  nC L d L=(-1:ℝ)^L*(L:ℝ)/normalizer L d:=by
 simp[nC,cWt]
theorem ao {L d:ℕ}(hL:0<L)(j:ℕ):
   |nC L d j|<=1:=by
 by_cases hj:j<=L
 · rw [nC,if_pos hj,abs_div,abs_mul,abs_pow]
   simp only [abs_neg,abs_one,one_pow,one_mul,
     abs_of_nonneg (WE L d j),
     abs_of_pos (np (d:=d) hL)]
   apply (div_le_iff₀ (np (d:=d) hL)).2
   simpa using We (d:=d) hj
 · simp [nC,hj]
def Cs (d C:ℝ):ℕ->ℝ
 | 0=>1
 | 1=>d+1-C
 | n+2=>
  ((((n:ℝ)+2)+d-C)*Cs d C (n+1)+
   C*Cs d C n)/((n:ℝ)+2)
theorem cZ(d C:ℝ):Cs d C 0=1:=rfl
theorem oN(d C:ℝ):
 Cs d C 1=d+1-C:=rfl
theorem cq (d C:ℝ)(n:ℕ):
  ((n:ℝ)+2)*Cs d C (n+2)=
   (((n:ℝ)+2)+d-C)*Cs d C (n+1)+
    C*Cs d C n:=by
 rw [Cs]
 have hn:(n:ℝ)+2≠0:=by positivity
 field_simp
theorem cSb {d C:ℝ} (hC:0<=C) (hCd:C<=d) (n:ℕ):
  1<=Cs d C n/\
   Cs d C n<=Cs d C (n+1):=by
 induction n with
 | zero=>
   simp only [Nat.zero_add,cZ,oN]
   constructor
   · rfl
   · linarith
 | succ n ih=>
   have hu:1<=Cs d C (n+1):=ih.1.trans ih.2
   refine ⟨hu,?_⟩
   change Cs d C (n+1)<=Cs d C (n+2)
   apply le_of_mul_le_mul_left (a:=(n:ℝ)+2) ?_ (by positivity)
   have hrec:=cq d C n
   have hp:0<=(d - C)*Cs d C (n+1):=
    mul_nonneg (sub_nonneg.mpr hCd) (zero_le_one.trans hu)
   have hq:0<=C*Cs d C n:=
    mul_nonneg hC (zero_le_one.trans ih.1)
   nlinarith [hrec,hp,hq]
theorem cSs (d C:ℝ)(n:ℕ):
  ((n:ℝ)+1)*Cs d C (n+1)=
   (d+1)*(∑i∈range (n+1),Cs d C i) -
    C*Cs d C n:=by
 induction n with
 | zero=>simp [Cs]
 | succ n ih=>
   have hrec:=cq d C n
   simp only [Nat.cast_succ]
   rw [Finset.sum_range_succ]
   nlinarith [ih,hrec]
theorem wm {L d C t u v s:ℝ}
  (hd:0<=d) (hC:0<=C) (Ht:t<=L) (Hv:v<=u) (hu:0<=u)
  (hrec:t*u=(d+1)*s - C*v):
  (L - d*C)*u<=(d+1)*(L*u - d*s):=by
 have hp:0<=d*(L - t)*u:=
  mul_nonneg (mul_nonneg hd (sub_nonneg.mpr Ht)) hu
 have hq:0<=d*C*(u - v):=
  mul_nonneg (mul_nonneg hd hC) (sub_nonneg.mpr Hv)
 have Hr:=congrArg (fun z:ℝ=>d*z) hrec
 nlinarith [hp,hq,Hr]
theorem cSm {L d C:ℝ}
  (hC:0<=C) (hCd:C<=d) (hga:d*C<=L)
  (n:ℕ) (hn:(n:ℝ)<=L):
  (L - d*C)/(d+1)<=L*Cs d C n -
   d*(∑ i∈range n,Cs d C i):=by
 have hd:0<=d:=hC.trans hCd
 have hd1:0<d+1:=by linarith
 cases n with
 | zero=>
   simp only [cZ,Finset.sum_range_zero,mul_one,mul_zero,sub_zero]
   apply (div_le_iff₀ hd1).2
   have hL:0<=L:=(mul_nonneg hd hC).trans hga
   nlinarith [mul_nonneg hd hL,mul_nonneg hd hC]
 | succ n=>
   have hb:=cSb hC hCd n
   have hu:1<=Cs d C (n+1):=hb.1.trans hb.2
   have ht:(n:ℝ)+1<=L:=by exact_mod_cast hn
   have hrec:=cSs d C n
   have Hr:=wm hd hC ht hb.2 (zero_le_one.trans hu) hrec
   have Hn:L - d*C<=(L - d*C)*Cs d C (n+1):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hga) (sub_nonneg.mpr hu)]
   apply (div_le_iff₀ hd1).2
   nlinarith [Hr,Hn]
def Ex(C:ℝ):PowerSeries ℝ:=
 PowerSeries.mk fun n=>(-C)^n/(n.factorial:ℝ)
def binomialSeries(d:ℕ):PowerSeries ℝ:=
 PowerSeries.mk fun n=>((d+n).choose d:ℝ)
def sL(d:ℕ)(C:ℝ):PowerSeries ℝ:=
 Ex C*binomialSeries d
def cM (d:ℕ)(C:ℝ):PowerSeries ℝ:=
 Ex C*(PowerSeries.X*binomialSeries (d+1))
theorem ds (C:ℝ):
  PowerSeries.derivative (Ex C)=
   PowerSeries.C (-C)*Ex C:=by
 ext n
 simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,
  Ex,PowerSeries.coeff_mk,Nat.factorial_succ,
  Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
 have hn:(n:ℝ)+1≠0:=by positivity
 have hf:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 field_simp [hn,hf]
theorem dS (d:ℕ):
  PowerSeries.derivative (binomialSeries d)=
   PowerSeries.C ((d:ℝ)+1)*binomialSeries (d+1):=by
 ext n
 simp only [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,
  binomialSeries,PowerSeries.coeff_mk]
 have hCH:=Nat.choose_succ_right_eq (d+n+1) d
 rw [show d+n+1-d=n+1 by omega] at hCH
 have hcast:=congrArg (fun m:ℕ=>(m:ℝ)) hCH
 push_cast at hcast
 simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,mul_comm] using hcast.symm
theorem bl (d:ℕ):
  (1-PowerSeries.X)*binomialSeries (d+1)=binomialSeries d:=by
 ext n
 cases n with
 | zero=>simp [sub_mul,binomialSeries]
 | succ n=>
   simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,
    binomialSeries,PowerSeries.coeff_mk]
   have Hpa:=congrArg (fun m:ℕ=>(m:ℝ))
    (Nat.choose_succ_succ (d+n+1) d)
   push_cast at Hpa
   have h₁:d+1+(n+1)=(d+n+1)+1:=by omega
   have h₂:d+1+n=d+n+1:=by omega
   have h₃:d+(n+1)=d+n+1:=by omega
   rw [h₁,h₂,h₃]
   linarith
theorem di (d:ℕ)(C:ℝ):
  (1-PowerSeries.X)*PowerSeries.derivative (sL d C)=
   (PowerSeries.C ((d:ℝ)+1-C)+
    PowerSeries.C C*PowerSeries.X)*sL d C:=by
 unfold sL
 rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
  ds,dS]
 simp only [map_sub,map_neg]
 linear_combination PowerSeries.C ((d:ℝ)+1)*Ex C*bl d
theorem sZ (d:ℕ)(C:ℝ):
  PowerSeries.coeff 0 (sL d C)=1:=by
 simp [sL,PowerSeries.coeff_mul,Ex,binomialSeries]
theorem sSC (d:ℕ) (C:ℝ):
  PowerSeries.coeff 1 (sL d C)=(d:ℝ)+1 - C:=by
 have h:=congrArg (PowerSeries.coeff 0) (di d C)
 simpa only [sub_mul,one_mul,add_mul,mul_assoc,map_sub,map_add,
  PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_C_mul,
  PowerSeries.coeff_derivative,Nat.cast_zero,zero_add,mul_one,
  sub_zero,mul_zero,add_zero,sZ] using h
theorem ssc (d:ℕ) (C:ℝ) (n:ℕ):
  ((n:ℝ)+2)*PowerSeries.coeff (n+2) (sL d C)=
   (((n:ℝ)+2)+(d:ℝ) - C)*
     PowerSeries.coeff (n+1) (sL d C)+
    C*PowerSeries.coeff n (sL d C):=by
 have h:=congrArg (PowerSeries.coeff (n+1)) (di d C)
 simp only [sub_mul,one_mul,add_mul,mul_assoc,map_sub,map_add,
  PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
  PowerSeries.coeff_derivative,Nat.cast_add,Nat.cast_one] at h
 nlinarith [h]
theorem sSc (d:ℕ) (C:ℝ) (n:ℕ):
  PowerSeries.coeff n (sL d C)=Cs (d:ℝ) C n:=by
 induction n using Nat.strong_induction_on with
 | ind n ih=>
   cases n with
   | zero=>simp [sZ,cZ]
   | succ n=>
    cases n with
    | zero=>simp [sSC,oN]
    | succ n=>
     have Hh0:=ih n (by omega)
     have hh1:=ih (n+1) (by omega)
     have hrec:=ssc d C n
     rw [Hh0,hh1] at hrec
     change PowerSeries.coeff (n+2) (sL d C)=_
     rw [Cs]
     apply (eq_div_iff (show (n:ℝ)+2≠0 by positivity)).2
     nlinarith [hrec]
theorem dI(d:ℕ)(C:ℝ):
  (1-PowerSeries.X)*cM d C=
   PowerSeries.X*sL d C:=by
 unfold cM sL
 linear_combination PowerSeries.X*Ex C*bl d
theorem cSc (d:ℕ) (C:ℝ) (n:ℕ):
  PowerSeries.coeff n (cM d C)=
   ∑ i∈range n,PowerSeries.coeff i (sL d C):=by
 induction n with
 | zero=>simp [cM]
 | succ n ih=>
   have h:=congrArg (PowerSeries.coeff (n+1)) (dI d C)
   simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul] at h
   rw [Finset.sum_range_succ,← ih]
   linarith [h]
theorem Ssc (d:ℕ)(C:ℝ)(n:ℕ):
  PowerSeries.coeff n (sL d C)=
   ∑i∈range (n+1),
    ((-C)^i/(i.factorial:ℝ))*((d+(n-i)).choose d:ℝ):=by
 rw [sL,PowerSeries.coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [Ex,binomialSeries,PowerSeries.coeff_mk]
theorem cXb (d n:ℕ):
  PowerSeries.coeff n (PowerSeries.X*binomialSeries (d+1))=
   ((d+n).choose (d+1):ℝ):=by
 cases n with
 | zero=>simp
 | succ n=>
   simp only [PowerSeries.coeff_succ_X_mul,binomialSeries,PowerSeries.coeff_mk]
   congr 2
   omega
theorem csc (d:ℕ)(C:ℝ)(n:ℕ):
  PowerSeries.coeff n (cM d C)=
   ∑i∈range (n+1),
    ((-C)^i/(i.factorial:ℝ))*((d+(n-i)).choose (d+1):ℝ):=by
 rw [cM,PowerSeries.coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [Ex,PowerSeries.coeff_mk,cXb]
theorem snC {L d c i:ℕ}(hL:0<L)(hi:c+i<=L):
  ((-1:ℝ)^c*normalizer L d)*nC L d (c+i)=
   (-1:ℝ)^i*cW L d (c+i):=by
 have hs:(-1:ℝ)^c*(-1)^c=1:=by rw [←mul_pow];norm_num
 rw [nC,if_pos hi,pow_add]
 have hB:=(np (d:=d) hL).ne'
 field_simp [hB]
 linear_combination cW L d (c+i)*hs
theorem ID {L d c:ℕ} (hL:0<L) (hc:c<=L) (C:ℝ):
  (-1:ℝ)^c*normalizer L d*pS L d c C=
   (L:ℝ)*PowerSeries.coeff (L - c) (sL d C) -
    (d:ℝ)*PowerSeries.coeff (L - c) (cM d C):=by
 rw [pS,mul_sum,Ssc,csc,
  mul_sum,mul_sum,← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 have hci:c+i<=L:=by have:=Finset.mem_range.mp hi;omega
 have h:=snC (d:=d) hL hci
 rw [wE hci,show L+d-(c+i)=d+(L-c-i) by omega] at h
 rw [neg_pow]
 linear_combination C^i/i.factorial*h
theorem iD {L d c:ℕ}(hL:0<L)(hc:c<=L)(C:ℝ):
  (-1:ℝ)^c*normalizer L d*pS L d c C=
   (L:ℝ)*Cs (d:ℝ) C (L-c) -
    (d:ℝ)*(∑i∈range (L-c),Cs (d:ℝ) C i):=by
 rw [ID hL hc,cSc]
 simp_rw [sSc]
theorem pH {L d c:ℕ}{C:ℝ}
  (hL:0<L)(hc:c<=L)(hC:0<=C)(hCd:C<=(d:ℝ))
  (hga:(d:ℝ)*C<=(L:ℝ)):
  ((L:ℝ) - (d:ℝ)*C)/(((d:ℝ)+1)*normalizer L d)<=
   (-1:ℝ)^c*pS L d c C:=by
 rw [←div_div,div_le_iff₀ (np (d:=d) hL),mul_right_comm,
  iD hL hc]
 exact cSm hC hCd hga _ (Nat.cast_le.mpr (Nat.sub_le L c))
def BD(L u:ℕ):ℝ:=
 ((L:ℝ) -(u:ℝ)^2)/(((u:ℝ)+1)*normalizer L u)
theorem bP {L u:ℕ} (h:u^2<L):0<BD L u:=by
 have hL:0<L:=lt_of_le_of_lt (Nat.zero_le _) h
 have h':(u:ℝ)^2<L:=by exact_mod_cast h
 exact div_pos (sub_pos.mpr h') (mul_pos (by positivity) (np hL))
theorem BU {L u c:ℕ} {t:ℝ} (h:u^2<L)
  (hc:c<=L) (ht:0<=t) (Ht:t<=(u:ℝ)):
  BD L u<=(-1:ℝ)^c*pS L u c t:=by
 have hL:0<L:=lt_of_le_of_lt (Nat.zero_le _) h
 have hs:(u:ℝ)^2<=L:=by exact_mod_cast h.le
 have HT:(u:ℝ)*t<=(u:ℝ)^2:=by
  simpa only [pow_two] using mul_le_mul_of_nonneg_left Ht (Nat.cast_nonneg u)
 exact (div_le_div_of_nonneg_right (sub_le_sub_left HT _)
  (mul_nonneg (by positivity) (np hL).le)).trans
  (pH hL hc ht Ht (HT.trans hs))
abbrev bD(d:ℕ):ℕ:=2*(d+1)^2+1
theorem bg(d:ℕ):(d+1)^2<bD d:=by
 unfold bD
 omega
theorem bsm (d:ℕ) {c:ℕ} {t:ℝ} (hc:c<=bD d)
  (ht:0<=t) (Ht:t<=((d+1:ℕ):ℝ)):
  0<BD (bD d) (d+1)/\
   BD (bD d) (d+1)<=
    (-1:ℝ)^c*pS (bD d) (d+1) c t:=
 ⟨bP (bg d),
  BU (bg d) hc ht Ht⟩
end GS.Scalar
end
end
end

section
open Finset(card_powersetCard mem_powersetCard mem_range mul_sum range sum_congr)
section
noncomputable section
open scoped BigOperators
namespace GS
universe u v
noncomputable def uP{α:Type u}(sample:Finset α)
  (event:α->Prop):ℝ:=by
 classical
 exact((sample.filter event).card:ℝ)/(sample.card:ℝ)
noncomputable def uM{α:Type u}(sample:Finset α)
  (f:α->ℝ):ℝ:=
 (∑a∈sample,f a)/(sample.card:ℝ)
def eS {α:Type u}(U:Finset α)(k:ℕ):Finset (Finset α):=
 U.powersetCard k
noncomputable def cS{α:Type u}{ι:Type v}(I:Finset ι)
  (support:ι->Finset α)(weight:ι->ℝ)(B:Finset α):ℝ:=by
 classical
 exact∑i∈I,if support i⊆B then weight i else 0
theorem Sb (m n:ℕ) (hm:m<=n+1) {f:ℕ->ℝ} {B:ℝ}
  (hB:0<=B) (h:∀ i∈range m,f i<=B*(n.choose i:ℝ)):
  (∑ i∈range m,f i)<=B*2^n:=by
 refine (Finset.sum_le_sum h).trans ?_
 rw [← mul_sum]
 apply mul_le_mul_of_nonneg_left _ hB
 have total:(∑ i∈range (n+1),(n.choose i:ℝ))=2^n:=by
  exact_mod_cast Nat.sum_range_choose n
 rw [← total]
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _=>Nat.cast_nonneg _)
theorem Ms{α:Type u}{U A:Finset α}{k:ℕ}:
  A∈eS U k↔A⊆U/\A.card=k:=by
 exact mem_powersetCard
theorem Ce{α:Type u}(U:Finset α)(k:ℕ):
  (eS U k).card=U.card.choose k:=by
 exact card_powersetCard k U
theorem Fi {α:Type u}[DecidableEq α]
  (U S:Finset α)(k:ℕ)(Hu:S⊆U)(Hk:S.card<=k):
  ((eS U k).filter (fun B=>S⊆B)).card=
   (U.card-S.card).choose (k-S.card):=by
 exact Finset.card_filter_powersetCard_subset S U k Hu Hk
variable{α:Type u}{ι:Type v}
theorem uf(sample:Finset α)(event:α->Prop)
  [DecidablePred event]:
  uP sample event=((sample.filter event).card:ℝ)/(sample.card:ℝ):=by
 unfold uP
 congr
theorem uF (sample:Finset α):
  uP sample (fun _=>False)=0:=by
 classical
 simp [uP]
theorem uc(sample:Finset α)(P Q:α->Prop)
  (h:∀ a∈sample,P a↔Q a):
  uP sample P=uP sample Q:=by
 classical
 have hf:sample.filter P=sample.filter Q:=Finset.filter_congr h
 simp only[uP,hf]
theorem uz (sample:Finset α):
  uM sample (fun _=>0)=0:=by
 simp [uM]
theorem Um (sample:Finset α)(c:ℝ)(f:α->ℝ):
  uM sample (fun a=>c*f a)=c*uM sample f:=by
 unfold uM
 rw [←mul_sum,mul_div_assoc]
theorem ui (sample:Finset α)(event:α->Prop)
  [DecidablePred event]:
  uP sample event=uM sample (fun a=>if event a then 1 else 0):=by
 classical
 simp [uP,uM]
 congr
theorem Us (sample:Finset α)(I:Finset ι)(f:ι->α->ℝ):
  uM sample (fun a=>∑i∈I,f i a)=
   ∑i∈I,uM sample (f i):=by
 simp only [uM,←Finset.sum_div]
 rw [Finset.sum_comm]
theorem Ue [DecidableEq α]
  (U S:Finset α) (k:ℕ) (Hu:S⊆U) (Hk:S.card<=k):
  uP (eS U k) (fun B=>S⊆B)=
   (((U.card - S.card).choose (k - S.card):ℕ):ℝ)/
    (U.card.choose k:ℝ):=by
 classical
 rw [uf]
 have hc:=Fi U S k Hu Hk
 have hc':((eS U k).filter (fun B=>S⊆B)).card=
   (U.card - S.card).choose (k - S.card):=by
  convert hc using 1
 rw [hc',Ce]
end GS
namespace GS.DS
universe u v
noncomputable def fR(N n j:ℕ):ℝ:=
 (n.descFactorial j:ℝ)/(N.descFactorial j:ℝ)
theorem fZ(N n:ℕ):fR N n 0=1:=by
 simp[fR]
theorem fN(N n j:ℕ):0<=fR N n j:=by
 unfold fR
 positivity
theorem Fe{N n j:ℕ}(h:n<j):
  fR N n j=0:=by
 simp[fR,Nat.descFactorial_eq_zero_iff_lt.mpr h]
theorem fl (N n j:ℕ):
  fR N n (j+1)=
   ((n-j:ℕ):ℝ)/((N-j:ℕ):ℝ)*fR N n j:=by
 simp only [fR,Nat.descFactorial_succ,Nat.cast_mul]
 exact mul_div_mul_comm _ _ _ _
theorem sb (N n s:ℕ) (HN:n<=N):
   ((n - s:ℕ):ℝ)/((N - s:ℕ):ℝ)<=(n:ℝ)/(N:ℝ):=by
 by_cases hsn:s<=n
 · by_cases Hn:s<N
   · have hN:(0:ℝ)<N:=by exact_mod_cast (Nat.zero_le s).trans_lt Hn
     have hNs:(0:ℝ)<(N - s:ℕ):=by
       exact_mod_cast Nat.sub_pos_of_lt Hn
     rw [div_le_div_iff₀ hNs hN]
     rw [Nat.cast_sub hsn,Nat.cast_sub Hn.le]
     have hhN:(n:ℝ)<=N:=by exact_mod_cast HN
     have hs:(0:ℝ)<=s:=by positivity
     nlinarith
   · have Hq:s=N:=le_antisymm (hsn.trans HN) (by omega)
     subst s
     simp only [Nat.sub_self,Nat.cast_zero,div_zero]
     positivity
 · have hns:n<=s:=by omega
   simp only [Nat.sub_eq_zero_of_le hns,Nat.cast_zero,zero_div]
   positivity
theorem FC(N n j:ℕ):
  fR N n j=(n.choose j:ℝ)/(N.choose j:ℝ):=by
 have hj:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
 simp only[fR,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
 exact mul_div_mul_left _ _ hj
theorem ccr (N n j:ℕ) (Hn:n<=N) (Hj:j<=n):
  ((N - j).choose (n - j):ℝ)/(N.choose n:ℝ)=fR N n j:=by
 rw [FC]
 have HN:(N.choose n:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos Hn).ne'
 have Nj:(N.choose j:ℝ)≠0:=by
  exact_mod_cast (Nat.choose_pos (Hj.trans Hn)).ne'
 apply (div_eq_div_iff HN Nj).mpr
 have h:(N.choose n:ℝ)*(n.choose j:ℝ)=
   (N.choose j:ℝ)*((N - j).choose (n - j):ℝ):=by
  exact_mod_cast Nat.choose_mul (n:=N) (k:=n) Hj
 nlinarith
theorem er {α:Type u}
   (U S:Finset α) (k:ℕ) (Hu:S⊆U) (hk:k<=U.card):
   uP (eS U k) (fun B=>S⊆B)=fR U.card k S.card:=by
 classical
 by_cases Hk:S.card<=k
 · rw [Ue U S k Hu Hk]
   exact ccr U.card k S.card hk Hk
 · have hzero:uP (eS U k) (fun B=>S⊆B)=
       uP (eS U k) (fun _=>False):=by
     apply uc
     intro B hB
     constructor
     · intro hSB
       have Hr:B.card=k:=(Ms.mp hB).2
       exact Hk (Hr ▸ Finset.card_le_card hSB)
     · exact False.elim
   rw [hzero,uF]
   exact (Fe (N:=U.card) (by omega)).symm
theorem UM {α:Type u}(sample:Finset α)
  (event:α->Prop)[DecidablePred event](c:ℝ):
  uM sample (fun a=>if event a then c else 0)=c*uP sample event:=by
 classical
 have hf:(fun a=>if event a then c else (0:ℝ))=
   (fun a=>c*(if event a then 1 else 0)):=by
  funext a
  split_ifs<;>simp
 rw [hf,Um,←ui]
theorem uS {α:Type u} {ι:Type v}
  (sample:Finset (Finset α)) (I:Finset ι)
  (support:ι->Finset α) (weight:ι->ℝ):
  uM sample (cS I support weight)=
   ∑ i∈I,weight i*uP sample (fun B=>support i⊆B):=by
 classical
 unfold cS
 rw [Us]
 apply sum_congr rfl
 intro i hi
 exact UM sample (fun B=>support i⊆B) (weight i)
end GS.DS
namespace GS.HC
open scoped BigOperators
open GS.DS
universe u
theorem Cq {α:Type u}[DecidableEq α]
  (B W:Finset α)(j:ℕ):
  ((B∩W).card.choose j:ℝ)=
   cS (W.powersetCard j) id (fun _=>1) B:=by
 classical
 have hf:(W.powersetCard j).filter (fun S=>S⊆B)=(B∩W).powersetCard j:=by
  ext S
  simp only [Finset.mem_filter,mem_powersetCard,Finset.subset_inter_iff]
  tauto
 unfold cS
 have hc:=congrArg (fun S:Finset (Finset α)=>(S.card:ℝ)) hf
 simpa only [id_eq,Finset.sum_boole,card_powersetCard] using hc.symm
theorem Uc {α:Type u} [DecidableEq α]
  (U W:Finset α) (n j:ℕ) (WU:W⊆U) (hn:n<=U.card):
  uM (eS U n) (fun B=>((B∩W).card.choose j:ℝ))=
   (W.card.choose j:ℝ)*fR U.card n j:=by
 classical
 have hf:(fun B:Finset α=>((B∩W).card.choose j:ℝ))=
   cS (W.powersetCard j) id (fun _=>1):=by
  funext B
  exact Cq B W j
 rw [hf,uS]
 calc
  (∑ S∈W.powersetCard j,
    (1:ℝ)*uP (eS U n) (fun B=>id S⊆B))=
    ∑ _S∈W.powersetCard j,fR U.card n j:=by
   apply sum_congr rfl
   intro S hS
   obtain ⟨Hw,Hr⟩:=mem_powersetCard.mp hS
   simp only [one_mul,id_eq]
   rw [er U S n (Hw.trans WU) hn,Hr]
  _=_:=by simp [card_powersetCard]
def sM(v n q:ℕ)(θ:ℝ)(j:ℕ):ℝ:=
 (θ⁻¹)^j*(q.choose j:ℝ)*fR v n j
def Sp(v n q:ℕ)(θ:ℝ):ℝ:=
 (n:ℝ)*(q:ℝ)/((v:ℝ)*θ)
def Sf(v n q:ℕ)(θ:ℝ)(i:ℕ):ℝ:=
 ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/((v-i:ℕ):ℝ))*θ⁻¹
theorem Sn (v n q j:ℕ) {θ:ℝ} (Ht:0<=θ):
  0<=sM v n q θ j:=by
 unfold sM
 exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr Ht) _) (Nat.cast_nonneg _))
  (fN _ _ _)
theorem pQ(v n q:ℕ)(θ:ℝ)(j:ℕ):
  (∏i∈range j,Sf v n q θ i)=
   (θ⁻¹)^j*(q.descFactorial j:ℝ)*fR v n j:=by
 induction j with
 | zero=>simp[DS.fZ]
 | succ j ih=>
   rw[Finset.prod_range_succ,ih,Nat.descFactorial_succ,Nat.cast_mul,
    fl,pow_succ]
   unfold Sf
   ring
theorem Bi(v n q:ℕ)(θ:ℝ)(j:ℕ):
  sM v n q θ j=
   (∏i∈range j,Sf v n q θ i)/(j.factorial:ℝ):=by
 rw[pQ,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
 unfold sM
 have hj:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
 field_simp[hj]
theorem SN(v n q i:ℕ){θ:ℝ}(Ht:0<=θ):
  0<=Sf v n q θ i:=by
 unfold Sf
 positivity
theorem sN(v n q:ℕ){θ:ℝ}(Ht:0<=θ):
  0<=Sp v n q θ:=by
 unfold Sp
 positivity
theorem PA (v n q i:ℕ) {θ:ℝ}
  (Hn:n<=v) (Ht:0<=θ):
  Sf v n q θ i<=Sp v n q θ:=by
 have hq:((q - i:ℕ):ℝ)<=(q:ℝ):=by exact_mod_cast Nat.sub_le q i
 have hr:=sb v n i Hn
 unfold Sf
 calc
  ((q - i:ℕ):ℝ)*(((n - i:ℕ):ℝ)/((v - i:ℕ):ℝ))*θ⁻¹<=
    (q:ℝ)*((n:ℝ)/(v:ℝ))*θ⁻¹:=
   mul_le_mul_of_nonneg_right (mul_le_mul hq hr (by positivity) (Nat.cast_nonneg _))
    (inv_nonneg.mpr Ht)
  _=_:=by simp only [Sp,div_eq_mul_inv,mul_inv_rev];ring
theorem sFl (v n q i:ℕ) {θ:ℝ}
  (HN:n<=v) (Hn:i<n) (Ht:0<θ):
  Sp v n q θ - Sf v n q θ i<=
   (i:ℝ)*((n:ℝ)+(q:ℝ))/((v:ℝ)*θ):=by
 have hv:0<(v:ℝ):=by exact_mod_cast (Nat.zero_le i).trans_lt (Hn.trans_le HN)
 have Hv:0<((v-i:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt (Hn.trans_le HN)
 have hn:((n-i:ℕ):ℝ)=(n:ℝ)-i:=Nat.cast_sub Hn.le
 have Hq:(q:ℝ)<=((q-i:ℕ):ℝ)+i:=by exact_mod_cast (show q<=q-i+i by omega)
 have hnu:(n:ℝ)*q-i*((n:ℝ)+q)<=((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ):=by
  nlinarith [mul_nonneg (by linarith:0<=((q-i:ℕ):ℝ)+i-q)
   (Nat.cast_nonneg (n-i) (α:=ℝ)),sq_nonneg (i:ℝ)]
 have hr:=div_le_div_of_nonneg_left (Nat.cast_nonneg (n-i) (α:=ℝ)) Hv
  (Nat.cast_le.mpr (Nat.sub_le v i))
 have hlo:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (q-i))) (inv_nonneg.mpr Ht.le)
 unfold Sp Sf
 apply sub_le_iff_le_add.mpr
 calc
  _<=((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹+i*((n:ℝ)+q)/(v*θ):=by
   rw [show ((q-i:ℕ):ℝ)*(((n-i:ℕ):ℝ)/v)*θ⁻¹=
    ((q-i:ℕ):ℝ)*((n-i:ℕ):ℝ)/(v*θ) by ring,← add_div]
   apply div_le_div_of_nonneg_right _ (mul_nonneg hv.le Ht.le)
   linarith
  _<=_:=by linarith
theorem sFL (v n q i:ℕ) {θ K:ℝ}
  (HN:n<=v) (Hn:i<n) (Ht:0<θ)
  (hK:Sp v n q θ<=K):
  Sp v n q θ - Sf v n q θ i<=
   (i:ℝ)*((n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)):=by
 have hn:(0:ℝ)<n:=by exact_mod_cast (Nat.zero_le i).trans_lt Hn
 have hv:(0:ℝ)<v:=hn.trans_le (by exact_mod_cast HN)
 have Hr:(q:ℝ)/((v:ℝ)*θ)=Sp v n q θ/(n:ℝ):=by
  unfold Sp
  field_simp [hn.ne',hv.ne',Ht.ne']
 calc
  Sp v n q θ - Sf v n q θ i<=
    (i:ℝ)*((n:ℝ)+(q:ℝ))/((v:ℝ)*θ):=
   sFl v n q i HN Hn Ht
  _=(i:ℝ)*((n:ℝ)/((v:ℝ)*θ)+
    Sp v n q θ/(n:ℝ)):=by rw [← Hr];ring
  _<=_:=mul_le_mul_of_nonneg_left
   (add_le_add le_rfl (div_le_div_of_nonneg_right hK hn.le)) (Nat.cast_nonneg i)
theorem aE (a b x y : ℝ) :
  |a*x - b*y| <= |a-b| * |x| + |b| * |x-y| := by
 calc
  _ = |(a-b)*x + b*(x-y)| := by congr 1; ring
  _ <= _ := by simpa only [abs_mul] using abs_add_le ((a-b)*x) (b*(x-y))
theorem psp (a:ℕ->ℝ) {t K E:ℝ}
  (ht:0<=t) (Hk:t<=K) (hK:1<=K) (hE:0<=E)
  (j:ℕ) (ha:∀ i<j,0<=a i/\a i<=t/\t - a i<=E):
  0<=t^j - ∏ i∈range j,a i/\
   t^j - ∏ i∈range j,a i<=(j:ℝ)*E*K^j:=by
 induction j with
 | zero=>simp
 | succ j ih=>
  have ha' (i:ℕ) (hi:i<j):=ha i (hi.trans (Nat.lt_succ_self j))
  obtain ⟨hp,he⟩:=ih ha'
  obtain ⟨hj,Hj,HJ⟩:=ha j (Nat.lt_succ_self j)
  let P:=∏ i∈range j,a i
  have hP:0<=P:=Finset.prod_nonneg fun i hi=>(ha' i (mem_range.mp hi)).1
  have PK:P<=K^j:=(sub_nonneg.mp hp).trans (pow_le_pow_left₀ ht Hk _)
  rw [pow_succ t,Finset.prod_range_succ,show t^j*t - P*a j=
   (t^j-P)*t+P*(t-a j) by ring]
  refine ⟨add_nonneg (mul_nonneg hp ht) (mul_nonneg hP (sub_nonneg.mpr Hj)),?_⟩
  calc
   _<=((j:ℝ)*E*K^j)*K+K^j*E:=
    (add_le_add) (mul_le_mul he Hk ht (by positivity))
     (mul_le_mul PK HJ (sub_nonneg.mpr Hj) (by positivity))
   _<=_:=by
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hK) j) hE) (sub_nonneg.mpr hK)]
theorem sbm (v n q j:ℕ){θ:ℝ}
  (Hn:n<=v)(Ht:0<=θ):
  sM v n q θ j<=
   Sp v n q θ^j/(j.factorial:ℝ):=by
 rw [Bi]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 simpa using Finset.prod_le_prod₀ (s:=range j)
  (fun i _=>SN v n q i Ht)
  (fun i _=>PA v n q i Hn Ht)
theorem BI (v n q L j:ℕ) {θ K:ℝ}
  (Hn:n<=v) (Ht:0<=θ) (hK:1<=K)
  (Hk:Sp v n q θ<=K) (hj:j<=L):
  sM v n q θ j<=K^L:=by
 have ht:=sN v n q Ht
 refine (sbm v n q j Hn Ht).trans ?_
 exact (div_le_self (pow_nonneg ht j) (by exact_mod_cast Nat.factorial_pos j)).trans
  ((pow_le_pow_left₀ ht Hk j).trans (pow_le_pow_right₀ hK hj))
theorem sBM (v n q L j:ℕ){θ K:ℝ}
  (hn:0<n)(Ln:L<=n)(Hn:n<=v)(_hqv:q<=v)
  (Ht:0<θ)(hK:1<=K)(Hk:Sp v n q θ<=K)(hj:j<=L):
  |sM v n q θ j -
    Sp v n q θ^j/(j.factorial:ℝ)|<=
   (L:ℝ)^2*K^L*((n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)):=by
 let B:=(n:ℝ)/((v:ℝ)*θ)+K/n
 have hB:0<=B:=by dsimp [B];positivity
 have hh:=psp (Sf v n q θ)
  (sN v n q Ht.le) Hk hK (mul_nonneg (Nat.cast_nonneg L) hB) j<| by
   intro i hi
   refine ⟨SN _ _ _ _ Ht.le,PA _ _ _ _ Hn Ht.le,?_⟩
   exact (sFL v n q i Hn (by omega) Ht Hk).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i<=L by omega)) hB)
 rw [Bi,abs_sub_comm,←sub_div,
  abs_of_nonneg (div_nonneg hh.1 (Nat.cast_nonneg _))]
 refine (div_le_self hh.1 (by exact_mod_cast Nat.factorial_pos j)).trans (hh.2.trans ?_)
 calc
  _<=(L:ℝ)*(L*B)*K^L:=by gcongr
  _=_:=by dsimp [B];ring
theorem cSL (v n k:ℕ) {θ K:ℝ}
  (hk:0<k) (HK:(k:ℝ)<=2*(n:ℝ)) (HN:n<=k)
  (HV:(k:ℝ)^2<=2*(v:ℝ)) (Ht:0<θ) (hT1:θ<=1) (hK:0<=K):
  (n:ℝ)/((v:ℝ)*θ)+K/(n:ℝ)<=
   2*(K+1)/((k:ℝ)*θ):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Hn:(0:ℝ)<n:=by linarith
 have Hv:(0:ℝ)<v:=by nlinarith [sq_pos_of_pos Hk]
 have hn:(n:ℝ)*k<=2*v:=by
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr HN:(n:ℝ)<=k) Hk.le]
 have ht:(k:ℝ)*θ<=2*n:=(mul_le_of_le_one_right Hk.le hT1).trans HK
 have h₁:(n:ℝ)/(v*θ)<=2/(k*θ):=by
  apply (div_le_div_iff₀ (mul_pos Hv Ht) (mul_pos Hk Ht)).2
  nlinarith [mul_le_mul_of_nonneg_right hn Ht.le]
 have h₂:K/n<=(2*K)/(k*θ):=by
  apply (div_le_div_iff₀ Hn (mul_pos Hk Ht)).2
  nlinarith [mul_le_mul_of_nonneg_left ht hK]
 exact (add_le_add h₁ h₂).trans_eq (by ring)
def mE(L:ℕ)(K:ℝ):ℝ:=
 2*(L:ℝ)^2*K^L*(K+1)
theorem ER(L:ℕ){K:ℝ}(hK:0<=K):
  0<=mE L K:=by
 unfold mE
 positivity
theorem sV (v n q k L j:ℕ){θ K:ℝ}
  (hk:0<k)(Hk:(k:ℝ)<=2*(n:ℝ))(Hn:n<=k)
  (HK:(k:ℝ)^2<=2*(v:ℝ))(Ln:L<=n)(HN:n<=v)(Hq:q<=v)
  (Ht:0<θ)(hT1:θ<=1)(hK:1<=K)
  (HT:Sp v n q θ<=K)(hj:j<=L):
  |sM v n q θ j -
    Sp v n q θ^j/(j.factorial:ℝ)|<=
   mE L K/((k:ℝ)*θ):=by
 have hk':(0:ℝ)<k:=by exact_mod_cast hk
 have hn:0<n:=by exact_mod_cast (show (0:ℝ)<n by linarith)
 refine (sBM v n q L j hn Ln HN Hq Ht hK HT hj).trans ?_
 exact (mul_le_mul_of_nonneg_left
  (cSL v n k hk Hk Hn HK Ht hT1 (zero_le_one.trans hK))
  (by positivity:0<=(L:ℝ)^2*K^L)).trans_eq (by unfold mE;ring)
def Sl (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):ℝ:=
 ∑r∈range (c+1),a (j+r)*θ^(c-r)*(c.choose r:ℝ)
def pM (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)(c v n q:ℕ):ℝ:=
 if c<=L then
  ∑j∈range (L-c+1),
   (∑r∈range (c+1),
    a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))*
   (q.choose j:ℝ)*fR v n j
 else 0
theorem SSC (a:ℕ->ℝ){θ:ℝ}(Ht:θ≠0)(c j:ℕ):
  θ^(c+j)*(∑r∈range (c+1),
    a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
   Sl a θ c j:=by
 rw [Sl,mul_sum]
 apply sum_congr rfl
 intro r hr
 have Hr:r<=c:=by have:=mem_range.mp hr;omega
 have hp:θ^(c+j)*(θ⁻¹)^(j+r)=θ^(c-r):=by
  rw [show c+j=(c-r)+(j+r) by omega,pow_add,inv_pow,mul_assoc,
   mul_inv_cancel₀ (pow_ne_zero _ Ht),mul_one]
 calc
  θ^(c+j)*(a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))=
    (θ^(c+j)*(θ⁻¹)^(j+r))*(a (j+r)*(c.choose r:ℝ)):=by ring
  _=_:=by rw [hp];ring
theorem sCs (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):
  Sl a θ c j=a (c+j)+
   ∑r∈range c,a (j+r)*θ^(c-r)*(c.choose r:ℝ):=by
 rw [Sl,Finset.sum_range_succ]
 simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
 rw [Nat.add_comm j c]
 ring
theorem sel (a:ℕ->ℝ) {θ:ℝ}
  (ha:∀ m,|a m|<=1) (Ht:0<=θ) (hT1:θ<=1) (c j:ℕ):
  |Sl a θ c j - a (c+j)|<=(2:ℝ)^c*θ:=by
 rw [sCs,add_sub_cancel_left,mul_comm (2^c:ℝ)]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Sb c c (Nat.le_succ c) Ht ?_)
 intro r hr
 have hp:θ^(c-r)<=θ:=by
  simpa using pow_le_pow_of_le_one Ht hT1 (Nat.sub_pos_of_lt (mem_range.mp hr))
 rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg Ht,Nat.abs_cast]
 apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
 exact (mul_le_mul_of_nonneg_right (ha _) (pow_nonneg Ht _)).trans (by simpa using hp)
theorem slu (a:ℕ->ℝ){θ:ℝ}
  (ha:∀ m,|a m|<=1)(Ht:0<=θ)(hT1:θ<=1)
  (L c j:ℕ)(hc:c<=L):
  |Sl a θ c j-a (c+j)|<=(2:ℝ)^L*θ:=by
 apply (sel a ha Ht hT1 c j).trans
 gcongr
 norm_num
theorem UP {α:Type u}[DecidableEq α]
  (U W:Finset α)(n m:ℕ)(b:ℕ->ℝ)(Hw:W⊆U)(hn:n<=U.card):
  uM (eS U n)
    (fun B=>∑j∈range m,b j*((B∩W).card.choose j:ℝ))=
   ∑j∈range m,b j*(W.card.choose j:ℝ)*fR U.card n j:=by
 rw [Us]
 apply sum_congr rfl
 intro j _
 rw [Um,Uc U W n j Hw hn]
 ring
theorem Ui {α:Type u} [DecidableEq α]
   (U W:Finset α) (n L c:ℕ) (a:ℕ->ℝ) (θ:ℝ)
   (Hw:W⊆U) (hn:n<=U.card):
   uM (eS U n) (fun B=>if c<=L then
       ∑ j∈range (L - c+1),
         (∑ r∈range (c+1),
           a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ))*
         ((B∩W).card.choose j:ℝ)
       else 0)=pM a L θ c U.card n W.card:=by
 by_cases hc:c<=L
 · simp only [hc,↓reduceIte,pM]
   exact UP U W n (L - c+1)
     (fun j=>∑ r∈range (c+1),
       a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ)) Hw hn
 · simp [hc,pM,uz]
theorem spI (a:ℕ->ℝ)(L c v n q:ℕ)
  {θ:ℝ}(Ht:θ≠0)(hc:c<=L):
  θ^c*pM a L θ c v n q=
   ∑j∈range (L-c+1),
    Sl a θ c j*sM v n q θ j:=by
 rw [pM,if_pos hc,mul_sum]
 apply sum_congr rfl
 intro j _
 rw [←SSC a Ht c j]
 simp only [sM,pow_add θ c j,inv_pow]
 field_simp [pow_ne_zero j Ht]
def cE(L:ℕ)(K:ℝ):ℝ:=
 ((L:ℝ)+1)*((2:ℝ)^L*K^L+mE L K)
theorem Ca (L:ℕ) {K:ℝ} (hK:0<K):
  0<cE L K:=by
 unfold cE
 exact mul_pos (by positivity)
  (add_pos_of_pos_of_nonneg (mul_pos (pow_pos (by norm_num) _) (pow_pos hK _))
   (ER L hK.le))
theorem pIM
  (a:ℕ->ℝ) (L c v n q k:ℕ) {θ K:ℝ}
  (ha:∀ m,|a m|<=1) (hc:c<=L)
  (hk:0<k) (HK:(k:ℝ)<=2*(n:ℝ)) (HN:n<=k)
  (Hv:(k:ℝ)^2<=2*(v:ℝ)) (Ln:L<=n) (Hn:n<=v) (Hq:q<=v)
  (Ht:0<θ) (hT1:θ<=1) (hK:1<=K) (Hk:Sp v n q θ<=K):
  |θ^c*pM a L θ c v n q -
    ∑ j∈range (L - c+1),
     a (c+j)*Sp v n q θ^j/(j.factorial:ℝ)|<=
   cE L K*(θ+1/((k:ℝ)*θ)):=by
 let D:=mE L K
 let z:=(k:ℝ)*θ
 have hz:0<=z:=mul_nonneg (Nat.cast_nonneg _) Ht.le
 have hD:0<=D:=ER L (zero_le_one.trans hK)
 let E:=(2:ℝ)^L*θ*K^L+D/z
 have hE:0<=E:=by dsimp [E];positivity
 rw [spI a L c v n q Ht.ne' hc,← Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs ..).trans ?_
 have bound (j:ℕ) (hj:j∈range (L-c+1)):
   |Sl a θ c j*sM v n q θ j -
    a (c+j)*Sp v n q θ^j/j.factorial|<=E:=by
  have Hj:j<=L:=by have:=mem_range.mp hj;omega
  rw [mul_div_assoc]
  refine (aE ..).trans ?_
  rw [abs_of_nonneg (Sn v n q j Ht.le)]
  have hb:=slu a ha Ht.le hT1 L c j hc
  have hm:=BI v n q L j Hn Ht.le hK Hk Hj
  have he:=sV v n q k L j
   hk HK HN Hv Ln Hn Hq Ht hT1 hK Hk Hj
  exact add_le_add (mul_le_mul hb hm (Sn v n q j Ht.le) (by positivity))
   ((mul_le_mul (ha _) he (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
 calc
  _<=((L-c+1:ℕ):ℝ)*E:=by simpa [nsmul_eq_mul] using
      (range (L-c+1)).sum_le_card_nsmul _ E bound
  _<=((L:ℝ)+1)*E:=
   mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le L c) 1) hE
  _<=_:=by
   rw [cE,mul_assoc]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   dsimp only [E]
   change 2^L*θ*K^L+D/z<=(2^L*K^L+D)*(θ+1/z)
   nlinarith [mul_nonneg hD Ht.le,div_nonneg (by positivity:0<=(2:ℝ)^L*K^L) hz,
    show (2:ℝ)^L*K^L/z=2^L*K^L*(1/z) by ring,
    show D/z=D*(1/z) by ring]
end GS.HC
end
end
end

section
noncomputable section
open scoped BigOperators
namespace GS.PS
noncomputable def Sc (a:ℕ->ℝ)(θ:ℝ)(c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),
  a (j+r)*(θ⁻¹)^(j+r)*(c.choose r:ℝ)
noncomputable def sI (a:ℕ->ℝ)(L:ℕ)(θ:ℝ)
  (c n:ℕ):ℝ:=
 if c<=L then
  ∑j∈Finset.range (L-c+1),Sc a θ c j*(n.choose j:ℝ)
 else 0
end GS.PS
namespace GS.HC
open Scalar PS
structure SB(k L v n:ℕ)(θ:ℝ):Prop where
 kp:0<k
 HL:(k:ℝ)<=2*(n:ℝ)
 nk:n<=k
 ssl:(k:ℝ)^2<=2*(v:ℝ)
 degree_le:L<=n
 nv:n<=v
 theta_pos:0<θ
 tl:θ<=1
def bt (d:ℕ):ℝ:=
 BD (bD d) (d+1)/
  (2*cE (bD d) (d+1:ℕ))
theorem bTp (d:ℕ):0<bt d:=
 div_pos (bP (bg d))
  (mul_pos (by norm_num) (Ca _ (by positivity)))
theorem bpe {d c v n q k:ℕ} {θ:ℝ}
  (h:SB k (bD d) v n θ) (hc:c<=bD d) (hq:q<=v)
  (ht:Sp v n q θ<=(d+1:ℕ)):
  |θ^c*pM (nC (bD d) (d+1))
    (bD d) θ c v n q -
   pS (bD d) (d+1) c (Sp v n q θ)|<=
   cE (bD d) (d+1:ℕ)*(θ+1/((k:ℝ)*θ)):=by
 have hL:0<bD d:=lt_of_le_of_lt (Nat.zero_le _) (bg d)
 exact pIM _ _ c v n q k
  (ao hL) hc h.kp h.HL h.nk h.ssl
  h.degree_le h.nv hq h.theta_pos h.tl (by exact_mod_cast Nat.le_add_left 1 d) ht
theorem bps {d c v n q k:ℕ} {θ:ℝ}
  (h:SB k (bD d) v n θ) (hc:c<=bD d) (hq:q<=v)
  (ht:Sp v n q θ<=(d+1:ℕ))
  (hsm:θ+1/((k:ℝ)*θ)<=bt d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*pM
    (nC (bD d) (d+1)) (bD d) θ c v n q):=by
 let D:=cE (bD d) (d+1:ℕ)
 let β:=BD (bD d) (d+1)
 have hD:0<D:=Ca _ (by positivity)
 change θ+1/((k:ℝ)*θ)<=β/(2*D) at hsm
 have Hy:=(le_div_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) hD)).mp hsm
 have Hr:D*(θ+1/((k:ℝ)*θ))<=β/2:=by linarith
 have HB:=(bpe h hc hq ht).trans Hr
 let I:=pM (nC (bD d) (d+1))
  (bD d) θ c v n q
 let F:=pS (bD d) (d+1) c (Sp v n q θ)
 have hs:|(-1:ℝ)^c*(θ^c*I) - (-1:ℝ)^c*F|<=β/2:=by
  simpa only [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using HB
 have hm:β<=(-1:ℝ)^c*F:=
  (bsm d hc (sN _ _ _ h.theta_pos.le) ht).2
 change β/2<=(-1:ℝ)^c*(θ^c*I)
 linarith [(abs_le.mp hs).1]
theorem uI {α:Type*} [DecidableEq α] (U W:Finset α)
  (n L c:ℕ) (a:ℕ->ℝ) (θ:ℝ) (hW:W⊆U) (hn:n<=U.card):
  uM (eS U n) (fun B=>sI a L θ c (W∩B).card)=
   pM a L θ c U.card n W.card:=by
 simpa only [sI,Sc,Finset.inter_comm W] using
  Ui U W n L c a θ hW hn
theorem LO {α:Type*} [DecidableEq α] {U W:Finset α}
  {d c n k:ℕ} {θ:ℝ} (h:SB k (bD d) U.card n θ)
  (hW:W⊆U) (hc:c<=bD d)
  (ht:Sp U.card n W.card θ<=(d+1:ℕ))
  (hsm:θ+1/((k:ℝ)*θ)<=bt d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*uM (eS U n) (fun B=>
    sI (nC (bD d) (d+1))
     (bD d) θ c (W∩B).card)):=by
 rw [uI _ _ _ _ _ _ _ hW h.nv]
 exact bps h hc (Finset.card_le_card hW) ht hsm
end GS.HC
end
end

section
noncomputable section
open Filter Topology
open scoped Pointwise
namespace GS
universe v
abbrev SD(G:Type*):=Finset G × Finset G × Finset G × Finset G
def rC {G:Type v}[AddCommGroup G][DecidableEq G]
  (A T:Finset G)(x:G):ℕ:=
 (T.filter (fun t=>x-t∈A)).card
end GS
namespace GS.DP
universe u
variable{V:Type u}[DecidableEq V]
def fu(An P forbidden:Finset V):Finset V:=
 An \(P∪forbidden)
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def sF(d:SD G):Finset G:=
 d.2.2.2-d.1
def sU (d:SD G):Finset G:=
 fu Finset.univ d.2.2.1 (sF d)
def sP (k:ℕ) (d:SD G):
  Finset (Finset G):=
 eS (sU d) (k - d.2.2.1.card)
def ss(d:SD G):Finset G:=
 d.2.2.1 \ d.2.1
def sC (d:SD G)(x:G):ℕ:=
 rC (ss d) d.2.2.2 x
end GS.DP
namespace GS.SM
open DP
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
def rI (d:SD G)(x:G):Finset G:=
 (d.2.2.2.image (fun t=>x-t))∩sU d
theorem Rf(d:SD G)
 (x:G):rI d x⊆sU d:=Finset.inter_subset_right
end GS.SM
namespace GS.Pr
def H(k:ℕ):ℕ:=⌊(k:ℝ)^(5/8:ℝ)⌋₊
end GS.Pr
namespace GS.Asymptotics
open Pr
theorem nt {a:ℝ}(ha:0<a):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop atTop:=
 (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
theorem nZ {a:ℝ}(ha:a<0):
  Tendsto (fun k:ℕ=>(k:ℝ)^a) atTop (𝓝 0):=by
 simpa only [neg_neg,Function.comp_def] using
  (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp
   (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem nT:Tendsto Nat.sqrt atTop atTop:=by
 apply tendsto_atTop.2
 intro b
 filter_upwards [eventually_ge_atTop (b*b)] with p hp
 exact Nat.le_sqrt.mpr hp
theorem kT {ε:ℝ}(hε:ε<1):
  Tendsto (fun k:ℕ=>(k:ℝ)*(k:ℝ)^(-ε)) atTop atTop:=by
 apply (nt (sub_pos.mpr hε)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
 rw [Real.rpow_sub Hk,Real.rpow_one,Real.rpow_neg Hk.le]
 ring
theorem tE {ε:ℝ}(he0:0<ε)(hE1:ε<1):
  Tendsto (fun k:ℕ=>(k:ℝ)^(-ε)+
   1/((k:ℝ)*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
 have hi:Tendsto (fun k:ℕ=>1/((k:ℝ)*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
  apply (kT hE1).inv_tendsto_atTop.congr
  intro k
  simp only [Pi.inv_apply,one_div]
 simpa only [add_zero] using (nZ (neg_lt_zero.mpr he0)).add hi
theorem He:
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>(H k:ℝ))
   (fun k:ℕ=>(k:ℝ)^(5/8:ℝ)):=
 Asymptotics.isEquivalent_nat_floor.comp_tendsto
  (nt (by norm_num:(0:ℝ)<5/8))
theorem rrt {a b:ℝ}(hab:a<b):
  Tendsto (fun k:ℕ=>(k:ℝ)^a/(k:ℝ)^b) atTop (𝓝 0):=by
 apply (nZ (sub_neg.mpr hab)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 exact Real.rpow_sub (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)) a b
end GS.Asymptotics
namespace GS.DA
open Pr GS.Asymptotics DP HC
def Ss(ε:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(k:ℝ)^(-ε)
def pC(ε C:ℝ)(k:ℕ):ℝ:=
 30*(H k:ℝ)+5*C*Ss ε k
def rM(ε C:ℝ)(k:ℕ):ℝ:=
 pC ε C k+C*Ss ε k*(H k:ℝ)
def Pc(ε C:ℝ)(k:ℕ):ℝ:=pC ε C k/(k:ℝ)
def rF(ε C:ℝ)(k:ℕ):ℝ:=rM ε C k/(k:ℝ)^(2:ℕ)
theorem sSn(ε:ℝ)(k:ℕ):0<=Ss ε k:=by
 unfold Ss
 positivity
theorem sSp (ε:ℝ){k:ℕ}(hk:0<k):0<Ss ε k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 exact mul_pos Hk (Real.rpow_pos_of_pos Hk _)
theorem sSt {ε:ℝ}(hε:ε<1):
  Tendsto (Ss ε) atTop atTop:=
 kT hε
theorem HZ {b:ℝ}(hb:(5/8:ℝ)<b):
  Tendsto (fun k:ℕ=>(H k:ℝ)/(k:ℝ)^b) atTop (𝓝 0):=by
 have he:Asymptotics.IsEquivalent atTop
   (fun k:ℕ=>(H k:ℝ)/(k:ℝ)^b)
   (fun k:ℕ=>(k:ℝ)^(5/8:ℝ)/(k:ℝ)^b):=
  He.div Asymptotics.IsEquivalent.refl
 exact he.symm.tendsto_nhds (rrt hb)
theorem Hz:
  Tendsto (fun k:ℕ=>(H k:ℝ)/(k:ℝ)) atTop (𝓝 0):=by
 simpa only [Real.rpow_one] using HZ (by norm_num:(5/8:ℝ)<1)
theorem rv{ε C:ℝ}(hC:0<=C)(k:ℕ):
  0<=rM ε C k:=by
 unfold rM pC
 have hs:=sSn ε k
 positivity
theorem pZ {ε:ℝ}(hε:0<ε)(C:ℝ):
  Tendsto (Pc ε C) atTop (𝓝 0):=by
 have hh:Tendsto (fun k:ℕ=>
   30*((H k:ℝ)/(k:ℝ))+(5*C)*(k:ℝ)^(-ε)) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_add] using
   (Hz.const_mul 30).add
    ((nZ (neg_lt_zero.mpr hε)).const_mul (5*C))
 apply hh.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(k:ℝ)≠0:=by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
 dsimp [Pc,pC,Ss]
 field_simp [Hk]
theorem rz {ε:ℝ}(hε:0<ε)(C:ℝ):
  Tendsto (rF ε C) atTop (𝓝 0):=by
 have hinv:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=by
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.congr
  intro k
  rfl
 have Ht:=nZ (neg_lt_zero.mpr hε)
 have hh:Tendsto (fun k:ℕ=>Pc ε C k*(k:ℝ)⁻¹+
   C*(((H k:ℝ)/(k:ℝ))*(k:ℝ)^(-ε))) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_mul,zero_add] using
   ((pZ hε C).mul hinv).add
    ((Hz.mul Ht).const_mul C)
 apply hh.congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(k:ℝ)≠0:=by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
 dsimp [Pc,rF,rM,Ss]
 field_simp [Hk]
universe u
variable{G:Type u}
structure SC(ε C:ℝ)(k:ℕ)
  (d:SD G):Prop where
 cN:d.1.card<=H k
 eX:d.2.1.card<=30*H k
 pro:d.2.2.1.card<=30*H k+5*d.2.2.2.card
 sources:(d.2.2.2.card:ℝ)<=C*Ss ε k
theorem SC.oa {ε C:ℝ}{k:ℕ}
  {d:SD G}
  (hD:d.1.card<=H k)(hE:d.2.1.card<=30*H k)
  (hP:d.2.2.1.card<=d.2.1.card+5*d.2.2.2.card)
  (hS:(d.2.2.2.card:ℝ)<=C*Ss ε k):SC ε C k d:=
 ⟨hD,hE,hP.trans (Nat.add_le_add_right hE _),hS⟩
def rm(k:ℕ)(d:SD G):ℕ:=
 k-d.2.2.1.card
theorem rl(k:ℕ)(d:SD G):
 rm k d<=k:=Nat.sub_le _ _
theorem SC.Pa{ε C:ℝ}{k:ℕ}
  {d:SD G}(h:SC ε C k d):
  (d.2.2.1.card:ℝ)<=pC ε C k:=by
 have hp:(d.2.2.1.card:ℝ)<=30*(H k:ℝ)+5*(d.2.2.2.card:ℝ):=by
  exact_mod_cast h.pro
 have hs:=h.sources
 dsimp[pC]
 linarith
variable[AddCommGroup G][DecidableEq G]
theorem SC.Rv {ε C:ℝ} {k:ℕ}
  {d:SD G} (h:SC ε C k d):
  ((d.2.2.1∪sF d).card:ℝ)<=rM ε C k:=by
 have hf:(sF d).card<=d.2.2.2.card*d.1.card:=Finset.card_sub_le
 have hu:=(Finset.card_union_le d.2.2.1 (sF d)).trans (Nat.add_le_add_left hf _)
 have hc:(d.1.card:ℝ)<=H k:=by exact_mod_cast h.cN
 refine (Nat.cast_le.mpr hu:((d.2.2.1∪sF d).card:ℝ)<=_).trans ?_
 push_cast
 exact add_le_add h.Pa (mul_le_mul h.sources hc
  (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.sources))
variable[Fintype G]
def FR(d:SD G):ℕ:=
 (sU d).card
def pD(k:ℕ)(d:SD G):ℝ:=
 (rm k d:ℝ)/(FR d:ℝ)
theorem tb
  (d:SD G)(x:G):
  ((d.2.2.2.image (fun t=>x-t))∩sU d).card<=d.2.2.2.card/\
  ((d.2.2.2.image (fun t=>x-t))∩sU d).card<=FR d:=by
 constructor
 · exact (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
 · exact Finset.card_le_card Finset.inter_subset_right
theorem AD (d:SD G):
  FR d+(d.2.2.1∪sF d).card=Fintype.card G:=by
 simpa only [FR,sU,fu,Finset.card_univ] using
  Finset.card_sdiff_add_card_eq_card
   (Finset.subset_univ (d.2.2.1∪sF d))
theorem fSl(d:SD G):
  FR d<=Fintype.card G:=by
 have h:=AD d
 omega
theorem FL {ε C:ℝ} {k:ℕ}
  {d:SD G}
  (hC:0<=C) (hk:0<k) (HK:k^2<=Fintype.card G)
  (h:SC ε C k d):
  (1 - rF ε C k)*(Fintype.card G:ℝ)<=(FR d:ℝ):=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have hp:(k:ℝ)^2<=Fintype.card G:=by exact_mod_cast HK
 have Hr:=div_le_div_of_nonneg_left (rv (ε:=ε) hC k) (sq_pos_of_pos Hk) hp
 have hca:=(div_le_iff₀ ((sq_pos_of_pos Hk).trans_le hp)).mp Hr
 change _<=rF ε C k*_ at hca
 have hsum:=congrArg (Nat.cast (R:=ℝ)) (AD d)
 push_cast at hsum
 linarith [h.Rv]
structure pb(k:ℕ)
  (d:SD G):Prop where
 tW:2<=k
 ppl:d.2.2.1.card<=k
 rrh:(k:ℝ)/2<=(rm k d:ℝ)
 rrl:rm k d<=k
 FH:(Fintype.card G:ℝ)/2<=(FR d:ℝ)
 TW:(k:ℝ)^(2:ℕ)<=2*(FR d:ℝ)
 ffl:FR d<=Fintype.card G
 RF:rm k d<=FR d
 remainder_pos:0<rm k d
 ffp:0<FR d
 DN:0<pD k d
 density_le:pD k d<=2/(k:ℝ)
theorem pSB {ε C:ℝ} {k:ℕ}
  {d:SD G}
  (hC:0<=C) (hk:2<=k) (HK:k^2<=Fintype.card G)
  (h:SC ε C k d)
  (hHP:Pc ε C k<=1/2)
  (hhR:rF ε C k<=1/2):pb k d:=by
 have hKP:0<k:=by omega
 have Hk:(0:ℝ)<k:=by exact_mod_cast hKP
 have hk2:(2:ℝ)<=k:=by exact_mod_cast hk
 have Hkp:(k:ℝ)^(2:ℕ)<=(Fintype.card G:ℝ):=by exact_mod_cast HK
 have hp0:(0:ℝ)<Fintype.card G:=(sq_pos_of_pos Hk).trans_le Hkp
 have hhP:pC ε C k<=(k:ℝ)/2:=by
  have hh:=(div_le_iff₀ Hk).mp hHP
  linarith
 have Hr:(d.2.2.1.card:ℝ)<=(k:ℝ)/2:=h.Pa.trans hhP
 have Pk:d.2.2.1.card<=k:=by exact_mod_cast (Hr.trans (by linarith:(k:ℝ)/2<=k))
 have hn:(rm k d:ℝ)=(k:ℝ) - (d.2.2.1.card:ℝ):=Nat.cast_sub Pk
 have HN:(k:ℝ)/2<=(rm k d:ℝ):=by linarith
 have HV:(Fintype.card G:ℝ)/2<=(FR d:ℝ):=by
  have Hw:=FL hC hKP HK h
  nlinarith
 have Hn:(0:ℝ)<rm k d:=(div_pos Hk (by norm_num)).trans_le HN
 have Hv:(0:ℝ)<FR d:=(div_pos hp0 (by norm_num)).trans_le HV
 have hnk:(rm k d:ℝ)<=k:=by exact_mod_cast rl k d
 have hnv:rm k d<=FR d:=by
  have:(rm k d:ℝ)<=FR d:=by nlinarith
  exact_mod_cast this
 have HR:pD k d<=2/(k:ℝ):=by
  have hvk:(k:ℝ)^(2:ℕ)/2<=(FR d:ℝ):=by linarith
  calc
   pD k d<=(k:ℝ)/(FR d:ℝ):=
    div_le_div_of_nonneg_right hnk Hv.le
   _<=(k:ℝ)/((k:ℝ)^(2:ℕ)/2):=
    div_le_div_of_nonneg_left Hk.le (div_pos (sq_pos_of_pos Hk) (by norm_num)) hvk
   _=2/(k:ℝ):=by field_simp [Hk.ne']
 exact ⟨hk,Pk,HN,rl k d,HV,by linarith,fSl d,hnv,
  by exact_mod_cast Hn,by exact_mod_cast Hv,div_pos Hn Hv,HR⟩
theorem eb {ε C:ℝ} (hε:0<ε) (hC:0<=C):
  ∀ᶠ k:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ d:SD G,
   k^2<=Fintype.card G->SC ε C k d->pb k d:=by
 have hp:=(tendsto_order.1 (pZ hε C)).2 (1/2) (by norm_num)
 have hr:=(tendsto_order.1 (rz hε C)).2 (1/2) (by norm_num)
 filter_upwards [hp,hr,eventually_ge_atTop (2:ℕ)] with k HK Hr hk
 intro G _ _ _ d Hk hd
 exact pSB hC hk Hk hd HK.le Hr.le
theorem tH {ε:ℝ}{k:ℕ}(hε:0<=ε)(hk:1<=k):
  0<(k:ℝ)^(-ε)/\(k:ℝ)^(-ε)<=1:=by
 have Hk:(1:ℝ)<=k:=by exact_mod_cast hk
 have HK:(0:ℝ)<k:=zero_lt_one.trans_le Hk
 refine ⟨Real.rpow_pos_of_pos HK _,?_⟩
 have hh:=Real.rpow_le_rpow_of_exponent_le Hk (neg_nonpos.mpr hε)
 simpa only [Real.rpow_zero] using hh
def bU(d:ℕ)(ε:ℝ)(k:ℕ):ℝ:=
 let m:=(d:ℝ)*Ss ε k
 m+m^(3/4:ℝ)
def bu(d:ℕ)(ε C:ℝ)(k:ℕ):ℝ:=
 (bU d ε k/Ss ε k)/(1-rF ε C k)
theorem NO (d:ℕ){ε:ℝ}(hε:0<ε)(hE1:ε<1)
  (C:ℝ):Tendsto (bu d ε C) atTop (𝓝 (d:ℝ)):=by
 have hw:Tendsto (fun k=>(d:ℝ)^(3/4:ℝ)*(Ss ε k)^(-(1/4):ℝ))
   atTop (𝓝 0):=by
  simpa only [Function.comp_def,mul_zero] using
   ((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/4)).comp
    (sSt hE1)).const_mul ((d:ℝ)^(3/4:ℝ))
 have HN:Tendsto (fun k=>bU d ε k/Ss ε k)
   atTop (𝓝 (d:ℝ)):=by
  have hh:=(tendsto_const_nhds (x:=(d:ℝ))).add hw
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hs:=sSp ε (by omega:0<k)
  rw [show (-(1/4):ℝ)=3/4-1 by norm_num,Real.rpow_sub hs,Real.rpow_one]
  simp only [bU,Real.mul_rpow (Nat.cast_nonneg d) hs.le]
  field_simp [hs.ne']
 have Hn:Tendsto (fun k=>1-rF ε C k) atTop (𝓝 (1:ℝ)):=by
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
   (rz hε C)
 have h:Tendsto (fun k=>bu d ε C k) atTop (𝓝 ((d:ℝ)/1)):=
  (HN.div Hn one_ne_zero).congr (fun _=>rfl)
 simpa only [div_one] using h
theorem bsP {G:Type u} [AddCommGroup G] [DecidableEq G]
  [Fintype G] {d k q:ℕ} {ε C:ℝ} {desc:SD G}
  (hC:0<=C) (hk:0<k) (HK:k^2<=Fintype.card G)
  (cAP:SC ε C k desc) (hw:(desc.2.2.2.card:ℝ)<=bU d ε k)
  (hr:rF ε C k<1) (hq:q<=desc.2.2.2.card):
  Sp (FR desc) (rm k desc) q ((k:ℝ)^(-ε))<=
   bu d ε C k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Ht:=Real.rpow_pos_of_pos Hk (-ε)
 have hs:=sSp ε hk
 have Hn:=sub_pos.mpr hr
 have hKP:(k:ℝ)^2<=(Fintype.card G:ℝ):=by exact_mod_cast HK
 have hv:(k:ℝ)^2*(1 - rF ε C k)<=(FR desc:ℝ):=by
  simpa only [mul_comm] using
   (mul_le_mul_of_nonneg_left hKP Hn.le).trans (FL hC hk HK cAP)
 have Hv:=(mul_pos (sq_pos_of_pos Hk) Hn).trans_le hv
 have Hq:(q:ℝ)<=bU d ε k:=
  (show (q:ℝ)<=desc.2.2.2.card by exact_mod_cast hq).trans hw
 have hn:(rm k desc:ℝ)<=k:=by exact_mod_cast rl k desc
 have HN:=mul_le_mul hn Hq (Nat.cast_nonneg _) Hk.le
 unfold Sp bu
 rw [div_div,div_le_div_iff₀ (mul_pos Hv Ht) (mul_pos hs Hn)]
 calc
  _<=((k:ℝ)*bU d ε k)*
    (Ss ε k*(1 - rF ε C k)):=
   mul_le_mul_of_nonneg_right HN (mul_nonneg hs.le Hn.le)
  _=bU d ε k*(((k:ℝ)^2*(1 - rF ε C k))*
    (k:ℝ)^(-ε)):=by unfold Ss;ring
  _<=_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv Ht.le)
   ((Nat.cast_nonneg _).trans Hq)
end GS.DA
end
end

section
noncomputable section
open scoped BigOperators fwdDiff
namespace GS.Scalar
def iV (L d r:ℕ):ℝ:=
 (1 - (r:ℝ))*Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)/
  normalizer L d
theorem nN {L d:ℕ} (hL:Odd L):nC L d L<0:=by
 have hO:0<L:=hL.pos
 have Ho:(0:ℝ)<L:=by exact_mod_cast hO
 rw [NW,hL.neg_one_pow]
 simp only [neg_one_mul]
 exact div_neg_of_neg_of_pos (neg_neg_of_pos Ho) (np hO)
theorem na {a r n:ℕ}(hn:Even n):
   0<=Ring.choose ((a:ℝ) - (r:ℝ)) n:=by
 by_cases hr:r<=a
 · rw [←Nat.cast_sub hr,Ring.choose_natCast]
   positivity
 · have Hr:a<r:=Nat.lt_of_not_ge hr
   have hs:0<r-a:=Nat.sub_pos_of_lt Hr
   have hx:(a:ℝ) - (r:ℝ)=-((r-a:ℕ):ℝ):=by
     rw [Nat.cast_sub (Nat.le_of_lt Hr)]
     ring
   have Hn:Even (n:ℤ):=by
     obtain ⟨m,hm⟩:=hn
     refine ⟨(m:ℤ),?_⟩
     exact_mod_cast hm
   rw [hx,Ring.choose_neg,Int.negOnePow_even _ Hn,one_smul]
   have hu:((r-a:ℕ):ℝ)+(n:ℝ) - 1=((r-a+n-1:ℕ):ℝ):=by
     rw [Nat.cast_sub (show 1<=r-a+n by omega)]
     push_cast
     ring
   rw [hu,Ring.choose_natCast]
   positivity
theorem iz {L d:ℕ}(hL:0<L):iV L d 0=1:=by
 unfold iV
 simp only [Nat.cast_zero,sub_zero,one_mul]
 rw [←Nat.cast_add,Ring.choose_natCast]
 have hs:(L+d).choose (L-1)=(L+d).choose (d+1):=
  Nat.choose_symm_of_eq_add (by omega)
 rw [hs]
 exact div_self (ne_of_gt (np (d:=d) hL))
theorem iv {L d r:ℕ} (hL:Odd L) (hr:1<=r):
  iV L d r<=0:=by
 have Hv:Even (L - 1):=by
  obtain ⟨m,hm⟩:=hL
  refine ⟨m,?_⟩
  omega
 have hc:0<=Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1):=by
  simpa only [Nat.cast_add] using
   (na (a:=L+d) (r:=r) Hv)
 have Hr:(1:ℝ)<=r:=by exact_mod_cast hr
 unfold iV
 exact div_nonpos_of_nonpos_of_nonneg
  (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Hr) hc)
  (le_of_lt (np (d:=d) hL.pos))
theorem fw (a:ℝ) (n:ℕ):
  Δ_[(1:ℕ)] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) (n+1))=
   (-1:ℝ) • (fun r:ℕ=>Ring.choose (a - 1 - (r:ℝ)) n):=by
 funext r
 simp only [fwdDiff,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
 have hx:a - ((r:ℝ)+1)=a - 1 - (r:ℝ):=by ring
 have hy:a - 1 - (r:ℝ)+1=a - (r:ℝ):=by ring
 rw [hx]
 have hp:=Ring.choose_succ_succ (a - 1 - (r:ℝ)) n
 rw [hy] at hp
 linarith
theorem fI (a:ℝ) (j n:ℕ):
  (fwdDiff (1:ℕ))^[j] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) (j+n))=
   (-1:ℝ)^j • (fun r:ℕ=>Ring.choose (a - (j:ℝ) - (r:ℝ)) n):=by
 induction j generalizing a with
 | zero=>simp
 | succ j ih=>
   have Hn:(j+1)+n=(j+n)+1:=by omega
   rw [Hn,Function.iterate_succ_apply,fw,
    fwdDiff_iter_const_smul,ih]
   funext r
   simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_succ,pow_succ]
   have Hr:a - 1 - (j:ℝ) - (r:ℝ)=
     a - ((j:ℝ)+1) - (r:ℝ):=by ring
   rw [Hr]
   ring
theorem fW (a:ℝ) {n j:ℕ} (hj:n<j):
  (fwdDiff (1:ℕ))^[j] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) n)=0:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_lt hj
 have hn:(fwdDiff (1:ℕ))^[n] (fun r:ℕ=>Ring.choose (a - (r:ℝ)) n)=
   fun _=>(-1:ℝ)^n:=by
  funext r
  simpa only [Nat.add_zero,Ring.choose_zero_right,Pi.smul_apply,smul_eq_mul,
   mul_one] using congrFun (fI a n 0) r
 rw [show n+k+1=(k+1)+n by omega,Function.iterate_add_apply,hn,
  Function.iterate_succ_apply,fwdDiff_const]
 funext r
 simp [fwdDiff_iter_eq_sum_shift]
theorem FZ {L:ℕ} (hL:0<L) (d j:ℕ):
   (fwdDiff (1:ℕ))^[j]
       (fun r:ℕ=>Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)) 0=
     (-1:ℝ)^j*((L+d - j).choose (d+1):ℝ):=by
 by_cases hj:j<L
 · have hi:j+(L - 1 - j)=L - 1:=by omega
   have hh:=congrFun
     (fI ((L:ℝ)+(d:ℝ)) j (L - 1 - j)) 0
   simp only [hi,Nat.cast_zero,sub_zero,Pi.smul_apply,smul_eq_mul] at hh
   rw [hh]
   have Hj:j<=L+d:=by omega
   rw [← Nat.cast_add,← Nat.cast_sub Hj,Ring.choose_natCast]
   congr 2
   exact Nat.choose_symm_of_eq_add (by omega)
 · have hz:=fW
     ((L:ℝ)+(d:ℝ)) (n:=L - 1) (j:=j) (by omega)
   rw [hz,Pi.zero_apply,Nat.choose_eq_zero_of_lt (show L+d - j<d+1 by omega),
     Nat.cast_zero,mul_zero]
theorem Fn (f:ℕ->ℝ)(j r:ℕ):
  (fwdDiff (1:ℕ))^[j+1] f r=
   (fwdDiff (1:ℕ))^[j] f (r+1) - (fwdDiff (1:ℕ))^[j] f r:=by
 rw [Function.iterate_succ_apply']
 rfl
theorem FW (f:ℕ->ℝ) (j r:ℕ):
  (fwdDiff (1:ℕ))^[j+1] (fun s:ℕ=>(1 - (s:ℝ))*f s) r=
   (-(r:ℝ) - (j:ℝ))*(fwdDiff (1:ℕ))^[j+1] f r -
    ((j:ℝ)+1)*(fwdDiff (1:ℕ))^[j] f r:=by
 induction j generalizing r with
 | zero=>
   rw [Fn,Fn]
   simp only [Function.iterate_zero_apply,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero]
   ring
 | succ j ih=>
   rw [Fn,ih,ih,Fn f (j+1) r]
   simp only [Fn f j (r+1),Fn f j r]
   push_cast
   ring
theorem Fw {L:ℕ} (hL:0<L) (d j:ℕ):
   (fwdDiff (1:ℕ))^[j] (iV L d) 0=nC L d j:=by
 cases j with
 | zero=>simp [iz hL,Nz hL]
 | succ j=>
     have hf:iV L d=(normalizer L d)⁻¹ •
         (fun r:ℕ=>(1 - (r:ℝ))*
           Ring.choose ((L:ℝ)+(d:ℝ) - (r:ℝ)) (L - 1)):=by
       funext r
       simp only [iV,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
       ring
     rw [hf,fwdDiff_iter_const_smul]
     simp only [Pi.smul_apply,smul_eq_mul]
     rw [FW,FZ hL,
       FZ hL]
     by_cases hj:j+1<=L
     · have HB:L+d - j=L+d - (j+1)+1:=by omega
       rw [nC,if_pos hj,cW,HB,Nat.choose_succ_succ]
       simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,neg_zero,
         zero_sub,pow_succ,div_eq_mul_inv]
       ring
     · have hh1:(L+d - (j+1)).choose (d+1)=0:=
         Nat.choose_eq_zero_of_lt (by omega)
       have Hh0:(L+d - j).choose (d+1)=0:=
         Nat.choose_eq_zero_of_lt (by omega)
       simp [nC,hj,hh1,Hh0]
theorem IS {L:ℕ} (hL:0<L) (d r:ℕ):
   iV L d r=
     ∑ j∈Finset.range (L+1),nC L d j*(r.choose j:ℝ):=by
 have h:=shift_eq_sum_fwdDiff_iter (1:ℕ) (iV L d) r 0
 simp only [nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] at h
 rw [h]
 simp_rw [Fw hL,mul_comm (r.choose _:ℝ)]
 rcases le_total r L with hr | Lr
 · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
   intro j _ hj
   exact mul_eq_zero_of_right _ (by simp [Nat.choose_eq_zero_of_lt (show r<j by
     simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj)])
 · symm
   apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Lr))
   intro j _ hj
   simp [NZ (show L<j by
     simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj)]
theorem BW (d r:ℕ):
  ∑ j∈Finset.range (bD d+1),
    nC (bD d) (d+1) j*(r.choose j:ℝ)<=
   if r=0 then 1 else 0:=by
 have ho:Odd (bD d):=⟨(d+1)^2,rfl⟩
 rw [← IS ho.pos]
 split_ifs with hr
 · simp [hr,iz ho.pos]
 · exact iv ho (by omega)
end GS.Scalar
end
end

