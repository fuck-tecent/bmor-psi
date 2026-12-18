import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part005

section
section
open GS
section
namespace GS.Hg
open scoped BigOperators Pointwise
open Filter Topology
open CM ME
universe u
noncomputable section
section Ic
variable{G:Type u}[AddCommGroup G][DecidableEq G]
def Hi (B T D:Finset G)(Rx:ℝ):Finset G:=by
 classical
 exact B.filter (fun u=>Rx<(oO D T u:ℝ))
theorem mI{B T D:Finset G}{Rx:ℝ}{u:G}:
  u∈Hi B T D Rx↔
   u∈B/\Rx<(oO D T u:ℝ):=by
 classical
 simp[Hi]
theorem HS(B T D:Finset G)(Rx:ℝ):
  Hi B T D Rx⊆B:=by
 intro u hu
 exact(mI.mp hu).1
theorem oI
  {B T D:Finset G}{Rx:ℝ}{u:G}
  (hu:u∈B \ Hi B T D Rx):
  (oO D T u:ℝ)<=Rx:=by
 rcases Finset.mem_sdiff.mp hu with ⟨Hu,HU⟩
 exact not_lt.mp (fun h=>HU (mI.mpr ⟨Hu,h⟩))
theorem HM {B T D:Finset G}{K:ℕ}{Rx:ℝ}
  (hca:∀ t∈T,rC B D t<=K):
  ((Hi B T D Rx).card:ℝ)*Rx<=
   (K:ℝ)*(T.card:ℝ):=by
 classical
 have hsum:(∑u∈B,oO D T u)<=K*T.card:=by
  simpa only [oO,RG.oS,Nat.mul_comm] using
   RG.SU hca
 calc
  ((Hi B T D Rx).card:ℝ)*Rx=
    ∑_u∈Hi B T D Rx,Rx:=by simp
  _<=∑u∈Hi B T D Rx,(oO D T u:ℝ):=by
   apply Finset.sum_le_sum
   intro u hu
   exact (mI.mp hu).2.le
  _<=∑u∈B,(oO D T u:ℝ):=by
   apply Finset.sum_le_sum_of_subset_of_nonneg (HS B T D Rx)
   intro u hu hnot
   positivity
  _<=(K:ℝ)*(T.card:ℝ):=by exact_mod_cast hsum
theorem Hb [Inhabited RB]{B T D:Finset G}{k:ℕ}{Rx:ℝ}
  (hca:∀ t:G,rC B D t<=5)
  (hT:T.card<=tF*k)(hR:0<Rx):
  ((Hi B T D Rx).card:ℝ)<=(5*(tF:ℝ))*(k:ℝ)/Rx:=by
 apply (le_div_iff₀ hR).2
 have hT':(T.card:ℝ)<=(tF:ℝ)*(k:ℝ):=by exact_mod_cast hT
 calc
  ((Hi B T D Rx).card:ℝ)*Rx<=5*(T.card:ℝ):=
   HM (fun t Ht=>hca t)
  _<=(5*(tF:ℝ))*(k:ℝ):=by linarith
end Ic
section Finite
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
theorem Hh [Inhabited RB] {A T:Finset G} {k J:ℕ}
  (hk:0<k) (Ak:A.card=k) (hT:T.card<=tF*k)
  (hco:NB A J)
  (hCO:((tF:ℝ)^2)*((J:ℝ)+1)<=(k:ℝ)^(1/8:ℝ)):
  (Hc A T ((k:ℝ)^(3/4:ℝ))).card<=Pr.H k:=by
 have Hk:(0:ℝ)<k:=by exact_mod_cast hk
 have Ht:(T.card:ℝ)<=(tF:ℝ)*(k:ℝ):=by exact_mod_cast hT
 have Hr:=HG T hco
  (Real.rpow_nonneg (Nat.cast_nonneg k) (3/4:ℝ))
 rw [Ak] at Hr
 have Hq:(k:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2<=
   ((tF:ℝ)^2)*((J:ℝ)+1)*(k:ℝ)^2:=by
  calc
   (k:ℝ)*(T.card:ℝ)+(J:ℝ)*(T.card:ℝ)^2<=
     (k:ℝ)*((tF:ℝ)*(k:ℝ))+(J:ℝ)*((tF:ℝ)*(k:ℝ))^2:=by
    gcongr
   _<=((tF:ℝ)^2)*((J:ℝ)+1)*(k:ℝ)^2:=by
    have hd:(1:ℝ)<=tF:=by exact_mod_cast tp
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ))
     (mul_nonneg (Nat.cast_nonneg tF) (sub_nonneg.mpr hd))]
 have hpow:(k:ℝ)^(1/8:ℝ)*(k:ℝ)^2=
   (k:ℝ)^(5/8:ℝ)*((k:ℝ)^(3/4:ℝ))^2:=by
  rw [← Real.rpow_mul_natCast Hk.le,← Real.rpow_two (k:ℝ),
   ← Real.rpow_add Hk,← Real.rpow_add Hk]
  norm_num
 apply Nat.le_floor
 apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (Real.rpow_pos_of_pos Hk _))).mp
 exact Hr.trans (Hq.trans ((mul_le_mul_of_nonneg_right hCO (sq_nonneg _)).trans_eq hpow))
omit [Fintype G] in
theorem cwh [Inhabited RB] {A T D:Finset G} {b k:ℕ} {Rx:ℝ}
   (Hn:Ml A D 6 b) (hT:T.card<=tF*k) (hR:0<Rx):
   ∃ E F:Finset G,E⊆A/\E.card<=b/\
     (∀ t,rC (A \ E) D t<=5)/\
     ((E∪F).card:ℝ)<=b+(5*(tF:ℝ))*k/Rx/\
     ∀ u∈A \ (E∪F),(oO D T u:ℝ)<=Rx:=by
 obtain ⟨E,hEA,hb,hca⟩:=mX Hn
 let F:=Hi (A \ E) T D Rx
 refine ⟨E,F,hEA,hb,hca,?_,?_⟩
 · exact (show ((E∪F).card:ℝ)<=(E.card:ℝ)+F.card by exact_mod_cast Finset.card_union_le E F).trans
     (add_le_add (Nat.cast_le.mpr hb) (Hb hca hT hR))
 · intro u hu
   apply oI (B:=A \ E)
   change u∈(A \ E) \ F
   simpa only [Finset.mem_sdiff,Finset.mem_union,not_or,and_assoc] using hu
end Finite
theorem eh [Inhabited RB]:∀ᶠ p:ℕ in atTop,
  0<Nat.sqrt p/\
  ((tF:ℝ)^2)*((Pr.J p:ℝ)+1)<=(Nat.sqrt p:ℝ)^(1/8:ℝ):=by
 have hli:Tendsto (fun p:ℕ=>
   ((tF:ℝ)^2)*(((Pr.J p:ℝ)+1)*
    (Nat.sqrt p:ℝ)^(-(1/8:ℝ)))) atTop (𝓝 0):=by
  simpa only [mul_zero] using
   (Asymptotics.JZ
    (a:=-(1/8:ℝ)) (by norm_num)).const_mul (((tF:ℝ)^2):ℝ)
 have hsm:∀ᶠ p:ℕ in atTop,
   ((tF:ℝ)^2)*(((Pr.J p:ℝ)+1)*
    (Nat.sqrt p:ℝ)^(-(1/8:ℝ)))<1:=
  (tendsto_order.1 hli).2 1 (by norm_num)
 filter_upwards [hsm,Asymptotics.nT.eventually_ge_atTop 1]
  with p hp hk
 have HK:0<Nat.sqrt p:=lt_of_lt_of_le Nat.zero_lt_one hk
 have Hk:(0:ℝ)<Nat.sqrt p:=by exact_mod_cast HK
 refine ⟨HK,?_⟩
 have hpow:0<(Nat.sqrt p:ℝ)^(1/8:ℝ):=Real.rpow_pos_of_pos Hk _
 rw [Real.rpow_neg Hk.le] at hp
 have hdiv:((tF:ℝ)^2)*((Pr.J p:ℝ)+1)/
   (Nat.sqrt p:ℝ)^(1/8:ℝ)<1:=by
  simpa only [div_eq_mul_inv,mul_assoc] using hp
 exact ((div_lt_one hpow).mp hdiv).le
end
end GS.Hg
end
section
namespace GS.DA
open Filter Topology Pr GS.Asymptotics DP
open scoped Pointwise
noncomputable section
universe u
theorem EU {ε C:ℝ}(hε:0<ε)(hC:0<=C):
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u)[AddCommGroup G][DecidableEq G][Fintype G],
   ∀ d:Finset G × Finset G × Finset G × Finset G,
   Fintype.card G=p->SC ε C (Nat.sqrt p) d->pb (Nat.sqrt p) d:=by
 filter_upwards [nT.eventually (eb hε hC)]
  with p hp
 intro G _ _ _ d Hr hd
 exact hp G d (Hr ▸ Nat.sqrt_le' p) hd
end
end GS.DA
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
def Rs [Inhabited RB](k:ℕ):ℝ:=
 (tF:ℝ)*(k:ℝ)*((M1 k-1).choose (el-1):ℝ)
def mO[Inhabited RB](k:ℕ):ℕ:=⌊(k:ℝ)^et⌋₊
def oC(k:ℕ):ℕ:=⌊(k:ℝ)^(3/4:ℝ)⌋₊
theorem Ch {m d i j:ℕ}(hij:i<=j)(Hj:j<=d)(hdm:d<=m):
  (m-j).choose (d-j)<=(m-i).choose (d-i):=by
 rw [←Nat.choose_symm (Nat.sub_le_sub_right hdm j),
  ←Nat.choose_symm (Nat.sub_le_sub_right hdm i)]
 have h:m-j-(d-j)=m-i-(d-i):=by omega
 rw [h]
 exact Nat.choose_le_choose _ (by omega)
theorem EC:∀ᶠ p:ℕ in atTop,
  (J p:ℝ)<=(Nat.sqrt p:ℝ)^(3/4:ℝ):=by
 filter_upwards [(Jz (a:=-(3/4)) (by norm_num)).eventually_lt_const
  (by norm_num:(0:ℝ)<1),nT.eventually_ge_atTop 1] with p hp hk
 have Hk:(0:ℝ)<Nat.sqrt p:=by exact_mod_cast hk
 rw [Real.rpow_neg Hk.le,← div_eq_mul_inv] at hp
 exact ((div_lt_one (Real.rpow_pos_of_pos Hk _)).mp hp).le
theorem PF [Inhabited RB]{j:ℕ}(hj:j<=el):
  E1*(j:ℝ)+et*(j:ℝ)<1/4:=by
 have he:(el:ℝ)*E1<1/1024:=by rw [ca];exact pG.rrs
 have hel:(0:ℝ)<el:=by exact_mod_cast ep
 have het:(el:ℝ)*et=1/8:=by unfold et;field_simp
 have Hj:(j:ℝ)<=el:=by exact_mod_cast hj
 nlinarith [mul_le_mul_of_nonneg_right Hj (add_nonneg Ep.le eP.le)]
theorem Je {f:ℕ->ℝ}{c a:ℝ}
  (hf:Asymptotics.IsEquivalent atTop f (fun k=>c*(k:ℝ)^a))
  (ha:a<0):
  Tendsto (fun p:ℕ=>(J p:ℝ)*f (Nat.sqrt p)) atTop (𝓝 0):=by
 have he:Asymptotics.IsEquivalent atTop
   (fun p:ℕ=>(J p:ℝ)*f (Nat.sqrt p))
   (fun p:ℕ=>(J p:ℝ)*(c*(Nat.sqrt p:ℝ)^a)):=
  Asymptotics.IsEquivalent.refl.mul (hf.comp_tendsto nT)
 apply he.symm.tendsto_nhds
 simpa only [mul_assoc,mul_comm,mul_left_comm,mul_zero] using
  (Jz ha).const_mul c
theorem ip [Inhabited RB]{k:ℕ}(_hk:0<k)(j:ℕ):
  (th k^j)⁻¹=(k:ℝ)^(E1*(j:ℝ)):=by
 unfold th
 rw [←Real.rpow_mul_natCast (Nat.cast_nonneg k),←Real.rpow_neg (Nat.cast_nonneg k)]
 congr 1
 ring
theorem cpr [Inhabited RB] (j:ℕ) (hj:1<=j) (Hj:j<=el):
   Tendsto (fun p:ℕ=>
     RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
       el 0 (th (Nat.sqrt p)) j/sS (Nat.sqrt p)) atTop (𝓝 0):=by
 let a:=E1*(j:ℝ)+1
 have h:a - (2-delta)<0:=by
   dsimp [a]
   have hδ:2*delta<3/8:=pG.rH
   linarith [PF Hj,mul_nonneg eP.le (Nat.cast_nonneg j:(0:ℝ)<=j)]
 have upper:Tendsto (fun k:ℕ=>(k:ℝ)^a/(nS k:ℝ)) atTop (𝓝 0):=by
   apply (Asymptotics.IsEquivalent.refl.div eQ).symm.tendsto_nhds
   have hz:Tendsto (fun k:ℕ=>(k:ℝ)^(a - (2-delta))*2) atTop (𝓝 0):=by
     simpa only [zero_mul] using (nZ h).mul_const 2
   apply hz.congr'
   filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
   have hpo:(0:ℝ)<k:=by exact_mod_cast hk
   dsimp
   rw [Real.rpow_sub hpo]
   ring
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
   (upper.comp nT)
 · exact Eventually.of_forall fun p=>div_nonneg
     (RS.cD _ _ _ _ _ _ (by unfold th;positivity))
     (RT.sn _)
 · filter_upwards [EC,nT.eventually ee,
     nT.eventually_ge_atTop 1] with p hJ hm hk
   let k:=Nat.sqrt p
   have Hk:(1:ℝ)<=k:=by exact_mod_cast hk
   have HK:(0:ℝ)<k:=lt_of_lt_of_le zero_lt_one Hk
   have Jk:(J p:ℝ)<=k:=hJ.trans (Real.rpow_le_self_of_one_le Hk (by norm_num))
   have Hx:(((if j=1 then k else J p):ℕ):ℝ)<=k:=by split_ifs<;>first | exact le_rfl | exact Jk
   have HB:((M1 k - j).choose (el-j):ℝ)<=(M1 k).choose el:=by
     exact_mod_cast (by simpa using Ch (i:=0) (Nat.zero_le j) Hj hm:
       (M1 k - j).choose (el-j)<=(M1 k).choose el)
   have hc:(0:ℝ)<(M1 k).choose el:=by exact_mod_cast Nat.choose_pos hm
   change RS.cB k _ _ _ _ _ _/_<=(k:ℝ)^a/_
   rw [RS.cB,if_neg (by omega:j≠0),if_pos Hj,
     ip (by omega:0<k),Nat.cast_mul]
   unfold sS
   calc
     _<=((k:ℝ)^(E1*j)*(k*((M1 k).choose el:ℝ)))/
         ((nS k:ℝ)*((M1 k).choose el:ℝ)):=by gcongr
     _=_:=by dsimp [a];rw [← mul_assoc,mul_div_mul_right _ _ hc.ne',Real.rpow_add HK,Real.rpow_one]
def Cc [Inhabited RB] (p:ℕ):ℝ:=
 ∑ j∈Finset.range el,((el*2).choose (j+1):ℝ)*
  RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
   el 0 (th (Nat.sqrt p)) (j+1)
theorem TE [Inhabited RB]:
  Tendsto (fun p:ℕ=>Cc p/sS (Nat.sqrt p)) atTop (𝓝 0):=by
 have hsum:Tendsto (fun p:ℕ=>∑ j∈Finset.range el,
   ((el*2).choose (j+1):ℝ)*
    (RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p))
     el 0 (th (Nat.sqrt p)) (j+1)/sS (Nat.sqrt p))) atTop
   (𝓝 (∑ _j∈Finset.range el,(0:ℝ))):=by
  apply tendsto_finsetSum
  intro j hj
  have Hj:j+1<=el:=by have:=Finset.mem_range.mp hj;omega
  simpa only [mul_zero] using
   (cpr (j+1) (by omega) Hj).const_mul
    (((el*2).choose (j+1):ℝ))
 simpa only [Cc,Finset.sum_div,mul_div_assoc,Finset.sum_const_zero] using hsum
theorem tz [Inhabited RB]:
  Tendsto (fun k=>th k*R k) atTop (𝓝 0):=by
 apply (nZ (neg_lt_zero.mpr Dp)).congr'
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 dsimp [th,R]
 rw [←Real.rpow_add Hk]
 congr 1
 unfold E1
 ring
theorem Mq {f g:ℕ->ℝ}{a b c d:ℝ}
  (hf:Asymptotics.IsEquivalent atTop f (fun k:ℕ=>c*(k:ℝ)^a))
  (hg:Asymptotics.IsEquivalent atTop g (fun k:ℕ=>d*(k:ℝ)^b)):
  Asymptotics.IsEquivalent atTop (fun k:ℕ=>f k*g k)
   (fun k:ℕ=>(c*d)*(k:ℝ)^(a+b)):=by
 apply (hf.mul hg).congr_right
 filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
 have Hk:(0:ℝ)<k:=by exact_mod_cast Nat.zero_lt_one.trans_le hk
 change (c*(k:ℝ)^a)*(d*(k:ℝ)^b)=_
 rw [Real.rpow_add Hk]
 ring
theorem mOt [Inhabited RB] : Tendsto mO atTop atTop :=
  nf.comp (nt eP)

def mm [Inhabited RB] (k j : ℕ) : ℝ := ((el * mO k).choose j : ℝ)

theorem mCl [Inhabited RB] (k j : ℕ) :
    mm k j <= (el : ℝ)^j * (k : ℝ)^(et * (j:ℝ)) := by
  have hf : (mO k : ℝ) <= (k : ℝ)^et := Nat.floor_le (by positivity)
  calc
    _ <= ((el : ℝ) * (mO k : ℝ))^j := by
      unfold mm
      exact_mod_cast Nat.choose_le_pow (el * mO k) j
    _ <= ((el : ℝ) * (k : ℝ)^et)^j := by gcongr
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast (Nat.cast_nonneg k)]

theorem rcl {r Q J M d j : ℕ} (hj : 1 <= j) (Hj : j <= d) (hM : d <= M) :
    rb.Rb r Q J M d j <=
      (j + max Q J) * (M-1).choose (d-1) := by
  simp only [rb.Rb, if_neg (by omega : j ≠ 0), if_pos Hj, add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (Ch hj Hj hM))
  split_ifs with Ht Hr
  · exact Nat.mul_le_mul (le_max_left _ _) (Ch (by omega) (by omega) hM)
  · exact Nat.mul_le_mul (le_max_right _ _) (Ch (by omega) (by omega) hM)
  · exact Nat.zero_le _

theorem rpr [Inhabited RB] (j : ℕ) (hj : 1 <= j) (Hj : j <= el) :
    Tendsto (fun p : ℕ => mm (Nat.sqrt p) j *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) j / Rs (Nat.sqrt p)) atTop (𝓝 0) := by
  let e := et * (j:ℝ) + E1 * (j:ℝ) + 3/4 - 1
  let C := (el:ℝ)^j * ((j:ℝ)+1) / tF
  have he : e < 0 := by dsimp [e]; linarith [PF Hj]
  have hu : Tendsto (fun k:ℕ => C * (k:ℝ)^e) atTop (𝓝 0) := by
    simpa only [mul_zero] using (nZ he).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hu.comp nT)
  · exact Eventually.of_forall fun p => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (RS.rn _ _ _ _ _ _ (by unfold th; positivity)))
      (by unfold Rs; positivity)
  · filter_upwards [EC, nT.eventually ee,
      nT.eventually_ge_atTop 1] with p hJ hm hk
    let k := Nat.sqrt p
    have HK : (1:ℝ) <= k := by exact_mod_cast hk
    have Hk : (0:ℝ) < k := lt_of_lt_of_le zero_lt_one HK
    let b : ℝ := (k:ℝ)^(3/4:ℝ)
    have hb : 1 <= b := Real.one_le_rpow HK (by norm_num)
    have Hx : ((max (oC k) (J p) : ℕ) : ℝ) <= b := by
      rw [Nat.cast_max]
      exact max_le (Nat.floor_le (by positivity)) hJ
    have hco : ((j + max (oC k) (J p) : ℕ) : ℝ) <= ((j:ℝ)+1)*b := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) <= j) (sub_nonneg.mpr hb)]
    let n : ℝ := ((M1 k - 1).choose (el-1) : ℝ)
    have hn : 0 < n := by dsimp [n]; exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hm 1)
    have Hn : (rb.Rb (tF*k) (oC k)
        (J p) (M1 k) el j : ℝ) <= ((j:ℝ)+1)*b*n := by
      exact (show _ <= (((j + max (oC k) (J p) : ℕ) : ℝ)*n) by
        dsimp only [n]
        exact_mod_cast rcl (r := tF*k) (Q := oC k) (J := J p) hj Hj hm).trans
          (mul_le_mul_of_nonneg_right hco hn.le)
    change mm k j * _ / Rs k <= C * (k:ℝ)^e
    rw [rb.rB, ip (by omega : 0 < k)]
    calc
      _ <= ((el:ℝ)^j*(k:ℝ)^(et*j)) * ((k:ℝ)^(E1*j) * (((j:ℝ)+1)*b*n)) /
          ((tF:ℝ)*k*n) := by
        unfold Rs
        gcongr
        exact mCl k j
      _ = _ := by
        dsimp [C, e, b]
        rw [Real.rpow_sub Hk, Real.rpow_add Hk, Real.rpow_add Hk, Real.rpow_one]
        field_simp [fp.ne', Hk.ne', hn.ne']

def rd [Inhabited RB] (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range el, mm (Nat.sqrt p) (j + 1) *
    rb.rB (tF * Nat.sqrt p)
      (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
      (th (Nat.sqrt p)) (j + 1)

theorem RZ [Inhabited RB] :
    Tendsto (fun p : ℕ => rd p / Rs (Nat.sqrt p)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun p : ℕ => ∑ j ∈ Finset.range el,
      mm (Nat.sqrt p) (j + 1) *
        rb.rB (tF * Nat.sqrt p)
          (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
          (th (Nat.sqrt p)) (j + 1) / Rs (Nat.sqrt p)) atTop
      (𝓝 (∑ _j ∈ Finset.range el, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    exact rpr (j + 1) (by omega)
      (by have := Finset.mem_range.mp hj; omega)
  simpa only [rd, Finset.sum_div, Finset.sum_const_zero] using hsum

theorem erS [Inhabited RB] : ∀ᶠ k in atTop, 0 < Rs k := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), ee] with k hk hM
  unfold Rs
  exact mul_pos (mul_pos fp (by exact_mod_cast Nat.zero_lt_one.trans_le hk))
    (by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hM 1))

theorem eM [Inhabited RB] : ∀ᶠ k in atTop,
    2 * M1 k * (M1 k - 2).choose (el - 2) <= (M1 k).choose el := by
  filter_upwards [MT.eventually_ge_atTop (2*el^2+2), ee] with k hk hm
  have h : 2*(el:ℝ)^2+2 <= M1 k := by exact_mod_cast hk
  have hpo : 0 < 2*((M1 k:ℝ)-1) := by nlinarith [sq_nonneg (el:ℝ)]
  have hc : (0:ℝ) < (M1 k).choose el := by exact_mod_cast Nat.choose_pos hm
  have bound := mH eL hm
  have Hr : (el:ℝ)*(el-1:ℝ) / (2*((M1 k:ℝ)-1)) <= 1/4 := by
    apply (div_le_iff₀ hpo).2
    nlinarith [Nat.cast_nonneg el (α := ℝ)]
  have hsm := (div_le_iff₀ hc).1 (bound.le.trans Hr)
  exact_mod_cast (show 2*(M1 k:ℝ)*((M1 k-2).choose (el-2):ℝ) <= ((M1 k).choose el:ℝ) by linarith)

theorem kz [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (3 / 4 : ℝ) ^ mO k) atTop (𝓝 0) := by
  let c : ℝ := -Real.log (3 / 4 : ℝ)
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hu : Tendsto (fun k : ℕ => Real.exp (-(c / 4) * (k : ℝ) ^ et))
      atTop (𝓝 0) := ez (nt eP)
        (div_pos hc (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      (nt eP).eventually_ge_atTop 2,
      (lz eP).eventually_lt_const
        (div_pos hc (by norm_num : (0 : ℝ) < 4))] with k hk hpow hLO
    have Hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
    have Hw : 0 < (k : ℝ) ^ et := Real.rpow_pos_of_pos Hk _
    have Hlo : Real.log (k : ℝ) <= c / 4 * (k : ℝ) ^ et :=
      ((div_lt_iff₀ Hw).1 hLO).le
    have hz : (k : ℝ) ^ et / 2 <= (mO k : ℝ) := Hf hpow
    have Hx : Real.log (k : ℝ) + (mO k : ℝ) * Real.log (3 / 4 : ℝ) <=
        -(c / 4) * (k : ℝ) ^ et := by
      have Hr := mul_le_mul_of_nonneg_left hz hc.le
      dsimp [c] at Hr Hlo ⊢
      linarith
    calc
      (k : ℝ) * (3 / 4 : ℝ) ^ mO k =
          Real.exp (Real.log (k : ℝ) + (mO k : ℝ) * Real.log (3 / 4 : ℝ)) := by
        rw [Real.exp_add, Real.exp_log Hk, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4)]
      _ <= _ := Real.exp_le_exp.mpr Hx

theorem nE [Inhabited RB] :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (2 - delta)) := by
  simpa only [one_mul] using Nq

theorem Hm :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (H k : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (5 / 8 : ℝ)) := by
  simpa only [one_mul] using He

theorem m1 [Inhabited RB] :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ alpha) := by
  apply Me.congr_right
  exact Eventually.of_forall fun _ => by ring

theorem N1 [Inhabited RB] :
    Asymptotics.IsEquivalent atTop (fun k : ℕ => (N k : ℝ) * (M1 k : ℝ))
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ) ^ (2 - delta + alpha)) := by
  simpa only [one_mul] using Mq nE m1

theorem oe :
    Asymptotics.IsEquivalent atTop (fun _ : ℕ => (1 : ℝ))
      (fun k : ℕ => 1 * (k : ℝ) ^ (0 : ℝ)) := by
  simp only [Real.rpow_zero, one_mul]
  exact Asymptotics.IsEquivalent.refl

theorem rbu [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) / (N k : ℝ)) atTop (𝓝 0) := by
  have he := rE oe nE 1
  have hn : (1 : ℝ) + 0 - (2 - delta) < 0 := by
    linarith [Rn]
  simpa only [Real.rpow_one, mul_one] using te he hn

theorem rJ [Inhabited RB] :
    Tendsto (fun p : ℕ => (J p : ℝ) *
      ((Nat.sqrt p : ℝ) * (H (Nat.sqrt p) : ℝ) / (N (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  have he := rE Hm nE 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta) < 0 := by
    linarith [Rn]
  simpa only [Real.rpow_one] using Je he hn

theorem rdH [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (H k : ℝ) / ((N k : ℝ) * (M1 k : ℝ)))
      atTop (𝓝 0) := by
  have he := rE Hm N1 1
  have hn : (1 : ℝ) + 5 / 8 - (2 - delta + alpha) < 0 := by
    linarith [rcp]
  simpa only [Real.rpow_one] using te he hn

theorem rdR [Inhabited RB] :
    Tendsto (fun k : ℕ => (k : ℝ) * (k : ℝ) / R k /
      ((N k : ℝ) * (M1 k : ℝ))) atTop (𝓝 0) := by
  have he := rE oe N1 (2 - delta)
  have hn : (2 - delta) + 0 - (2 - delta + alpha) < 0 := by linarith [aP]
  apply (te he hn).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have Hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_one.trans_le hk
  rw [Real.rpow_sub Hk, Real.rpow_two]
  unfold R
  ring

def rL [Inhabited RB] (p : ℕ) : ℝ :=
  let k := Nat.sqrt p
  (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) * (M1 k : ℝ) +
    (tF : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k)

theorem rLr [Inhabited RB] :
    Tendsto (fun p : ℕ => rL p /
      ((N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))) atTop (𝓝 0) := by
  let d : ℝ := tF
  have h₁ := (rbu.comp nT).const_mul (5*d)
  have h₂ := rJ.const_mul (5*d)
  have h₃ := (rdH.comp nT).const_mul (30*d)
  have H4 := (rdR.comp nT).const_mul (5*d^2)
  have h := ((h₁.add h₂).add h₃).add H4
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [(Na.comp nT).eventually_ge_atTop 1,
    (MT.comp nT).eventually_ge_atTop 1] with p hN hM
  have hn : (N (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hm : (M1 (Nat.sqrt p):ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  dsimp [rL,d]
  field_simp [hn,hm]
  ring

theorem ew [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    let k := Nat.sqrt p
    ((nS k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) * (M1 k : ℝ) +
      (tF : ℝ) * (k : ℝ) * (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k) <=
        (N k : ℝ) * (M1 k : ℝ) := by
  filter_upwards [rLr.eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2),
    (Na.comp nT).eventually_ge_atTop 1,
    (MT.comp nT).eventually_ge_atTop 1]
    with p hsm hN hM
  have Hn : (0 : ℝ) < N (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hN
  have hM0 : (0 : ℝ) < M1 (Nat.sqrt p) := by exact_mod_cast Nat.zero_lt_one.trans_le hM
  have hLO := (div_lt_iff₀ (mul_pos Hn hM0)).1 hsm
  have hn : 2 * nS (Nat.sqrt p) <= N (Nat.sqrt p) := by unfold nS; omega
  have HN : 2 * (nS (Nat.sqrt p) : ℝ) <= (N (Nat.sqrt p) : ℝ) := by exact_mod_cast hn
  have Hr := mul_le_mul_of_nonneg_right HN hM0.le
  dsimp only [rL] at hLO
  dsimp only
  nlinarith

theorem CQ [Inhabited RB] (p v : ℕ) :
    (∑ j ∈ Finset.range (el+1), ((el*2).choose j : ℝ) *
      RS.cB (Nat.sqrt p) (J p) (M1 (Nat.sqrt p)) el v
        (th (Nat.sqrt p)) j) = (v:ℝ) + Cc p := by
  rw [Finset.sum_range_succ', add_comm (v:ℝ)]
  simp only [Cc, RS.cB, Nat.choose_zero_right,
    Nat.cast_one, one_mul, if_true, Nat.add_one_ne_zero, if_false]

theorem nO [Inhabited RB] (p : ℕ) : 0 <= Cc p := by
  unfold Cc
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (RS.cD _ _ _ _ _ _
      (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-E1)))

theorem Rq [Inhabited RB] (p : ℕ) :
    (∑ j ∈ Finset.range (el + 1), mm (Nat.sqrt p) j *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) j) = Rs (Nat.sqrt p) + rd p := by
  rw [Finset.sum_range_succ']
  have hz : mm (Nat.sqrt p) 0 *
      rb.rB (tF * Nat.sqrt p)
        (oC (Nat.sqrt p)) (J p) (M1 (Nat.sqrt p)) el
        (th (Nat.sqrt p)) 0 = Rs (Nat.sqrt p) := by
    simp [mm, rb.rB,
      rb.Rb, Rs, Nat.cast_mul]
  change rd p + _ = _
  rw [hz, add_comm]

theorem TH [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    0 < Rs (Nat.sqrt p) /\
      (Rs (Nat.sqrt p) + rd p) / (2 * Rs (Nat.sqrt p)) <= 3/4 := by
  filter_upwards [nT.eventually erS,
    RZ.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with p hp hc
  exact ⟨hp, (div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hp).1 hc])⟩

def cF [Inhabited RB] (p : ℕ) : ℝ :=
  let ratio := (4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))
  9 * (2 * ratio + ratio ^ 2 + 2 * (el : ℝ) *
    (th (Nat.sqrt p) * R (Nat.sqrt p)))

theorem ZE [Inhabited RB] : Tendsto cF atTop (𝓝 0) := by
  have hc := TE.const_mul (4 / 3 : ℝ)
  have hR := (tz.comp nT).const_mul (2 * (el : ℝ))
  have hli := (((hc.const_mul 2).add (hc.pow 2)).add hR).const_mul 9
  change Tendsto (fun p : ℕ => 9 *
    (2 * ((4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))) +
      ((4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))) ^ 2 +
      2 * (el : ℝ) * (th (Nat.sqrt p) * R (Nat.sqrt p)))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero, zero_mul, pow_two, add_zero] using hli

theorem ctr [Inhabited RB] (p : ℕ) {v C : ℝ}
    (hA : 0 < sS (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= v)
    (hC : 0 <= C) (hhC : C <= Cc p) :
    9 * (2 * (C / v) + (C / v) ^ 2 +
      2 * (el : ℝ) * R (Nat.sqrt p) * th (Nat.sqrt p)) <= cF p := by
  let ratio := (4 / 3 : ℝ) * (Cc p / sS (Nat.sqrt p))
  have Hv : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have Hr : 0 <= ratio := mul_nonneg (by norm_num)
    (div_nonneg (nO p) hA.le)
  have Hh0 : 0 <= C / v := div_nonneg hC Hv.le
  have HV : C / v <= ratio := by
    apply (div_le_iff₀ Hv).2
    calc
      C <= Cc p := hhC
      _ = ratio * ((3 / 4 : ℝ) * sS (Nat.sqrt p)) := by
        dsimp [ratio]
        field_simp [hA.ne']
      _ <= ratio * v := mul_le_mul_of_nonneg_left hv Hr
  have Hq : (C / v) ^ 2 <= ratio ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr HV) (add_nonneg Hr Hh0)]
  change _ <= 9 * (2 * ratio + ratio ^ 2 +
    2 * (el : ℝ) * (th (Nat.sqrt p) * R (Nat.sqrt p)))
  nlinarith

theorem sQ [Inhabited RB] (p : ℕ) {v K : ℝ}
    (hA : 0 < sS (Nat.sqrt p))
    (hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= v)
    (Hk : v <= K) (Kh : K <= v + Cc p) :
    (K ^ 2 - v ^ 2 + 2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p)) /
      (v - sS (Nat.sqrt p) / 2) ^ 2 <= cF p := by
  let C : ℝ := K - v
  let D : ℝ := 2 * (C / v) + (C / v) ^ 2 +
    2 * (el : ℝ) * R (Nat.sqrt p) * th (Nat.sqrt p)
  have hC : 0 <= C := sub_nonneg.mpr Hk
  have hhC : C <= Cc p := by dsimp [C]; linarith
  have Hv : 0 < v := (mul_pos (by norm_num) hA).trans_le hv
  have hga : v / 3 <= v - sS (Nat.sqrt p) / 2 := by linarith
  have Hh0 : 0 < v - sS (Nat.sqrt p) / 2 :=
    (div_pos Hv (by norm_num)).trans_le hga
  have hD : 0 <= D := by
    dsimp [D]
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (div_nonneg hC Hv.le))
      (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) delta))
        (Real.rpow_nonneg (Nat.cast_nonneg (Nat.sqrt p)) (-E1)))
  have HN : K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p) = v ^ 2 * D := by
    dsimp [D, C]
    field_simp [Hv.ne']
    ring
  have hs := pow_le_pow_left₀ (div_nonneg Hv.le (by norm_num : (0 : ℝ) <= 3)) hga 2
  have Hq : v ^ 2 <= 9 * (v - sS (Nat.sqrt p) / 2) ^ 2 := by nlinarith
  have Hn : (K ^ 2 - v ^ 2 +
      2 * v ^ 2 * ((el : ℝ) * R (Nat.sqrt p)) * th (Nat.sqrt p)) /
        (v - sS (Nat.sqrt p) / 2) ^ 2 <= 9 * D := by
    apply (div_le_iff₀ (pow_pos Hh0 2)).2
    rw [HN]
    have hh := mul_le_mul_of_nonneg_right Hq hD
    nlinarith
  exact Hn.trans (ctr p hA hv hC hhC)

theorem rG [Inhabited RB] (k : ℕ) (hk : 0 < k) :
    (rh k : ℝ) * (2 * Rs k) <= sS k / 8 := by
  have Hk : (0 : ℝ) < k := by exact_mod_cast hk
  have hel : (0 : ℝ) < el := by exact_mod_cast ep
  have HB : (M1 k : ℝ) * ((M1 k - 1).choose (el - 1) : ℝ) =
      (el : ℝ) * ((M1 k).choose el : ℝ) := by
    have hn := (Nat.choose_mul (n := M1 k) (k := el) (s := 1) ep).symm
    simpa only [Nat.choose_one_right, Nat.cast_mul, mul_comm] using
      congrArg (fun n : ℕ => (n : ℝ)) hn
  have Hr : (rh k : ℝ) <=
      (nS k : ℝ) * (M1 k : ℝ) / ((16 * (tF : ℝ)) * (el : ℝ) * (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have HR : 0 <= 2 * Rs k := by unfold Rs; positivity
  calc
    (rh k : ℝ) * (2 * Rs k) <=
        ((nS k : ℝ) * (M1 k : ℝ) / ((16 * (tF : ℝ)) * (el : ℝ) * (k : ℝ))) *
          (2 * Rs k) := mul_le_mul_of_nonneg_right Hr HR
    _ = (nS k : ℝ) *
        ((M1 k : ℝ) * ((M1 k - 1).choose (el - 1) : ℝ)) / (8 * (el : ℝ)) := by
      unfold Rs
      field_simp [Hk.ne', hel.ne', fp.ne']
      ring
    _ = sS k / 8 := by
      rw [HB]
      unfold sS
      field_simp [hel.ne']

theorem eY [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    cF p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ) < 1 := by
  have hz := kz.comp nT
  have Ht : Tendsto (fun p : ℕ => cF p + (Nat.sqrt p : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_def, zero_add] using
      (ZE.add hz).add_const (1 / 2 : ℝ)
  exact Ht.eventually_lt_const (by norm_num)

end GS.RA

end

end

end

section
open GS

section

namespace GS.RO

open scoped BigOperators Pointwise Classical

open Filter Topology Pr RS RG RA

open CM SP DP DA

open rb

noncomputable section

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

abbrev Ds (G : Type u) := Finset G × Finset G × Finset G × Finset G

def rf (h s : ℕ) : Finset (Ds G) :=
  (DC.pF Finset.univ h s).filter
    (fun d => d.2.2.1.card <= 30 * h + 5 * d.2.2.2.card)

theorem mD {G : Type*} [DecidableEq G] [Fintype G] {D E0 P S : Finset G} {h s : ℕ} :
    (D, E0, P, S) ∈ rf h s ↔
      D.card <= h /\ E0.card <= 30 * h /\ P.card <= 30 * h + 5 * S.card /\ S.card <= s := by
  constructor
  · intro hd
    obtain ⟨HB, Ht⟩ := Finset.mem_filter.mp hd
    obtain ⟨hD, hE, hP, hS⟩ :=
      (DC.md Finset.univ D E0 P S h
        (30 * h) (30 * h + 5 * s) s).mp HB
    exact ⟨hD.2, hE.2, Ht, hS.2⟩
  · rintro ⟨hD, hE, hP, hS⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hP⟩
    apply (DC.md Finset.univ D E0 P S h
      (30 * h) (30 * h + 5 * s) s).mpr
    exact ⟨⟨Finset.subset_univ _, hD⟩, ⟨Finset.subset_univ _, hE⟩,
      ⟨Finset.subset_univ _, hP.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hS) _)⟩,
      ⟨Finset.subset_univ _, hS⟩⟩

theorem ry {G : Type*} [DecidableEq G] [Fintype G] (h s : ℕ) (hp : 2 <= Fintype.card G) :
    (rf (G := G) h s).card <=
      (Fintype.card G) ^ (122 * h + 12 * s) := by
  calc
    _ <= (DC.pF (Finset.univ : Finset G) h s).card :=
      Finset.card_filter_le _ _
    _ <= _ := by
      simpa only [Finset.card_univ] using
        (DC.Pd
          (Finset.univ : Finset G) h s (by simpa only [Finset.card_univ] using hp))

def rO (d : Ds G) (degree b : ℕ) (θ a : ℝ)
    (B : Finset G) : Prop :=
  ∀ E ⊆ B, E.card <= b ->
    a / 4 < (θ ^ degree)⁻¹ * ∑ x : G,
      ((rC (B \ E) d.2.2.2 x).choose degree : ℝ)

theorem DO
    {A E0 S D : Finset G} {k h s degree b : ℕ} {θ a : ℝ}
    (Ak : A.card = k) (he0 : E0 ⊆ A)
    (hD : D.card <= h) (hE0 : E0.card <= 30 * h) (hS : S.card <= s)
    (hca : ∀ t ∈ S, rC (A \ E0) D t <= 5)
    (HB : rO (D, E0, pI A E0 S D, S)
      degree b θ a (A \ pI A E0 S D)) :
    ∃ d ∈ rf h s,
      SR k d A /\ rO d degree b θ a (A \ d.2.2.1) := by
  let P := pI A E0 S D
  have hP : P.card <= 30 * h + 5 * S.card :=
    (PS.Ci A E0 S D 5 hca).trans
      (Nat.add_le_add_right hE0 _)
  exact ⟨(D, E0, P, S), mD.mpr ⟨hD, hE0, hP, hS⟩,
    IN k A E0 S D Ak he0, HB⟩

theorem RH {G : Type*} [DecidableEq G] [Fintype G] [Inhabited RB] {k : ℕ} {d : Ds G}
    (hd : d ∈ rf (H k) ⌊(2 * (tF : ℝ)) * (k : ℝ) * th k⌋₊) :
    SC E1 (2 * (tF : ℝ)) k d := by
  rcases d with ⟨D, E0, P, S⟩
  obtain ⟨hD, hE, hP, hS⟩ := mD.mp hd
  refine ⟨hD, hE, hP, ?_⟩
  have Hr : (S.card : ℝ) <= (2 * (tF : ℝ)) * (k : ℝ) * th k :=
    (Nat.cast_le.mpr hS).trans
      (Nat.floor_le (by unfold th; positivity))
  simpa only [Ss, th, mul_assoc] using Hr

theorem FX [Inhabited RB] {k degree b : ℕ} {d : Ds G} {θ a : ℝ}
    (hk : 0 < k) (Hr : pb k d) (Ht : 0 < θ) (ha : 0 < a)
    (hS : (d.2.2.2.card : ℝ) <= (2 * (tF : ℝ)) * (k : ℝ) * θ) :
    uP (sP k d) (rO d degree b θ a) <=
      (((Fintype.card G : ℝ) * ((4 * (tF : ℝ)) : ℝ) ^ degree / (degree.factorial : ℝ)) /
        (a / 4)) ^ (b / degree) := by
  have hca := sdc (by exact_mod_cast hk : (0 : ℝ) < k)
    Hr.DN.le hS Hr.density_le
  exact od (sU d) d.2.2.2
    (k - d.2.2.1.card) degree b Hr.RF Ht
    (div_pos ha (by norm_num)) hca

structure PR [Inhabited RB] (p : ℕ) (A T : Finset G) where
  cN : Finset G
  eX : Finset G
  targets : Finset G
  rW : G -> Finset G
  cT : cN.card <= H (Nat.sqrt p)
  eN : eX ⊆ A
  ET : eX.card <= 30 * H (Nat.sqrt p)
  cy : ∀ t : G, rC (A \ eX) cN t <= 5
  tc : targets.card = nS (Nat.sqrt p)
  RW : ∀ x ∈ targets, (rW x).card = M1 (Nat.sqrt p)
  ru : ∀ x ∈ targets, rW x ⊆ T
  RI : ∀ x ∈ targets, ∀ t ∈ rW x, x - t ∈ A \ eX
  NL : ∀ x ∈ targets, x ∉ lT (A \ eX) T cN
  nw : ∀ x ∈ targets, x ∉ wT (A \ eX) T cN
  ow : ∀ x ∈ targets, ∀ t ∈ rW x,
    ((oS T cN (x - t)).card : ℝ) <= R (Nat.sqrt p)
  OC : ∀ v : G, v ∉ cN ->
    (T.filter (fun t => t - v ∈ A)).card <= oC (Nat.sqrt p)

def rT [Inhabited RB] (A T : Finset G) (k : ℕ) : Finset G :=
  Finset.univ.filter (fun x => (k : ℝ) ^ alpha < (rC A T x : ℝ))

theorem Tw [Inhabited RB] {A T : Finset G} {k : ℕ} {x : G}
    (hx : x ∈ rT A T k) : 2 * M1 k <= rC A T x := by
  have Hx := (Finset.mem_filter.mp hx).2
  have hM : (M1 k : ℝ) <= (k : ℝ) ^ alpha / 2 :=
    Nat.floor_le (by positivity)
  have h : 2 * (M1 k : ℝ) <= (rC A T x : ℝ) := by linarith
  exact_mod_cast h

theorem epR [Inhabited RB] (p : ℕ) {A T : Finset G}
    (hk : 0 < Nat.sqrt p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p)
    (hco : NB A (J p))
    (Hn : UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (hCO : ((tF : ℝ) ^ 2) * ((J p : ℝ) + 1) <= (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ))
    (hM : 0 < M1 (Nat.sqrt p))
    (hro : ((nS (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) *
        (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
      (tF : ℝ) * (Nat.sqrt p : ℝ) *
        (30 * (H (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) <=
      (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ))
    (hri : N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card) :
    Nonempty (PR p A T) := by
  let k := Nat.sqrt p
  let D := ME.Hc A T ((k : ℝ) ^ (3 / 4 : ℝ))
  have hD : D.card <= H k := Hg.Hh hk Ak hT hco hCO
  obtain ⟨E0, F, he0, hE0, hca, HR, Hw⟩ :=
    Hg.cwh (Hn D hD) hT (show 0 < R k from Real.rpow_pos_of_pos (by exact_mod_cast hk) delta)
  let Bad := lT (A \ E0) T D ∪ wT (A \ E0) T D
  have HH0 : NB (A \ E0) (J p) :=
    ni Finset.sdiff_subset hco
  have Hh0 : Bad.card <= (T.card * 5) * (1 + D.card * J p) :=
    Ba (fun t _ht => hca t)
      (fun d₁ hh1 d₂ hh2 hne => Fc HH0 T hne)
  have HB : Bad.card <= (5 * tF) * k * (1 + H k * J p) := by
    calc
      Bad.card <= (T.card * 5) * (1 + D.card * J p) := Hh0
      _ <= (tF * k * 5) * (1 + H k * J p) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (J p) hD) 1)
      _ = _ := by ring
  obtain ⟨X0, Hx, Hx0⟩ := Finset.exists_subset_card_eq hri
  have hR0 : ∀ x ∈ X0, 2 * M1 k <= rC A T x :=
    fun x hx => Tw (Hx hx)
  have hhN : (nS k + Bad.card) * M1 k + (E0 ∪ F).card * T.card <=
      X0.card * M1 k := by
    have hhR : (Bad.card : ℝ) <= (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ)) := by
      exact_mod_cast HB
    have Ht : (T.card : ℝ) <= (tF : ℝ) * (k : ℝ) := by exact_mod_cast hT
    have Hr : ((E0 ∪ F).card : ℝ) <=
        30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using HR
    have hbound : ((nS k : ℝ) + (Bad.card : ℝ)) * (M1 k : ℝ) +
        ((E0 ∪ F).card : ℝ) * (T.card : ℝ) <=
        (N k : ℝ) * (M1 k : ℝ) := by
      calc
        _ <= ((nS k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) * (1 + (H k : ℝ) * (J p : ℝ))) *
            (M1 k : ℝ) +
            (30 * (H k : ℝ) + (5 * (tF : ℝ)) * (k : ℝ) / R k) * ((tF : ℝ) * (k : ℝ)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hhR) (Nat.cast_nonneg _)
          · exact mul_le_mul Hr Ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans Hr)
        _ <= _ := by simpa only [mul_comm (30 * (H k : ℝ) + _)] using hro
    rw [Hx0]
    exact_mod_cast hbound
  obtain ⟨X, XX, Xc, W, hW⟩ :=
    EW A (E0 ∪ F) T X0 Bad (M1 k) (nS k) hM hR0 hhN
  have HT : ∀ x ∈ X, ∀ t ∈ W x, x - t ∈ A \ E0 := by
    intro x hx t ht
    rcases Finset.mem_sdiff.mp ((hW x hx).2.2.1 t ht) with ⟨HN, hO⟩
    exact Finset.mem_sdiff.mpr ⟨HN, fun h => hO (Finset.mem_union_left _ h)⟩
  refine ⟨{
    cN := D
    eX := E0
    targets := X
    rW := W
    cT := hD
    eN := he0
    ET := hE0
    cy := hca
    tc := Xc
    RW := fun x hx => (hW x hx).2.2.2
    ru := fun x hx => (hW x hx).2.1
    RI := HT
    NL := ?_
    nw := ?_
    ow := ?_
    OC := ?_ }⟩
  · intro x hx hl
    exact (hW x hx).1 (Finset.mem_union_left _ hl)
  · intro x hx hw
    exact (hW x hx).1 (Finset.mem_union_right _ hw)
  · intro x hx t ht
    exact Hw (x - t) ((hW x hx).2.2.1 t ht)
  · intro v hv
    exact Nat.le_floor (ME.Oc hv)

structure RP [Inhabited RB] (p : ℕ) : Prop where
  kp : 0 < Nat.sqrt p
  theta_pos : 0 < th (Nat.sqrt p)
  To : th (Nat.sqrt p) <= 1
  PO : 0 < sS (Nat.sqrt p)
  Ro : 0 < Rs (Nat.sqrt p)
  rrp : 0 < M1 (Nat.sqrt p)
  mMP : 1 <= mO (Nat.sqrt p)
  HI : ((tF : ℝ) ^ 2) * ((J p : ℝ) + 1) <= (Nat.sqrt p : ℝ) ^ (1 / 8 : ℝ)
  Mh : 2 * M1 (Nat.sqrt p) * (M1 (Nat.sqrt p) - 2).choose (el - 2) <=
    (M1 (Nat.sqrt p)).choose el
  rrr :
    (∑ j ∈ Finset.range (el + 1), mm (Nat.sqrt p) j *
      rB (tF * Nat.sqrt p) (oC (Nat.sqrt p)) (J p)
        (M1 (Nat.sqrt p)) el (th (Nat.sqrt p)) j) /
      (2 * Rs (Nat.sqrt p)) <= (3 / 4 : ℝ)
  ssf : cF p + (Nat.sqrt p : ℝ) *
    (3 / 4 : ℝ) ^ mO (Nat.sqrt p) + (1 / 2 : ℝ) < 1
  rRR : ((nS (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) *
      (1 + (H (Nat.sqrt p) : ℝ) * (J p : ℝ))) * (M1 (Nat.sqrt p) : ℝ) +
    (tF : ℝ) * (Nat.sqrt p : ℝ) *
      (30 * (H (Nat.sqrt p) : ℝ) + (5 * (tF : ℝ)) * (Nat.sqrt p : ℝ) / R (Nat.sqrt p)) <=
    (N (Nat.sqrt p) : ℝ) * (M1 (Nat.sqrt p) : ℝ)

theorem erP [Inhabited RB] : ∀ᶠ p : ℕ in atTop,
    RP p := by
  filter_upwards [Hg.eh,
    Asymptotics.nT.eventually esS,
    (Asymptotics.MT.comp Asymptotics.nT).eventually_ge_atTop 1,
    (mOt.comp Asymptotics.nT).eventually_ge_atTop 1,
    Asymptotics.nT.eventually eM,
    TH,
    eY, ew]
    with p hco Hst Hw Hn HT Hr HR hro
  have Ht := tH Ep.le (Nat.succ_le_of_lt hco.1)
  exact ⟨hco.1, Ht.1, Ht.2, Hst, Hr.1,
    Nat.zero_lt_one.trans_le Hw, Hn, hco.2, HT,
    by rw [Rq]; exact Hr.2, HR, hro⟩

theorem PR.RN [Inhabited RB] {p : ℕ} {A T : Finset G}
    (data : PR p A T) :
    ∀ x ∈ data.targets, ∀ t ∈ data.rW x, x - t ∈ A :=
  fun x hx t ht => (Finset.mem_sdiff.mp (data.RI x hx t ht)).1

theorem pst [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hco : NB A (J p)) (data : PR p A T) :
    bm T (th (Nat.sqrt p)) (fun S =>
      if Rh T data.cN data.targets data.rW el (th (Nat.sqrt p)) S <
        sS (Nat.sqrt p) / 2 then 1 else 0) <= cF p := by
  let v := (vS T data.cN data.targets data.rW el).card
  have Ht : 3 * (data.targets.card * (M1 (Nat.sqrt p)).choose el) <= 4 * v :=
    vq (by exact eL) data.RW
      data.ru data.RI data.NL data.nw hp.Mh
  rw [data.tc] at Ht
  have hv : (3 / 4 : ℝ) * sS (Nat.sqrt p) <= (v : ℝ) := by
    have h : (3 : ℝ) * ((nS (Nat.sqrt p) : ℝ) *
        ((M1 (Nat.sqrt p)).choose el : ℝ)) <= 4 * (v : ℝ) := by exact_mod_cast Ht
    dsimp only [sS]
    linarith
  have hga : sS (Nat.sqrt p) / 2 < (v : ℝ) := by
    nlinarith [hp.PO]
  have HT := vt (d := el) data.RW data.ru
    data.RN hco data.ow hp.theta_pos hp.To hga
  apply HT.trans
  rw [Ak, CQ]
  exact sQ p hp.PO hv
    (le_add_of_nonneg_right (nO p)) le_rfl

theorem pit [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (hT : T.card <= tF * Nat.sqrt p)
    (hco : NB A (J p)) (data : PR p A T)
    {u : G} (hu : u ∈ A \ data.eX) :
    bm T (th (Nat.sqrt p)) (fun S =>
      if u ∉ pI A data.eX S data.cN /\
        2 * Rs (Nat.sqrt p) < Ri T data.cN data.targets
          data.rW el (th (Nat.sqrt p)) u S then 1 else 0) <=
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) := by
  have Ht := fii (d := el) (z := mO (Nat.sqrt p))
    (t := 2 * Rs (Nat.sqrt p))
    hT data.RW data.RN data.OC hco
    hp.theta_pos hp.To (mul_pos (by norm_num) hp.Ro) hp.mMP hu
  apply Ht.trans
  apply pow_le_pow_left₀ _ hp.rrr
  apply div_nonneg _ (mul_nonneg (by norm_num) hp.Ro.le)
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (rn _ _ _ _ _ _ hp.theta_pos.le)

theorem pss [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p) (hco : NB A (J p))
    (data : PR p A T) :
    ∃ S ⊆ T, (S.card : ℝ) <= (2 * (tF : ℝ)) * (Nat.sqrt p : ℝ) * th (Nat.sqrt p) /\
      rO (data.cN, data.eX,
        pI A data.eX S data.cN, S)
        el (rh (Nat.sqrt p)) (th (Nat.sqrt p)) (sS (Nat.sqrt p))
        (A \ pI A data.eX S data.cN) := by
  have Hr : ((A \ data.eX).card : ℝ) <= (Nat.sqrt p : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : A \ data.eX ⊆ A)).trans Ak.le
  have hsm : cF p + (1 / 2 : ℝ) + ((A \ data.eX).card : ℝ) *
      (3 / 4 : ℝ) ^ mO (Nat.sqrt p) < 1 := by
    have h := mul_le_mul_of_nonneg_right Hr
      (pow_nonneg (by norm_num : (0 : ℝ) <= 3 / 4) (mO (Nat.sqrt p)))
    linarith [hp.ssf]
  obtain ⟨S, Ht, hS, HB⟩ := eSF
    data.RI hT hp.theta_pos hp.To hp.PO
    (mul_nonneg (by norm_num) hp.Ro.le)
    (rG (Nat.sqrt p) hp.kp)
    (pst hp Ak hco data)
    (fun u hu => pit hp hT hco data hu) hsm
  refine ⟨S, Ht, ?_, HB⟩
  calc
    (S.card : ℝ) <= 2 * ((tF * Nat.sqrt p : ℕ) : ℝ) * th (Nat.sqrt p) := hS
    _ = _ := by push_cast; ring

theorem edo [Inhabited RB] {p : ℕ} {A T : Finset G}
    (hp : RP p) (Ak : A.card = Nat.sqrt p)
    (hT : T.card <= tF * Nat.sqrt p) (hco : NB A (J p))
    (Hn : UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p)))
    (Hr : N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card) :
    ∃ d ∈ rf (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)),
      SR (Nat.sqrt p) d A /\
        rO d el (rh (Nat.sqrt p)) (th (Nat.sqrt p))
          (sS (Nat.sqrt p)) (A \ d.2.2.1) := by
  obtain ⟨data⟩ := epR p hp.kp Ak hT hco Hn
    hp.HI hp.rrp hp.rRR Hr
  obtain ⟨S, hST, hS, HB⟩ := pss hp Ak hT hco data
  exact DO Ak data.eN data.cT
    data.ET (Nat.le_floor hS) (fun t Ht => data.cy t) HB

theorem fH [Inhabited RB] {p : ℕ}
    (hp : RP p)
    (Hu : Fintype.card G <= 4 * (Nat.sqrt p) ^ 2)
    {d : Ds G}
    (hd : d ∈ rf (H (Nat.sqrt p))
      (RT.sO (Nat.sqrt p)))
    (HR : pb (Nat.sqrt p) d) :
    uP (sP (Nat.sqrt p) d)
      (rO d el (rh (Nat.sqrt p)) (th (Nat.sqrt p))
        (sS (Nat.sqrt p))) <=
      RT.dB (Nat.sqrt p) ^
        RT.dO (Nat.sqrt p) := by
  have hca := RH hd
  have hS : (d.2.2.2.card : ℝ) <= (2 * (tF : ℝ)) * (Nat.sqrt p : ℝ) * th (Nat.sqrt p) := by
    simpa only [Ss, th, mul_assoc] using hca.sources
  have Hr := FX (degree := el) (b := rh (Nat.sqrt p))
    hp.kp HR hp.theta_pos hp.PO hS
  have HB :
      (((Fintype.card G : ℝ) * ((4 * (tF : ℝ)) : ℝ) ^ el / (el.factorial : ℝ)) /
        (sS (Nat.sqrt p) / 4)) =
      2 * (Fintype.card G : ℝ) * RT.mC /
        (sS (Nat.sqrt p) / 2) := by
    unfold RT.mC
    simp only [div_div_eq_mul_div]
    ring
  rw [HB] at Hr
  exact Hr.trans (RT.fx Hu)

def og (p : ℕ) (A : Finset G) : Prop :=
  NB A (J p) /\
    UC A 6 (30 * H (Nat.sqrt p)) (H (Nat.sqrt p))

def Hp [Inhabited RB] (p : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card <= tF * Nat.sqrt p /\
    N (Nat.sqrt p) <= (rT A T (Nat.sqrt p)).card

theorem rfb [Inhabited RB] {p : ℕ} (hp : RP p)
    (hca : 2 <= Fintype.card G)
    (HR : Fintype.card G <= 4 * (Nat.sqrt p) ^ 2)
    (Hr : ∀ d ∈ rf (G := G) (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)), pb (Nat.sqrt p) d) :
    uP (eS (Finset.univ : Finset G) (Nat.sqrt p)) (Hp p) <=
      uP (eS (Finset.univ : Finset G) (Nat.sqrt p))
        (fun A => ¬ og p A) +
      RT.Rt (Nat.sqrt p) := by
  let family := rf (G := G) (H (Nat.sqrt p))
    (RT.sO (Nat.sqrt p))
  let tail := RT.dB (Nat.sqrt p) ^
    RT.dO (Nat.sqrt p)
  have Hn := DU.Pg
    (eS (Finset.univ : Finset G) (Nat.sqrt p)) family (og p) (Hp p)
    (fun d A => SR (Nat.sqrt p) d A /\ rO d el (rh (Nat.sqrt p))
      (th (Nat.sqrt p)) (sS (Nat.sqrt p)) (A \ d.2.2.1)) tail
    (fun A hA hgo ⟨T, hT, hrich⟩ => edo hp
      (Ms.mp hA).2 hT hgo.1 hgo.2 hrich)
    (fun d hd => (sJ _ d (Hr d hd).ppl _).trans
      (fH hp HR hd (Hr d hd)))

  have Hy : (family.card : ℝ) <= RT.dF (Nat.sqrt p) := by
    have hc : (family.card : ℝ) <= (Fintype.card G : ℝ) ^
        (122 * H (Nat.sqrt p) + 12 * RT.sO (Nat.sqrt p)) := by
      exact_mod_cast (ry (H (Nat.sqrt p))
        (RT.sO (Nat.sqrt p)) hca)
    exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast HR) _)
  exact Hn.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right Hy
      (pow_nonneg (RT.dN _) _)))

noncomputable def Fa [Inhabited RB] (p : PI) : ℝ :=
  uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (Hp (p : ℕ))

theorem Eh [Inhabited RB] : ∀ᶠ p : PI in atTop,
    Fa p <= CT.Pf p +
      RT.Rt (Nat.sqrt (p : ℕ)) := by
  filter_upwards [Asymptotics.pv.eventually
      erP,
    Asymptotics.pv.eventually
      (EU Ep (by positivity : (0 : ℝ) <= (2 * (tF : ℝ))))]
    with p hp hpr
  have Hr : 2 <= Fintype.card (ZMod (p : ℕ)) := by
    simpa only [ZMod.card] using p.property.two_le
  have Hu : Fintype.card (ZMod (p : ℕ)) <= 4 * (Nat.sqrt (p : ℕ)) ^ 2 := by
    have hs := Nat.lt_succ_sqrt' (p : ℕ)
    have hk : 1 <= Nat.sqrt (p : ℕ) := Nat.succ_le_of_lt hp.kp
    have hm := Nat.mul_le_mul_left (Nat.sqrt (p : ℕ)) hk
    simpa only [ZMod.card] using (show (p : ℕ) <= 4 * (Nat.sqrt (p : ℕ)) ^ 2 by nlinarith)
  have HR : ∀ d ∈ rf (G := ZMod (p : ℕ)) (H (Nat.sqrt (p : ℕ)))
      (RT.sO (Nat.sqrt (p : ℕ))),
      pb (Nat.sqrt (p : ℕ)) d := by
    intro d hd
    exact hpr (ZMod (p : ℕ)) d (by simp only [ZMod.card])
      (RH hd)
  exact rfb hp Hr Hu HR

theorem Pz [Inhabited RB] :
    Tendsto Fa atTop (𝓝 (0 : ℝ)) := by
  have Hr : Tendsto (fun p : PI =>
      CT.Pf p +
        RT.Rt (Nat.sqrt (p : ℕ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using
      CT.pz.add
        RT.PZ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hr
  · exact Eventually.of_forall (fun p => uN _ _)
  · exact Eh

end

end GS.RO

end

end

namespace GR
open Filter Topology GS

noncomputable def threshold (d k : ℕ) : ℝ :=
  (k : ℝ) ^ gp.alpha (gp.degree d)

noncomputable def al (d k : ℕ) : ℕ :=
  ⌊(k : ℝ) ^ (2 - gp.delta (gp.degree d))⌋₊

def bd {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card <= d * k /\
    al d k <= (Integration.rT A T (threshold d k)).card

noncomputable def probability (d : ℕ) (p : PI) : ℝ :=
  uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt (p : ℕ)))
    (bd d (Nat.sqrt (p : ℕ)))

theorem Py (p : PI) : probability 0 p = 0 := by
  classical
  let k := Nat.sqrt (p : ℕ)
  have hk : 1 <= k := Nat.le_sqrt.mpr (by simpa using p.2.one_lt.le)
  have hL := gp.bG 0
  have hδ : gp.delta (gp.degree 0) < 2 := by
    have h := hL.rH
    unfold gp.eR at h
    linarith
  have hN : 1 <= al 0 k := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (show (1 : ℝ) <= (k : ℝ) by exact_mod_cast hk) (sub_nonneg.mpr hδ.le)
  have Ht (A : Finset (ZMod (p : ℕ))) : ¬ bd 0 k A := by
    rintro ⟨T, hT, hc⟩
    have he : T = ∅ := Finset.card_eq_zero.mp (by simpa using hT)
    subst T
    have ht : 0 <= threshold 0 k := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hx : Integration.rT A ∅ (threshold 0 k) = ∅ := by
      ext x
      simp [Integration.Ta, rC, not_lt.mpr ht]
    rw [hx, Finset.card_empty] at hc
    omega
  simp only [probability, uP]
  change (((eS Finset.univ k).filter (bd 0 k)).card : ℝ) / _ = 0
  simp [Finset.filter_false_of_mem (fun A _ => Ht A)]

end GR

namespace GR
open Filter Topology GS

theorem rQ [Inhabited RB] {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] (A T : Finset G) (k : ℕ) :
    RO.rT A T k = Integration.rT A T (threshold tF k) := by
  classical
  unfold RO.rT Integration.rT
  apply Finset.filter_congr
  intro x _
  rfl

theorem Ph [Inhabited RB] (p : PI) :
    RO.Fa p = probability tF p := by
  apply uc
  intro A _
  simp only [RO.Hp, bd, rQ, al,
    Pr.N, Pr.delta, Pr.alpha, Pr.L,
    gp.delta, gp.alpha]

theorem lI (d : ℕ) :
    Tendsto (probability d) atTop (𝓝 (0 : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact tendsto_const_nhds.congr (fun p => (Py p).symm)
  · let : Inhabited RB := ⟨⟨d, hd⟩⟩
    exact RO.Pz.congr Ph

end GR

end


section
open Filter Topology
open scoped Pointwise

namespace Gt

lemma Cv (p k c c' : ℕ) (h : c <= c') :
    Green39.proportionCoverable p k c <= Green39.proportionCoverable p k c' := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact le_rfl
  · exact le_rfl
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, hA.2.imp fun T hT => ⟨hT.1.trans h, hT.2⟩⟩

lemma cV (p k c : ℕ) : Green39.proportionCoverable p k c <= 1 := by
  unfold Green39.proportionCoverable
  split_ifs with h0 hk
  · exact zero_le_one
  · exact zero_le_one
  · have : NeZero p := ⟨h0⟩
    dsimp only
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro A hA
    rw [Finset.mem_filter] at hA
    exact hA.1

lemma Fh (p : ℕ) : ⌊(p : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Nat.sqrt p := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.nat_floor_real_sqrt_eq_nat_sqrt

lemma bbl (C : ℝ) (d p : ℕ) (hC0 : 0 <= C) (hC : C + 1 <= d) (hp : d * d <= p) :
    ⌊C * (p : ℝ) ^ (1 - 1 / 2 : ℝ)⌋₊ <= d * Nat.sqrt p := by
  have hs : (d : ℝ) <= (Nat.sqrt p : ℝ) := by exact_mod_cast Nat.le_sqrt.mpr hp
  have Ht : Real.sqrt (p : ℝ) < (Nat.sqrt p : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' p
  have hha : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hha, ← Real.sqrt_eq_rpow]
  apply Nat.floor_le_of_le
  push_cast
  have h1 : C * Real.sqrt (p : ℝ) <= C * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left Ht.le hC0
  have h2 : C * ((Nat.sqrt p : ℝ) + 1) <= ((d : ℝ) - 1) * ((Nat.sqrt p : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

theorem BB
    (H : ∀ d : ℕ, ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
        (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (Green39.VariantTheta) := by
  intro h
  obtain ⟨C, hC, hT⟩ := h (1 / 2) (by norm_num) le_rfl
  refine H (⌈C⌉₊ + 1) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds ?_ ?_
  · obtain ⟨q, hq, Hq⟩ := Nat.exists_infinite_primes ((⌈C⌉₊ + 1) * (⌈C⌉₊ + 1))
    filter_upwards [eventually_ge_atTop (⟨q, Hq⟩ : {q : ℕ // q.Prime})] with p hp
    have hpq : (⌈C⌉₊ + 1) * (⌈C⌉₊ + 1) <= (p : ℕ) := hq.trans hp
    dsimp only
    rw [Fh]
    have hb := bbl C (⌈C⌉₊ + 1) p (by linarith) (by push_cast; linarith [Nat.le_ceil C]) hpq
    exact_mod_cast Cv _ _ _ _ hb
  · exact Eventually.of_forall fun p => by exact_mod_cast cV _ _ _

theorem bf
    (H : ∀ n : ℕ, ∃ d : ℕ, n <= d /\ ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 1)) :
    ¬ (Green39.VariantTheta) := by
  apply BB
  intro n hn
  obtain ⟨d, Hn, hd⟩ := H n
  apply hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hn tendsto_const_nhds ?_ ?_
  · exact Eventually.of_forall fun p => by
      exact_mod_cast Cv _ _ _ _ (Nat.mul_le_mul_right (Nat.sqrt p) Hn)
  · exact Eventually.of_forall fun p => by exact_mod_cast cV _ _ _

theorem bz
    (H : ∀ n : ℕ, ∃ d : ℕ, n <= d /\ Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0)) :
    ¬ (Green39.VariantTheta) := by
  let : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  apply bf
  intro n
  obtain ⟨d, Hn, hd⟩ := H n
  exact ⟨d, Hn, fun h1 => zero_ne_one (tendsto_nhds_unique hd h1)⟩

end Gt

end


section
open Filter Topology GS gp
open scoped Pointwise

namespace GI

def CF : Prop :=
  ∀ d : ℕ, 0 < d -> ∃ Cμ Cδ : ℝ, 0 <= Cμ /\ 0 < Cδ /\
    gs.OB d (Scalar.nC (degree d) (d + 1))
      (Scalar.BD (degree d) (d + 1)) Cμ Cδ

theorem ccs {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (d k : ℕ) (γ : ℝ) (hγ : 0 < γ) (A : Finset G)
    (h : ∃ T : Finset G, T.card <= d * k /\ A + T = Finset.univ) :
    GR.bd d k A \/ ¬ Integration.SO A (d * k)
      (gs.pr (degree d) k) (gs.mA (degree d) k) γ := by
  obtain ⟨T, ht, Hv⟩ := h
  by_cases hr : GR.bd d k A
  · exact Or.inl hr
  right
  intro hs
  let X := Integration.rT A T (GR.threshold d k)
  have hX : X.card < GR.al d k := lt_of_not_ge (fun h => hr ⟨T, ht, h⟩)
  have hO := hs T ht X hX.le (fun x hx => le_of_not_gt (fun h =>
    hx ((Integration.Ta A T _ x).2 h)))
  rw [Hs, Hv, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] at hO
  exact (not_le_of_gt (mul_pos hγ (Nat.cast_pos.mpr Fintype.card_pos))) hO

theorem cv (p : PI) (d : ℕ) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) =
    uP (eS (Finset.univ : Finset (ZMod (p : ℕ))) (Nat.sqrt p))
      (fun A => ∃ T : Finset (ZMod (p : ℕ)), T.card <= d * Nat.sqrt p /\ A + T = Finset.univ) := by
  classical
  unfold Green39.proportionCoverable uP eS
  simp only [dif_neg p.property.ne_zero, if_neg (not_lt.mpr (Nat.sqrt_le_self _))]
  push_cast
  congr

theorem ccb (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (p : PI) :
    (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ) <=
    GR.probability d p + gs.failure d
      (fun q => gs.pr (degree d) (Nat.sqrt q))
      (fun q => gs.mA (degree d) (Nat.sqrt q)) γ p := by
  rw [cv]
  exact (um _ _ _ (fun A _ => ccs d _ γ hγ A)).trans
    (uL _ _ _)

theorem zc (hs : CF) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun p : PI =>
      (Green39.proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Cμ, Cδ, Hu, hδ, Hr⟩ := hs d hd
  have hβ := Scalar.bP (dg d).2.2
  have ht := gs.Li d (Scalar.nN (dg d).2.1)
    hβ Hu hδ Hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (GR.lI d).add ht)
    (Eventually.of_forall fun p => by rw [cv]; exact uN _ _)
    (Eventually.of_forall (ccb d (div_pos hβ (by norm_num))))

theorem dR (hs : CF) :
    ¬ (Green39.VariantTheta) :=
  Gt.bz fun n =>
    ⟨n + 1, Nat.le_succ n, zc hs (n + 1) (Nat.succ_pos n)⟩

end GI

end


section
namespace GC
open Filter Topology Asymptotics gp gs
noncomputable section

abbrev coeff (d : ℕ) := GS.Scalar.nC (degree d) (d + 1)
abbrev mr (d : ℕ) := GS.Scalar.BD (degree d) (d + 1)
abbrev aM (L : ℕ) := (2 : ℝ) ^ L
abbrev Rw (d : ℕ) := GS.Cm.aC
  (degree d) (d + 1 : ℕ)

def ob (e : ℝ) (f : ℕ -> ℝ) : Prop :=
  f =O[atTop] fun k : ℕ => (k : ℝ) ^ e

variable {e a b : ℝ} {f g : ℕ -> ℝ}

theorem po (e : ℝ) : ob e (fun k : ℕ => (k : ℝ) ^ e) :=
  isBigO_refl _ _

theorem ob.mul (h : ob a f) (h' : ob b g) :
    ob (a+b) (fun k => f k * g k) := by
  apply (Asymptotics.IsBigO.mul h h').congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (Real.rpow_add (by exact_mod_cast hk : (0:ℝ) < k) a b).symm

theorem ob.pow (h : ob a f) (n : ℕ) :
    ob (a*n) (fun k => f k ^ n) := by
  apply (Asymptotics.IsBigO.pow h n).congr_right
  intro k
  exact (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

theorem ob.raise (h : ob a f) (hab : a <= b) : ob b f := by
  apply Asymptotics.IsBigO.trans h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hab

theorem ob.small (h : ob a f) (hab : a < b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, f k <= c * (k:ℝ)^b := by
  obtain ⟨C,hC⟩ := h.bound
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hc, hC, eventually_ge_atTop 1] with k hli hbound hk
  have hpo : (0:ℝ) < k := by exact_mod_cast hk
  change C * (k:ℝ)^(-(b-a)) <= c at hli
  rw [neg_sub, Real.rpow_sub hpo, ← mul_div_assoc] at hli
  have := (div_le_iff₀ (Real.rpow_pos_of_pos hpo b)).mp hli
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpo.le _)] at hbound
  exact (le_abs_self _).trans (hbound.trans this)

theorem ob.dom {g : ℕ -> ℝ} (h : ob a g)
    (hfg : ∀ᶠ k in atTop, 0 <= f k /\ f k <= g k) : ob a f := by
  apply Asymptotics.IsBigO.trans _ h
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [hfg] with k hk
  simpa only [Real.norm_eq_abs, abs_of_nonneg hk.1] using hk.2

theorem ob.add (hf : ob a f) (hg : ob a g) :
    ob a (fun k => f k + g k) := Asymptotics.IsBigO.add hf hg

theorem ob.scale (h : ob a f) (c : ℝ) : ob a (fun k => c * f k) :=
  Asymptotics.IsBigO.const_mul_left h c

theorem oo : ob 1 (fun k : ℕ => (k:ℝ)) := by
  simpa only [Real.rpow_one] using po 1

theorem cco (c : ℝ) : ob 0 (fun _ => c) := by
  simpa only [Real.rpow_zero, mul_one] using (po 0).scale c

theorem MO {L : ℕ} (hL : 2 <= L) : ob (alpha L) (fun k => (M L k : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with k hk
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using (Mb hL hk).2

theorem iO (L : ℕ) : ob (es L) (fun k => (theta L k)⁻¹) := by
  simpa only [theta, Real.rpow_neg (Nat.cast_nonneg _), inv_inv] using po (es L)

theorem bbo {L : ℕ} (hL : 2 <= L) :
    ob (dP L) (fun k => (Bd L k : ℝ)) :=
  (po _).dom <| by
    filter_upwards [eventually_ge_atTop 1] with k hk using ⟨Nat.cast_nonneg _,(bb hL hk).2⟩

end
end GC

end

