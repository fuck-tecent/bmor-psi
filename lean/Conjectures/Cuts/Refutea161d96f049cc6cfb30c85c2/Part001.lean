import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part000

section
noncomputable section
open scoped BigOperators
namespace GS.PS
noncomputable def sCM (a:ℕ->ℝ)(c j:ℕ):ℝ:=
 ∑r∈Finset.range (c+1),|a (j+r)*(c.choose r:ℝ)|
theorem aa (a:ℕ->ℝ) (L:ℕ) {θ A:ℝ}
   (Ht:0<θ) (hT1:θ<=1) (hA:0<=A)
   (ha:∀ i,i<=L->|a i|<=A) (c j:ℕ) (Hj:c+j<=L):
   |Sc a θ c j|<=(A*(2:ℝ)^L)*(θ⁻¹)^(c+j):=by
 have hi:=(one_le_inv₀ Ht).mpr hT1
 unfold Sc
 refine (Finset.abs_sum_le_sum_abs ..).trans ((Sb (c+1) c le_rfl
   (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr Ht.le) (c+j))) ?_).trans ?_)
 · intro r hr
   have Hr:=Finset.mem_range_succ_iff.mp hr
   rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (inv_nonneg.mpr Ht.le),Nat.abs_cast]
   exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ (by omega))
     (pow_le_pow_right₀ hi (by omega)) (by positivity) hA) (Nat.cast_nonneg _)
 · rw [mul_right_comm]
   exact mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (show c<=L by omega)) hA)
     (by positivity)
end GS.PS
namespace GS.Cm
open PS HC
def Am (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (c v n q : ℕ) : ℝ :=
 if c <= L then
  ∑ j ∈ Finset.range (L - c + 1),
   |PS.Sc a θ c j| * (q.choose j : ℝ) *
    DS.fR v n j
 else 0
def aC(L:ℕ)(K:ℝ):ℝ:=
 ((L+1:ℕ):ℝ)*(2:ℝ)^L*K^L
theorem an(L:ℕ){K:ℝ}(hK:0<=K):
  0<=aC L K:=by
 unfold aC
 positivity
theorem Ap (a : ℕ -> ℝ) (L c v n q : ℕ) {θ K : ℝ}
   (ha : ∀ j : ℕ, |a j| <= 1) (Hn : n <= v)
   (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 1 <= K)
   (Hk : Sp v n q θ <= K) :
   Am a L θ c v n q <=
     aC L K * (if c <= L then (θ⁻¹) ^ c else 0) := by
 by_cases hc : c <= L
 · rw [Am, if_pos hc, if_pos hc]
   let B := (2:ℝ)^L * (θ⁻¹)^c
   have hB : 0 <= B := by dsimp [B]; positivity
   have term (j : ℕ) (hj : j ∈ Finset.range (L-c+1)) :
       |Sc a θ c j| * (q.choose j : ℝ) * DS.fR v n j <= B*K^L := by
     have Hj := Finset.mem_range_succ_iff.mp hj
     have ha' := aa a L Ht hT1 zero_le_one (fun i _ => ha i)
       c j (by omega)
     rw [one_mul] at ha'
     have hm := mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (q.choose j)))
       (DS.fN v n j)
     refine hm.trans ?_
     calc
       _ = B * sM v n q θ j := by unfold B sM; rw [pow_add]; ring
       _ <= _ := mul_le_mul_of_nonneg_left
         (BI v n q L j Hn Ht.le hK Hk (by omega)) hB
   calc
     _ <= ((L-c+1:ℕ):ℝ) * (B*K^L) := by simpa [nsmul_eq_mul] using
                                        (Finset.range (L-c+1)).sum_le_card_nsmul _ _ term
     _ <= ((L+1:ℕ):ℝ) * (B*K^L) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
     _ = _ := by unfold B aC; ring
 · simp [Am, hc]
end GS.Cm
end
end

section
noncomputable section
open Filter Topology
namespace GS.HC
open Scalar PS DP SM DA
open GS.Asymptotics
universe u
variable{G:Type u}[AddCommGroup G][DecidableEq G][Fintype G]
structure BC (d k:ℕ) (θ:ℝ)
  (desc:SD G):Prop where
 slice:SB k (bD d) (FR desc) (rm k desc) θ
 parameter:∀ x:G,Sp (FR desc) (rm k desc)
  (rI desc x).card θ<=(d+1:ℕ)
 small:θ+1/((k:ℝ)*θ)<=bt d
def iM (d k c:ℕ) (θ:ℝ)
  (desc:SD G) (x:G):ℝ:=
 uM (sP k desc) (fun B=>
  sI (nC (bD d) (d+1))
   (bD d) θ c (rI desc x∩B).card)
theorem iZ{d k c:ℕ}{θ:ℝ}
  (desc:SD G)(x:G)(hc:bD d<c):
  iM d k c θ desc x=0:=by
 simp[iM,sI,Nat.not_le.mpr hc,uz]
theorem BC.sg {d k c:ℕ} {θ:ℝ}
  {desc:SD G}
  (h:BC d k θ desc) (x:G) (hc:c<=bD d):
  BD (bD d) (d+1)/2<=
   (-1:ℝ)^c*(θ^c*iM d k c θ desc x):=
 LO h.slice (Rf desc x) hc (h.parameter x) h.small
theorem BC.zr {d k:ℕ} {θ:ℝ}
  {desc:SD G}
  (h:BC d k θ desc) (x:G):
  BD (bD d) (d+1)/2<=iM d k 0 θ desc x:=by
 simpa only [pow_zero,one_mul] using h.sg x (Nat.zero_le _)
theorem BC.EV {d k c:ℕ} {θ:ℝ}
   {desc:SD G}
   (h:BC d k θ desc) (x:G) (he:Even c):
   (if c<=bD d then BD (bD d) (d+1)/2 else 0)<=
     iM d k c θ desc x:=by
 by_cases hc:c<=bD d
 · rw [if_pos hc]
   have hs:=h.sg x hc
   rw [he.neg_one_pow,one_mul] at hs
   have hpo:=div_pos (bP (bg d)) (by norm_num:(0:ℝ)<2)
   have hm:=nonneg_of_mul_nonneg_right (hpo.le.trans hs) (pow_pos h.slice.theta_pos c)
   exact hs.trans (mul_le_of_le_one_left hm (pow_le_one₀ h.slice.theta_pos.le h.slice.tl))
 · rw [if_neg hc,iZ desc x (Nat.lt_of_not_ge hc)]
theorem EB (d:ℕ) {ε C:ℝ}
  (hε:0<ε) (hE1:ε<1) (hC:0<=C):
  ∀ᶠ k:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   k^2<=Fintype.card G->SC ε C k desc->
   (desc.2.2.2.card:ℝ)<=bU d ε k->
   pb k desc/\BC d k ((k:ℝ)^(-ε)) desc:=by
 have Hu:=(tendsto_order.1 (NO d hε hE1 C)).2
  ((d+1:ℕ):ℝ) (by exact_mod_cast Nat.lt_succ_self d)
 have Hv:=(tendsto_order.1 (rz hε C)).2 1 zero_lt_one
 have Hr:=(tendsto_order.1 (tE hε hE1)).2
  (bt d) (bTp d)
 filter_upwards [eb hε hC,Hu,Hv,
  Hr,eventually_ge_atTop (2*bD d)] with k hb hu hr hs hk
 intro G _ _ _ desc HK cAP hw
 have h:=hb G desc HK cAP
 have Hk:0<k:=by have:=h.tW;omega
 have Hn:(k:ℝ)<=2*(rm k desc:ℝ):=by linarith [h.rrh]
 have HR:bD d<=rm k desc:=by
  have h':2*(bD d:ℝ)<=k:=by exact_mod_cast hk
  exact_mod_cast (show (bD d:ℝ)<=rm k desc by linarith)
 obtain ⟨Ht,hT1⟩:=tH hε.le Hk
 refine ⟨h,⟨⟨Hk,Hn,h.rrl,h.TW,HR,h.RF,
  Ht,hT1⟩,?_,hs.le⟩⟩
 intro x
 exact (bsP hC Hk HK cAP hw hr
  (tb desc x).1).trans hu.le
theorem Sq (d:ℕ) {ε:ℝ}
  (hε:0<ε) (hE1:ε<1):
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   Fintype.card G=p->SC ε (2*d) (Nat.sqrt p) desc->
   (desc.2.2.2.card:ℝ)<=bU d ε (Nat.sqrt p)->
   pb (Nat.sqrt p) desc/\
    BC d (Nat.sqrt p) ((Nat.sqrt p:ℝ)^(-ε)) desc:=by
 filter_upwards [nT.eventually
  (EB d hε hE1 (by positivity:(0:ℝ)<=2*d))]
  with p hp
 intro G _ _ _ desc Hr hc hw
 exact hp G desc (Hr ▸ Nat.sqrt_le' p) hc hw
end GS.HC
end
end

section
open Filter Topology gp
namespace GS.HC
open DA
universe u
theorem Eu (d:ℕ):
  let ε:=es (degree d:ℝ)
  ∀ᶠ p:ℕ in atTop,
   ∀ (G:Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
   ∀ desc:SD G,
   Fintype.card G=p->SC ε (2*d) (Nat.sqrt p) desc->
   (desc.2.2.2.card:ℝ)<=bU d ε (Nat.sqrt p)->
   pb (Nat.sqrt p) desc/\
    BC d (Nat.sqrt p) ((Nat.sqrt p:ℝ)^(-ε)) desc:=by
 have h:=bG d
 exact Sq d h.sT
  ((h.Eo.trans h.rH).trans (by norm_num))
theorem EA (d:ℕ):
  let ε:=es (degree d:ℝ)
  ∀ᶠ p:{q:ℕ//q.Prime} in atTop,
   letI:NeZero (p:ℕ):=⟨p.property.ne_zero⟩
   let k:=Nat.sqrt (p:ℕ)
   ∀ desc:Finset (ZMod (p:ℕ)) × Finset (ZMod (p:ℕ)) ×
     Finset (ZMod (p:ℕ)) × Finset (ZMod (p:ℕ)),
    SC ε (2*d) k desc->(desc.2.2.2.card:ℝ)<=bU d ε k->
    pb k desc/\BC d k ((k:ℝ)^(-ε)) desc:=by
 have hv:Tendsto (fun p:{q:ℕ//q.Prime}=>p.val) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  obtain ⟨p,HB,hp⟩:=Nat.exists_infinite_primes b
  filter_upwards [eventually_ge_atTop (⟨p,hp⟩:{q:ℕ//q.Prime})] with q hq
  exact HB.trans hq
 filter_upwards [hv.eventually (Eu.{0} d)] with p hp
 let:NeZero (p:ℕ):=⟨p.property.ne_zero⟩
 exact fun desc hs hw=>hp (ZMod (p:ℕ)) desc (ZMod.card _) hs hw
end GS.HC
end

