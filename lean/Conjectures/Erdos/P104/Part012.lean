import Mathlib
import Conjectures.Erdos.P104.Part011

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
section
open Rtd Arrays
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{K:ℕ}{r t:F3}{g g':Lv B D->ℝ}
lemma groupMono{I J:Fset (Lv B D)}(h:I⊆J)(r:F3):group I r⊆group J r:=filter_subset_filter _ h
lemma groupSum(I:Fset (Lv B D))(r:F3)(f g:Lv B D->ℝ):∑ l∈group I r,g l*f l=∑ l∈I,byRole r g l*f l:=by simp[group,sum_filter,byRole,ite_mul,zero_mul]
lemma popSum(w:Vw)(G:Sched D.tests)(B:Rtd S)
  (K:ℕ)(r:F3)(f:B.Car->ℝ):
  ∑ l∈group (w.pop G B K) r,f l.val=∑ l∈lines w G B K r,f l:=by
 refine sum_bij (fun l _=>l.val) ?_ (fun _ _ _ _ he=>Subtype.ext he) ?_ (fun _ _=>rfl)
 ·intro l hl
  let⟨hl,hr⟩:=memGroup.mp hl
  exact memLines.mpr ⟨memPop.mp hl,hr⟩
 intro l hl
 let⟨hl,hr⟩:=memLines.mp hl
 exact⟨⟨l,(memAct.mp hl).1⟩,memGroup.mpr ⟨memPop.mpr hl,hr⟩,rfl⟩
lemma Surv.popLine(s:Surv P G F Y) (Z:B.Rte) (hv:P.Gen v)
  (r:F3) (hg:g∈attributes P v) {M:ℝ} {ψ:Pt->ℝ}
  (hψ:Cts ψ) (hs:Off ψ M) (hk:aperture P.A M<=K):
  LimF (fun i=>(∑ l∈group ((Y i).pop G B K) r,
   g l*along ψ (slp B D l) ((Y i).height P l))/(Y i).R)
   F (𝓝 (rate P r g*∫ z,ψ z)):=by
 obtain⟨f,hf,he⟩:=hg
 have heq (w:Vw):
   ∑ l∈group (w.pop G B K) r,g l*along ψ (slp B D l) (w.height P l) =
   ∑ l∈lines w G B K r,f r (P.feature v l)*along ψ (B.slp l) (w.off P l):=by
  refine Eq.trans ?_ (popSum w G B K r (fun l =>
   f r (P.feature v l)*along ψ (B.slp l) (w.off P l)))
  refine sumExt rfl fun l hl=>?_
  rw[he,(memGroup.mp hl).2]
  rfl
 simp_rw [heq,rtEq s.geo he]
 exact (by
  obtain⟨C,hC,hc⟩:=s.linesCnt Z K
  obtain⟨B₀,hB,hb⟩:=attrBd s.geo hv (hf r)
  refine closeLim (s.smpLim hv r (hf r) hψ hs hk) (C*B₀) fun ε he=>?_
  filter_upwards[s.integrate Z K hψ hs hk he,hc,s.pos] with i hi hci hr
  rw[←sub_div,abs_div,absOfPos (by positivity:0<((Y i).R:ℝ)),div_le_iff₀
   (by positivity:0<((Y i).R:ℝ))]
  refine(sumErr _ _ _ (B₀*ε) ?_).trans ?_
  ·intro l hl
   have h:=(memLines.mp hl).1
   rw[←mul_sub,abs_mul,absSubC]
   exact mul_le_mul (hb _ (memAct.mp h).1) (hi _ h) (absNN _) hB.le
  exact(mulLeR (hci r) (mul_pos hB he).le).trans_eq (by ring))
namespace Cut
variable(A:Cut P G)
variable{Y:ℕ->Vw}{ε:ℝ}{k:ℕ}{Q:ℕ->Lv B D->RP}
lemma groupMom(hY:∀i,(Y i).R=i) (hq:∀ᶠ n in U,A.Solves (Y n) v ε n k (Q n))
  (hz:A.Vanishes Y v Q) (r:F3) (hg:g∈attributes P v)
  {I:ℕ->Fset (Lv B D)} (hi:∀n,A.window (Y n)⊆I n) (p:Moment.Poly):
  LimF (fun n=>(∑ l∈group (I n) r,g l *
   Transverse.viaQ (Moment.wtd A.ρ p) (slp B D l) ((Y n).height P l) (Q n l)) /
   (Y n).R) U (𝓝 0):=by
 refine(hz _ (byRoleMem r hg) p).congr' ?_
 filter_upwards[hq] with n hn
 rw[hY,groupSum]
 unfold mom First.L
 congr 1
 refine sum_subset (hi n) fun l _ hl=>?_
 simp[hn.outside _ hl,Transverse.viaQ]
end Cut
namespace Cut
variable(A:Cut P G)
lemma fitsDisk:Transverse.Fits (Moment.disk A.ρ) 3:=by
 intro z hz
 have he:=Transverse.fitsDisk A.ρ z hz
 have hu:|A.ρ|<=2:=by nlinarith[A.upper,sq_abs A.ρ]
 linarith
end Cut
end
section
open Arrays
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def baseV(ν:ℕ->ℕ)(n:ℕ):Vw:=⟨0,n,ν n⟩
def zoom(P:B.Phys D)(w:Vw)(h:0<P.scale w.q w.R)
  (ho:P.origin w.q=0):Blowup S B.rAt (w.site P) B.slp where
 scale n:=P.blowup.scale n*P.scale w.q w.R
 positive n:=mul_pos (P.blowup.positive n) h
 shrink:=by simpa only[zero_mul] using P.blowup.shrink.mul_const (P.scale w.q w.R)
 origin:=P.blowup.origin
 horiz:=P.blowup.horiz
 vert:=P.blowup.vert
 z:=P.blowup.z
 i:=P.blowup.i
 site:=P.blowup.site
 lab:=P.blowup.lab
 sepSite:=P.blowup.sepSite
 sepLabel:=P.blowup.sepLabel
 thru:=P.blowup.thru
 loc p:=by
  rw[Vw.site,Phys.sclSite,ho,sub_zero]
  refine((P.blowup.loc p).const_smul (P.scale w.q w.R)⁻¹).congr' ?_
  refine .of_forall fun n=>?_
  ext <;> simp only[magnify,Prod.smul_fst,Prod.smul_snd,smEqMul,←div_eq_inv_mul,div_div]
 slp:=P.blowup.slp
namespace Cut
variable(A:Cut P G)
def blowup(w:Vw) (h:0<P.scale w.q w.R) (ho:P.origin w.q=0):
  Blowup S (A.role w) (A.X w) (A.m w):=
 (zoom P w h ho).restrict (Function.Embedding.subtype _) (Function.Embedding.subtype _)
  (A.role w) (fun _ _=>rfl)
lemma same(hs:0<P.scale w.q w.R){i j:A.keep w}
  (hm:A.m w i=A.m w j)(hh:A.h w i=A.h w j):
  P.offset i.val=P.offset j.val:=by
 change B.slp i.val=B.slp j.val at hm
 simp[Cut.h,Vw.off,Phys.sclOff,hm,div_left_inj' hs.ne',
  sub_left_inj,add_left_inj] at hh
 exact hh
def usedBy(W:Fset (A.mks w)):=W.biUnion fun p=>univ.image (A.role w p)
lemma memUsedBy{W:Fset (A.mks w)}{l:A.keep w}:l∈A.usedBy W↔∃p∈W,∃r,A.role w p r=l:=by simp only[usedBy,mem_biUnion,inImg,mem_univ,true_and]
lemma ltd(hs:0<P.scale w.q w.R) {W:Fset (A.mks w)} {M:ℕ}
  (hw:∀p∈W,∀r:F3,∀I:Fset B.Car,
   (I.filter fun l=>B.slp l=B.slp (B.rAt p.val r) ∧
    P.offset l=P.offset (B.rAt p.val r)).card<=M):
  Multiplicity (A.usedBy W) (A.m w) (A.h w) M:=by
 intro c d
 let T:=(A.usedBy W).filter fun l=>A.m w l=c∧A.h w l=d
 rcases T.eq_empty_or_nonempty with h|⟨j,hj⟩
 ·change T.card<=M
  rw[h,card_empty]
  exact Nat.zero_le _
 obtain⟨hj,hc,hd⟩:=memFilt.mp hj
 obtain⟨p,hp,r,rfl⟩:=A.memUsedBy.mp hj
 apply le_trans _ (hw p hp r (A.keep w))
 apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
 intro i hi
 obtain⟨_,hc',hd'⟩:=memFilt.mp hi
 have he:=hc'.trans hc.symm
 exact memFilt.mpr ⟨i.property,he,A.same hs he (hd'.trans hd.symm)⟩
end Cut
end
section
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
namespace Cut
variable(A:Cut P G){ν:ℕ->ℕ}{ε:ℝ}{k:ℕ}
  {Q H:ℕ->Lv B D->RP}{g:Lv B D->ℝ}
section
variable(s:Surv P G U (baseV ν))(Z:B.Rte)
include s Z
lemma polyFlgs
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
  (hH:∀ᶠ n in U,∀l,Transverse.Bdd 1 (H n l))
  {C:ℝ} (hc:0<=C) (hg:∀l,|g l|<=C) {f:Pt->ℝ}
  (hf:Cts f) (ho:∀z ∉ Moment.disk A.ρ,f z=0):
  LimF (fun n =>
   (∑ l∈A.window (baseV ν n),g l *
    Transverse.viaQ f (slp B D l) ((baseV ν n).height P l) (Q n l*H n l)) /
     (n:ℝ) -
    flagMean (baseV ν n) P A.K
     (fun l z=>g l*(f z*(Q n l*H n l).eval z.1))) U (𝓝 0):=by
 let⟨C₀,_,h₀⟩:=s.count Z A.K
 let M:=max C C₀
 apply toZero (M^2*9)
 intro η hη
 filter_upwards[hq,hH,h₀,s.pos,s.integrateProducts Z A.big hf (A.fitsDisk.off ho) hη]
  with n hn hu hv hp ht
 let w:=baseV ν n
 rw[flagMeanWtd w P A.K (A.window w) g
  (fun l z=>f z*(Q n l*H n l).eval z.1) (fun l hl z=>by simp[hn.outside l hl])]
 rw[mul_assoc (M^2)]
 exact Transverse.avgErr hp (hc.trans (leMaxL _ _)) ((Nat.cast_le.mpr ((cardLe (A.winSub w)).trans
   (popCard _ _ _ _))).trans (hv.trans
    (mulLeR (leMaxR _ _) (Nat.cast_nonneg _)))) (by positivity:0<=9*η)
  (fun l _=>(hg l).trans (leMaxL _ _))
  (fun l hl=>ht l.val (memPop.mp (A.winSub w hl)) _ _ (hn.bdd l) (hu l))
lemma momFlgs (hv:P.Gen v)
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
  (hg:g∈attributes P v) (p:Moment.Poly):
  LimF (fun n=>A.mom (baseV ν) Q g p n -
   flagMean (baseV ν n) P A.K
    (fun l z=>g l*Moment.wtd A.ρ p z*(Q n l).eval z.1)) U (𝓝 0):=by
 obtain⟨C,hC,hg'⟩:=attributeBd s.geo hv hg
 simpa[mom,First.L,mul_one,mul_assoc] using
  A.polyFlgs (H:=fun _ _=>1) s Z hq (.of_forall fun _ _=>Transverse.Bdd.one le_rfl) hC.le hg'
   (Moment.contWtd A.ρ p) (fun _ hz=>Moment.wtdOff p hz)
lemma energyFlgs
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n)):
  LimF (fun n =>
   (∑ l∈A.window (baseV ν n),
    Transverse.viaQ (Moment.weight A.ρ) (slp B D l)
     ((baseV ν n).height P l) ((Q n l)^2))/(n:ℝ) -
    flagMean (baseV ν n) P A.K
     (fun l z=>Moment.weight A.ρ z*((Q n l).eval z.1)^2)) U (𝓝 0):=by
 simpa[one_mul,sq,Polynomial.eval_mul] using
  A.polyFlgs (g:=fun _=>1) (H:=Q) s Z hq
   (hq.mono fun _ hn=>hn.bdd) zero_le_one (fun _=>by simp)
   (Moment.contWt A.ρ) (fun _ hz=>max_eq_left (le_of_not_gt hz))
lemma energyLo(he:0<ε)
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n)):
  ∀ᶠ n in U,ε/2<=flagMean (baseV ν n) P A.K
   (fun l z=>Moment.weight A.ρ z*((Q n l).eval z.1)^2):=by
 filter_upwards[hq,s.pos,(A.energyFlgs s Z hq).eventually (gt_mem_nhds (half_pos he))]
  with n hn hp hh
 linarith[((le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr hn.energy),hh]
end
end Cut
end
section
open Arrays
section
def cutoff(z:Pt):ℝ:=max 0 (min 1 (4-‖z‖))
def kernel:Pt->ℝ:=Moment.weight 1
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{α:Type*}
def front(P:B.Phys D)(n:ℕ)(p:Idx):=cutoff (P.sclRank 0 n p)
def micro(P:B.Phys D)(x:Τ)(p:Idx):=kernel (P.sclRank x.2.2 x.1 p)
def largeSum(P:B.Phys D)(loc:α->Idx)(W:ℕ->Fset α)
  (f:ℕ->α->ℝ)(n:ℕ):=(∑ i∈W n,front P n (loc i)*f n i)/(n:ℝ)^2
def locSum(P:B.Phys D)(loc:α->Idx)(V:Τ->Fset α)
  (f:ℕ->α->ℝ)(x:Τ):=(∑ i∈V x,micro P x (loc i)*f x.2.1 i)/(x.1:ℝ)^2
structure Mass(P:B.Phys D) (J:ℕ) (loc:α->Idx)
  (W:ℕ->Fset α) (V:Τ->Fset α) (b:α->ℝ) (c:ℝ):Prop where
 positive:∀ᶠ n in U,∀i∈W n,0<=b i
 bdd:∃C:ℝ,0<C∧∀ᶠ n in U,(∑ i∈W n,b i)<=C*(n:ℝ)^2
 included:∀ᶠ x in typ J,V x⊆W x.2.1
 large:LimF (largeSum P loc W (fun _=>b)) U (𝓝 (c*∫ z,cutoff z))
 small:LimF (locSum P loc V (fun _=>b)) (typ J) (𝓝 (c*∫ z,kernel z))
structure Approx(P:B.Phys D) (J:ℕ) (loc:α->Idx)
  (W:ℕ->Fset α) (V:Τ->Fset α) (b:α->ℝ)
  (f:ℕ->α->ℝ) (m:Τ->ℝ):Prop where
 bdd:∃C:ℝ,0<C∧(∀x,|m x|<=C)∧∀ᶠ n in U,∀i∈W n,|f n i|<=C*b i
 small:LimF (fun x=>locSum P loc V f x-m x*∫ z,kernel z) (typ J) (𝓝 0)
def nested:Filter (ℕ×ℕ):=(atTop:Filter ℕ).curry U
def mean(P:B.Phys D)(J:ℕ)(m:Τ->ℝ)(b:ℕ×ℕ):=amount 0 b.2 J (fun q=>front P b.2 q*m (b.1,b.2,q))/jac P.A
def mvng(ν:ℕ->ℕ)(x:Τ):Vw:=⟨x.2.2,x.1,ν x.1⟩
end
open Moment
lemma contCutoff:Cts cutoff:=by unfold cutoff;fun_prop
lemma offCutoff:Off cutoff 4:=by
 intro z hz
 rw[cutoff,max_eq_left]
 exact(min_le_right _ _).trans (sub_nonpos.mpr hz)
lemma cutoffOne{z:Pt}(hz:‖z‖<=3):cutoff z=1:=by rw[cutoff,min_eq_left (by linarith:1<=4-‖z‖),max_eq_right zero_le_one]
lemma cutoffNn(z:Pt):0<=cutoff z:=leMaxL _ _
lemma cutoffLe(z:Pt):cutoff z<=1:=max_le zero_le_one (min_le_left _ _)
lemma contKer:Cts kernel:=contWt 1
lemma kerNn(z:Pt):0<=kernel z:=weight_nonneg _ _
lemma offKer:Off kernel 1:=by
 intro z hz
 rw[kernel,weight,max_eq_left]
 have h:‖z‖^2<=z.1^2+z.2^2:=normSqLe z
 nlinarith
lemma wtOff{ρ:ℝ}{z:Pt}(hz:z∉disk ρ):weight ρ z=0:=max_eq_left (le_of_not_gt hz)
def signal(ρ:ℝ)(q:RP)(z:Pt):=Real.sqrt (weight ρ z)*q.eval z.1
lemma signalOff{ρ:ℝ}{z:Pt}(q:RP)(hz:z∉disk ρ):signal ρ q z=0:=by rw[signal,wtOff hz,Real.sqrt_zero,zero_mul]
lemma signalSq(ρ:ℝ)(q:RP)(z:Pt):signal ρ q z^2=weight ρ z*(q.eval z.1)^2:=by rw[signal,mul_pow,Real.sq_sqrt (weight_nonneg _ _)]
def packed(ρ:ℝ)(b:Transverse.Coeffs 1)(z:Pt):=Real.sqrt (weight ρ z)*Transverse.polyval b z.1
lemma packedEq(ρ:ℝ){q:RP}(h:Transverse.Bdd 1 q):
  packed ρ h.pack=signal ρ q:=by
 funext z
 rw[packed,h.eval,signal]
lemma contPacked(ρ:ℝ):Cts (Function.uncurry (packed ρ)):=
 ((contWt ρ).comp continuous_snd).sqrt.mul
  ((Transverse.contPolyval 1).comp
   (f:=fun z:Transverse.Coeffs 1 × Pt=>(z.1,z.2.1)) (by fun_prop))
lemma offPacked(ρ:ℝ) (b:Transverse.Coeffs 1):Off (packed ρ b) (|ρ|+1):=by
 apply(Transverse.fitsDisk ρ).off
 intro z hz
 rw[packed,wtOff hz,Real.sqrt_zero,zero_mul]
lemma signalBd(ρ:ℝ):∃C:ℝ,0<C∧∀q:RP,
  Transverse.Bdd 1 q->∀z,|signal ρ q z|<=C:=by
 obtain⟨C,hC⟩:=(isCompact_univ (X:=Transverse.Coeffs 1) |>.prod
  (isCompact_closedBall (0:Pt) (|ρ|+1))).exists_bound_of_continuousOn
  (contPacked ρ).continuousOn
 refine⟨max 1 C,zero_lt_one.trans_le (leMaxL _ _),fun q h z=>?_⟩
 rw[←packedEq _ h]
 rcases le_total ‖z‖ (|ρ|+1) with hz|hz
 ·exact(hC (h.pack,z) ⟨Set.mem_univ _,by rwa[Metric.mem_closedBall,dist_zero_right]⟩).trans
   (leMaxR _ _)
 rw[offPacked _ _ _ hz,abs_zero]
 exact zero_le_one.trans (leMaxL _ _)
lemma signalClose(ρ:ℝ) {ε:ℝ} (he:0<ε):
  ∃η:ℝ,0<η∧∀q:RP,Transverse.Bdd 1 q ->
   ∀x y,dist x y<=η->|signal ρ q x-signal ρ q y|<=ε:=by
 obtain⟨δ,hd,hδ⟩:=Metric.uniformContinuous_iff.mp
  (Transverse.uniformFam (contPacked ρ) (offPacked ρ)) ε he
 refine⟨δ/2,half_pos hd,fun q h x y hxy=>?_⟩
 rw[←packedEq _ h,←Real.dist_eq]
 exact(hδ (a:=(h.pack,x)) (b:=(h.pack,y)) (by
  rw[Prod.dist_eq,dist_self];exact max_lt hd (hxy.trans_lt (half_lt_self hd)))).le
end
section
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ι:Type*}{F:Filter ι}{Y:ι->Vw}{N:ℕ}{ν η:ℕ->ℕ}
  {Q:ℕ->Lv B D->RP}{θ:Τ->Fin d->ℝ}
  {C ε:ℝ}{k:ℕ}{g:Lv B D->ℝ}
abbrev LiveFlag(B:Rtd S)(D:S.Data):={i:B.Inc // B.live D (B.carrier i)}
def flagLoc(i:LiveFlag B D):Idx:=i.val.1.val
def flagLab(i:LiveFlag B D):Lv B D:=⟨B.carrier i.val,i.property⟩
def flagBas(P:B.Phys D)(i:LiveFlag B D):=P.spd (B.carrier i.val)
def flagSet(w:Vw)(B:Rtd S)(D:S.Data)(K:ℕ):Fset (LiveFlag B D):=Finset.subtype (fun i:B.Inc=>B.live D (B.carrier i))
  (w.nodes B K ×ˢ univ)
def largeFlgs(B:Rtd S)(D:S.Data)(N n:ℕ):Fset (LiveFlag B D):=flagSet (baseV id n) B D N
def locFlgs(B:Rtd S)(D:S.Data)(K:ℕ)(x:Τ):Fset (LiveFlag B D):=flagSet (mvng id x) B D K
lemma memFlagSet{i:LiveFlag B D}:i∈flagSet w B D K↔flagLoc i∈box w.q (K*w.R):=by simp[flagSet,mem_subtype,mem_product,mem_univ,and_true,memNodes,flagLoc]
lemma sumFlagSet(w:Vw)(B:Rtd S)(D:S.Data)(K:ℕ)
  (f:LiveFlag B D->ℝ):
  ∑ i∈flagSet w B D K,f i =
   ∑ p∈w.nodes B K,∑ r:F3,
    if h:B.live D (B.rAt p r) then f ⟨(p,r),h⟩ else 0:=by
 let t (i:B.Inc):=if h:B.live D (B.carrier i) then f ⟨i,h⟩ else 0
 have he (i:LiveFlag B D):f i=t i.val:=by simp[t,i.property]
 simp_rw [he]
 rw[flagSet,sum_subtype_eq_sum_filter,sum_filter,sum_product]
 refine sumExt rfl fun p _=>sumExt rfl fun r _=>?_
 unfold t
 change(if B.live D (B.rAt p r) then _ else _)=_
 split_ifs <;> rfl
def FlagFit(A:Cut P G) (v:B.Decor d) (ν:ℕ->ℕ)
  (Q:ℕ->Lv B D->RP) (θ:Τ->Fin d->ℝ) (J K:ℕ):Prop:=
 ∀e:ℝ,0<e->∀ᶠ x in typ J,∀p:B.Nd,p.val∈box x.2.2 (K*x.1) ->
  ∀r:F3,∀hl:B.live D (B.rAt p r),
   |signal A.ρ (Q x.2.1 ⟨_,hl⟩) ((baseV ν x.2.1).pos P p) -
    First.dot (vec D v) (θ x) ⟨_,hl⟩|<=e
def flagRank(w:Vw)(P:B.Phys D)(i:LiveFlag B D):Pt:=w.pos P i.val.1
def flagSignal(ρ:ℝ) (P:B.Phys D) (ν:ℕ->ℕ)
  (Q:ℕ->Lv B D->RP) (n:ℕ) (i:LiveFlag B D):ℝ:=
 signal ρ (Q n (flagLab i)) (flagRank (baseV ν n) P i)
def momFac(ρ:ℝ)(p:Moment.Poly)(z:Pt):=Real.sqrt (Moment.weight ρ z)*Moment.value p z
namespace Cut
variable(A:Cut P G)
def momVal(ν:ℕ->ℕ)(Q:ℕ->Lv B D->RP)
  (g:Lv B D->ℝ)(p:Moment.Poly)(n:ℕ)(i:LiveFlag B D):=flagBas P i*(g (flagLab i)*momFac A.ρ p (flagRank (baseV ν n) P i) *
  flagSignal A.ρ P ν Q n i)
def energyVal(ν:ℕ->ℕ)(Q:ℕ->Lv B D->RP)
  (n:ℕ)(i:LiveFlag B D):=flagBas P i*flagSignal A.ρ P ν Q n i^2
lemma largeVals(ν:ℕ->ℕ) (n:ℕ) (u:Lv B D->Pt->ℝ)
  (hu:∀l z,z ∉ Moment.disk A.ρ->u l z=0):
  (∑ i∈largeFlgs B D A.K n,front P n (flagLoc i) *
   (flagBas P i*u (flagLab i) (flagRank (baseV ν n) P i)))/(n:ℝ)^2 =
   flagMean (baseV ν n) P A.K u:=by
 rw[largeFlgs,sumFlagSet,flagMean]
 congr 1
 refine sumExt rfl fun p _=>sumExt rfl fun r _=>?_
 split
 next hl =>
  let z:=(baseV ν n).pos P p
  let l:Lv B D:=⟨B.rAt p r,hl⟩
  change cutoff z*(P.spd l.val*u l z)=P.spd l.val*u l z
  by_cases hz:z∈Moment.disk A.ρ
  ·rw[cutoffOne (A.fitsDisk _ hz).le,one_mul]
  rw[hu l z hz,mul_zero,mul_zero]
 rfl
lemma largeMom(ν:ℕ->ℕ) (Q:ℕ->Lv B D->RP)
  (g:Lv B D->ℝ) (p:Moment.Poly) (n:ℕ):
  largeSum P flagLoc (largeFlgs B D A.K) (A.momVal ν Q g p) n =
   flagMean (baseV ν n) P A.K
    (fun l z=>g l*Moment.wtd A.ρ p z*(Q n l).eval z.1):=by
 have he (l:Lv B D) (z:Pt):
   g l*momFac A.ρ p z*signal A.ρ (Q n l) z =
    g l*Moment.wtd A.ρ p z*(Q n l).eval z.1:=by
  unfold momFac signal Moment.wtd
  conv_rhs=>rw[←Real.sq_sqrt (Moment.weight_nonneg A.ρ z)]
  ring
 simp[largeSum,momVal,flagSignal,he]
 exact A.largeVals ν n (fun l z=>g l*Moment.wtd A.ρ p z*(Q n l).eval z.1)
  (fun l z hz=>by rw[Moment.wtdOff p hz,mul_zero,zero_mul])
lemma largeEnergy(ν:ℕ->ℕ) (Q:ℕ->Lv B D->RP) (n:ℕ):
  largeSum P flagLoc (largeFlgs B D A.K) (A.energyVal ν Q) n =
   flagMean (baseV ν n) P A.K
    (fun l z=>Moment.weight A.ρ z*((Q n l).eval z.1)^2):=by
 simp[largeSum,energyVal,flagSignal,signalSq]
 exact A.largeVals ν n (fun l z=>Moment.weight A.ρ z*((Q n l).eval z.1)^2)
  (fun l z hz=>by rw[wtOff hz,zero_mul])
end Cut
end
section
open Arrays
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
section
namespace Cut
variable(A:Cut P G)
def field(ν:ℕ->ℕ) (Q:ℕ->Lv B D->RP)
  (n:ℕ) (p:B.Nd) (r:F3):ℝ:=
 if h:B.live D (B.rAt p r) then
  signal A.ρ (Q n ⟨_,h⟩) ((baseV ν n).site P p)
 else 0
lemma fldBd(hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n)):
  ∃M:ℝ,0<M∧∀ᶠ n in U,∀p r,|A.field ν Q n p r|<=M:=by
 obtain⟨M,hM,hm⟩:=signalBd A.ρ
 refine⟨M,hM,?_⟩
 filter_upwards[hq] with n hn
 intro p r
 unfold field
 split
 ·exact hm _ (hn.bdd _) _
 exact abs_zero.trans_le hM.le
lemma fldLab{n:ℕ} {p:B.Nd} {r:F3} (hl:B.live D (B.rAt p r)):
  A.field ν Q n p r=signal A.ρ (Q n ⟨_,hl⟩) ((baseV ν n).site P p):=dif_pos hl
lemma fldDet{n:ℕ} (hq:A.Solves (baseV ν n) v ε n k (Q n))
  {p:B.Nd} (hp:p∈(baseV ν n).nodes B A.K)
  (hc:B.sel D p) (h:p ∉ A.lost (baseV ν n)):
  detTest (B.slp∘B.rAt p) (A.field ν Q n p)=0:=by
 let w:=baseV ν n
 by_cases ho:w.site P p∈Moment.disk A.ρ
 ·have hd:len2 (w.site P p)<A.ρ^2:=by
   unfold len2
   change 0<A.ρ^2-(w.site P p).1^2-(w.site P p).2^2 at ho
   linarith only[ho]
  let e:A.mks w:=⟨p,A.marked hp hd h hc⟩
  let c:=Real.sqrt (Moment.weight A.ρ (w.site P p))
  have he:A.field ν Q n p=c •
    (fun r=>(Q n (A.liveRoles w e r)).eval (A.X w e).1):=by
   funext r
   rw[A.fldLab (P.good.selLive hc r)]
   rfl
  rw[he,map_smul]
  exact(congrArg (c•·) (hq.compatible e)).trans (smul_zero _)
 rw[(show A.field ν Q n p=0 from by
  funext r
  rw[Pi.zero_apply,field]
  split
  ·exact signalOff _ ho
  rfl),map_zero]
end Cut
end
section
lemma rankDist(P:B.Phys D) (n:ℕ) {p q:Idx} {t:ℕ}
  (h:p∈box q t):
  dist (P.sclRank 0 n p) (P.sclRank 0 n q)<=‖P.A.toContinuousLinearMap‖*t/n:=by
 rw[dist_eq_norm,Phys.sclRank,Phys.sclRank,←smul_sub,←map_sub,←idxRealSub,
  subSubR,norm_smul,Real.norm_eq_abs,absOfNN (by positivity:0<=(n:ℝ)⁻¹),
  ←div_eq_inv_mul]
 exact divLeR ((P.A.toContinuousLinearMap.le_opNorm _).trans
  (mulLeL (idxLe.mpr h) (norm_nonneg _))) (Nat.cast_nonneg _)
lemma Surv.nearby(s:Surv P G U (baseV ν)) (K t:ℕ) {e:ℝ} (he:0<e):
  ∀ᶠ n in U,∀p∈(baseV ν n).nodes B K,∀u∈(baseV ν n).nodes B K,
   p.val∈box u.val (t+t)->dist ((baseV ν n).site P p) ((baseV ν n).site P u)<=e:=by
 have hd:0<e/3:=by positivity
 filter_upwards[s.close K hd,((natLim.const_div_atTop _).mono_left ULe).eventually (gt_mem_nhds hd)] with n hn he'
 intro p hp u hu hx
 let w:=baseV ν n
 exact(dist_triangle _ (w.pos P p) _).trans ((add_le_add (hn p hp)
  ((dist_triangle _ (w.pos P u) _).trans
   (add_le_add ((rankDist P n hx).trans (le_of_lt he')) ((dist_comm _ _).trans_le (hn u hu))))).trans_eq (by ring))
end
end
section
lemma kerPos:0<∫ z,kernel z:=
 contKer.integral_pos_of_hasCompactSupport_nonneg_nonzero offKer.compact
  kerNn (x:=0) (by norm_num[kernel,Moment.weight])
lemma nestedLoc:LimF Prod.fst nested atTop:=tendsto_def.mpr fun _ h=>eventually_curry_iff.mpr (by
  filter_upwards[h] with i hi
  exact .of_forall fun _=>hi)
lemma nestedGlobal:LimF Prod.snd nested U:=tendsto_def.mpr fun _ h=>eventually_curry_iff.mpr (.of_forall fun _=>h)
lemma nestedEx{u:ℕ×ℕ->Prop}(hu:∀ᶠ b in nested,u b):∃b,u b:=by
 let⟨i,hi⟩:=(eventually_curry_iff.mp hu).exists
 let⟨j,hj⟩:=hi.exists
 exact⟨(i,j),hj⟩
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def κ(P:B.Phys D):=jac P.A*∫ z,kernel z
lemma κPos(P:B.Phys D):0<κ P:=mul_pos (jacPos _) kerPos
def massAt(P:B.Phys D)(t:ℕ):=(∑ q∈box 0 (aperture P.A 1*t),kernel (P.sclRank 0 t q))/(t:ℝ)^2
lemma latIntegral(P:B.Phys D) {φ:Pt->ℝ} (hc:Cts φ)
  {r:ℝ} (hs:Off φ r) (hj:aperture P.A r<=J):
  LimF (fun R:ℕ=>(∑ q∈box 0 (J*R),φ (P.sclRank 0 R q))/(R:ℝ)^2)
   atTop (𝓝 (jac P.A*∫ z,φ z)):=by
 have hh:=sqLim J (hc.comp P.A.continuous) (hs.frame P.A hj)
 simp[Function.comp_apply,map_smul] at hh
 rw[integralFrame _ hc] at hh
 simpa[Phys.sclRank,sub_zero] using hh
lemma massLim(P:B.Phys D):LimF (massAt P) atTop (𝓝 (κ P)):=latIntegral P contKer offKer le_rfl
lemma meanConst(P:B.Phys D)(hj:aperture P.A 4<=J)(c:ℝ):
  LimF (mean P J (fun _=>c)) nested (𝓝 (c*∫ z,cutoff z)):=by
 have h:=((((latIntegral P contCutoff offCutoff hj).mono_left ULe).comp
  nestedGlobal).mul_const c).div_const (jac P.A)
 rw[show jac P.A*(∫ z,cutoff z)*c/jac P.A=c*∫ z,cutoff z by
  have:=jacPos P.A
  field_simp] at h
 exact h.congr fun i=>by simp[mean,amount,front,←sum_mul,div_mul_eq_mul_div,
  Function.comp_apply]
lemma microBox{x:Τ}{p:Idx}(h:0<x.1)(hm:micro P x p≠0):p∈box x.2.2 (aperture P.A 1*x.1):=sclRankLe h (le_of_not_gt fun he=>hm (offKer _ he.le))
lemma globalDifference{x:Τ} {p:Idx} (h:0<x.1) (hm:micro P x p≠0):
  dist (P.sclRank 0 x.2.1 p) (P.sclRank 0 x.2.1 x.2.2)<=(x.1:ℝ)/x.2.1:=by
 rw[dist_eq_norm]
 have he:P.sclRank 0 x.2.1 p-P.sclRank 0 x.2.1 x.2.2 =
   ((x.1:ℝ)/x.2.1)•P.sclRank x.2.2 x.1 p:=by
  rw[Phys.sclRank,Phys.sclRank,Phys.sclRank,←smul_sub,←map_sub,
   ←idxRealSub,subSubR,smul_smul,div_mul_eq_mul_div,
   mul_inv_cancel₀ (by positivity:(x.1:ℝ)≠0),one_div]
 rw[he,norm_smul,Real.norm_eq_abs,absOfNN (by positivity:0<=(x.1:ℝ)/x.2.1)]
 exact mul_le_of_le_one_right (by positivity) (le_of_not_gt fun he=>hm (offKer _ he.le))
end
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{α:Type*}{loc:α->Idx}{W:ℕ->Fset α}{V:Τ->Fset α}
  {b:α->ℝ}{c:ℝ}{f:ℕ->α->ℝ}{m:Τ->ℝ}
def covered(P:B.Phys D) (loc:α->Idx) (W:ℕ->Fset α)
  (f:ℕ->α->ℝ):=
 locSum P loc (fun x=>W x.2.1) (fun n i=>front P n (loc i)*f n i)
def volumeMean(J:ℕ)(u:Τ->ℝ)(b:ℕ×ℕ):=amount 0 b.2 J fun q=>u (b.1,b.2,q)
lemma covNn{t n:ℕ} (h:∀i∈W n,0<=f n i) (q:Idx):
  0<=covered P loc W f (t,n,q):=
 div_nonneg (sum_nonneg fun _ hi=>mulNN (kerNn _)
  (mulNN (cutoffNn _) (h _ hi))) (sqNN _)
lemma microSum(P:B.Phys D)(S:Fset Idx)(p:Idx){t:ℕ}(n:ℕ)
  (ht:0<t):
  (∑ q∈S,micro P (t,n,q) p)/(t:ℝ)^2<=massAt P t:=by
 let V:=S.filter fun q=>micro P (t,n,q) p≠0
 have he:∑ q∈S,micro P (t,n,q) p =
   ∑ i∈V.image (fun q=>p-q),kernel (P.sclRank 0 t i):=by
  rw[sum_image]
  ·have hq:(fun q=>kernel (P.sclRank 0 t (p-q)))=fun q=>micro P (t,n,q) p:=
    funext fun _=>by simp[Phys.sclRank,sub_zero,micro]
   rw[hq]
   exact(sum_subset (show V⊆S from filter_subset _ _) fun i hi hh =>
    Classical.byContradiction fun hn=>hh (memFilt.mpr ⟨hi,hn⟩)).symm
  exact fun _ _ _ _ hh=>sub_right_inj.mp hh
 rw[he]
 apply divLeR _ (sqNN _)
 apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>kerNn _)
 intro i hi
 obtain⟨q,hq,rfl⟩:=inImg.mp hi
 rw[←idxLe,sub_zero,idxLe]
 exact microBox (x:=(t,n,q)) ht (memFilt.mp hq).2
lemma coverLe{t n:ℕ} (ht:0 < t) (h:∀i ∈ W n,0 <= f n i):
  volumeMean J (covered P loc W f) (t,n) <= massAt P t * largeSum P loc W f n:=by
 unfold volumeMean amount covered locSum largeSum
 dsimp only
 rw[←mul_div_assoc]
 apply divLeR _ (sqNN _)
 rw[←sum_div,sum_comm,sum_div,mul_sum]
 apply sumLe
 intro i hi
 rw[←sum_mul,←div_mul_eq_mul_div]
 exact mulLeR (microSum P _ _ n ht)
  (mulNN (cutoffNn _) (h i hi))
lemma coverLo{x:Τ} {δ:ℝ}
  (h:∀i ∈ W x.2.1,0 <= f x.2.1 i) (hv:V x ⊆ W x.2.1)
  (he:∀p,micro P x p≠0 -> |front P x.2.1 p - front P x.2.1 x.2.2| <= δ):
  (front P x.2.1 x.2.2 - δ) * locSum P loc V f x <= covered P loc W f x:=by
 unfold covered locSum
 rw[←mul_div_assoc]
 apply divLeR _ (sqNN _)
 rw[mul_sum]
 apply le_trans _ (sum_le_sum_of_subset_of_nonneg hv
  (fun i hi _ => mulNN (kerNn _) (mulNN (cutoffNn _) (h i hi))))
 apply sumLe
 intro i hi
 change _ <= micro P x (loc i)*(front P x.2.1 (loc i)*f x.2.1 i)
 rw[mul_left_comm]
 by_cases hn:micro P x (loc i)=0
 ·rw[hn,zero_mul,zero_mul]
 exact mulLeL (mulLeR
  (by linarith[(abs_le.mp (he (loc i) hn)).1]) (h i (hv hi))) (kerNn _)
end
section
lemma epsBd{ε:ℝ}(h:0<ε)(C:ℝ):
  ∃η:ℝ,0<η∧C*η<=ε:=by
 refine⟨ε/(|C|+1),by positivity,?_⟩
 exact(mulLeR ((le_abs_self C).trans (lt_add_one _).le)
  (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
lemma volumeUp{J:ℕ} {u w:Τ->ℝ} {C:ℝ} (hc:0<=C)
  (hu:∀x,u x<=C) (hw:∀ᶠ n in U,∀t q,0<=w (t,n,q))
  (h:∀e:ℝ,0<e->∀ᶠ x in typ J,u x<=w x+e):
  ∀ε:ℝ,0<ε->∀ᶠ b in nested,volumeMean J u b<=volumeMean J w b+ε:=by
 intro ε he
 obtain⟨e,he',hh⟩:=epsBd he (cap J+C)
 have hh':∀ᶠ b in nested,
   (((box 0 (J*b.2)).filter (fun q=>¬u (b.1,b.2,q)<=w (b.1,b.2,q)+e)).card:ℝ) <
    e*(b.2:ℝ)^2:=eventually_curry_iff.mpr (evtTyp.mp (h e he') e he')
 filter_upwards[hh',nestedGlobal.eventually hw,
  nestedGlobal.eventually ((evGt 0).filter_mono ULe)] with b he'' hw hn
 unfold volumeMean amount
 rw[←sub_le_iff_le_add',←sub_div,div_le_iff₀ (by positivity:0<(b.2:ℝ)^2)]
 have hs:=by
  have h (i):(fun q=>u (b.1,b.2,q)) i<=(fun q=>w (b.1,b.2,q)) i+e+(if ¬(fun q=>u (b.1,b.2,q)) i<=(fun q=>w (b.1,b.2,q)) i+e then C else 0):=by
   by_cases h:(fun q=>u (b.1,b.2,q)) i<=(fun q=>w (b.1,b.2,q)) i+e
   ·rw[if_neg (not_not.mpr h),add_zero]
    exact h
   rw[if_pos h]
   exact((fun _=>hu _) i).trans (leAddNNL (add_nonneg ((hw b.1) i) he'.le))
  have hs:=sumLe (s:=(box 0 (J*b.2))) (fun i _=>h i)
  simpa only[sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] using hs
 have ht:=mulLeR (boxCardLe J hn 0) he'.le
 have ht':=mulLeR he''.le hc
 linarith only[hs,ht,ht',mulLeR hh (sqNN (b.2:ℝ))]
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
lemma nestedTyp(J:ℕ){p:ℕ×ℕ->Prop}(hp:∀ᶠ b in nested,p b):
  ∀ᶠ x in typ J,p (x.1,x.2.1):=by
 refine evtTyp.mpr fun ε he=>?_
 filter_upwards[eventually_curry_iff.mp hp] with t ht
 filter_upwards[ht,(evGt 0).filter_mono ULe] with n hn hn'
 simp only[hn,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
 positivity
lemma typScl(J:ℕ):
  LimF (fun x:Τ=>(x.1:ℝ)/x.2.1) (typ J) (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun ε he=>?_
 exact nestedTyp J (p:=fun b=>dist ((b.1:ℝ)/b.2) 0<ε)
  (Metric.tendsto_nhds.mp (Tendsto.curry (f:=fun i j:ℕ=>(i:ℝ)/j) (.of_forall fun _ =>
    (natLim.const_div_atTop _).mono_left ULe)) ε he)
lemma typCutoff(P:B.Phys D)(J:ℕ){e:ℝ}(he:0<e):
  ∀ᶠ x in typ J,∀p:Idx,micro P x p≠0 ->
   |front P x.2.1 p-front P x.2.1 x.2.2|<=e:=by
 obtain⟨δ,hd,hδ⟩:=Metric.uniformContinuous_iff.mp
  (offCutoff.compact.uniformContinuous_of_continuous contCutoff) e he
 filter_upwards[(typScl J).eventually (gt_mem_nhds hd),
  (typLoc J).eventually (evGt 0)] with x he ht
 intro p hp
 rw[←Real.dist_eq]
 exact(hδ ((globalDifference ht hp).trans_lt he)).le
end
section
open Rtd
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{α:Type*}{loc:α->Idx}{W:ℕ->Fset α}{V:Τ->Fset α}
  {b:α->ℝ}{c:ℝ}{f:ℕ->α->ℝ}{m:Τ->ℝ}
def target(P:B.Phys D)(m:Τ->ℝ)(x:Τ):=front P x.2.1 x.2.2*(m x*∫ z,kernel z)
lemma targetMean(P:B.Phys D)(m:Τ->ℝ)(J:ℕ)(b:ℕ×ℕ):
  volumeMean J (target P m) b=κ P*mean P J m b:=by
 simp[volumeMean,mean,amount,target,←mul_assoc,←sum_mul,κ]
 have:=jacPos P.A
 field_simp
lemma targetBd{C:ℝ} (hc:0<=C) (hm:∀x,m x<=C) (x:Τ):
  target P m x<=C*∫ z,kernel z:=
 (mulLeL (mulLeR (hm x) kerPos.le)
  (cutoffNn _)).trans (mul_le_of_le_one_left (mulNN hc kerPos.le) (cutoffLe _))
lemma targetLo{C:ℝ} (hm:∀x,m x<=C)
  (hb:∀ᶠ n in U,∀i∈W n,0<=f n i)
  (hi:∀ᶠ x in typ J,V x⊆W x.2.1)
  (hl:LimF (fun x=>locSum P loc V f x-m x*∫ z,kernel z) (typ J) (𝓝 0))
  {e:ℝ} (he:0<e):
  ∀ᶠ x in typ J,target P m x<=covered P loc W f x+e:=by
 have⟨d,hd,hd'⟩:=epsBd (half_pos he) (C*(∫ z,kernel z)+e/2)
 filter_upwards[hi,(typGlobal J).eventually hb,typCutoff P J hd,
  Metric.tendsto_nhds.mp hl (e/2) (half_pos he)] with x hv hf hu h
 rw[Real.dist_eq,sub_zero] at h
 have⟨h₁,h₂⟩:=abs_lt.mp h
 have hc:=coverLo (loc:=loc) hf hv hu
 let k:=front P x.2.1 x.2.2
 have hk:0<=k:=cutoffNn _
 have hk':k<=1:=cutoffLe _
 have hs:locSum P loc V f x<=C*(∫ z,kernel z)+e/2:=by
  linarith only[h₂,mulLeR (hm x) kerPos.le]
 change(k-d)*_<=_ at hc
 change k*_<=_
 linarith only[mulLeL h₁.le hk,(mul_le_of_le_one_left (half_pos he).le hk'),
  (mulLeR hs hd.le).trans hd',hc]
lemma majorize{C:ℝ} (hc:0 <= C) (hm:∀x,m x <= C)
  (hb:∀ᶠ n in U,∀i ∈ W n,0 <= f n i)
  (hi:∀ᶠ x in typ J,V x ⊆ W x.2.1)
  (hl:LimF (fun x => locSum P loc V f x - m x * ∫ z,kernel z) (typ J) (𝓝 0))
  {ε:ℝ} (he:0 < ε):
  ∀ᶠ b in nested,κ P * mean P J m b <= massAt P b.1 * largeSum P loc W f b.2 + ε:=by
 filter_upwards[(volumeUp (mulNN hc kerPos.le)
  (targetBd (P:=P) hc hm) (w:=covered P loc W f)
  (hb.mono fun _ h _ => covNn h) (fun _ => targetLo hm hb hi hl) ε he),nestedGlobal.eventually hb,
  nestedLoc.eventually (evGt 0)] with b hm' hb' ht
 rw[targetMean] at hm'
 exact hm'.trans (add_le_add (coverLe ht hb') le_rfl)
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{α:Type*}{loc:α->Idx}{W:ℕ->Fset α}{V:Τ->Fset α}
  {b:α->ℝ}{c:ℝ}{f:ℕ->α->ℝ}{m:Τ->ℝ}
lemma meanLin(P:B.Phys D)(J:ℕ)(u v:Τ->ℝ)(C z:ℝ)(n:ℕ×ℕ):mean P J (fun x=>C*u x+z*v x) n=C*mean P J u n+z*mean P J v n:=by simp[mean,amount,mul_add,mul_left_comm (front P _ _) C,mul_left_comm (front P _ _) z,
  sum_add_distrib,←mul_sum,add_div,mul_div_assoc]
lemma largeLin(P:B.Phys D)(loc:α->Idx)(W:ℕ->Fset α)
  (u v:ℕ->α->ℝ)(C z:ℝ)(n:ℕ):largeSum P loc W (fun n i=>C*u n i+z*v n i) n =
   C*largeSum P loc W u n+z*largeSum P loc W v n:=by simp[largeSum,mul_add,mul_left_comm (front P _ _) C,mul_left_comm (front P _ _) z,
  sum_add_distrib,←mul_sum,add_div,mul_div_assoc]
lemma locLin(P:B.Phys D)(loc:α->Idx)(V:Τ->Fset α)
  (u v:ℕ->α->ℝ)(C z:ℝ)(x:Τ):locSum P loc V (fun n i=>C*u n i+z*v n i) x =
   C*locSum P loc V u x+z*locSum P loc V v x:=by simp[locSum,mul_add,mul_left_comm (micro P _ _) C,mul_left_comm (micro P _ _) z,
  sum_add_distrib,←mul_sum,add_div,mul_div_assoc]
lemma Mass.dominate(h:Mass P J loc W V b c) (ha:Approx P J loc W V b f m)
  {C:ℝ} (hc:0<C) (hm:∀x,|m x|<=C)
  (hf:∀ᶠ n in U,∀i∈W n,|f n i|<=C*b i)
  {z:ℝ} (hz:|z|=1) {ε:ℝ} (he:0<ε):
  ∀ᶠ n in nested,
   z*(κ P*mean P J m n-massAt P n.1*largeSum P loc W f n.2) <=
   C*(massAt P n.1*largeSum P loc W (fun _=>b) n.2 -
    κ P*mean P J (fun _=>c) n)+ε:=by
 let r:=fun x=>C*c+z*m x
 let g:=fun n i=>C*b i+z*f n i
 have hr (x:Τ):r x<=|C*c|+C:=by
  refine add_le_add (le_abs_self _) ((le_abs_self _).trans ?_)
  rw[abs_mul,hz,one_mul]
  exact hm x
 have hh:LimF (fun x=>locSum P loc V g x-r x*∫ z,kernel z)
   (typ J) (𝓝 0):=by
  have hu:=((h.small.sub_const (c*∫ z,kernel z)).const_mul C).add (ha.small.const_mul z)
  rw[sub_self,mul_zero,mul_zero,zero_add] at hu
  refine hu.congr fun x=>?_
  unfold r g
  rw[locLin P loc V (fun _=>b) f C z]
  ring
 filter_upwards[majorize (by positivity:0<=|C*c|+C) hr (by
  filter_upwards[hf] with n he
  intro i hi
  have ht:|z*f n i|<=C*b i:=by rw[abs_mul,hz,one_mul];exact (he i hi)
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp ht).1) h.included hh he] with n hn
 unfold r g at hn
 rw[meanLin P J (fun _=>c) m C z,largeLin P loc W (fun _=>b) f C z] at hn
 linarith[hn]
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{α:Type*}{loc:α->Idx}{W:ℕ->Fset α}{V:Τ->Fset α}
  {b:α->ℝ}{c:ℝ}{f:ℕ->α->ℝ}{m:Τ->ℝ}
section
variable(h:Mass P J loc W V b c)
include h
lemma Mass.largeBd (ha:Approx P J loc W V b f m):
  ∃B:ℝ,0<B∧∀ᶠ n in U,|largeSum P loc W f n|<=B:=by
 let⟨C,hC,_,hf⟩:=ha.bdd
 let⟨M,hM,ht⟩:=h.bdd
 refine⟨C*M,mul_pos hC hM,?_⟩
 filter_upwards[ht,hf,(evGt 0).filter_mono ULe] with n hn hf hr
 rw[largeSum,abs_div,absOfPos (by positivity:0<(n:ℝ)^2),
  div_le_iff₀ (by positivity:0<(n:ℝ)^2),mul_assoc]
 apply le_trans _ (mulLeL hn hC.le)
 rw[mul_sum]
 apply(abs_sum_le_sum_abs _ _).trans
 apply sumLe
 intro i hi
 rw[abs_mul,front,absOfNN (cutoffNn _)]
 exact(mul_le_of_le_one_left (absNN _) (cutoffLe _)).trans (hf i hi)
lemma Mass.compare(hj:aperture P.A 4<=J)
  (ha:Approx P J loc W V b f m):
  LimF (fun n=>mean P J m n-largeSum P loc W f n.2) nested (𝓝 0):=by
 obtain⟨C,hC,hb⟩:=h.largeBd ha
 have hh:LimF (fun n=>(massAt P n.1-κ P)*largeSum P loc W f n.2)
   nested (𝓝 0):=by
  refine toZero C fun ε he=>?_
  filter_upwards[nestedGlobal.eventually hb,
   Metric.tendsto_nhds.mp ((massLim P).comp nestedLoc) ε he] with n hn he'
  rw[abs_mul,mul_comm]
  rw[Real.dist_eq] at he'
  exact mul_le_mul hn he'.le (absNN _) hC.le
 have hu:=(((show LimF (fun n=>κ P*mean P J m n-massAt P n.1*largeSum P loc W f n.2) nested (𝓝 0) from by
  obtain⟨C,hC,hm,hf⟩:=ha.bdd
  have hh:=((((massLim P).comp nestedLoc).mul (h.large.comp nestedGlobal)).sub
   ((meanConst P hj c).const_mul (κ P))).const_mul C
  rw[sub_self,mul_zero] at hh
  refine toZero 2 fun ε he=>?_
  filter_upwards[h.dominate ha hC hm hf (z:=1) (by norm_num) he,
   h.dominate ha hC hm hf (z:=-1) (by norm_num) he,hh.eventually (gt_mem_nhds he)]
   with n hp hn hb
  simp only[Function.comp_apply] at hb
  change _<ε at hb
  rw[abs_le]
  constructor <;> linarith only[hp,hn,hb])).add hh).div_const (κ P)
 rw[zero_add,zero_div] at hu
 refine hu.congr fun n=>?_
 apply(div_eq_iff (κPos P).ne').mpr
 ring
end
lemma meanZero(P:B.Phys D)(J:ℕ)(n:ℕ×ℕ):mean P J 0 n=0:=by simp[mean,amount]
section
variable(h:Mass P J loc W V b c)(hj:aperture P.A 4<=J)
include h hj
lemma Mass.toZero
  (ha:Approx P J loc W V b f 0):
  LimF (largeSum P loc W f) U (𝓝 0):=by
 have ht:=(h.compare hj ha).neg
 simp[meanZero,zero_sub,neg_neg,neg_zero] at ht
 exact tendsto_def.mpr fun s hs=>(eventually_curry_iff.mp
  (show ∀ᶠ n in nested,largeSum P loc W f n.2∈s from ht hs)).exists.choose_spec
lemma Mass.of_zero
  (ha:Approx P J loc W V b f m)(hf:LimF (largeSum P loc W f) U (𝓝 0)):
  LimF (mean P J m) nested (𝓝 0):=by
 simpa using
  (h.compare hj ha).add (hf.comp nestedGlobal)
end
end
section
def nearly(J:ℕ)(u:ℕ->Idx->Prop):=MostCtrs J (fun _=>Set.univ) u
lemma nearlyIff{J:ℕ}{u:ℕ->Idx->Prop}:
  nearly J u↔∀ε:ℝ,0<ε->∀ᶠ n in U,
   (((box 0 (J*n)).filter fun q=>¬u n q).card:ℝ)<ε*(n:ℝ)^2:=by
 simp[nearly,MostCtrs,Set.mem_univ,true_and]
 rfl
lemma nearlyImp{J:ℕ}{u w:ℕ->Idx->Prop}(hu:nearly J u)
  (h:∀ᶠ n in U,∀q∈box 0 (J*n),u n q->w n q):nearly J w:=by
 refine nearlyIff.mpr fun ε he=>?_
 filter_upwards[nearlyIff.mp hu ε he,h] with n hn hw
 exact lt_of_le_of_lt (Nat.cast_le.mpr (cardLe (monotone_filter_right _ fun q hq =>
  mt (hw _ hq)))) hn
lemma nearlyTyp{J:ℕ}{u:Τ->Prop}(h:∀t,nearly J (fun n q=>u (t,n,q))):∀ᶠ x in typ J,u x:=evtTyp.mpr fun e he=>.of_forall fun t=>nearlyIff.mp (h t) e he
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
def avoids(W:ℕ->Fset B.Nd)(t n:ℕ)(q:Idx):=∀p:B.Nd,p.val∈box q t->p∉W n
lemma avoidsNearly{W:ℕ->Fset B.Nd}
  (h:LimF (fun n=>((W n).card:ℝ)/(n:ℝ)^2) U (𝓝 0))(J t:ℕ):
  nearly J (avoids W t):=by
 have hh:=h.mul_const (((2*t+1)^2:ℕ):ℝ)
 rw[zero_mul] at hh
 refine nearlyIff.mpr fun e he=>?_
 filter_upwards[hh.eventually (gt_mem_nhds he),(evGt 0).filter_mono ULe]
  with n hn hr
 rw[div_mul_eq_mul_div,←Nat.cast_mul,div_lt_iff₀ (by positivity:0<(n:ℝ)^2)] at hn
 exact lt_of_le_of_lt (Nat.cast_le.mpr ((by
  have hh:(box 0 (J*n)).filter (fun q=>¬avoids W t n q) ⊆
    (W n).biUnion fun p=>box p.val t:=by
   intro q hq
   have hu:=(memFilt.mp hq).2
   unfold avoids at hu
   push Not at hu
   obtain⟨p,hp,h⟩:=hu
   exact mem_biUnion.mpr ⟨p,h,memBoxComm.mp hp⟩
  apply(cardLe hh).trans
  exact card_biUnion_le.trans (by simp only[cardBox,sum_const,smEqMul,le_refl])))) hn
lemma distant{n t N:ℕ}{p q:Idx}(hN:J+1<=N)(hn:t<=n)
  (hq:q∈box 0 (J*n))(hp:p∈box q t):
  p∈box 0 (N*n):=by
 apply boxMono _ (memBoxAdd hp hq)
 exact(le_trans (show t+J*n<=(J+1)*n by rw[add_mul,one_mul];omega)
  (Nat.mul_le_mul_right _ hN))
lemma popSub{w u:Vw}{N:ℕ}
  (h:∀p∈u.nodes B K,p∈w.nodes B N∧p∉badNodes w G B N):
  u.pop G B K⊆w.pop G B N:=by
 intro l hl
 let⟨hl,i,hi,hp,_⟩:=memAct.mp (memPop.mp hl)
 let⟨hn,hb⟩:=h i.1 hp
 exact memPop.mpr (memAct.mpr ⟨hl,i,hi,hn,(fun hu=>hb (memBad.mpr ⟨hn,hu⟩))⟩)
lemma Surv.includes{N:ℕ} (s:Surv P G U (baseV ν)) (K:ℕ)
  (hJ:J+1<=N) (η:ℕ->ℕ):
  ∀ᶠ x in typ J,(mvng η x).pop G B K⊆(baseV ν x.2.1).pop G B N:=by
 refine nearlyTyp (J:=J) (u:=fun x=>(mvng η x).pop G B K ⊆
  (baseV ν x.2.1).pop G B N) ?_
 intro t
 refine nearlyImp (avoidsNearly (W:=fun n=>badNodes (baseV ν n) G B N)
  (s.badLim N) J (K*t)) ?_
 filter_upwards[(evGe (K*t)).filter_mono ULe] with n hn
 exact fun q hq hh=>(by
  refine popSub (w:=baseV ν n) (u:=mvng η (t,n,q)) (G:=G)
   (B:=B) (K:=K) (N:=N) ?_
  intro p hp
  rw[memNodes] at hp ⊢
  simp only[baseV,mvng] at hp ⊢
  exact⟨distant hJ hn hq hp,hh p hp⟩)
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
namespace Cut
variable(A:Cut P G)
section
variable(s:Surv P G U (baseV ν))(Z:B.Rte)(hJ:J+1<=A.K)(hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
include s Z hJ hq
lemma goodNear (t:ℕ) {e:ℝ} (he:0<e):
  nearly J (fun n q=>B.GoodNear D (A.field ν Q n) q t e):=by
 obtain⟨y,hy,hf⟩:=signalClose A.ρ he
 refine nearlyImp (avoidsNearly (W:=fun n=>A.lost (baseV ν n))
  (A.lostLim s Z) J t) ?_
 filter_upwards[hq,s.nearby A.K t hy,(evGe t).filter_mono ULe] with n hn hf' ht
 intro q hq ha
 have hh (p:B.Nd) (hp:p.val∈box q t):p∈(baseV ν n).nodes B A.K:=by
  rw[memNodes]
  simp only[baseV]
  exact distant hJ ht hq hp
 constructor
 ·intro p hp hc
  rw[A.fldDet hn (hh p hp) hc (ha p hp),abs_zero]
  exact he.le
 intro p u hp hu
 exact (fun r he hl=>by
  have hl':B.live D (B.rAt u r):=he ▸ hl
  have hi:(⟨B.rAt p r,hl⟩:Lv B D)=⟨_,hl'⟩:=Subtype.ext he
  rw[A.fldLab hl,A.fldLab hl',hi]
  exact hf _ (hn.bdd _) _ _ (hf' p (hh p hp) u (hh u hu) (memBoxAdd hp (memBoxComm.mp hu))))
lemma fits (hr:B.Reproduces D v) (K:ℕ):
  ∃C:ℝ,0<C∧∀e:ℝ,0<e->∀ᶠ x in typ J,
   B.FitsNear D v C (A.field ν Q x.2.1) x.2.2 (K*x.1) e:=by
 let⟨M,hM,hm⟩:=A.fldBd hq
 let⟨C,hC,h⟩:=hr M hM
 exact⟨C,hC,fun e he=>nearlyTyp (J:=J)
  (u:=fun x=>B.FitsNear D v C (A.field ν Q x.2.1) x.2.2 (K*x.1) e)
  (fun t=>(h J (fun _=>Set.univ) (A.field ν Q) hm
   (fun t _ he=>A.goodNear s Z hJ hq t he)) (K*t) e he)⟩
end
end Cut
end
end
section
lemma comPick{J:ℕ} {E:Type*} [Zero E] (S:E->Prop) (hS:S 0)
  (R:Τ->E->ℝ->Prop)
  (hm:∀x a u w,u<=w->R x a u->R x a w)
  (h:∀e:ℝ,0<e->∀ᶠ x in typ J,∃a,S a∧R x a e):
  ∃a:Τ->E,(∀x,S (a x))∧∀e:ℝ,0<e->∀ᶠ x in typ J,R x (a x) e:=by
 let c (n:ℕ):=1/((n:ℝ)+1)
 let P (x:Τ) (n:ℕ):=∃a,S a∧R x a (c n)
 let k (x:Τ):=Nat.findGreatest (P x) x.1
 let a:=fun x=>if ht:P x (k x) then ht.choose else 0
 refine⟨a,fun x=>?_,fun e he=>?_⟩
 ·unfold a
  split
  next ht=>exact ht.choose_spec.1
  exact hS
 obtain⟨n,hn⟩:=exists_nat_one_div_lt he
 filter_upwards[h (c n) (by unfold c;positivity),
  (typLoc J).eventually (evGe n)] with x hx hxn
 have ht:=Nat.findGreatest_spec (P:=P x) hxn hx
 rw[show a x=ht.choose from dif_pos ht]
 apply hm x _ _ _ _ ht.choose_spec.2
 exact le_trans (one_div_le_one_div_of_le (by positivity)
  (add_le_add (Nat.cast_le.mpr (Nat.le_findGreatest (P:=P x) hxn hx)) le_rfl)) hn.le
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
namespace Cut
variable(A:Cut P G)
def fitsAt(ν:ℕ->ℕ)(Q:ℕ->Lv B D->RP)
  (v:B.Decor d)(K:ℕ)(x:Τ)(a:Fin d->ℝ)(e:ℝ):=∀p:B.Nd,p.val∈box x.2.2 (K*x.1)->∀r:F3,B.live D (B.rAt p r) ->
  |A.field ν Q x.2.1 p r-∑ j,v (B.rAt p r) j*a j|<=e
end Cut
end
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
lemma typNear{J N K:ℕ}(h:J+1<=N)(ν:ℕ->ℕ)(B:Rtd S):
  ∀ᶠ x in typ J,∀p:B.Nd,p.val∈box x.2.2 (K*x.1) ->
   p∈(baseV ν x.2.1).nodes B N:=by
 have ht:∀ᶠ b in nested,K*b.1<=b.2:=
  eventually_curry_iff.mpr (.of_forall fun t=>(evGe (K*t)).filter_mono ULe)
 filter_upwards[typCtr J,nestedTyp J ht] with x hx hn
 intro p hp
 rw[memNodes]
 simp[baseV]
 exact distant h hn hx hp
namespace Cut
variable(A:Cut P G)
lemma fit(s:Surv P G U (baseV ν))(Z:B.Rte)(hJ:J+1<=A.K)
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))(hr:B.Reproduces D v)(K:ℕ):
  ∃C:ℝ,0<C∧∃θ:Τ->Fin d->ℝ,(∀x j,|θ x j|<=C)∧FlagFit A v ν Q θ J K:=by
 obtain⟨C,hC,θ,hθ,h⟩:∃C:ℝ,0<C∧∃θ:Τ->Fin d->ℝ,(∀x j,|θ x j|<=C) ∧ ∀e:ℝ,0<e->∀ᶠ x in typ J,A.fitsAt ν Q v K x (θ x) e:=by
  obtain⟨C,hC,h⟩:=A.fits s Z hJ hq hr K
  exact⟨C,hC,comPick (J:=J) (fun a:Fin d->ℝ=>∀j,|a j|<=C)
   (fun _=>abs_zero.trans_le hC.le) (A.fitsAt ν Q v K)
   (fun _ _ _ _ he hh p hp r hl=>(hh p hp r hl).trans he) h⟩
 refine⟨C,hC,θ,hθ,fun e he=>?_⟩
 obtain⟨y,hy,hf⟩:=signalClose A.ρ (half_pos he)
 filter_upwards[h _ (half_pos he),(typGlobal J).eventually hq,
  (typGlobal J).eventually (s.close A.K hy),typNear (K:=K) hJ ν B]
  with x hx hn hh ht
 intro p hp r hl
 have h₀:=hx p hp r hl
 rw[A.fldLab hl] at h₀
 let i:Lv B D:=⟨B.rAt p r,hl⟩
 have h₁:=hf _ (hn.bdd i) _ _ ((dist_comm _ _).trans_le (hh p (ht p hp)))
 rw[First.dotApply]
 exact(abs_sub_le _ _ _).trans ((add_le_add h₁ h₀).trans_eq (add_halves e))
end Cut
end
section
open Rtd Arrays
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{K:ℕ}{r t:F3}{g g':Lv B D->ℝ}
open First (col)
lemma oneRoleZero{u w:F3->ℝ}(hu:Inj u)
  (hw:detTest u w=0)(r:F3)(hz:∀t,t≠r->w t=0):w r=0:=by
 rw[detTestEq] at hw
 fin_cases r
 ·rw[hz 1 (by decide),hz 2 (by decide),mul_zero,mul_zero,add_zero,add_zero] at hw
  exact(mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
 ·rw[hz 0 (by decide),hz 2 (by decide),mul_zero,mul_zero,zero_add,add_zero] at hw
  exact(mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
 rw[hz 0 (by decide),hz 1 (by decide),mul_zero,mul_zero,zero_add,zero_add] at hw
 exact(mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (hu.ne (by decide)))
def omitRole(r:F3)(g:Lv B D->ℝ)(l:Lv B D):ℝ:=if B.role l.val=r then 0 else g l
def outside(D:S.Data)(v:B.Decor d)(r:F3)(l:Lv B D)(j:Fin d):ℝ:=omitRole r (col (vec D v) j) l
lemma omitRoleEq(r:F3)(g:Lv B D->ℝ):
  omitRole r g=g-byRole r g:=by
 funext l
 simp[omitRole,Pi.sub_apply,byRole]
 split <;> simp
lemma outsideMem(P:B.Phys D) (v:B.Decor d) (r:F3) (j:Fin d):
  col (outside D v r) j∈attributes P v:=by
 change omitRole r (col (vec D v) j)∈attributes P v
 rw[omitRoleEq]
 exact(attributes P v).sub_mem (coordMem _ _ _) (byRoleMem _ (coordMem _ _ _))
lemma outsideSpans(P:B.Phys D) (hs:B.Spans D v)
  (hr:B.Redraws D v) (r:F3):
  Moment.Spans (outside D v r):=by
 intro θ hx
 have⟨Z⟩:=P.good.rte
 have hz (l:B.Car) (hl:B.live D l) (h:B.role l≠r):First.dot v θ l=0:=by
  simpa only[First.dotApply,outside,omitRole,h,if_false,col,vec] using hx ⟨l,hl⟩
 apply hs
 intro l hl
 rw[←First.dotApply]
 by_cases h:B.role l=r
 ·have⟨p,hp,he⟩:=Z.exSel P.good hl
  rw[h] at he
  rw[←he]
  have hu:Inj (B.slp∘B.rAt p):=by
   intro i j hij
   by_contra hn
   exact(abs_pos.mp ((S.patch 0).pos.trans_le (P.blowup.transverse p p hn)))
    (sub_eq_zero.mpr hij)
  have hd:detTest (B.slp∘B.rAt p) (First.dot v θ∘B.rAt p)=0:=by
   let f (j:Fin d) (t:F3):=v (B.rAt p t) j
   have hh:First.dot v θ∘B.rAt p=∑ j,θ j•f j:=by
    funext t
    simp only[Function.comp_apply,First.dotApply,Finset.sum_apply,Pi.smul_apply,
     smEqMul,f,mul_comm]
   rw[hh,map_sum]
   exact sum_eq_zero fun j _=>(map_smul _ _ _).trans (by rw[show
    detTest (B.slp∘B.rAt p) (f j)=0 from hr p hp j,smul_zero])
  exact oneRoleZero hu hd r fun t ht=>hz _ (P.good.selLive hp t)
   (by rw[B.roleAt];exact ht)
 exact hz l hl h
lemma intensityOmit(hg:P.Geom)(hv:P.Gen v)
  {g:Lv B D->ℝ}(h:g∈attributes P v)(r:F3):totalIntensity P (omitRole r g)=∑ t∈univ.erase r,rate P t g:=by rw[omitRoleEq,(faithful hg hv).sub h (byRoleMem _ h),intensityByRole,totalIntensity,
  sum_erase_eq_sub (mem_univ _)]
lemma rtSum(hg:P.Geom)(hv:P.Gen v)(r:F3)
  {ι:Type*}(I:Fset ι)(f:ι->Lv B D->ℝ)
  (hf:∀i∈I,f i∈attributes P v):
  rate P r (∑ i∈I,f i)=∑ i∈I,rate P r (f i):=by
 have he:byRole r (∑ i∈I,f i)=∑ i∈I,byRole r (f i):=by
  funext l
  by_cases h:B.role l.val=r <;> simp[byRole,Finset.sum_apply,h]
 rw[←intensityByRole,he,(faithful hg hv).sum _ _ (fun i hi=>byRoleMem r (hf i hi))]
 simp[intensityByRole]
lemma solveRecover{M:Fin d->Fin d->ℝ} (hp:Moment.Pos M)
  (θ x:Fin d->ℝ) (hx:∀j,x j=∑ k,M j k*θ k):
  θ=∑ j,x j•First.solve hp (Pi.single j 1):=by
 have hd:(∑ j,x j•Pi.single j 1)=x:=by
  funext k
  simp[Finset.sum_apply,Pi.single_apply]
 simp_rw [←map_smul]
 rw[←map_sum,hd,(funext hx)]
 exact((LinearEquiv.ofBijective (First.action M) (First.actionBijective hp)).symm_apply_apply θ).symm
section
variable(hg:P.Geom)(hv:P.Gen v)(hs:B.Spans D v)(hr:B.Redraws D v)
include hg hv hs hr
lemma reconstruction (r:F3):
  ∃f:Fin d->Lv B D->ℝ,(∀j,f j∈attributes P v) ∧
   ∀θ:Fin d->ℝ,First.dot (vec D v) θ =
    ∑ j:Fin d,(∑ t∈univ.erase r,
     rate P t (col (vec D v) j*First.dot (vec D v) θ))•f j:=by
 let V:=vec D v
 let W:=outside D v r
 have hc:∀j,col V j∈attributes P v:=coordMem _ _
 have hw:∀j,col W j∈attributes P v:=outsideMem _ _ _
 have hp:=(faithful hg hv).positive hw (outsideSpans P hs hr r)
 let b (j:Fin d):=First.solve hp (Pi.single j 1)
 refine⟨fun j=>First.dot V (b j),fun j=>First.dotMem hc _,fun θ=>?_⟩
 let x (j:Fin d):=∑ t∈univ.erase r,rate P t (col V j*First.dot V θ)
 have he (j:Fin d):x j=∑ k,First.gram (totalIntensity P) W j k*θ k:=by
  have hu:omitRole r (col V j*First.dot V θ)=col W j*First.dot W θ:=by
   funext l
   by_cases hl:B.role l.val=r <;>
    simp[First.dotApply,col,W,V,outside,omitRole,hl]
  unfold x
  rw[←intensityOmit hg hv ((attributes P v).mul_mem (hc j) (First.dotMem hc θ)) r,hu]
  exact(faithful hg hv).expand hw (hw j) θ
 exact(congrArg (First.dot V) (solveRecover hp θ x he)).trans ((by
  funext l
  simp only[First.dotApply,Finset.sum_apply,Pi.smul_apply,smEqMul,mul_sum]
  rw[sum_comm]
  exact sumExt rfl fun _ _=>sumExt rfl fun _ _=>mul_left_comm _ _ _))
lemma quadIdentity:
  ∃f:F3->Fin d->Lv B D->ℝ,(∀r j,f r j∈attributes P v) ∧
   ∀θ:Fin d->ℝ,totalIntensity P ((First.dot (vec D v) θ)^2) =
    ∑ r:F3,∑ t∈univ.erase r,∑ j:Fin d,
     rate P r (f r j*First.dot (vec D v) θ) *
     rate P t (col (vec D v) j*First.dot (vec D v) θ):=by
 choose f hf he using reconstruction hg hv hs hr
 refine⟨f,hf,fun θ=>?_⟩
 let u:=First.dot (vec D v) θ
 have hu:u∈attributes P v:=First.dotMem (coordMem _ _) θ
 unfold totalIntensity
 refine sumExt rfl fun r _=>?_
 let x (j:Fin d):=∑ t∈univ.erase r,rate P t (col (vec D v) j*u)
 have hx:u^2=∑ j,x j•(f r j*u):=by
  rw[sq]
  conv_lhs=>lhs;rw[show u=∑ j,x j•f r j from he r θ]
  rw[sum_mul]
  exact sumExt rfl fun _ _=>smul_mul_assoc _ _ _
 rw[hx,rtSum hg hv _ _ _ (fun j _ =>
  (attributes P v).smul_mem ((attributes P v).mul_mem (hf r j) hu) _)]
 conv_rhs=>rw[sum_comm]
 refine sumExt rfl fun j _=>?_
 rw[rtSmul hg hv r ((attributes P v).mul_mem (hf r j) hu),mul_comm]
 exact mul_sum _ _ _
end
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{K:ℕ}{r t:F3}{g g':Lv B D->ℝ}
lemma liveSep{l j:Lv B D} (h:B.role l.val≠B.role j.val):
  a<=|slp B D l-slp B D j|:=by
 have he:=B.cross (i:=B.rep l.val) (j:=B.rep j.val) h
 rw[B.carRep,B.carRep] at he
 exact he
lemma groupSep{I:Fset (Lv B D)}(hr:r≠t)
  {l j:Lv B D}(hl:l∈group I r)(hj:j∈group I t):a<=|slp B D l-slp B D j|:=liveSep (by rw[(memGroup.mp hl).2,(memGroup.mp hj).2];exact hr)
def pairPt(w:Vw) (P:B.Phys D) (l j:Lv B D):Pt:=
 Transverse.hit (slp B D l) (w.height P l) (slp B D j) (w.height P j)
lemma pairPtEq(w:Vw)(P:B.Phys D){l j:Lv B D}
  (h:B.role l.val≠B.role j.val):
  pairPt w P l j=P.sclHit w.q w.R l.val j.val:=by
 have hne:B.slp l.val-B.slp j.val≠0:=
  abs_pos.mp ((S.patch 0).pos.trans_le (liveSep h))
 simp[pairPt,Transverse.hit,Vw.height,Vw.off,slp,Phys.sclHit,
  Phys.sclOff,Phys.hit]
 apply Prod.ext
 ·dsimp
  field_simp
  ring
 dsimp
 field_simp
 ring
def pairSum(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))(r t:F3)
  (g g':Lv B D->ℝ)(φ:Pt->ℝ)(Q:Lv B D->RP):ℝ:=(∑ j∈group I t,∑ l∈group I r,
  g l*g' j*φ (pairPt w P l j) *
   (Q l).eval (pairPt w P l j).1*(Q j).eval (pairPt w P l j).1 /
   |slp B D l-slp B D j|)/(w.R:ℝ)^2
lemma pairSumOne(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))(r t:F3)
  (g g':Lv B D->ℝ)(φ:Pt->ℝ):pairSum w P I r t g g' φ 1 =
   (∑ j∈group I t,∑ l∈group I r,
    g l*g' j*φ (pairPt w P l j)/|slp B D l-slp B D j|)/(w.R:ℝ)^2:=by simp[pairSum]
open Transverse (Control Weak Fits entry pairUniformCore prodLim)
variable{I:ι->Fset (Lv B D)}{φ:Pt->ℝ}{M:ℝ}{Ω:Set Pt}
lemma Surv.pairGeneral(s:Surv P G F Y) (Z:B.Rte) (hv:P.Gen v)
  (hi:∀i,I i⊆(Y i).pop G B K)
  (hg:g∈attributes P v) (hg':g'∈attributes P v) (hr:r≠t)
  (hm:0<=M) (hM:Fits Ω M) (hφ:Cts φ) (hs:∀z ∉ Ω,φ z=0)
  (hw:∀ψ:Pt->ℝ,Cts ψ->(∀z ∉ Ω,ψ z=0) ->
   LimF (fun i=>(∑ l∈group (I i) r,g l *
    along ψ (slp B D l) ((Y i).height P l))/(Y i).R) F (𝓝 (rate P r g*∫ z,ψ z)))
  (hw':LimF (fun i=>(∑ j∈group (I i) t,g' j *
    along φ (slp B D j) ((Y i).height P j))/(Y i).R)
   F (𝓝 (rate P t g'*∫ z,φ z))):
  LimF (fun i=>pairSum (Y i) P (I i) r t g g' φ 1)
   F (𝓝 (rate P r g*rate P t g'*∫ z,φ z)):=by
 obtain⟨C,hC,hL,hg₀,hb⟩:=s.popBds Z K hv hg hg'
 let J (u:F3) (i:ι):=group (I i) u
 let R (i:ι):=(Y i).R
 let Q (_:ι) (_:Lv B D):=(1:RP)
 let H (i:ι):=(Y i).height P
 have hsub (u:F3) (i:ι):J u i⊆(Y i).pop G B K:=
  (filter_subset _ _).trans (hi i)
 have hc₁:∀ᶠ i in F,Control C (J r i) (R i) g (slp B D) (Q i):=by
  filter_upwards[s.pos,hb] with i hr' hb'
  exact⟨hr',(Nat.cast_le.mpr (cardLe (hsub r i))).trans hb'.1,
   fun l _=>⟨(B.slBd _).trans hL,(hg₀ _).1,Transverse.Bdd.one hC⟩⟩
 have hc₂:∀ᶠ i in F,0<R i∧((J t i).card:ℝ)<=C*R i ∧
   ∀j∈J t i,|g' j|<=C:=by
  filter_upwards[s.pos,hb] with i hr' hb'
  exact⟨hr',(Nat.cast_le.mpr (cardLe (hsub t i))).trans hb'.1,fun j _=>(hg₀ j).2⟩
 have he:Weak F Ω (rate P r g) (Transverse.average (J r) R g (slp B D) H Q):=by
  intro ψ hψ hψ'
  simpa only[Transverse.average,Q,Transverse.viaQOne] using hw ψ hψ hψ'
 let W (i:ι) (l j:Lv B D):=
  g l*φ (pairPt (Y i) P l j)/|slp B D l-slp B D j|
 let T (i:ι) (j:Lv B D):=rate P r g*along φ (slp B D j) (H i j)
 have hu:∀ε:ℝ,0<ε->∀ᶠ i in F,∀j∈J t i,
   |(∑ l∈J r i,W i l j)/(R i:ℝ)-T i j|<=ε:=by
  intro ε hε
  filter_upwards[pairUniformCore hC (S.patch 0).pos hm hM hc₁ he hφ hs ε hε,hb]
   with i hu hb'
  intro j hj
  have hu':=hu (slp B D j) (H i j) ((B.slBd _).trans hL)
   (hb'.2 _ (hsub t i hj)) (fun l hl=>groupSep hr hl hj) 1
   (Transverse.Bdd.one hC)
  simpa only[W,T,Q,pairPt,entry,Transverse.mulOne,mul_div_assoc] using hu'
 have hy:LimF (fun i=>(∑ j∈J t i,g' j*T i j)/(R i:ℝ)) F
   (𝓝 (rate P r g*rate P t g'*∫ z,φ z)):=by
  have ht:=hw'.const_mul (rate P r g)
  rw[←mul_assoc] at ht
  simpa only[T,mul_left_comm (g' _) (rate P r g),←mul_sum,mul_div_assoc] using ht
 refine (prodLim (zero_le_one.trans hC) hc₂ W T hu hy).congr' (.of_forall fun i=>?_)
 dsimp only[J,R]
 rw[pairSumOne]
 congr 1
 refine sumExt rfl fun j _=>sumExt rfl fun l _=>?_
 unfold W
 ring
lemma Surv.popPair(s:Surv P G F Y) (Z:B.Rte) (hv:P.Gen v)
  (hg:g∈attributes P v) (hg':g'∈attributes P v) (hr:r≠t)
  (hφ:Cts φ) (hs:Off φ M) (hK:aperture P.A M<=K):
  LimF (fun i=>pairSum (Y i) P ((Y i).pop G B K) r t g g' φ 1)
   F (𝓝 (rate P r g*rate P t g'*∫ z,φ z)):=by
 exact s.pairGeneral Z hv (fun _=>Subset.refl _) hg hg' hr (by positivity) (fun z hz=>(Transverse.fitsBall M z hz).trans_le ((le_abs_self M).trans
   (leAddNNR zero_le_one))) hφ
  (fun z hz=>hs _ (le_of_not_gt hz))
  (fun _ hψ hψ'=>s.popLine Z hv r hg hψ ((Transverse.fitsBall M).off hψ') hK)
  (s.popLine Z hv t hg' hφ hs hK)
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{K:ℕ}{r t:F3}{g g':Lv B D->ℝ}
namespace Cut
variable(A:Cut P G){φ:Pt->ℝ}
variable{Y:ℕ->Vw}{ε:ℝ}{k:ℕ}{Q:ℕ->Lv B D->RP}
section
variable(s:Surv P G U Y)(Z:B.Rte)(hY:∀i,(Y i).R=i)(hv:P.Gen v)(hq:∀ᶠ n in U,A.Solves (Y n) v ε n k (Q n))(hz:A.Vanishes Y v Q)
include s Z hY hv hq hz
lemma wtdPair {I:ℕ->Fset (Lv B D)}
  (hi:∀i,A.window (Y i)⊆I i) (hi':∀i,I i⊆(Y i).pop G B A.K)
  (hg:g∈attributes P v) (hg':g'∈attributes P v) (hr:r≠t)
  (hφ:Cts φ) (hs:∀z ∉ Moment.disk A.ρ,φ z=0):
  LimF (fun n=>pairSum (Y n) P (I n) r t g g' φ (Q n)) U (𝓝 0):=by
 let⟨C,hC,hL,hg₀,hb⟩:=s.popBds Z A.K hv hg hg'
 have hsub (u:F3) i:group (I i) u⊆(Y i).pop G B A.K:=
  (filter_subset _ _).trans (hi' i)
 apply Transverse.pairProdWtd (I:=fun n=>group (I n) r)
  (J:=fun n=>group (I n) t) (R:=fun n=>(Y n).R) (m:=slp B D) (m':=slp B D)
  (g:=g) (g':=g') (h:=fun n=>(Y n).height P) (h':=fun n=>(Y n).height P)
  (Q:=Q) (Q':=Q) hC (S.patch 0).pos _ _ _ (A.groupMom hY hq hz r hg hi) hφ hs
 ·filter_upwards[s.pos,hb,hq] with n hn hb' hq'
  exact⟨hn,(Nat.cast_le.mpr (cardLe (hsub r n))).trans hb'.1,fun l _ =>
   ⟨(B.slBd _).trans hL,(hg₀ _).1,(hq'.bdd _).mono hC⟩⟩
 ·filter_upwards[hb,hq] with n hb' hq'
  exact⟨(Nat.cast_le.mpr (cardLe (hsub t n))).trans hb'.1,fun j hj =>
   ⟨(B.slBd _).trans hL,(hg₀ _).2,hb'.2 _ (hsub t n hj),(hq'.bdd _).mono hC⟩⟩
 exact .of_forall fun _ _ hl _ hj=>groupSep hr hl hj
lemma popPairWtd(hg:g∈attributes P v)(hg':g'∈attributes P v)
  (hr:r≠t)(hφ:Cts φ)(hs:∀z∉Moment.disk A.ρ,φ z=0):LimF (fun n=>pairSum (Y n) P ((Y n).pop G B A.K) r t g g' φ (Q n)) U
   (𝓝 0):=A.wtdPair s Z hY hv hq hz (fun n=>A.winSub (Y n))
  (fun _=>Subset.refl _) hg hg' hr hφ hs
end
end Cut
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
abbrev Ord(B:Rtd S)(D:S.Data):=Lv B D×Lv B D
def pairSet(I:Fset (Lv B D))(r t:F3):Fset (Ord B D):=group I t ×ˢ group I r
def pairLoc(P:B.Phys D)(p:Ord B D):Idx:=P.assign p.2.val p.1.val
def pairRank(w:Vw)(P:B.Phys D)(p:Ord B D):Pt:=P.sclRank w.q w.R (pairLoc P p)
def pairBas(p:Ord B D):ℝ:=1/|slp B D p.2-slp B D p.1|
def pairVal(g g':Lv B D->ℝ)(H H':ℕ->Lv B D->Lv B D->ℝ)
  (n:ℕ)(p:Ord B D):ℝ:=g p.2*g' p.1*H n p.2 p.1*H' n p.2 p.1/|slp B D p.2-slp B D p.1|
def pairMean(P:B.Phys D) (v:B.Decor d) (θ:Τ->Fin d->ℝ)
  (r t:F3) (g g':Lv B D->ℝ) (x:Τ):ℝ:=
 rate P r (g*First.dot (vec D v) (θ x))*rate P t (g'*First.dot (vec D v) (θ x))
def largePairs(ν:ℕ->ℕ)(G:Sched D.tests)(B:Rtd S)
  (N:ℕ)(r t:F3)(n:ℕ):Fset (Ord B D):=pairSet ((baseV ν n).pop G B N) r t
def locPairs(η:ℕ->ℕ)(G:Sched D.tests)(B:Rtd S)
  (K:ℕ)(r t:F3)(x:Τ):Fset (Ord B D):=pairSet ((mvng η x).pop G B K) r t
def asnSum(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))(r t:F3)
  (g g':Lv B D->ℝ)(φ:Pt->ℝ):ℝ:=(∑ p∈pairSet I r t,φ (pairRank w P p)*(g p.2*g' p.1)*pairBas p)/(w.R:ℝ)^2
variable{I I':Fset (Lv B D)}{p:Ord B D}
lemma memPairSet:p∈pairSet I r t↔p.1∈group I t∧p.2∈group I r:=mem_product
lemma pairDiff(hrt:r≠t)(hp:p∈pairSet I r t):
  B.role p.2.val≠B.role p.1.val:=by
 obtain⟨hj,hl⟩:=memPairSet.mp hp
 rw[(memGroup.mp hl).2,(memGroup.mp hj).2]
 exact hrt
lemma pairSetMono(hi:I⊆I')(r t:F3):pairSet I r t⊆pairSet I' r t:=fun _ hp=>memPairSet.mpr
  ⟨groupMono hi _ (memPairSet.mp hp).1,groupMono hi _ (memPairSet.mp hp).2⟩
lemma pairBasNn(p:Ord B D):0<=pairBas p:=by
 unfold pairBas
 positivity
lemma pairSetCard(I:Fset (Lv B D)) (r t:F3):
  (pairSet I r t).card<=I.card^2:=by
 rw[pairSet,card_product,sq]
 exact Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
lemma Surv.asnClose(s:Surv P G F Y) (M:ℝ) (he:0<ε):
  ∀ᶠ i in F,∀l j:Lv B D,B.role l.val≠B.role j.val ->
   (‖pairPt (Y i) P l j‖<=M∨‖pairRank (Y i) P (j,l)‖<=M) ->
   dist (pairPt (Y i) P l j) (pairRank (Y i) P (j,l))<=ε:=by
 filter_upwards[s.accurate (max (aperture P.A M) ⌈2*M⌉₊) ε he,s.pos] with i hi hr
 intro l j h hu
 rw[pairPtEq _ _ h] at hu ⊢
 rw[dist_eq_norm]
 apply(normLeL1 _).trans
 apply hi.pair l.val j.val h
 rcases hu with hu|hu
 ·right
  exact(l1LeNorm _).trans ((mulLeL hu (by norm_num)).trans
   ((Nat.le_ceil _).trans (Nat.cast_le.mpr (leMaxR _ _))))
 left
 exact boxMono (Nat.mul_le_mul_right _ (leMaxL _ _)) (sclRankLe hr hu)
lemma pairMassLe{R:ℕ}(hI:(I.card:ℝ)<=C*R)(hrt:r≠t):
  ∑ p∈pairSet I r t,pairBas p<=(C^2/a)*(R:ℝ)^2:=by
 apply(sum_le_card_nsmul _ _ _ (fun _ hp=>(one_div_le_one_div_of_le (S.patch 0).pos (liveSep (pairDiff hrt hp))))).trans
 rw[nsmul_eq_mul]
 have hc:((pairSet I r t).card:ℝ)<=(C*R)^2:=
  (Nat.cast_le.mpr (pairSetCard I r t)).trans (by
   rw[Nat.cast_pow]
   exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI _)
 exact(mulLeR hc (one_div_nonneg.mpr (S.patch 0).pos.le)).trans_eq
  (by ring)
lemma pairErr{R:ℕ}(hR:0<R)(hI:(I.card:ℝ)<=C*R)(hrt:r≠t)
  {f u:Ord B D->ℝ}(he:0<=ε)
  (hu:∀p∈pairSet I r t,|f p-u p|<=ε*pairBas p):
  |(∑ p∈pairSet I r t,f p)/(R:ℝ)^2-(∑ p∈pairSet I r t,u p)/(R:ℝ)^2| <=
   C^2/a*ε:=by
 rw[←sub_div,abs_div,absOfNN (sqNN (R:ℝ)),div_le_iff₀ (by positivity:0<(R:ℝ)^2),
  ←sum_sub_distrib]
 apply((abs_sum_le_sum_abs _ _).trans (sumLe hu)).trans
 rw[←mul_sum]
 exact(mulLeL (pairMassLe hI hrt) he).trans_eq (by ring)
lemma pairSumFlat(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))(r t:F3)
  (g g':Lv B D->ℝ)(φ:Pt->ℝ):
  pairSum w P I r t g g' φ 1 =
   (∑ p∈pairSet I r t,
    φ (pairPt w P p.2 p.1)*(g p.2*g' p.1)*pairBas p)/(w.R:ℝ)^2:=by
 rw[pairSumOne,pairSet,sum_product]
 congr 1
 refine sumExt rfl fun j _=>sumExt rfl fun l _=>?_
 dsimp only[pairBas]
 ring
lemma Surv.asnPair(s:Surv P G F Y) (Z:B.Rte) (hv:P.Gen v)
  (hg:g∈attributes P v) (hg':g'∈attributes P v) (hr:r≠t)
  (hφ:Cts φ) (hs:Off φ M) (hK:aperture P.A M<=K):
  LimF (fun i=>asnSum (Y i) P ((Y i).pop G B K) r t g g' φ)
   F (𝓝 (rate P r g*rate P t g'*∫ z,φ z)):=by
 obtain⟨C,hC,_,hb,hc⟩:=s.popBds Z K hv hg hg'
 have hc':0<=C:=zero_le_one.trans hC
 refine closeLim (s.popPair Z hv hg hg' hr hφ hs hK) (C^2/a*C^2) fun ε he=>?_
 filter_upwards[(show ∀ᶠ i in F,∀l j:Lv B D,B.role l.val≠B.role j.val -> |φ (pairRank (Y i) P (j,l))-φ (pairPt (Y i) P l j)|<=ε from by
  obtain⟨u,hu,hu'⟩:=Metric.uniformContinuous_iff.mp
   (hs.compact.uniformContinuous_of_continuous hφ) ε he
  filter_upwards[s.asnClose M (half_pos hu)] with i hi
  intro l j h
  by_cases hh:‖pairPt (Y i) P l j‖<=M∨‖pairRank (Y i) P (j,l)‖<=M
  ·rw[←Real.dist_eq,dist_comm]
   exact(hu' ((hi _ _ h hh).trans_lt (half_lt_self hu))).le
  push Not at hh
  rw[hs _ hh.2.le,hs _ hh.1.le,sub_self,abs_zero]
  exact he.le),s.pos,hc] with i hi hR hI
 rw[asnSum,pairSumFlat,mul_assoc (C^2/a)]
 apply pairErr hR hI.1 hr (by positivity)
 intro p hp
 rw[←sub_mul,←sub_mul,abs_mul,abs_mul,abs_mul,absOfNN (pairBasNn p)]
 apply mulLeR _ (pairBasNn p)
 rw[mul_comm (C^2),sq]
 exact mul_le_mul (hi _ _ (pairDiff hr hp))
  (mul_le_mul (hb _).1 (hb _).2 (absNN _) hc') (by positivity) he.le
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
lemma largeSumBas(P:B.Phys D) (G:Sched D.tests) (ν:ℕ->ℕ)
  (N:ℕ) (r t:F3) (n:ℕ):
  largeSum P (pairLoc P) (largePairs ν G B N r t) (fun _=>pairBas) n =
   asnSum (baseV ν n) P ((baseV ν n).pop G B N) r t 1 1 cutoff:=by
 simp only[largeSum,largePairs,asnSum,Pi.one_apply,mul_one]
 rfl
lemma locSumBas(P:B.Phys D) (G:Sched D.tests) (η:ℕ->ℕ)
  (K:ℕ) (r t:F3) (x:Τ):
  locSum P (pairLoc P) (locPairs η G B K r t) (fun _=>pairBas) x =
   asnSum (mvng η x) P ((mvng η x).pop G B K) r t 1 1 kernel:=by
 simp only[locSum,locPairs,asnSum,Pi.one_apply,mul_one]
 rfl
lemma pairMass(s:Surv P G U (baseV ν)) (u:Surv P G (typ J) (mvng η))
  (Z:B.Rte) (hv:P.Gen v) (hN:aperture P.A 4<=N) (hK:aperture P.A 1<=K)
  (hi:∀ᶠ x in typ J,(mvng η x).pop G B K ⊆
   (baseV ν x.2.1).pop G B N) (hr:r≠t):
  Mass P J (pairLoc P) (largePairs ν G B N r t) (locPairs η G B K r t)
   pairBas (rate P r 1*rate P t 1):=by
 have ho:=(attributes P v).one_mem
 refine⟨.of_forall fun _ p _=>pairBasNn p,?_,
  hi.mono (fun _ h=>pairSetMono h r t),?_,?_⟩
 ·obtain⟨C,hC,_,_,hb⟩:=s.popBds Z N hv ho ho
  have hc:=zero_lt_one.trans_le hC
  refine⟨C^2/a,div_pos (by positivity) (S.patch 0).pos,?_⟩
  filter_upwards[hb] with n hn
  exact pairMassLe hn.1 hr
 ·simp_rw [funext (largeSumBas P G ν N r t)]
  exact s.asnPair Z hv ho ho hr contCutoff offCutoff hN
 simp_rw [funext (locSumBas P G η K r t)]
 exact u.asnPair Z hv ho ho hr contKer offKer hK
def compAttr(D:S.Data)(v:B.Decor d)(g:Lv B D->ℝ)(j:Fin d):=g*First.col (vec D v) j
lemma compAttrMem(hg:g∈attributes P v)(j:Fin d):compAttr D v g j∈attributes P v:=(attributes P v).mul_mem hg (coordMem _ _ j)
lemma rtDot(hp:P.Geom) (hv:P.Gen v)
  (hg:g∈attributes P v) (r:F3) (x:Fin d->ℝ):
  rate P r (g*First.dot (vec D v) x) =
   ∑ j,x j*rate P r (compAttr D v g j):=by
 simp only[First.dot,mul_sum,mul_smul_comm]
 change rate P r (∑ j,x j•compAttr D v g j)=_
 rw[rtSum hp hv r univ (fun j=>x j•compAttr D v g j)
  (fun j _=>(attributes P v).smul_mem (compAttrMem hg j) _)]
 exact sumExt rfl fun j _=>rtSmul hp hv r (compAttrMem hg j) (x j)
lemma asnSumLeft(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))
  (r t:F3)(g g':Lv B D->ℝ)(φ:Pt->ℝ)
  (v:B.Decor d)(x:Fin d->ℝ):
  asnSum w P I r t (g*First.dot (vec D v) x) g' φ =
   ∑ j,x j*asnSum w P I r t (compAttr D v g j) g' φ:=by
 simp[asnSum,←mul_div_assoc,←sum_div,mul_sum]
 congr 1
 conv_rhs=>rw[sum_comm]
 refine sumExt rfl fun p _=>?_
 simp[Pi.mul_apply,First.dotApply,mul_sum,sum_mul,compAttr,First.col]
 exact sumExt rfl fun _ _=>by ring
lemma asnSumRight(w:Vw)(P:B.Phys D)(I:Fset (Lv B D))
  (r t:F3)(g g':Lv B D->ℝ)(φ:Pt->ℝ)
  (v:B.Decor d)(x:Fin d->ℝ):
  asnSum w P I r t g (g'*First.dot (vec D v) x) φ =
   ∑ j,x j*asnSum w P I r t g (compAttr D v g' j) φ:=by
 simp[asnSum,←mul_div_assoc,←sum_div,mul_sum]
 congr 1
 conv_rhs=>rw[sum_comm]
 refine sumExt rfl fun p _=>?_
 simp[Pi.mul_apply,First.dotApply,mul_sum,sum_mul,compAttr,First.col]
 exact sumExt rfl fun _ _=>by ring
section
variable(hp:P.Geom)(hv:P.Gen v)(hg:g∈attributes P v)
include hp hv hg
lemma rtDotBd
  (r:F3) (hc:0<=C) (hθ:∀x j,|θ x j|<=C):
  ∃B₀:ℝ,0<B₀∧∀x,|rate P r (g*First.dot (vec D v) (θ x))|<=B₀:=by
 let f (j:Fin d):=C*|rate P r (compAttr D v g j)|
 have he:0<=∑ j,f j:=sum_nonneg fun j _=>(fun j=>mulNN hc (absNN _)) j
 refine⟨(∑ j,f j)+1,by positivity,fun x=>?_⟩
 rw[rtDot hp hv hg]
 apply le_trans _ (leAddNNR zero_le_one)
 apply(abs_sum_le_sum_abs _ _).trans
 refine sumLe fun j _=>?_
 rw[abs_mul]
 exact mulLeR (hθ x j) (absNN _)
lemma pairMeanBd
  (hg':g'∈attributes P v) (r t:F3) (hc:0<=C) (hθ:∀x j,|θ x j|<=C):
  ∃B₀:ℝ,0<B₀∧∀x,|pairMean P v θ r t g g' x|<=B₀:=by
 let⟨R,hR,hr⟩:=rtDotBd hp hv hg r hc hθ
 let⟨T,hT,ht⟩:=rtDotBd hp hv hg' t hc hθ
 refine⟨R*T,mul_pos hR hT,fun x=>?_⟩
 rw[pairMean,abs_mul]
 exact mul_le_mul (hr x) (ht x) (absNN _) hR.le
end
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
def PairClose(P:B.Phys D) (G:Sched D.tests) (η:ℕ->ℕ) (K J:ℕ)
  (v:B.Decor d) (θ:Τ->Fin d->ℝ)
  (H H':ℕ->Lv B D->Lv B D->ℝ):Prop:=
 ∀ε:ℝ,0<ε->∀ᶠ x in typ J,
  ∀l∈(mvng η x).pop G B K,∀j∈(mvng η x).pop G B K,
   B.role l.val≠B.role j.val->micro P x (P.assign l.val j.val)≠0 ->
    |H x.2.1 l j-First.dot (vec D v) (θ x) l|<=ε ∧
    |H' x.2.1 l j-First.dot (vec D v) (θ x) j|<=ε
lemma pairVariableSum(_hc:0<=C) (hθ:∀x j,|θ x j|<=C)
  (u:Fin d->Τ->ℝ) (hu:∀j,LimF (u j) (typ J) (𝓝 0)):
  LimF (fun x=>∑ j,θ x j*u j x) (typ J) (𝓝 0):=by
 have hh (j:Fin d):LimF (fun x=>θ x j*u j x) (typ J) (𝓝 0):=by
  have hm:=(hu j).abs.const_mul C
  rw[abs_zero,mul_zero] at hm
  apply(tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _=>absNN _) (fun x=>?_) hm
  dsimp only[Function.comp_apply]
  rw[abs_mul]
  exact mulLeR (hθ x j) (absNN _)
 simpa using tendsto_finsetSum univ (fun j _=>hh j)
lemma asnSumExpand(hp:P.Geom) (hv:P.Gen v)
  (hg:g∈attributes P v) (hg':g'∈attributes P v)
  (w:Vw) (I:Fset (Lv B D)) (r t:F3)
  (θ:Τ->Fin d->ℝ) (x:Τ):
  asnSum w P I r t (g*First.dot (vec D v) (θ x))
   (g'*First.dot (vec D v) (θ x)) kernel -
   pairMean P v θ r t g g' x*(∫ z,kernel z) =
  ∑ i,θ x i*∑ j,θ x j *
   (asnSum w P I r t (compAttr D v g i) (compAttr D v g' j) kernel -
    rate P r (compAttr D v g i)*rate P t (compAttr D v g' j) *
    (∫ z,kernel z)):=by
 rw[pairMean,rtDot hp hv hg,rtDot hp hv hg',asnSumLeft,
  sum_mul,sum_mul,←sum_sub_distrib]
 refine sumExt rfl fun i _=>?_
 rw[asnSumRight]
 simp[mul_sum,sum_mul,←sum_sub_distrib]
 exact sumExt rfl fun _ _=>by ring
lemma dotBd(hv:P.Gen v) (hc:0<=C) (hθ:∀x j,|θ x j|<=C):
  ∃B₀:ℝ,0<B₀∧∀x l,|First.dot (vec D v) (θ x) l|<=B₀:=by
 obtain⟨T,hT,ht⟩:=hv.bdd
 refine⟨d*(T*C)+1,by positivity,fun x l=>?_⟩
 rw[First.dotApply]
 apply le_trans _ (leAddNNR zero_le_one)
 apply(abs_sum_le_sum_abs _ _).trans
 apply le_trans (sum_le_card_nsmul _ _ (T*C) ?_) (by simp)
 intro j _
 rw[abs_mul]
 exact mul_le_mul (ht _ _) (hθ _ _) (absNN _) hT.le
lemma pairTermBd{T U c a b x y u v s:ℝ}
  (hc:0 <= C) (he:0 <= ε) (hs:0 <= s)
  (hm:|c| <= M) (ha:|a| <= C) (hb:|b| <= C) (hy:|y| <= T) (hu:|u| <= U)
  (h:c≠0 -> |x - u| <= ε ∧ |y - v| <= ε):
  |c*(a*b*x*y*s) - c*(a*u*(b*v)) * s| <= M*C^2*(T+U)*ε*s:=by
 have hM:=(absNN _).trans hm
 have hT:=(absNN _).trans hy
 have hU:=(absNN _).trans hu
 by_cases hz:c=0
 ·rw[hz,zero_mul,zero_mul,zero_mul,sub_self,abs_zero]
  positivity
 let⟨hx,hv⟩:=h hz
 rw[show c*(a*b*x*y*s) - c*(a*u*(b*v))*s = c*(a*b)*(x*y-u*v)*s by ring,
  abs_mul,abs_mul,abs_mul,abs_mul,absOfNN hs,sq,mul_assoc (M*(C*C))]
 exact mulLeR (mul_le_mul
  (mul_le_mul hm (mul_le_mul ha hb (absNN _) hc) (by positivity) hM) (by
   rw[show x*y-u*v = y*(x-u) + u*(y-v) by ring,add_mul]
   apply(abs_add_le _ _).trans
   rw[abs_mul,abs_mul]
   exact add_le_add (mul_le_mul hy hx (absNN _) hT)
    (mul_le_mul hu hv (absNN _) hU))
   (absNN _) (by positivity)) hs
lemma pairValFac(g g':Lv B D->ℝ)(H H':ℕ->Lv B D->Lv B D->ℝ)
  (n:ℕ)(p:Ord B D):pairVal g g' H H' n p=g p.2*g' p.1*H n p.2 p.1*H' n p.2 p.1*pairBas p:=by simp[pairVal,pairBas,div_eq_mul_inv,one_mul]
section
variable(u:Surv P G (typ J) (mvng η))(Z:B.Rte)(hv:P.Gen v)(hK:aperture P.A 1<=K)(hg:g∈attributes P v)(hg':g'∈attributes P v)(hr:r≠t)(hc:0<C)(hθ:∀x j,|θ x j|<=C)(hH:∃T:ℝ,0<T∧∀ᶠ n in U,∀l j,|H n l j|<=T∧|H' n l j|<=T)(hclose:PairClose P G η K J v θ H H')
include u Z hv hK hg hg' hr hc hθ hH hclose
lemma pairLocLim:
  LimF (fun x=>locSum P (pairLoc P) (locPairs η G B K r t)
   (pairVal g g' H H') x-pairMean P v θ r t g g' x*(∫ z,kernel z))
   (typ J) (𝓝 0):=by
 obtain⟨T,hT,hb⟩:=hH
 obtain⟨V,hV,hv'⟩:=dotBd hv hc.le hθ
 obtain⟨M,hM,hm⟩:=offKer.bd contKer
 obtain⟨R,hR,_,hg₀,hr'⟩:=u.popBds Z K hv hg hg'
 have hR':0<=R:=zero_le_one.trans hR
 refine closeLim ((show LimF (fun x=>asnSum (mvng η x) P ((mvng η x).pop G B K) r t (g*First.dot (vec D v) (θ x)) (g'*First.dot (vec D v) (θ x)) kernel - pairMean P v θ r t g g' x*(∫ z,kernel z)) (typ J) (𝓝 0) from by
  simp_rw [asnSumExpand u.geo hv hg hg']
  apply pairVariableSum hc.le hθ
  intro i
  apply pairVariableSum hc.le hθ
  intro j
  have ht:=u.asnPair Z hv (compAttrMem hg i) (compAttrMem hg' j)
   hr contKer offKer hK
  simpa only[sub_self] using ht.sub_const
   (rate P r (compAttr D v g i)*rate P t (compAttr D v g' j)*(∫ z,kernel z))))
  (R^2/a*(M*R^2*(T+V))) fun ε he=>?_
 filter_upwards[u.pos,hr',(typGlobal J).eventually hb,hclose ε he] with x hx hx' hb' hh
 rw[subSubR,locSum,asnSum,mul_assoc (R^2/a)]
 apply pairErr hx hx'.1 hr (by positivity)
 intro p hp
 obtain⟨hj,hl⟩:=memPairSet.mp hp
 rw[pairValFac,Pi.mul_apply,Pi.mul_apply]
 exact pairTermBd hR' he.le (pairBasNn p) (hm _) (hg₀ p.2).1 (hg₀ p.1).2
  (hb' p.2 p.1).2 (hv' x p.2)
  (hh p.2 (memGroup.mp hl).1 p.1 (memGroup.mp hj).1 (pairDiff hr hp))
lemma pairApprox:
  Approx P J (pairLoc P) (largePairs ν G B N r t) (locPairs η G B K r t)
   pairBas (pairVal g g' H H') (pairMean P v θ r t g g'):=by
 refine⟨?_,pairLocLim u Z hv hK hg hg' hr hc hθ hH hclose⟩
 let⟨T,hT,hb⟩:=hH
 let⟨R,hR,hg₀⟩:=attributeBd u.geo hv hg
 let⟨S,hS,hg₁⟩:=attributeBd u.geo hv hg'
 let⟨M,hM,hm⟩:=pairMeanBd u.geo hv hg hg' r t hc.le hθ
 refine⟨max M (R*S*T*T),hM.trans_le (leMaxL _ _),
  fun x=>(hm x).trans (leMaxL _ _),?_⟩
 filter_upwards[hb] with n hn
 intro p _
 rw[pairValFac,abs_mul,absOfNN (pairBasNn _)]
 apply mulLeR _ (pairBasNn _)
 apply le_trans _ (leMaxR _ _)
 rw[abs_mul,abs_mul,abs_mul]
 exact mul_le_mul (mul_le_mul (mul_le_mul (hg₀ _) (hg₁ _) (absNN _) hR.le)
  (hn _ _).1 (absNN _) (by positivity)) (hn _ _).2 (absNN _) (by positivity)
end
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
namespace Cut
variable(A:Cut P G){k:ℕ}{Q:ℕ->Lv B D->RP}
def fstSignal(ν:ℕ->ℕ) (Q:ℕ->Lv B D->RP)
  (n:ℕ) (l j:Lv B D):ℝ:=
 signal A.ρ (Q n l) (pairPt (baseV ν n) P l j)
def sndSignal(ν:ℕ->ℕ) (Q:ℕ->Lv B D->RP)
  (n:ℕ) (l j:Lv B D):ℝ:=
 signal A.ρ (Q n j) (pairPt (baseV ν n) P l j)
lemma signalBds(hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n)):
  ∃T:ℝ,0<T∧∀ᶠ n in U,∀l j,
   |A.fstSignal ν Q n l j|<=T∧|A.sndSignal ν Q n l j|<=T:=by
 obtain⟨T,hT,ht⟩:=signalBd A.ρ
 exact⟨T,hT,hq.mono fun _ hn l j=>⟨ht _ (hn.bdd l) _,ht _ (hn.bdd j) _⟩⟩
lemma frontHit(s:Surv P G U (baseV ν)):
  ∀ᶠ n in U,∀l j:Lv B D,B.role l.val≠B.role j.val ->
   pairPt (baseV ν n) P l j∈Moment.disk A.ρ ->
   front P n (P.assign l.val j.val)=1:=by
 filter_upwards[s.asnClose 2 zero_lt_one] with n hn
 intro l j h hu
 let z:=pairPt (baseV ν n) P l j
 have hz:‖z‖<=2:=by
  have hu':len2 z<A.ρ^2:=by
   change 0<A.ρ^2-z.1^2-z.2^2 at hu
   unfold len2
   linarith
  exact le_of_sq_le_sq ((normSqLe z).trans (hu'.le.trans (A.upper.trans (by norm_num))))
   (by norm_num)
 let y:=pairRank (baseV ν n) P (j,l)
 have he:dist y z<=1:=by rw[dist_comm];exact hn _ _ h (.inl hz)
 have hh:‖y‖<=3:=by
  rw[dist_eq_norm] at he
  linarith[norm_sub_norm_le y z,hz,he]
 exact cutoffOne hh
lemma signalsProd{ρ c:ℝ}(z:Pt)(a b d:ℝ)(q q':RP)
  (hc:z∈Moment.disk ρ->c=1):
  c*(a*b*signal ρ q z*signal ρ q' z/d) =
   a*b*Moment.weight ρ z*q.eval z.1*q'.eval z.1/d:=by
 by_cases hz:z∈Moment.disk ρ
 ·rw[hc hz,one_mul,signal,signal]
  calc
   _=a*b*Real.sqrt (Moment.weight ρ z)^2*q.eval z.1*q'.eval z.1/d:=by ring
   _=_:=by rw[Real.sq_sqrt (Moment.weight_nonneg _ _)]
 rw[signalOff _ hz,wtOff hz]
 ring
lemma largePairEq(s:Surv P G U (baseV ν)) (hr:r≠t)
  (g g':Lv B D->ℝ) (Q:ℕ->Lv B D->RP):
  ∀ᶠ n in U,largeSum P (pairLoc P) (largePairs ν G B A.K r t)
    (pairVal g g' (A.fstSignal ν Q) (A.sndSignal ν Q)) n =
   pairSum (baseV ν n) P ((baseV ν n).pop G B A.K) r t g g'
    (Moment.weight A.ρ) (Q n):=by
 filter_upwards[A.frontHit s] with n hn
 rw[largeSum,largePairs,pairSet,sum_product,pairSum]
 refine congrArg (fun z:ℝ=>z/n^2) ?_
 refine sumExt rfl fun j hj=>sumExt rfl fun l hl=>?_
 exact signalsProd (ρ:=A.ρ) (c:=front P n (P.assign l.val j.val))
  (pairPt (baseV ν n) P l j) (g l) (g' j)
  |slp B D l-slp B D j| (Q n l) (Q n j) (hn _ _ (by
   rw[(memGroup.mp hl).2,(memGroup.mp hj).2]
   exact hr))
end Cut
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
lemma meanSumTendsto{α:Type*} (I:Fset α) (f:α->Τ->ℝ)
  (h:∀i∈I,LimF (mean P J (f i)) nested (𝓝 0)):
  LimF (mean P J (fun x=>∑ i∈I,f i x)) nested (𝓝 0):=by
 induction I using Finset.induction_on with
 | empty =>
  refine constLim.congr fun n=>?_
  simp[sum_empty]
  exact(meanZero P J n).symm
 | @insert i I hi ih =>
  have ht:=(h i (mem_insert_self _ _)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
  rw[add_zero] at ht
  refine ht.congr fun n=>?_
  simpa[sum_insert hi,one_mul] using
   (meanLin P J (f i) (fun x=>∑ j∈I,f j x) 1 1 n).symm
namespace Cut
variable(A:Cut P G){k:ℕ}{Q:ℕ->Lv B D->RP}
section
variable(s:Surv P G U (baseV ν))(u:Surv P G (typ J) (mvng η))(Z:B.Rte)(hv:P.Gen v)
include s u Z hv
lemma pairMeanZero
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
  (hz:A.Vanishes (baseV ν) v Q)
  (hN:aperture P.A 4<=A.K) (hK:aperture P.A 1<=K) (hJ:aperture P.A 4<=J)
  (hi:∀ᶠ x in typ J,(mvng η x).pop G B K ⊆
   (baseV ν x.2.1).pop G B A.K)
  (hc:0<C) (hθ:∀x j,|θ x j|<=C)
  (hclose:PairClose P G η K J v θ (A.fstSignal ν Q) (A.sndSignal ν Q))
  (hg:g∈attributes P v) (hg':g'∈attributes P v) (hr:r≠t):
  LimF (mean P J (pairMean P v θ r t g g')) nested (𝓝 0):=
 (pairMass s u Z hv hN hK hi hr).of_zero hJ
  (pairApprox u Z hv hK hg hg' hr hc hθ (A.signalBds hq) hclose)
  ((by
   apply(A.popPairWtd s Z (fun _=>rfl) hv hq hz hg hg' hr
    (Moment.contWt _) (fun _ h=>wtOff h)).congr'
   exact(A.largePairEq s hr g g' Q).mono fun _ hn=>hn.symm))
end
end Cut
end
section
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K N:ℕ}{r t:F3}{g g':Lv B D->ℝ}
variable{ν η:ℕ->ℕ}{θ:Τ->Fin d->ℝ}{M C ε:ℝ}{φ:Pt->ℝ}
  {H H':ℕ->Lv B D->Lv B D->ℝ}
variable{A:Cut P G}{Q:ℕ->Lv B D->RP}{k:ℕ}
lemma sclRankSpread{x:Τ} {p:Idx} (h:0<x.1)
  (hp:p∈box x.2.2 (K*x.1)):
  dist (P.sclRank 0 x.2.1 p) (P.sclRank 0 x.2.1 x.2.2) <=
   ((x.1:ℝ)/x.2.1)*(‖P.A.toContinuousLinearMap‖*K):=by
 rw[dist_eq_norm]
 have he:P.sclRank 0 x.2.1 p-P.sclRank 0 x.2.1 x.2.2 =
   ((x.1:ℝ)/x.2.1)•P.sclRank x.2.2 x.1 p:=by
  rw[Phys.sclRank,Phys.sclRank,Phys.sclRank,←smul_sub,←map_sub,
   ←idxRealSub,subSubR,smul_smul,div_mul_eq_mul_div,
   mul_inv_cancel₀ (by positivity:(x.1:ℝ)≠0),one_div]
 rw[he,norm_smul,Real.norm_eq_abs,absOfNN (by positivity:0<=(x.1:ℝ)/x.2.1)]
 exact mulLeL (rankBd h hp) (by positivity)
lemma typSpread(P:B.Phys D) (J K:ℕ) (he:0<ε):
  ∀ᶠ x in typ J,∀p∈box x.2.2 (K*x.1),
   dist (P.sclRank 0 x.2.1 p) (P.sclRank 0 x.2.1 x.2.2)<=ε:=by
 have hh:=(typScl J).mul_const (‖P.A.toContinuousLinearMap‖*K)
 rw[zero_mul] at hh
 filter_upwards[hh.eventually (gt_mem_nhds he),
  (typLoc J).eventually (evGt 0)] with x hx ht
 exact fun _ hp=>(sclRankSpread ht hp).trans (le_of_lt hx)
lemma Surv.typHit(s:Surv P G U (baseV ν)) (J:ℕ)
  (hK:aperture P.A 1<=K) (he:0<ε):
  ∀ᶠ x in typ J,∀l j:Lv B D,B.role l.val≠B.role j.val ->
   micro P x (P.assign l.val j.val)≠0->∀p:B.Nd,p.val∈box x.2.2 (K*x.1) ->
   dist (pairPt (baseV ν x.2.1) P l j) ((baseV ν x.2.1).pos P p)<=ε:=by
 let M:=‖P.A.toContinuousLinearMap‖*J+1
 let e:=min 1 (ε/3)
 have he':0<e:=by unfold e;positivity
 filter_upwards[typSpread P J K he',typCtr J,
  (typLoc J).eventually (evGt 0),
  (typGlobal J).eventually ((evGt 0).filter_mono ULe),
  (typGlobal J).eventually (s.asnClose M he')] with x hx hc ht hn ha
 intro l j hr hm p hp
 let y:=pairRank (baseV ν x.2.1) P (j,l)
 let z:=P.sclRank 0 x.2.1 x.2.2
 have hy:dist y z<=e:=
  hx _ (boxMono (Nat.mul_le_mul_right _ hK) (microBox ht hm))
 have hu:dist (pairPt (baseV ν x.2.1) P l j) y<=e:=ha _ _ hr (.inr (by
  rw[dist_eq_norm] at hy
  exact(sub_le_iff_le_add'.mp ((norm_sub_norm_le y z).trans hy)).trans
   (add_le_add (rankBd hn hc) (min_le_left _ _))))
 have hv:dist z ((baseV ν x.2.1).pos P p)<=e:=by
  rw[dist_comm]
  exact hx _ hp
 exact(dist_triangle _ y _).trans ((add_le_add hu ((dist_triangle _ z _).trans
  (add_le_add hy hv))).trans (by have hu:e<=ε/3:=min_le_right _ _;linarith))
lemma FlagFit.pairClose(hfit:FlagFit A v ν Q θ J K)
  (s:Surv P G U (baseV ν))
  (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
  (hK:aperture P.A 1<=K):
  PairClose P G η K J v θ (A.fstSignal ν Q) (A.sndSignal ν Q):=by
 intro e he
 let⟨b,hb,hb'⟩:=signalClose A.ρ (half_pos he)
 filter_upwards[hfit _ (half_pos he),(typGlobal J).eventually hq,
  s.typHit J hK hb] with x hx hq' ht
 intro l hl j hj hd hm
 let z:=pairPt (baseV ν x.2.1) P l j
 have estimate (u:Lv B D) (hu:u∈(mvng η x).pop G B K):
   |signal A.ρ (Q x.2.1 u) z-First.dot (vec D v) (θ x) u|<=e:=by
  let⟨_,⟨⟨p,r⟩,hp,hp',_⟩⟩:=memAct.mp (memPop.mp hu)
  have hpos:p.val∈box x.2.2 (K*x.1):=
   (memNodes (w:=mvng η x) (B:=B) (J:=K) (p:=p)).mp hp'
  have hrow:B.rAt p r=u.val:=hp
  have hu':B.live D (B.rAt p r):=by rw[hrow];exact u.property
  have hf:=hx p hpos r hu'
  rw[show(⟨B.rAt p r,hu'⟩:Lv B D)=u from Subtype.ext hrow] at hf
  exact(abs_sub_le _ _ _).trans ((add_le_add (hb' _ (hq'.bdd u) z _ (ht l j hd hm p hpos)) hf).trans_eq (add_halves e))
 exact⟨estimate l hl,estimate j hj⟩
end
end
section
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ι:Type*}{F:Filter ι}{Y:ι->Vw}{N:ℕ}{ν η:ℕ->ℕ}
  {Q:ℕ->Lv B D->RP}{θ:Τ->Fin d->ℝ}
  {C ε:ℝ}{k:ℕ}{g:Lv B D->ℝ}
section
def flagAmount(w:Vw)(P:B.Phys D)(K:ℕ)(g:Lv B D->ℝ)
  (ψ:Pt->ℝ):=(∑ i∈flagSet w B D K,ψ (flagRank w P i)*(flagBas P i*g (flagLab i)))/(w.R:ℝ)^2
lemma flagAmountEq(w:Vw)(P:B.Phys D)(K:ℕ)(g:Lv B D->ℝ)
  (ψ:Pt->ℝ):
  flagAmount w P K g ψ=∑ r:F3,amount w.q w.R K (fun p =>
   observable P r g p*ψ (P.sclRank w.q w.R p)):=by
 rw[flagAmount,sumFlagSet,sum_comm,sum_div]
 refine sumExt rfl fun r _=>?_
 unfold amount
 congr 1
 let f (p:B.Nd):=observable P r g p.val*ψ (w.pos P p)
 calc
  _=∑ p∈w.nodes B K,f p:=by
   refine sumExt rfl fun p _=>?_
   unfold f
   rw[observable,clsNode]
   split
   ·exact mul_comm _ _
   rw[zero_mul]
  _=_:=by
   rw[nodesSum]
   refine sumExt rfl fun p _=>?_
   unfold f observable cls
   dsimp only
   split
   ·rfl
   rw[zero_mul]
lemma Surv.flagLim(s:Surv P G F Y)(hv:P.Gen v)
  (hg:g∈attributes P v){M:ℝ}{ψ:Pt->ℝ}
  (hψ:Cts ψ)(hs:Off ψ M)(hk:aperture P.A M<=K):
  LimF (fun i=>flagAmount (Y i) P K g ψ) F (𝓝 (totalIntensity P g*∫ z,ψ z)):=by
 simp_rw [flagAmountEq]
 rw[totalIntensity,sum_mul]
 obtain⟨f,hf,he⟩:=hg
 refine tendsto_finsetSum _ fun r _=>?_
 simp_rw [observableEq s.geo he,rtEq s.geo he]
 exact s.liveLim hv r (hf r) hψ hs hk
lemma flagBasPos(hp:P.Geom)(i:LiveFlag B D):0<flagBas P i:=hp.spdPos _
lemma flagBasBd(hp:P.Geom)(K:ℕ):
  ∃C:ℝ,0<C∧∀w:Vw,0<w.R ->
   (∑ i∈flagSet w B D K,flagBas P i)<=C*(w.R:ℝ)^2:=by
 obtain⟨M,hM,hu⟩:=hp.upper
 have hh:0<cap K:=by unfold cap;positivity
 refine⟨cap K*(3*M),by positivity,fun w hr=>?_⟩
 have hc:((flagSet w B D K).card:ℝ)<=cap K*(w.R:ℝ)^2*3:=by
  have he:(flagSet w B D K).card<=(w.nodes B K ×ˢ (univ:Fset (F3))).card:=
   card_le_card_of_injOn Subtype.val (fun _ hi=>mem_subtype.mp hi)
    Subtype.val_injective.injOn
  rw[card_product,card_univ,Fintype.card_fin] at he
  exact(Nat.cast_le.mpr he).trans (by push_cast;gcongr;exact nodesCardLe w B K hr)
 apply(sum_le_card_nsmul _ _ M (fun i _=>hu _ i.property)).trans
 rw[nsmul_eq_mul]
 exact(mulLeR hc hM.le).trans_eq (by ring)
lemma memLargeFlgs{i:LiveFlag B D} {n:ℕ}:
  i∈largeFlgs B D N n↔flagLoc i∈box 0 (N*n):=
 memFlagSet (w:=baseV id n) (K:=N) (i:=i)
lemma memLocFlgs{i:LiveFlag B D} {x:Τ}:
  i∈locFlgs B D K x↔flagLoc i∈box x.2.2 (K*x.1):=
 memFlagSet (w:=mvng id x) (K:=K) (i:=i)
lemma flagMass(s:Surv P G U (baseV ν)) (u:Surv P G (typ J) (mvng η))
  (hv:P.Gen v) (hN:aperture P.A 4<=N) (hK:aperture P.A 1<=K) (hJ:J+1<=N):
  Mass P J flagLoc (largeFlgs B D N) (locFlgs B D K) (flagBas P)
   (totalIntensity P 1):=by
 have ho:(1:Lv B D->ℝ)∈attributes P v:=(attributes P v).one_mem
 refine⟨.of_forall fun _ i _=>(flagBasPos s.geo i).le,?_,
  (by
   have he:=(typScl J).const_mul (K:ℝ)
   rw[mul_zero] at he
   filter_upwards[typCtr J,he.eventually (gt_mem_nhds zero_lt_one),
    (typGlobal J).eventually ((evGt 0).filter_mono ULe)]
    with x hx hh hn
   have hk:K*x.1<=x.2.1:=by
    rw[←mul_div_assoc] at hh
    exact_mod_cast ((div_lt_one (Nat.cast_pos.mpr hn:(0:ℝ)<x.2.1)).mp hh).le
   have hm:K*x.1+J*x.2.1<=N*x.2.1:=by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hJ)
    rw[Nat.add_mul,one_mul]
    omega
   intro i hi
   exact memLargeFlgs.mpr (boxMono hm (memBoxAdd (memLocFlgs.mp hi) hx))),?_,?_⟩
 ·obtain⟨M,hM,hu⟩:=flagBasBd s.geo N
  exact⟨M,hM,s.pos.mono fun n hn=>hu (baseV ν n) hn⟩
 ·have hh:=s.flagLim hv ho contCutoff offCutoff hN
  simp only[flagAmount,Pi.one_apply,mul_one] at hh
  exact hh
 have hh:=u.flagLim hv ho contKer offKer hK
 simp only[flagAmount,Pi.one_apply,mul_one] at hh
 exact hh
end
section
variable{T:Type*}[FinT T]
lemma flagAmountLin(w:Vw)(P:B.Phys D)(K:ℕ)
  (f:T->Lv B D->ℝ)(c:T->ℝ):
  flagAmount w P K (∑ j,c j•f j) kernel=∑ j,c j*flagAmount w P K (f j) kernel:=by
 simp only[flagAmount,Finset.sum_apply,Pi.smul_apply,smEqMul,←mul_div_assoc,←sum_div,
  mul_sum]
 congr 1
 conv_rhs=>rw[sum_comm]
 exact sumExt rfl fun _ _=>sumExt rfl fun _ _=>by ring
lemma flagMulZero{f c:ι->ℝ} (hf:LimF f F (𝓝 0)) (hc:0<=C)
  (hu:∀i,|c i|<=C):
  LimF (fun i=>c i*f i) F (𝓝 0):=by
 refine toZero C fun e he=>?_
 filter_upwards[hf.abs.eventually (gt_mem_nhds (show |0|<e by simpa using he))]
  with i hi
 rw[abs_mul]
 exact mul_le_mul (hu i) (le_of_lt hi) (absNN _) hc
section
variable(u:Surv P G (typ J) (mvng η))(hv:P.Gen v)(hK:aperture P.A 1<=K)
include u hv hK
lemma Surv.flagFin
  {f:T->Lv B D->ℝ} (hf:∀j,f j∈attributes P v)
  {c:Τ->T->ℝ} (hc:0<=C) (hu:∀x j,|c x j|<=C):
  let a:=fun x=>∑ j,c x j•f j
  ∃M:ℝ,0<M∧(∀x,|totalIntensity P (a x)|<=M) ∧
   LimF (fun x=>flagAmount (mvng η x) P K (a x) kernel -
    totalIntensity P (a x)*∫ z,kernel z) (typ J) (𝓝 0):=by
 let a:=fun x=>∑ j,c x j•f j
 let y:=fun j=>totalIntensity P (f j)
 have he (x:Τ):totalIntensity P (a x)=∑ j,c x j*y j:=by
  unfold a
  have H:=faithful u.geo hv
  rw[H.sum _ _ (fun j _=>(attributes P v).smul_mem (hf j) _)]
  exact sumExt rfl fun j _=>H.smul _ _ (hf j)
 have hn:0<=∑ j,C*|y j|:=sum_nonneg fun _ _=>mulNN hc (absNN _)
 refine⟨(∑ j,C*|y j|)+1,by positivity,fun x=>?_,?_⟩
 ·rw[he]
  apply le_trans _ (leAddNNR zero_le_one)
  apply(abs_sum_le_sum_abs _ _).trans
  refine sumLe fun j _=>?_
  rw[abs_mul]
  exact mulLeR (hu x j) (absNN _)
 let e (j:T) (x:Τ):=
  flagAmount (mvng η x) P K (f j) kernel-y j*∫ z,kernel z
 have ht (j:T):LimF (e j) (typ J) (𝓝 0):=by
  simpa only[e,y,sub_self] using
   (u.flagLim hv (hf j) contKer offKer hK).sub_const
    (totalIntensity P (f j)*∫ z,kernel z)
 have hl:=tendsto_finsetSum (univ:Fset T) fun j _ =>
  flagMulZero (c:=fun x=>c x j) (ht j) hc (fun x=>hu x j)
 rw[sum_const_zero] at hl
 refine hl.congr fun x=>?_
 rw[he]
 simp only[e,flagAmountLin,mul_sub,sum_sub_distrib,sum_mul,mul_assoc]
end
end
section
lemma locFlagErr(hp:P.Geom) (η:ℕ->ℕ)
  (f:ℕ->LiveFlag B D->ℝ) (b:Τ->Lv B D->ℝ)
  (hc:0<=C) (h:∀e:ℝ,0<e->∀ᶠ x in typ J,
   ∀i∈locFlgs B D K x,micro P x (flagLoc i)≠0 ->
    |f x.2.1 i-b x (flagLab i)|<=C*e):
  LimF (fun x =>
   locSum P flagLoc (locFlgs B D K) (fun n i=>flagBas P i*f n i) x -
    flagAmount (mvng η x) P K (b x) kernel) (typ J) (𝓝 0):=by
 obtain⟨M,_,hm⟩:=flagBasBd hp K
 refine toZero (M*C) fun e he=>?_
 filter_upwards[h e he,(typLoc J).eventually (evGt 0)] with x hx hr
 let V:=locFlgs B D K x
 let t (i:LiveFlag B D):=micro P x (flagLoc i)
 change |(∑ i∈V,t i*(flagBas P i*f x.2.1 i))/(x.1:ℝ)^2 -
  (∑ i∈V,t i*(flagBas P i*b x (flagLab i)))/(x.1:ℝ)^2|<=_
 rw[←sub_div,abs_div,absOfNN (sqNN (x.1:ℝ)),div_le_iff₀ (by positivity),
  ←sum_sub_distrib]
 apply(abs_sum_le_sum_abs _ _).trans
 refine le_trans (b:=∑ i∈V,flagBas P i*(C*e)) ?_ ?_
 ·refine sumLe fun i hi=>?_
  have hb:=(flagBasPos hp i).le
  by_cases hz:t i=0
  ·rw[hz,zero_mul,zero_mul,sub_zero,abs_zero]
   exact mulNN hb (mulNN hc he.le)
  rw[←mul_sub,←mul_sub,abs_mul,abs_mul,absOfNN hb]
  exact(mul_le_of_le_one_left (mulNN hb (absNN _))
   ((show |micro P x (flagLoc i)|<=1 from by
    rw[micro,absOfNN (kerNn _),kernel,Moment.weight]
    refine max_le zero_le_one ?_
    rw[one_pow]
    exact(sub_le_self _ (sqNN _)).trans (sub_le_self _ (sqNN _))))).trans (mulLeL (hx i hi hz) hb)
 rw[←sum_mul]
 exact(mulLeR (hm (mvng id x) hr)
  (mulNN hc he.le)).trans_eq (by change M*(x.1:ℝ)^2*(C*e)=_;ring)
lemma FlagFit.close{A:Cut P G} (h:FlagFit A v ν Q θ J K)
  {e:ℝ} (he:0<e):
  ∀ᶠ x in typ J,∀i∈locFlgs B D K x,
   |flagSignal A.ρ P ν Q x.2.1 i-First.dot (vec D v) (θ x) (flagLab i)|<=e:=by
 filter_upwards[h e he] with x hx
 exact fun i hi=>hx i.val.1 (memLocFlgs.mp hi) i.val.2 i.property
lemma flagApproxOf(hp:P.Geom) (J K N:ℕ)
  {f:ℕ->LiveFlag B D->ℝ} {m:Τ->ℝ}
  (hb:∃M:ℝ,0<M∧∀x,|m x|<=M)
  (hf:∃T:ℝ,0<T∧∀ᶠ n in U,∀i,|f n i|<=T)
  (ht:LimF (fun x =>
   locSum P flagLoc (locFlgs B D K) (fun n i=>flagBas P i*f n i) x -
    m x*∫ z,kernel z) (typ J) (𝓝 0)):
  Approx P J flagLoc (largeFlgs B D N) (locFlgs B D K) (flagBas P)
   (fun n i=>flagBas P i*f n i) m:=by
 let⟨M,hM,hu⟩:=hb
 let⟨T,_,hv⟩:=hf
 refine⟨⟨max M T,hM.trans_le (leMaxL _ _),fun x=>(hu x).trans (leMaxL _ _),
  ?_⟩,ht⟩
 filter_upwards[hv] with n hn
 intro i _
 have hh:=(flagBasPos hp i).le
 rw[abs_mul,absOfNN hh,mul_comm (max M T)]
 exact mulLeL ((hn i).trans (leMaxR _ _)) hh
lemma flagSqErr{s t e M:ℝ}(hm:|s|<=M)
  (h₁:|s-t|<=1)(he:|s-t|<=e):
  |s^2-t^2|<=(2*M+1)*e:=by
 have ht:|t|<=M+1:=by
  have hh:=abs_sub_le t s 0
  rw[sub_zero,sub_zero,absSubC t s] at hh
  linarith
 rw[sq_sub_sq,abs_mul]
 exact mul_le_mul ((abs_add_le s t).trans (by linarith)) he (absNN _)
  (by linarith[absNN s])
lemma flagAmountSmul(w:Vw)(P:B.Phys D)(K:ℕ)
  (g:Lv B D->ℝ)(c:ℝ):
  flagAmount w P K (c•g) kernel=c*flagAmount w P K g kernel:=by
 rw[flagAmount,flagAmount,←mul_div_assoc,mul_sum]
 congr 1
 refine sumExt rfl fun i _=>?_
 rw[Pi.smul_apply,smEqMul]
 ring
lemma flagProdErr{a b s t u e M T W:ℝ}
  (hm:|u|<=M) (hs:|s|<=T) (hb:|b|<=W)
  (ha:|a-b|<=e) (ht:|s-t|<=e):
  |u*a*s-b*(u*t)|<=M*(T+W)*e:=by
 rw[show u*a*s-b*(u*t)=u*((a-b)*s+b*(s-t)) by ring,abs_mul,mul_assoc M]
 refine mul_le_mul hm ((abs_add_le _ _).trans ?_) (absNN _) ((absNN _).trans hm)
 rw[abs_mul,abs_mul]
 exact(add_le_add (mul_le_mul ha hs (absNN _) ((absNN _).trans ha))
  (mul_le_mul hb ht (absNN _) ((absNN _).trans hb))).trans_eq (by ring)
lemma momFacCont(ρ:ℝ)(p:Moment.Poly):Cts (momFac ρ p):=(Moment.contWt _).sqrt.mul (Moment.contVal _)
lemma momFacOff(ρ:ℝ) (p:Moment.Poly):Off (momFac ρ p) (|ρ|+1):=by
 apply(Transverse.fitsDisk ρ).off
 intro z hz
 rw[momFac,wtOff hz,Real.sqrt_zero,zero_mul]
def ctrFac(P:B.Phys D)(ρ:ℝ)(p:Moment.Poly)(x:Τ):=momFac ρ p (P.sclRank 0 x.2.1 x.2.2)
lemma momFacClose(P:B.Phys D)(ν:ℕ->ℕ)(J:ℕ)
  (ρ:ℝ)(p:Moment.Poly){e:ℝ}(he:0<e):
  ∀ᶠ x in typ J,∀i:LiveFlag B D,micro P x (flagLoc i)≠0 ->
   |momFac ρ p (flagRank (baseV ν x.2.1) P i)-ctrFac P ρ p x|<=e:=by
 obtain⟨β,hβ,hc⟩:=Metric.uniformContinuous_iff.mp
  ((momFacOff ρ p).compact.uniformContinuous_of_continuous
   (momFacCont _ _)) e he
 filter_upwards[(typScl J).eventually (gt_mem_nhds hβ),
  (typLoc J).eventually (evGt 0)] with x hx ht
 intro i hi
 rw[←Real.dist_eq]
 exact(hc ((globalDifference ht hi).trans_lt hx)).le
namespace Cut
variable(A:Cut P G)
lemma flagSignalBd(hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n)):
  ∃T:ℝ,0<T∧∀ᶠ n in U,∀i:LiveFlag B D,|flagSignal A.ρ P ν Q n i|<=T:=by
 obtain⟨T,hT,ht⟩:=signalBd A.ρ
 exact⟨T,hT,hq.mono fun _ hn i=>ht _ (hn.bdd (flagLab i)) _⟩
section
variable(u:Surv P G (typ J) (mvng η))(hv:P.Gen v)(hK:aperture P.A 1<=K)(hc:0<C)(hθ:∀x j,|θ x j|<=C)(hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))(hfit:FlagFit A v ν Q θ J K)
include u hv hK hc hθ hq hfit
lemma energyApprox:
  Approx P J flagLoc (largeFlgs B D A.K) (locFlgs B D K) (flagBas P)
   (A.energyVal ν Q) (fun x=>totalIntensity P (First.dot (vec D v) (θ x)^2)):=by
 obtain⟨M,hM,hm,hl⟩:=by
  let f:=fun j:Fin d × Fin d =>
   First.col (vec D v) j.1*First.col (vec D v) j.2
  let c:=fun x (j:Fin d × Fin d)=>θ x j.1*θ x j.2
  have hf:∀j,f j∈attributes P v:=
   fun j=>(attributes P v).mul_mem (coordMem _ _ j.1) (coordMem _ _ j.2)
  have hb (x:Τ) (j:Fin d × Fin d):|c x j|<=C*C:=by
   unfold c
   rw[abs_mul]
   exact mul_le_mul (hθ x _) (hθ x _) (absNN _) hc.le
  have he (x:Τ):(∑ j,c x j•f j)=First.dot (vec D v) (θ x)^2:=by
   rw[sq,First.dot,Fintype.sum_prod_type,sum_mul_sum]
   simp only[f,c,smul_mul_assoc,mul_smul_comm,mul_smul]
   exact sumExt rfl fun _ _=>sumExt rfl fun _ _=>smul_comm _ _ _
  simpa only[he] using u.flagFin hv hK hf (mulNN hc.le hc.le) hb
 obtain⟨T,hT,ht⟩:=A.flagSignalBd hq
 let f:=fun n i=>flagSignal A.ρ P ν Q n i^2
 let b:=fun x=>First.dot (vec D v) (θ x)^2
 refine flagApproxOf (f:=f) u.geo J K A.K ⟨M,hM,hm⟩ ⟨T^2,by positivity,?_⟩ ?_
 ·filter_upwards[ht] with n hn
  intro i
  rw[show f n i=_ from rfl,abs_pow]
  exact pow_le_pow_left₀ (absNN _) (hn i) 2
 have he:∀e:ℝ,0<e->∀ᶠ x in typ J,
   ∀i∈locFlgs B D K x,micro P x (flagLoc i)≠0 ->
    |f x.2.1 i-b x (flagLab i)|<=(2*T+1)*e:=by
  intro e he
  filter_upwards[(typGlobal J).eventually ht,hfit.close he,hfit.close zero_lt_one]
   with x hx hd ho
  intro i hi _
  exact flagSqErr (hx i) (ho i hi) (hd i hi)
 have ha:=locFlagErr u.geo η f b (by positivity:0<=2*T+1) he
 simpa only[b,sub_add_sub_cancel,zero_add] using ha.add hl
lemma momApprox (hg:g∈attributes P v)
  (hz:∀j,totalIntensity P (g*First.col (vec D v) j)=0) (p:Moment.Poly):
  Approx P J flagLoc (largeFlgs B D A.K) (locFlgs B D K) (flagBas P)
   (A.momVal ν Q g p) 0:=by
 obtain⟨M,hM,hm⟩:=attributeBd u.geo hv hg
 obtain⟨T,hT,ht⟩:=A.flagSignalBd hq
 obtain⟨W,hW,hw⟩:=(momFacOff A.ρ p).bd (momFacCont _ _)
 let f (n:ℕ) (i:LiveFlag B D):=
  g (flagLab i)*momFac A.ρ p (flagRank (baseV ν n) P i) *
   flagSignal A.ρ P ν Q n i
 let b:=fun x=>ctrFac P A.ρ p x•(g*First.dot (vec D v) (θ x))
 refine flagApproxOf (f:=f) (m:=0) u.geo J K A.K
  ⟨1,zero_lt_one,fun _=>by simp⟩ ⟨M*W*T,by positivity,?_⟩ ?_
 ·filter_upwards[ht] with n hn
  intro i
  unfold f
  rw[abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (hm _) (hw _) (absNN _) hM.le)
   (hn i) (absNN _) (mulNN hM.le hW.le)
 have he:∀e:ℝ,0<e->∀ᶠ x in typ J,
   ∀i∈locFlgs B D K x,micro P x (flagLoc i)≠0 ->
    |f x.2.1 i-b x (flagLab i)|<=M*(T+W)*e:=by
  intro e he
  filter_upwards[(typGlobal J).eventually ht,hfit.close he,
   momFacClose P ν J A.ρ p he] with x hx hd ho
  intro i hi hu
  exact flagProdErr (hm (flagLab i)) (hx i) (hw _) (ho i hu) (hd i hi)
 have ha:=locFlagErr u.geo η f b (by positivity:0<=M*(T+W)) he
 have hb:LimF (fun x=>flagAmount (mvng η x) P K (b x) kernel) (typ J) (𝓝 0):=by
  simp only[b,flagAmountSmul]
  exact flagMulZero ((by
   let f:=fun j=>g*First.col (vec D v) j
   have hf:∀j,f j∈attributes P v:=
    fun j=>(attributes P v).mul_mem hg (coordMem _ _ j)
   have he (x:Τ):(∑ j,θ x j•f j)=g*First.dot (vec D v) (θ x):=by
    simp only[First.dot,mul_sum,mul_smul_comm,f]
   have h0 (x:Τ):totalIntensity P (g*First.dot (vec D v) (θ x))=0:=by
    rw[(faithful u.geo hv).expand (coordMem P v) hg]
    simp only[hz,zero_mul,sum_const_zero]
   obtain⟨_,_,_,ht⟩:=u.flagFin hv hK hf hc.le hθ
   simpa only[he,h0,zero_mul,sub_zero] using ht)) hW.le (fun _=>hw _)
 simpa only[Pi.zero_apply,zero_mul,sub_zero,sub_add_cancel,zero_add] using ha.add hb
end
end Cut
end
end
open Arrays
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
namespace Cut
variable(A:Cut P G)
lemma nonzero(s:Surv P G U (baseV ν)) (u:Surv P G (typ J) (mvng η))
  (Z:B.Rte) (hv:P.Gen v) (hs:B.Spans D v) (hr:B.Redraws D v)
  (he:0<ε) (hq:∀ᶠ n in U,A.Solves (baseV ν n) v ε n k (Q n))
  (hJ:aperture P.A 4<=J) (hN:J+1<=A.K) (hK:aperture P.A 1<=K)
  (hc:0<C) (hθ:∀x j,|θ x j|<=C) (hfit:FlagFit A v ν Q θ J K):
  ¬A.Vanishes (baseV ν) v Q:=by
 intro hz
 have hn:=hJ.trans ((Nat.le_succ J).trans hN)
 have hi:=s.includes K hN η
 have ht:LimF (mean P J (fun x=>totalIntensity P ((First.dot (vec D v) (θ x))^2))) nested (𝓝 0):=by
  obtain⟨f,hf,he⟩:=quadIdentity s.geo hv hs hr
  simp_rw [he]
  refine meanSumTendsto univ (fun r x=>∑ t∈univ.erase r,
   ∑ j:Fin d,pairMean P v θ r t (f r j) (First.col (vec D v) j) x) ?_
  intro r _
  refine meanSumTendsto (univ.erase r) (fun t x =>
   ∑ j:Fin d,pairMean P v θ r t (f r j) (First.col (vec D v) j) x) ?_
  intro t ht
  exact meanSumTendsto univ (fun j=>pairMean P v θ r t (f r j) (First.col (vec D v) j))
   fun j _=>A.pairMeanZero s u Z hv hq hz hn hK hJ hi hc hθ (hfit.pairClose s hq hK)
    (hf r j) (coordMem _ _ j) (mem_erase.mp ht).1.symm
 have hh:=ht.sub ((flagMass s u hv hn hK hN).compare hJ
  (A.energyApprox u hv hK hc hθ hq hfit))
 simp only[sub_sub_cancel,sub_zero] at hh
 have hl:=nestedGlobal.eventually (A.energyLo s Z he hq)
 obtain⟨n,h₁,h₂⟩:=nestedEx
  (hl.and (hh.eventually (gt_mem_nhds (half_pos he))))
 rw[←A.largeEnergy] at h₁
 exact(not_lt.mpr h₁) h₂
end Cut
end
section
section
lemma detectable{E X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace X] {T:Set X} {W:ℕ->Set X}
  (hd:∀x∈T,∀ε:ℝ,0<ε->∀ᶠ n in U,∃y∈W n,dist y x<ε)
  (f:E->X->ℝ) (hf:Cts (fun z:E × X=>f z.1 z.2))
  (hl:∀(c:ℝ) a x,f (c•a) x=c*f a x)
  (ht:∀a,(∀x∈T,f a x=0)->a=0):
  ∀ᶠ n in U,∀a,(∀x∈W n,f a x=0)->a=0:=by
 by_contra hn
 have hh:∀ᶠ n in U,∃a:E,(∀x∈W n,f a x=0)∧‖a‖=1:=by
  filter_upwards[Ultrafilter.eventually_not.mpr hn] with n he
  push Not at he
  have⟨a,ha,ha'⟩:=he
  exact⟨‖a‖⁻¹•a,fun x hx=>by rw[hl,ha x hx,mul_zero],
   by rw[norm_smul,Real.norm_eq_abs,absOfPos (by positivity:0<‖a‖⁻¹),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha')]⟩
 let R (n:ℕ) (a:E):=(∀x∈W n,f a x=0)∧‖a‖=1
 let a:=fun n=>if h:∃a,R n a then h.choose else 0
 have ha:∀ᶠ n in U,R n (a n):=by
  filter_upwards[hh] with n hn
  rw[show a n=hn.choose from dif_pos hn]
  exact hn.choose_spec
 have⟨b,hb,hb'⟩:=(isCompact_sphere (0:E) 1).ultrafilter_le_nhds
  ((Ultrafilter.of (atTop:Filter ℕ)).map a)
  (le_principal_iff.mpr (ha.mono fun _ h=>mem_sphere_zero_iff_norm.mpr h.2))
 have hb₀:LimF a U (𝓝 b):=hb'
 have he:b=0:=by
  apply ht
  intro x hx
  by_contra hn
  have hu:{z:E × X | f z.1 z.2≠0}∈𝓝 (b,x):=
   (isOpen_ne_fun hf continuous_const).mem_nhds hn
  have⟨A,hA,B,hB,h⟩:=mem_nhds_prod_iff.mp hu
  have⟨ε,hε,hε'⟩:=Metric.mem_nhds_iff.mp hB
  have⟨n,h₁,h₂,y,hy,hy'⟩:=(ha.and ((hb₀.eventually hA).and (hd x hx ε hε))).exists
  exact h (show(a n,y)∈A ×ˢ B from⟨h₂,hε' (Metric.mem_ball.mpr hy')⟩) (h₁.1 y hy)
 exact zero_ne_one ((by rw[he,norm_zero]:(0:ℝ)=‖b‖).trans
  (mem_sphere_zero_iff_norm.mp hb))
end
section
def stOn{T σ:Type*}(x:T ->σ->ℝ)(I:Fset T)(h:T->ℝ):Prop:=∀f g k:T->ℝ,f∈evalOn x 6 ->g∈evalOn x 6 ->k∈evalOn x 6 ->
  (∀i∈I,f i+h i*g i+(h i)^2*k i=0) ->f=0∧g=0∧k=0
lemma quadCoeffs(a b c:ℝ)
  (h:∀t:ℝ,|t|<1->a+t*b+t^2*c=0):
  a=0∧b=0∧c=0:=by
 have h₀:=h 0 (by norm_num)
 have h₁:=h (1/2) (by norm_num)
 have h₂:=h (-1/2) (by norm_num)
 constructor
 ·linarith
 constructor <;> linarith
end
section
lemma stable {T σ:Type*} [FinT σ] (x:T->σ->ℝ)
  (I:ℕ->Fset T) (h:ℕ->T->ℝ)
  (hd:∀ i,∀ t:ℝ,|t|<1->∀ ε:ℝ,0<ε->∀ᶠ n in U,∃ l∈I n,
   dist (x l) (x i)<ε∧|h n l-t|<ε) :
  ∀ᶠ n in U,stOn x (I n) (h n):=by
 let T₀:Set ((σ->ℝ) × ℝ):={y | ∃ i,y.1=x i∧|y.2|<1}
 let W (n:ℕ):Set ((σ->ℝ) × ℝ):={y | ∃ i∈I n,y=(x i,h n i)}
 have hm:∀ y∈T₀,∀ ε:ℝ,0<ε->∀ᶠ n in U,∃ z∈W n,dist z y<ε:=by
  rintro ⟨y,t⟩ ⟨i,rfl,ht⟩ ε he
  filter_upwards [hd i t ht ε he] with n hn
  obtain ⟨l,hl,hx,ht'⟩:=hn
  exact ⟨(x l,h n l),⟨l,hl,rfl⟩,by
   rw [Prod.dist_eq,Real.dist_eq]
   exact max_lt hx ht'⟩
 obtain ⟨b,E,f,hf,hs,he⟩:∃(n:ℕ) (E:(Fin n->ℝ) ≃ₗ[ℝ] ↥(evalOn x 6)) (f:(Fin n->ℝ)->(σ->ℝ)->ℝ), Cts (fun z:(Fin n->ℝ) × (σ->ℝ)=>f z.1 z.2) ∧ (∀(c:ℝ) a y,f (c•a) y=c*f a y) ∧ ∀a i,f a (x i)=(E a).val i:=by
  let V:=evalOn x 6
  let _:Module.Finite ℝ V:=by
   unfold V evalOn
   exact Module.Finite.map _ _
  let n:=Module.finrank ℝ V
  let B:=Module.finBasis ℝ V
  have hh (i:Fin n):∃p:MR σ,
    (fun t=>MvPolynomial.eval (x t) p)=(B i).val:=by
   obtain⟨p,_,h⟩:=memEvalOn.mp (B i).property
   exact⟨p,h⟩
  choose p hp using hh
  let f:=fun (a:Fin n->ℝ) (y:σ->ℝ)=>∑ i,a i*MvPolynomial.eval y (p i)
  refine⟨n,B.equivFun.symm,f,?_,?_,?_⟩
  ·exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul
     ((MvPolynomial.continuous_eval (p i)).comp continuous_snd))
  ·intro c a y
   simp only[f,Pi.smul_apply,smEqMul,mul_assoc,mul_sum]
  intro a t
  rw[B.equivFun_symm_apply,Submodule.coe_sum,Finset.sum_apply]
  refine sumExt rfl fun i _=>?_
  rw[Submodule.coe_smul_of_tower,Pi.smul_apply,smEqMul]
  exact congrArg (a i*·) (congrFun (hp i) t)
 let F (a:F3->Fin b->ℝ) (y:(σ->ℝ) × ℝ):=
  f (a 0) y.1+y.2*f (a 1) y.1+y.2^2*f (a 2) y.1
 have hc:Cts (fun z:(F3->Fin b->ℝ) × ((σ->ℝ) × ℝ)=>F z.1 z.2):=by
  have hu (j:F3):Cts
    (fun z:(F3->Fin b->ℝ) × ((σ->ℝ) × ℝ)=>f (z.1 j) z.2.1):=
   hf.comp (f:=fun z:(F3->Fin b->ℝ) × ((σ->ℝ) × ℝ)=>(z.1 j,z.2.1)) (by fun_prop)
  exact ((hu 0).add (continuous_snd.snd.mul (hu 1))).add
   ((continuous_snd.snd.pow 2).mul (hu 2))
 have hl (c:ℝ) (a:F3->Fin b->ℝ) (y:(σ->ℝ) × ℝ) :
   F (c•a) y=c*F a y:=by
  simp only [F,Pi.smul_apply,hs]
  ring
 have ht (a:F3->Fin b->ℝ) (ha:∀ y∈T₀,F a y=0):a=0:=by
  have hu (i:T):(E (a 0)).val i=0∧(E (a 1)).val i=0∧(E (a 2)).val i=0:=by
   apply quadCoeffs
   intro t ht
   simpa only [F,he] using ha (x i,t) ⟨i,rfl,ht⟩
  funext j
  apply E.injective
  rw [Pi.zero_apply,map_zero]
  apply Subtype.ext
  funext i
  fin_cases j
  ·exact (hu i).1
  ·exact (hu i).2.1
  ·exact (hu i).2.2
 filter_upwards [detectable hm F hc hl ht] with n hn
 intro u v w hu hv hw hz
 let a:=![E.symm ⟨u,hu⟩,E.symm ⟨v,hv⟩,E.symm ⟨w,hw⟩]
 have ha₀:a 0=E.symm ⟨u,hu⟩:=rfl
 have ha₁:a 1=E.symm ⟨v,hv⟩:=rfl
 have ha₂:a 2=E.symm ⟨w,hw⟩:=rfl
 have ha:a=0:=by
  apply hn
  rintro _ ⟨i,hi,rfl⟩
  simp only [F,he,ha₀,ha₁,ha₂,
   E.apply_symm_apply]
  exact hz i hi
 have hh (j:F3):(E (a j)).val=0:=by rw [ha,Pi.zero_apply,map_zero];rfl
 simpa only [ha₀,ha₁,ha₂,
  E.apply_symm_apply] using And.intro (hh 0) (And.intro (hh 1) (hh 2))
end
end
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν:ℕ->ℕ}
namespace Cut
variable(A:Cut P G)
lemma usedLim(s:Surv P G F Y) (Z:B.Rte):
  ∃C:ℕ,∀ᶠ i in F,∀I:Fset (A.keep (Y i)),I.card<=C*(Y i).R:=by
 let⟨b,_,h⟩:=s.count Z A.K
 refine⟨⌈b⌉₊,?_⟩
 filter_upwards[h] with i hi
 intro I
 apply (card_le_card_of_injOn Subtype.val
   (fun l _=>(A.memKeep.mp l.property).1) Subtype.val_injective.injOn).trans
 exact_mod_cast hi.trans (mulLeR (Nat.le_ceil b) (Nat.cast_nonneg _))
set_option maxHeartbeats 600000 in
lemma clust(s:Surv P G U (baseV ν)) (Z:B.Rte) (hv:P.Gen v)
  (hc:P.SparseCoincidences) {p:B.Nd} (hp:B.sel D p)
  {O:Set (F3->Ft d)} (hu:IsOpen O) (ho:P.feature v∘B.rAt p∈O):
  ∃(M C:ℕ) (ε:ℝ),0<ε∧∀ᶠ n in U,
   ∃(W:Fset (A.mks (baseV ν n))) (I:Fset (A.keep (baseV ν n))),
    I.card<=C*n∧(∀b∈W,∀r,A.role (baseV ν n) b r∈I) ∧
    Multiplicity I (A.m (baseV ν n)) (A.h (baseV ν n)) M ∧
    ε*(n:ℝ)^2<=W.card∧∀b∈W,P.feature v∘B.rAt b.val∈O:=by
 obtain⟨γ,hγ,hh⟩:=A.recurrent s Z hv hp hu ho
 obtain⟨M,hm⟩:=hc A.K _ (half_pos hγ)
 obtain⟨C,hC⟩:=A.usedLim s Z
 refine⟨M,C,γ/2,half_pos hγ,?_⟩
 filter_upwards[hh,hm,hC,s.scale] with n hn hm' hC' hs
 obtain⟨V,hcard,hV⟩:=hn
 obtain⟨E,hE,hE'⟩:=hm'
 let w:=baseV ν n
 let W:=(V \ E).subtype fun b=>b∈A.mks w
 refine⟨W,A.usedBy W,hC' _,fun b hb r=>A.memUsedBy.mpr ⟨b,hb,r,rfl⟩,
  A.ltd hs ?_,?_,?_⟩
 ·intro b hb
  obtain⟨_,he⟩:=mem_sdiff.mp (mem_subtype.mp hb)
  have ht:=memNodes.mp (A.memMks.mp b.property).1
  change b.val.val∈box 0 (A.K*n) at ht
  exact hE' b.val ht he
 ·have hh:(V \ E).card<=W.card:=by
   unfold W
   rw[card_subtype]
   exact cardLe (fun p hp=>memFilt.mpr ⟨hp,(hV p (mem_sdiff.mp hp).1).1⟩)
  have hh':(V.card:ℝ)<=W.card+(E.card:ℝ):=by
   exact_mod_cast (card_le_card_sdiff_add_card (s:=V) (t:=E)).trans (Nat.add_le_add_right hh _)
  change γ*(n:ℝ)^2<=V.card at hcard
  linarith only[hh',hcard,hE]
 intro b hb
 exact(hV b.val (mem_sdiff.mp (mem_subtype.mp hb)).1).2
end Cut
end
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def HasSl(D:S.Data)(v:B.Decor d):=∃j,∀l,B.live D l->v l j=B.slp l
def failure(p:MvPolynomial (Fin d) ℝ)(t:ℝ):Set (F3->Ft d):={z | MvPolynomial.eval (joinPt (z 0).1 (z 1).1 t) p≠0}
lemma failureOpen(p:MvPolynomial (Fin d) ℝ)(t:ℝ):
  IsOpen (failure p t):=by
 exact isOpen_ne_fun ((MvPolynomial.continuous_eval p).comp (by
  unfold joinPt
  fun_prop)) continuous_const
end
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
variable{ν:ℕ->ℕ}
namespace Cut
variable(A:Cut P G)
set_option maxHeartbeats 600000 in
include A in
lemma liveSpan(s:Surv P G U (baseV ν)) (Z:B.Rte) (hv:P.Gen v)
  (hc:P.SparseCoincidences) (hs:HasSl D v) (hr:B.Redraws D v) (b:ℕ):
  Slope.SpanClosed (liveRole P) (vec D v) b:=by
 intro p _ hzero e t
 by_contra ht
 obtain ⟨j,hj⟩:=hs
 let T := {z : Fin 3 → Ft d | (∃ i, B.sel D i ∧ z=P.feature v ∘ B.rAt i) ∧ z ∈ failure p t}
 have hn : T.Nonempty := ⟨_,⟨e.val,e.property,rfl⟩,ht⟩
 let x (r:Fin 3) (z:Fin 3 → Ft d) := (z r).1
 have hx (r) : Continuous (x r) := (continuous_apply r).fst
 have he (z) (hz:z∈T) : Net.Triple p j (x 0 z) (x 1 z) (x 2 z) := by
   obtain ⟨⟨i,hi,rfl⟩,hz⟩ := hz
   let y := v ∘ B.rAt i
   have h (r) : y r j = (B.slp ∘ B.rAt i) r := hj _ (P.good.selLive hi r)
   have h' : Function.Injective (fun r => y r j) := by
     rw [show (fun r => y r j) = B.slp ∘ B.rAt i from funext h]
     exact P.blowup.roleInj _
   have hp (r) : MvPolynomial.eval (y r) p=0 := hzero ⟨_,P.good.selLive hi r⟩
   refine ⟨h'.ne (by decide : (0:Fin 3) ≠ 1),h'.ne (by decide : (1:Fin 3) ≠ 2),
     h'.ne (by decide : (2:Fin 3) ≠ 0),hp 0,hp 1,hp 2,?_,t,hz⟩
   change y 2 = Net.line (y 0) (y 1) (Net.coeff j (y 0) (y 1) (y 2))
   unfold Net.coeff
   rw [h,h,h]
   exact funext fun k => detTestJoin (hr i hi k) ((P.blowup.roleInj i).ne (by decide))
 obtain ⟨O,ho,⟨z,⟨⟨i,hi,rfl⟩,hz⟩,hu⟩,H,hH,l,r,hl,hr'⟩ :=
   Net.chart hn (hx 0) (hx 1) (hx 2) he
 obtain ⟨M,C,ε,hε,hw⟩ := A.clust s Z hv hc hi ((failureOpen p t).inter ho) ⟨hz,hu⟩
 obtain ⟨N,hN⟩ := sparseSecBlowup (Net.Pad (Fin d)) l M C ε hε
 obtain ⟨n,hW,hb,hscale⟩ := (hw.and (((eventually_ge_atTop N).filter_mono ULe).and s.scale)).exists
 obtain ⟨W,I,hI,hkeep,hm,hw',hf⟩ := hW
 let w:=baseV ν n
 obtain ⟨u,hu,hu'⟩:=Net.shrink I (A.h w) hH
 let g (i:A.keep w) := (A.feat w v i,u * A.h w i)
 apply (not_lt_of_ge hw')
 apply hN n hb (A.blowup w hscale s.geo.orgZero) W I (A.h w) g r hI hkeep hm _ hl
 · intro b hb
   have hsel := A.selectedLive w b
   have h (k) : v (B.rAt b.val k) j = (A.m w ∘ A.role w b) k := hj _ (P.good.selLive hsel k)
   refine hr' (P.feature v ∘ B.rAt b.val) ⟨⟨⟨_,hsel,rfl⟩,(hf b hb).1⟩,(hf b hb).2⟩
     _ (hu' _ (hkeep b hb 0)) _ (hu' _ (hkeep b hb 1)) _ (hu' _ (hkeep b hb 2)) ?_
   have hx' := detTestJoin (redrawIff.mp (redrawOff _ _ _ _ (A.inc w)) b)
     ((P.blowup.roleInj b.val).ne (by decide))
   change u * (A.h w ∘ A.role w b) 2 = u * (A.h w ∘ A.role w b) 0 +
     Net.coeff j (v (B.rAt b.val 0)) (v (B.rAt b.val 1)) (v (B.rAt b.val 2)) *
     (u * (A.h w ∘ A.role w b) 1 - u * (A.h w ∘ A.role w b) 0)
   unfold Net.coeff
   rw [h,h,h,hx']
   ring
 · intro i _ k _ h
   refine ⟨?_,mul_left_cancel₀ hu (congrArg Prod.snd h)⟩
   rw [m,m,←hj _ (A.live i.property),←hj _ (A.live k.property)]
   exact congrFun (congrArg Prod.fst h) j
include A in
lemma liveFrame(s:Surv P G U (baseV ν)) (Z:B.Rte) (hv:P.Gen v)
  (hc:P.SparseCoincidences) (hs:HasSl D v) (hr:B.Redraws D v) (b:ℕ) (hb:3<=b):
  Slope.Frm (liveRole P) (slp B D) (vec D v) b:=by
 refine⟨hb,?_,fun e=>P.blowup.roleInj e.val,?_,?_,
  A.liveSpan s Z hv hc hs hr _⟩
 ·intro l
  have⟨p,hp,he⟩:=Z.exSel P.good l.property
  exact⟨⟨p,hp⟩,_,Subtype.ext he⟩
 ·intro j
  rw[redrawIff]
  exact fun p=>hr p.val p.property j
 have⟨j,hj⟩:=hs
 have he:slp B D=fun l=>vec D v l j:=funext fun l=>(hj l.val l.property).symm
 rw[he]
 exact evalOnCoord _ _
end Cut
end RC.FR.Sweep
end

section
open Finset
open scoped Classical
namespace RC.FR.Slope
variable{Sit Lbl σ:Type*}
section
open Polynomial
variable{rAt:Sit->F3->Lbl}{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{D d:ℕ}
lemma pieceFac(q:RP) (hd:q.natDegree<=d) (m h x:ℝ):
  piece (d+1) ((X-C m)*q) x (m*x+h)=h*piece d q x (m*x+h):=by
 let y:=m*x+h
 have hx:piece (d+1) (X*q) x y=y*piece d q x y:=by
  rw[piece,piece,sum_range_succ',coeff_X_mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
  refine sumExt rfl fun j _=>?_
  rw[coeff_X_mul,Nat.add_sub_add_right,pow_succ]
  ring
 have hc:piece (d+1) (C m*q) x y=m*x*piece d q x y:=by
  rw[piece,piece,sum_range_succ,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
   (Nat.lt_succ_of_le hd),mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
  refine sumExt rfl fun j hj=>?_
  have he:d+1-j=d-j+1:=by rw[mem_range] at hj;omega
  rw[coeff_C_mul,he,pow_succ]
  ring
 have he:piece (d+1) ((X-C m)*q) x y =
   piece (d+1) (X*q) x y-piece (d+1) (C m*q) x y:=by
  simp[piece,sub_mul,coeff_sub,sum_sub_distrib]
 rw[he,hx,hc]
 unfold y
 ring
lemma pieceAdd(p q:RP)(d:ℕ)(h x y:ℝ):
  piece d (p+C h*q) x y=piece d p x y+h*piece d q x y:=by
 simp only[piece,mul_sum,←sum_add_distrib]
 exact sumExt rfl fun j _=>by rw[coeff_add,coeff_C_mul];ring
lemma redrawScaling{u k:Lbl->ℝ}(hu:u∈redrawings rAt m)
  (hk:∀e,∃t,∀j,k (rAt e j)=t):
  u*k∈redrawings rAt m:=by
 rw[redrawIff] at hu ⊢
 intro e
 obtain⟨t,ht⟩:=hk e
 have he:(u*k)∘rAt e=t•(u∘rAt e):=by
  funext j
  simp only[Function.comp_apply,Pi.mul_apply,ht,Pi.smul_apply,smEqMul,mul_comm]
 rw[he,map_smul,hu e,smul_zero]
lemma Frm.absorb(H:Frm rAt m v D) (hh:h∈redrawings rAt m)
  {target:Lbl->ℝ->ℝ} (hp:Reduced rAt m h v d target):
  ∃(P:ℕ->Lbl->RP) (Q:Lbl->RP),
   (∀r<d,∀j,(fun i=>(P r i).coeff j)∈redrawings rAt m) ∧
   (∀j,(fun i=>(Q i).coeff j)∈redrawings rAt m) ∧
   ∀i x,target i x=(∑ r∈range d,piece r (P r i) x (m i*x+h i)) +
    piece d (Q i) x (m i*x+h i):=by
 obtain⟨P,hc,ht,he⟩:=hp
 let q:=fun i=>P (d+1) i /ₘ (X-C (m i))
 have hq (e:Sit):∃t:RP,t.natDegree<=d ∧
   (∀j,P (d+1) (rAt e j)=(X-C (m (rAt e j)))*t) ∧
   ∀j,q (rAt e j)=t:=by
  obtain⟨t,hd,hf⟩:=ht e
  refine⟨t,hd,hf,fun j=>?_⟩
  unfold q
  rw[hf,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
 let Q:=fun i=>P d i+C (h i)*q i
 refine⟨P,Q,fun r hr j=>H.redrawLin (hc _ (by omega) j),?_,?_⟩
 ·intro j
  simp[Q,coeff_add,coeff_C_mul]
  exact Submodule.add_mem _ (H.redrawLin (hc _ (Nat.le_succ d) j)) (by
   apply redrawScaling hh
   intro e
   obtain⟨t,_,_,hf⟩:=hq e
   exact⟨t.coeff j,fun r=>congrArg (fun p:RP=>p.coeff j) (hf r)⟩)
 ·intro i x
  obtain⟨e,j,rfl⟩:=H.used i
  obtain⟨t,hd,hf,hq⟩:=hq e
  unfold Q
  rw[he,sum_range_succ,sum_range_succ,hf,hq,pieceFac _ hd,pieceAdd,add_assoc]
variable{Y:Sit->R2}
lemma Frm.generateOne(H:Frm rAt m v D) (hi:Inc rAt Y m h)
  (hp:AffineRepresented rAt Y m h v D):GeneratedOne rAt Y m h:=by
 intro f g hfg
 obtain⟨P,Q,hp,hq,he⟩:=H.absorb (redrawOff _ _ _ _ hi)
  (H.reduce (by have:=H.high;omega) (hp f g hfg))
 let u:=fun i=>(P 0 i).coeff 0
 let v':=fun i=>(Q i).coeff 0
 let w:=fun i=>(Q i).coeff 1
 have hc (i):f i=u i+h i*w i∧g i=v' i+m i*w i:=by
  have e₀:=he i 0
  have e₁:=he i 1
  norm_num[piece,sum_range_succ] at e₀ e₁
  unfold u v' w
  constructor <;> linarith
 exact⟨u,hp 0 (by decide) 0,v',hq 0,w,hq 1,funext fun i=>(hc i).1,
  funext fun i=>(hc i).2⟩
end
section
variable{rAt:Sit->F3->Lbl}{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{D:ℕ}{Y:Sit->R2}
lemma Frm.shift_zero(H:Frm rAt m v D) {f:Lbl->ℝ}
  (hf:f∈evalOn v 3) (hz:(1-m)*f=0):f=0:=by
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 let G:=fun w=>MvPolynomial.eval (extPt rAt v w) p
 have hG:G∈evalOn (extPt rAt v) 3:=memEvalOn.mpr ⟨p,hp,rfl⟩
 have hm:=Submodule.sub_mem (evalOn (extPt rAt v) 1) (evalOnOne _ _)
  (ext_mem H.slp)
 have hx:=evalOnMulMem hm hG
 have he:=H.extZero (Nat.succ_le_succ H.high) hx (fun i=>congrFun hz i)
 funext i
 obtain⟨e,j,rfl⟩:=H.used i
 let F (t:ℝ):=G (.inr (e,ratio rAt m e t))
 have hc:Cts F:=by
  refine p.continuous_eval.comp (show Cts (fun t =>
   extPt rAt v (.inr (e,ratio rAt m e t))) from ?_)
  simp only[extPtInr,joinPt,ratio]
  fun_prop
 have hall (t:ℝ):F t=0:=
  closure_minimal (by
   intro t ht
   have hh:=he e (ratio rAt m e t)
   rw[Pi.mul_apply,Pi.sub_apply,Pi.one_apply,H.atSl] at hh
   exact(mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm ht))) (isClosed_eq hc continuous_const) (dense_compl_singleton 1 t)
 have hv:=hall (m (rAt e j))
 unfold F G at hv
 rw[H.extPtAt] at hv
 exact hv
theorem Support.full (hs : Support v h) (hc : SpanClosed rAt v 6)
    (f g k : Expanded Sit Lbl → ℝ) (hf : f ∈ evalOn (extPt rAt v) 6)
    (hg : g ∈ evalOn (extPt rAt v) 6) (hk : k ∈ evalOn (extPt rAt v) 6)
    (hz : ∀ i, f (.inl i) + h i * g (.inl i) + (h i)^2 * k (.inl i) = 0) :
    f = 0 ∧ g = 0 ∧ k = 0 := by
  have aux (F) (hF : F ∈ evalOn (extPt rAt v) 6) :
      F ∘ Sum.inl ∈ evalOn v 6 ∧ (F ∘ Sum.inl = 0 → F = 0) := by
    obtain ⟨p,hp,rfl⟩ := memEvalOn.mp hF
    refine ⟨memEvalOn.mpr ⟨p,hp,rfl⟩,fun h => funext ?_⟩
    rintro (i | ⟨e,t⟩)
    · exact congrFun h i
    · exact hc p hp (fun i => congrFun h i) e t
  obtain ⟨h₁,h₂,h₃⟩ := hs _ _ _ (aux _ hf).1 (aux _ hg).1 (aux _ hk).1 hz
  exact ⟨(aux _ hf).2 h₁,(aux _ hg).2 h₂,(aux _ hk).2 h₃⟩

def ax (rAt : Sit → Fin 3 → Lbl) (m : Lbl → ℝ) (e : Sit) (t : ℝ) : Expanded Sit Lbl :=
  .inr (e,ratio rAt m e t)

theorem Frm.trace (H : Frm rAt m v D) {n : ℕ} {F : Expanded Sit Lbl → ℝ}
    (hF : F ∈ evalOn (extPt rAt v) n) (e : Sit) :
    ∃ q : Polynomial ℝ, (∀ t, q.eval t = F (ax rAt m e t)) ∧
      ∀ j, q.eval (m (rAt e j)) = F (.inl (rAt e j)) := by
  obtain ⟨p,hp,rfl⟩ := memEvalOn.mp hF
  suffices hh : ∃ q : Polynomial ℝ, ∀ t,
      q.eval t = MvPolynomial.eval (extPt rAt v (ax rAt m e t)) p by
    obtain ⟨q,hq⟩ := hh
    exact ⟨q,hq,fun j => (hq _).trans (by unfold ax; rw [H.extPtAt]; rfl)⟩
  clear hp hF
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨w,hw⟩ := hq
    exact ⟨u+w,fun t => by rw [Polynomial.eval_add,hu,hw,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    let x := v (rAt e 0)
    let y := v (rAt e 1)
    let a := m (rAt e 0)
    let d := m (rAt e 1)-a
    refine ⟨u * (Polynomial.C (x i) +
      (Polynomial.X-Polynomial.C a)*Polynomial.C (d⁻¹)*Polynomial.C (y i-x i)),?_⟩
    intro t
    rw [Polynomial.eval_mul,hu,map_mul,MvPolynomial.eval_X]
    congr 1
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X]
    change x i + (t-a)*d⁻¹*(y i-x i) = x i + ((t-a)/d)*(y i-x i)
    rw [div_eq_mul_inv]

lemma threeTerms(hm:m∈evalOn v 1)
  {f g k:Lbl->ℝ}(hf:f∈evalOn v 1)(hg:g∈evalOn v 1)
  (hk:k∈evalOn v 1):f+m*g+m^2*k∈evalOn v 3:=by
  have hg':=evalOnMulMem hm hg
  have hk':=evalOnMulMem (evalOnPowMem hm 2) hk
  have hu:=evalOnMono v (by decide:1<=3) hf
  have hv:=evalOnMono v (by decide:2<=3) hg'
  exact Submodule.add_mem _ (Submodule.add_mem _ hu hv) hk'
theorem Frm.quadratic_coeff (H : Frm rAt m v D) (hp : QuadRepresented rAt Y m h v D)
    {f g φ : Lbl → ℝ} (hφ : QuadSection rAt Y m f g φ) :
  ∃a b:Lbl->ℝ,a∈evalOn v 3∧b∈evalOn v 3∧φ=a+h*b:=by
  obtain⟨P,hc,_,he⟩:=H.reduce H.high (hp f g φ hφ)
  let p (r j:ℕ):=fun i=>(P r i).coeff j
  let a:=p 2 0+m*p 2 1+m^2*p 2 2
  let b:=p 3 1+m*((2:ℝ)•p 3 2)+m^2*((3:ℝ)•p 3 3)
  have ha (j):p 2 j∈evalOn v 1:=hc 2 (by decide) j
  have hb (j):p 3 j∈evalOn v 1:=hc 3 (by decide) j
  refine⟨a,b,threeTerms H.slp (ha 0) (ha 1) (ha 2),threeTerms H.slp (hb 1)
   (Submodule.smul_mem _ _ (hb 2)) (Submodule.smul_mem _ _ (hb 3)),?_⟩
  funext i
  have e₀:=he i 0
  have e₁:=he i 1
  have e₂:=he i (-1)
  norm_num[piece,sum_range_succ] at e₀ e₁ e₂
  simp only[a,b,p,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
  linarith

set_option maxHeartbeats 700000 in
theorem Frm.exclude [Nonempty Sit] (H : Frm rAt m v D) (hs : Support v h)
    (hc : SpanClosed rAt v 6) (hp : QuadRepresented rAt Y m h v D)
    (f g φ : Lbl → ℝ) (hφ : QuadSection rAt Y m f g φ) (hr : ResCase rAt m h φ) : False := by
  obtain ⟨e⟩ := ‹Nonempty Sit›
  obtain ⟨a,b,ha,hb,hφ⟩ := H.quadratic_coeff hp hφ
  obtain ⟨p,hp,rfl⟩ := memEvalOn.mp ha
  obtain ⟨q,hq,rfl⟩ := memEvalOn.mp hb
  let V := extPt rAt v
  let A (w) := MvPolynomial.eval (V w) p
  let B (w) := MvPolynomial.eval (V w) q
  let M := extVal rAt m
  have hap := ha
  have hbp := hb
  have ha : A ∈ evalOn V 3 := memEvalOn.mpr ⟨p,hp,rfl⟩
  have hb : B ∈ evalOn V 3 := memEvalOn.mpr ⟨q,hq,rfl⟩
  have hm : M ∈ evalOn V 1 := ext_mem H.slp
  have ht := Submodule.sub_mem (evalOn V 1) (evalOnOne _ _) hm
  have ht' := evalOnPowMem ht 3
  have hM (i) : M (.inl i) = m i := rfl
  have hc' (i) : φ i = A (.inl i) + h i * B (.inl i) := congrFun hφ i
  have hM' (t) : M (ax rAt m e t) = t := H.atSl e t
  obtain ⟨u,hu,hu'⟩ := H.trace ha e
  cases hr with
  | ordinary a b c d hd hac he =>
    have hq := (evalOn V 2).add_mem ((evalOn V 2).add_mem
      (Submodule.smul_mem _ c (evalOnPowMem hm 2))
      (Submodule.smul_mem _ b (evalOnMono V (by decide : 1 ≤ 2) hm)))
      (Submodule.smul_mem _ a (evalOnOne _ _))
    have hz := (evalOn V 6).sub_mem (Submodule.smul_mem _ d (evalOnPowMem ha 2))
      (evalOnPowMem hq 3)
    have hq' := Submodule.smul_mem _ (2*d) (evalOnMulMem ha hb)
    have hk' := Submodule.smul_mem _ d (evalOnPowMem hb 2)
    have h₀ := (hs.full hc _ _ _ hz hq' hk' (by
        intro i
        simp only [Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,
          Pi.one_apply,smul_eq_mul,hM]
        have hi := he i
        rw [hc'] at hi
        linear_combination hi)).1
    apply Forms.sqCubeNe u hd hac
    apply Polynomial.funext
    intro t
    have hh := congrFun h₀ (ax rAt m e t)
    simp only [Pi.smul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,
      Pi.one_apply,Pi.zero_apply,smul_eq_mul,hM'] at hh
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,hu]
    simpa using sub_eq_zero.mp hh
  | mixed d hd he mark =>
    have hq := Submodule.smul_mem _ d ht'
    have hz := evalOnMulMem ha (Submodule.sub_mem _ ha hq)
    have hq' := evalOnMulMem (Submodule.sub_mem _ (Submodule.add_mem _ ha ha) hq) hb
    have hk' := evalOnPowMem hb 2
    obtain ⟨h₁,_,h₃⟩ := hs.full hc _ _ _ hz hq' hk' (by
        intro i
        simp only [Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,
          Pi.one_apply,smul_eq_mul,hM]
        rcases he i with hh | hh
        · rw [hc'] at hh
          linear_combination (A (.inl i) + h i * B (.inl i) - d*(1-m i)^3) * hh
        · rw [hc'] at hh
          linear_combination (A (.inl i) + h i * B (.inl i)) * hh)
    have hu'' (j) : u.eval (m (rAt e j)) = φ (rAt e j) := by
      have hh := congrFun h₃ (.inl (rAt e j))
      simp only [Pi.pow_apply,Pi.zero_apply,sq_eq_zero_iff] at hh
      rw [hu',hc',hh,mul_zero,add_zero]
    have h₀ : u * (u - Polynomial.C d * (1-Polynomial.X)^3) = 0 := by
      apply Polynomial.funext
      intro t
      have hh := congrFun h₁ (ax rAt m e t)
      simp only [Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
        Pi.one_apply,Pi.zero_apply,smul_eq_mul,hM'] at hh
      simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,hu] using hh
    obtain ⟨⟨r,h₄⟩,s,h₅,h₆⟩ := mark e
    rcases mul_eq_zero.mp h₀ with h₇|h₇
    · exact h₄ (by rw [← hu'',h₇,Polynomial.eval_zero])
    rw [← hu'',sub_eq_zero.mp h₇,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X] at h₅
    exact (mul_ne_zero hd (pow_ne_zero _ (sub_ne_zero.mpr h₆.symm))) h₅
  | upper α β hn he =>
    have hq := Submodule.smul_mem _ α (evalOnPowMem hm 4)
    have hpa := evalOnMulMem ht ha
    have hu' := Submodule.sub_mem _ hpa hq
    have hz₀ := evalOnMulMem ht hu'
    have hq₀ := evalOnMulMem (evalOnPowMem ht 2) hb
    have hk₀ := Submodule.smul_mem _ (-β) ht'
    have hz := evalOnMono V (by decide : 5 ≤ 6) hz₀
    have hq' := evalOnMono V (by decide : 5 ≤ 6) hq₀
    have hk' := evalOnMono V (by decide : 3 ≤ 6) hk₀
    obtain ⟨h₁,h₂,h₃⟩ := hs.full hc _ _ _ hz hq' hk' (by
        intro i
        simp only [Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,hM]
        by_cases hi : m i = 1
        · simp [hi]
        · have hh := he i hi
          rw [hc'] at hh
          linear_combination (1-m i) * hh)
    have hb' := congrFun h₃ (ax rAt m e 0)
    simp [hM'] at hb'
    have hu₀ : (1-Polynomial.X) * ((1-Polynomial.X)*u - Polynomial.C α * Polynomial.X^4) = 0 := by
      apply Polynomial.funext
      intro t
      have hh := congrFun h₁ (ax rAt m e t)
      simp only [Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,
        Pi.one_apply,Pi.zero_apply,smul_eq_mul,hM'] at hh
      simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,hu] using hh
    have hd : (1:Polynomial ℝ) - Polynomial.X ≠ 0 := by
      intro hh
      simpa using congrArg (Polynomial.eval (0:ℝ)) hh
    have ha' := congrArg (Polynomial.eval (1:ℝ)) ((mul_eq_zero.mp hu₀).resolve_left hd)
    simp at ha'
    refine hn.elim (fun h => h ha') (fun hh => hh.elim (fun h => h hb') fun h => h ?_)
    rw [hφ,H.shift_zero hap (by
      funext i
      have h := congrFun h₁ (.inl i)
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,hM,
        ha',zero_mul,sub_zero,Pi.zero_apply,mul_eq_zero] at h
      change (1-m i) * A (.inl i) = 0
      rw [mul_eq_zero]
      tauto),H.shift_zero hbp (by
      funext i
      have h := congrFun h₂ (.inl i)
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.one_apply,hM,Pi.zero_apply,mul_eq_zero,
        sq_eq_zero_iff] at h
      change (1-m i) * B (.inl i) = 0
      exact mul_eq_zero.mpr h),mul_zero,add_zero]
end
end RC.FR.Slope
end

end
