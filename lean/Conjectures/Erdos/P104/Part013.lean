import Mathlib
import Conjectures.Erdos.P104.Part012

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
open Arrays
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
section
namespace Cut
variable(A:Cut P G)
lemma stWin{Y:ℕ->Vw} (s:Surv P G U Y) (Z:B.Rte) (hv:P.Gen v):
  ∀ᶠ i in U,stOn (vec D v) (A.window (Y i)) ((Y i).height P):=by
 apply stable
 intro l t ht ε he
 filter_upwards[A.appr s Z hv l.property ht he] with i hi
 obtain⟨k,hk,h₁,h₂⟩:=hi
 rw[Prod.dist_eq] at h₁
 exact⟨⟨k,A.live hk⟩,A.memWin.mpr hk,(max_lt_iff.mp h₁).1,h₂⟩
lemma product(h:stOn (vec D v) (A.window w) (w.height P)):
  Slope.Support (A.feat w v) (A.h w):=by
 intro f g k hf hg hk hz
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 obtain⟨q,hq,rfl⟩:=memEvalOn.mp hg
 obtain⟨r,hr,rfl⟩:=memEvalOn.mp hk
 let F (a:MvPolynomial (Fin d) ℝ) (i:Lv B D):=MvPolynomial.eval (vec D v i) a
 obtain⟨h₁,h₂,h₃⟩:=h (F p) (F q) (F r) (memEvalOn.mpr ⟨p,hp,rfl⟩)
  (memEvalOn.mpr ⟨q,hq,rfl⟩) (memEvalOn.mpr ⟨r,hr,rfl⟩)
  (fun i hi=>hz ⟨i.val,A.memWin.mp hi⟩)
 let pick (i:A.keep w):Lv B D:=⟨i.val,A.live i.property⟩
 exact⟨funext fun i=>congrFun h₁ (pick i),funext fun i=>congrFun h₂ (pick i),
  funext fun i=>congrFun h₃ (pick i)⟩
section
variable(h:stOn (vec D v) (A.window w) (w.height P))(hf:Slope.Frm (liveRole P) (slp B D) (vec D v) 5)
include h hf
lemma span:
  Slope.SpanClosed (A.role w) (A.feat w v) 6:=by
 intro p hp hzero e t
 let F (i:Lv B D):=MvPolynomial.eval (vec D v i) p
 exact hf.closed p hp (fun i=>congrFun ((h F 0 0 (memEvalOn.mpr ⟨p,hp,rfl⟩)
  (Submodule.zero_mem _) (Submodule.zero_mem _) (by
   intro i hi
   simp
   exact hzero ⟨i.val,A.memWin.mp hi⟩)).1) i) ⟨e.val,A.selectedLive w e⟩ t
lemma frame
  (hs:HasSl D v) (hr:B.Redraws D v) (hw:A.Suitable w):
  Slope.Frm (A.role w) (A.m w) (A.feat w v) 3:=by
 refine⟨le_rfl,A.used hw,fun e=>P.blowup.roleInj e.val,A.finRedraw _ hr,?_,
  fun p hp=>A.span h hf p (hp.trans (by decide))⟩
 obtain⟨j,hj⟩:=hs
 have he:A.m w=fun l=>A.feat w v l j:=
  funext fun l=>(hj l.val (A.live l.property)).symm
 rw[he]
 exact evalOnCoord _ _
end
end Cut
end
section
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
namespace Cut
variable(A:Cut P G)
lemma wins(s:Surv P G U (baseV ν)) (Z:B.Rte) (hv:P.Gen v)
  (hc:P.SparseCoincidences) (hs:HasSl D v) (hr:B.Redraws D v)
  (hw:∀ᶠ n in U,A.Suitable (baseV ν n))
  (hf:∀ᶠ n in U,¬A.Fails (baseV ν n) v):Wins S:=by
 obtain⟨M,C,ε,he,ht⟩:=A.clust s Z hv hc (p:=B.center)
  P.good.origin (isOpen_univ (X:=F3->Ft d)) (Set.mem_univ _)
 have hh:=A.liveFrame s Z hv hc hs hr 5 (by decide)
 refine⟨M,C,ε,he,fun R₀=>?_⟩
 have he':∀ᶠ n in U,R₀<=n:=(evGe _).filter_mono ULe
 obtain⟨n,hn,hw',hf',hstable,hscale,hpos,hW⟩:=
  (he'.and (hw.and (hf.and ((A.stWin s Z hv).and (s.scale.and (s.pos.and ht)))))).exists
 obtain⟨W,I,hI,hi,hm,hw'',_⟩:=hW
 change 0<n at hpos
 have hpos':(0:ℝ)<W.card:=lt_of_lt_of_le (by positivity) hw''
 obtain⟨b,_⟩:=card_pos.mp (Nat.cast_pos.mp hpos')
 let _:Nonempty (A.mks (baseV ν n)):=⟨b⟩
 let w:=baseV ν n
 exact⟨n,hn,↥(A.mks w),↥(A.keep w),inferInstance,inferInstance,A.role w,A.X w,A.m w,A.h w,
  ⟨A.blowup w hscale s.geo.orgZero⟩,A.inc w,(A.frame hstable hh hs hr hw').generateOne (A.inc w)
    (Classical.byContradiction fun h'=>hf' (.inl h')), (A.frame hstable hh hs hr hw').exclude (A.product hstable) (A.span hstable hh)
    (Classical.byContradiction fun h'=>hf' (.inr h')),
  A.used hw',W,I,hI,hi,hm,hw''⟩
end Cut
end
section
variable{ν η:ℕ->ℕ}{Q:ℕ->Lv B D->RP}{ε C:ℝ}{k:ℕ}
  {θ:Τ->Fin d->ℝ}
lemma winsOfRepro(h:B.Rich G) (hg:P.Geom)
  (hp:P.SparseCoincidences) (ha:LocAccuracy P) (hv:P.Gen v)
  (hs:B.Spans D v) (hr:B.Redraws D v) (hm:HasSl D v) (hrep:B.Reproduces D v):
  Wins S:=by
 obtain⟨Z⟩:=P.good.rte
 obtain⟨ν,hν⟩:=globalViews h hg
 have s:Surv P G U (baseV ν):=hν.mono ULe
 let J:=aperture P.A 4
 let N:=max (reachDisk P.A) (J+1)
 obtain⟨η,u⟩:=movingViews h hg ha J
 obtain⟨A,hA,hw⟩:=s.goodWins Z (fun _=>rfl) N (leMaxL _ _)
 have hN:J+1<=A.K:=hA.symm ▸ leMaxR _ _
 apply A.wins s Z hv hp hm hr hw
 exact (by
  apply Ultrafilter.eventually_not.mpr
  intro hn
  obtain⟨ε,he,k,_,Q,hq⟩:=A.sequence (fun _=>rfl) hr hw hn
  let K:=aperture P.A 1
  obtain⟨C,hC,θ,hθ,hfit⟩:=A.fit s Z hN hq hrep K
  apply A.nonzero s u Z hv hs hr he hq (le_refl J) hN le_rfl hC hθ hfit
  apply A.fstVanish s Z (fun _=>rfl) hv hs (A.liveFrame s Z hv hp hm hr) hq
  intro g hg hz p
  have hh:=flagMass s u hv ((le_refl J).trans ((Nat.le_succ J).trans hN))
   (le_refl K) hN
  have hl:=hh.toZero (le_refl J) (A.momApprox u hv le_rfl hC hθ hq hfit hg hz p)
  have ht:=hl.congr (A.largeMom ν Q g p)
  simpa only[sub_add_cancel,zero_add] using(A.momFlgs s Z hv hq hg p).add ht)
end
end RC.FR.Sweep
end
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators

namespace RC.FR
open Arrays
lemma wins{L a δ:ℝ}(S:Pchs L a δ):Wins S:=by
 let⟨D⟩:=S.dataEx
 let⟨G⟩:=D.testsValid.sched
 let⟨_,B,v,h,hrep⟩:=Rtd.selList G
 let⟨P,hg,hp,ha⟩:=h.root.rich.phys h.root.trace
 exact Sweep.winsOfRepro h.root.rich hg hp (fun K J=>ha J K)
  (P.msrd h.msrd) h.spans h.redraws h.slp hrep
end RC.FR

section
theorem OMA.solution : ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :=
 RC.FR.ofRankWins RC.FR.wins
end

end
