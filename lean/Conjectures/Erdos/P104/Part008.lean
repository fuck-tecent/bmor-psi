import Mathlib
import Conjectures.Erdos.P104.Part007

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
open Arrays
section
section
def Wide(A:Idx->Prop)(q:Idx)(T C:ℕ):Prop:=∀k:ℕ,T<=k->∀z∈box q (C*k),∃p∈box z (2*k),A p
def prefixSum(f:Idx->ℝ)(u v:Bool)(i j:ℕ):ℝ:=∑ b∈range j,∑ a∈range i,f (sgn u a,sgn v b)
lemma prefixRect(f:Idx->ℝ)(u v:Bool){i j:ℕ}(hi:0 < i)(hj:0 < j):
  prefixSum f u v i j = rectangle f u v i j * i * j:=by
 simp[prefixSum,rectangle,expect_eq_sum_div_card,card_range,←sum_div]
 field_simp
lemma prefixEmpty{f:Idx->ℝ} {u v:Bool} {i j k:ℕ}
  (h:∀a∈range k,∀b∈range k,f (sgn u (i+a),sgn v (j+b))=0):
  prefixSum f u v (i+k) (j+k)+prefixSum f u v i j =
   prefixSum f u v (i+k) j+prefixSum f u v i (j+k):=by
 unfold prefixSum
 rw[sum_range_add _ j k,sum_range_add _ j k]
 have he:
   (∑ b∈range k,∑ a∈range (i+k),f (sgn u a,sgn v (j+b))) =
   ∑ b∈range k,∑ a∈range i,f (sgn u a,sgn v (j+b)):=by
  apply sumExt rfl
  intro b hb
  rw[sum_range_add,sum_eq_zero (fun a ha=>h a ha b hb),add_zero]
 rw[he]
 ring
lemma RectMean.prefixEstimate{f:Idx→ℝ} {c:ℝ} (h:RectMean f c) (hc:0<c)
  (C:ℕ):
  ∀ᶠ k:ℕ in atTop,∀u v:Bool,∀i≥k,i≤(C+2)*k →
   ∀j≥k,j≤(C+2)*k →
   |prefixSum f u v i j-c*i*j|≤c/8*(k:ℝ)^2:=by
 let d:=c/(8*(C+2)^2)
 have hd:0<d:=by unfold d;positivity
 apply eventually_all.mpr
 intro u
 apply eventually_all.mpr
 intro v
 let⟨m,hm⟩:=h u v d hd
 filter_upwards[evGe m,evGt 0] with k hk hk'
 intro i hi hi' j hj hj'
 rw[prefixRect _ _ _ (hk'.trans_le hi) (hk'.trans_le hj),←sub_mul,←sub_mul,
  abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
 apply le_trans _ (show d*((C+2)*k)*((C+2)*k)=c/8*k^2
  from by unfold d;field_simp).le
 exact mul_le_mul (mul_le_mul (hm i (hk.trans hi) j (hk.trans hj)).le (by exact_mod_cast hi') (Nat.cast_nonneg _) hd.le) (by exact_mod_cast hj')
  (Nat.cast_nonneg _) (by positivity)
lemma sgnShift(x:ℤ) {k a:ℕ} (ha:a ∈ range k):
  x - ↑(2*k) <= sgn (decide (0 <= x)) (x.natAbs+k+a) ∧
  sgn (decide (0 <= x)) (x.natAbs+k+a) <= x + ↑(2*k):=by
 rw[mem_range] at ha
 by_cases h:0 <= x <;> simp only[sgn,decide_eq_true_eq,h,if_true,if_false] <;> omega
lemma RectMean.wide{A:Idx ->Prop} {c:ℝ}
  (h:RectMean (fun p => gate (A p)) c) (hc:0 < c) (C:ℕ):
  ∀ᶠ T in atTop,Wide A (0,0) T C:=by
 let⟨N,hN⟩:=eventually_atTop.mp (RectMean.prefixEstimate h hc C)
 filter_upwards[evGe N,evGt 0] with T ht ht'
 intro k hk z hz
 let u:=decide (0 <= z.1)
 let v:=decide (0 <= z.2)
 let i:=z.1.natAbs + k
 let j:=z.2.natAbs + k
 by_contra! h'
 have he:∀a ∈ range k,∀b ∈ range k,
   gate (A (sgn u (i+a),sgn v (j+b)))=0:=by
  intro a ha b hb
  apply gateOfNot
  apply h'
  exact memBox.mpr ⟨sgnShift _ ha,sgnShift _ hb⟩
 rw[memBox] at hz
 have hi:k <= i:=Nat.le_add_left _ _
 have hj:k <= j:=Nat.le_add_left _ _
 have hi':i+k<=(C+2)*k:=by unfold i;rw[add_mul];omega
 have hj':j+k<=(C+2)*k:=by unfold j;rw[add_mul];omega
 have hb:=hN k (ht.trans hk) u v
 have h₂:=(abs_le.mp (hb (i+k) (by omega) hi' (j+k) (by omega) hj')).1
 have h₃:=(abs_le.mp (hb i hi (by omega) (j+k) (by omega) hj')).2
 have h₄:=(abs_le.mp (hb (i+k) (by omega) hi' j hj (by omega))).2
 have hp:0 < c*k^2:=by have:=ht'.trans_le hk;positivity
 simp only[Nat.cast_add] at h₂ h₃ h₄
 linarith only[((abs_le.mp (hb i hi (by omega) j hj (by omega))).1),h₂,h₃,h₄,(prefixEmpty (f:=fun p => gate (A p)) he),hp]
lemma dilateCnt(E T:Fset Idx) (C:ℕ)
  (h:∀p∈T,∃z:Idx,∃k:ℕ,p∈box z (C*k)∧box z k⊆E):
  T.card<=(C+2)^2*E.card:=by
 induction E using Finset.strongInductionOn generalizing T with
 | _ E ih =>
  rcases T.eq_empty_or_nonempty with ht | ht
  ·simp[ht]
  choose! z k hmem hsub using h
  obtain⟨p,hp,hmax⟩:=T.exists_max_image k ht
  let V:=box (z p) (k p)
  let W:=box (z p) ((C+2)*k p)
  have hV:V⊆E:=hsub p hp
  have hlt:E \ V ⊂ E:=by
   refine⟨sdiff_subset,?_⟩
   intro hh
   have hv:z p∈V:=by
    rw[memBox]
    omega
   exact(mem_sdiff.mp (hh (hV hv))).2 hv
  have hs (q) (hq:q∈T \ W):
    ∃w:Idx,∃l:ℕ,q∈box w (C*l)∧box w l⊆E \ V:=by
   obtain⟨hq,hq'⟩:=mem_sdiff.mp hq
   refine⟨z q,k q,hmem q hq,?_⟩
   intro x hx
   refine mem_sdiff.mpr ⟨hsub q hq hx,?_⟩
   intro hv
   have hn:=memBoxAdd (hmem q hq) (memBoxAdd (memBoxComm.mp hx) hv)
   apply hq'
   apply boxMono _ hn
   rw[add_mul]
   have h₁:=hmax q hq
   have h₂:=Nat.mul_le_mul_left C h₁
   omega
  have hw:W.card<=(C+2)^2*V.card:=by
   rw[show W=box (z p) ((C+2)*k p) from rfl,show V=box (z p) (k p) from rfl,
    cardBox,cardBox,←mul_pow]
   gcongr
   nlinarith
  apply(card_le_card_sdiff_add_card (t:=W)).trans
  apply(add_le_add (ih _ hlt _ hs) hw).trans
  rw[←mul_add,card_sdiff_add_card_eq_card hV]
lemma quadrantSum(f:Idx->ℝ)(u v:Bool)(k:ℕ):
  ∑ p∈((range k ×ˢ range k).image (fun t=>(sgn u t.1,sgn v t.2))),f p =
   prefixSum f u v k k:=by
 rw[sum_image,sum_product_right]
 ·rfl
 ·intro p _ q _ he
  obtain⟨h₁,h₂⟩:=Prod.mk.inj he
  cases u <;> cases v <;> simp only[sgn,Bool.false_eq_true,if_false,if_true,
   neg_inj,Nat.cast_inj] at h₁ h₂ <;> exact Prod.ext h₁ h₂
lemma quadrantCover(k:ℕ):
  box (0,0) k⊆univ.biUnion (fun b:Bool×Bool =>
   (range (k+1) ×ˢ range (k+1)).image (fun t=>(sgn b.1 t.1,sgn b.2 t.2))):=by
 intro p hp
 rw[memBox] at hp
 apply mem_biUnion.mpr
 refine⟨(decide (0<=p.1),decide (0<=p.2)),mem_univ _,inImg.mpr
  ⟨(p.1.natAbs,p.2.natAbs),?_,?_⟩⟩
 ·rw[mem_product,mem_range,mem_range]
  omega
 ·apply Prod.ext <;> simp only[sgn,decide_eq_true_eq] <;> split <;> omega
lemma sumUnionBd{ι α:Type*} [DecidableEq α] (S:Fset ι) (V:ι->Fset α)
  {f:α->ℝ} (hf:∀x,0<=f x):
  ∑ p∈S.biUnion V,f p<=∑ i∈S,∑ p∈V i,f p:=by
 induction S using Finset.induction_on with
 | empty=>simp
 | insert i S hi ih =>
  rw[biUnion_insert,sum_insert hi]
  apply le_trans _ (add_le_add le_rfl ih)
  have h:=sum_union_inter (s₁:=V i) (s₂:=S.biUnion V) (f:=f)
  have hh:0<=∑ p∈V i∩S.biUnion V,f p:=sum_nonneg fun x _=>hf x
  linarith
lemma RectMean.boxUp{f:Idx->ℝ} {d ε:ℝ} (h:RectMean f d)
  (hf:∀p,0<=f p) (hd:d<ε):
  ∀ᶠ n:ℕ in atTop,∑ p∈box (0,0) n,f p<=4*ε*((n:ℝ)+1)^2:=by
 have ht:∀ᶠ n:ℕ in atTop,∀b:Bool × Bool,
   prefixSum f b.1 b.2 (n+1) (n+1)<=ε*(n+1)^2:=by
  apply eventually_all.mpr
  intro b
  let⟨m,hm⟩:=h b.1 b.2 _ (sub_pos.mpr hd)
  filter_upwards[evGe m] with n hn
  have hh:=(abs_lt.mp (hm (n+1) (by omega) (n+1) (by omega))).2
  rw[prefixRect _ _ _ (by omega) (by omega),Nat.cast_succ,mul_assoc,←sq]
  exact mulLeR (by linarith) (sqNN _)
 filter_upwards[ht] with n hn
 apply(sum_le_sum_of_subset_of_nonneg (quadrantCover n) (fun x _ _=>hf x)).trans
 apply(sumUnionBd _ _ hf).trans
 apply le_trans (b:=∑ _b:Bool × Bool,ε*(n+1)^2)
 ·apply sumLe
  intro b _
  rw[quadrantSum]
  exact hn b
 ·rw[sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)
def farFrom(f:Idx->ℝ)(c:ℝ)(n:ℕ):Fset Idx:=(box (0,0) n).filter (fun p=>c<=f p)
lemma farCnt(f:Idx->ℝ) (hf:∀p,0<=f p) (c:ℝ) (n:ℕ):
  ((farFrom f c n).card:ℝ)*c<=∑ p∈box (0,0) n,f p:=by
 rw[←nsmul_eq_mul,←sum_const]
 apply le_trans (b:=∑ p∈farFrom f c n,f p)
 ·exact sumLe fun p hp=>(memFilt.mp hp).2
 ·exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _=>hf p)
lemma inHole{A:Idx->Prop} {C K T R s:ℕ} {q:Idx} {c:ℝ}
  (hc:0<c) (hs:s<=T) (hq:q∈box (0,0) (K*R)) (h:¬Wide A q T C)
  (hg:Wide A (0,0) R (C+K)):
  ∃z:Idx,∃k:ℕ,q∈box z (C*k)∧box z k ⊆
   farFrom (fun p=>|rectShift (fun q=>gate (A q)) s p-c|) c ((C+K+1)*R):=by
 unfold Wide at h
 push Not at h
 obtain⟨k,hk,z,hz,hz'⟩:=h
 have he:=memBoxAdd hz hq
 have hk':k<R:=by
  by_contra! h'
  have hz'':z∈box (0,0) ((C+K)*k):=by
   rw[add_mul]
   exact boxMono (Nat.add_le_add_left (Nat.mul_le_mul_left K h') _) he
  obtain⟨p,hp,hA⟩:=hg k h' z hz''
  exact hz' p hp hA
 refine⟨z,k,memBoxComm.mp hz,?_⟩
 intro p hp
 apply memFilt.mpr
 constructor
 ·apply boxMono _ (memBoxAdd hp he)
  rw[add_mul,add_mul,one_mul]
  have:=Nat.mul_le_mul_left C hk'.le
  omega
 ·dsimp only
  rw[(show rectShift (fun q=>gate (A q)) s p=0 from by
   unfold rectShift rectangle
   simp only[sgn,if_true,expect_eq_sum_div_card,card_range]
   have hh (i:ℕ)(hi:i∈range s)(j:ℕ)(hj:j∈range s):
     gate (A (((i:ℤ),(j:ℤ))+p))=0:=by
    apply gateOfNot
    apply hz'
    rw[memBox] at hp ⊢
    rw[mem_range] at hi hj
    simp only[Prod.fst_add,Prod.snd_add]
    omega
   rw[sum_eq_zero,zero_div]
   intro j hj
   rw[sum_eq_zero (fun i hi=>hh i hi j hj),zero_div]),zero_sub,abs_neg,absOfPos hc]
lemma Homog.wide{A:Idx->Prop}{c:ℝ}
  (h:Homog (fun p=>gate (A p)) c)(hc:0<c)(C K:ℕ):
  ∀ᶠ t in typ K,Wide A t.2.2 t.1 C:=by
 apply evtTyp.mpr
 intro ε hε
 let L:=C+K+1
 let b:=ε*c/(8*((C:ℝ)+2)^2*((L:ℝ)+1)^2)
 have hb:0<b:=by unfold b;positivity
 obtain⟨s,_,d,hd,hm⟩:=h.2 _ hb
 let f:=fun p=>|rectShift (fun q=>gate (A q)) s p-c|
 have hf (p):0<=f p:=absNN _
 have hl:LimF (fun n:ℕ=>L*n) U atTop:=
  tendsto_atTop_mono' U (f₁:=id)
   (.of_forall fun n=>Nat.le_mul_of_pos_left n (Nat.succ_pos _))
   (tendsto_id.mono_left ULe)
 filter_upwards[evGe s] with T ht
 filter_upwards[(RectMean.wide h.1 hc (C+K)).filter_mono ULe,hl.eventually (RectMean.boxUp hm hf ((le_abs_self d).trans_lt hd)),
  (evGt 0).filter_mono ULe] with R hr hr' hR
 let E:=farFrom f c (L*R)
 let V:=(box 0 (K*R)).filter (fun q=>¬Wide A q T C)
 have hdil:V.card<=(C+2)^2*E.card:=by
  apply dilateCnt
  intro q hq
  obtain⟨hq,hq'⟩:=memFilt.mp hq
  exact inHole hc ht hq hq' hr
 have hdil':(V.card:ℝ)<=((C:ℝ)+2)^2*E.card:=by exact_mod_cast hdil
 have he:(E.card:ℝ)*c<=4*b*((L:ℝ)*R+1)^2:=by
  have hh:=(farCnt f hf c (L*R)).trans hr'
  rw[Nat.cast_mul] at hh
  exact hh
 have hM:(L:ℝ)*R+1<=((L:ℝ)+1)*R:=by
  have hR':(1:ℝ)<=R:=by exact_mod_cast hR
  linarith
 apply lt_of_le_of_lt hdil'
 apply lt_of_mul_lt_mul_right _ hc.le
 rw[mul_assoc]
 apply lt_of_le_of_lt (mulLeL he (by positivity))
 apply lt_of_le_of_lt (b:=((C:ℝ)+2)^2*(4*b*(((L:ℝ)+1)*R)^2))
 ·gcongr
 ·have heq:((C:ℝ)+2)^2*(4*b*(((L:ℝ)+1)*R)^2) =
    ε*(R:ℝ)^2*c/2:=by unfold b;field_simp;norm_num
  rw[heq]
  exact half_lt_self (by positivity)
end
section
abbrev Vec:=R2
lemma normLeL1(x:Vec):‖x‖<=l1 x:=by
 rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
 exact max_le (l1X _) (l1Y _)
lemma l1LeNorm(x:Vec):l1 x<=2*‖x‖:=by
 rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
 exact add_le_add (leMaxL _ _) (leMaxR _ _)
lemma l1Zero:l1 0=0:=by simp[l1]
lemma l1Neg(x:Vec):l1 (-x)=l1 x:=by simp[l1]
lemma l1Pos{x:Vec}(h:x≠0):0<l1 x:=(norm_pos_iff.mpr h).trans_le (normLeL1 _)
lemma l1Triangle(x y z:Vec):l1 (x-z)<=l1 (x-y)+l1 (y-z):=by
 simpa using l1Add (x-y) (y-z)
lemma contL1:Cts l1:=continuous_fst.abs.add continuous_snd.abs
section
variable{ι:Type*}{F:Filter ι}
include ι F
lemma tendstoDot {x y:ι->Vec} {a b:Vec}
  (hx:LimF x F (𝓝 a)) (hy:LimF y F (𝓝 b)):
  LimF (fun n=>dot (x n) (y n)) F (𝓝 (dot a b)):=
 (hx.fst_nhds.mul hy.fst_nhds).add (hx.snd_nhds.mul hy.snd_nhds)
lemma tendstoL1{x:ι->Vec}{a:Vec}
  (hx:LimF x F (𝓝 a)):LimF (fun n=>l1 (x n)) F (𝓝 (l1 a)):=hx.fst_nhds.abs.add hx.snd_nhds.abs
lemma tendstoOfL1{x:ι->Vec}{a:Vec}
  (h:∀ε:ℝ,0<ε->∀ᶠ n in F,l1 (x n-a)<=ε):LimF x F (𝓝 a):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards[h _ (half_pos hε)] with n hn
 rw[dist_eq_norm]
 exact((normLeL1 _).trans hn).trans_lt (half_lt_self hε)
end
lemma vecLim{x:ℕ->Vec} {K:ℝ} (h:∀ᶠ n in U,l1 (x n)<=K):
  LimF x U (𝓝 (lim x)):=by
 apply limCompact (isCompact_Icc (a:=(-K,-K)) (b:=(K,K)))
 filter_upwards[h] with n hn
 have hx:=abs_le.mp ((l1X _).trans hn)
 have hy:=abs_le.mp ((l1Y _).trans hn)
 exact⟨⟨hx.1,hy.1⟩,⟨hx.2,hy.2⟩⟩
lemma idxBd{p q:Idx}{k:ℕ}(h:p∈box q k):
  l1 (idxReal p-idxReal q)<=2*k:=by
 rw[memBox] at h
 simp only[l1,idxReal,Prod.fst_sub,Prod.snd_sub,two_mul]
 apply add_le_add
 ·rw[abs_le]
  constructor <;> exact_mod_cast (by omega:_)
 ·rw[abs_le]
  constructor <;> exact_mod_cast (by omega:_)
lemma boxOfIdx{p q:Idx}{k:ℕ}(h:l1 (idxReal (p-q))<=k):
  p∈box q k:=by
 have h₁:=abs_le.mp ((l1X _).trans h)
 have h₂:=abs_le.mp ((l1Y _).trans h)
 change -k<=((p.1-q.1:ℤ):ℝ)∧((p.1-q.1:ℤ):ℝ)<=k at h₁
 change -k<=((p.2-q.2:ℤ):ℝ)∧((p.2-q.2:ℤ):ℝ)<=k at h₂
 have hh:-k<=p.1-q.1∧p.1-q.1<=k:=by exact_mod_cast h₁
 have hv:-k<=p.2-q.2∧p.2-q.2<=k:=by exact_mod_cast h₂
 rw[memBox]
 omega
def loCell(p:Vec):Idx:=(⌊p.1⌋,⌊p.2⌋)
lemma loCellGap(p:Vec):l1 (idxReal (loCell p)-p)<=2:=by
 have h x:|(⌊x⌋:ℝ)-x|<=1:=abs_le.mpr
  ⟨by linarith[Int.lt_floor_add_one x],by linarith[Int.floor_le x]⟩
 exact(add_le_add (h _) (h _)).trans (by norm_num)
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def cellPt(p:B.Nd):Vec:=(mesh L a)⁻¹•B.u p
def scl(q:Idx)(t:ℝ)(p:B.Nd):Vec:=t⁻¹•(B.cellPt p-idxReal q)
lemma cellErr(p:B.Nd):l1 (B.cellPt p-idxReal p)<=2:=by
 have hh:=meshPos S
 have he:B.cellPt p-idxReal p =
   (mesh L a)⁻¹•(B.u p-lat (mesh L a) p):=by
  have hu:lat (mesh L a) p=mesh L a•idxReal p:=rfl
  rw[hu,smul_sub,inv_smul_smul₀ hh.ne']
  rfl
 rw[he,l1Scl,absOfPos (inv_pos.mpr hh),l1Sub,inv_mul_le_iff₀ hh,mul_comm]
 exact B.uCell p
lemma sclErr(q:Idx){t:ℝ}(ht:0<t)(p:B.Nd):
  l1 (B.scl q t p-t⁻¹•idxReal (p.val-q))<=2/t:=by
 rw[scl,idxRealSub,←smul_sub,subSubR,
  l1Scl,absOfPos (inv_pos.mpr ht),inv_mul_eq_div]
 exact divLeR (B.cellErr p) ht.le
end Rtd
end
end
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}{G:Sched D.tests}{B:Rtd S}
section
structure Anchor(B:Rtd S){D:S.Data}(G:Sched D.tests) where
 rich:B.Rich G
 route:B.Rte
 p:B.Nd
 selected:B.sel D p
 transverse:∀i j:F3,i≠j->¬Rte.aligned D p i j
 level:ℕ->ℕ
 level_ge:∀j,j<=level j
 E:ℕ->Idx->Prop
 enough:∀j,∃c:ℝ,0<c∧Homog (fun x=>gate (E j x)) c
 pattern:∀j x,E j x->∃q:B.Nd,q.val=x∧B.sel D q ∧
  ¬B.bad G (level j) x∧B.similar D q p (dyad j)
lemma Rich.anchor(h:B.Rich G):Nonempty (Anchor B G):=by
 let⟨p,hp,ht⟩:=Rte.transverseEx h
 let⟨R⟩:=h.good.rte
 have hh (j):=((evGe j).and (h.support hp (dyadPos j))).exists
 choose level hl hu using hh
 choose E c hc hc' he using hu
 exact⟨⟨h,R,p,hp,ht,level,hl,E,fun j=>⟨_,hc j,hc' j⟩,he⟩⟩
namespace Anchor
variable(A:Anchor B G)
def w(i:F3):Vec:=(mesh L a)⁻¹•B.vel D (B.rAt A.p i)
def m(i:F3):ℝ:=B.slp (B.rAt A.p i)
lemma wDet{i j:F3} (h:i≠j):det (A.w i) (A.w j)≠0:=by
 have hp:=A.transverse i j h
 have hu:=(meshPos S).ne'
 unfold Rte.aligned at hp
 have he (x y:Vec):det ((mesh L a)⁻¹•x) ((mesh L a)⁻¹•y) =
   (mesh L a)⁻¹*(mesh L a)⁻¹*det x y:=by
  simp[det]
  ring
 rw[w,w,he]
 exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu) (inv_ne_zero hu)) hp
lemma mNe{i j:F3} (h:i≠j):A.m i≠A.m j:=by
 have he:a<=|A.m i-A.m j|:=B.cross (i:=(A.p,i)) (j:=(A.p,j)) h
 intro hi
 rw[hi,sub_self,abs_zero] at he
 exact(S.patch 0).pos.not_ge he
structure Prep(q:ℕ->Idx) (T:ℕ->ℕ):Prop where
 grows:LimF T U atTop
 wide:∀j b C:ℕ,∀ᶠ n in U,Wide (A.E j) (q n) (T n/(b+1)) C
def Tested(q:Idx)(T n:ℕ):Prop:=n≤T∧∀j≤n,∀b≤n,∀C≤n,Wide (A.E j) q (T/(b+1)) C
lemma transfer{ι:Type*} {F:Filter ι} (q:ι->Idx) (T:ι->ℕ)
  (ht:LimF T F atTop)
  (hw:∀j b C:ℕ,∀ᶠ i in F,Wide (A.E j) (q i) (T i/(b+1)) C)
  (P:Idx->ℕ->Prop)
  (hp:∀q T,A.Prep q T->∀ᶠ n in U,P (q n) (T n)):
  ∀ᶠ i in F,P (q i) (T i):=by
 have hh (n:ℕ):∀ᶠ i in F,A.Tested (q i) (T i) n:=
  (ht.eventually (evGe n)).and
   ((eventually_all_finite (Set.finite_Iic n)).mpr fun j _ =>
    (eventually_all_finite (Set.finite_Iic n)).mpr fun b _ =>
    (eventually_all_finite (Set.finite_Iic n)).mpr fun C _=>hw j b C)
 by_contra he
 choose u hu hu' using fun n=>((not_eventually.mp he).and_eventually (hh n)).exists
 have hpre:A.Prep (q∘u) (T∘u):=by
  refine⟨tendsto_atTop.mpr ?_,?_⟩
  ·intro k
   filter_upwards[(evGe k).filter_mono ULe] with n hn
   exact hn.trans (hu' n).1
  ·intro j b C
   filter_upwards[(evGe (j+b+C)).filter_mono ULe] with n hn
   exact(hu' n).2 j (by omega) b (by omega) C (by omega)
 obtain⟨n,hn⟩:=(hp _ _ hpre).exists
 exact hu n hn
section
variable(P:Idx->ℕ->Prop)(hp:∀q T,A.Prep q T->∀ᶠ n in U,P (q n) (T n))
include P hp
lemma global:
  ∀ᶠ T in atTop,P (0,0) T:=by
 apply A.transfer (fun _=>(0,0)) id tendsto_id _ P hp
 intro j b C
 obtain⟨_,hc,hm⟩:=A.enough j
 exact(Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
  (RectMean.wide hm.1 hc C)
lemma locCtrs (K:ℕ):
  ∀ᶠ t in typ K,P t.2.2 t.1:=by
 apply A.transfer (fun t:Τ=>t.2.2) (fun t=>t.1) (typLoc K) _ P hp
 intro j b C
 let⟨_,hc,hm⟩:=A.enough j
 apply evtTyp.mpr
 intro ε hε
 exact(Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually ((evtTyp.mp (Homog.wide hm hc C K)) ε hε)
end
variable{A}{q:ℕ->Idx}{T:ℕ->ℕ}{r:ℕ->ℝ}
lemma Prep.large(h:A.Prep q T)(hr:∀ᶠ n in U,(T n:ℝ)<=r n):LimF r U atTop:=tendsto_atTop_mono' U hr (natLim.comp h.grows)
lemma Prep.larger(h:A.Prep q T){T':ℕ->ℕ}
  (ht:∀ᶠ n in U,T n<=T' n):A.Prep q T':=by
 refine⟨tendsto_atTop_mono' U ht h.grows,?_⟩
 intro j b C
 filter_upwards[h.wide j b C,ht] with n hn hn'
 exact fun k hk=>hn k ((Nat.div_le_div_right hn').trans hk)
end Anchor
end
section
namespace Anchor
variable(A:Anchor B G)
def target(q:Idx)(t:ℝ)(y:Vec):Idx:=q+loCell (t•y)
lemma target_mem(q:Idx) {t:ℝ} (ht:0<t) (y:Vec) (b:ℕ):
  target q t y∈box q (⌈((b:ℝ)+1)*l1 y+2⌉₊*⌈t/(b+1)⌉₊):=by
 let k:=⌈t/(b+1)⌉₊
 let C:=((b:ℝ)+1)*l1 y+2
 have hb:(0:ℝ)<(b:ℝ)+1:=by positivity
 have hk:t<=k*((b:ℝ)+1):=(div_le_iff₀ hb).mp (Nat.le_ceil _)
 have hk':(1:ℝ)<=k:=by
  have hpos:(0:ℝ)<k:=(div_pos ht hb).trans_le (Nat.le_ceil _)
  have hp:0<k:=by exact_mod_cast hpos
  exact_mod_cast hp
 apply boxOfIdx
 rw[target,add_sub_cancel_left,Nat.cast_mul]
 have hh:=l1Add (idxReal (loCell (t•y))-t•y) (t•y)
 rw[sub_add_cancel,l1Scl,absOfPos ht] at hh
 apply le_trans _ (mulLeR (Nat.le_ceil C) (Nat.cast_nonneg k))
 unfold C
 linarith only[hh,loCellGap (t•y),hk',mulLeR hk (l1Nn y)]
lemma targetClose{q:Idx} {t:ℝ} (ht:0<t) (y:Vec) (b:ℕ)
  {p:B.Nd} (hp:p.val∈box (target q t y) (2*⌈t/(b+1)⌉₊)):
  l1 (B.scl q t p-y)<=4/((b:ℝ)+1)+8/t:=by
 let k:=⌈t/(b+1)⌉₊
 have he:B.scl q t p-y=t⁻¹•(B.cellPt p-idxReal q-t•y):=by
  rw[smul_sub,inv_smul_smul₀ ht.ne',scl]
 have h₁:=idxBd hp
 rw[target,idxRealAdd,Nat.cast_mul,Nat.cast_ofNat] at h₁
 have h₂:l1 (B.cellPt p-idxReal q-t•y)<=4*k+4:=by
  rw[sub_sub]
  apply(l1Triangle _ (idxReal p) _).trans
  apply(add_le_add (B.cellErr p)
   (l1Triangle _ (idxReal q+idxReal (loCell (t•y))) _)).trans
  rw[add_sub_add_left_eq_sub]
  apply(add_le_add le_rfl (add_le_add h₁ (loCellGap _))).trans
  unfold k
  linarith
 rw[he,l1Scl,absOfPos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
 apply h₂.trans
 have hk:(k:ℝ)<t/((b:ℝ)+1)+1:=Nat.ceil_lt_add_one (by positivity)
 rw[mul_add,mul_div_cancel₀ _ ht.ne']
 simp only[div_eq_mul_inv] at hk ⊢
 linarith only[hk]
variable{A}{q:ℕ->Idx}{T:ℕ->ℕ}{r:ℕ->ℝ}
lemma Prep.draw(h:A.Prep q T) (hr:∀ᶠ n in U,(T n:ℝ)<=r n)
  (j:ℕ) (y:Vec) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in U,∃p:B.Nd,A.E j p∧l1 (B.scl (q n) (r n) p-y)<=ε:=by
 obtain⟨b,hb⟩:=exists_nat_one_div_lt (show 0<ε/8 by positivity)
 have hlarge:=h.large hr
 let C:=⌈((b:ℝ)+1)*l1 y+2⌉₊
 filter_upwards[h.wide j b C,hr,hlarge.eventually (evGt 0),
  (limOrder.mp (hlarge.const_div_atTop 8)).2 _ (half_pos hε)] with n hn hn' hrn hsmall
 let k:=⌈r n/(b+1)⌉₊
 have hk:T n/(b+1)<=k:=by
  have hh:(T n:ℝ)<=k*((b:ℝ)+1):=
   hn'.trans ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))
  apply(Nat.div_le_iff_le_mul (Nat.succ_pos b)).mpr
  have h':T n<=k*(b+1):=by exact_mod_cast hh
  rw[Nat.succ_eq_add_one]
  omega
 obtain⟨x,hx,hE⟩:=hn k hk _ (target_mem (q n) hrn y b)
 obtain⟨p,hp,_⟩:=A.pattern j x hE
 rw[←hp] at hx hE
 refine⟨p,hE,(targetClose hrn y b hx).trans ?_⟩
 rw[show 4/((b:ℝ)+1)=4*(1/((b:ℝ)+1)) by ring]
 linarith
structure Drawn(A:Anchor B G) (q:ℕ->Idx) (r:ℕ->ℝ) (y:Vec) where
 node:ℕ->B.Nd
 depth:ℕ->ℕ
 growing:LimF depth U atTop
 positive:∀ᶠ n in U,0<r n
 hit:∀ᶠ n in U,A.E (depth n) (node n)
 ready:∀ᶠ n in U,
  ((depth n:ℝ)+1)*((G.start (A.level (depth n)):ℝ)+1)<=r n
 tgt:LimF (fun n=>B.scl (q n) (r n) (node n)) U (𝓝 y)
lemma Prep.smp(h:A.Prep q T) (hr:∀ᶠ n in U,(T n:ℝ)<=r n) (y:Vec):
  Nonempty (Drawn A q r y):=by
 let e:=fun j n (p:B.Nd)=>A.E j p∧l1 (B.scl (q n) (r n) p-y)<=dyad j
 let test:=fun (j n:ℕ)=>(j+1)*((G.start (A.level j):ℝ)+1)<=r n∧∃p,e j n p
 have hh (j):∀ᶠ n in U,test j n:=
  ((h.large hr).eventually (evGe _)).and (h.draw hr j y (dyadPos j))
 let⟨ν,hν,hv⟩:=slow test hh
 let p:=fun n=>Classical.epsilon (e (ν n) n)
 have he:∀ᶠ n in U,e (ν n) n (p n):=
  hv.mono fun n hn=>Classical.epsilon_spec (hn (ν n) le_rfl).2
 refine⟨⟨p,ν,hν,(h.large hr).eventually (evGt 0),
  he.mono (fun _ hn=>hn.1),hv.mono (fun n hn=>(hn (ν n) le_rfl).1),?_⟩⟩
 apply tendstoOfL1
 intro ε hε
 filter_upwards[he,(limOrder.mp (dyadZero.comp hν)).2 _ hε] with n hn hn'
 exact hn.2.trans hn'.le
variable{y:Vec}
lemma closeReal{x y e:ℕ->ℝ}{a:ℝ}(hy:LimF y U (𝓝 a))
  (he:LimF e U (𝓝 0))(h:∀ᶠ n in U,|x n-y n|<=e n):
  LimF x U (𝓝 a):=by
 have ht:=hy.sub he
 have ht':=hy.add he
 rw[sub_zero] at ht
 rw[add_zero] at ht'
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ht'
 ·filter_upwards[h] with n hn
  linarith[(abs_le.mp hn).1]
 ·filter_upwards[h] with n hn
  linarith[(abs_le.mp hn).2]
namespace Drawn
variable(Z:Drawn A q r y)
lemma fresh:∀ᶠ n in U,¬B.bad G (A.level (Z.depth n)) (Z.node n) ∧
  B.similar D (Z.node n) A.p (dyad (Z.depth n)):=by
 filter_upwards[Z.hit] with n hn
 obtain⟨p,hp,_,hb,he⟩:=A.pattern _ _ hn
 exact⟨hb,(Subtype.ext hp:p=Z.node n) ▸ he⟩
lemma attr(i c:F3):LimF (fun n=>B.attr D (Z.node n) i c) U (𝓝 (B.attr D A.p i c)):=closeReal constLim (dyadZero.comp Z.growing)
  (Z.fresh.mono fun _ hn=>(hn.2 _ _).le)
lemma slp(i:F3):LimF (fun n=>B.slp (B.rAt (Z.node n) i)) U (𝓝 (A.m i)):=Z.attr i 0
lemma spdX(i:F3):LimF (fun n=>B.wx D (B.rAt (Z.node n) i)) U (𝓝 (B.wx D (B.rAt A.p i))):=Z.attr i 1
lemma spdY(i:F3):LimF (fun n=>B.wy D (B.rAt (Z.node n) i)) U (𝓝 (B.wy D (B.rAt A.p i))):=Z.attr i 2
lemma small:LimF (fun n=>dyad (A.level (Z.depth n))) U (𝓝 0):=dyadZero.comp (tendsto_atTop_mono' U (.of_forall fun _=>A.level_ge _) Z.growing)
lemma thresh:
  LimF (fun n=>(G.start (A.level (Z.depth n)):ℝ)/r n) U (𝓝 0):=by
 have hh:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp Z.growing
 refine squeeze_zero' ?_ ?_ hh
 ·filter_upwards[Z.positive] with n hn
  positivity
 ·filter_upwards[Z.positive,Z.ready] with n hn hrn
  rw[Function.comp_apply,div_le_div_iff₀ hn (by positivity)]
  linarith
include Z in
lemma large:LimF r U atTop:=by
 apply tendsto_atTop_mono' U _ (natLim.comp Z.growing)
 filter_upwards[Z.ready] with n hn
 change(Z.depth n:ℝ)<=r n
 exact le_trans (le_trans (leAddNNR zero_le_one)
  (le_mul_of_one_le_right (by positivity)
   (leAddNNL (Nat.cast_nonneg _)))) hn
omit Z in
lemma floorLim(s:ℝ)(hr:LimF r U atTop):
  LimF (fun n=>(⌊s*r n⌋:ℝ)/r n) U (𝓝 s):=by
 apply closeReal constLim (hr.const_div_atTop 1)
 filter_upwards[hr.eventually (evGt 0)] with n hn
 have he:((⌊s*r n⌋:ℝ)/r n-s)=((⌊s*r n⌋:ℝ)-s*r n)/r n:=by field_simp
 rw[he,abs_div,absOfPos hn]
 exact divLeR
  (abs_le.mpr ⟨by linarith[Int.lt_floor_add_one (s*r n)],
   by linarith[Int.floor_le (s*r n)]⟩) hn.le
lemma exceeds{s:ℝ}(hs:s≠0):
  ∀ᶠ n in U,G.start (A.level (Z.depth n))<(⌊s*r n⌋).natAbs:=by
 have hh:=(floorLim s Z.large).abs
 have hlt:∀ᶠ n in U,
   (G.start (A.level (Z.depth n)):ℝ)/r n < |(⌊s*r n⌋:ℝ)/r n|:=
  Z.thresh.eventually_lt hh (abs_pos.mpr hs)
 filter_upwards[hlt,Z.positive] with n hn hrn
 rw[abs_div,absOfPos hrn,div_lt_div_iff_of_pos_right hrn] at hn
 rw[←Int.cast_abs] at hn
 have hh:(G.start (A.level (Z.depth n)):ℤ) < |⌊s*r n⌋|:=by exact_mod_cast hn
 rw[←Int.natCast_natAbs] at hh
 exact_mod_cast hh
lemma nearSl(i:F3){s:ℝ}(hs:s≠0):
  ∀ᶠ n in U,
   let v:=A.route.slAt (Z.node n,i) ⌊s*r n⌋
   let l:=B.rAt (Z.node n) i
   |v.1-B.wx D l|<=dyad (A.level (Z.depth n)) ∧
   |v.2-B.wy D l|<=dyad (A.level (Z.depth n)):=by
 filter_upwards[Z.exceeds hs,Z.fresh] with n hn hf
 have he:=B.accurate G A.rich.good A.route (i:=(Z.node n,i)) hf.1 hn.le
 rcases le_total 0 ⌊s*r n⌋ with h | h
 ·have hh:=Int.natAbs_of_nonneg h
  exact hh ▸ And.intro he.xp he.yp
 ·have hh:-((⌊s*r n⌋.natAbs:ℤ))=⌊s*r n⌋:=by omega
  exact hh ▸ And.intro he.xm he.ym
def neighbor(i:F3)(s:ℝ)(n:ℕ):B.Nd:=A.route.pt (Z.node n,i) ⌊s*r n⌋
lemma neighborLab(i:F3)(s:ℝ)(n:ℕ):B.rAt (Z.neighbor i s n) i=B.rAt (Z.node n) i:=A.route.ptLab (Z.node n,i) _
lemma trajectory(i:F3) (s:ℝ):
  LimF (fun n=>B.scl (q n) (r n) (Z.neighbor i s n)) U
   (𝓝 (y+s•A.w i)):=by
 by_cases hs:s=0
 ·simpa[hs,neighbor,Rte.ptZero] using Z.tgt
 apply(Z.tgt.add ((floorLim s Z.large).smul
  ((constLim (x:=(mesh L a)⁻¹)).smul ((by
   have hx:=closeReal (Z.spdX i) Z.small
    ((Z.nearSl i hs).mono fun _ hn=>hn.1)
   have hy:=closeReal (Z.spdY i) Z.small
    ((Z.nearSl i hs).mono fun _ hn=>hn.2)
   exact hx.prodMk_nhds hy))))).congr'
 filter_upwards[Z.exceeds hs,Z.positive] with n hn hrn
 have hm:=meshPos S
 have hk:(⌊s*r n⌋:ℝ)≠0:=by
  have hh:⌊s*r n⌋≠0:=by omega
  exact_mod_cast hh
 ext <;> simp only[scl,cellPt,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
  Prod.fst_add,Prod.snd_add,smEqMul,neighbor,Rte.slAt,Rte.atStep]
  <;> generalize (⌊s*r n⌋:ℝ)=k at hk ⊢ <;> field_simp <;> ring
end Drawn
end Anchor
end
end Rtd
section
lemma dotSelfNn(x:Vec):0<=dot x x:=
 (add_nonneg) (mul_self_nonneg _) (mul_self_nonneg _)
lemma dotSelfPos{x:Vec}(h:x≠0):0<dot x x:=by
 by_contra! h'
 apply h
 unfold dot at h'
 ext <;> simp <;> nlinarith[sqNN x.1,sqNN x.2]
lemma dotLeftScl(s:ℝ)(x y:Vec):dot (s•x) y=s*dot x y:=by
 simp[dot]
 ring
lemma dotRightScl(s:ℝ)(x y:Vec):dot x (s•y)=s*dot x y:=by
 simp[dot]
 ring
def rad(x:Vec):ℝ:=Real.sqrt (dot x x)
lemma radNn(x:Vec):0<=rad x:=Real.sqrt_nonneg _
lemma radSq(x:Vec):rad x^2=dot x x:=Real.sq_sqrt (dotSelfNn x)
lemma radScl(s:ℝ)(x:Vec):rad (s • x) = |s| * rad x:=by
 rw[rad,dotLeftScl,dotRightScl,←mul_assoc,←sq,
  Real.sqrt_mul (sqNN _),Real.sqrt_sq_eq_abs]
 rfl
lemma l1LeRad(x:Vec):l1 x<=2*rad x:=by
 have he:|x.1|^2+|x.2|^2=rad x^2:=by rw[radSq,sq_abs,sq_abs];unfold dot;ring
 unfold l1
 exact add_le_add (by nlinarith[he,sqNN |x.2|,radNn x]:|x.1|<=rad x)
  (by nlinarith[he,sqNN |x.1|,radNn x]:|x.2|<=rad x)
  |>.trans (by linarith)
lemma radLeL1(x:Vec):rad x<=l1 x:=by nlinarith[radSq x,(le_abs_self _).trans (dotBd x x),l1Nn x]
lemma radZero:rad 0=0:=by simp[rad,dot]
lemma tendstoRad{ι:Type*}{F:Filter ι}{x:ι->Vec}{a:Vec}
  (hx:LimF x F (𝓝 a)):LimF (fun n=>rad (x n)) F (𝓝 (rad a)):=(tendstoDot hx hx).sqrt
lemma leastCost{α:Type*} (f:α->ℝ)
  (h:∀t,{x | f x<=t}.Finite) (E:α->Prop) (he:∃x,E x):
  ∃x,E x∧∀y,E y->f x<=f y:=by
 let⟨x,hx⟩:=he
 let W:=(h (f x)).toFinset.filter E
 have mem (y:α):y∈W↔f y<=f x∧E y:=by simp[W]
 let⟨z,hz,hh⟩:=W.exists_min_image f ⟨x,(mem _).mpr ⟨le_rfl,hx⟩⟩
 have hk:=(mem z).mp hz
 refine⟨z,hk.2,fun y hy=>?_⟩
 rcases le_total (f y) (f x) with hf | hf
 ·exact hh y ((mem y).mpr ⟨hf,hy⟩)
 ·exact hk.1.trans hf
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def radius(q:Idx)(p:B.Nd):ℝ:=rad (B.cellPt p-idxReal q)
lemma sclRad(q:Idx){t:ℝ}(ht:0<t)(p:B.Nd):
  rad (B.scl q t p)=B.radius q p/t:=by
 rw[scl,radScl,absOfPos (inv_pos.mpr ht),inv_mul_eq_div]
 rfl
lemma radBox{q:Idx} {t:ℝ} {p:B.Nd} (h:B.radius q p<=t):
  p.val∈box q ⌈2*t+2⌉₊:=by
 apply boxOfIdx
 rw[idxRealSub]
 apply le_trans (l1Triangle _ (B.cellPt p) _) (le_trans _ (Nat.le_ceil _))
 rw[←neg_sub (B.cellPt p) _,l1Neg]
 unfold radius at h
 linarith[B.cellErr p,(l1LeRad (B.cellPt p-idxReal q)),h]
lemma finRad(q:Idx) (t:ℝ):{p | B.radius q p<=t}.Finite:=by
 exact Set.Finite.of_injOn
  (fun p hp=>B.radBox (q:=q) (t:=t) (p:=p) hp)
  Subtype.val_injective.injOn (Finset.finite_toSet (box q ⌈2*t+2⌉₊))
end Rtd
end
namespace Rtd
section
variable{L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}{G:Sched D.tests}{B:Rtd S}
namespace Anchor
variable(A:Anchor B G)
lemma inward{y w:Vec} (hy:rad y<=1) (hw:dot y w≠0):
  ∃t:ℝ,rad (y+t•w)<1:=by
 have hn:w≠0:=by rintro rfl;simp[dot] at hw
 have he t:dot (y+t•w) (y+t•w) =
   dot y y+2*t*dot y w+t^2*dot w w:=by simp[dot];ring
 let t:=-(dot y w)/dot w w
 have hd:dot (y+t•w) (y+t•w)=dot y y-dot y w^2/dot w w:=by
  rw[he]
  unfold t
  field_simp
  ring
 refine⟨t,?_⟩
 nlinarith only[radNn y,hy,(sub_lt_self (dot y y) (div_pos (sq_pos_of_ne_zero hw) (dotSelfPos hn))),hd,radSq y,radSq (y+t•w)]
lemma twoOrthogonal{y v w:Vec} (hd:det v w≠0)
  (h:dot y v=0) (k:dot y w=0):y=0:=by
 exact Prod.ext ((mul_eq_zero.mp (by
  unfold det
  unfold dot at h k
  linear_combination w.2*h-v.2*k)).resolve_right hd) ((mul_eq_zero.mp (by
  unfold det
  unfold dot at h k
  linear_combination v.1*k-w.1*h)).resolve_right hd)
lemma twoInward{y:Vec}(hy:rad y<=1):
  ∃i j:F3,i≠j∧∃t u:ℝ,rad (y+t•A.w i)<1∧rad (y+u•A.w j)<1:=by
 by_cases h:y=0
 ·exact⟨0,1,by decide,0,0,by simp[h,radZero]⟩
 have hob {i j:F3}(e:i≠j)(hi:dot y (A.w i)=0):dot y (A.w j)≠0:=
  fun hj=>h (twoOrthogonal (A.wDet e) hi hj)
 suffices ∃i j:F3,i≠j∧dot y (A.w i)≠0∧dot y (A.w j)≠0 by
  let⟨i,j,hij,hi,hj⟩:=this
  let⟨t,ht⟩:=inward hy hi
  let⟨u,hu⟩:=inward hy hj
  exact⟨i,j,hij,t,u,ht,hu⟩
 by_cases h0:dot y (A.w 0)=0
 ·exact⟨1,2,by decide,hob (by decide) h0,hob (by decide) h0⟩
 by_cases h1:dot y (A.w 1)=0
 ·exact⟨0,2,by decide,h0,hob (by decide) h1⟩
 exact⟨0,1,by decide,h0,h1⟩
lemma standard:A.Prep (fun _=>(0,0)) id:=by
 refine⟨ULe,?_⟩
 intro j b C
 obtain⟨_,hc,hm⟩:=A.enough j
 exact((Nat.tendsto_div_const_atTop (Nat.succ_ne_zero b)).eventually
  (RectMean.wide hm.1 hc C)).filter_mono ULe
variable{A}{q:ℕ->Idx}{T:ℕ->ℕ}{r:ℕ->ℝ}
lemma sclInterior{x:ℕ->B.Nd} {u:Vec} (hr:∀ᶠ n in U,0<r n)
  (hx:LimF (fun n=>B.scl (q n) (r n) (x n)) U (𝓝 u)) (hu:rad u<1):
  ∀ᶠ n in U,B.radius (q n) (x n)<r n:=by
 filter_upwards[hr,(tendstoRad hx).eventually (gt_mem_nhds hu)] with n hn hk
 change rad (B.scl (q n) (r n) (x n))<1 at hk
 rwa[B.sclRad _ hn,div_lt_one hn] at hk
lemma Prep.inwardWitness(h:A.Prep q T) (hr:∀ᶠ n in U,(T n:ℝ)<=r n)
  {y e:Vec} (hy:rad y<=1) (he:e≠0):
  ∃z:Vec,0<dot (z-y) e∧∃x u v:ℕ->B.Nd,
   LimF (fun n=>B.scl (q n) (r n) (x n)) U (𝓝 z) ∧
   ∀ᶠ n in U,B.radius (q n) (u n)<r n∧B.radius (q n) (v n)<r n ∧
    ∃i j:F3,i≠j∧B.rAt (u n) i=B.rAt (x n) i ∧
     B.rAt (v n) j=B.rAt (x n) j:=by
 obtain⟨z,hz,i,j,hij,t,s,ht,hs⟩:∃z:Vec,0<dot (z-y) e∧∃i j:F3,i≠j ∧ ∃t u:ℝ,rad (z+t•A.w i)<1∧rad (z+u•A.w j)<1:=by
  obtain⟨i,j,hij,t,u,ht,hu⟩:=A.twoInward hy
  have hid:LimF id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos:∀ᶠ s in 𝓝[>] (0:ℝ),0<s:=self_mem_nhdsWithin
  have hlim:LimF (fun s:ℝ=>y+s•e) (𝓝[>] 0) (𝓝 y):=by
   simpa using(constLim (x:=y)).add (hid.smul (constLim (x:=e)))
  obtain⟨s,hp,hs,hk⟩:=(hpos.and
   (((tendstoRad (hlim.add_const (t•A.w i))).eventually (gt_mem_nhds ht)).and
    ((tendstoRad (hlim.add_const (u•A.w j))).eventually (gt_mem_nhds hu)))).exists
  refine⟨_,?_,i,j,hij,t,u,hs,hk⟩
  rw[add_sub_cancel_left,dotLeftScl]
  exact mul_pos hp (dotSelfPos he)
 obtain⟨Z⟩:=h.smp hr z
 refine⟨z,hz,Z.node,Z.neighbor i t,Z.neighbor j s,Z.tgt,?_⟩
 filter_upwards[sclInterior Z.positive (Z.trajectory i t) ht,
  sclInterior Z.positive (Z.trajectory j s) hs] with n hu hv
 exact⟨hu,hv,i,j,hij,Z.neighborLab _ _ _,Z.neighborLab _ _ _⟩
lemma insLim{p:ℕ->Vec}{f:ℕ->ℝ}
  (hf:LimF f U (𝓝 1))(h:∀ᶠ n in U,rad (p n)<=f n):
  ∃y,LimF p U (𝓝 y)∧rad y<=1:=by
 have hh:∀ᶠ n in U,l1 (p n)<=4:=by
  filter_upwards[h,hf.eventually (gt_mem_nhds (show(1:ℝ)<2 by norm_num))] with n hn hk
  change f n<2 at hk
  linarith[hn,hk,l1LeRad (p n)]
 have he:=vecLim hh
 exact⟨_,he,le_of_tendsto_of_tendsto (tendstoRad he) hf h⟩
end Anchor
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def rawSize(p:B.Nd)(n:ℕ):ℝ:=l1 (B.raw p n-B.raw B.center n)
def rawView(s:ℕ->ℝ) (p:B.Nd) (n:ℕ):Vec:=
 magnify (B.raw B.center n) (s n) (B.raw p n)
lemma rawPos{p:B.Nd} (h:p≠B.center):∀ᶠ n in U,0<B.rawSize p n:=by
 filter_upwards[B.distinct h] with n hn
 apply l1Pos
 intro he
 exact hn ((S.patch n).inj (B.zMem _ n) (B.zMem _ n) (sub_eq_zero.mp he))
lemma rawCtr(n):B.rawSize B.center n=0:=by simp[rawSize,l1Zero]
lemma raw_scaled(s:ℕ->ℝ)(p:B.Nd)(n:ℕ):B.rawView s p n=(s n)⁻¹•(B.raw p n-B.raw B.center n):=by ext <;> simp[rawView,magnify,inv_mul_eq_div]
lemma rawNorm{s:ℕ->ℝ}(p:B.Nd){n:ℕ}(h:0<s n):
  l1 (B.rawView s p n)=B.rawSize p n/s n:=by
 rw[raw_scaled,l1Scl,absOfPos (inv_pos.mpr h),inv_mul_eq_div]
 rfl
lemma rawMono{s:ℕ->ℝ} (hs:∀ᶠ n in U,0<s n)
  {p q:B.Nd} {u v:Vec}
  (hu:LimF (B.rawView s p) U (𝓝 u)) (hv:LimF (B.rawView s q) U (𝓝 v)):
  0<=dot (B.cellPt q-B.cellPt p) (v-u):=by
 rw[cellPt,cellPt,←smul_sub,dotLeftScl]
 apply mulNN (inv_pos.mpr (meshPos S)).le
 apply ge_of_tendsto (tendstoDot (B.disp p q) (hv.sub hu))
 filter_upwards[hs] with n hn
 rw[raw_scaled,raw_scaled,←smul_sub,subSubR,dotRightScl]
 apply mulNN (inv_pos.mpr hn).le
 exact le_trans (mulNN (S.patch n).nNn
  (add_nonneg (sqNN _) (sqNN _))) ((S.patch n).strong _ _
  ((S.patch n).horiz _ (B.zMem p n)) ((S.patch n).horiz _ (B.zMem q n)))
def atScl{α:Type*}(p:α->B.Nd)(hp:Inj p)
  (s:ℕ->ℝ)(hs:∀n,0<s n)(ht:LimF s U (𝓝 0))(X:α->Vec)
  (hX:∀i,LimF (B.rawView s (p i)) U (𝓝 (X i))):Blowup S (B.rAt∘p) X B.slp where
 scale:=s
 positive:=hs
 shrink:=ht
 origin:=B.raw B.center
 horiz n:=(S.patch n).horiz _ (B.zMem _ n)
 vert n:=(S.patch n).locHt (B.zMem _ n)
 z:=B.z∘p
 i:=B.labSeq
 site i:=.of_forall fun _=>B.zMem (p i) _
 lab l:=.of_forall fun _=>B.labMem l _
 sepSite _ _ h:=B.distinct (hp.ne h)
 sepLabel _ _ h:=B.labDistinct h
 thru i r:=B.labRealized (p i,r)
 loc i:=hX i
 slp i r:=B.labSl (p i) r
lemma rawIncidence{s:ℕ->ℝ} (hs:∀n,0<s n) (ht:LimF s U (𝓝 0))
  {p q:B.Nd} {u v:Vec}
  (hu:LimF (B.rawView s p) U (𝓝 u)) (hv:LimF (B.rawView s q) U (𝓝 v))
  {i j:F3} (hij:B.rAt p i=B.rAt q j):
  v.2-u.2=B.slp (B.rAt p i)*(v.1-u.1):=by
 let X:=fun x:B.Nd=>lim (B.rawView s x)
 have he {x:B.Nd} {w:Vec} (h:LimF (B.rawView s x) U (𝓝 w)):X x=w:=
  h.limUnder_eq
 have hh (x:({x:B.Nd // x=p∨x=q})):LimF (B.rawView s x.val) U (𝓝 (X x.val)):=by
  rcases x.2 with hx | hx
  ·rw[hx,he hu]
   exact hu
  ·rw[hx,he hv]
   exact hv
 rw[←he hu,←he hv]
 exact (B.atScl (@Subtype.val _ (fun x=>x=p∨x=q))
  Subtype.val_injective s hs ht (X∘Subtype.val) hh).incidence (s:=⟨p,.inl rfl⟩) (t:=⟨q,.inr rfl⟩) (r:=i) (q:=j) hij
def rawScl(p:B.Nd)(n:ℕ):ℝ:=if 0<B.rawSize p n then B.rawSize p n else 1
lemma rawSclPos(p:B.Nd)(n:ℕ):0<B.rawScl p n:=by
 unfold rawScl
 split <;> first | assumption | norm_num
lemma rawSclEq{p:B.Nd}(h:p≠B.center):∀ᶠ n in U,B.rawScl p n=B.rawSize p n:=(B.rawPos h).mono fun _ hn=>if_pos hn
lemma rawSclZero{p:B.Nd}(h:p≠B.center):LimF (B.rawScl p) U (𝓝 0):=((B.rawClose _ _)).congr' ((B.rawSclEq h).mono fun _ hn=>hn.symm)
def direction(p:B.Nd):Vec:=lim (B.rawView (B.rawScl p) p)
section
variable{p:B.Nd}(hp:p≠B.center)
include p hp
lemma dirUnit:
  ∀ᶠ n in U,l1 (B.rawView (B.rawScl p) p n)=1:=by
 filter_upwards[B.rawSclEq hp] with n hn
 rw[B.rawNorm _ (B.rawSclPos p n),←hn,div_self (B.rawSclPos p n).ne']
lemma dirLim:LimF (B.rawView (B.rawScl p) p) U (𝓝 (B.direction p)):=vecLim ((B.dirUnit hp).mono fun _ hn=>hn.le)
lemma dirNorm:l1 (B.direction p)=1:=limUniqEv (tendstoL1 (B.dirLim hp))
  constLim (B.dirUnit hp)
lemma dirNe:B.direction p≠0:=by
 intro h
 have hh:=B.dirNorm hp
 rw[h,l1Zero] at hh
 exact zero_ne_one hh
end
def controlled(q p:B.Nd):Prop:=∃C:ℝ,0<C∧∀ᶠ n in U,B.rawSize p n<=C*B.rawSize q n
lemma ctrControlled(q:B.Nd):B.controlled q B.center:=⟨1,one_pos,.of_forall fun n=>by rw[B.rawCtr,one_mul];exact (l1Nn _)⟩
lemma negligible{q p u:B.Nd}(hp:¬B.controlled q p)
  (hu:B.controlled q u):
  LimF (B.rawView (B.rawScl p) u) U (𝓝 0):=by
 have hne:p≠B.center:=by rintro rfl;exact hp (B.ctrControlled q)
 let⟨C,hC,h⟩:=hu
 apply tendstoOfL1
 intro ε hε
 filter_upwards[h,(Ultrafilter.eventually_not.mpr (fun he=>hp ⟨_,div_pos hC hε,he⟩)),B.rawSclEq hne] with n hu hn he
 rw[sub_zero,B.rawNorm _ (B.rawSclPos p n),div_le_iff₀ (B.rawSclPos p n),he]
 apply le_trans hu
 rw[←mul_div_right_comm,not_le,div_lt_iff₀ hε] at hn
 exact hn.le.trans_eq (mul_comm _ _)
lemma controlledIntersection{q u v p:B.Nd} {i j:F3} (hij:i≠j)
  (hi:B.rAt u i=B.rAt p i) (hj:B.rAt v j=B.rAt p j)
  (hu:B.controlled q u) (hv:B.controlled q v):B.controlled q p:=by
 by_contra hp
 have hne:p≠B.center:=by rintro rfl;exact hp (B.ctrControlled q)
 have he:=B.dirLim hne
 have hx:=B.rawIncidence (B.rawSclPos p) (B.rawSclZero hne) (B.negligible hp hu) he hi
 have hy:=B.rawIncidence (B.rawSclPos p) (B.rawSclZero hne) (B.negligible hp hv) he hj
 simp at hx hy
 have hs:B.slp (B.rAt u i)≠B.slp (B.rAt v j):=by
  exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le (B.cross (i:=(u,i)) (j:=(v,j)) hij)))
 have hz:(B.direction p).1=0:=by
  by_contra he
  exact hs (mul_right_cancel₀ he (hx.symm.trans hy))
 apply B.dirNe hne
 exact Prod.ext hz (by rw[hx,hz,mul_zero];rfl)
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
lemma recordEx(d:B.Nd)(hd:d≠B.center)
  (h:¬ ∃q,q≠B.center∧∀x,B.controlled q x)(t:ℝ):
  ∃p q,t<B.radius (0,0) p∧¬B.controlled q p ∧
   ∀x,B.radius (0,0) x<B.radius (0,0) p->B.controlled q x:=by
 let V:=(B.finRad (0,0) t).toFinset
 obtain⟨q,hq,hw⟩:∃q,q≠B.center∧∀x∈V,B.controlled q x:=by
  let V:=insert d V
  have hn:V.Nonempty:=⟨d,mem_insert_self _ _⟩
  choose p hp hu using fun n=>V.exists_max_image (fun x=>B.rawSize x n) hn
  obtain⟨q,hq⟩:=stabilize p (.of_forall hp)
  have he (x)(hx:x∈V):∀ᶠ n in U,B.rawSize x n<=B.rawSize q n:=by
   filter_upwards[hq] with n hh
   rw[←hh]
   exact hu n x hx
  refine⟨q,?_,fun x hx=>⟨1,one_pos,?_⟩⟩
  ·intro h
   obtain⟨n,hlt,hle⟩:=((B.rawPos hd).and (he d (mem_insert_self _ _))).exists
   rw[h,B.rawCtr] at hle
   exact hlt.not_ge hle
  ·exact(he x (mem_insert_of_mem hx)).mono fun _ hn=>by rwa[one_mul]
 have he:∃p,¬B.controlled q p:=not_forall.mp (fun hq'=>h ⟨q,hq,hq'⟩)
 obtain⟨p,hp,hm⟩:=leastCost _ (B.finRad (0,0)) _ he
 refine⟨p,q,?_,hp,fun x hx=>by_contra fun hu=>hx.not_ge (hm _ hu)⟩
 exact lt_of_not_ge fun hn=>hp (hw p (by simpa[V] using hn))
lemma blocked{p q z:B.Nd} (hp:¬B.controlled q p) (hz:B.controlled q z):
  dot (B.cellPt z-B.cellPt p) (B.direction p)<=0:=by
 have hne:p≠B.center:=by rintro rfl;exact hp (B.ctrControlled q)
 have hh:=B.rawMono (.of_forall (B.rawSclPos p)) (B.dirLim hne)
  (B.negligible hp hz)
 rw[zero_sub] at hh
 simp[dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hh ⊢
 linarith[hh]
variable{D:S.Data}{G:Sched D.tests}
lemma globalControl(A:Anchor B G):
  ∃q,q≠B.center∧∀x,B.controlled q x:=by
 by_contra h
 let d:=A.route.pt (B.center,0) 1
 choose p q hr hp hq using fun n:ℕ=>B.recordEx d ((A.route.siteInj (B.center,0)).ne (show(1:ℤ)≠0 by decide) ∘
   (fun he=>he.trans (A.route.ptZero (B.center,0)).symm)) h n
 let r:=fun n=>B.radius (0,0) (p n)
 let Y:=fun n=>B.scl (0,0) (r n) (p n)
 let E:=fun n=>B.direction (p n)
 have hrs (n):0<r n:=lt_of_le_of_lt (Nat.cast_nonneg _) (hr n)
 have hy (n):rad (Y n)<=1:=by
  unfold Y
  rw[B.sclRad _ (hrs n)]
  exact(div_self (hrs n).ne').le
 have hu (n):p n≠B.center:=fun he=>hp n (he.symm ▸ B.ctrControlled (q n))
 have he (n):l1 (E n)=1:=B.dirNorm (hu n)
 let⟨y,hY,hy⟩:=Anchor.insLim constLim (.of_forall hy)
 have hE:=vecLim (.of_forall (fun n=>(he n).le))
 have hn:lim E≠0:=by
  have hh:=limUniqEv (tendstoL1 hE)
   constLim (.of_forall he)
  intro hk
  rw[hk,l1Zero] at hh
  exact zero_ne_one hh
 let⟨z,hz,x,u,v,hx,he⟩:=A.standard.inwardWitness
  (r:=r) (.of_forall fun n=>(hr n).le) hy hn
 apply hz.not_ge
 apply le_of_tendsto (tendstoDot (hx.sub hY) hE)
 filter_upwards[he] with n hh
 let⟨hu,hv,i,j,hij,hi,hj⟩:=hh
 unfold Y scl
 rw[←smul_sub,subSubR,dotLeftScl]
 exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hrs n)).le (B.blocked (hp n) (B.controlledIntersection hij hi hj (hq n _ hu) (hq n _ hv)))
structure Draw(B:Rtd S) where
 X:B.Nd->Vec
 blowup:Blowup S B.rAt X B.slp
 center_zero:X B.center=0
 nonzero:∃p,X p≠0
 monotone:∀p q,0<=dot (B.cellPt q-B.cellPt p) (X q-X p)
 source:∃s:ℕ->ℝ,(∀n,0<s n)∧LimF s U (𝓝 0) ∧
  ∀p,LimF (B.rawView s p) U (𝓝 (X p))
lemma drawing(A:Anchor B G):Nonempty B.Draw:=by
 let⟨q,hq,h⟩:=B.globalControl A
 let s:=B.rawScl q
 let X:=fun p=>lim (B.rawView s p)
 have he (p:B.Nd):LimF (B.rawView s p) U (𝓝 (X p)):=by
  let⟨C,_,hc⟩:=h p
  apply vecLim (K:=C)
  filter_upwards[hc,B.rawSclEq hq] with n hn hm
  rw[B.rawNorm _ (B.rawSclPos q n),div_le_iff₀ (B.rawSclPos q n),hm]
  exact hn
 refine⟨X,B.atScl id Function.injective_id s (B.rawSclPos q)
  (B.rawSclZero hq) X he,?_,⟨q,B.dirNe hq⟩,
  fun p u=>B.rawMono (.of_forall (B.rawSclPos q)) (he p) (he u),
  ⟨s,B.rawSclPos q,B.rawSclZero hq,he⟩⟩
 apply limUniqEv (he B.center) constLim
 exact .of_forall fun n=>by rw[B.raw_scaled,sub_self,smul_zero]
namespace Draw
variable{B}(Y:B.Draw)
def offset (i:B.Car):ℝ:=
 (Y.X (B.rep i).1).2-B.slp i*(Y.X (B.rep i).1).1
lemma inc(p:B.Nd) (i:F3):
  (Y.X p).2=B.slp (B.rAt p i)*(Y.X p).1+Y.offset (B.rAt p i):=by
 unfold offset
 linarith[(Y.blowup.incidence (s:=p) (r:=i)
  (t:=(B.rep (B.rAt p i)).1) (q:=(B.rep (B.rAt p i)).2)
  (B.carRep (B.rAt p i)).symm)]
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
lemma closest(y:Vec):∃p,∀x,l1 (B.cellPt p-y)<=l1 (B.cellPt x-y):=by
 let f:=fun x=>l1 (B.cellPt x-y)
 have he t:{x | f x<=t}.Finite:=by
  apply(B.finRad (0,0) (t+l1 (y-idxReal (0,0)))).subset
  intro x hx
  exact(radLeL1 _).trans ((l1Triangle _ y _).trans (add_le_add_left hx _))
 let⟨p,_,h⟩:=leastCost f he (fun _=>True) ⟨B.center,trivial⟩
 exact⟨p,fun x=>h x trivial⟩
def nearest(y:Vec):B.Nd:=(B.closest y).choose
lemma nearLe(y:Vec)(p:B.Nd):l1 (B.cellPt (B.nearest y)-y)<=l1 (B.cellPt p-y):=(B.closest y).choose_spec p
def basNode(q:Idx):B.Nd:=if q=(0,0) then B.center else B.nearest (idxReal q)
lemma basZero:B.basNode (0,0)=B.center:=if_pos rfl
lemma basLe(q:Idx)(p:B.Nd):
  l1 (B.cellPt (B.basNode q)-idxReal q)<=l1 (B.cellPt p-idxReal q)+2:=by
 unfold basNode
 split
 ·subst q
  exact(B.cellErr B.center).trans (leAddNNL (l1Nn _))
 ·exact(B.nearLe _ p).trans (leAddNNR (by norm_num))
namespace Draw
variable{B}(Y:B.Draw)
def origin(q:Idx):=Y.X (B.basNode q)
def height(q:Idx)(p:B.Nd):=l1 (Y.X p-Y.origin q)
lemma orgZero:Y.origin (0,0)=0:=by rw[origin,basZero,Y.center_zero]
def weights(q:Idx)(t:ℝ):Fset ℝ:=insert 0 ((B.finRad q t).toFinset.image (Y.height q))
def extent(q:Idx)(t:ℝ):ℝ:=(Y.weights q t).max' ⟨0,mem_insert_self _ _⟩
lemma extentNn(q:Idx)(t:ℝ):0<=Y.extent q t:=Finset.le_max' _ _ (mem_insert_self _ _)
lemma height_le{q:Idx}{t:ℝ}{p:B.Nd}(h:B.radius q p<=t):Y.height q p<=Y.extent q t:=Finset.le_max' _ _ (mem_insert_of_mem (inImgOf _ (by simpa using h:p∈(B.finRad q t).toFinset)))
lemma attained{q:Idx}{t:ℝ}(h:0<Y.extent q t):
  ∃p,B.radius q p<=t∧Y.height q p=Y.extent q t:=by
 have he:Y.extent q t∈Y.weights q t:=Finset.max'_mem _ _
 rw[weights,mem_insert] at he
 obtain⟨p,hp,hq⟩:=inImg.mp (he.resolve_left h.ne')
 exact⟨p,by simpa using hp,hq⟩
lemma extentMono(q:Idx):Monotone (Y.extent q):=by
 intro t u h
 by_cases hh:0<Y.extent q t
 ·obtain⟨p,hp,he⟩:=Y.attained hh
  exact he.symm.le.trans (Y.height_le (hp.trans h))
 ·exact(not_lt.mp hh).trans (Y.extentNn _ _)
lemma resBd{u p:B.Nd} {q:Idx} {i:F3}
  (hi:B.rAt u i=B.rAt p i) {t:ℝ} (hu:Y.height q u<=t):
  |(Y.X p-Y.origin q).2-B.slp (B.rAt p i)*(Y.X p-Y.origin q).1|<=L*t:=by
 let m:=B.slp (B.rAt p i)
 have he:(Y.X p-Y.origin q).2-m*(Y.X p-Y.origin q).1 =
   (Y.X u-Y.origin q).2-m*(Y.X u-Y.origin q).1:=by
  simp[Prod.fst_sub,Prod.snd_sub,Y.inc p i,Y.inc u i,hi,m]
  ring
 rw[he]
 apply le_trans (abs_sub _ _)
 rw[abs_mul]
 apply le_trans _ (mulLeL hu (S.patch 0).LPos.le)
 unfold height l1
 rw[mul_add,add_comm]
 exact add_le_add (mulLeR (B.slBd _) (absNN _))
  (le_mul_of_one_le_left (absNN _) (S.patch 0).one_le)
def crossFac(L a:ℝ):=(1+L)*(2*L/a)+L
lemma crossing{u v p:B.Nd} {q:Idx} {i j:F3} (hij:i≠j)
  (hi:B.rAt u i=B.rAt p i) (hj:B.rAt v j=B.rAt p j)
  {t:ℝ} (hu:Y.height q u<=t) (hv:Y.height q v<=t):
  Y.height q p<=crossFac L a*t:=by
 let m:=B.slp (B.rAt p i)
 let m':=B.slp (B.rAt p j)
 let z:=Y.X p-Y.origin q
 have h₁:|z.2-m*z.1|<=L*t:=Y.resBd hi hu
 have hd:a<=|m-m'|:=B.cross (i:=(p,i)) (j:=(p,j)) hij
 have hx:|z.1|<=2*L/a*t:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (S.patch 0).pos,mul_comm,mul_assoc]
  apply le_trans (mulLeR hd (absNN _))
  rw[←abs_mul,show(m-m')*z.1=(z.2-m'*z.1)-(z.2-m*z.1) by ring,two_mul]
  exact(abs_sub _ _).trans (add_le_add (Y.resBd hj hv) h₁)
 have hy:|z.2|<=L*t+L*|z.1|:=by
  have hh:=abs_add_le (z.2-m*z.1) (m*z.1)
  rw[sub_add_cancel,abs_mul] at hh
  exact hh.trans (add_le_add h₁ (mulLeR (B.slBd _) (absNN _)))
 change |z.1|+|z.2|<=_
 unfold crossFac
 linarith only[hx,hy,mulLeL hx (S.patch 0).LPos.le]
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable(Y:B.Draw)
def view(q:Idx)(s:ℝ)(p:B.Nd):=s⁻¹•(Y.X p-Y.origin q)
lemma viewNorm(q:Idx){s:ℝ}(hs:0<s)(p:B.Nd):
  l1 (Y.view q s p)=Y.height q p/s:=by
 rw[view,l1Scl,absOfPos (inv_pos.mpr hs),inv_mul_eq_div]
 rfl
lemma viewMono(q:Idx) {r s:ℝ} (hr:0<r) (hs:0<s) (p z:B.Nd):
  0<=dot (B.scl q r z-B.scl q r p) (Y.view q s z-Y.view q s p):=by
 unfold view scl
 rw[←smul_sub,←smul_sub,subSubR,subSubR,
  dotLeftScl,dotRightScl]
 exact mulNN (inv_pos.mpr hr).le (mulNN (inv_pos.mpr hs).le (Y.monotone p z))
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T j:ℕ->ℕ}{r:ℕ->ℝ}
lemma exclude(h:A.Prep q T) (hr:∀ᶠ n in U,(T n:ℝ)<=r n)
  (hj:LimF j U atTop) {p:ℕ->B.Nd}
  (hp:∀ᶠ n in U,B.radius (q n) (p n)<=(1+1/((j n:ℝ)+1))*r n ∧
   ((j n:ℝ)+1)*Y.extent (q n) (r n)<Y.height (q n) (p n)):False:=by
 let s:=fun n=>Y.height (q n) (p n)
 let V:=fun n=>Y.view (q n) (s n)
 let H:=fun n=>B.scl (q n) (r n)
 have hpos:∀ᶠ n in U,0<r n:=(h.large hr).eventually (evGt 0)
 have hs:∀ᶠ n in U,0<s n:=by
  filter_upwards[hp] with n hn
  exact(mulNN (by positivity) (Y.extentNn _ _)).trans_lt hn.2
 have he:∀ᶠ n in U,l1 (V n (p n))=1:=by
  filter_upwards[hs] with n hn
  rw[show V n (p n)=Y.view (q n) (s n) (p n) from rfl,Y.viewNorm _ hn]
  exact div_self hn.ne'
 have hv:=vecLim (he.mono fun _ hn=>hn.le)
 have hne:lim (fun n=>V n (p n))≠0:=by
  have hh:=limUniqEv (tendstoL1 hv) constLim he
  intro hz
  rw[hz,l1Zero] at hh
  exact zero_ne_one hh
 have hi:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hj
 have hk:LimF (fun n=>1+1/((j n:ℝ)+1)) U (𝓝 1):=by
  simpa using hi.const_add 1
 have hh:∀ᶠ n in U,rad (H n (p n))<=1+1/((j n:ℝ)+1):=by
  filter_upwards[hpos,hp] with n hn hn'
  unfold H
  rw[B.sclRad _ hn,div_le_iff₀ hn]
  exact hn'.1
 obtain⟨y,hp',hy⟩:=Anchor.insLim hk hh
 obtain⟨z,hz,x,u,v,hx,he⟩:=h.inwardWitness hr hy hne
 have hzero:LimF (fun n=>V n (x n)) U (𝓝 0):=by
  apply tendstoOfL1
  intro ε hε
  have hlim:=hi.const_mul (crossFac L a)
  rw[mul_zero] at hlim
  filter_upwards[he,hs,hp,(limOrder.mp hlim).2 _ hε] with n hh hn hk ht
  obtain⟨hu,hv,i,k,hij,h₁,h₂⟩:=hh
  rw[sub_zero]
  unfold V
  rw[Y.viewNorm _ hn]
  apply le_trans _ ht.le
  rw[Function.comp_apply,mul_one_div,div_le_div_iff₀ hn (by positivity)]
  have hL:=(S.patch 0).LPos
  have ha:=(S.patch 0).pos
  have hcf:0<=crossFac L a:=by unfold crossFac;positivity
  exact (mulLeR (Y.crossing hij h₁ h₂ (Y.height_le hu.le) (Y.height_le hv.le)) (by positivity:0<=(j n:ℝ)+1)).trans (by
   rw[mul_assoc,mul_comm (Y.extent _ _)]
   exact mulLeL hk.2.le hcf)
 apply hz.not_ge
 have hm:=ge_of_tendsto (tendstoDot (hx.sub hp') (hzero.sub hv))
  (show ∀ᶠ n in U,0<=dot (H n (x n)-H n (p n)) (V n (x n)-V n (p n)) from
   (hpos.and hs).mono fun n hn=>Y.viewMono _ hn.1 hn.2 _ _)
 rw[zero_sub] at hm
 simp only[dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hm ⊢
 linarith only[hm]
def Stretch(q:Idx)(T j:ℕ):Prop:=∀r:ℝ,(T:ℝ)<=r ->
  Y.extent q ((1+1/((j:ℝ)+1))*r)<=((j:ℝ)+1)*Y.extent q r
lemma violation{q:Idx} {T j:ℕ} (h:¬Y.Stretch q T j):
  ∃r:ℝ,∃p:B.Nd,(T:ℝ)<=r∧B.radius q p<=(1+1/((j:ℝ)+1))*r ∧
   ((j:ℝ)+1)*Y.extent q r<Y.height q p:=by
 unfold Stretch at h
 push Not at h
 let⟨r,hr,hh⟩:=h
 let⟨p,hp,he⟩:=Y.attained ((mulNN (by positivity) (Y.extentNn _ _)).trans_lt hh)
 exact⟨r,p,hr,hp,hh.trans_eq he.symm⟩
lemma stretch(h:A.Prep q T):∃j,∀ᶠ n in U,Y.Stretch (q n) (T n) j:=by
 by_contra he
 have hh (j):∀ᶠ n in U,¬Y.Stretch (q n) (T n) j:=
  Ultrafilter.eventually_not.mpr (fun hn=>he ⟨j,hn⟩)
 let⟨j,hj,hf⟩:=slow _ hh
 let E:=fun n (z:ℝ × B.Nd)=>(T n:ℝ)<=z.1 ∧
  B.radius (q n) z.2<=(1+1/((j n:ℝ)+1))*z.1 ∧
   ((j n:ℝ)+1)*Y.extent (q n) z.1<Y.height (q n) z.2
 let z:=fun n=>Classical.epsilon (E n)
 have hz:∀ᶠ n in U,E n (z n):=by
  filter_upwards[hf] with n hn
  let⟨r,p,hp⟩:=Y.violation (hn (j n) le_rfl)
  exact Classical.epsilon_spec (p:=E n) ⟨(r,p),hp⟩
 exact Y.exclude (p:=fun n=>(z n).2) (r:=fun n=>(z n).1)
  h (hz.mono fun _ hn=>hn.1) hj (hz.mono fun _ hn=>hn.2)
variable{Y}
lemma Stretch.iterate{q:Idx} {T j:ℕ} (h:Y.Stretch q T j) (k:ℕ):
  Y.extent q ((1+1/((j:ℝ)+1))^k*T)<=((j:ℝ)+1)^k*Y.extent q T:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[pow_succ',pow_succ',mul_assoc,mul_assoc]
  exact(h _ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (leAddNNR (by positivity))))).trans
   (mulLeL ih (by positivity))
lemma Stretch.nonzero{q:Idx}{T j:ℕ}(h:Y.Stretch q T j)(ht:0<T):
  0<Y.extent q T:=by
 have⟨p,hp⟩:∃p,Y.X p≠Y.origin q:=by
  by_cases hz:Y.origin q=0
  ·rw[hz];exact Y.nonzero
  ·exact⟨B.center,by rw[Y.center_zero];exact Ne.symm hz⟩
 have h₁:1<1+1/((j:ℝ)+1):=lt_add_of_pos_right _ (by positivity)
 have⟨k,hk⟩:=pow_unbounded_of_one_lt (B.radius q p/T) h₁
 have hr:=(div_lt_iff₀ (by positivity:0<(T:ℝ))).mp hk
 have hh:=(l1Pos (sub_ne_zero.mpr hp)).trans_le ((Y.height_le hr.le).trans (h.iterate k))
 exact pos_of_mul_pos_right hh (by positivity)
variable(Y)
lemma positive(h:A.Prep q T):∀ᶠ n in U,0<Y.extent (q n) (T n):=by
 obtain⟨_,hj⟩:=Y.stretch h
 filter_upwards[hj,h.grows.eventually (evGt 0)] with n hn ht
 exact hn.nonzero ht
end Draw
end
end Rtd
section
structure PlData(R:Vec->Vec->Prop) (w:F3->Vec) (m:F3->ℝ):Prop where
 independent:∀i j,i≠j->det (w i) (w j)≠0
 distinct:∀i j,i≠j->m i≠m j
 full:∀x,∃u,R x u
 mono:∀ {x y u v},R x u->R y v->0<=dot (y-x) (v-u)
 bdd:∀K:ℝ,∃C:ℝ,0<C∧∀ {x u},R x u->l1 x<=K->l1 u<=C
 origin:R 0 0
 nonzero:∃x u,R x u∧u≠0
 shift:∀(x:Vec) (i:F3) (t:ℝ),∃u v,
  R x u∧R (x+t•w i) v∧v.2-u.2=m i*(v.1-u.1)
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
  {D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}
namespace Anchor.Prep
lemma positive(h:A.Prep q T):∀ᶠ n in U,0<(T n:ℝ):=(natLim.comp h.grows).eventually (evGt 0)
lemma smpAt(h:A.Prep q T)(y:Vec):Nonempty (A.Drawn q (fun n=>(T n:ℝ)) y):=h.smp (.of_forall fun _=>le_rfl) _
lemma meshSmall(h:A.Prep q T):LimF (fun n=>2/(T n:ℝ)) U (𝓝 0):=((natLim.comp h.grows):LimF (fun n=>(T n:ℝ)) U atTop).const_div_atTop _
lemma basLim(h:A.Prep q T):
  LimF (fun n=>B.scl (q n) (T n) (B.basNode (q n))) U (𝓝 0):=by
 obtain⟨Z⟩:=h.smpAt 0
 have hh:=(tendstoL1 Z.tgt).add h.meshSmall
 rw[l1Zero,zero_add] at hh
 apply tendstoOfL1
 intro ε hε
 filter_upwards[h.positive,(limOrder.mp hh).2 ε hε] with n hn ht
 rw[sub_zero]
 apply le_trans _ ht.le
 unfold scl
 rw[l1Scl,l1Scl,absOfPos (inv_pos.mpr hn),inv_mul_eq_div,inv_mul_eq_div,←add_div]
 exact divLeR (B.basLe _ _) hn.le
end Anchor.Prep
namespace Draw
variable(Y:B.Draw)
def std(q:Idx)(T:ℕ)(p:B.Nd):Vec:=Y.view q (Y.extent q T) p
def Rel(q:ℕ->Idx) (T:ℕ->ℕ) (x u:Vec):Prop:=
 ∃p:ℕ->B.Nd,LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x) ∧
  LimF (fun n=>Y.std (q n) (T n) (p n)) U (𝓝 u)
lemma stdBd(h:A.Prep q T) (K:ℝ):
  ∃C:ℝ,0<C∧∀ᶠ n in U,∀p:B.Nd,rad (B.scl (q n) (T n) p)<=K ->
   l1 (Y.std (q n) (T n) p)<=C:=by
 obtain⟨C,hC,hc⟩:∃C:ℝ,0<C∧∀ᶠ n in U,Y.extent (q n) (K*T n)<=C*Y.extent (q n) (T n):=by
  obtain⟨j,hj⟩:=Y.stretch h
  have h₁:1<1+1/((j:ℝ)+1):=lt_add_of_pos_right _ (by positivity)
  obtain⟨k,hk⟩:=pow_unbounded_of_one_lt K h₁
  refine⟨((j:ℝ)+1)^k,by positivity,?_⟩
  filter_upwards[hj] with n hn
  exact(Y.extentMono _ (mulLeR hk.le (Nat.cast_nonneg _))).trans
   (hn.iterate k)
 refine⟨C,hC,?_⟩
 filter_upwards[hc,h.positive,Y.positive h] with n hn ht hs
 intro p hp
 rw[B.sclRad _ ht,div_le_iff₀ ht] at hp
 rw[std,Y.viewNorm _ hs,div_le_iff₀ hs]
 exact(Y.height_le hp).trans hn
lemma stdLim(h:A.Prep q T) {p:ℕ->B.Nd} {x:Vec}
  (hx:LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x)):
  ∃u,LimF (fun n=>Y.std (q n) (T n) (p n)) U (𝓝 u):=by
 obtain⟨C,_,hc⟩:=Y.stdBd h (rad x+1)
 refine⟨_,vecLim (K:=C) ?_⟩
 filter_upwards[hc,(limOrder.mp (tendstoRad hx)).2 _ (lt_add_one _)] with n hn hk
 exact hn _ hk.le
lemma viewInc(q:Idx)(s:ℝ){p z:B.Nd}{i j:F3}
  (h:B.rAt p i=B.rAt z j):
  (Y.view q s z).2-(Y.view q s p).2 =
   B.slp (B.rAt p i)*((Y.view q s z).1-(Y.view q s p).1):=by
 simp only[view,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smEqMul,
  ←mul_sub,subSubR,Y.blowup.incidence h]
 ring
lemma pl(h:A.Prep q T):PlData (Y.Rel q T) A.w A.m:=by
 refine⟨fun _ _ hij=>A.wDet hij,fun _ _ hij=>A.mNe hij,?_,?_,?_,?_,?_,?_⟩
 ·intro x
  obtain⟨Z⟩:=h.smpAt x
  obtain⟨u,hu⟩:=Y.stdLim h Z.tgt
  exact⟨u,Z.node,Z.tgt,hu⟩
 ·rintro x y u v ⟨p,hp,hu⟩ ⟨z,hz,hv⟩
  apply ge_of_tendsto (tendstoDot (hz.sub hp) (hv.sub hu))
  filter_upwards[h.positive,Y.positive h] with n hn hs
  exact Y.viewMono _ hn hs _ _
 ·intro K
  obtain⟨C,hC,hc⟩:=Y.stdBd h (K+1)
  refine⟨C,hC,?_⟩
  rintro x u ⟨p,hp,hu⟩ hx
  apply le_of_tendsto (tendstoL1 hu)
  filter_upwards[hc,(limOrder.mp (tendstoRad hp)).2 _ (((radLeL1 x).trans hx).trans_lt (lt_add_one _))] with n hn hk
  exact hn _ hk.le
 ·refine⟨fun n=>B.basNode (q n),h.basLim,?_⟩
  simp[std,view,origin]
 ·let Q:=fun n p=>B.radius (q n) p<=(T n:ℝ) ∧
   Y.height (q n) p=Y.extent (q n) (T n)
  let p:=fun n=>Classical.epsilon (Q n)
  have hh:∀ᶠ n in U,Q n (p n):=
   (Y.positive h).mono fun n hn=>Classical.epsilon_spec (Y.attained hn)
  obtain⟨x,hx,_⟩:=Anchor.insLim constLim (by
   filter_upwards[hh,h.positive] with n hn ht
   rw[B.sclRad _ ht,div_le_one ht]
   exact hn.1)
  obtain⟨u,hu⟩:=Y.stdLim h hx
  refine⟨x,u,⟨p,hx,hu⟩,?_⟩
  have hone:l1 u=1:=by
   apply limUniqEv (tendstoL1 hu) constLim
   filter_upwards[hh,Y.positive h] with n hn hs
   rw[std,Y.viewNorm _ hs,hn.2,div_self hs.ne']
  intro hz
  rw[hz,l1Zero] at hone
  exact zero_ne_one hone
 ·intro x i t
  obtain⟨Z⟩:=h.smpAt x
  obtain⟨u,hu⟩:=Y.stdLim h Z.tgt
  obtain⟨v,hv⟩:=Y.stdLim h (Z.trajectory i t)
  refine⟨u,v,⟨Z.node,Z.tgt,hu⟩,⟨Z.neighbor i t,Z.trajectory i t,hv⟩,?_⟩
  apply limUniqEv (hv.snd_nhds.sub hu.snd_nhds)
   ((Z.slp i).mul (hv.fst_nhds.sub hu.fst_nhds))
  exact .of_forall fun n=>Y.viewInc _ _ (Z.neighborLab i t n).symm
end Draw
end Rtd
end
namespace PlData
variable{R:Vec->Vec->Prop}{w:F3->Vec}{m:F3->ℝ}(H:PlData R w m)
lemma differenceBd{u v:Vec}{M:ℝ}(hu:l1 u<=M)(hv:l1 v<=M):
  l1 (u-v)<=2*M:=by
 rw[sub_eq_add_neg,two_mul]
 exact(l1Add _ _).trans (add_le_add hu ((l1Neg _).le.trans hv))
def cut(R:Vec->Vec->Prop)(e:Vec)(a:ℝ)(M:ℝ):Set Vec:={x | ∃u v,R x u∧R x v∧l1 u<=M∧l1 v<=M∧dot e u<a∧a<dot e v}
include H in
lemma thin(e:Vec) (a M:ℝ):IsNowhereDense (cut R e a M):=by
 rw[isNowhereDense_iff_forall_notMem_nhds]
 rintro x ⟨_,v,_,hv,_,hv',_,hgt⟩ h
 have hid:LimF id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have hlim:LimF (fun s:ℝ=>x+s•e) (𝓝[>] 0) (𝓝 x):=by
  simpa using(constLim (x:=x)).add (hid.smul (constLim (x:=e)))
 have ht:∀ᶠ t:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
 let⟨t,ht,hh⟩:=(ht.and (hlim.eventually (eventually_mem_set.mpr h))).exists
 let z:=x+t•e
 have hz:∃ᶠ y in 𝓝 z,y∈cut R e a M:=mem_closure_iff_frequently.mp hh
 apply(mul_pos ht (sub_pos.mpr hgt)).not_ge
 apply ge_of_tendsto_of_frequently (by
  simpa[l1Zero] using(tendstoL1 ((show LimF id (𝓝 z) (𝓝 z) from tendsto_id).sub_const z)).mul_const (2*M))
 apply hz.mono
 rintro y ⟨u,_,hu,_,hu',_,hlt,_⟩
 have he:dot (y-z) (u-v)=dot (y-x) (u-v)+t*(dot e v-dot e u):=by
  simp[dot,z]
  ring
 apply le_trans _ ((le_abs_self _).trans ((dotBd (y-z) (u-v)).trans
  (mulLeL (differenceBd hu' hv') (l1Nn _))))
 rw[he]
 exact(mulLeL (sub_le_sub_left hlt.le _) ht.le).trans
  (leAddNNL (H.mono hv hu))
include H in
lemma resOrder(e:Vec):
  ∀ᶠ x in residual Vec,∀u v,R x u->R x v->dot e v<=dot e u:=by
 have hh:∀ᶠ x in residual Vec,∀a:ℚ,∀M:ℕ,x ∉ cut R e a M:=by
  apply eventually_countable_forall.mpr
  intro a
  apply eventually_countable_forall.mpr
  intro M
  exact(H.thin e a M).isMeagre
 filter_upwards[hh] with x hx
 intro u v hu hv
 by_contra! h
 have⟨a,ha,ha'⟩:=exists_rat_btwn h
 have⟨M,hM⟩:=exists_nat_gt (max (l1 u) (l1 v))
 exact hx a M ⟨u,v,hu,hv,(leMaxL _ _).trans hM.le,
  (leMaxR _ _).trans hM.le,ha,ha'⟩
include H in
lemma uniqueRes:
  ∀ᶠ x in residual Vec,∀u v,R x u->R x v->u=v:=by
 filter_upwards[H.resOrder (1,0),H.resOrder (0,1)] with x h k
 intro u v hu hv
 ext
 ·simpa[dot] using le_antisymm (h _ _ hv hu) (h _ _ hu hv)
 ·simpa[dot] using le_antisymm (k _ _ hv hu) (k _ _ hu hv)
lemma translated{P:Vec->Prop} (h:∀ᶠ x in residual Vec,P x) (t:Vec):
  ∀ᶠ x in residual Vec,P (x+t):=
 (show LimF (Homeomorph.addRight t) (residual Vec) (residual Vec) from
  (Homeomorph.addRight t).residual_map_eq.le).eventually h
end PlData
section
structure PlBranch(R:Vec->Vec->Prop) (w:F3->Vec) (m:F3->ℝ)
  (F:Vec->Vec):Prop where
 data:PlData R w m
 locBd:∃C:ℝ,0<C∧∀x,l1 x<=1->l1 (F x)<=C
 paired:∀ {x u},R x u->∀y,0<=dot (y-x) (F y-u)
 shift:∀x i (t:ℝ),(F (x+t•w i)).2-(F x).2 =
  m i*((F (x+t•w i)).1-(F x).1)
namespace PlData
variable{R:Vec->Vec->Prop}{w:F3->Vec}{m:F3->ℝ}(H:PlData R w m)
lemma auxiliary:∃f:Ultrafilter Vec,(f:Filter Vec)<=𝓝 0 ∧
  (f:Filter Vec)<=residual Vec:=by
 have:(𝓝 (0:Vec) ⊓ residual Vec).NeBot:=by
  apply inf_neBot_iff.mpr
  intro s hs t ht
  exact frequently_iff.mp (mem_closure_iff_frequently.mp ((dense_of_mem_residual ht) 0)) hs
 exact⟨Ultrafilter.of _,(Ultrafilter.of_le _).trans inf_le_left,
  (Ultrafilter.of_le _).trans inf_le_right⟩
lemma smallLim{f:Ultrafilter Vec} (hf:(f:Filter Vec)<=𝓝 0) (x:Vec):
  LimF (fun t=>t+x) f (𝓝 x):=by
 simpa using(show LimF id (f:Filter Vec) (𝓝 0) from tendsto_id.mono_left hf).add_const x
include H in
lemma branch:∃F,PlBranch R w m F:=by
 obtain⟨f,hf,hr⟩:=auxiliary
 choose g hg using H.full
 have small (x:Vec):=tendstoL1 (smallLim hf x)
 have he (x:Vec):∃u,LimF (fun t=>g (t+x)) f (𝓝 u):=by
  obtain⟨C,_,hc⟩:=H.bdd (l1 x+1)
  have hh:∀ᶠ t in (f:Filter Vec),g (t+x)∈Metric.closedBall (0:Vec) C:=by
   filter_upwards[(limOrder.mp (small x)).2 _ (lt_add_one _)] with t ht
   rw[Metric.mem_closedBall,dist_zero_right]
   exact(normLeL1 _).trans (hc (hg _) ht.le)
  obtain⟨u,_,hu⟩:=(isCompact_closedBall (0:Vec) C).ultrafilter_le_nhds'
   (f.map fun t=>g (t+x)) hh
  rw[Ultrafilter.coe_map] at hu
  exact⟨u,hu⟩
 choose F hF using he
 refine⟨F,H,?_,?_,?_⟩
 ·obtain⟨C,hC,hc⟩:=H.bdd 2
  refine⟨C,hC,fun x hx=>?_⟩
  apply le_of_tendsto (tendstoL1 (hF x))
  filter_upwards[(limOrder.mp (small x)).2 2 (by linarith)] with t ht
  exact hc (hg _) ht.le
 ·intro x u hu y
  apply ge_of_tendsto (tendstoDot ((smallLim hf y).sub_const x) ((hF y).sub_const u))
  exact .of_forall fun _=>H.mono hu (hg _)
 ·intro x i s
  let y:=x+s•w i
  apply limUniqEv ((hF y).snd_nhds.sub (hF x).snd_nhds)
   (((hF y).fst_nhds.sub (hF x).fst_nhds).const_mul (m i))
  filter_upwards[(translated H.uniqueRes x).filter_mono hr,
   (translated H.uniqueRes y).filter_mono hr] with t hx hy
  obtain⟨u,v,hu,hv,hh⟩:=H.shift (t+x) i s
  rw[add_assoc] at hv
  rw[(hx _ _ hu (hg _)),(hy _ _ hv (hg _))] at hh
  exact hh
end PlData
end
namespace PlBranch
variable{R:Vec->Vec->Prop}{w:F3->Vec}{m:F3->ℝ}{F:Vec->Vec}(H:PlBranch R w m F)
lemma span{u v:Vec}(h:det u v≠0)(x:Vec):
  ∃a b:ℝ,x=a•u+b•v:=by
 refine⟨det x v/det u v,det u x/det u v,?_⟩
 ext <;> simp
  <;> field_simp <;> unfold det <;> ring
lemma twoLines{x:Vec}{a b:ℝ}(h:a≠b)(hx:x.2=a*x.1)(hy:x.2=b*x.1):
  x=0:=by
 have he:x.1=0:=by
  by_contra he
  exact h (mul_right_cancel₀ he (hx.symm.trans hy))
 exact Prod.ext he (by rw[hx,he,mul_zero];rfl)
lemma rectangle(x p q:Vec)(F:Vec->Vec):
  F (x+q+p)-F (x+q)-(F (x+p)-F x) =
  F (x+p+q)-F (x+p)-(F (x+q)-F x):=by
 rw[add_right_comm x q p]
 abel
include H in
lemma par(x q:Vec)(i:F3)(a:ℝ):let z:=F (x+q+a•w i)-F (x+q)-(F (x+a•w i)-F x)
  z.2=m i*z.1:=by simp[Prod.snd_sub,Prod.fst_sub,H.shift,mul_sub]
include H in
lemma commute(x:Vec) {i j:F3} (h:i≠j) (a b:ℝ):
  F (x+b•w j+a•w i)-F (x+b•w j)=F (x+a•w i)-F x:=by
 apply sub_eq_zero.mp
 apply twoLines (H.data.distinct i j h) (H.par x (b•w j) i a)
 rw[rectangle]
 exact H.par x (a•w i) j b
lemma others(i:F3):∃j k:F3,i≠j∧i≠k∧j≠k:=by
 fin_cases i
 ·exact⟨1,2,by decide⟩
 ·exact⟨0,2,by decide⟩
 ·exact⟨0,1,by decide⟩
include H in
lemma fixed(x y:Vec)(i:F3)(a:ℝ):
  F (x+y+a•w i)-F (x+y)=F (x+a•w i)-F x:=by
 obtain⟨j,k,hj,hk,hjk⟩:=others i
 obtain⟨b,c,rfl⟩:=span (H.data.independent _ _ hjk) y
 rw[←add_assoc x,H.commute _ hk,H.commute _ hj]
include H in
lemma additive(x y:Vec):F (x+y)-F 0=(F x-F 0)+(F y-F 0):=by
 have hh:F (0+x+y)-F (0+x)=F (0+y)-F 0:=by
  obtain⟨b,c,rfl⟩:=span (H.data.independent 0 1 (by decide)) y
  rw[←add_assoc (0+x),←add_assoc 0 (b•w 0),add_right_comm 0 x (b•w 0)]
  have he:=H.fixed 0 x 0 b
  have hf:=H.fixed (0+b•w 0) x 1 c
  rw[add_right_comm 0 x (b•w 0)] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by
   have hh:=congrArg₂ (·+·) he hf
   linear_combination (norm:=abel) hh)
 rw[zero_add,zero_add] at hh
 rw[←sub_add_sub_cancel _ (F x) (F 0),hh,add_comm]
end PlBranch
end RC.FR
section
section
namespace RC.FR
open Arrays
namespace PlBranch
variable{R:Vec->Vec->Prop}{w:F3->Vec}{m:F3->ℝ}{F:Vec->Vec}(H:PlBranch R w m F)
def incrementsHom:Vec →+ Vec where
 toFun x:=F x-F 0
 map_zero':=sub_self _
 map_add':=H.additive
lemma homCont:Cts H.incrementsHom:=by
 obtain⟨C,_,hc⟩:=H.locBd
 have he:{x:Vec | l1 x<=1}∈𝓝 0:=
  (contL1.tendsto 0).eventually (ge_mem_nhds (by rw[l1Zero];norm_num))
 apply H.incrementsHom.continuous_of_isBounded_nhds_zero he
 apply(Metric.isBounded_iff_subset_closedBall 0).mpr
 refine⟨2*C,?_⟩
 rintro _ ⟨x,hx,rfl⟩
 rw[Metric.mem_closedBall,dist_zero_right]
 exact(normLeL1 _).trans (PlData.differenceBd (hc x hx)
  (hc 0 (by rw[l1Zero];norm_num)))
include H in
lemma continuous:Cts F:=by
 have hh:Cts (fun x=>F x-F 0):=H.homCont
 simpa using hh.add_const (F 0)
include H in
lemma unique{x u:Vec} (hu:R x u):F x=u:=by
 let e:=u-F x
 have hid:LimF id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have hh:0<=dot e (F x-u):=by
  apply ge_of_tendsto (tendstoDot (constLim (x:=e))
   (((H.continuous.tendsto x).comp (by
    simpa using(constLim (x:=x)).add (hid.smul (constLim (x:=e))))).sub_const u))
  have ht:∀ᶠ t:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
  filter_upwards[ht] with t hp
  have hm:=H.paired hu (x+t•e)
  rw[add_sub_cancel_left,dotLeftScl] at hm
  exact nonneg_of_mul_nonneg_right hm hp
 by_contra h
 have hp:=dotSelfPos (show e≠0 from sub_ne_zero.mpr (Ne.symm h))
 rw[←neg_sub u (F x)] at hh
 change 0<=dot e (-e) at hh
 simp only[dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hh hp
 linarith only[hh,hp]
def linear:Vec →L[ℝ] Vec:=H.incrementsHom.toRealLinearMap H.homCont
lemma applyLin(x:Vec):H.linear x=F x:=by
 change F x-F 0=F x
 rw[H.unique H.data.origin,sub_zero]
end PlBranch
def FitsTriple(M:Vec →L[ℝ] Vec)(w:F3→Vec)(m:F3→ℝ):Prop:=∀i,(M (w i)).2=m i*(M (w i)).1
namespace PlData
variable{R:Vec->Vec->Prop}{w:F3->Vec}{m:F3->ℝ}(H:PlData R w m)
include H in
lemma linear:∃M:Vec →L[ℝ] Vec,FitsTriple M w m∧∀ {x u},R x u→M x=u:=by
 obtain⟨F,hF⟩:=H.branch
 refine⟨hF.linear,?_,fun {_ _} hu=>(hF.applyLin _).trans (hF.unique hu)⟩
 intro i
 simpa[one_smul,zero_add,hF.unique H.origin,Prod.fst_zero,Prod.snd_zero,
  sub_zero,hF.applyLin] using (hF.shift 0 i 1)
end PlData
namespace FitsTriple
variable{M N:Vec →L[ℝ] Vec}{w:F3→Vec}{m:F3→ℝ}
section
variable(hu:FitsTriple M w m)
include hu
lemma scale(s:ℝ):FitsTriple (s•M) w m:=by
 intro i
 simp only[smul_apply,Prod.smul_fst,Prod.smul_snd,smEqMul,hu i]
 ring
lemma single {i j:F3}
  (h:det (w i) (w j)≠0) (he:(M (w i)).1=0) (x:Vec):
  (M x).2=m j*(M x).1:=by
 obtain⟨s,t,rfl⟩:=PlBranch.span h x
 simp only[map_add,map_smul,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
  smEqMul,hu i,hu j,he]
 ring
lemma vanish
  (hw:∀i j,i≠j->det (w i) (w j)≠0) (hm:∀i j,i≠j->m i≠m j)
  {i:F3} (he:(M (w i)).1=0) (x:Vec):M x=0:=by
 obtain⟨j,k,hj,hk,hjk⟩:=PlBranch.others i
 exact PlBranch.twoLines (hm _ _ hjk)
  (hu.single (hw _ _ hj) he x) (hu.single (hw _ _ hk) he x)
lemma agree (hv:FitsTriple N w m)
  (hw:∀i j,i≠j->det (w i) (w j)≠0) (hm:∀i j,i≠j->m i≠m j)
  {i:F3} (he:(M (w i)).1=(N (w i)).1):M=N:=by
 apply ContinuousLinearMap.ext
 intro x
 exact sub_eq_zero.mp (((show FitsTriple (M-N) w m from by
  intro i
  simp only[sub_apply,Prod.fst_sub,Prod.snd_sub,hu i,hv i,mul_sub])).vanish hw hm (i:=i) (sub_eq_zero.mpr he) x)
lemma bijective
  (hm:∀i j,i≠j->m i≠m j)
  (he:∀i,(M (w i)).1≠0):Function.Bijective M:=by
 have hs:Function.Surjective M:=by
  intro x
  obtain⟨s,t,hx⟩:=PlBranch.span (by
   have hh:det (M (w 0)) (M (w 1)) =
     (M (w 0)).1*(M (w 1)).1*(m 1-m 0):=by
    rw[det,hu 0,hu 1]
    ring
   rw[hh]
   exact mul_ne_zero (mul_ne_zero (he 0) (he 1)) (sub_ne_zero.mpr (hm 1 0 (by decide)))) x
  exact⟨s•w 0+t•w 1,by rw[map_add,map_smul,map_smul];exact hx.symm⟩
 exact⟨(LinearMap.injective_iff_surjective (f:=M.toLinearMap)).mpr hs,hs⟩
end
end FitsTriple
end RC.FR
end
end
namespace RC.FR
open Arrays
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def dir(D:S.Data)(l:B.Car):Vec:=(mesh L a)⁻¹•B.vel D l
variable{B}{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}
namespace Anchor
lemma projection(A:Anchor B G)(l:B.Car):
  2<=(B.dir D l).1+B.slp l*(B.dir D l).2:=by
 simp only[dir,vel,Prod.smul_fst,Prod.smul_snd,smEqMul]
 rw[mul_left_comm (B.slp l),←mul_add,le_inv_mul_iff₀ (meshPos S)]
 unfold mesh
 linarith only[(A.route.velProj A.rich.good l)]
def targetNode(A:Anchor B G)(q:Idx)(T:ℕ):=B.nearest (idxReal q+(T:ℝ)•A.w 0)
lemma Prep.targetLim(h:A.Prep q T):
  LimF (fun n=>B.scl (q n) (T n) (A.targetNode (q n) (T n))) U (𝓝 (A.w 0)):=by
 obtain⟨Z⟩:=h.smpAt (A.w 0)
 apply tendstoOfL1
 intro ε hε
 have hh:=tendstoL1 (Z.tgt.sub_const (A.w 0))
 rw[sub_self,l1Zero] at hh
 filter_upwards[h.positive,(limOrder.mp hh).2 ε hε] with n hn hk
 apply le_trans _ hk.le
 let t:=(T n:ℝ)
 let y:=idxReal (q n)+t•A.w 0
 have he (p:B.Nd):B.scl (q n) t p-A.w 0=t⁻¹•(B.cellPt p-y):=by
  unfold scl y
  rw[←sub_sub,smul_sub _ _ (t•_),inv_smul_smul₀ (show t≠0 from hn.ne')]
 rw[he,he,l1Scl,l1Scl]
 exact mulLeL (B.nearLe _ _) (absNN _)
end Anchor
namespace Draw
variable(Y:B.Draw)
lemma linView(h:A.Prep q T):
  ∃M:Vec →L[ℝ] Vec,FitsTriple M A.w A.m∧(∀i,0<(M (A.w i)).1) ∧
   ∀ {p:ℕ→B.Nd} {x:Vec},LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x) →
    LimF (fun n=>Y.std (q n) (T n) (p n)) U (𝓝 (M x)):=by
 have hd:=Y.pl h
 obtain⟨M,hm,hM⟩:=hd.linear
 refine⟨M,hm,?_,?_⟩
 ·intro i
  have hn:(M (A.w i)).1≠0:=by
   intro he
   obtain⟨x,u,hu,hn⟩:=hd.nonzero
   exact hn ((hM hu).symm.trans (hm.vanish hd.independent hd.distinct he x))
  obtain⟨u,hu⟩:=hd.full (A.w i)
  have hh:=hd.mono hd.origin hu
  rw[←hM hu,sub_zero,sub_zero,dot,hm i,mul_left_comm _ (A.m i),←mul_assoc,←add_mul] at hh
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh ((lt_of_lt_of_le (by norm_num:(0:ℝ)<2) (A.projection (B.rAt A.p i))))) hn.symm
 ·intro p x hx
  obtain⟨u,hu⟩:=Y.stdLim h hx
  rw[hM (show Y.Rel q T x u from⟨p,hx,hu⟩)]
  exact hu
structure Ch(A:Anchor B G) where
 map:Vec ≃L[ℝ] Vec
 fits:FitsTriple map.toContinuousLinearMap A.w A.m
 unit:(map (A.w 0)).1=1
lemma ch(A:Anchor B G) (Y:B.Draw):Nonempty (Ch A):=by
 let⟨M,hm,hp,_⟩:=Y.linView A.standard
 let s:=(M (A.w 0)).1
 let N:=s⁻¹•M
 have hN:FitsTriple N A.w A.m:=hm.scale _
 have hs:0<s:=hp 0
 have hh (i:F3):(N (A.w i)).1=s⁻¹*(M (A.w i)).1:=rfl
 have hne (i:F3):(N (A.w i)).1≠0:=by rw[hh];exact(mul_pos (inv_pos.mpr hs) (hp i)).ne'
 exact⟨((LinearEquiv.ofBijective N.toLinearMap (hN.bijective (fun _ _ h=>A.mNe h) hne)).toContinuousLinearEquiv),hN,(hh 0).trans (inv_mul_cancel₀ hs.ne')⟩
variable(C:Ch A)
def scale(Y:B.Draw)(A:Anchor B G)(q:Idx)(T:ℕ):ℝ:=(Y.X (A.targetNode q T)-Y.origin q).1
def actual(Y:B.Draw)(A:Anchor B G)(q:Idx)(T:ℕ)(p:B.Nd):Vec:=Y.view q (Y.scale A q T) p
lemma stdRatio(A:Anchor B G)(q:Idx)(T:ℕ):
  (Y.std q T (A.targetNode q T)).1=Y.scale A q T/Y.extent q T:=by
 rw[std,view,Prod.smul_fst,smEqMul,inv_mul_eq_div]
 rfl
lemma normalized(h:A.Prep q T):
  ∃s:ℝ,0<s∧LimF (fun n=>Y.scale A (q n) (T n) /
    Y.extent (q n) (T n)) U (𝓝 s) ∧
   ∀ {p:ℕ->B.Nd} {x:Vec},LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x) ->
    LimF (fun n=>Y.std (q n) (T n) (p n)) U (𝓝 (s•C.map x)):=by
 obtain⟨M,hm,hp,hM⟩:=Y.linView h
 let s:=(M (A.w 0)).1
 refine⟨s,hp 0,?_,?_⟩
 ·simpa[Y.stdRatio] using(hM h.targetLim).fst_nhds
 ·have hh:M=s•C.map.toContinuousLinearMap:=by
   apply hm.agree (C.fits.scale s) (fun _ _ h=>A.wDet h) (fun _ _ h=>A.mNe h)
    (i:=0)
   change s=s*(C.map (A.w 0)).1
   rw[C.unit,mul_one]
  intro p x hx
  have hu:=hM hx
  rw[hh] at hu
  exact hu
lemma sclPos(h:A.Prep q T):∀ᶠ n in U,0<Y.scale A (q n) (T n):=by
 let⟨C⟩:=Y.ch A
 let⟨s,hs,hh,_⟩:=Y.normalized C h
 filter_upwards[Y.positive h,(limOrder.mp hh).1 0 hs] with n hn hk
 rwa[lt_div_iff₀ hn,zero_mul] at hk
lemma actLim(h:A.Prep q T) {p:ℕ->B.Nd} {x:Vec}
  (hx:LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x)):
  LimF (fun n=>Y.actual A (q n) (T n) (p n)) U (𝓝 (C.map x)):=by
 obtain⟨s,hs,hh,hM⟩:=Y.normalized C h
 have he:=(hh.inv₀ hs.ne').smul (hM hx)
 rw[inv_smul_smul₀ hs.ne'] at he
 apply he.congr'
 filter_upwards[Y.positive h] with n hn
 unfold std view actual
 rw[inv_div,smul_smul,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hn.ne',one_mul]
 rfl
end Draw
end Rtd
section
lemma uniqueTest{a x:Vec} {b:ℝ} (C:Vec ≃L[ℝ] Vec)
  (h:∀e:Vec,0<=dot e (b•(x+C e)-a)):
  a=b•x:=by
 let v:=a-b•x
 have hh:0<=dot v (b•(x+C 0)-a):=by
  have hid:LimF id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (tendstoDot (constLim (x:=v))
   (((C.continuous.tendsto 0 |>.comp (by
    simpa using hid.smul (constLim (x:=v)))).const_add x |>.const_smul b).sub_const a))
  have ht:∀ᶠ t:ℝ in 𝓝[>] 0,0<t:=self_mem_nhdsWithin
  filter_upwards[ht] with t hp
  have hm:=h (t•v)
  rw[dotLeftScl] at hm
  exact nonneg_of_mul_nonneg_right hm hp
 rw[map_zero,add_zero,←neg_sub a (b•x)] at hh
 change 0<=dot v (-v) at hh
 by_contra he
 have hp:=dotSelfPos (show v≠0 from sub_ne_zero.mpr he)
 simp only[dot,Prod.fst_neg,Prod.snd_neg,mul_neg] at hh hp
 linarith only[hh,hp]
lemma testedLim{u:ℕ->Vec} {x:Vec} (C:Vec ≃L[ℝ] Vec)
  (h:∀e:Vec,∃d f:ℕ->Vec,LimF d U (𝓝 e)∧LimF f U (𝓝 (x+C e)) ∧
   ∀ᶠ n in U,0<=dot (d n) (f n-u n)):
  LimF u U (𝓝 x):=by
 let c:=fun n=>(1+l1 (u n))⁻¹
 let v:=fun n=>c n•u n
 have hc (n):0<c n:=inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (l1Nn _))
 have he (n):l1 (v n)+c n=1:=by
  unfold v
  rw[l1Scl,absOfPos (hc n),add_comm,mul_comm]
  unfold c
  have hh:=l1Nn (u n)
  field_simp
 have hb:LimF c U (𝓝 (lim c)):=by
  apply limNn (M:=1) (fun n=>(hc n).le)
  intro n
  linarith[he n,l1Nn (v n)]
 have ha:LimF v U (𝓝 (lim v)):=by
  apply vecLim (K:=1)
  exact .of_forall fun n=>by linarith[he n,hc n]
 have hx:lim v=lim c•x:=by
  apply uniqueTest C
  intro e
  obtain⟨d,f,hd,hf,hh⟩:=h e
  apply ge_of_tendsto (tendstoDot hd ((hb.smul hf).sub ha))
  filter_upwards[hh] with n hn
  unfold v
  rw[←smul_sub,dotRightScl]
  exact mulNN (hc n).le hn
 have hn:lim c≠0:=by
  have hh:l1 (lim v)+lim c=1:=
   limUniqEv ((tendstoL1 ha).add hb)
    constLim (.of_forall he)
  intro hz
  rw[hx,hz,zero_smul,l1Zero,add_zero] at hh
  exact zero_ne_one hh
 have hu:=(hb.inv₀ hn).smul ha
 rw[hx,inv_smul_smul₀ hn] at hu
 exact hu.congr' (.of_forall fun n=>inv_smul_smul₀ (hc n).ne' _)
namespace Rtd.Draw
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
  {D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
def Ord(Y:B.Draw) (A:Anchor B G) (q:Idx) (T:ℕ) (u x:Vec):Prop:=
 ∀p:B.Nd,0<=dot (Y.actual A q T p-x) (B.scl q T p-u)
lemma converse(h:A.Prep q T) {u x:ℕ->Vec} {y:Vec}
  (hx:LimF x U (𝓝 y))
  (hu:∀ᶠ n in U,Y.Ord A (q n) (T n) (u n) (x n)):
  LimF u U (𝓝 (C.map.symm y)):=by
 apply testedLim C.map.symm
 intro e
 obtain⟨Z⟩:=h.smpAt (C.map.symm y+C.map.symm e)
 have he:=(Y.actLim C h Z.tgt).sub hx
 rw[map_add,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
  (add_sub_cancel_left)] at he
 exact⟨_,_,he,Z.tgt,hu.mono fun n hn=>hn (Z.node n)⟩
lemma fromAct(h:A.Prep q T) {p:ℕ->B.Nd} {y:Vec}
  (hy:LimF (fun n=>Y.actual A (q n) (T n) (p n)) U (𝓝 y)):
  LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 (C.map.symm y)):=
 Y.converse C h hy ((h.positive.and (Y.sclPos h)).mono fun n hn =>
  (by
   intro z
   have hm:=Y.viewMono (q n) hn.1 hn.2 (p n) z
   unfold actual
   simpa only[dot,mul_comm] using hm))
end Rtd.Draw
end
namespace Rtd
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
lemma sclRatio(h:A.Prep q T) (t:ℕ) (ht:0<t):
  LimF (fun n=>Y.scale A (q n) (t*T n)/Y.scale A (q n) (T n)) U (𝓝 (t:ℝ)):=by
 let⟨C⟩:=Y.ch A
 let p:=fun n=>A.targetNode (q n) (t*T n)
 have hl:=(Y.actLim C h (by
  apply((h.larger (T':=fun n=>t*T n)
   (.of_forall fun _=>Nat.le_mul_of_pos_left _ ht)).targetLim.const_smul (t:ℝ)).congr'
  exact .of_forall fun n=>by
   dsimp only[scl]
   rw[Nat.cast_mul,smul_smul,mul_inv,mul_inv_cancel_left₀ (by positivity:(t:ℝ)≠0)])).fst_nhds
 rw[map_smul,Prod.smul_fst,smEqMul,C.unit,mul_one] at hl
 apply hl.congr'
 exact .of_forall fun n=>by
  dsimp only[actual,view,Prod.smul_fst,smul_eq_mul]
  rw[inv_mul_eq_div]
  rfl
lemma fixRank(B:Rtd S)(p:B.Nd):
  LimF (fun n:ℕ=>B.scl (0,0) n p) U (𝓝 0):=by
 simpa[zero_smul,scl] using (((natLim (R:=ℝ)).mono_left ULe).inv_tendsto_atTop).smul_const (B.cellPt p-idxReal (0,0))
lemma invScl(A:Anchor B G):
  LimF (fun n=>(Y.scale A (0,0) n)⁻¹) U (𝓝 0):=by
 let⟨C⟩:=Y.ch A
 let⟨p,hp⟩:=Y.nonzero
 have hh:=tendstoL1 (Y.actLim C A.standard (fixRank B p))
 rw[map_zero,l1Zero] at hh
 have hl:=hh.div_const (l1 (Y.X p))
 rw[zero_div] at hl
 apply hl.congr'
 filter_upwards[Y.sclPos A.standard] with n hn
 change 0<Y.scale A (0,0) n at hn
 change l1 (Y.actual A (0,0) n p)/l1 (Y.X p)=_
 rw[actual,view,Y.orgZero,sub_zero,l1Scl,absOfPos (inv_pos.mpr hn),
  mul_div_cancel_right₀ _ (l1Pos hp).ne']
lemma bddZero(A:Anchor B G){p:ℕ->B.Nd}{K:ℝ}
  (h:∀ᶠ n in U,l1 (Y.X (p n))<=K):
  LimF (fun n=>Y.actual A (0,0) n (p n)) U (𝓝 0):=by
 have he:=(Y.invScl A).abs.mul_const K
 rw[abs_zero,zero_mul] at he
 apply tendstoOfL1
 intro ε hε
 filter_upwards[h,(limOrder.mp he).2 _ hε] with n hn hk
 rw[sub_zero,actual,view,Y.orgZero,sub_zero,l1Scl]
 exact(mulLeL hn (absNN _)).trans hk.le
include C in
lemma proper(K:ℝ):{p | l1 (Y.X p)<=K}.Finite:=by
 by_contra he
 have hh (n:ℕ):∃p,l1 (Y.X p)<=K∧(n:ℝ)<B.radius (0,0) p:=by
  by_contra! h
  exact he ((B.finRad (0,0) n).subset fun x hx=>h _ hx)
 choose p hp hu using hh
 have hl:=tendstoRad (Y.fromAct C A.standard (p:=p) (y:=0)
  (Y.bddZero A (.of_forall hp)))
 rw[map_zero,radZero] at hl
 obtain⟨n,hn,hh⟩:=(A.standard.positive.and ((limOrder.mp hl).2 _ one_pos)).exists
 change 0<(n:ℝ) at hn
 change rad (B.scl (0,0) n (p n))<1 at hh
 rw[B.sclRad _ hn,div_lt_one hn] at hh
 exact(hu n).not_ge hh.le
include C in
lemma nearEx(x:Vec):∃p,∀z,rad (Y.X p-x)<=rad (Y.X z-x):=by
 let f:=fun p=>rad (Y.X p-x)
 have hf t:{p | f p<=t}.Finite:=by
  apply(Y.proper C (2*t+l1 x)).subset
  intro p hp
  have hh:=l1Add (Y.X p-x) x
  rw[sub_add_cancel] at hh
  exact hh.trans (add_le_add_left ((l1LeRad _).trans (mulLeL hp
   (by norm_num:(0:ℝ)<=2))) _)
 let⟨p,_,he⟩:=leastCost f hf (fun _=>True) ⟨B.center,trivial⟩
 exact⟨p,fun z=>he z trivial⟩
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
def sclPt(Y:B.Draw)(A:Anchor B G)(q:Idx)(T:ℕ)(u:Vec):Vec:=(Y.scale A q T)⁻¹•(u-Y.origin q)
def Near(p:B.Nd)(u:Vec):Prop:=∀z,rad (Y.X p-u)<=rad (Y.X z-u)
lemma nearSelf(p:B.Nd):Y.Near p (Y.X p):=by
 intro z
 rw[sub_self,radZero]
 exact radNn _
def assignPt(u:Vec):B.Nd:=(Y.nearEx C u).choose
variable{Y}
lemma Near.normalized{u:Vec} {p:B.Nd} (h:Y.Near p u)
  (A:Anchor B G) (q:Idx) (T:ℕ) (z:B.Nd):
  rad (Y.actual A q T p-Y.sclPt A q T u) <=
   rad (Y.actual A q T z-Y.sclPt A q T u):=by
 simp only[actual,view,sclPt,←smul_sub,subSubR,radScl]
 exact mulLeL (h z) (absNN _)
lemma nearDot{x y u:Vec} (h:rad (x-u)<=rad (y-u)):
  0<=dot (y-x) (y-u):=by
 have he:2*dot (y-x) (y-u)=rad (y-u)^2-rad (x-u)^2+dot (y-x) (y-x):=by
  rw[radSq,radSq]
  simp[dot]
  ring
 nlinarith[he,h,radNn (x-u),dotSelfNn (y-x)]
variable(Y){p:ℕ->B.Nd}{u:ℕ->Vec}{y:Vec}
section
variable(h:A.Prep q T)(hu:∀ᶠ n in U,Y.Near (p n) (u n))
include h hu
lemma nearLim
  (hl:LimF (fun n=>Y.sclPt A (q n) (T n) (u n)) U (𝓝 y)):
  LimF (fun n=>Y.actual A (q n) (T n) (p n)) U (𝓝 y):=by
 let⟨C⟩:=Y.ch A
 let⟨Z⟩:=h.smpAt (C.map.symm y)
 have he:=Y.actLim C h Z.tgt
 rw[ContinuousLinearEquiv.apply_symm_apply] at he
 let W:=fun n=>Y.actual A (q n) (T n)
 apply tendstoOfL1
 intro ε hε
 filter_upwards[hu,(limOrder.mp (by
  simpa only[sub_self,radZero,l1Zero,mul_zero,zero_add] using
   ((tendstoRad (he.sub hl)).const_mul 2).add (tendstoL1 (hl.sub_const y)))).2 _ hε] with n hn hk
 apply le_trans (l1Triangle _ ((fun n=>Y.sclPt A (q n) (T n) (u n)) n) _) (le_trans _ hk.le)
 exact add_le_add_left ((l1LeRad _).trans (mulLeL
  (hn.normalized A (q n) (T n) (Z.node n)) (by norm_num))) _
lemma fromNear
  (hl:LimF (fun n=>Y.actual A (q n) (T n) (p n)) U (𝓝 y)):
  LimF (fun n=>Y.sclPt A (q n) (T n) (u n)) U (𝓝 y):=by
 let⟨C⟩:=Y.ch A
 apply testedLim (ContinuousLinearEquiv.refl ℝ Vec)
 intro e
 let⟨Z⟩:=h.smpAt (C.map.symm (y+e))
 have he:=Y.actLim C h Z.tgt
 rw[ContinuousLinearEquiv.apply_symm_apply] at he
 have hh:=he.sub hl
 rw[add_sub_cancel_left] at hh
 exact⟨_,_,hh,he,hu.mono fun n hn=>nearDot (hn.normalized A (q n) (T n) (Z.node n))⟩
end
lemma rankBox{K:ℕ} (h:A.Prep q T)
  (hp:∀ᶠ n in U,(p n).val∈box (q n) (K*T n)):
  ∃x,LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 x):=by
 refine⟨_,vecLim (K:=2*K+1) ?_⟩
 filter_upwards[h.positive,hp,(limOrder.mp h.meshSmall).2 _ one_pos] with n ht hn hk
 let v:=(T n:ℝ)⁻¹•idxReal ((p n).val-q n)
 have hh:=l1Add (B.scl (q n) (T n) (p n)-v) v
 rw[sub_add_cancel,add_comm] at hh
 apply hh.trans (add_le_add _ ((B.sclErr _ ht _).trans hk.le))
 unfold v
 rw[l1Scl,absOfPos (inv_pos.mpr ht),inv_mul_eq_div,idxRealSub,div_le_iff₀ ht]
 simpa[Nat.cast_mul,mul_assoc] using idxBd hn
lemma idxLim(h:A.Prep q T)
  (hp:LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 y)):
  LimF (fun n=>(T n:ℝ)⁻¹•C.map (idxReal ((p n).val-q n))) U (𝓝 (C.map y)):=by
 have he:LimF (fun n=>B.scl (q n) (T n) (p n) -
   (T n:ℝ)⁻¹•idxReal ((p n).val-q n)) U (𝓝 0):=by
  apply tendstoOfL1
  intro ε hε
  filter_upwards[h.positive,(limOrder.mp h.meshSmall).2 _ hε] with n hn ht
  rw[sub_zero]
  exact(B.sclErr _ hn _).trans ht.le
 simpa[Function.comp_def,sub_sub_cancel,sub_zero,map_smul] using ((C.map.continuous.tendsto (y-0)).comp (hp.sub he))
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
lemma compare(h:A.Prep q T) (K:ℕ) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in U,∀(p:B.Nd) (x:Vec),Y.Near p x ->
   p.val∈box (q n) (K*T n)∨l1 (Y.sclPt A (q n) (T n) x)<=K ->
   l1 (Y.sclPt A (q n) (T n) x -
    (T n:ℝ)⁻¹•C.map (idxReal (p.val-q n)))<=ε:=by
 by_contra he
 let Z:=fun n (z:B.Nd × Vec)=>Y.Near z.1 z.2 ∧
  (z.1.val∈box (q n) (K*T n)∨l1 (Y.sclPt A (q n) (T n) z.2)<=K) ∧
   ¬l1 (Y.sclPt A (q n) (T n) z.2 -
    (T n:ℝ)⁻¹•C.map (idxReal (z.1.val-q n)))<=ε
 let p:=fun n=>(Classical.epsilon (Z n)).1
 let u:=fun n=>(Classical.epsilon (Z n)).2
 have hh:∀ᶠ n in U,Z n (p n,u n):=by
  filter_upwards[Ultrafilter.eventually_not.mpr he] with n hn
  push Not at hn
  let⟨p,x,hp,hx,hz⟩:=hn
  exact Classical.epsilon_spec (p:=Z n) ⟨(p,x),hp,hx,hz.not_ge⟩
 have hu:=hh.mono fun _ hn=>hn.1
 have hv:∃y,
   LimF (fun n=>Y.sclPt A (q n) (T n) (u n)) U (𝓝 y) ∧
   LimF (fun n=>B.scl (q n) (T n) (p n)) U (𝓝 (C.map.symm y)):=by
  rcases Ultrafilter.eventually_or.mp (hh.mono fun _ hn=>hn.2.1) with hk | hk
  ·let⟨x,hx⟩:=rankBox h (p:=p) hk
   refine⟨_,Y.fromNear h hu (Y.actLim C h hx),?_⟩
   rwa[ContinuousLinearEquiv.symm_apply_apply]
  ·have he:=vecLim (x:=fun n=>Y.sclPt A (q n) (T n) (u n)) hk
   exact⟨_,he,Y.fromAct C h (Y.nearLim h hu he)⟩
 let⟨y,hy,hv⟩:=hv
 have hs:=tendstoL1 (hy.sub (idxLim C h hv))
 rw[ContinuousLinearEquiv.apply_symm_apply,sub_self,l1Zero] at hs
 let⟨n,hn,hk⟩:=(hh.and ((limOrder.mp hs).2 _ hε)).exists
 exact hn.2.2 hk.le
def hit(i j:B.Car):Vec:=let x:=(Y.offset j-Y.offset i)/(B.slp i-B.slp j)
 (x,B.slp i*x+Y.offset i)
def phys:B.Phys D where
 good:=A.rich.good
 A:=C.map
 X:=Y.X
 offset:=Y.offset
 blowup:=Y.blowup
 inc:=Y.inc
 origin:=Y.origin
 scale:=Y.scale A
 assign i j:=(Y.assignPt C (Y.hit i j)).val
lemma prepAccurate(h:A.Prep q T) (K:ℕ) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in U,(Y.phys C).Accurate (q n) (T n) K ε:=by
 filter_upwards[Y.sclPos h,Y.compare C h K hε] with n hs he
 exact⟨hs,fun p=>he p _ (Y.nearSelf p),
  fun i j _=>he _ _ (((Y.nearEx C (Y.hit i j)).choose_spec))⟩
lemma globalAccurate(K:ℕ){ε:ℝ}(hε:0<ε):∀ᶠ n in atTop,(Y.phys C).Accurate (0,0) n K ε:=A.global (fun q n=>(Y.phys C).Accurate q n K ε)
  fun _ _ h=>Y.prepAccurate C h K hε
lemma typAccurate(J K:ℕ){ε:ℝ}(hε:0<ε):∀ᶠ t in typ J,(Y.phys C).Accurate t.2.2 t.1 K ε:=A.locCtrs (fun q n=>(Y.phys C).Accurate q n K ε)
  (fun _ _ h=>Y.prepAccurate C h K hε) J
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
include Y in
lemma limMono(x:Vec):0<=dot x (C.map x):=by
 have h:=A.standard
 let⟨Z⟩:=h.smpAt x
 have he:=tendstoDot (Z.tgt.sub h.basLim) ((Y.actLim C h Z.tgt).sub (Y.actLim C h h.basLim))
 rw[sub_zero,map_zero,sub_zero] at he
 apply ge_of_tendsto he
 filter_upwards[h.positive,Y.sclPos h] with n hn hn'
 exact Y.viewMono _ hn hn' _ _
lemma motionSl(l:B.Car):
  ((Y.phys C).tan l).2=B.slp l*((Y.phys C).tan l).1:=by
 let i:=B.rep l
 have h:=A.standard
 have hx:=Y.actLim C h ((show LimF (fun n:ℕ=>B.scl (0,0) n (A.route.pt (B.rep l) n)) U (𝓝 (B.dir D l)) from by
  let i:=B.rep l
  have hh:=(A.route.motionPlus A.rich.good (B.rep l)).mono_left ULe
  rw[B.carRep] at hh
  have hu:=(fixRank B i.1).add (hh.const_smul (mesh L a)⁻¹)
  rw[zero_add] at hu
  apply hu.congr'
  filter_upwards with n
  ext <;> simp only[scl,cellPt,i,Rte.slAt,Rte.atStep,Prod.smul_fst,
   Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smEqMul,Int.cast_natCast]
   <;> ring))
 have hy:=Y.actLim C h (fixRank B i.1)
 have hh:=hx.sub hy
 rw[map_zero,sub_zero] at hh
 apply limUniqEv hh.snd_nhds (hh.fst_nhds.const_mul (B.slp l))
 filter_upwards with n
 have hl:=(A.route.ptLab i n).symm
 have he:=Y.viewInc (0,0) (Y.scale A (0,0) n) (p:=i.1)
  (z:=A.route.pt i n) (i:=i.2) (j:=i.2) hl
 change B.rAt i.1 i.2=_ at hl
 have hp:B.rAt i.1 i.2=l:=B.carRep l
 rw[hp] at he
 exact he
lemma spdPos(l:B.Car):0<(Y.phys C).spd l:=by
 let u:=B.dir D l
 let s:=(Y.phys C).spd l
 have hh:(C.map u).2=B.slp l*s:=Y.motionSl C l
 have hv:=Y.limMono C u
 rw[dot,hh,show(C.map u).1=s from rfl,mul_left_comm _ (B.slp l),←mul_assoc,←add_mul] at hv
 have hp:2<=u.1+B.slp l*u.2:=A.projection l
 apply (nonneg_of_mul_nonneg_right hv (by linarith[hp])).lt_of_ne
 intro he
 have hu:u=0:=by
  apply C.map.injective
  rw[map_zero]
  exact Prod.ext he.symm (by rw[hh,←he,mul_zero];rfl)
 rw[hu] at hp
 norm_num at hp
lemma opBd(F:Vec ≃L[ℝ] Vec):
  ∃C:ℝ,0<C∧∀x,l1 (F x)<=C*l1 x:=by
 let N:=‖F.toContinuousLinearMap‖
 have hn:0<=N:=norm_nonneg _
 refine⟨2*(N+1),by positivity,fun x=>?_⟩
 apply le_trans (l1LeNorm _)
 rw[mul_assoc]
 apply mulLeL _ (by norm_num)
 exact(F.toContinuousLinearMap.le_opNorm x).trans
  (mul_le_mul (leAddNNR zero_le_one) (normLeL1 x) (norm_nonneg _) (by positivity))
lemma spdLo:
  ∃c:ℝ,0<c∧∀l,c<=(Y.phys C).spd l:=by
 obtain⟨M,hM,hm⟩:=opBd C.map.symm
 have hL:=(S.patch 0).LPos
 refine⟨2/((1+L)*(M*(1+L))),by positivity,fun l=>?_⟩
 let u:=B.dir D l
 let s:=(Y.phys C).spd l
 have hs:0<s:=Y.spdPos C l
 have ht:l1 (C.map u)<=(1+L)*s:=by
  have hh:(C.map u).2=B.slp l*s:=Y.motionSl C l
  have hx:(C.map u).1=s:=rfl
  rw[l1,hh,hx,abs_mul,absOfPos hs,add_mul,one_mul]
  exact add_le_add_right (mulLeR (B.slBd _) hs.le) _
 have hu:2<=(1+L)*l1 u:=by
  have hp:2<=dot (1,B.slp l) u:=by
   simpa only[dot,one_mul] using A.projection l
  apply le_trans hp ((le_abs_self _).trans ((dotBd _ _).trans _))
  apply mulLeR _ (l1Nn _)
  rw[l1,abs_one]
  exact add_le_add_right (B.slBd l) _
 have hi:=hm (C.map u)
 rw[ContinuousLinearEquiv.symm_apply_apply] at hi
 rw[div_le_iff₀ (by positivity),mul_comm,mul_assoc,mul_assoc]
 exact hu.trans (mulLeL
  (hi.trans (mulLeL ht hM.le)) (by positivity))
lemma spdUp:
  ∃c:ℝ,0<c∧∀l,B.live D l->(Y.phys C).spd l<=c:=by
 obtain⟨M,hM,hm⟩:=opBd C.map
 have he:=meshPos S
 have hp:=S.threshPos
 refine⟨M*((mesh L a)⁻¹*(1/Pchs.thresh L δ)),by positivity,fun l hl=>?_⟩
 apply le_trans (le_abs_self _) ((l1X (C.map (B.dir D l))).trans ((hm _).trans _))
 apply mulLeL _ hM.le
 rw[dir,l1Scl,absOfPos (inv_pos.mpr he)]
 apply mulLeL _ (inv_pos.mpr he).le
 change |B.wx D l|+|B.wy D l|<=_
 linarith[A.rich.good.liveBd hl]
lemma geom:(Y.phys C).Geom:=⟨Y.orgZero,Y.spdPos C,fun l=>Prod.ext rfl (Y.motionSl C l),
  Y.spdLo C,Y.spdUp C,(fun t ht=>by
   apply Metric.tendsto_nhds.mpr
   intro ε hε
   apply A.global (fun q n=>dist (Y.scale A q (t*n)/Y.scale A q n) (t:ℝ)<ε)
   exact fun q T h=>Metric.tendsto_nhds.mp (Y.sclRatio h t ht) _ hε),fun K _ hε=>Y.globalAccurate C K hε⟩
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
def Fence(Y:B.Draw) (A:Anchor B G) (q:Idx) (T:ℕ):Prop:=
 ∀p:B.Nd,p.val=q->∀(u:Vec) (b:ℝ),l1 u=1->|b|<=1 ->
  ¬ ∀z:B.Nd,0<=dot (Y.actual A q T z-Y.actual A q T p) (b•B.scl q T z-u)
lemma prepFence(h:A.Prep q T):∀ᶠ n in U,Y.Fence A (q n) (T n):=by
 obtain⟨C⟩:=Y.ch A
 by_contra he
 let E:=fun n (v:B.Nd × Vec × ℝ)=>v.1.val=q n∧l1 v.2.1=1∧|v.2.2|<=1 ∧
  ∀z:B.Nd,0<=dot (Y.actual A (q n) (T n) z-Y.actual A (q n) (T n) v.1)
   (v.2.2•B.scl (q n) (T n) z-v.2.1)
 let v:=fun n=>Classical.epsilon (E n)
 let p:=fun n=>(v n).1
 let u:=fun n=>(v n).2.1
 let b:=fun n=>(v n).2.2
 have hh:∀ᶠ n in U,E n (v n):=by
  filter_upwards[Ultrafilter.eventually_not.mpr he] with n hn
  unfold Fence at hn
  push Not at hn
  obtain⟨p,hp,u,b,hu,hb,hv⟩:=hn
  exact Classical.epsilon_spec (p:=E n) ⟨(p,u,b),hp,hu,hb,hv⟩
 have hp:=Y.actLim C h ((by
  apply tendstoOfL1
  intro ε hε
  filter_upwards[h.positive,(hh.mono fun _ hn=>hn.1),(limOrder.mp h.meshSmall).2 _ hε] with n ht hn hk
  rw[sub_zero,scl,←hn,l1Scl,absOfPos (inv_pos.mpr ht),inv_mul_eq_div]
  exact(divLeR (B.cellErr _) ht.le).trans hk.le))
 rw[map_zero] at hp
 have hu:=vecLim (x:=u) (hh.mono fun _ hn=>hn.2.1.le)
 have hb:=limBdd (f:=b) (hh.mono fun _ hn=>hn.2.2.1)
 have hz:lim u=lim b•(0:Vec):=by
  apply uniqueTest C.map.symm
  intro e
  rw[zero_add]
  obtain⟨Z⟩:=h.smpAt (C.map.symm e)
  have he:=(Y.actLim C h Z.tgt).sub hp
  rw[ContinuousLinearEquiv.apply_symm_apply,sub_zero] at he
  apply ge_of_tendsto (tendstoDot he ((hb.smul Z.tgt).sub hu))
  exact hh.mono fun n hn=>hn.2.2.2 (Z.node n)
 have hu':l1 (lim u)=1:=limUniqEv
  (tendstoL1 hu) constLim (hh.mono fun _ hn=>hn.2.1)
 rw[hz,smul_zero,l1Zero] at hu'
 exact zero_ne_one hu'
end Draw
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def evalPt(l:B.Car) (p:B.Nd) (n:ℕ):Vec:=
 (S.patch n).site (B.labSeq l n) (B.raw p n).1
def evalView(s:ℕ->ℝ) (l:B.Car) (p:B.Nd) (n:ℕ):Vec:=
 magnify (B.raw B.center n) (s n) (B.evalPt l p n)
def evalRank(l:B.Car)(p:B.Nd)(n:ℕ):Vec:=(S.patch n).rank (B.evalPt l p n)
lemma evalMono{s:ℕ->ℝ} (hs:∀n,0<s n) (l:B.Car) (p z:B.Nd) (n:ℕ):
  0<=dot (B.rawView s z n-B.evalView s l p n) (B.rank z n-B.evalRank l p n):=by
 rw[raw_scaled,(show B.evalView s l p n=(s n)⁻¹•(B.evalPt l p n-B.raw B.center n) from by ext <;> simp[evalView,magnify,inv_mul_eq_div]),←smul_sub,subSubR,dotLeftScl]
 apply mulNN (inv_pos.mpr (hs n)).le
 rw[show ∀x y,dot x y=dot y x from fun x y=>by simp only[dot,mul_comm]]
 exact le_trans (mulNN (S.patch n).nNn
  (add_nonneg (sqNN _) (sqNN _))) ((S.patch n).strong (B.evalPt l p n) _
  ((S.patch n).horiz _ (B.zMem p n)) ((S.patch n).horiz _ (B.zMem z n)))
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
def rawAt(q:Idx) (n:ℕ):Vec:=lat (mesh L a) (B.base n+q)
lemma rankScl(q:Idx){T:ℕ}(_ht:0<(T:ℝ))(z:B.Nd):
  LimF (fun n=>(mesh L a*(T:ℝ))⁻¹•(B.rank z n-B.rawAt q n)) U
   (𝓝 (B.scl q T z)):=by
 have he:B.scl q T z =
   (mesh L a*T)⁻¹•(B.u z-lat (mesh L a) q):=by
  have hh:lat (mesh L a) q=mesh L a•idxReal q:=rfl
  rw[scl,cellPt,hh,mul_inv,mul_comm,←smul_smul,smul_sub (mesh L a)⁻¹,
   inv_smul_smul₀ (meshPos S).ne']
 rw[he]
 have hx:=((B.rankLim z).sub_const (lat (mesh L a) q)).const_smul
  (mesh L a*T)⁻¹
 simpa only[locRank,rawAt,latAdd,sub_sub] using hx
namespace Draw
variable{B}{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {Y:B.Draw}{T:ℕ}{p:B.Nd}
section
variable(hf:Y.Fence A p T)(ht:0<(T:ℝ))(hs:0<Y.scale A p T)
include hf ht hs
lemma Fence.visible
  {l:B.Car} (h:(Y.X p).2=B.slp l*(Y.X p).1+Y.offset l):
  ∀ᶠ n in U,(S.patch n).near (mesh L a) (mesh L a*T) (B.labSeq l n) (B.base n+p):=by
 obtain⟨s,hpos,hlim,hX⟩:=Y.source
 let t:=mesh L a*(T:ℝ)
 let d:=fun n=>B.evalRank l p n-B.rawAt p n
 let c:=fun n=>(l1 (d n))⁻¹
 let b:=fun n=>c n*t
 let u:=fun n=>c n•d n
 have hp:0<t:=mul_pos (meshPos S) ht
 by_contra he
 have hd:∀ᶠ n in U,t<l1 (d n):=by
  filter_upwards[Ultrafilter.eventually_not.mpr he] with n hn
  exact lt_of_not_ge fun hk=>hn ⟨_,(S.patch n).horiz _ (B.zMem p n),hk⟩
 have hc:∀ᶠ n in U,0<c n:=hd.mono fun _ hn=>inv_pos.mpr (hp.trans hn)
 have heq:∀ᶠ n in U,l1 (u n)=1:=by
  filter_upwards[hc,hd] with n hn hk
  unfold u
  rw[l1Scl,absOfPos hn]
  exact inv_mul_cancel₀ (hp.trans hk).ne'
 have hb:∀ᶠ n in U,|b n|<=1:=by
  filter_upwards[hd,hc] with n hn hk
  unfold b
  rw[absOfPos (mul_pos hk hp)]
  unfold c
  rw[inv_mul_eq_div,div_le_one (hp.trans hn)]
  exact hn.le
 have hu:=vecLim (heq.mono fun _ hn=>hn.le)
 have hv:=limBdd hb
 apply hf p rfl (lim u) (lim b)
  (limUniqEv (tendstoL1 hu) constLim heq)
  (le_of_tendsto hv.abs hb)
 intro z
 have hw:=(hX z).sub ((by
  let z:=(B.rep l).1
  let m:=fun n=>(S.patch n).slp (B.labSeq l n) (B.raw z n).1
  have hm:LimF m U (𝓝 (B.slp l)):=by
   have hh:=B.labSl (B.rep l).1 (B.rep l).2
   have he:B.rAt (B.rep l).1 (B.rep l).2=l:=B.carRep l
   rw[he] at hh
   exact hh
  let dx:=fun n=>((B.raw p n).1-(B.raw z n).1)/s n
  let dy:=fun n=>((B.evalPt l p n).2-(B.raw z n).2)/s n
  have hx:LimF dx U (𝓝 ((Y.X p).1-(Y.X z).1)):=by
   simpa only[rawView,magnify,←sub_div,subSubR] using
    (hX p).fst_nhds.sub (hX z).fst_nhds
  have hb:=(hlim.const_mul L).mul (hx.pow 2)
  rw[mul_zero,zero_mul] at hb
  have hy:LimF dy U (𝓝 (B.slp l*((Y.X p).1-(Y.X z).1))):=by
   apply Anchor.closeReal (hm.mul hx) hb
   filter_upwards[B.finInc (B.incRep l)] with n hn
   have hh:=(S.patch n).taylor _ (B.labMem l n)
    (B.raw z n).1 (B.raw p n).1 ((S.patch n).horiz _ (B.zMem z n))
    ((S.patch n).horiz _ (B.zMem p n))
   change(S.patch n).graph (B.labSeq l n) (B.raw z n).1=(B.raw z n).2 at hn
   rw[hn] at hh
   dsimp only[dy,dx,m,evalPt,GPatch.site]
   rw[←mul_div_assoc,←sub_div,abs_div,absOfPos (hpos n)]
   exact(divLeR hh (hpos n).le).trans (le_of_eq (by
    have hh:=hpos n
    field_simp))
  have hv:=hy.add (hX z).snd_nhds
  have he:B.slp l*((Y.X p).1-(Y.X z).1)+(Y.X z).2=(Y.X p).2:=by
   rw[h,offset]
   unfold z
   ring
  rw[he] at hv
  have hk:LimF (fun n=>(B.evalView s l p n).2) U (𝓝 (Y.X p).2):=by
   simpa only[dy,rawView,magnify,←add_div,sub_add_sub_cancel,evalView] using hv
  exact(hX p).fst_nhds.prodMk_nhds hk))
 have hx:=hw.const_smul (Y.scale A p T)⁻¹
 have hr:=(hv.smul (B.rankScl p ht z)).sub hu
 have hl:=tendstoDot hx hr
 have hy:Y.actual A p T z-Y.actual A p T p =
   (Y.scale A p T)⁻¹•(Y.X z-Y.X p):=by
  rw[actual,actual,view,view,←smul_sub,subSubR]
 rw[hy]
 apply ge_of_tendsto hl
 filter_upwards[hc] with n hn
 change 0<=dot ((Y.scale A p T)⁻¹•(B.rawView s z n-B.evalView s l p n))
  ((c n*t)•t⁻¹•(B.rank z n-B.rawAt p n) -
   c n•(B.evalRank l p n-B.rawAt p n))
 rw[smul_smul,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,←smul_sub,
  subSubR,dotLeftScl,dotRightScl]
 exact mulNN (inv_pos.mpr hs).le (mulNN hn.le (B.evalMono hpos l p z n))
lemma Fence.count
  (I:Fset B.Car)
  (h:∀l∈I,(Y.X p).2=B.slp l*(Y.X p).1+Y.offset l):
  ∀ᶠ n in U,I.card<=(S.patch n).visible (mesh L a) (mesh L a*T)
   ((S.patch n).siteIdx (B.z p n)):=by
 filter_upwards[(show ∀ᶠ n in U,∀l∈(I:Set B.Car),∀k∈(I:Set B.Car),B.labSeq l n=B.labSeq k n->l=k by
  have he (l k:B.Car):∀ᶠ n in U,B.labSeq l n=B.labSeq k n->l=k:=by
   by_cases hh:l=k
   ·exact .of_forall fun _ _=>hh
   ·exact(B.labDistinct hh).mono fun _ hn he=>(hn he).elim
  filter_upwards[(eventually_all_finite I.finite_toSet).mpr fun l _ =>
   (eventually_all_finite I.finite_toSet).mpr fun k _=>he l k] with n hn
  exact fun l hl k hk=>hn l hl k hk),((eventually_all_finite I.finite_toSet).mpr fun l hl=>hf.visible ht hs (h l hl)),B.record p] with n hn hk hp
 rw[←hp]
 exact card_le_card_of_injOn _ (fun l hl=>memFilt.mpr ⟨B.labMem l n,hk l hl⟩) hn
end
end Draw
end
end Rtd
end RC.FR
end

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
open Arrays
section
abbrev Pt:=R2
def segment(n:ℕ):=Icc (-(n:ℤ)) n
lemma segmentCard(n:ℕ):(segment n).card=2*n+1:=by
 rw[segment,Int.card_Icc]
 omega
lemma segmentSum(n:ℕ)(f:ℤ->ℝ):
  ∑ i∈segment n,f i=∑ j∈range (2*n+1),f (j-(n:ℤ)):=by
 symm
 refine sum_bij (fun j _=>j-n) ?_ ?_ ?_ (fun _ _=>rfl)
 ·intro j hj
  rw[segment,mem_Icc]
  rw[mem_range] at hj
  omega
 ·intro j _ k _ he
  omega
 ·intro i hi
  rw[segment,mem_Icc] at hi
  exact⟨(i+n).toNat,mem_range.mpr (by omega),by omega⟩
lemma ivEq{f:ℝ->ℝ}{a b K:ℝ}(hK:0<=K)(ha:a<=-K)(hb:K<=b)
  (hs:∀x,K<=|x|->f x=0):
  (∫ x in a..b,f x)=∫ x,f x:=by
 rw[intervalIntegral.integral_of_le (by linarith)]
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro x hx
 apply hs
 by_contra! h
 obtain⟨_,_⟩:=abs_lt.mp h
 exact hx (Set.mem_Ioc.mpr ⟨by linarith,by linarith⟩)
lemma integralDifference{f g:ℝ->ℝ} {K ε:ℝ} (hK:0 <= K)
  (hf:Cts f) (hg:Cts g)
  (hs:∀x,K <= |x| ->f x=0) (ht:∀x,K <= |x| ->g x=0)
  (he:∀x,|f x - g x| <= ε):
  |(∫ x,f x)-(∫ x,g x)| <= ε*(2*K):=by
 rw[←ivEq hK le_rfl le_rfl hs,←ivEq hK le_rfl le_rfl ht,
  ←intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
  ←Real.norm_eq_abs]
 simpa[sub_neg_eq_add,←two_mul,absOfNN (by positivity:0<=2*K)] using
  (intervalIntegral.norm_integral_le_of_norm_le_const (a:=-K) (b:=K)
   (f:=fun x => f x - g x) (C:=ε) (fun x _ => by rw[Real.norm_eq_abs];exact he x))
lemma quadrature(K R:ℕ) (hR:0<R) (f:ℝ->ℝ) (hf:Cts f)
  (hs:∀x,(K:ℝ)<=|x|->f x=0)
  {ε:ℝ} (hε:0<=ε) (he:∀x y,|x-y|<=(R:ℝ)⁻¹->|f x-f y|<=ε):
  |(∑ j∈segment (K*R),f (j/(R:ℝ)))/R-∫ x,f x|<=(2*K+1:ℝ)*ε:=by
 let a:=fun j:ℕ=>((j:ℝ)-↑(K*R:ℕ))/R
 let n:=2*(K*R)+1
 have ha:a 0<=-(K:ℝ):=by simp[a,neg_div,hR.ne']
 have hb:(K:ℝ)<=a n:=by
  unfold a n
  rw[le_div_iff₀ (by positivity:0<(R:ℝ))]
  push_cast
  linarith[show(0:ℝ)<=K*R by positivity]
 have hi:=intervalIntegral.sum_integral_adjacent_intervals (f:=f) (μ:=volume)
  (a:=a) (n:=n) (fun k _=>hf.intervalIntegrable _ _)
 rw[ivEq (Nat.cast_nonneg K) ha hb hs] at hi
 rw[segmentSum,←hi,sum_div]
 simp only[Int.cast_sub,Int.cast_natCast]
 change |(∑ j∈range n,f (a j)/R)-_|<=_
 rw[←sum_sub_distrib]
 apply(abs_sum_le_sum_abs _ _).trans
 apply le_trans (b:=∑ _j∈range n,ε*(R:ℝ)⁻¹)
 ·refine sumLe fun j _=>?_
  have hj:a (j+1)-a j=(R:ℝ)⁻¹:=by unfold a;push_cast;ring
  have hab:=sub_nonneg.mp (hj.symm ▸ inv_nonneg.mpr (Nat.cast_nonneg _))
  have hc:f (a j)/R=∫ _x in a j..a (j+1),f (a j):=by
   rw[intervalIntegral.integral_const,hj,smEqMul,div_eq_mul_inv,mul_comm]
  rw[hc,←intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
   ←Real.norm_eq_abs]
  have hb':|a (j+1)-a j|=(R:ℝ)⁻¹:=by rw[absOfNN (sub_nonneg.mpr hab),hj]
  conv_rhs=>rw[←hb']
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw[Set.uIoc_of_le hab] at hx
  rw[Real.norm_eq_abs]
  apply he
  rw[abs_of_nonpos (sub_nonpos.mpr hx.1.le),←hj]
  linarith[hx.2]
 ·rw[sum_const,card_range,nsmul_eq_mul,mul_comm ε,←mul_assoc]
  apply mulLeR _ hε
  rw[←div_eq_mul_inv,div_le_iff₀ (by positivity:0<(R:ℝ))]
  unfold n
  push_cast
  linarith[show(1:ℝ)<=R by exact_mod_cast hR]
end
section
def Off{E:Type*}[Norm E](f:E->ℝ)(K:ℝ):Prop:=∀x,K<=‖x‖->f x=0
lemma Off.compact{E:Type*}[NormedAddCommGroup E][ProperSpace E]
  {f:E->ℝ}{K:ℝ}(h:Off f K):HasCompactSupport f:=by
 apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) K)
 intro x hx
 rw[Metric.mem_closedBall,dist_zero_right]
 exact le_of_not_gt fun h'=>hx (h x h'.le)
lemma Off.bd{E:Type*}[NormedAddCommGroup E][ProperSpace E]
  {f:E->ℝ}{K:ℝ}(h:Off f K)(hf:Cts f):
  ∃B:ℝ,0<B∧∀x,|f x|<=B:=by
 obtain⟨B,hB⟩:=(isCompact_closedBall (0:E) K).exists_bound_of_continuousOn hf.continuousOn
 refine⟨max 1 B,lt_of_lt_of_le zero_lt_one (leMaxL _ _),fun x=>?_⟩
 rcases le_total ‖x‖ K with hx|hx
 ·rw[←Real.norm_eq_abs]
  exact(hB x (by rwa[Metric.mem_closedBall,dist_zero_right])).trans (leMaxR _ _)
 rw[h x hx,abs_zero]
 exact zero_le_one.trans (leMaxL _ _)
lemma invNat:LimF (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp natLim
lemma Off.small{E:Type*}[NormedAddCommGroup E][ProperSpace E]
  {f:E->ℝ}{K ε:ℝ}(h:Off f K)(hf:Cts f)(he:0<ε):
  ∀ᶠ n:ℕ in atTop,∀x y,dist x y<=(n:ℝ)⁻¹->|f x-f y|<=ε:=by
 obtain⟨η,hη,hη'⟩:=Metric.uniformContinuous_iff.mp
  (h.compact.uniformContinuous_of_continuous hf) ε he
 filter_upwards[invNat.eventually (gt_mem_nhds hη)] with n hn
 intro x y hxy
 rw[←Real.dist_eq]
 exact(hη' (hxy.trans_lt hn)).le
lemma Off.slice{f:Pt->ℝ}{K:ℝ}(h:Off f K)(x y:ℝ)(hy:K<=|y|):
  f (x,y)=0:=by
 apply h
 rw[Prod.norm_def]
 exact le_max_of_le_right (Real.norm_eq_abs y ▸ hy)
lemma sumErr{α:Type*}(S:Fset α)(f g:α->ℝ)(M:ℝ)
  (h:∀i∈S,|f i-g i|<=M):
  |(∑ i∈S,f i)-∑ i∈S,g i|<=(S.card:ℝ)*M:=by
 rw[←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
 exact(abs_sum_le_sum_abs _ _).trans (sumLe h)
lemma sqBd(K R:ℕ) (hR:0<R) (f:Pt->ℝ) (hf:Cts f)
  (hs:Off f K) {ε:ℝ} (hε:0<=ε)
  (he:∀x y,dist x y<=(R:ℝ)⁻¹->|f x-f y|<=ε):
  |(∑ i∈box 0 (K*R),f ((R:ℝ)⁻¹•idxReal i))/(R:ℝ)^2-∫ x,f x| <=
   (2*K+1:ℝ)^2*ε+(2*K+1:ℝ)*(ε*(2*K)):=by
 let g (x:ℝ):=∫ y,f (x,y)
 have hc (x:ℝ):Cts (fun y=>f (x,y)):=hf.comp (continuous_const.prodMk continuous_id)
 have hm {x z b:ℝ} (hb:∀y,|f (x,y)-f (z,y)|<=b):
   |g x-g z|<=b*(2*K):=
  integralDifference (Nat.cast_nonneg K) (hc x) (hc z) (hs.slice x) (hs.slice z) hb
 have hg:Cts g:=by
  refine continuous_iff_continuousAt.mpr fun x=>Metric.continuousAt_iff.mpr fun η hη=>?_
  let b:=η/(2*K+1)
  have hb:0<b:=by unfold b;positivity
  obtain⟨δ,hδ,hd⟩:=Metric.uniformContinuous_iff.mp
   (hs.compact.uniformContinuous_of_continuous hf) b hb
  refine⟨δ,hδ,fun z hz=>?_⟩
  rw[Real.dist_eq]
  apply lt_of_le_of_lt (hm (b:=b) ?_)
  ·have h:b*(2*K+1)=η:=div_mul_cancel₀ _ (by positivity)
   linarith
  intro y
  rw[←Real.dist_eq]
  exact(hd (by simpa only[Prod.dist_eq,dist_self,max_lt_iff] using And.intro hz hδ)).le
 have hg' (x:ℝ) (hx:(K:ℝ)<=|x|):g x=0:=by
  have hh (y:ℝ):f (x,y)=0:=hs _ (by
   rw[Prod.norm_def];exact le_max_of_le_left (Real.norm_eq_abs x ▸ hx))
  simp[g,hh]
 have hg'' (x z:ℝ) (hx:|x-z|<=(R:ℝ)⁻¹):|g x-g z|<=ε*(2*K):=by
  apply hm
  intro y
  exact he _ _ (by rw[Prod.dist_eq,max_le_iff,dist_self,Real.dist_eq];exact⟨hx,by positivity⟩)
 have ht:=quadrature K R hR g hg hg' (by positivity) hg''
 have hu:(∫ x,f x)=∫ x,g x:=
  integral_prod f (hf.integrable_of_hasCompactSupport hs.compact)
 rw[hu]
 apply le_trans (abs_sub_le _ _ _)
 refine add_le_add ?_ ht
 let S:=segment (K*R)
 have hbox:box 0 (K*R)=S ×ˢ S:=by simp[S,box,segment]
 rw[hbox,sum_product,sq (R:ℝ),←div_div,←sub_div,abs_div,absOfPos (by positivity:0<(R:ℝ))]
 rw[sum_div]
 refine(divLeR (sumErr S _ _ ((2*K+1:ℝ)*ε) ?_) (Nat.cast_nonneg _)).trans ?_
 ·intro j _
  have hj:=quadrature K R hR _ (hc (j/(R:ℝ))) (hs.slice _) hε
   (fun x y h=>he _ _ (by rw[Prod.dist_eq,max_le_iff,dist_self,Real.dist_eq];exact⟨by positivity,h⟩))
  simpa only[g,idxReal,Prod.smul_mk,smEqMul,div_eq_inv_mul,S] using hj
 ·rw[div_le_iff₀ (by positivity:0<(R:ℝ))]
  have h:(S.card:ℝ)<=(2*K+1:ℝ)*R:=by
   unfold S
   rw[segmentCard]
   push_cast
   linarith[show(1:ℝ)<=R by exact_mod_cast hR]
  exact(mulLeR h (by positivity:0<=(2*K+1:ℝ)*ε)).trans_eq (by ring)
variable{ι:Type*}{F:Filter ι}{f g:ι->ℝ}{a:ℝ}
lemma closeLim(hg:LimF g F (𝓝 a)) (C:ℝ)
  (h:∀ε:ℝ,0<ε->∀ᶠ i in F,|f i-g i|<=C*ε):
  LimF f F (𝓝 a):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 let t:=(ε/2)/(|C|+1)
 have ht:0<t:=by unfold t;positivity
 filter_upwards[h t ht,Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi hi'
 rw[Real.dist_eq]
 rw[Real.dist_eq] at hi'
 have he:(|C|+1)*t=ε/2:=mul_div_cancel₀ _ (by positivity)
 have hm:=mulLeR (le_abs_self C) ht.le
 linarith only[abs_sub_le (f i) (g i) a,hi,hi',he,hm,ht]
lemma toLim(C:ℝ)
  (h:∀ε:ℝ,0<ε->∀ᶠ i in F,|f i-a|<=C*ε):LimF f F (𝓝 a):=closeLim constLim C h
lemma toZero(C:ℝ)
  (h:∀ε:ℝ,0<ε->∀ᶠ i in F,|f i|<=C*ε):
  LimF f F (𝓝 0):=by
 apply toLim C
 simpa using h
lemma sqLim(K:ℕ){φ:Pt->ℝ}(hf:Cts φ)(hs:Off φ K):
  LimF (fun R:ℕ=>(∑ i∈box 0 (K*R),φ ((R:ℝ)⁻¹•idxReal i))/(R:ℝ)^2)
   atTop (𝓝 (∫ x,φ x)):=by
 refine toLim ((2*K+1:ℝ)^2+(2*K+1:ℝ)*(2*K)) fun ε hε=>?_
 filter_upwards[evGt 0,hs.small hf hε] with n hn he
 exact(sqBd K n hn φ hf hs hε.le he).trans_eq (by ring)
end
section
def cap(K:ℕ):=(2*K+1:ℝ)^2
lemma capPos(K:ℕ):0<cap K:=by unfold cap;positivity
lemma boxCardLe(K:ℕ){R:ℕ}(hR:0<R)(q:Idx):
  ((box q (K*R)).card:ℝ)<=cap K*(R:ℝ)^2:=by
 rw[cardBox,cap,←mul_pow]
 push_cast
 apply pow_le_pow_left₀ (by positivity)
 linarith[show(1:ℝ)<=R by exact_mod_cast hR]
lemma sgnSum(n:ℕ)(u v:Bool)(f:Idx->ℝ):
  ∑ p∈crn n n,f (sgn u p.1.toNat,sgn v p.2.toNat) =
  rectangle f u v n n*n*n:=by
 rw[crnSum]
 by_cases hn:n=0
 ·simp[hn]
 simp[rectangle,Int.toNat_natCast,expect_eq_sum_div_card,card_range,←sum_div]
 field_simp
def quad(n:ℕ)(z:Bool×Bool):=(crn n n).image (fun p=>(sgn z.1 p.1.toNat,sgn z.2 p.2.toNat))
lemma sgnCover(n:ℕ):box 0 n⊆univ.biUnion (quad (n+1)):=by
 intro p hp
 have aux (i:ℤ)(hi:0-(n:ℤ)<=i∧i<=0+(n:ℤ)):
   ∃s:Bool,0<=(i.natAbs:ℤ)∧(i.natAbs:ℤ)<↑(n+1:ℕ)∧sgn s i.natAbs=i:=by
  by_cases h:0<=i
  ·exact⟨true,by omega,by omega,by simp only[sgn,if_true];omega⟩
  exact⟨false,by omega,by omega,by simp only[sgn,Bool.false_eq_true,if_false];omega⟩
 rw[memBox] at hp
 let⟨u,hx,hx',hi⟩:=aux p.1 hp.1
 let⟨v,hy,hy',hj⟩:=aux p.2 hp.2
 exact mem_biUnion.mpr ⟨(u,v),mem_univ _,inImg.mpr
  ⟨((p.1.natAbs:ℤ),(p.2.natAbs:ℤ)),memCrn.mpr ⟨⟨hx,hx'⟩,hy,hy'⟩,by simp only[Int.toNat_natCast];exact Prod.ext hi hj⟩⟩
lemma quadSum(n:ℕ)(z:Bool×Bool)(f:Idx->ℝ):
  ∑ p∈quad n z,f p=rectangle f z.1 z.2 n n*n*n:=by
 rw[quad,sum_image]
 ·exact sgnSum _ _ _ _
 intro p hp q hq he
 simp only[mem_coe,memCrn] at hp hq
 obtain⟨h₁,h₂⟩:=Prod.mk.inj he
 apply Prod.ext
 ·cases h:z.1 <;> simp[h,sgn] at h₁ <;> omega
 ·cases h:z.2 <;> simp[h,sgn] at h₂ <;> omega
lemma sumCover{α β:Type*} [DecidableEq α] (S:Fset α) (T:Fset β) (g:β->Fset α)
  (f:α->ℝ) (hf:∀i,0<=f i) (hs:S⊆T.biUnion g):
  ∑ i∈S,f i<=∑ j∈T,∑ i∈g j,f i:=by
 apply le_trans (b:=∑ i∈S,∑ j∈T,if i∈g j then f i else 0)
 ·apply sumLe
  intro i hi
  obtain⟨j,hj,hij⟩:=mem_biUnion.mp (hs hi)
  refine le_trans (b:=if i∈g j then f i else 0) (by rw[if_pos hij]) ?_
  exact single_le_sum (f:=fun j=>if i∈g j then f i else 0)
   (fun j _=>by split <;> simp[hf i]) hj
 rw[sum_comm]
 apply sumLe
 intro j _
 rw[←sum_filter]
 exact sum_le_sum_of_subset_of_nonneg (fun _ hi=>(memFilt.mp hi).2) (fun i _ _=>hf i)
lemma rectUp{f:Idx->ℝ} (hf:∀p,0<=f p)
  {c ε:ℝ} (hm:RectMean f c) (hc:|c|<=ε) (he:0<ε) (K:ℕ):
  ∀ᶠ R:ℕ in atTop,∑ p∈box 0 (K*R),f p <=
   (8*(K+1:ℝ)^2)*ε*(R:ℝ)^2:=by
 have h (z:Bool × Bool):
   ∀ᶠ R:ℕ in atTop,∑ p∈quad ((K+1)*R) z,f p <=
    2*ε*((K+1:ℝ)*R)^2:=by
  obtain⟨m,hm'⟩:=hm z.1 z.2 ε he
  filter_upwards[evGe m] with R hr
  have hr':m<=(K+1)*R:=by rw[add_mul,one_mul];omega
  have ht:=(abs_lt.mp (hm' _ hr' _ hr')).2
  rw[quadSum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc,←sq]
  exact mulLeR (by linarith[(abs_le.mp hc).2]) (sqNN _)
 filter_upwards[eventually_all.mpr h,evGt 0] with R hR hr
 have hb:(K*R+1)<=(K+1)*R:=by rw[add_mul,one_mul];omega
 have hs:box 0 (K*R)⊆univ.biUnion (quad ((K+1)*R)):=by
  intro p hp
  obtain⟨z,hz,hp⟩:=mem_biUnion.mp (sgnCover _ hp)
  obtain⟨q,hq,rfl⟩:=inImg.mp hp
  rw[memCrn] at hq
  exact mem_biUnion.mpr ⟨z,hz,inImg.mpr ⟨q,memCrn.mpr (by omega),rfl⟩⟩
 apply(sumCover _ _ _ _ hf hs).trans
 apply(sumLe (fun z _=>hR z)).trans
 simp only[sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
 push_cast
 exact le_of_eq (by ring)
end
end RC.FR.Sweep
end

section
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
open Arrays
namespace Pchs
open Rtd
variable{L a δ:ℝ}(S:Pchs L a δ)
def visibleAt(T n:ℕ) (p:S.Sites n):ℕ:=
 (S.patch n).visible (mesh L a) (mesh L a*T) ((S.patch n).siteIdx p)
def traceCost(L a δ:ℝ) (T:ℕ):=
 (GPatch.cntBd L (mesh L a) (mesh L a*T):ℝ)/δ
include S in
lemma traceCostNn(T:ℕ):0<=traceCost L a δ T:=div_nonneg (Nat.cast_nonneg _) S.positive.le
lemma visibleBd(T n:ℕ):
  (𝔼 p:S.Sites n,(S.visibleAt T n p:ℝ))<=traceCost L a δ T:=by
 let f:=fun p:S.Sites n=>(S.patch n).siteIdx p
 have hf:Inj f:=fun p q he =>
  Subtype.ext ((S.patch n).siteIdxInj p.2 q.2 he)
 have he:=(S.patch n).sumVisible (meshPos S) (mesh L a*T) (univ.image f)
 rw[sum_image hf.injOn] at he
 change ∑ p,S.visibleAt T n p<=_ at he
 have hn:=S.positive
 rw[Fintype.expect_eq_sum_div_card,traceCost,div_le_div_iff₀ (by positivity) hn,←Nat.cast_sum]
 apply le_trans (mulLeR (Nat.cast_le (α:=ℝ) |>.mpr he) hn.le)
 rw[Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ δ]
 apply mulLeL _ (Nat.cast_nonneg _)
 simpa only[Sites,Fintype.card_coe,GPatch.n] using S.dns n
def traceSites(T j:ℕ):Mask S.Sites:=fun n p=>((dyad j)^2)⁻¹<(S.visibleAt T n p:ℝ)
def traceCls(T j:ℕ):Mask S.Cls:=S.liftMask (S.traceSites T j)
def traceTail(r:Root S.Cls):Prop:=∀T:ℕ,∀ᶠ j in atTop,∃c:ℝ,|c|<=dyad j ∧
  Homog (fun p=>gate (obs S.pl r (S.traceCls T j) p)) c
lemma typTrace:Typ S.traceTail:=
 Typ.nat fun T=>sparseMeans S.pl (S.traceCls T)
  (S.traceCostNn T) ((fun j=>by
   filter_upwards with n
   rw[traceCls,S.freqLiftMask]
   apply(mul_le_of_le_one_left (freqNn _) (S.fracLe n)).trans
   have hp:=dyadPos j
   apply(freqMarkov (show 0<((dyad j)^2)⁻¹ by positivity)
    (fun p=>Nat.cast_nonneg (α:=ℝ) (S.visibleAt T n p)) (fun _ hx=>hx.le)).trans
   rw[div_inv_eq_mul]
   exact mulLeR (S.visibleBd _ _) (sqNN _)))
lemma traceSmall{r:Root S.Cls}(hr:S.traceTail r)(K T:ℕ){ε:ℝ}(hε:0<ε):
  ∃j:ℕ,∀ᶠ R in U,
   (((box 0 (K*R)).filter (obs S.pl r (S.traceCls T j))).card:ℝ)
   <=ε*(R:ℝ)^2:=by
 have hh:=dyadZero.const_mul (8*((K:ℝ)+1)^2)
 rw[mul_zero] at hh
 obtain⟨j,⟨c,hc,hm⟩,hj⟩:=((hr T).and ((limOrder.mp hh).2 _ hε)).exists
 refine⟨j,?_⟩
 filter_upwards[(Sweep.rectUp (fun _=>gateNn _) hm.1 hc (dyadPos j) K).filter_mono ULe]
  with R hn
 rw[gateSum] at hn
 exact hn.trans (mulLeR hj.le (sqNN _))
end Pchs
end RC.FR
end

section
open Filter Topology Finset
open scoped Classical
namespace RC.FR.Rtd.Phys
open Arrays
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}{D:S.Data}
def SparseCoincidences(P:B.Phys D):Prop:=∀K:ℕ,∀ε:ℝ,0<ε->∃M:ℕ,∀ᶠ R:ℕ in U,
  ∃E:Fset B.Nd,(E.card:ℝ)<=ε*(R:ℝ)^2 ∧
   ∀p:B.Nd,p.val∈box 0 (K*R)->p∉E->∀r:F3,∀I:Fset B.Car,
    (I.filter fun l=>B.slp l=B.slp (B.rAt p r) ∧
     P.offset l=P.offset (B.rAt p r)).card<=M
end RC.FR.Rtd.Phys
end

end
