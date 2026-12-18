import Conjectures.Goldbach.AlreadRationalRadical.ModularFiltrationPairings
import Conjectures.Goldbach.AlreadRationalRadical.ArithmeticMatrixBounds
import Conjectures.Goldbach.AlreadRationalRadical.ConvexHullApproximation
import Conjectures.Goldbach.AlreadRationalRadical.ReductionAndEntropy

/-! 研究标架变换下的张量取值，证明非零张量在指定构造中仍保持非零。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M96256 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D:NodePosSigma B} (t:SignVal D Z W) (T:FamA B Z W V X) (T₀:FamA B Z₀ W₀ V X₀)
/-- 由mvDvdDiagonal构造smMem2 -/
def smMem2:(∀ p,setoidMem (fun v => X v × X₀ v) (fun _:Q D => smAux Z₀ W₀ t) p) → ℚ :=
  mvDvdDiagonal (wt t T T₀ fun _ => univ) (sm167 t (fun _ => True) (Elim4 univ) fun q z => z (mulEqZero D q))
/-- 由h和h构造zMod8 -/
def zMod8:(((∀ v,X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v,X v) × ContDifferentiable t) × (Z₀ → ContDifferentiable t) ≃
    PostCarrier2 Z₀ W₀ X X₀ t × ContDifferentiable t where
  toFun h:= (((fun v => (h.1.2.1 v,h.1.1.1 v),h.1.1.2),h.2),h.1.2.2)
  invFun h:= (((fun v => (h.1.1.1 v).2,h.1.1.2),fun v => (h.1.1.1 v).1,h.2),h.1.2)
  left_inv _:= rfl
  right_inv _:= rfl
/-- 构造RatTens所需见证 -/
theorem arActGt :
    RatTens (tensKron (tensKron (mvPIffEval2 T₀ fun _ => True) (arActA t T)) (intA (X:= fun (_:Z₀) _ => PriorityLeEqTrueClass t × PostCarrier t) fun _ => evalE2 t V ∅))
      (tensKron (evalE2 t V ∅) (smMem2 t T T₀)):= by
  simp only [mvPIffEval2,arActA,evalE2,smMem2,intEqProd,mul84]
  refine mulSumComm ((zMod8 t).trans (toFunInvFun5 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt,toFunInvFun5,finsuppCongr,zMod8]
  rintro (v | q)
  · refine Loc.loc11 (fun x => (Classical.arbitrary _,x.1.2,x.1.1)) fun h _ x => ?_
    simp [inlInr59,inrId,elimElim,sm167,toFunInvFun5,zMod8,smEqMul,mul_comm]
  refine Loc.loc11 (fun x:((Z₀ × W₀) × PriorityLeEqTrueClass t × PostCarrier t) × (Z₀ → PriorityLeEqTrueClass t × PostCarrier t) => (x.2 x.1.1.1,x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1,x.1.2.2)) fun h _ x => ?_
  simp only [inlInr59,inrId,elimElim,sm167,gen,cardLeN,Sum.elim_inr,Equiv.trans_apply,toFunInvFun5,zMod8,
    Equiv.coe_fn_mk,locEqElim,Option.elim_some,iteEqRightEq t (notElim q),prodId,forall_true_left]
  by_cases e:x.1.1.1 = h.1.1.2.1 (mulEqZero D q)
  · have hk:= locEqUpdate t (fun b => some (h.1.1.2.1 b)) (h.1.2.2,h.2) q rfl
    have hallAux:adjTop (∀ ι,(x.2 ι).1 = loc2 t q (h.2 ι)) =
        adjTop ((x.2 x.1.1.1).1 = loc2 t q (h.2 x.1.1.1)) *
          adjTop (∀ ι,ι ≠ x.1.1.1 → (x.2 ι).1 = loc2 t q (h.2 ι)):= by
      rw [← smEqMul]
      refine propextExactsEq ⟨fun k => ⟨k _,fun ι _ => k ι⟩,fun k ι => ?_⟩
      by_cases hι:ι = x.1.1.1
      exacts [hι ▸ k.1,k.2 ι hι]
    simp only [congrFun hk, ← e,Function.update_self,hallAux]
    rw [updateA5 t (fun ι => (x.2 ι).1) fun ι => loc2 t q (h.2 ι)]
    ring
  · simp [valEqZero9 e]
/-- 逐分支定义setoidSm -/
def setoidSm {Y:V → Type} (ι:Z₀): ∀ p:V ⊕ Q D,setoidMem Y (fun _:Q D => smAux Z₀ W₀ t) p → Z₀
  | .inl _,_ => ι
  | .inr _,x => x.1.1
/-- 逐点，将smMem2化为积 -/
theorem smUniv (z₀:B → Z₀):smMem2 t T T₀ = mvDvdDiagonal (wt t T T₀ fun _ => univ) fun p h x =>
    sm167 t (ValConj univ) (Elim4 univ) (fun q z => z (mulEqZero D q)) p h x *
      adjTop (∀ b,p ∈ inr4 V (fun q => mulEqZero D q = b) → setoidSm t (z₀ b) p x = h.1.2.1 b):= by
  rw [smMem2]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [sm167]
  · by_cases e:x.1.1 = h.1.2.1 (mulEqZero D q) <;> simp [sm167,gen,setoidSm,e]
omit [Fintype B] [DecidableEq B] in
/-- 构造ValConj所需见证 -/
theorem univInl2 {a:D.A} (ha:D.NodeH a):ValConj univ (.inl a:Q D) :=
  ha.imp (fun h => let ⟨i,hi⟩:= Option.ne_none_iff_exists'.1 h; ⟨i,mem_univ i,hi⟩) fun h => ⟨rfl,h⟩
variable {ε γ₀:ℝ} (hD:D.ValH ε γ₀) (F:Flat) (y:V → EuPl)
include hD
omit [Fintype B] [DecidableEq V] in
/-- 构造inr40的见证 -/
theorem inr40 (b:B):(inr4 V fun q:Q D => ValConj univ q ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a,ha,h⟩:= (hD.sa35 b).1
  ⟨.inr (.inl a),inrIff.2 ⟨univInl2 h,ha⟩⟩
/-- 用ε控制差 -/
theorem xBd2 (b:B):sinA (xE24 D '' {q | mulEqZero D q = b})-sinA (xE24 D '' {q | ValConj univ q ∧ mulEqZero D q = b}) ≤ ε:= by
  have h:sinA (D.pos '' {a | D.node a = b ∧ D.NodeH a}) ≤ sinA (xE24 D '' {q | ValConj univ q ∧ mulEqZero D q = b}):= by
    refine eqEmptyNonnegLe ?_ (bornologyIsBdd _)
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨.inl a,⟨univInl2 ha.2,ha.1⟩,rfl⟩
  linarith [(hD.sa35 b).2,xBd (r:= fun q => mulEqZero D q = b) hD fun _ h => h]
/-- 验证和满足sm149 -/
theorem smNePoly2 (z₀:B → Z₀) (h0:smMem2 t T T₀ ≠ 0):sm149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labT (smMem2 t T T₀) (D.elimPos2 y)) ≤ F.val (labT (sm149 t T T₀ (fun _ => univ) univ) (D.elimPos2 y)) +
      Fintype.card B*ε*Real.log (Fintype.card Z₀):= by
  have hsub: ∀ b,(inr4 V fun q:Q D => ValConj univ q ∧ mulEqZero D q = b) ⊆ inr4 V fun q => mulEqZero D q = b :=
    fun b => inrInc fun _ h => h.2
  have flagA: ∀ b, ∀ u ∈ inr4 V fun q:Q D => ValConj univ q ∧ mulEqZero D q = b, ∀ (h:PostCarrier2 Z₀ W₀ X X₀ t) x,
      sm167 t (ValConj univ) (Elim4 univ) (fun q z => z (mulEqZero D q)) u h x ≠ 0 → setoidSm t (z₀ b) u x = h.1.2.1 b:= by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotInr v)
    · obtain ⟨hq,rfl⟩:= inrIff.1 hu
      exact equivA (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1:= poly21 F (D.elimPos2 y) (wt t T T₀ fun _ => univ) (fun b => setoidSm t (z₀ b)) (fun b h => h.1.2.1 b)
    (inr40 hD) hsub flagA
  have v2:= mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => xBd2 hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← smUniv t T T₀ z₀, ← sm149] at v1
  simp only [inrEqX] at v1
  rw [card_univ,nsmul_eq_mul] at v2
  exact ⟨valNeZero84 (inr40 hD) hsub flagA (smUniv t T T₀ z₀ ▸ h0),by linarith⟩
/-- 验证和满足sm149 -/
theorem smNePoly (h0:T₀ ≠ 0) (hact:t.recA T ≠ 0):sm149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labT (T₀.inrNode D.node) (Sum.elim y D.pos))+F.val (labT (t.recA T) (D.elimPos2 y)) ≤
      F.val (labT (sm149 t T T₀ (fun _ => univ) univ) (D.elimPos2 y)) +
        Fintype.card B*ε*Real.log (Fintype.card Z₀)+(1-Fintype.card Z₀) * ∑ b,t.sumSmallGt b:= by
  have hc:= (pushInl T₀).lamNeZero (pushNeZero (nodeNeZero T₀ hD.gEqInl h0) _)
  have ha:= (arActAux7 t T).lamNeZero hact
  have he:= evalIdNeZero2 (V:= V) t
  have hp:intA (X:= fun (_:Z₀) _ => PriorityLeEqTrueClass t × PostCarrier t) (fun _ => evalE2 t V ∅) ≠ 0:= intNeZero fun _ => he
  have hres:= arActGt t T T₀
  have hfull:smMem2 t T T₀ ≠ 0:= fun h => hres.lamNeZero (valNeZero9 (valNeZero9 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN,v1⟩:= smNePoly2 t T T₀ hD F y (Function.ne_iff.1 h0).choose hfull
  refine ⟨hN, ?_⟩
  have v2:= F.rkBd hres (D.elimPos2 y)
  rw [F.mul _ _ _ (valNeZero9 hc ha) hp,F.mul _ _ _ hc ha,F.mul _ _ _ he hfull,F.intA _ fun _ => he,
    le_antisymm (polyLeSum t hD F y) (sumLePoly t F y),sum_const,card_univ,nsmul_eq_mul] at v2
  have v3:= F.rkBd (pushInl T₀) (D.elimPos2 y)
  rw [F.push',show D.elimPos2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.rkBd (arActAux7 t T) (D.elimPos2 y)]
end APF.FlatR.IsLeftNodeTh
end
end

/- P.M24249 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v,Fintype (X₀ v)]
/-- 用基数控制和 -/
theorem polyLeLog (F:Flat) [Nonempty V] {D:NodePosSigma B} {ε γ₀ G Φ:ℝ} (hD:D.ValH ε γ₀) (T:FamA B Z W V X)
    (T₀:FamA B Z₀ W₀ V X₀) (h0:T₀ ≠ 0) (y:V → EuPl) (hG:Flat.Vleft (D.elimPos2 y) ≤ G) (t:SignVal D Z W)
    (hact:t.recA T ≠ 0)
    (hΦ:NodePoly F.toTensVal (T.kronMapEqTr T₀) y D.node D.pos Φ fun b => sinA (D.val11 b))
    (hs: ∀ i,G*Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) :
    F.val (labT (T₀.inrNode D.node) (Sum.elim y D.pos))+F.val (labT (t.recA T) (D.elimPos2 y)) ≤
      Φ + ∑ b,t.sumSmallGt b+(∑ b,sinA (D.val11 b))*Real.log (Fintype.card W₀) +
        (1+Fintype.card B)*ε*Real.log (Fintype.card Z₀)+Fintype.card D.C*(G*Real.log 2):= by
  classical
  have steps: ∀ (H:Finset D.C) (s:B → Finset Z₀),IsLeftNodeTh.sm149 t T T₀ s H ≠ 0 →
      F.val (labT (IsLeftNodeTh.sm149 t T T₀ s H) (D.elimPos2 y)) ≤
        Φ+(∑ b,sinA (D.val11 b))*Real.log (Fintype.card W₀)+Fintype.card Z₀ * ∑ b,t.sumSmallGt b +
          ∑ i ∈ H,(sinA (D.pos '' {a | D.optionA a = some i})*Real.log (Fintype.card Z₀)+G*Real.log 2):= by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using IsLeftNodeTh.emptyLeLog t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have:Nonempty Z₀:= ⟨(Function.ne_iff.1 h0).choose (D.hMap_27 i)⟩
      have:= IsLeftNodeTh.polyLePos t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN,hend⟩:= IsLeftNodeTh.smNePoly t T T₀ hD F y h0 hact
  have hallAux:= steps _ _ hN
  rw [sum_add_distrib, ← sum_mul,sum_const,card_univ,nsmul_eq_mul] at hallAux
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]
end APF.FlatR
end
end

/- P.M96691 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.UnusedHull
variable {B Z W Z' W' V P:Type} {X X':V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (X' v)] {G:ℝ}
/-- 逐点得ψ.val S y≤ψ.val T y -/
theorem famProdLe (ψ:FamNode P B G) {S:FamA B Z' W' V X'} {T:FamA B Z W V X} (e:Z' ≃ Z) (k:W' → W)
    (g: ∀ v,X' v → X v)
    (h: ∀ z w x,S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) (hS:S ≠ 0) (y:V → P) :
    ψ.val S y ≤ ψ.val T y:= by
  classical
  let U:FamA B Z' W' V X:= fun z w => T (fun b => e (z b)) fun b => k (w b)
  have hU:U ≠ 0:= fun h0 => hS (by
    funext z w x
    exact (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) _))
  have hres:S.MesEquiv U:= ⟨fun v a c => if c = g v a then 1 else 0,fun z w x => by
    rw [prod8 (fun _ _ => 1) g,prod_const_one,one_mul,h]⟩
  have hstepA:U.MatIsSymmCases T:= ⟨fun _ => e.symm,fun _ _ => k,fun _ _ _ => 1,fun z w x => by
    rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · intro z' _ hz
      refine ite_eq_right fun hallAux => hz (funext fun b => ?_)
      rw [← hallAux b,e.apply_symm_apply]
    · simp⟩
  exact (ψ.res y hres hS).trans (ψ.step y hstepA hU)
variable (D:NodePosSigma B)
/-- 按条件筛出OptionCarrier -/
abbrev OptionCarrier:Type:= {a:D.A // D.optionA a = none} ⊕ D.J
/-- 按左右分支定义elimNode -/
def elimNode:OptionCarrier D → B:= Sum.elim (fun a => D.node a) D.nodeDist
/-- 按两类分支定义BindD -/
abbrev BindD (V:Type):Type:= (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J
/-- 按左右分支定义hparA -/
def hparA:OptionCarrier D → BindD D V:= Sum.elim (fun a => .inl (.inr (.inl a))) .inr
variable (FrameH TrdegOverCondition:Type) (Dc:D.J → Type)
/-- 由setoidMem构造setoidMem2 -/
abbrev setoidMem2 (X:V → Type):BindD D V → Type :=
  setoidMem (setoidMem X (setoidMem (fun _ => FrameH) (setoidMem Dc fun _ => TrdegOverCondition))) fun j => FrameH × Dc j × TrdegOverCondition
/-- 由open构造schemeAt -/
def schemeAt (T:FamA B Z W V X):FamA B (Z × FrameH) W (BindD D V) (setoidMem2 D FrameH TrdegOverCondition Dc X):= fun z w x =>
  open Classical in
  if (∀ a,D.optionA a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j,x (.inr j) = ((z (D.nodeDist j)).2,x (.inl (.inr (.inr (.inl j)))),x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0
/-- 逐分支定义topE -/
def topE:D.J ⊕ D.J → Bool → BindD D V
  | .inl j,false => .inl (.inr (.inr (.inl j)))
  | .inl j,true => .inr j
  | .inr j,false => .inr j
  | .inr j,true => .inl (.inr (.inr (.inr j)))
/-- 按左右分支定义elimInl9 -/
def elimInl9:V ⊕ OptionCarrier D → BindD D V:= Sum.elim (fun v => .inl (.inl v)) (hparA D)
variable [Fintype FrameH] [Nonempty FrameH] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition] [∀ j,Fintype (Dc j)] [∀ j,Nonempty (Dc j)]
/-- 赋予setoidMem2有限枚举 -/
instance instSetoidMem (p:BindD D V):Fintype (setoidMem2 D FrameH TrdegOverCondition Dc X p) :=
  inferInstanceAs (Fintype (setoidMem (setoidMem X (setoidMem (fun _ => FrameH) (setoidMem Dc fun _ => TrdegOverCondition))) (fun j => FrameH × Dc j × TrdegOverCondition) p))
open Classical in
/-- 用kronMapEqTr定义famSetoidMem2 -/
def famSetoidMem2 (T:FamA B Z W V X):FamA B ((Z × FrameH) × Unit) (W × Unit) (BindD D V) fun _ =>
    (∀ p,setoidMem X (fun _:OptionCarrier D => FrameH) p) × ∀ e,setoidMem Dc (fun _:D.J => TrdegOverCondition) e :=
  ((T.famSetoidMem (elimNode D) fun _ => (univ:Finset FrameH)).push (elimInl9 D)).kronMapEqTr
    (FamA.fam6 B (logE (topE D) (setoidMem Dc fun _ => TrdegOverCondition)))
/-- 逐分支定义zXY -/
def zXY: ∀ p:BindD D V,(∀ p,setoidMem X (fun _:OptionCarrier D => FrameH) p) × (∀ e,setoidMem Dc (fun _:D.J => TrdegOverCondition) e) →
    setoidMem2 D FrameH TrdegOverCondition Dc X p
  | .inl (.inl v),c => c.1 (.inl v)
  | .inl (.inr (.inl a)),c => if h:D.optionA a = none then c.1 (.inr (.inl ⟨a,h⟩)) else Classical.arbitrary FrameH
  | .inl (.inr (.inr (.inl j))),c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))),c => c.2 (.inr j)
  | .inr j,c => (c.1 (.inr (.inr j)),c.2 (.inl j),c.2 (.inr j))
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] [∀ (j:D.J),Nonempty (Dc j)] in
/-- 把famSetoidMem2化为schemeAt -/
theorem schemeAtE (T:FamA B Z W V X) (z w x):famSetoidMem2 D FrameH TrdegOverCondition Dc T z w x =
    schemeAt D FrameH TrdegOverCondition Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => zXY D FrameH TrdegOverCondition Dc p (x p):= by
  classical
  have hcap: ∀ a (h:D.optionA a = none),zXY D FrameH TrdegOverCondition Dc (X:= X) (.inl (.inr (.inl a))) (x _) =
      (x (elimInl9 D (.inr (.inl ⟨a,h⟩)))).1 (.inr (.inl ⟨a,h⟩)):= fun a h => dite_eq_left h
  simp only [famSetoidMem2,FamA.kronMapEqTr,APF.tensKron,FamA.push,APF.push,FamA.famSetoidMem,FamA.fam6,logE,schemeAt,mem_univ,
    implies_true,true_and,mul_ite,mul_one,mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1,h2⟩ => ⟨fun a ha => (hcap a ha).trans (h2 (.inl ⟨a,ha⟩)),fun j => ?_⟩,
    fun ⟨h1,h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · exact Prod.ext (h2 (.inr j)) (Prod.ext (h1 (.inl j)).symm (h1 (.inr j)))
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)
  · rintro (⟨a,ha⟩ | j)
    · exact (hcap a ha).symm.trans (h1 a ha)
    · exact congrArg (·.1) (h2 j)
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] in
/-- 化简证T.famSetoidMem非零 -/
theorem nodeNeZero3 {A:Type} {T:FamA B Z W V X} (h0:T ≠ 0) (node:A → B) :
    T.famSetoidMem node (fun _ => (univ:Finset FrameH)) ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hw
  let l:FrameH:= Classical.arbitrary FrameH
  let x': ∀ p,setoidMem X (fun _:A => FrameH) p:= fun p => match p with
    | .inl v => x v
    | .inr _ => l
  intro h
  have:= congrFun (congrFun (congrFun h fun b => (z b,l)) w) x'
  simp only [FamA.famSetoidMem,mem_univ,implies_true,x',and_self,ite_true] at this
  exact hx this
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 素数泛函中T.push f非零 -/
theorem pushNeZero3 {V':Type} [Fintype V'] [DecidableEq V'] {T:FamA B Z W V X} (h0:T ≠ 0) (f:V → V') :
    T.push f ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  exact fun h => pushNeZero hw f (congrFun (congrFun h z) w)
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] [(v:V) → Fintype (X' v)] in
/-- 素数泛函中T.kronMapEqTr非零 -/
theorem famNeZero2 {T:FamA B Z W V X} (h0:T ≠ 0) {S:(∀ v,X' v) → ℚ} (hS:S ≠ 0) :
    T.kronMapEqTr (FamA.fam6 B S) ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  exact fun h => valNeZero9 hw hS (congrFun (congrFun h fun b => (z b,())) fun b => (w b,()))
omit [Fintype B] [DecidableEq B] [Fintype TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] in
/-- 素数泛函中setoidMem非空 -/
theorem setoidMemGt: ∀ e,Nonempty (setoidMem Dc (fun _:D.J => TrdegOverCondition) e)
  | .inl j => inferInstanceAs (Nonempty (Dc j))
  | .inr _ => inferInstanceAs (Nonempty TrdegOverCondition)
open Classical in
omit [Fintype V] [DecidableEq V] in
omit [Fintype B] [DecidableEq B] [Fintype TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] in
/-- 化简证logE非零 -/
theorem logTop:logE (topE D (V:= V)) (setoidMem Dc fun _ => TrdegOverCondition) ≠ 0:= fun h => by
  have:= setoidMemGt D TrdegOverCondition Dc
  simpa [logE] using congrFun h fun _ _ => Classical.arbitrary _
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [(v:V) → Fintype (X v)] [Fintype TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] in
/-- 素数泛函中famSetoidMem2非零 -/
theorem frameNeZero {T:FamA B Z W V X} (h0:T ≠ 0):famSetoidMem2 D FrameH TrdegOverCondition Dc T ≠ 0:= by
  classical
  exact famNeZero2 (pushNeZero3 (nodeNeZero3 FrameH h0 _) _) (logTop D TrdegOverCondition Dc)
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [(v:V) → Fintype (X v)] [Fintype TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] in
/-- 逐点证schemeAt非零 -/
theorem schemeNeZero {T:FamA B Z W V X} (h0:T ≠ 0):schemeAt D FrameH TrdegOverCondition Dc T ≠ 0:= fun h =>
  frameNeZero D FrameH TrdegOverCondition Dc h0 (by
    funext z w x
    rw [schemeAtE,h]
    rfl)
/-- 分情形时用ψ.val控制基数 -/
theorem inlLeAt (hG:0 < G) (ψ:FamNode P B G) {F:TensVal P} (hF:ψ.StrictDer F id id) {T:FamA B Z W V X}
    (h0:T ≠ 0) (π:BindD D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b,ψ.I b fun h:{h // elimNode D h = b} => π (hparA D h))*Real.log (Fintype.card FrameH) +
      ∑ j,(F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j))*Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j)))))*Real.log (Fintype.card TrdegOverCondition)) ≤
      ψ.val (schemeAt D FrameH TrdegOverCondition Dc T) π:= by
  classical
  have:= setoidMemGt D TrdegOverCondition Dc
  refine le_trans (le_of_eq ?_) (famProdLe ψ (Equiv.prodUnique _ Unit) Prod.fst (zXY D FrameH TrdegOverCondition Dc)
    (schemeAtE D FrameH TrdegOverCondition Dc T) (frameNeZero D FrameH TrdegOverCondition Dc h0) π)
  have hw:FamA.fam6 B (logE (topE D (V:= V)) (setoidMem Dc fun _ => TrdegOverCondition)) ≠ 0:= fun h =>
    logTop D TrdegOverCondition Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ:π ∘ elimInl9 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (hparA D h):= by
    funext p
    cases p <;> rfl
  have hF':= hF (logE (topE D (V:= V)) (setoidMem Dc fun _ => TrdegOverCondition)) π
  rw [Function.id_comp,F.logE,Fintype.sum_sum_type, ← sum_add_distrib] at hF'
  rw [famSetoidMem2,ψ.mul π (pushNeZero3 (nodeNeZero3 FrameH h0 _) _) hw,ψ.push _ _ (nodeNeZero3 FrameH h0 _),hπ,
    ψ.nodeE hG h0 _ _ _ _ fun _ => univ_nonempty,hF',sum_mul]
  rfl
end APF.FlatR.UnusedHull
end
end

/- P.M29626 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.UnusedHull
variable {B Z W Z' W' V P:Type} {X X':V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (X' v)]
  {D:NodePosSigma B}
omit [Fintype W] [Fintype W'] [(v:V) → Fintype (X' v)] in
/-- 使t'.sumSmallGt与t.sumSmallGt相等 -/
theorem exInlInr (t:SignVal D Z' W') {S:FamA B Z' W' V X'} {T:FamA B Z W V X} (e:Z' ≃ Z)
    (k:W' → W) (g: ∀ v,X' v → X v)
    (h: ∀ z w x,S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t':SignVal D Z W,(∀ b,t'.sumSmallGt b = t.sumSmallGt b) ∧ (∀ i,t'.evalNeTop i = t.evalNeTop i) ∧
      RatTens (t.recA S) (t'.recA T):= by
  let t':SignVal D Z W :=
    { FrameH:= t.FrameH,TrdegOverCondition:= t.TrdegOverCondition,Dc:= t.Dc,η:= t.η
      u:= fun b l z => k (t.u b l (e.symm z))
      θ:= fun b l z => t.θ b l (e.symm z) }
  let r: ∀ p,setoidMem X' t.setoidMem3 p → setoidMem X t'.setoidMem3 p:= fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t',fun _ => rfl,fun _ => rfl,RatTens.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h,t',r,Equiv.piCongrRight_apply,Pi.map_apply,Equiv.symm_apply_apply]
  rfl
variable {FrameH TrdegOverCondition:Type} {Dc:D.J → Type} [Fintype FrameH] [Nonempty FrameH] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition]
  [∀ j,Fintype (Dc j)] [∀ j,Nonempty (Dc j)] {n:ℕ}
/-- 逐分支定义inlCone -/
def inlCone (l:B → Fin n → FrameH) (x: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p): ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.nodeDist j) i,x (.inl (.inr (.inr (.inl j)))) i,x (.inl (.inr (.inr (.inr j)))) i)
open Classical in
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [DecidableEq V] [(v:V) → Fintype (X v)] [Fintype FrameH] [Nonempty FrameH] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition] [(j:D.J) → Fintype (Dc j)] [∀ (j:D.J),Nonempty (Dc j)] in
/-- 由ite_congr推得inlEqNode -/
theorem inlEqNode (T:FamA B Z W V X) (z:B → Fin n → Z × FrameH) (w:B → Fin n → W)
    (x: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p):(schemeAt D FrameH TrdegOverCondition Dc T).rkEqSm n z w x =
      if x = inlCone (fun b i => (z b i).2) x ∧
          ∀ a,D.optionA a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.rkEqSm n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0:= by
  simp only [FamA.rkEqSm,schemeAt,Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_,fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i,fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j
open Classical in
/-- 由FrameH和j构造updateInr -/
def updateInr (u:B → (Fin n → Z × FrameH) → Fin n → W) (θ:B → (Fin n → Z × FrameH) → ℚ)
    (φ:D.J → (∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) → ℚ) (x₀: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) :
    SignVal D (Fin n → Z) (Fin n → W) where
  FrameH:= Fin n → FrameH
  TrdegOverCondition:= Fin n → TrdegOverCondition
  Dc j:= Fin n → Dc j
  u b l z:= u b fun i => (z i,l i)
  θ b l z:= θ b fun i => (z i,l i)
  η j l c m:= φ j (Function.update x₀ (.inr j) fun i => (l i,c i,m i))
/-- 逐分支定义inlUpdateInr -/
def inlUpdateInr (u:B → (Fin n → Z × FrameH) → Fin n → W) (θ:B → (Fin n → Z × FrameH) → ℚ)
    (φ:D.J → (∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) → ℚ) (x₀: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) :
    ∀ p,(Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X (.inl p)) → setoidMem (fun v => Fin n → X v) (updateInr u θ φ x₀).setoidMem3 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id
/-- 由i和z构造toFunInvFun4 -/
def toFunInvFun4:(B → Fin n → FrameH) × (B → Fin n → Z) ≃ (B → Fin n → Z × FrameH) where
  toFun p b i:= (p.2 b i,p.1 b i)
  invFun z:= (fun b i => (z b i).2,fun b i => (z b i).1)
  left_inv _:= rfl
  right_inv _:= rfl
/-- 分类，将分段式展开为求和 -/
private theorem sum439 {ι:Type} [Fintype ι] (c:Prop) [Decidable c] (f:ι → ℚ) :
    (if c then ∑ z,f z else 0) = ∑ z,if c then f z else 0:= by
  split_ifs <;> simp
omit [Fintype W] in
/-- 逐项，把isLeft2化为recA -/
theorem schemeEqInr {P₀:Type} (T:FamA B Z W V X) (pl:V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u:B → (Fin n → Z × FrameH) → Fin n → W) (θ:B → (Fin n → Z × FrameH) → ℚ)
    {φ:D.J → (∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) → ℚ} (hφ:InrH (Sum.map pl id) φ)
    (x₀ x: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) :
    isLeft2 (Sum.map pl id) φ (((schemeAt D FrameH TrdegOverCondition Dc T).rkEqSm n).fderivEqMul u θ) x =
      (updateInr u θ φ x₀).recA (T.rkEqSm n) fun p => inlUpdateInr u θ φ x₀ p (x (.inl p)):= by
  classical
  have elimPos: ∀ (l:B → Fin n → FrameH) (x': ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p),
      (∀ p,(Sum.map pl id p).isLeft → x' p = x p) → x' = inlCone l x' → x' = inlCone l x:= fun l x' h1 h2 => by
    have h3: ∀ p,x' (.inl p) = x (.inl p):= fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [inlCone,h3]
  have hnew: ∀ (l:B → Fin n → FrameH) p,(Sum.map pl id p).isLeft → inlCone l x p = x p:= fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ': ∀ (l:B → Fin n → FrameH) j,φ j (inlCone l x) = (updateInr u θ φ x₀).η j (l (D.nodeDist j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))):= fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl:j' = j:= by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [isLeft2,FamA.fderivEqMul,mul_sum,SignVal.recA]
  simp only [sum439]
  rw [sum_comm, ← (toFunInvFun4 (B:= B) (Z:= Z) (FrameH:= FrameH) (n:= n)).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (inlCone l x) _ (by simp),ite_eq_left (hnew l),inlEqNode,mul_ite,mul_ite,mul_zero,mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [inlEqNode,ite_eq_right fun h => hx (elimPos l x' h1 h.1),mul_zero,mul_zero]
    · rfl
end APF.FlatR.UnusedHull
end
end

/- P.M95866 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] (D:DigMod W)
namespace DigMod
variable {σ:Type} [Fintype σ] [DecidableEq σ] {γ:σ → ℝ → ℝ≥0} (hγ: ∀ α,IsBddWt p (γ α))
  {E:σ → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
include hγ hE
section Flat
variable {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {Φ:L2F.Flat (W.M.Sub Unit) ν}
  {X:σ → Ω → ℝ} (rep: ∀ α,Φ.Rep (X α) (D.wtFilt (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
/-- 化简验证Φ.Rep -/
private theorem repSumExcept (j:σ) :
    Φ.Rep (fun ω => ∑ i,X i ω-X j ω) (D.bddDegMem (fun i:{i // i ≠ j} => γ i) fun i => E i):= by
  have e: ∀ ω, ∑ i,X i ω-X j ω = ∑ i:{i // i ≠ j},X i ω:= fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j,add_sub_cancel_left]
  simpa only [e,bddDegMem] using repGtSpan (Φ:= Φ) Finset.univ fun i:{i // i ≠ j} => rep i
/-- 验证差满足MesIsFin -/
private theorem finiteMeasureSumExcept (j:σ):MesIsFin ν fun ω => ∑ i,X i ω-X j ω :=
  have schemeSetting:= fun α => D.submatFlat (hγ α) (hE.ackMem α) (rep α)
  (MesIsFin.mprA _ fun α _ => schemeSetting α).midFldGt (schemeSetting j)
end Flat
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
/-- 按定义核对wtFilt条件 -/
private theorem rankMeasureIndicatorEq (α:σ) {e e':MSS → ZMod p} (he:LocU e) (heAux:LocU e') :
    (D.wtFilt (γ α) e).rankMes = (D.wtFilt (γ α) e').rankMes:= by
  obtain ⟨g,rfl⟩:= conj' he.1 heAux.1 fun c => (he.2 c).trans (heAux.2 c).symm
  rw [← D.eqv _ (hγ α) g e he,(actIndEq g _).1]
end DigMod
end APF.ResGeo
end
namespace APF.PPM
open ResGeo RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] (D:DigMod W)
  {σ:Type} [Fintype σ] [DecidableEq σ] {γ:σ → ℝ → ℝ≥0} (hγ: ∀ α,IsBddWt p (γ α))
  {E:σ → MSS → ZMod p} (hE:LocU fun ω α => E α ω)
include hγ hE
section Flat
variable {Ω:Type} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {Φ:L2F.Flat (W.M.Sub Unit) ν}
  {X:σ → Ω → ℝ} (rep: ∀ α,Φ.Rep (X α) (D.wtFilt (γ α) (E α)))
include rep
/-- 将积分化为0 -/
private theorem sumEqZero23 (j:σ) {F:ℝ → ℝ} (hF:BoundedMeas F): ∫ ω,X j ω*F (∑ i,X i ω-X j ω) ∂ν = 0:= by
  have valE2:= hE.reindexA (Subtype.val_injective (p:= (· ≠ j)))
  have fix:= D.smMatGt3 (fun i:{i // i ≠ j} => hγ i) valE2
  have suppE:= D.matEqZero20 (hγ j) hE (fun i:{i // i ≠ j} => i.2) fix
  exact D.intgEqZero (hγ j) (hE.ackMem j) valE2.1 fix fix suppE suppE (rep j) (D.repSumExcept rep j)
    (D.repSumExcept rep j) (hF.measGt.comp measurable_fst)
    (hF.intgGtReal (D.submatFlat (hγ j) (hE.ackMem j) (rep j)).intgA (D.finiteMeasureSumExcept hγ hE rep j).measGt)
/-- 把积分化为积 -/
private theorem sumEqIndicator (hp:3 ≤ p) (j:σ) {F:ℝ → ℝ} (hF:BoundedMeas F) :
    ∫ ω,X j ω^2*F (∑ i,X i ω-X j ω) ∂ν =
      radius (D.wtFilt (γ j) (E j))^2 * ∫ ω,F (∑ i,X i ω-X j ω) ∂ν:= by
  have others:= (D.finiteMeasureSumExcept hγ hE rep j).measGt
  exact L2F.Flat.int5 (rep j) (D.repSumExcept rep j) (fun a => D.step17 (fun i:{i // i ≠ j} => hγ i)
    (hE.reindexA (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.measGt
    (hF.intgGtReal ((D.submatFlat (hγ j) (hE.ackMem j) (rep j)).pow 2).intgA others) (hF.intgA others)
/-- 由infLeHt推得indicatorFlat -/
private theorem indicatorFlat (hp:3 ≤ p) {f f':ℝ → ℝ} {L:ℝ} (h:SmoothBound f f' L) :
    |∫ ω,(∑ i,X i ω)*f (∑ i,X i ω) ∂ν-(∑ j,radius (D.wtFilt (γ j) (E j))^2) * ∫ ω,f' (∑ i,X i ω) ∂ν| ≤
      L * ∑ j,(∫ t, |t| ^ 3 ∂(D.wtFilt (γ j) (E j)).rankMes +
        radius (D.wtFilt (γ j) (E j))^2 * ∫ t, |t| ∂(D.wtFilt (γ j) (E j)).rankMes):= by
  simp only [fun j => L2F.Flat.intEqSup (rep j) (F:= fun t => |t| ^ 3) (by fun_prop),
    fun j => L2F.Flat.intEqSup (rep j) (F:= fun t => |t|) (by fun_prop)]
  exact h.infLeHt (fun α => D.submatFlat (hγ α) (hE.ackMem α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => sumEqZero23 D hγ hE rep j h.bdd) fun j => sumEqIndicator D hγ hE rep hp j h.cosA
end Flat
omit [GsGeo.IsDense W] in
/-- 选取E满足Φ.Rep -/
private theorem intEqSum {N q:ℕ} (hq:q = p^(2*N)): ∃ (E':(Σ _:σ,Fin q) → MSS → ZMod p)
    (_:LocU fun ω j => E' j ω) (ν:Measure ((Σ _:σ,Fin q) → ℝ)) (_:IsFiniteMeasure ν)
    (Φ:L2F.Flat (W.M.Sub Unit) ν),(∀ j,Φ.Rep (fun ω => ω j) (D.wtFilt (γ j.1) (E' j))) ∧
      ∀ F:ℝ → ℝ,Measurable F → ∫ s,F s ∂(D.bddDegMem γ E).rankMes = ∫ ω,F (((p:ℝ)^N)⁻¹ * ∑ j,ω j) ∂ν:= by
  have pos:0 < p:= (Fact.out:p.Prime).pos
  have root:(((NNReal.sqrt q)⁻¹:ℝ≥0):ℝ) = ((p:ℝ)^N)⁻¹:= by
    rw [NNReal.coe_inv,Real.coe_sqrt,NNReal.coe_natCast,hq,Nat.cast_pow,pow_mul',Real.sqrt_sq (by positivity)]
  obtain ⟨E',hEImpl⟩:= zModGt7 p (Σ _:σ,Fin q)
  obtain ⟨M₀,φ,ψ,hφ,hψ,x,x', -, hx⟩:= D.exSubalgAlgIndep (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hEImpl
  obtain ⟨ν,fin,Φ,rep⟩:= D.isFinGtIndicator hEImpl id (fun j => γ j.1) fun j => hγ j.1
  have left:FMS.mapF φ hφ (boxSum Finset.univ fun α => x (α,⟨γ α,hγ α⟩)) = D.bddDegMem γ E:= by
    rw [span16]
    exact congrArg _ (funext fun α => (hx α ⟨γ α,hγ α⟩).1)
  have right:Φ.Rep (fun ω => ∑ α,((p:ℝ)^N)⁻¹ * ∑ l,ω ⟨α,l⟩)
      (FMS.mapF ψ hψ (boxSum Finset.univ fun α => x (α,⟨γ α,hγ α⟩))):= by
    rw [span16]
    refine repGtSpan _ fun α => ?_
    simp only [(hx α ⟨γ α,hγ α⟩).2,D.indicator3 (hγ α) (hEImpl.ackMem _) hq, ← root]
    exact Φ.smul _ (repGtSpan _ fun l => rep ⟨α,l⟩)
  refine ⟨E',hEImpl,ν,fin,Φ,rep,fun F hF => ?_⟩
  rw [← left,cone3, ← cone3 ψ hψ,L2F.Flat.intEqSup right hF]
  simp only [← Finset.mul_sum,Fintype.sum_sigma]
/-- 以积分估计积分差的绝对值 -/
private theorem indicatorE13 (hp:3 ≤ p) {f f':ℝ → ℝ} {L:ℝ} (h:SmoothBound f f' L) (N:ℕ) :
    |∫ s,s*f s ∂(D.bddDegMem γ E).rankMes-(∑ α,radius (D.wtFilt (γ α) (E α))^2) * ∫ s,f' s ∂(D.bddDegMem γ E).rankMes| ≤
      ((p:ℝ)^N)⁻¹*(L * ∑ α,(∫ t, |t| ^ 3 ∂(D.wtFilt (γ α) (E α)).rankMes +
        radius (D.wtFilt (γ α) (E α))^2 * ∫ t, |t| ∂(D.wtFilt (γ α) (E α)).rankMes)):= by
  obtain ⟨q,hq⟩: ∃ q,q = p^(2*N):= ⟨_,rfl⟩
  obtain ⟨E',hEImpl,ν,_,Φ,rep,law⟩:= intEqSum D hγ hE hq
  obtain ⟨u,hu⟩: ∃ u,u = ((p:ℝ)^N)⁻¹:= ⟨_,rfl⟩
  have vMemSubmodule_2:0 < u:= by rw [hu]; positivity
  have submoduleEqM:u^2*q = 1:= by
    rw [hu,hq,inv_pow, ← pow_mul,Nat.cast_pow,mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have bGt: ∀ j:Σ _:σ,Fin q,(D.wtFilt (γ j.1) (E' j)).rankMes = (D.wtFilt (γ j.1) (E j.1)).rankMes:= fun j =>
    D.rankMeasureIndicatorEq hγ j.1 (hEImpl.ackMem j) (hE.ackMem j.1)
  have exMatDiagonal: ∀ g:σ → ℝ, ∑ j:Σ _:σ,Fin q,g j.1 = q * ∑ α,g α:= fun g => by
    simp [Fintype.sum_sigma,Finset.mul_sum]
  have main:= indicatorFlat D (fun j => hγ j.1) hEImpl rep hp (h.evalIff u)
  simp only [L2F.powEqInt,bGt] at main
  rw [exMatDiagonal fun α => ∫ a,a^2 ∂(D.wtFilt (γ α) (E α)).rankMes,exMatDiagonal fun α => ∫ t, |t| ^ 3 ∂(D.wtFilt (γ α) (E α)).rankMes +
    (∫ a,a^2 ∂(D.wtFilt (γ α) (E α)).rankMes) * ∫ t, |t| ∂(D.wtFilt (γ α) (E α)).rankMes,integral_const_mul] at main
  rw [law (fun s => s*f s) (measurable_id'.mul h.bdd.measGt),law _ h.cosA.measGt, ← hu]
  simp only [L2F.powEqInt,mul_assoc u,integral_const_mul]
  have injEqMap:= mul_le_mul_of_nonneg_left main vMemSubmodule_2.le
  rw [← abs_of_pos vMemSubmodule_2, ← abs_mul,abs_of_pos vMemSubmodule_2] at injEqMap
  convert injEqMap using 1
  · congr 1
    linear_combination ((∑ α, ∫ a,a^2 ∂(D.wtFilt (γ α) (E α)).rankMes) * ∫ ω,f' (u * ∑ j,ω j) ∂ν)*submoduleEqM
  · linear_combination -(u*L * ∑ α,(∫ t, |t| ^ 3 ∂(D.wtFilt (γ α) (E α)).rankMes +
      (∫ a,a^2 ∂(D.wtFilt (γ α) (E α)).rankMes) * ∫ t, |t| ∂(D.wtFilt (γ α) (E α)).rankMes))*submoduleEqM
/-- 整数运算，把积分化为积 -/
theorem intEqIndicator (hp:3 ≤ p) {f f':ℝ → ℝ} {L:ℝ} (h:SmoothBound f f' L) :
    ∫ s,s*f s ∂(D.bddDegMem γ E).rankMes = (∑ α,radius (D.wtFilt (γ α) (E α))^2) * ∫ s,f' s ∂(D.bddDegMem γ E).rankMes:= by
  have small:Tendsto (fun N:ℕ => ((p:ℝ)^N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le:= ge_of_tendsto' (small.mul_const _) (indicatorE13 D hγ hE hp h)
  rwa [zero_mul,abs_nonpos_iff,sub_eq_zero] at le
end APF.PPM
end
end

/- P.M43134 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.UnusedHull
variable {B Z W V:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] {D:NodePosSigma B} {ε γ₀ G:ℝ} {R:Set EuPl}
/-- 按左右分支定义elimPos -/
def elimPos (D:NodePosSigma B) (t:D.J → ℝ):OptionCarrier D → EuPl:= Sum.elim (fun a => D.pos a) fun j => D.filter3 j (t j)
omit [Fintype B] [DecidableEq B] in
/-- 将reduceOrder值化为D.posNode t b -/
theorem reduceEqPosNode (t:D.J → ℝ) (b:B):reduceOrder (elimNode D) (elimPos D t) b = D.posNode t b:= by
  ext p
  simp [reduceOrder,NodePosSigma.posNode,elimNode,elimPos,and_assoc]
omit [Fintype B] in
/-- 按定义，把sinA化为Flat.Vleft -/
theorem posEqFlat (t:D.J → ℝ) (b:B):sinA (D.posNode t b) = Flat.Vleft fun h:{h // elimNode D h = b} => elimPos D t h:= by
  rw [vleftEqRange, ← reduceEqPosNode,reduceOrder,Set.image_eq_range]
  rfl
omit [Fintype B] in
/-- 分情形证elimNode D为满射 -/
theorem surjNode (hD:D.ValH ε γ₀) (hγ:0 < γ₀):Function.Surjective (elimNode D):= fun b => by
  obtain ⟨a,rfl⟩:= hD.gEqInl b
  rcases hc:D.optionA a with _ | i
  · exact ⟨.inl ⟨a,hc⟩,rfl⟩
  · obtain ⟨j,hj⟩:= nonempty_of_sum_ne_zero (hγ.trans_le (hD.hLe_35 i)).ne'
    refine ⟨.inr j,(hD.hNodeE _ _ (hD.hOptionE j)).trans ?_⟩
    rw [(mem_filter.1 hj).2,hD.hNodeE a i hc]
section mem
variable (hD:D.ValH ε γ₀) (hc:Convex ℝ R) (hR: ∀ b,D.val11 b ⊆ R)
include hR in
omit [Fintype B] [DecidableEq B] in
/-- 按定义得D.pos a∈R -/
theorem posMemR (a:D.A):D.pos a ∈ R:= hR (D.node a) ⟨a,rfl,rfl⟩
include hD hc hR in
omit [Fintype B] in
/-- 推出D.normEqCastGt j∈R -/
theorem rMem (j:D.J):D.normEqCastGt j ∈ R:= convexHull_min (hR _) hc (hD.rMem j)
include hD hc hR in
omit [Fintype B] in
/-- elimPos属于R -/
theorem elimPosR (t:D.J → Set.Icc (0:ℝ) 1): ∀ h,elimPos D (fun j => t j) h ∈ R
  | .inl a => posMemR hR a
  | .inr j => hc.lineMap_mem (posMemR hR _) (rMem hD hc hR j) (t j).2
/-- 组合R数据得到elimPos5 -/
def elimPos5 (t:D.J → Set.Icc (0:ℝ) 1) (h:OptionCarrier D):R:= ⟨elimPos D (fun j => t j) h,elimPosR hD hc hR t h⟩
/-- 用差定义intCoeff -/
def intCoeff (ψ:FamNode R B G) (t:D.J → Set.Icc (0:ℝ) 1) (b:B):ℝ :=
  (ψ.I b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t h)-sinA (D.posNode (fun j => t j) b)
end mem
/-- 用求和定义posNode2 -/
def posNode2 (D:NodePosSigma B) (t:D.J → ℝ):ℝ:= ∑ b,(sinA (D.val11 b)-sinA (D.posNode t b))
/-- 用求和定义shift -/
def shift (D:NodePosSigma B) (t t':D.J → ℝ):ℝ:= ∑ h,dist (elimPos D t h) (elimPos D t' h)
omit [Fintype B] [DecidableEq B] in
/-- 推出0≤shift D t t' -/
theorem shiftNonneg (t t':D.J → ℝ):0 ≤ shift D t t':= sum_nonneg fun _ _ => dist_nonneg
omit [Fintype B] [DecidableEq B] in
/-- 分情形证函数连续 -/
theorem contGtShift2 (t':D.J → ℝ):Continuous fun t => shift D t t':= by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)
omit [Fintype B] [DecidableEq B] in
/-- 化简得shift D t t=0 -/
theorem shiftEqZero3 (t:D.J → ℝ):shift D t t = 0:= by simp [shift]
omit [Fintype B] in
/-- 用积控制两项之差 -/
theorem posShift (t t':D.J → ℝ) (b:B) :
    |sinA (D.posNode t b)-sinA (D.posNode t' b)| ≤ Real.pi*shift D t t':= by
  have h: ∀ h,dist (elimPos D t h) (elimPos D t' h) ≤ shift D t t':= fun h =>
    single_le_sum (f:= fun h => dist (elimPos D t h) (elimPos D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [posEqFlat,posEqFlat,abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨vleftBd2 _ _ (shiftNonneg t t') fun v => h v,
    vleftBd2 _ _ (shiftNonneg t t') fun v => dist_comm (elimPos D t v) _ ▸ h v⟩
omit [Fintype B] in
/-- 证明D.posNode t b连续 -/
theorem posNodeGt (b:B):Continuous fun t:D.J → ℝ => sinA (D.posNode t b):= by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => posShift t t' b) ?_
  simpa [shiftEqZero3] using ((contGtShift2 t').tendsto t').const_mul Real.pi
/-- 素数泛函中posNode2 D连续 -/
theorem contPosNode:Continuous (posNode2 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (posNodeGt b)
/-- 用和式控制posNode2 -/
theorem posLeSum (t:D.J → ℝ):posNode2 D t ≤ ∑ b,sinA (D.val11 b) :=
  sum_le_sum fun b _ => sub_le_self _ (posEqFlat t b ▸ vleftNonneg _)
variable (F:Flat) (hD:D.ValH ε γ₀) (hc:Convex ℝ R) (hR: ∀ b,D.val11 b ⊆ R)
/-- 验证Subtype.val满足ψ.StrictDer -/
theorem comapSubmSubty {ψ:FamNode R B G} (hψ:ψ.StrictDer F.toTensVal Subtype.val id) :
    ψ.StrictDer (F.toTensVal.comapSm Subtype.val) id id:= fun T y => hψ T y
/-- 改写得0≤intCoeff hD hc hR ψ t b -/
theorem valNonneg65 (hγ:0 < γ₀) {ψ:FamNode R B G} (hψ:ψ.StrictDer F.toTensVal Subtype.val id)
    (t:D.J → Set.Icc (0:ℝ) 1) (b:B):0 ≤ intCoeff hD hc hR ψ t b:= by
  obtain ⟨h,hh⟩:= surjNode hD hγ b
  have:Nonempty {h // elimNode D h = b}:= ⟨⟨h,hh⟩⟩
  have h1:= ψ.posBd3 (comapSubmSubty F hψ) b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t h
  rw [TensVal.comapSm18,F.vleftE] at h1
  rw [intCoeff,posEqFlat,sub_nonneg]
  exact h1
/-- 用和控制ψ.I -/
theorem elimNodeBd (hG:0 < G) {ψ:FamNode R B G} (hψ:ψ.StrictDer F.toTensVal Subtype.val id)
    (t t':D.J → Set.Icc (0:ℝ) 1) (b:B) :
    (ψ.I b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t' h) ≤
      (ψ.I b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t h)+shift D (fun j => t j) fun j => t' j:= by
  refine (ψ.posBd2 hG (comapSubmSubty F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [TensVal.comapSm4,F.d_eq_dist]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (elimNode D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (elimPos D (fun j => t j) h) (elimPos D (fun j => t' j) h)).symm
/-- 选取函数lam控制和 -/
theorem addEqSym (hγ:0 < γ₀) (hG:0 < G) (T:FamA B Z W V X) (y:V → R) {κ e₀ η:ℝ} (hκ:0 ≤ κ)
    (hη:0 < η) (h: ∀ (t:D.J → Set.Icc (0:ℝ) 1) (ψ:FamNode R B G),
      IntLog F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ → e₀+κ*posNode2 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam:ℕ, ∀ (t:D.J → Set.Icc (0:ℝ) 1) (ψ:FamNode R B G),ψ.StrictDer F.toTensVal Subtype.val id →
      e₀-η+κ*posNode2 D (fun j => t j) ≤ ψ.val T y+lam * ∑ b,intCoeff hD hc hR ψ t b:= by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰:Ultrafilter ℕ:= .of atTop
  have h𝒰:(𝒰:Filter ℕ) ≤ atTop:= Ultrafilter.of_le _
  obtain ⟨ψ',hψ'⟩:= FamNode.exLimSig hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩:= isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht:Tendsto (fun n j => (t n j:ℝ)) 𝒰 (𝓝 fun j => (t' j:ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have fIdentity:ψ'.StrictDer F.toTensVal Subtype.val id:= fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn:= fun n => valNonneg65 F hD hc hR hγ (hψ n) (t n)
  have finsuppSingle_53: ∀ b,Tendsto (fun n => intCoeff hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0):= fun b => by
    have hlim:= (tendsto_const_div_atTop_nhds_zero_nat (e₀+κ * ∑ b,sinA (D.val11 b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1:= single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2:= mul_le_mul_of_nonneg_left (posLeSum (D:= D) fun j => t n j) hκ
    have h3:= mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:= ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n,(ψ n).valNonneg3 T y]
  have hI: ∀ b,(ψ'.I b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t' h) ≤
      sinA (D.posNode (fun j => t' j) b):= fun b => by
    have h1:= ((finsuppSingle_53 b).add (((posNodeGt b).tendsto _).comp ht)).add
      (((contGtShift2 fun j => (t' j:ℝ)).tendsto _).comp ht)
    rw [shiftEqZero3,zero_add,add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2:= elimNodeBd F hD hc hR hG (hψ n) (t n) t' b
    simp only [intCoeff,Function.comp,sub_add_cancel]
    exact h2
  have hadm:= convexHullGt F hG fIdentity (surjNode hD hγ) (elimPos5 hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg sinA (reduceEqPosNode _ b).symm)
  have hReduceOrderEqRange: ∀ b,reduceOrder (elimNode D) (Subtype.val ∘ elimPos5 hD hc hR t') b = D.posNode (fun j => t' j) b :=
    reduceEqPosNode _
  simp only [hReduceOrderEqRange] at hadm
  have hle:ψ'.val T y ≤ e₀-η+κ*posNode2 D fun j => t' j:= by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((contPosNode.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have:= mul_nonneg (Nat.cast_nonneg (α:= ℝ) n) (sum_nonneg fun b (_:b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]
end APF.FlatR.UnusedHull
end
end

/- P.M75964 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.UnusedHull
variable {B Z W V:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] {D:NodePosSigma B} {ε γ₀ G:ℝ} {R:Set EuPl}
  (F:Flat) (hD:D.ValH ε γ₀) (hc:Convex ℝ R) (hR: ∀ b,D.val11 b ⊆ R)
/-- 分支取y和elim -/
def elimPos3 (y:V → R):V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a,posMemR hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.submatEqMul j),posMemR hR _⟩) fun j => ⟨D.normEqCastGt j,rMem hD hc hR j⟩))
omit [Fintype V] [DecidableEq V] in
omit [Fintype B] in
/-- 逐点，将复合写作D.elimPos2值 -/
theorem subtyId6 (y:V → R):Subtype.val ∘ elimPos3 hD hc hR y = D.elimPos2 (Subtype.val ∘ y):= by
  funext p
  rcases p with v | a | j | j <;> rfl
omit [Fintype V] [DecidableEq V] in
/-- 由sum_sum_type推得comapLeNode -/
theorem comapLeNode (hG:0 < G) (ψ:FamNode (R ⊕ D.J) B G) {F':TensVal (R ⊕ D.J)} (hF':ψ.StrictDer F' id id)
    (y:V → R) (t:D.J → Set.Icc (0:ℝ) 1) :
    ∑ b,((ψ.comapSm .inl).I b fun h:{h // elimNode D h = b} => elimPos5 hD hc hR t h) ≤
      (∑ b,ψ.I b fun h:{h // elimNode D h = b} => Sum.map (elimPos3 hD hc hR y) id (hparA D h)) +
        ∑ j,F'.d (.inr j) (.inl (elimPos5 hD hc hR t (.inr j))):= by
  refine (sum_le_sum fun b _ => ψ.posBd2 hG hF' b
    (fun h:{h // elimNode D h = b} => Sum.map (elimPos3 hD hc hR y) id (hparA D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib,add_right_inj]
  refine (Fintype.sum_fiberwise (elimNode D) fun h =>
    F'.d (Sum.map (elimPos3 hD hc hR y) id (hparA D h)) (.inl (elimPos5 hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type,sum_eq_zero,zero_add]
  · rfl
  · exact fun a _ => F'.valEqZero35 _
include hD in
/-- 用和式控制posNode2 -/
theorem posLeSum2 (t:D.J → Set.Icc (0:ℝ) 1):posNode2 D (fun j => t j) ≤ ∑ j,t j*D.γ j:= by
  rw [← sum_fiberwise univ D.nodeDist]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]
variable {FrameH TrdegOverCondition:Type} {Dc:D.J → Type} [Fintype FrameH] [Nonempty FrameH] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition]
  [∀ j,Fintype (Dc j)] [∀ j,Nonempty (Dc j)]
/-- 选取函数t控制和式 -/
theorem iccLeAt (hG:0 < G) {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → R) {κ lam M ρ:ℝ}
    (hlam:Real.log (Fintype.card FrameH) = lam) (hM:Real.log (Fintype.card TrdegOverCondition) = M) (hκ:κ ≤ lam) (hρ:0 < ρ)
    (ha: ∀ j,M+(lam-κ)*D.γ j/D.lengthA j-ρ ≤ Real.log (Fintype.card (Dc j)))
    (lam80: ∀ j,ρ+lam*(D.lengthA j/(4*ρ)+1/2) ≤ M)
    (ψ:FamNode (R ⊕ D.J) B G) (hψ:ψ.StrictDer F.toTensVal Subtype.val Sum.inl): ∃ t:D.J → Set.Icc (0:ℝ) 1,
      lam * ∑ b,sinA (D.val11 b)+M * ∑ j,D.lengthA j +
        ((ψ.comapSm .inl).val T y+lam * ∑ b,intCoeff hD hc hR (ψ.comapSm .inl) t b)-κ*posNode2 D (fun j => t j) -
        ρ * ∑ j,(D.lengthA j+lam) ≤ ψ.val (schemeAt D FrameH TrdegOverCondition Dc T) (Sum.map (elimPos3 hD hc hR y) id):= by
  obtain ⟨F',hF'⟩:= ψ.logE14 hG
  have hLamNonneg_2:0 ≤ lam:= hlam ▸ Real.log_natCast_nonneg _
  have hd: ∀ p q:R,F'.d (.inl p) (.inl q) = dist (p:EuPl) q:= fun p q => by
    have hvalAux:F'.comapSm Sum.inl = F.toTensVal.comapSm Subtype.val :=
      TensVal.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← TensVal.comapSm4,hvalAux,TensVal.comapSm4,F.d_eq_dist]
  have pair27: ∀ j, ∃ t:Set.Icc (0:ℝ) 1,
      M*D.lengthA j+t*((lam-κ)*D.γ j)-(ρ*D.lengthA j+lam*ρ) +
        lam*F'.d (.inr j) (.inl (elimPos5 hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (elimPos3 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)*Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (elimPos3 hD hc hR y (.inr (.inr (.inr j)))))*M:= fun j => by
    refine algEqDep F' _ _ _ (fun t => .inl (elimPos5 hD hc hR (fun _ => t) (.inr j))) (hD.valuePos_39 j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonneg_12 j)) hρ.le hLamNonneg_2 (lam80 j)
    rw [hd,hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_,(dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using pair27
  refine ⟨t,le_trans ?_ (inlLeAt D FrameH TrdegOverCondition Dc hG ψ hF' h0 _)⟩
  have h1:= sum_le_sum fun j (_:j ∈ univ) => ht j
  have h2:= mul_le_mul_of_nonneg_left (comapLeNode hD hc hR hG ψ hF' y t) hLamNonneg_2
  have h3:= mul_le_mul_of_nonneg_left (posLeSum2 hD t) (sub_nonneg.2 hκ)
  have e1: ∑ j,(M*D.lengthA j+t j*((lam-κ)*D.γ j)-(ρ*D.lengthA j+lam*ρ) +
      lam*F'.d (.inr j) (.inl (elimPos5 hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j,D.lengthA j+(lam-κ) * ∑ j,t j*D.γ j-ρ * ∑ j,(D.lengthA j+lam) +
        lam * ∑ j,F'.d (.inr j) (.inl (elimPos5 hD hc hR t (.inr j))):= by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show elimPos5 hD hc hR (fun _ => t j) (.inr j) = elimPos5 hD hc hR t (.inr j) from rfl]
    ring
  have e2:(ψ.comapSm .inl).val T y = ψ.val T fun v => Sum.map (elimPos3 hD hc hR y) id (.inl (.inl v)):= rfl
  rw [e1] at h1
  simp only [intCoeff,posNode2,sum_sub_distrib] at h3 ⊢
  rw [hlam,hM,e2]
  simp only [Sum.map_inl,Sum.map_inr,id] at h1 h2 ⊢
  linarith
omit [Fintype B] in
/-- 选取m控制0 -/
theorem logBd10 (hD:D.ValH ε γ₀) {κ lam ρ:ℝ} (hκ:κ ≤ lam) (hρ:0 < ρ) :
    ∃ m:ℕ,0 < m ∧ (∀ j,ρ+lam*(D.lengthA j/(4*ρ)+1/2) ≤ Real.log m) ∧ ∃ d:D.J → ℕ, ∀ j,0 < d j ∧
      Real.log m+(lam-κ)*D.γ j/D.lengthA j-ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m+(lam-κ)*D.γ j/D.lengthA j:= by
  have diffExp:= Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:= ℝ))
  have h1:= eventually_all.2 fun j => diffExp.eventually_ge_atTop (ρ+lam*(D.lengthA j/(4*ρ)+1/2))
  obtain ⟨m,hm0,hm1,hm2Aux⟩:= ((eventually_gt_atTop 0).and (h1.and (logPos13 hρ))).exists
  choose d hd using fun j => hm2Aux ((lam-κ)*D.γ j/D.lengthA j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.hValueNonneg_12 j)) (hD.valuePos_39 j).le)
  exact ⟨m,hm0,hm1,d,hd⟩
section inlGtEqX
variable {n:ℕ} (u:B → (Fin n → Z × FrameH) → Fin n → W) (θ:B → (Fin n → Z × FrameH) → ℚ)
  (φ:D.J → (∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p) → ℚ) (x₀: ∀ p,Fin n → setoidMem2 D FrameH TrdegOverCondition Dc X p)
/-- 将Real.log化为积 -/
private theorem card38 (A:Type) [Fintype A] (n:ℕ) [inst:Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n*Real.log (Fintype.card A):= by
  rw [Subsingleton.elim inst Pi.instFintype,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
omit [Fintype Z] [Fintype W] [Fintype V] [(v:V) → Fintype (X v)] in
/-- 环化简，把求和化为积 -/
theorem updateInrEqLog: ∑ b,(updateInr u θ φ x₀).sumSmallGt b =
    n*(Real.log (Fintype.card FrameH) * ∑ b,sinA (D.val11 b)+Real.log (Fintype.card TrdegOverCondition) * ∑ j,D.lengthA j):= by
  have h1:Real.log (Fintype.card (updateInr u θ φ x₀).FrameH) = n*Real.log (Fintype.card FrameH):= card38 ..
  have h2:Real.log (Fintype.card (updateInr u θ φ x₀).TrdegOverCondition) = n*Real.log (Fintype.card TrdegOverCondition):= card38 ..
  simp only [SignVal.sumSmallGt,h1,h2,sum_add_distrib, ← mul_sum,sum_fiberwise]
  ring
omit [Fintype B] [Fintype Z] [Fintype W] [Fintype V] [(v:V) → Fintype (X v)] in
/-- 用evalNeTop控制乘κ的积 -/
theorem mulLeInr (hD:D.ValH ε γ₀) {κ:ℝ} (ha: ∀ j,Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card TrdegOverCondition)+(Real.log (Fintype.card FrameH)-κ)*D.γ j/D.lengthA j) (i:D.C) :
    κ*n*D.filterAffMap i ≤ (updateInr u θ φ x₀).evalNeTop i:= by
  have h1:Real.log (Fintype.card (updateInr u θ φ x₀).FrameH) = n*Real.log (Fintype.card FrameH):= card38 ..
  have h2:Real.log (Fintype.card (updateInr u θ φ x₀).TrdegOverCondition) = n*Real.log (Fintype.card TrdegOverCondition):= card38 ..
  have h3: ∀ j,Real.log (Fintype.card ((updateInr u θ φ x₀).Dc j)) = n*Real.log (Fintype.card (Dc j)) :=
    fun j => card38 ..
  simp only [SignVal.evalNeTop,h1,h2,h3,NodePosSigma.filterAffMap,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4:= mul_le_mul_of_nonneg_left (ha j) (hD.valuePos_39 j).le
  rw [mul_add,mul_div_cancel₀ _ (hD.valuePos_39 j).ne'] at h4
  have h5:= mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:= ℝ) n)
  linarith
end inlGtEqX
omit [DecidableEq V] in
/-- 用Flat.Vleft y控制F.g -/
theorem subtyLeFlat (y:V → EuPl) (V':Type) [Fintype V'] [DecidableEq V'] (y':V' → zGtAdd y) :
    F.g (Subtype.val ∘ y') ≤ Flat.Vleft y:= by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [TensVal.g,F.const _ _ fun u => h.elim u,zero_div]
    exact vleftNonneg y
  · exact (F.vleftBd3 _).trans (vleftBd _ _ fun v => (y' v).2)
/-- 选取n满足有界条件 -/
theorem polyNe3 {T:FamA B Z W V X} {y:V → EuPl} (h0:T ≠ 0) (hy:0 < Flat.Vleft y) (hD:D.ValH ε γ₀)
    (hγ:0 < γ₀) (hR: ∀ b,D.val11 b ⊆ zGtAdd y) {κ e₀:ℝ} (hκ:0 ≤ κ)
    (h: ∀ (t:D.J → Set.Icc (0:ℝ) 1) (ψ:FamNode (zGtAdd y) B (Flat.Vleft y)),
      IntLog F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ →
        e₀+κ*posNode2 D (fun j => t j) ≤ ψ.val T (subsetHull y)) {ε':ℝ} (hε':0 < ε') :
    ∃ n > 0, ∃ t:SignVal D (Fin n → Z) (Fin n → W),t.recA (T.rkEqSm n) ≠ 0 ∧ (∀ i,κ*n*D.filterAffMap i ≤ t.evalNeTop i) ∧
      ∑ b,t.sumSmallGt b+n*(e₀-ε') ≤ F.val (labT (t.recA (T.rkEqSm n)) (D.elimPos2 y)):= by
  have hc:Convex ℝ (zGtAdd y):= convex_convexHull _ _
  obtain ⟨v₀⟩:Nonempty V:= by
    by_contra hV
    have:= not_nonempty_iff.1 hV
    exact hy.ne' ((vleft2 y (fun _:V => 0) (by simp only [Set.range_eq_empty])).trans (vleftEqZero 0))
  obtain ⟨l₀,hl₀⟩:= addEqSym F hD hc hR hγ hy T (subsetHull y) hκ (by positivity:0 < ε'/3) h
  have diffExp:= Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:= ℝ))
  obtain ⟨l,hAlgNeZero,hl1Aux,hl2Aux⟩ :=
    ((eventually_gt_atTop 0).and ((diffExp.eventually_ge_atTop κ).and (diffExp.eventually_ge_atTop l₀))).exists
  replace hl1Aux:κ ≤ Real.log l:= hl1Aux
  replace hl2Aux:l₀ ≤ Real.log l:= hl2Aux
  have hsum:0 ≤ ∑ j,(D.lengthA j+Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.valuePos_39 j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ,hρ,hLog22⟩: ∃ ρ > 0,ρ * ∑ j,(D.lengthA j+Real.log l) ≤ ε'/3:= by
    refine ⟨ε'/3/(∑ j,(D.lengthA j+Real.log l)+1),by positivity, ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m,hm0,hm,d,hd⟩:= logBd10 hD hl1Aux hρ
  have:NeZero l:= ⟨hAlgNeZero.ne'⟩
  have:NeZero m:= ⟨hm0.ne'⟩
  have: ∀ j,NeZero (d j):= fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ,hψ,hle⟩:= inlLeS F.toTensVal Subtype.val hy (subtyLeFlat F y) (subsetHull y v₀)
    (schemeNeZero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (elimPos3 hD hc hR (subsetHull y)) id)
    (Real.log l * ∑ b,sinA (D.val11 b)+Real.log m * ∑ j,D.lengthA j+(e₀-ε')) fun n u θ φ hn hφ hNeA => by
      obtain ⟨x₀,hx₀⟩:= Function.ne_iff.1 hNeA
      have heq:= schemeEqInr T (elimPos3 hD hc hR (subsetHull y)) u θ hφ x₀
      have hact:(updateInr u θ φ x₀).recA (T.rkEqSm n) ≠ 0:= fun h => hx₀ (by rw [heq,h]; rfl)
      have h1:= hcon n hn _ hact (mulLeInr u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toTensVal.valNonnegNeIffLe Sum.inl _ _ (fun _ _ => 1) (inlUpdateInr u θ φ x₀)
        (fun z => by rw [prod_const_one,one_mul,heq]) _).trans ?_
      rw [updateInrEqLog,Fintype.card_fin,Fintype.card_fin, ← mul_add] at h1
      have hplAux:= subtyId6 hD hc hR (subsetHull y)
      exact (congrArg (fun p => F.val (labT _ p)) hplAux).trans_le h1.le
  obtain ⟨t,ht⟩:= iccLeAt F hD hc hR (FrameH:= Fin l) (TrdegOverCondition:= Fin m) (Dc:= fun j => Fin (d j)) hy h0
    (subsetHull y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) hl1Aux hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ':(ψ.comapSm Sum.inl).StrictDer F.toTensVal Subtype.val id:= fun S y' => hψ S y'
  have h1:= hl₀ t _ hψ'
  have h2:= mul_le_mul_of_nonneg_right hl2Aux (sum_nonneg fun b (_:b ∈ univ) => valNonneg65 F hD hc hR hγ hψ' t b)
  linarith
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 将rkEqSm写作T.rkEqSm值 -/
theorem equiv7 (T:FamA B Z W V X) (n q:ℕ) (z:B → Fin n → Fin q → Z) (w:B → Fin n → Fin q → W)
    (x: ∀ v,Fin n → Fin q → X v):(T.rkEqSm q).rkEqSm n z w x = T.rkEqSm (n*q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2:= by
  simp only [FamA.rkEqSm]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 素数泛函中T.rkEqSm n非零 -/
theorem valNeZero219 {T:FamA B Z W V X} (h0:T ≠ 0) (n:ℕ):T.rkEqSm n ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  exact fun h => valNeZero8 hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)
end APF.FlatR.UnusedHull
end
end

/- P.M55688 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V A:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] [Fintype A] [DecidableEq A]
/-- 选取N满足t.recA -/
theorem polyNe6 (F:Flat) {T:FamA B Z W V X} {y:V → EuPl} (h0:T ≠ 0) (hy:0 < Flat.Vleft y)
    {D:NodePosSigma B} {ε γ₀:ℝ} (hD:D.ValH ε γ₀) (hγ:0 < γ₀) (hR: ∀ b,D.val11 b ⊆ zGtAdd y) {κ e₀:ℝ}
    (hκ:0 ≤ κ) (h: ∀ t:D.J → ℝ,(∀ j,t j ∈ Set.Icc (0:ℝ) 1) →
      e₀+κ * ∑ b,(sinA (D.val11 b)-sinA (D.posNode t b)) ≤ poly2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε':ℝ} (hε':0 < ε') (q:ℕ) (hq:0 < q) :
    ∃ N > 0,q ∣ N ∧ ∃ t:SignVal D (Fin N → Z) (Fin N → W),t.recA (T.rkEqSm N) ≠ 0 ∧
      (∀ i,κ*N*D.filterAffMap i ≤ t.evalNeTop i) ∧
      ∑ b,t.sumSmallGt b+N*(e₀-ε') ≤ F.val (labT (t.recA (T.rkEqSm N)) (D.elimPos2 y)):= by
  have hq':(0:ℝ) < q:= by exact_mod_cast hq
  obtain ⟨n,hn,t,hNeA,hs,hvAux⟩:= UnusedHull.polyNe3 F (UnusedHull.valNeZero219 h0 q) hy hD hγ hR
    (κ:= q*κ) (e₀:= q*e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow,mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (polyBd20 F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t',h1,h2,hres⟩:= UnusedHull.exInlInr t (S:= (T.rkEqSm q).rkEqSm n) (T:= T.rkEqSm (n*q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (UnusedHull.equiv7 T n q)
  refine ⟨n*q,mul_pos hn hq,dvd_mul_left q n,t',hres.lamNeZero hNeA,fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (hvAux.trans (F.toTensVal.rkBd hres _))
    simp only [h1]
    push_cast
    ring
end APF.FlatR
end
end

/- P.M36396 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.IsCompactMin
variable {B Z W V A Z' W':Type} {X X':V → Type}
/-- 素数泛函中T.rkEqSm n非零 -/
theorem valNeZero8 {T:FamA B Z W V X} (h0:T ≠ 0) (n:ℕ):T.rkEqSm n ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)
/-- 素数泛函中S.kronMapEqTr非零 -/
theorem valNeZero9 {S:FamA B Z W V X} {T:FamA B Z' W' V X'} (hS:S ≠ 0) (hT:T ≠ 0):S.kronMapEqTr T ≠ 0:= by
  obtain ⟨z,hz⟩:= Function.ne_iff.1 hS
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hw
  obtain ⟨z',hz'⟩:= Function.ne_iff.1 hT
  obtain ⟨w',hw'⟩:= Function.ne_iff.1 hz'
  obtain ⟨x',hx'⟩:= Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b,z' b)) (fun b => (w b,w' b)) fun v => (x v,x' v))
variable [Fintype B] [DecidableEq B] [Fintype Z]
/-- 选取u满足θ -/
theorem valNeZero165 {T:FamA B Z W V X} (h0:T ≠ 0) :
    ∃ u θ,(∀ b z,θ b z = 0 ∨ θ b z = 1) ∧ T.fderivEqMul u θ ≠ 0:= by
  classical
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h0
  obtain ⟨w,hw⟩:= Function.ne_iff.1 hz
  refine ⟨fun b _ => w b,fun b z' => if z' = z b then 1 else 0,fun b z' => ?_,fun h => hw ?_⟩
  · by_cases e:z' = z b <;> simp [e]
  · funext x
    simpa [FamA.fderivEqMul,Fintype.prod_boole, ← funext_iff] using congrFun h x
/-- 逐分支定义zMod8 -/
def zMod8 (X:V → Type) (Z W A:Type) (n:ℕ): ∀ p,(Fin n → setoidMem X (fun _:A => Z × W) p) →
    setoidMem (fun v => Fin n → X v) (fun _:A => (Fin n → Z) × (Fin n → W)) p
  | .inl _,x => x
  | .inr _,x => (fun i => (x i).1,fun i => (x i).2)
variable [Fintype W]
/-- 逐点，把tensPow化为inrNode -/
theorem nodeE2 (T:FamA B Z W V X) (node:A → B) (n:ℕ) (x: ∀ p,Fin n → setoidMem X (fun _:A => Z × W) p) :
    tensPow n (T.inrNode node) x = (T.rkEqSm n).inrNode node fun p => zMod8 X Z W A n p (x p):= by
  classical
  simp only [tensPow,FamA.inrNode]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_,fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)
variable [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [Fintype A] [DecidableEq A]
/-- 用F.val控制乘n的积 -/
theorem polyBd22 (F:Flat) (T:FamA B Z W V X) (node:A → B) (n:ℕ) (y:V ⊕ A → EuPl) :
    n*F.val (labT (T.inrNode node) y) ≤ F.val (labT ((T.rkEqSm n).inrNode node) y) :=
  F.pow (T.inrNode node) y n ▸ F.rkBd (RatTens.sub' (zMod8 X Z W A n) (nodeE2 T node n)) y
section expIdentityMemSubmoduleZMod
variable {D:NodePosSigma B} {ε γ₀:ℝ}
omit [Fintype B] [DecidableEq B] in
/-- 推出(D.val11 b).Finite -/
theorem toFinIm (D:NodePosSigma B) (b:B):(D.val11 b).Finite:= (Set.toFinite _).image _
omit [Fintype B] [DecidableEq B] in
/-- 推出(D.posNode t b).Finite -/
theorem posNode3 (D:NodePosSigma B) (t:D.J → ℝ) (b:B):(D.posNode t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)
omit [Fintype B] in
/-- 按定义得(D.val11 b).Nonempty -/
theorem isLeftE (hD:D.ValH ε γ₀) (b:B):(D.val11 b).Nonempty :=
  let ⟨a,ha⟩:= hD.gEqInl b
  ⟨_,a,ha,rfl⟩
omit [Fintype B] in
/-- 分情形得(D.posNode t b).Nonempty -/
theorem posNode4 (hD:D.ValH ε γ₀) (hγ:0 < γ₀) (t:D.J → ℝ) (b:B):(D.posNode t b).Nonempty:= by
  obtain ⟨a,ha⟩:= hD.gEqInl b
  rcases hc:D.optionA a with _ | i
  · exact ⟨_, .inl ⟨a,⟨ha,hc⟩,rfl⟩⟩
  obtain ⟨j,hj, -⟩:= exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.hLe_35 i)).ne'
  refine ⟨_, .inr ⟨j, ?_,rfl⟩⟩
  exact (hD.hNodeE _ _ (hD.hOptionE j)).trans <| (mem_filter.1 hj).2 ▸ (hD.hNodeE a i hc).symm.trans ha
omit [Fintype B] in
/-- D.posNode包含于convexHull -/
theorem posHull (hD:D.ValH ε γ₀) {t:D.J → ℝ} (ht: ∀ j,t j ∈ Set.Icc (0:ℝ) 1) (b:B) :
    D.posNode t b ⊆ convexHull ℝ (D.val11 b):= by
  rintro _ (⟨a,ha,rfl⟩ | ⟨j,rfl,rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a,ha.1,rfl⟩
  · have hk:D.pos (D.submatEqMul j) ∈ D.val11 (D.nodeDist j):= ⟨_,rfl,rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.rMem j) (ht j)
omit [Fintype B] [DecidableEq B] in
/-- 构造IsCptConvexCond所需见证 -/
theorem convexInc {R:Set EuPl} {K S:B → Set EuPl} (hK:IsCptConvexCond R K) (hfin: ∀ b,(S b).Finite)
    (hNeA: ∀ b,(S b).Nonempty) (hS: ∀ b,S b ⊆ K b) :
    IsCptConvexCond R (fun b => convexHull ℝ (S b)) ∧ ∀ b,convexHull ℝ (S b) ⊆ K b :=
  have hsub:= fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(hNeA b).convexHull,(hfin b).isCompact_convexHull ℝ,convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩,hsub⟩
omit [Fintype B] [DecidableEq V] in
/-- 用Flat.Vleft y控制Flat.Vleft -/
theorem flatBd2 (hD:D.ValH ε γ₀) {y:V → EuPl} (hR: ∀ b,D.val11 b ⊆ zGtAdd y) :
    Flat.Vleft (D.elimPos2 y) ≤ Flat.Vleft y:= by
  refine vleftBd _ _ ?_
  rintro (v | a | j | j)
  · exact (subsetHull y v).2
  · exact hR _ ⟨a,rfl,rfl⟩
  · exact hR _ ⟨D.submatEqMul j,rfl,rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.rMem j)
end expIdentityMemSubmoduleZMod
end APF.FlatR.IsCompactMin
end
end

/- P.M59660 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.IsCompactMin
variable {B Z W V:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] (F:Flat) {T:FamA B Z W V X} {y:V → EuPl}
  (h0:T ≠ 0) (hy:0 < Flat.Vleft y) {D:NodePosSigma B} {ε γ₀:ℝ} (hD:D.ValH ε γ₀)
include h0 hy hD
/-- 构造NodePoly所需见证 -/
theorem nodeGt (hR: ∀ b,D.val11 b ⊆ zGtAdd y) (N n:ℕ) :
    NodePoly F.toTensVal ((T.rkEqSm N).kronMapEqTr (T.rkEqSm n)) y D.node D.pos
      ((N+n)*poly2 F T y fun b => convexHull ℝ (D.val11 b)) fun b => sinA (D.val11 b):= by
  have hP:IsCptConvexCond (zGtAdd y) fun b => convexHull ℝ (D.val11 b):= fun b =>
    ⟨(isLeftE hD b).convexHull,(toFinIm D b).isCompact_convexHull ℝ,convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ,hψ,hvalAux⟩:= exMatIsUnit F h0 hy hP
  have hmem: ∀ a,D.pos a ∈ D.val11 (D.node a):= fun a => ⟨a,rfl,rfl⟩
  have h:= hψ.subtyGt F hy (valNeZero9 (valNeZero8 h0 N) (valNeZero8 h0 n)) (subsetHull y) D.node
    (fun a => ⟨D.pos a,hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (valNeZero8 h0 N) (valNeZero8 h0 n),ψ.pow,ψ.pow,hvalAux, ← add_mul] at h
  simpa only [convexHullE (toFinIm D _).isBounded] using! h
/-- 用poly2控制和式 -/
theorem polyBd49 (hγ:0 < γ₀) {K:B → Set EuPl} (hK:IsCptConvexCond (zGtAdd y) K) (algMap152: ∀ b,D.val11 b ⊆ K b)
    {δ θ κ:ℝ} (hδ:0 ≤ δ) (hκ:0 ≤ κ) (sin6:κ * ∑ b,sinA (K b) ≤ θ)
    (hθ: ∀ K':B → Set EuPl,IsCptConvexCond (zGtAdd y) K' → (∀ b,K' b ⊆ K b) → δ ≤ ∑ b,(sinA (K b)-sinA (K' b)) →
      poly2 F T y K+θ ≤ poly2 F T y K') (t:D.J → ℝ) (ht: ∀ j,t j ∈ Set.Icc (0:ℝ) 1) :
    poly2 F T y K-κ*δ+κ * ∑ b,(sinA (D.val11 b)-sinA (D.posNode t b)) ≤
      poly2 F T y fun b => convexHull ℝ (D.posNode t b):= by
  obtain ⟨hX,uniformPoints_20⟩:= convexInc hK (posNode3 D t) (posNode4 hD hγ t) fun b =>
    (posHull hD ht b).trans (convexHull_min (algMap152 b) (hK b).2.2.1)
  have hdefAux: ∑ b,(sinA (D.val11 b)-sinA (D.posNode t b)) ≤ ∑ b,(sinA (K b)-sinA (convexHull ℝ (D.posNode t b))) :=
    sum_le_sum fun b _ => by
      rw [convexHullE (posNode3 D t b).isBounded]
      linarith [eqEmptyNonnegLe (algMap152 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b,(sinA (K b)-sinA (convexHull ℝ (D.posNode t b)))) with hle | hle
  · have hallAux: ∑ b,(sinA (K b)-sinA (convexHull ℝ (D.posNode t b))) ≤ ∑ b,sinA (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (valNonneg37 (hX b).2.1.isBounded)
    linarith [hθ _ hX uniformPoints_20 hle,mul_le_mul_of_nonneg_left (hdefAux.trans hallAux) hκ,mul_nonneg hκ hδ]
  · linarith [polyBd12 F h0 hy hX hK uniformPoints_20,mul_le_mul_of_nonneg_left (hdefAux.trans hle) hκ]
/-- 用基数控制和 -/
theorem addLePoly [Nonempty V] (hγ:0 < γ₀) (hR: ∀ b,D.val11 b ⊆ zGtAdd y) {s κ e₀:ℝ} {q:ℕ}
    (hq:0 < q) (hκ:0 ≤ κ) (flatVleft_3:Flat.Vleft y*Real.log (Fintype.card Z) ≤ κ*q*γ₀)
    (hs:s+(∑ b,sinA (D.val11 b))*Real.log (Fintype.card W) ≤
      F.val (labT (T.inrNode D.node) (Sum.elim y D.pos)))
    (he: ∀ t:D.J → ℝ,(∀ j,t j ∈ Set.Icc (0:ℝ) 1) →
      e₀+κ * ∑ b,(sinA (D.val11 b)-sinA (D.posNode t b)) ≤ poly2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε':ℝ} (hε':0 < ε') :
    s+q*(e₀-ε') ≤ (q+1)*(poly2 F T y fun b => convexHull ℝ (D.val11 b)) +
      (1+Fintype.card B)*ε*Real.log (Fintype.card Z):= by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r,hr⟩:= exists_nat_gt (max 0 (Fintype.card D.C*(Flat.Vleft y*Real.log 2)/η))
  obtain ⟨N,hN,⟨m,rfl⟩,t,hact,hUnpairPair,hvalAux⟩:= polyNe6 F h0 hy hD hγ hR hκ he hε' (q*r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n,hn⟩: ∃ n,n = r*m:= ⟨_,rfl⟩
  have hNBd4:((q*r*m:ℕ):ℝ) = q*n:= by rw [hn,mul_assoc,Nat.cast_mul]
  have hrn:(r:ℝ) ≤ n:= by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have hn0Aux:(0:ℝ) < n:= ((le_max_left _ _).trans_lt hr).trans_le hrn
  have diffExp: ∀ (L:Type) [Fintype L],Real.log (Fintype.card (Fin n → L)) = n*Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  have hDistEqHcover:= polyLeLog F hD (T.rkEqSm (q*r*m)) (T.rkEqSm n) (valNeZero8 h0 n) y (flatBd2 hD hR) t hact
    (nodeGt F h0 hy hD hR _ n) fun i => le_trans (by
      rw [diffExp,hNBd4]
      have h1:= mul_le_mul_of_nonneg_left flatVleft_3 hn0Aux.le
      have h2:= mul_le_mul_of_nonneg_left (hD.hLe_35 i) (by positivity:0 ≤ κ*(q*n))
      linarith) (hUnpairPair i)
  have hElim3:= (mul_le_mul_of_nonneg_left hs hn0Aux.le).trans (polyBd22 F T D.node n _)
  have existsSmall:Fintype.card D.C*(Flat.Vleft y*Real.log 2) ≤ n*η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [diffExp,diffExp,hNBd4] at hDistEqHcover
  rw [hNBd4] at hvalAux
  refine le_of_mul_le_mul_left ?_ hn0Aux
  linarith
omit hD in
/-- 清分母时用poly2控制s -/
theorem sLePoly [Nonempty V] {s:ℝ}
    (h: ∀ (A:Type) [Fintype A] [DecidableEq A] (node:A → B) (pos:A → EuPl),Function.Surjective node →
      s+(∑ b,sinA (reduceOrder node pos b))*Real.log (Fintype.card W) ≤
        F.val (labT (T.inrNode node) (Sum.elim y pos))):s ≤ poly2 F T y fun _ => zGtAdd y:= by
  obtain ⟨K,hK,hE,hθ⟩:= polyBd18 F h0 hy
  have hZImpl:= Real.log_natCast_nonneg (Fintype.card Z)
  suffices main: ∀ ε > 0,s ≤ poly2 F T y K+ε*(2+(1+Fintype.card B)*Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc:0 < 2+(1+Fintype.card B)*Real.log (Fintype.card Z):= by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀,hγ,hConvexHull⟩:= valVal K (fun b => ⟨(hK b).1,(hK b).2.1,(hK b).2.2.1⟩) hε
  obtain ⟨c,hc,hSBd12⟩: ∃ c > 0,c*γ₀ = Flat.Vleft y*(1+Real.log (Fintype.card Z)) :=
    ⟨_,by positivity,div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ,hValuePos_26,hθ⟩:= hθ (ε/c) (div_pos hε hc)
  obtain ⟨q,hq⟩:= exists_nat_gt (max 0 (c*(∑ b,sinA (K b))/θ))
  have hq0Aux:(0:ℝ) < q:= (le_max_left _ _).trans_lt hq
  have sin6:c/q * ∑ b,sinA (K b) ≤ θ:= by
    rw [div_mul_eq_mul_div,div_le_iff₀' hq0Aux]
    exact (div_le_iff₀ hValuePos_26).1 ((le_max_right _ _).trans hq.le)
  have hε':0 < ε/(2*q+1):= by positivity
  obtain ⟨S,hS,hCoeff17⟩:= polyBd21 F h0 hy hK hε'
  obtain ⟨D,hD,num5⟩:= hConvexHull S fun b => (hS b).2
  have hΦ:= (polyBd12 F h0 hy
    (convexInc hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (convexInc hK (toFinIm D) (isLeftE hD) fun b => (num5 b).2).1
    fun b => convexHull_mono (num5 b).1).trans hCoeff17
  have hDistEqHcover:= addLePoly F h0 hy hD hγ (fun b => (num5 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 hq0Aux)
    (div_pos hc hq0Aux).le (by rw [div_mul_cancel₀ c hq0Aux.ne',hSBd12]; linarith) (h D.A D.node D.pos hD.gEqInl)
    (polyBd49 F h0 hy hD hγ hK (fun b => (num5 b).2) (div_pos hε hc).le (div_pos hc hq0Aux).le sin6 hθ) hε'
  have h1:q*(c/q*(ε/c)) = ε:= by field_simp
  have h2:= mul_div_cancel₀ ε (by positivity:(2*q+1:ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity:(0:ℝ) ≤ q+1)]
end APF.FlatR.IsCompactMin
end
end

/- P.M01965 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V A:Type} {X:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v,Fintype (X v)] [Fintype A] [DecidableEq A]
/-- 选取ν满足θ -/
theorem liE (F:Flat) [Nonempty V] {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → EuPl) (s:ℝ)
    (h: ∀ (A:Type) [Fintype A] [DecidableEq A] (node:A → B) (pos:A → EuPl),Function.Surjective node →
      s+(∑ b,sinA (reduceOrder node pos b))*Real.log (Fintype.card W) ≤
        F.val (labT (T.inrNode node) (Sum.elim y pos)))
    {ε:ℝ} (hε:0 < ε): ∃ ν > 0, ∃ u θ,(∀ b z,θ b z = 0 ∨ θ b z = 1) ∧ (T.rkEqSm ν).fderivEqMul u θ ≠ 0 ∧
      ν*(s-ε) ≤ F.val (labT ((T.rkEqSm ν).fderivEqMul u θ) y):= by
  rcases (vleftNonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν,hν,u,θ,hθ,hNeA,hvalAux⟩:= polyNe2 F h0 hy hε
    refine ⟨ν,hν,u,θ,hθ,hNeA,le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) hvalAux⟩
    linarith [IsCompactMin.sLePoly F h0 hy h]
  obtain ⟨p,rfl⟩: ∃ p,y = fun _ => p:= by
    refine ⟨y (Classical.arbitrary V),funext fun v => dist_le_zero.1 ?_⟩
    rw [hy,vleftEqRange]
    exact distBd47 (Set.finite_range y).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩
  have hs:= h B id (fun _ => p) Function.surjective_id
  have hReduceOrderEqRange: ∀ b:B,reduceOrder id (fun _ => p) b = {p}:= fun b =>
    Set.Nonempty.image_const (s:= {a | id a = b}) ⟨b,rfl⟩ p
  rw [F.const _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [hReduceOrderEqRange,valEqZero55,sum_const_zero,zero_mul,add_zero] at hs
  obtain ⟨u,θ,hθ,hNeA⟩:= IsCompactMin.valNeZero165 (IsCompactMin.valNeZero8 h0 1)
  exact ⟨1,one_pos,u,θ,hθ,hNeA,le_trans (by simp only [Nat.cast_one]; linarith) (F.valNonneg3 _)⟩
end APF.FlatR
end
end

/- P.M43905 -/
section
open scoped NNReal
noncomputable section
namespace APF.PPM.TripleA
open RMA ResGeo
section BlockCopies
variable {Γ Δ:Type}
/-- 用congrArg推出Indep -/
private theorem indepGt16 {Z:MSS → Γ} {arRoth:ℕ → MSS → Δ} {g:ℕ → MixRen} (h:SmRight Z arRoth g) (N:ℕ) :
    Indep (fun ω (l:Fin (N+1)) => arRoth l ω) Z:= by
  induction N with
  | zero => exact (DependsA.indep14 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last:Indep (arRoth (N+1)) (pairV (fun ω (l:Fin (N+1)) => arRoth l ω) Z) :=
      (h.ind (N+1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.elimA ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense] [Fintype Δ]
/-- 比较radius第1参数的影响 -/
theorem distLeMulNNRealLe {Z:MSS → Γ} {e:MSS → Δ} (he:LocU e) (ind:Indep e Z) {Ξ x a b:W.M.F} (powerSeriesCoeff_13:StabFix Z Ξ)
    (hx:StabFix (pairV Z e) x) (hN:IsPolar a) (ha:StabFix e a) (hb:StabFix Z b) (opTgt:IsAsymptotic Ξ x (APF.RMA.box a b))
    (topA: ∀ {Θ:Type} (V:MSS → Θ),Indep V Z →
      ∃ hyA2,L2F.IsOpp Ξ hyA2 ∧ L2F.stepCan Ξ hyA2 b ∧ ∀ y,StabFix V y → L2F.stepCan Ξ hyA2 y):radius (stabProj Z x) ≤ radius b:= by
  obtain ⟨arRoth,g,rfl,hArAddGt⟩:= InjNat.addGt11 he ind
  have hKeep:= (distLeTendsto hArAddGt hx).2
  have hMono41:= (distLeTendsto hArAddGt (InjNat.smMatGt (ha.mono (DependsA.smInj2 Z _)) (hb.mono (DependsA.smInj Z _)))).2
  rw [projMatEq ind (DependsA.smInjSm Z) hN ha hb,InjNat.vId5 hb] at hMono41
  have d3:= IsDnsEqv2.powBd89 (Ξ:= Ξ) hKeep hMono41 fun N => by
    obtain ⟨hyA2,submoduleMatrix_218,hKeepTop,keep⟩:= topA _ (indepGt16 hArAddGt N)
    refine ⟨Ξ,hyA2,submoduleMatrix_218,fun i hi => ⟨?_, ?_⟩,le_rfl⟩
    · rw [isoWithEq,hb _ (hArAddGt.keep i)]
      refine (LevelLift.evalIffSmul submoduleMatrix_218).box _ (keep _ ?_) _ hKeepTop
      exact (hArAddGt.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i,Nat.lt_succ_of_le hi⟩
    · rw [IsAsymptotic, ← powerSeriesCoeff_13 _ (hArAddGt.keep i),IsDnsEqv2.smulRootEq]
      exact opTgt
  exact (pow_le_pow_iff_left₀ (valNN _) (valNN _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end BlockCopies
section Top
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {j:ℕ} {L:MSS → ZMod (p^(j+1))}
/-- 由单调性验证Indep -/
theorem indepMod3 (hL:LocU L):Indep (digitAt p j ∘ L) (lowDigits p j ∘ L) :=
  (IndepIsDns.indepZMod hL (s:= {j}) (t:= Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (IndepIsDns.zMod134 (by simp))
    (IndepIsDns.zMod46 fun _ _ e => (IndepIsDns.polyIffMod j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))
/-- 用congrArg推出DetBy -/
theorem polyMod2 (L:MSS → ZMod (p^(j+1))):DetBy L (pairV (lowDigits p j ∘ L) (digitAt p j ∘ L)) :=
  fun _ _ e => IndepIsDns.xEqY10 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (IndepIsDns.polyIffMod j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e
/-- 用congrArg推出StabFix -/
theorem smPoly2 (hL:LocU L):StabFix (lowDigits p j ∘ L) (truncSum W (j+1) L) :=
  (smMatCl _).1.spanA fun i hi => (smMat3 (hL.1.comp _)).mono fun ω ω' e => by
    have le:= Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply,Function.comp_apply, ← poly5 le j.le_succ, ← poly5 le j.le_succ (L ω')]
    exact congrArg _ e
variable [W.IsDense] {γ:ℕ → ℝ → ℝ≥0}
/-- 逐点，把digitFil化为APF.RMA.box -/
theorem addEqIndicator (hγ: ∀ i,IsBddWt p (γ i)) (hL:LocU L) :
    digitFil D (j+1) γ L = (APF.RMA.box (D.wtFilt (γ j) (digitAt p j ∘ L)) (digitFil D j γ (lowDigits p j ∘ L))):= by
  obtain ⟨𝒦,flat,mem, -⟩:= D.flat (IndepIsDns.zModGt hL)
  rw [digitFil,IndepIsDns.span22 flat fun i hi => mem _ ⟨i,hi⟩ (hγ i),boxMidEqL]
  refine congrArg _ (LevelLift.spanE fun i hi => congrArg _ (funext fun ω => ?_))
  exact (zModE7 (Finset.mem_range.1 hi) j.le_succ _).symm
/-- 选取hyA2满足L2F.stepCan -/
theorem lamEqRk (hγ: ∀ i,IsBddWt p (γ i)) (hL:LocU L) {Θ:Type} (V:MSS → Θ)
    (hV:Indep V (lowDigits p j ∘ L)): ∃ hyA2,L2F.IsOpp (truncSum W (j+1) L) hyA2 ∧
      L2F.stepCan (truncSum W (j+1) L) hyA2 (digitFil D j γ (lowDigits p j ∘ L)) ∧ ∀ y,StabFix V y → L2F.stepCan (truncSum W (j+1) L) hyA2 y:= by
  obtain ⟨e,he,ind⟩:= isRatLeSqrt (ZMod p) (hV.2.1.evalEqZero hV.1)
  obtain ⟨g,move,keep⟩:= DependsA.algNumsEqConj (IndepIsDns.zMod17 hL j.lt_succ_self) he (indepMod3 hL) (DependsA.indep14 ind)
  have hL':= hL.locA g
  have low:lowDigits p j ∘ moveVar g L = lowDigits p j ∘ L:= keep
  have top:digitAt p j ∘ moveVar g L = e:= move
  have hIndepEqInd:Indep (moveVar g L) V:= (ind.elimA hV.symm).1.mono
    (fun _ _ e => polyMod2 (moveVar g L) _ _ (by rw [low,top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B,hB,off⟩:= hL'.rangeE hIndepEqInd
  obtain ⟨topA, -, -, comapBdL,hSmTop⟩:= matRange (D:= D) hL' hB
  have statement_eq_proof_type:truncSum W (j+1) (moveVar g L) = truncSum W (j+1) L:= by
    rw [← eqvMat _ g L hL,smPoly2 hL g keep]
  rw [statement_eq_proof_type] at topA comapBdL hSmTop
  refine ⟨_,topA, ?_,fun y hy => hSmTop y (hy.exMvPEval off)⟩
  have up:digitFil D j γ (lowDigits p j ∘ moveVar g L) = _:= spanRangeE5 j.le_succ hγ hL'
  rw [← low,up]
  refine comapBdL _ fun i => ?_
  split_ifs
  exacts [hγ i,IsBddWt.const 0]
/-- 比较radius第1参数的影响 -/
theorem polyIdBd2 (hγ: ∀ i,IsBddWt p (γ i)) (hL:LocU L) {x:W.M.F} (hx:StabFix L x)
    (opTgt:IsAsymptotic (truncSum W (j+1) L) x (digitFil D (j+1) γ L)) :
    radius (stabProj (lowDigits p j ∘ L) x) ≤ radius (digitFil D j γ (lowDigits p j ∘ L)):= by
  have top:= IndepIsDns.zMod17 hL j.lt_succ_self
  rw [addEqIndicator hγ hL] at opTgt
  exact distLeMulNNRealLe top (indepMod3 hL) (smPoly2 hL) (hx.mono (polyMod2 L)) ((D.eqvRefl (hγ j)).isCentered _ top)
    ((D.eqv _ (hγ j)).evalEqU top) ((spanRange5 hγ).eqv.evalEqU (hL.comp (polyMod j.le_succ))) opTgt
    (lamEqRk hγ hL)
end Top
end APF.PPM.TripleA
end
end

/- P.M07785 -/
section
open scoped BigOperators
noncomputable section
namespace APF
open RMA
namespace IsCoprimeInt
open AGG BinFm SMS.Sub
/-- 选取矩阵使s*linMat α β e=1 -/
theorem mulEqOne21 {α β:ℤ} (h:IsCoprime α β) (e:ℕ) :
    ∃ s:Matrix (Fin e) (Fin (e+1)) ℤ,s*linMat α β e = 1:= by
  have low:((linMat α β e).submatrix Fin.castSucc id).det = β^e:= by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [linMat]
    · have:(i:ℕ) < j:= hij
      simp [linMat,this.ne,show (i:ℕ) ≠ j+1 by omega]
  have high:((linMat α β e).submatrix Fin.succ id).det = α^e:= by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [linMat]
    · have:(j:ℕ) < i:= hij
      simp [linMat,this.ne',show (i:ℕ)+1 ≠ j by omega]
  obtain ⟨a,b,hab⟩:= h.pow (m:= e) (n:= e)
  have mvPIffEval: ∀ f:Fin e → Fin (e+1), ∃ s:Matrix (Fin e) (Fin (e+1)) ℤ,
      s*linMat α β e = ((linMat α β e).submatrix f id).det • (1:Matrix (Fin e) (Fin e) ℤ):= fun f =>
    ⟨_,(Matrix.mul_assoc (Matrix.adjugate _) (mat76 ℤ f) _).trans (by rw [matEqSubmat,Matrix.adjugate_mul])⟩
  obtain ⟨s,hs⟩:= mvPIffEval Fin.succ
  obtain ⟨s',hs'⟩:= mvPIffEval Fin.castSucc
  refine ⟨a • s+b • s', ?_⟩
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hs,hs',low,high,smul_smul,smul_smul, ← add_smul,hab,
    one_smul]
/-- 改写证积为一 -/
theorem adjugateEqOne {g:Matrix (Fin 2) (Fin 2) ℤ} (hg:g.det = 1) (e:ℕ) :
    symMat g.adjugate e*symMat g e = 1:= by
  rw [← matE16,Matrix.mul_adjugate,hg,one_smul,matEqOne3]
/-- 把matZ化为monomialRow -/
theorem castRHEq (p:ℤ × ℤ) (e:ℕ):matZ ℚ (monomialRow p e) = monomialRow (atTopElim p) e :=
  mat69 (Int.castRingHom ℚ) p e
/-- 把matZ化为linMat -/
theorem castRHEq4 (α β:ℤ) (e:ℕ):matZ ℚ (linMat α β e) = linMat (α:ℚ) β e :=
  mat130 (Int.castRingHom ℚ) α β e
/-- matZ与symMat换序 -/
theorem castRHEq2 (g:Matrix (Fin 2) (Fin 2) ℤ) (e:ℕ):matZ ℚ (symMat g e) = symMat (matZ ℚ g) e :=
  mat35 (Int.castRingHom ℚ) g e
/-- 逐点证arAct属于N.1 -/
theorem arActMem {R:Type} [CommRing R] {M:SMS.{0} R} {ι κ:Type} [Fintype ι] {t:Matrix κ ι R} {x:ι → M.W}
    {N:M.Sub Unit} {i:κ} (h: ∀ j,(t i j • fun _:Unit => x j) ∈ N.1) :
    (fun _:Unit => arAct M.W t x i) ∈ N.1:= by
  have sum:(fun _:Unit => arAct M.W t x i) = ∑ j,t i j • fun _:Unit => x j:= by
    funext
    simp [arEqSum]
  exact sum ▸ N.1.sum_mem fun j _ => h j
/-- 改写得(a*b)•x∈N.1 -/
theorem mulMem7 {R:Type} [CommRing R] {M:SMS.{0} R} {N:M.Sub Unit} {a:R} {x:Unit → M.W}
    (h:a • x ∈ N.1) (b:R):(a*b) • x ∈ N.1:= by
  rw [mul_comm,mul_smul]
  exact N.1.smul_mem b h
/-- 改写证a•x属于N.map -/
theorem matMem9 {R:Type} [CommRing R] {M:SMS.{0} R} {N:M.Sub Unit} {x:Unit → M.W} (h:x ∈ N.1) (a:R) :
    a • x ∈ (N.map (a • (1:Matrix Unit Unit R))).1 :=
  ⟨x,h,by rw [actE,arEqEval]⟩
variable {A:AGG} {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ}
/-- 把E.u v p:ℚ化为E.degNeEval -/
theorem dCastEq (v:Fin k) (p:ℤ × ℤ):(E.u v p:ℚ) = E.degNeEval v (atTopElim p):= by
  simp [SuppDeg.u,Data.degNeEval,E.cast,matZ,atTopElim]
/-- 改写证E.u v p非零 -/
theorem valNeZero23 (hp:E.saMvP (atTopElim p)) (v:Fin k):E.u v p ≠ 0:= fun h =>
  hp.2 v (by rw [← dCastEq,h,Int.cast_zero])
/-- 化简求restrictedKernel的值 -/
theorem addEqEvalNe (hp:E.saMvP (atTopElim p)) (j:ℕ) :
    restrictedKernel (monomialRow p (j+1)) (E.sections (j+1)) = ratIm (linMat p.2 (-p.1) j) (E.sections j):= by
  have off:E.saMvP (((-p.1:ℤ):ℚ), -(p.2:ℚ)):= by
    refine ⟨fun h => hp.1 ?_,fun v h => hp.2 v ?_⟩
    · simpa [atTopElim,Prod.ext_iff] using h
    · simp only [Data.degNeEval,atTopElim,Int.cast_neg] at h ⊢
      linarith
  rw [restrictedKernel,ratIm,castRHEq,smsSub2 hp.1,castRHEq4, ← E.comapSmId5 off j,comapEqSub,inf_comm,
    Int.cast_neg]
  rfl
/-- 把ratIm化为阶梯值 -/
theorem evalNeEqStep (hp:E.saMvP (atTopElim p)) (j:ℕ) :
    ratIm (monomialRow p (j+1)) (E.sections (j+1)) = (E.rHBd (atTopElim p)).step (E.sumR-j):= by
  have idx:E.sectionAt (E.sumR-j) = j+1:= by
    rw [Data.sectionAt,show (E.sumR-j:ℝ) = ((E.sumR-j:ℤ):ℝ) by push_cast; rfl,Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp,ratIm,castRHEq]
  exact congrArg (fun e => (E.sections e).map (monomialRow (atTopElim p) e)) idx.symm
/-- 验证阶梯滤过的IntStep -/
theorem oneInfty (hp:E.saMvP (atTopElim p)):IntStep (E.rHBd (atTopElim p)) E.sumR:= E.stepVarEq hp ▸ E.oneInfty hp.1
/-- 将mom1展开为求和 -/
theorem sum3 (hp:E.saMvP (atTopElim p)):(E.rHBd (atTopElim p)).mom1 = ∑ v,(E.z v).mom1 :=
  E.stepVarEq hp ▸ E.sum3 hp.1
/-- 由sum_nbij'推得iocEqRange2 -/
theorem iocEqRange2 (R:ℕ) (f:ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R:ℤ)) R,f i = ∑ j ∈ Finset.range (2*R),f (R-j):= by
  refine Finset.sum_nbij' (fun i => (R-i).toNat) (fun j => R-j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc,Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R-i:ℤ).toNat,Int.toNat_of_nonneg (by omega)]
    simp
/-- 将有限和化为R+y.mom1 -/
theorem rangeEqAdd {y:A.M.F} {R:ℕ} (hy:IntStep y R) :
    ∑ j ∈ Finset.range (2*R),FMS.rank (y.step (R-j)) = R+y.mom1:= by
  rw [← hy.addEqRange,A.mass,mul_one,add_comm]
/-- 归纳，把二重和化为有限和 -/
theorem range26 (a:ℕ → ℝ) (n:ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,a i = ∑ i ∈ Finset.range n,(n-1-i)*a i:= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n+1-1-n:ℝ) = 0 by ring,zero_mul,add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 逐项，把有限和化为差 -/
theorem rangeEqPow (hp:E.saMvP (atTopElim p)) :
    ∑ j ∈ Finset.range (2*E.sumR),(FMS.rank (E.sections j)-j*FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j))) =
      radius (E.rHBd (atTopElim p))^2-E.sumR^2:= by
  simp only [E.range12 hp.1,E.stepVarEq hp]
  rw [(oneInfty E hp).powEqRk,A.mass,mul_one,add_sub_cancel_left,Finset.sum_sub_distrib,range26,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
/-- 改写证线性组合得|y.mom1|≤R -/
theorem rBd5 {y:A.M.F} {R:ℕ} (hy:IntStep y R): |y.mom1| ≤ R:= by
  have sum:= rangeEqAdd hy
  have low:0 ≤ ∑ j ∈ Finset.range (2*R),FMS.rank (y.step (R-j)) :=
    Finset.sum_nonneg fun _ _ => FMS.valNonneg5 _
  have high:= Finset.sum_le_card_nsmul (Finset.range (2*R)) (fun j => FMS.rank (y.step (R-j))) 1
    fun _ _ => (FMS.powSucc le_top).trans_eq A.mass
  rw [Finset.card_range,nsmul_one,Nat.cast_mul,Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith,by linarith⟩
/-- 推出radius y.negShift≤R -/
theorem rBd2 {y:A.M.F} {R:ℕ} (hy:IntStep y R):radius y.negShift ≤ R:= by
  have hy':= suppMonomialIff.2 hy
  have exComputableCase:y.LowS R:= ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha),hy'.2.2⟩
  have one:totalRank (A.M.Sub Unit) = 1:= A.mass
  exact (L2F.rBd2 one y).trans (exComputableCase.filterLeB R.cast_nonneg one.le)
end IsCoprimeInt
end APF
end
end

/- P.M70478 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace IsCoprimeInt
open AGG BinFm SMS.Sub
variable {A:AGG} (d:ArakDeg A) {p:ℤ × ℤ}
/-- 反证证最大值不小于一 -/
theorem oneLeMax2 (h:IsCoprime p.1 p.2):1 ≤ max p.1.natAbs p.2.natAbs:= by
  by_contra hlt
  have h₁:p.1 = 0:= by omega
  have h₂:p.2 = 0:= by omega
  rw [h₁,h₂] at h
  exact not_isCoprime_zero_zero h
/-- 把ht p化为对数 -/
theorem log15 (h:p.1.natAbs < p.2.natAbs):ht p = Real.log |(p.2:ℝ)| := by
  rw [ht,max_eq_right h.le,Nat.cast_natAbs,Int.cast_abs]
/-- 由单调性验证StepLog2 -/
theorem maxNatAbsA (p:ℤ × ℤ) (j:ℕ) :
    StepLog2 (monomialRow (atTopElim p) (j+1)) (((max p.1.natAbs p.2.natAbs:ℕ):ℝ)^j):= fun _ i => by
  have h₁: |(p.1:ℝ)| ≤ (max p.1.natAbs p.2.natAbs:ℕ):= by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂: |(p.2:ℝ)| ≤ (max p.1.natAbs p.2.natAbs:ℕ):= by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split:j = i+(j+1-1-i):= by omega
  conv_rhs => rw [split,pow_add]
  simp only [monomialRow,atTopElim,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast,abs_mul,abs_pow]
  gcongr
/-- 用和控制d.degSupp -/
theorem degSuppBd (ν:CharZeroInj A) (h:IsCoprime p.1 p.2) {e:ℕ} {S:A.M.Sub (Fin e)} (hS:A.StepGen S) :
    d.degSupp ν (ratIm (linMat p.2 (-p.1) e) S) ≤ d.degSupp ν S-FMS.rank S*ht p+2*lamBinEnt (2*e+1):= by
  obtain ⟨s,hs⟩:= mulEqOne21 h.symm.neg_right e
  have div:= d.addBd22 hS h
  rw [← Int.cast_neg, ← castRHEq4,d.int4 hS,d.intEqDeg ν hs hS] at div
  linarith
/-- 用和控制d.intDefect -/
theorem intLeEvalNe2 (h:IsCoprime p.1 p.2) {j:ℕ} {S:A.M.Sub (Fin (j+1))} (hS:A.StepGen S) :
    d.intDefect S (monomialRow p (j+1)) ≤ j*ht p*FMS.rank (ratIm (monomialRow p (j+1)) S)+2*lamBinEnt (j+2):= by
  have pos:(0:ℝ) < (max p.1.natAbs p.2.natAbs:ℕ):= by exact_mod_cast oneLeMax2 h
  have K:= d.logCardLe hS (pow_pos pos j) (maxNatAbsA p j)
  rw [← castRHEq,d.int4 hS,Real.log_pow,Fintype.card_fin,Fintype.card_unit] at K
  rw [ht]
  linarith
/-- 定义阶梯滤过中的矩阵 -/
def toTowerConstsAux (s:ℚ) (R e:ℕ):Matrix (Fin (2*R+1)) (Fin e) ℚ :=
  fun i j => if (i:ℕ) = 2*R-j then s^(j-2*R) else 0
/-- 分类证转换数域验证StepLog2 -/
theorem absTransLe {s:ℚ} (hs: |s| ≤ 1) (R e:ℕ):StepLog2 (toTowerConstsAux s R e) 1:= fun i j => by
  rw [toTowerConstsAux]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp
/-- 分类时用sub37 z R控制映射 -/
theorem stepBd45 {z:A.M.F} {R:ℕ} (hz:IntStep z R) (s:ℚ) (e:ℕ) :
    (piSp fun j:Fin e => z.step (R-j)).map (toTowerConstsAux s R e) ≤ sub37 z R:= by
  rintro _ ⟨x,hx,rfl⟩
  refine (iffEquiv _ _).2 fun i => arActMem fun j => ?_
  rw [toTowerConstsAux]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j:ℕ) (2*R) with hj | hj
    · rw [h,Nat.cast_sub hj,show ((2*R:ℕ):ℝ)-j-R = R-j by push_cast; ring]
      exact (iffEquiv _ _).1 hx j
    · rw [h,Nat.sub_eq_zero_of_le hj,Nat.cast_zero,zero_sub,hz.2.1]
      exact xMemSub _
  · rw [zero_smul]
    exact Submodule.zero_mem _
/-- 将monomialRow化为数乘 -/
theorem addEqMat4 {a b:ℚ} (ha:a ≠ 0) (hb:b ≠ 0) (R j:ℕ):monomialRow (a,b) (j+1) =
    (b^j*(a/b)^R) • (mat110 (b/a) R*toTowerConstsAux (a/b) R (j+1)):= by
  ext u i
  have hi:(i:ℕ) ≤ j:= Nat.lt_succ_iff.1 i.2
  have hs:a/b ≠ 0:= div_ne_zero ha hb
  have entry:(mat110 (b/a) R*toTowerConstsAux (a/b) R (j+1)) u i = (a/b)^((i:ℤ)-R):= by
    rw [Matrix.mul_apply,Finset.sum_eq_single ⟨2*R-i,by omega⟩
      (fun l _ hl => by rw [toTowerConstsAux,ite_eq_right fun e => hl (Fin.ext e),mul_zero]) (by simp),
      mat110,toTowerConstsAux,ite_eq_left rfl, ← inv_div a b,inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply,entry,smul_eq_mul,mul_assoc, ← zpow_natCast (a/b) R, ← zpow_add₀ hs,add_sub_cancel,
    zpow_natCast,monomialRow,add_tsub_cancel_right,div_pow,pow_sub₀ _ hb hi]
  ring
/-- 用对数控制d.intDefect -/
theorem intLeLog (h₀:p.1 ≠ 0) (h:p.1.natAbs < p.2.natAbs) {z:A.M.F} {R:ℕ} (fin:A.IsFinGenerated z)
    (hz:IntStep z R) {j:ℕ} {S:A.M.Sub (Fin (j+1))} (hS:A.StepGen S)
    (le:S ≤ piSp fun i:Fin (j+1) => z.step (R-i)) :
    d.intDefect S (monomialRow p (j+1)) ≤
      (j*ht p-R*Real.log |((p.2/p.1:ℚ):ℝ)|)*FMS.rank (ratIm (monomialRow p (j+1)) S) +
      d.suppGtLog (sub37 z R) (mat110 (p.2/p.1) R) (ratIm (monomialRow p (j+1)) S)+3*lamBinEnt (2*R+1+(j+1)):= by
  have ha:(p.1:ℚ) ≠ 0:= Int.cast_ne_zero.2 h₀
  have hb:(p.2:ℚ) ≠ 0:= Int.cast_ne_zero.2 (by omega)
  have hs: |(p.1/p.2:ℚ)| ≤ 1:= by
    rw [abs_div,div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs,Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs,Nat.cast_le]
    exact h.le
  have inf:= d.addBd92 (rootSub fin R) hS (t:= mat110 (p.2/p.1) R) (t':= monomialRow (atTopElim p) (j+1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (absTransLe hs R _)
    ((monoE _ le).trans (stepBd45 hz _ _))
    (by rw [← addEqMat4 ha hb,atTopElim,sub_self,comapEqTop]; exact le_top)
  have log:Real.log |((p.2^j*(p.1/p.2)^R:ℚ):ℝ)| =
      j*ht p-R*Real.log |((p.2/p.1:ℚ):ℝ)| := by
    have ha':(p.1:ℝ) ≠ 0:= by exact_mod_cast ha
    have hb':(p.2:ℝ) ≠ 0:= by exact_mod_cast hb
    push_cast
    simp only [log15 h,Real.log_abs,Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow,Real.log_div ha' hb',Real.log_div hb' ha']
    ring
  rw [log, ← castRHEq,d.int4 hS,Fintype.card_fin,Fintype.card_fin] at inf
  linarith
/-- 用piSp控制E.sections -/
theorem stepBd13 {k:ℕ} (E:SuppDeg A k) {v:Fin k} (h:E.exIsFac v = 1) (e:ℕ) :
    E.sections e ≤ piSp fun j:Fin e => (E.z v).step (E.R v-j):= by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← castRHEq2,h,matEqOne3,matZ,Matrix.map_one _ Int.cast_zero Int.cast_one,SMS.Sub.matEqS]
/-- 用对数控制积 -/
theorem logBd9 (R:ℕ):(2*R:ℕ)*(5*lamBinEnt (4*R+1)) ≤ 200*(R:ℝ)^2*Real.log (2*R):= by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h:(1:ℝ) ≤ R:= by exact_mod_cast hR
  have h₁:Real.log (2*(4*R+1)) ≤ 4*Real.log (2*R):= by
    have:(R:ℝ) ≤ R^4:= le_self_pow₀ h (by norm_num)
    calc Real.log (2*(4*R+1)) ≤ Real.log ((2*R)^4):= Real.log_le_log (by positivity) (by linarith)
      _ = 4*Real.log (2*R):= by rw [Real.log_pow]; norm_num
  have h₂:lamBinEnt (4*R+1) ≤ 5*R*(4*Real.log (2*R)):= by
    rw [lamBinEnt,show ((4*R+1:ℕ):ℝ) = 4*R+1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith
end IsCoprimeInt
end APF
end
end

/- P.M38399 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace IsCoprimeInt
open AGG BinFm SMS.Sub CSys
variable {A:AGG} (ℓ:Nat.Primes)
/-- 由单调性估计T的上界 -/
theorem grpLeMul2 {z:A.M.F} (hz:A.IsFinGenerated z) (q:ℕ) (R j:ℝ) :
    (A.pl ℓ).T.scale (j*q) (A.realize ℓ (z.step (R-j))) ≤
      (A.pl ℓ).T.scale (R*q) ((A.pl ℓ).realizeFiltration ((q:ℝ≥0) • z)).pt.1:= by
  have step:z.step (R-j) ≤ ((q:ℝ≥0) • z).step ((R-j)*q):= by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2F.stepEqBot]
    · rw [L2F.stepBd (Nat.cast_ne_zero.2 hq),NNReal.coe_natCast,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem: ∀ S:A.M.Sub Unit,A.realize ℓ S ∈ (A.pl ℓ).T.C Unit:= fun S => (A.isPurerank ℓ S).1.1
  have lub:= ((A.pl ℓ).isLUB_realizeFilt _ (hz.smul q).1).1 ⟨(R-j)*q,rfl⟩
  rw [show j*q = R*q + -((R-j)*q) by ring,CSys.singleEqMul _ _ (mem _),
    monotoneA _ ((A.pl ℓ).T.scaleC _ _ (mem _)) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneA _ (mem _) (mem _)).2 ((A.realize ℓ).mono step)) ?_
  rwa [A.realize_eq_pl]
/-- 用T控制映射 -/
theorem grpLeInt {z:A.M.F} (hz:A.IsFinGenerated z) {u:ℤ} (hu:u ≠ 0) (u':ℤ) (R:ℝ) (e:ℕ) :
    (A.realize ℓ (piSp fun j:Fin e => z.step (R-j))).map (monomialRow (u,u') e) ≤
      (A.pl ℓ).T.scale (R*padicValInt ℓ u) ((A.pl ℓ).realizeFiltration ((padicValInt ℓ u:ℝ≥0) • z)).pt.1:= by
  have:Fact (ℓ:ℕ).Prime:= ⟨ℓ.2⟩
  rintro _ ⟨x,hx,rfl⟩
  refine arActMem (i:= ()) fun j => mulMem7 (a:= u^(j:ℕ)) (grpLeMul2 ℓ hz _ R j ?_) _
  rw [grpEqUniv] at hx
  have coord:(fun _:Unit => x j) ∈ (A.realize ℓ (z.step (R-j))).1 :=
    comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val:((j:ℕ):ℝ)*padicValInt ℓ u = padicValInt ℓ (u^(j:ℕ)):= by
    rw [padicValInt,padicValInt,Int.natAbs_pow,Nat.multiplicity_pow,Nat.cast_mul]
  rw [val, ← A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matMem9 coord _
variable {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ}
/-- 用T控制映射 -/
theorem grpLeInt2 (hp:E.saMvP (atTopElim p)) (v:Fin k) (e:ℕ) :
    (A.realize ℓ (E.sections e)).map (monomialRow p e) ≤ (A.pl ℓ).T.scale (E.R v*padicValInt ℓ (E.u v p))
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ (E.u v p):ℝ≥0) • E.z v)).pt.1:= by
  have le:E.sections e ≤ ratIm (symMat (E.exIsFac v) e) (piSp fun j:Fin e => (E.z v).step (E.R v-j)):= by
    rw [ratIm,castRHEq2, ← E.cast]
    exact iInf_le _ v
  refine (monoE _ ((A.realize ℓ).mono le)).trans ?_
  rw [grpOver3 ℓ (adjugateEqOne (E.one v) e),hIdL,mat38]
  exact grpLeInt ℓ (E.fin v) (valNeZero23 E hp v) _ _ e
/-- 用A.localDefect控制差 -/
theorem padicLeCols (d:ArakDeg A) {ι:Type} [Fintype ι] {t:Matrix Unit ι ℤ} {S:A.M.Sub ι} (hS:A.StepGen S)
    {n:A.X ℓ} {ϑ:ℝ} (h:(A.realize ℓ S).map t ≤ (A.pl ℓ).T.scale ϑ n.pt.1) :
    ϑ*FMS.rank (ratIm t S)-A.grpPrimes ℓ (ratIm t S) n ≤ A.localDefect ℓ t S:= by
  obtain ⟨pure,rk⟩:= A.isPurerank ℓ (ratIm t S)
  have low:= comapNeBd (φ:= 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SMS.Sub.nId _).symm)
    (by rw [neg_zero,sId pure.1]; exact A.map_realize_le ℓ t S) (matNe ℓ (d.summable t S hS))
  have shift:= add30 pure n.pt.2 (-ϑ)
  rw [neg_neg,rk] at shift
  rw [shift,comapNe,(A.pl ℓ).T.rel_eq_zero_of_le (A.map_realize_le ℓ t S),ENNReal.toReal_zero] at low
  rw [grpPrimes,localDefect]
  linarith
/-- 用A.localDefect控制差 -/
theorem padicValBd4 (d:ArakDeg A) (hp:E.saMvP (atTopElim p)) (v:Fin k) (e:ℕ) :
    (E.R v-(E.z v).mom1)*padicValInt ℓ (E.u v p)*FMS.rank (ratIm (monomialRow p e) (E.sections e)) -
      A.grpPrimes ℓ (ratIm (monomialRow p e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p):ℝ≥0) • E.z v)) ≤
    A.localDefect ℓ (monomialRow p e) (E.sections e):= by
  refine padicLeCols ℓ d (finA _ E.fin e) ((grpLeInt2 ℓ E hp v e).trans_eq ?_)
  rw [GeoPlace.negNegStepEq, ← CSys.singleEqMul _ _ ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2),L2F.mul2,NNReal.coe_natCast]
  congr 1
  ring
/-- 用对数控制绝对值 -/
theorem padicLog2 (u:ℤ) (y z:A.M.F) :
    |A.logInt ℓ u y z| ≤ padicValInt ℓ u*Real.log ℓ*(radius z.negShift*radius y.negShift):= by
  have h:= (A.pl ℓ).distBd13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z))
  rw [GeoPlace.dist5,L2F.eqNeSimpEq,val3,NNReal.coe_natCast] at h
  rw [logInt,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)
end IsCoprimeInt
end APF
end
end

/- P.M10547 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace IsCoprimeInt
open AGG BinFm
variable {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ} (ν:CharZeroInj A) {𝔓:Fin k → Finset Nat.Primes}
/-- 逐项时用d.degSupp控制对数 -/
theorem coeffLeCard (hc:IsCoprime p.1 p.2) (hp:E.saMvP (atTopElim p)) (hd:Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν: ∀ v,Disjoint (𝔓 v) ν.supp) (j:ℕ) :
    d.degSupp ν (E.sections (j+1))-d.degSupp ν (E.sections j)+FMS.rank (E.sections j)*ht p-2*lamBinEnt (2*j+1) +
      (∑ v,(E.R v-(E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,padicValInt ℓ (E.u v p)*Real.log ℓ) *
        FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v,Real.log ℓ*A.grpPrimes ℓ ((E.rHBd (atTopElim p)).step (E.sumR-j))
        ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p):ℝ≥0) • E.z v)) -
      d.intDefect (E.sections (j+1)) (monomialRow p (j+1)) ≤ d.degSupp ν ((E.rHBd (atTopElim p)).step (E.sumR-j)):= by
  classical
  have intE:= d.evalNeLeInt ν (monomialRow p (j+1)) (finA _ E.fin (j+1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div:= degSuppBd d ν hc (finA _ E.fin j)
  have tau:= Finset.sum_le_sum fun v (_:v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_:ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (padicValBd4 ℓ E d hp v (j+1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h,addEqEvalNe E hp,evalNeEqStep E hp] at intE
  simp only [evalNeEqStep E hp,mul_sub (Real.log _),Finset.sum_sub_distrib] at tau
  have main:(∑ v,(E.R v-(E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,padicValInt ℓ (E.u v p)*Real.log ℓ) *
      FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j)) = ∑ v, ∑ ℓ ∈ 𝔓 v,Real.log ℓ *
        ((E.R v-(E.z v).mom1)*padicValInt ℓ (E.u v p)*FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j))):= by
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith
/-- 验证和满足d.degSupp -/
theorem infLeHt (hc:IsCoprime p.1 p.2) (hp:E.saMvP (atTopElim p)) (hd:Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν: ∀ v,Disjoint (𝔓 v) ν.supp) (V:ℕ → ℝ)
    (hV: ∀ j < 2*E.sumR,d.intDefect (E.sections (j+1)) (monomialRow p (j+1)) ≤
      j*ht p*FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j))+V j+3*lamBinEnt (4*E.sumR+1)) :
    d.degSupp ν (E.sections (2*E.sumR))+ht p*(radius (E.rHBd (atTopElim p))^2-E.sumR^2) +
      (E.sumR+(E.rHBd (atTopElim p)).mom1) * ∑ v,(E.R v-(E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,padicValInt ℓ (E.u v p)*Real.log ℓ -
      200*E.sumR^2*Real.log (2*E.sumR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v,A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + ∑ j ∈ Finset.range (2*E.sumR),V j -
      d.suppLog ν (E.rHBd (atTopElim p)):= by
  have int:= oneInfty E hp
  set y:= E.rHBd (atTopElim p)
  set L:= ∑ v,(E.R v-(E.z v).mom1) * ∑ ℓ ∈ 𝔓 v,padicValInt ℓ (E.u v p)*Real.log ℓ
  set b:= fun j:ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v,Real.log ℓ*A.grpPrimes ℓ (y.step (E.sumR-j))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p):ℝ≥0) • E.z v)) with hb
  have steps: ∑ j ∈ Finset.range (2*E.sumR),((d.degSupp ν (E.sections (j+1))-d.degSupp ν (E.sections j)) +
      ht p*(FMS.rank (E.sections j)-j*FMS.rank (y.step (E.sumR-j)))+FMS.rank (y.step (E.sumR-j))*L -
      5*lamBinEnt (4*E.sumR+1)) ≤ ∑ j ∈ Finset.range (2*E.sumR),(b j+V j+d.degSupp ν (y.step (E.sumR-j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj:= Finset.mem_range.1 hj
      linarith [coeffLeCard d E ν hc hp hd hν j,hV j hj,monotone4 (show 2*j+1 ≤ 4*E.sumR+1 by omega)]
  have expIdentityMemSubalgebra: ∑ j ∈ Finset.range (2*E.sumR),b j = ∑ v, ∑ ℓ ∈ 𝔓 v,A.logInt ℓ (E.u v p) y (E.z v):= by
    rw [hb,Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [logInt,ioc3 ℓ int _ ((A.pl ℓ).intgIdL _ 0).2.1, ← Finset.mul_sum,
      iocEqRange2 _ fun a => A.grpPrimes ℓ (y.step a) _]
  have height: ∑ j ∈ Finset.range (2*E.sumR),d.degSupp ν (y.step (E.sumR-j)) = -d.suppLog ν y:= by
    rw [d.ioc2 ν (imSubset _ E.fin _) int,neg_neg,iocEqRange2 _ fun a => d.degSupp ν (y.step a)]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib _ fun _ => 5*lamBinEnt _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degSupp ν (E.sections j),SMS.Sub.sId2 (E.sections 0) ⊥, d.subEqZero9,
    rangeEqPow E hp,rangeEqAdd int,expIdentityMemSubalgebra,height,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at steps
  linarith [logBd9 E.sumR]
/-- 用和控制d.intDefect -/
theorem intLeStep (hc:IsCoprime p.1 p.2) (hp:E.saMvP (atTopElim p)) {j:ℕ} (hj:j < 2*E.sumR) :
    d.intDefect (E.sections (j+1)) (monomialRow p (j+1)) ≤
      j*ht p*FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j))+0+3*lamBinEnt (4*E.sumR+1):= by
  have intE:= intLeEvalNe2 d hc (finA _ E.fin (j+1))
  rw [evalNeEqStep E hp] at intE
  linarith [monotone4 (show j+2 ≤ 4*E.sumR+1 by omega),valNonneg22 (4*E.sumR+1)]
/-- 用对数控制d.intDefect -/
theorem intLeStep2 (hp:E.saMvP (atTopElim p)) {v:Fin k} (hvAux:E.exIsFac v = 1) (h:p.1.natAbs < p.2.natAbs) {j:ℕ}
    (hj:j < 2*E.sumR) :
    d.intDefect (E.sections (j+1)) (monomialRow p (j+1)) ≤ j*ht p*FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j)) +
      (d.suppGtLog (sub37 (E.z v) (E.R v)) (mat110 (p.2/p.1) (E.R v)) ((E.rHBd (atTopElim p)).step (E.sumR-j)) -
        FMS.rank ((E.rHBd (atTopElim p)).step (E.sumR-j))*(E.R v*Real.log |((p.2/p.1:ℚ):ℝ)|)) +
      3*lamBinEnt (4*E.sumR+1):= by
  have h₀:p.1 ≠ 0:= by simpa [SuppDeg.u,hvAux] using valNeZero23 E hp v
  have range:E.R v ≤ E.sumR:= Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have intE:= intLeLog d h₀ h (E.fin v) (E.int v) (finA _ E.fin (j+1)) (stepBd13 E hvAux _)
  rw [evalNeEqStep E hp] at intE
  linarith [monotone4 (show 2*E.R v+1+(j+1) ≤ 4*E.sumR+1 by omega)]
/-- 环化简，把对数和化为差 -/
theorem rangeEqLog {y:A.M.F} {R':ℕ} (hy:IntStep y R') (z:A.M.F) (R:ℕ) (x:ℚ) :
    ∑ j ∈ Finset.range (2*R'),(d.suppGtLog (sub37 z R) (mat110 x R) (y.step (R'-j)) -
      FMS.rank (y.step (R'-j))*(R*Real.log |(x:ℝ)|)) =
    d.logBd16 y z R' R x-(R'+y.mom1)*((R-z.mom1)*Real.log |(x:ℝ)|):= by
  rw [ArakDeg.logBd16,iocEqRange2 _ fun a => d.suppGtLog (sub37 z R) (mat110 x R) (y.step a) -
    FMS.rank (y.step a)*(z.mom1*Real.log |(x:ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul,rangeEqAdd hy]
  ring
end IsCoprimeInt
end APF
end
end

/- P.M51952 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
section
namespace ArakDeg
end ArakDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) (C:ℝ)
/-- 以对数和定义padicLog -/
def padicLog (s:Finset Nat.Primes) (u:ℤ):ℝ:= ∑ ℓ ∈ s,padicValInt ℓ u*Real.log ℓ
/-- 用二重和控制和 -/
def ArakDeg.PrimesIsCoprime:Prop :=
  ∀ {k} (E:SuppDeg A k) (p:ℤ × ℤ) (ν:CharZeroInj A) (𝔓:Fin k → Finset Nat.Primes),IsCoprime p.1 p.2 →
    E.saMvP (atTopElim p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v,Disjoint (𝔓 v) ν.supp) →
    (d.degSupp ν (E.sections (2*E.sumR))+ht p*(radius (E.rHBd (atTopElim p))^2-E.sumR^2) +
        (E.sumR+(E.rHBd (atTopElim p)).mom1) * ∑ v,(E.R v-(E.z v).mom1)*padicLog (𝔓 v) (E.u v p) -
        C*E.sumR^2*Real.log (2*E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v,A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v)-d.suppLog ν (E.rHBd (atTopElim p))) ∧
    ∀ v₀,E.exIsFac v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degSupp ν (E.sections (2*E.sumR))+ht p*(radius (E.rHBd (atTopElim p))^2-E.sumR^2) +
        (E.sumR+(E.rHBd (atTopElim p)).mom1)*(∑ v,(E.R v-(E.z v).mom1)*padicLog (𝔓 v) (E.u v p) +
          (E.R v₀-(E.z v₀).mom1)*Real.log |((p.2/p.1:ℚ):ℝ)|)-C*E.sumR^2*Real.log (2*E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v,A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) +
        d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) E.sumR (E.R v₀) (p.2/p.1)-d.suppLog ν (E.rHBd (atTopElim p))
section CoprimeCardCondition
variable {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ}
end CoprimeCardCondition
end
end APF
end
end

/- P.M89657 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open RMA AGG Matrix
variable {A:AGG}
/-- 选取E满足E'.z -/
theorem log27 {k:ℕ} (E:BinFm.Data A.M k) (fin: ∀ v,A.IsFinGenerated (E.z v)) (l:Fin k → ℤ × ℤ)
    (prim: ∀ v,IsCoprime (l v).1 (l v).2) (mvPIffEval: ∀ v,E.g v 0 = ![((l v).1:ℚ),(l v).2]) :
    ∃ E':SuppDeg A k,(∀ v,E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p,E'.u v p = (l v).1*p.1+(l v).2*p.2:= by
  choose x y h using prim
  let exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ:= fun v => !![(l v).1,(l v).2; -y v,x v]
  have one: ∀ v,(exIsFac v).det = 1:= fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first: ∀ v,matZ ℚ (exIsFac v) 0 = E.g v 0:= fun v => by
    rw [mvPIffEval]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => matZ ℚ (exIsFac v),fun v => ?_,fun v w h => ?_,E.z,E.R,E.int⟩,exIsFac,fun _ => rfl,one,fin,
    Finset.univ.sup fun v => maxAbs (exIsFac v),fun v => Finset.le_sup (f:= fun v => maxAbs (exIsFac v))
      (Finset.mem_univ v)⟩,first,rfl,rfl,fun _ _ => rfl⟩
  · rw [matZ, ← Int.cast_det,one]
    simp
  · simpa only [first] using E.pairwise_point_ne h
/-- 要求SubIffFam含a_pos及le -/
structure SubIffFam (a b c:ℕ) (E:BinFm.Data A.M 4) (R₀ R₁:ℕ) (ν:CharZeroInj A):Prop where
  a_pos:1 ≤ a
  le:a ≤ b
  add:a+b = c
  isRelBind:Nat.Coprime a b
  hOneBd12:1 ≤ R₀
  hOneBd11:1 ≤ R₁
  fin: ∀ v,A.IsFinGenerated (E.z v)
  range:E.R = ![R₀,R₀,R₀,R₁]
  mvPIffEval:(fun v => E.g v 0) = ![![1,0], ![-1,1], ![0,1], ![(c:ℚ), -(a:ℚ)]]
  off: ∀ ℓ ∈ ν.supp, ¬ (ℓ:ℕ) ∣ a*b*c*(a+c)
namespace SubIffFam
variable {a b c:ℕ} {E:BinFm.Data A.M 4} {R₀ R₁:ℕ} {ν:CharZeroInj A} (h:SubIffFam a b c E R₀ R₁ ν)
include h
/-- 环化简得E.sumR=3*R₀+R₁ -/
theorem dEqAdd:E.sumR = 3*R₀+R₁:= by
  simp [BinFm.Data.sumR,h.range,Fin.sum_univ_four]
  ring
/-- 整数运算证a非零 -/
theorem valNeZero44:a ≠ 0:= by have:= h.a_pos; omega
/-- 整数运算证b非零 -/
theorem evalNeZero9:b ≠ 0:= by have:= h.a_pos; have:= h.le; omega
/-- 整数运算证c非零 -/
theorem algMapNe2:c ≠ 0:= by have:= h.a_pos; have:= h.add; omega
/-- 化简证a c互素 -/
theorem coprime3:Nat.Coprime a c:= by rw [← h.add]; simpa using h.isRelBind
/-- 化简证b c互素 -/
theorem coprime2:Nat.Coprime b c:= by rw [← h.add]; simpa using h.isRelBind.symm
/-- 化简得BinFm.IntStep (E.z 3) R₁ -/
theorem rangeInt:BinFm.IntStep (E.z 3) R₁:= by simpa [h.range] using E.int 3
/-- 分类验证BinFm.IntStep -/
theorem int (v:Fin 3):BinFm.IntStep (E.z v.castSucc) R₀:= by
  have:= E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
/-- 验证disjointImpl -/
theorem disjointImpl {u:ℕ} (hu:u ∣ a*b*c*(a+c)) (minimalPeriodA:u ≠ 0):Disjoint (idealNeZero u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((asIdealIff minimalPeriodA).1 h₁).trans hu)
/-- 分类得E.saMvP (1,-1) -/
theorem aPosMonomial:E.saMvP (1, -1):= by
  refine ⟨by simp,fun v => ?_⟩
  have:(c:ℚ)+a ≠ 0:= by have:= h.a_pos; positivity
  rw [BinFm.Data.degNeEval,congrFun h.mvPIffEval v]
  fin_cases v <;> simp [this]
/-- 分类估计和的上界 -/
theorem evalEqZero3 (d:ArakDeg A) {C:ℝ} (hC:d.PrimesIsCoprime C) :
    d.degSupp ν (E.sections (2*E.sumR))+Real.log c*((E.sumR + ∑ v,(E.z v).mom1)*(R₁-(E.z 3).mom1)) ≤
      -d.suppLog ν (E.rHBd (1, -1))+Real.log c*radius (E.z 3).negShift*radius (E.rHBd (1, -1)).negShift +
        Real.log 2*(R₁*E.sumR)+C*E.sumR^2*Real.log (2*E.sumR):= by
  obtain ⟨E',hg,hz,hR,hu⟩:= log27 E h.fin ![(1,0),(-1,1),(0,1),(c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left,isCoprime_one_right,isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime3.symm).neg_right])
    (fun v => by rw [congrFun h.mvPIffEval v]; fin_cases v <;> simp)
  have pt:atTopElim (1, -1) = (1, -1):= by simp [atTopElim]
  have hac:a+c ≠ 0:= by have:= h.a_pos; omega
  obtain ⟨off,fib⟩:= hpEq hg hz hR h.aPosMonomial
  have dEqAdd:E'.sumR = E.sumR:= by rw [BinFm.Data.sumR,hR]; rfl
  have u₃:E'.u 3 (1, -1) = (a+c:ℕ):= by simp [hu,add_comm]
  have star:= (hC E' (1, -1) ν (fun v => if v = 3 then idealNeZero (a+c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases hvAux:v = 3 <;> simp [hvAux,show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjointImpl (dvd_mul_left _ _) hac,Finset.disjoint_empty_left _])).1
  have ln:padicLog (idealNeZero (a+c)) (a+c:ℕ) = Real.log (a+c:ℕ):= by
    simp only [padicLog, ← logE18 hac,mul_comm]
  have hEmptyEqSumEmpty: ∀ u,padicLog ∅ u = 0:= fun _ => Finset.sum_empty
  have ht₀:ht (1, -1) = 0:= by simp [ht]
  simp only [pt,fib,dEqAdd,lamInfCongrEq hg hz hR,hz,hR,h.range,Fin.sum_univ_four,Fin.reduceEq,reduceIte,u₃,ln,
    hEmptyEqSumEmpty,ht₀, ← mvPEqIco hac,Finset.sum_empty,mul_zero,zero_mul,zero_add,add_zero] at star
  have hp:((1, -1):ℚ × ℚ) ≠ 0:= h.aPosMonomial.1
  have lab:BinFm.IntStep (E.rHBd (1, -1)) E.sumR:= E.stepVarEq h.aPosMonomial ▸ E.oneInfty hp
  have mean:(E.rHBd (1, -1)).mom1 = ∑ v,(E.z v).mom1:= E.stepVarEq h.aPosMonomial ▸ E.sum3 hp
  have mvP4:= (abs_le.1 (mvPLog (Int.natCast_ne_zero.2 hac) (E.rHBd (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast,Nat.abs_cast] at mvP4
  have hc:(0:ℝ) < c:= Nat.cast_pos.2 (Nat.pos_of_ne_zero h.algMapNe2)
  have low:Real.log c ≤ Real.log (a+c:ℕ):= Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high:Real.log (a+c:ℕ) ≤ Real.log 2+Real.log c:= by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have:= h.add; omega:a+c ≤ 2*c)
  have n₀:= mul_nonneg (valNN (E.z 3).negShift) (valNN (E.rHBd (1, -1)).negShift)
  have n₁:= mul_le_mul (rBd2 h.rangeInt) (rBd2 lab) (valNN _) R₁.cast_nonneg
  have m₀:0 ≤ (E.sumR+(E.rHBd (1, -1)).mom1)*(R₁-(E.z 3).mom1) :=
    mul_nonneg (by linarith [(abs_le.1 (rBd5 lab)).1]) (by linarith [(abs_le.1 (rBd5 h.rangeInt)).2])
  have h₁:= mul_le_mul_of_nonneg_right low m₀
  have h₂:= mul_le_mul_of_nonneg_right high n₀
  have h₃:= mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [dEqAdd] at star
  linarith
end SubIffFam
end FromColsSubTh
end APF
end
end

/- P.M93352 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open RMA AGG Matrix SMS.Sub
variable {A:AGG}
/-- 用向量定义rangeBd -/
def rangeBd:Fin 3 → Matrix (Fin 2) (Fin 2) ℤ:= ![1, !![-1,1; -1,0], !![0,1; -1,0]]
/-- 分类得(rangeBd v).det=1 -/
theorem rangeBdNeZero (v:Fin 3):(rangeBd v).det = 1:= by fin_cases v <;> simp [rangeBd]
/-- 化简证行列式非零 -/
theorem matNeZero47 (v:Fin 3):(matZ ℚ (rangeBd v)).det ≠ 0:= by
  rw [matZ, ← Int.cast_det,rangeBdNeZero]
  simp
/-- 分类得maxAbs (rangeBd v)≤1 -/
theorem univSupLeOne2 (v:Fin 3):maxAbs (rangeBd v) ≤ 1 :=
  Finset.sup_le fun ⟨i,j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [rangeBd]
namespace SubIffFam
variable {a b c:ℕ} {E:BinFm.Data A.M 4} {R₀ R₁:ℕ} {ν:CharZeroInj A} (h:SubIffFam a b c E R₀ R₁ ν)
include h
/-- 用外延性，把matZ化为E.g -/
theorem matEqSucc (v:Fin 3):matZ ℚ (rangeBd v) 0 = E.g v.castSucc 0:= by
  rw [congrFun h.mvPIffEval v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [rangeBd]
/-- 化简证函数两两性质 -/
theorem mat15:Pairwise fun v w:Fin 3 => matZ ℚ (rangeBd v) 0 0*matZ ℚ (rangeBd w) 0 1 ≠
    matZ ℚ (rangeBd v) 0 1*matZ ℚ (rangeBd w) 0 0:= fun v w hvw => by
  simpa only [h.matEqSucc] using E.pairwise_point_ne ((Fin.castSucc_injective 3).ne hvw)
/-- 组合SuppDeg数据得到eval8 -/
def eval8:SuppDeg A 3 :=
  ⟨⟨fun v => matZ ℚ (rangeBd v),matNeZero47,h.mat15,fun v => E.z v.castSucc,fun _ => R₀,h.int⟩,rangeBd,
    fun _ => rfl,rangeBdNeZero,fun _ => h.fin _,1,univSupLeOne2⟩
/-- 化简得h.eval8.sumR=3*R₀ -/
theorem evalEqMul:h.eval8.sumR = 3*R₀:= by simp [eval8,BinFm.Data.sumR]
/-- 用exMvIdeal控制h.eval8.sections -/
theorem evalLeBd (e:ℕ) (v:Fin 3):h.eval8.sections e ≤ exMvIdeal (matZ ℚ (rangeBd v)) (E.z v.castSucc) R₀ e:= iInf_le _ v
/-- 分类，将E.sections化为交 -/
theorem eval86 {e:ℕ} (he:2*R₁ ≤ e) :
    E.sections e = h.eval8.sections e ⊓ (BinFm.mulEqPr (E.z 3) R₁).comap (matZ ℚ (eval10 (a:ℤ) c (2*R₁) e)):= by
  rw [last3 E h.eval8.toData h.matEqSucc (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    eval45 he, ← comapSm38 (Nat.cast_ne_zero.2 h.algMapNe2) (E.det 3) (congrFun h.mvPIffEval 3) h.rangeInt he,h.range]
  rfl
/-- 整数运算得2*R₁≤2*E.sumR -/
theorem logLeLog:2*R₁ ≤ 2*E.sumR:= by rw [h.dEqAdd]; omega
/-- 整数运算证ratIm为顶元 -/
theorem gEqInl:ratIm (fromCols (eval10 (a:ℤ) c (2*R₁) (2*E.sumR)) (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ))
    (dirSp (h.eval8.sections (2*E.sumR)) (BinFm.mulEqPr (E.z 3) R₁)) = ⊤ := by
  refine evalNeEqTop2 _ ?_
  rw [← h.eval86 h.logLeLog,sum125 E le_rfl,sum125 h.eval8.toData (by rw [h.evalEqMul,h.dEqAdd]; omega),
    add204 h.rangeInt,h.evalEqMul,A.mass,h.dEqAdd]
  simp [eval8,Fin.sum_univ_four,Fin.sum_univ_three,h.range]
  ring
variable (d:ArakDeg A)
include d in
/-- 用对数和控制对数 -/
theorem mvPLeLog6 :
    A.mvP4 a (E.z 3) (E.z 0)+A.mvP4 b (E.z 3) (E.z 1)+A.mvP4 c (E.z 3) (E.z 2) +
      (Real.log a*((R₀-(E.z 0).mom1)*(R₁-(E.z 3).mom1)-schemeSetting (E.z 3) R₁) +
        Real.log b*((R₀-(E.z 1).mom1)*(R₁-(E.z 3).mom1)-schemeSetting (E.z 3) R₁) +
        Real.log c*((R₀-(E.z 2).mom1)*(R₁-(E.z 3).mom1)-schemeSetting (E.z 3) R₁)) ≤
    ∑ ℓ ∈ idealNeZero a ∪ idealNeZero b ∪ idealNeZero c,Real.log ℓ*A.localDefect ℓ
      (fromCols (eval10 (a:ℤ) c (2*R₁) (2*E.sumR)) (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ))
      (dirSp (h.eval8.sections (2*E.sumR)) (BinFm.mulEqPr (E.z 3) R₁)):= by
  have one:= fun (v:Fin 3) {u:ℕ} (hu:u ≠ 0) (e:rangeBd v 0 0*a+rangeBd v 0 1*c = u) =>
    mvPLeLog3 d (finA h.eval8.toData h.eval8.fin _) (h.fin v.castSucc) (h.fin 3) h.rangeInt (rangeBdNeZero v)
      (h.evalLeBd _ v) h.gEqInl hu fun j i => e ▸ powDvdEval h.logLeLog _ _ j i
  have h₀:= one 0 h.valNeZero44 (by simp [rangeBd])
  have h₁:= one 1 h.evalNeZero9 (by simp [rangeBd, ← h.add])
  have h₂:= one 2 h.algMapNe2 (by simp [rangeBd])
  rw [sumEqSetting h.rangeInt (R₀-L2F.mom1 _) 1 fun _ => by rw [one_mul,sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨filterDisjoint h.valNeZero44 h.algMapNe2 h.coprime3,
    filterDisjoint h.evalNeZero9 h.algMapNe2 h.coprime2⟩),Finset.sum_union (filterDisjoint h.valNeZero44 h.evalNeZero9 h.isRelBind)]
  simp only [Fin.castSucc_zero,Fin.castSucc_one,Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith
/-- 用d.degSupp控制对数 -/
theorem finEqRk {m:ℝ} (sections2:d.ratDefect (sub37 (E.z 0) R₀) (mat110 (c/a) R₀) ≤
      (E.z 0).mom1*Real.log (c/a)+m) :
    d.degSupp ν (h.eval8.sections (2*E.sumR))-d.suppLog ν (E.z 3)+A.mvP4 a (E.z 3) (E.z 0)+A.mvP4 b (E.z 3) (E.z 1) +
        A.mvP4 c (E.z 3) (E.z 2)+d.logBd16 (E.z 3) (E.z 0) R₁ R₀ (c/a) -
        Real.log c*((E.sumR + ∑ v,(E.z v).mom1)*(R₁-(E.z 3).mom1)+8*R₁^2) -
        (Real.log 2*(4*R₁*(E.sumR+R₀))+lamBinEnt (2*E.sumR+2*R₁)+2*R₁*(m+3*lamBinEnt (4*R₀+3)) +
          3*lamBinEnt ((2*R₀+2)*(2*R₁)+(2*E.sumR+2*R₁))) ≤
      d.degSupp ν (E.sections (2*E.sumR)):= by
  have hΓ:= finA h.eval8.toData h.eval8.fin (2*E.sumR)
  have hS: ∀ j:Fin (2*R₁),A.StepGen ((E.z 3).step (R₁-j)):= fun _ => (h.fin 3).2 _
  have gEqInl:= h.gEqInl
  rw [ratIm,mat150,directSumSubmsId,SMS.Sub.matEqS,eval45 h.logLeLog] at gEqInl
  have first:h.eval8.sections (2*E.sumR) ≤ evalEqZero4 (E.z 0) R₀ (2*E.sumR):= by
    simpa [rangeBd,smsSubEq2] using h.evalLeBd (2*E.sumR) 0
  obtain ⟨q,hq,real⟩:= suppPos d h.a_pos (h.add ▸ Nat.le_add_right a b) h.logLeLog hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first gEqInl sections2
  have hSubmSysId7:= logLeSm2 d _ ν hΓ (submSys hS) h.gEqInl (idealNeZero a ∪ idealNeZero b ∪ idealNeZero c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.disjointImpl ⟨b*c*(a+c),by ring⟩ h.valNeZero44,h.disjointImpl ⟨a*c*(a+c),by ring⟩ h.evalNeZero9⟩,
        h.disjointImpl ⟨a*b*(a+c),by ring⟩ h.algMapNe2⟩) hq
  have star:d.degSupp ν (BinFm.mulEqPr (E.z 3) R₁) = -d.suppLog ν (E.z 3):= by
    rw [d.ioc2 ν (h.fin 3) h.rangeInt,neg_neg,iocEqRange R₁ fun i => d.degSupp ν ((E.z 3).step i)]
    exact d.suppEqSum2 ν hS
  have loc:= h.mvPLeLog6 d
  rw [← BinFm.mulEqPr, ← h.eval86 h.logLeLog,star,eval45 h.logLeLog,Fintype.card_fin,Fintype.card_fin] at hSubmSysId7
  have ha:(0:ℝ) < a:= Nat.cast_pos.2 h.a_pos
  have hb:(0:ℝ) < b:= Nat.cast_pos.2 (Nat.pos_of_ne_zero h.evalNeZero9)
  have hc:(0:ℝ) < c:= Nat.cast_pos.2 (Nat.pos_of_ne_zero h.algMapNe2)
  have low:Real.log b ≤ Real.log c:= Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high:Real.log c ≤ Real.log 2+Real.log b:= by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have:= h.add; have:= h.le; omega:c ≤ 2*b))
  rw [Real.log_div hc.ne' ha.ne',sumEqSetting h.rangeInt (((2*E.sumR:ℕ):ℝ)*Real.log 2 +
    (((2*E.sumR:ℕ):ℝ)-1)*Real.log c-(R₀-(E.z 0).mom1)*(Real.log c-Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃,m₃'⟩:= abs_le.1 (rBd5 h.rangeInt)
  obtain ⟨m₁,m₁'⟩:= abs_le.1 (rBd5 (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ:0 ≤ Real.log c:= Real.log_natCast_nonneg c
  have two:0 ≤ Real.log 2:= Real.log_nonneg one_le_two
  have W:(R₀-(E.z 1).mom1)*(R₁-(E.z 3).mom1)-schemeSetting (E.z 3) R₁ ≤ 2*R₀*(2*R₁):= by
    have:= mul_le_mul (show R₀-(E.z 1).mom1 ≤ 2*R₀ by linarith) (show R₁-(E.z 3).mom1 ≤ 2*R₁ by linarith)
      (by linarith) (by positivity)
    linarith [schemeNonneg (z:= E.z 3) (R:= R₁)]
  have e₁:= mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂:= mul_le_mul_of_nonneg_right (show Real.log c-Real.log b ≤ Real.log 2 by linarith)
    (show (0:ℝ) ≤ 2*R₀*(2*R₁) by positivity)
  have e₃:= mul_le_mul_of_nonneg_left (show R₁-(E.z 3).mom1 ≤ 2*R₁ by linarith)
    (show (0:ℝ) ≤ 2*E.sumR*Real.log 2 by positivity)
  have e₄:= mul_le_mul_of_nonneg_left (schemeLePow (z:= E.z 3) (R:= R₁)) Υ
  have e₅:= mul_le_mul_of_nonneg_left
    (show (R₁-(E.z 3).mom1)*(R₁-1-(E.z 3).mom1) ≤ 4*R₁^2 by nlinarith) Υ
  have dEqAdd:(E.sumR:ℝ) = 3*R₀+R₁:= by exact_mod_cast h.dEqAdd
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [dEqAdd] at real e₃ ⊢
  linarith
end SubIffFam
end FromColsSubTh
end APF
end
end

/- P.M33897 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
/-- 以3为首项构造insA -/
def insA (x C K v w:ℕ):AddBoxD:= ⟨3,C*K*v*logAbs w,C*K*v*logAbs w,0,x*v⟩
/-- 要求参数选择中传递HFH条件 -/
def ValFrame2 (x c c₂ C:ℕ):Prop:= ∀ (V:Val.{0}) (frameA:Frame) (T h i₀ i₁ v₀ K n:ℕ),FrameFlat V frameA x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w:ℕ) (p:AddBoxD),i₀ ≤ i → i+3 ≤ i₁ → N ≤ 2^k → 2*k ≤ τ → C*(τ+1) ≤ w → n ∣ w →
    48*n ≤ w → 2^(T/2+C) ≤ W → C*(W*N) ≤ 2^T → T ≤ N*w → v₀ ≤ W*N*w → c*W ≤ c₂*W' →
    HFH frameA T h (i+3) p W' (c₂*N) (τ+C) w → HFH frameA T h i (insA x C K (W*N*w) w+p) W N τ (x*w)
/-- 整数运算得a+(b+c)=a+c+b -/
private lemma add406 (a b c:ℕ):a+(b+c) = a+c+b:= by omega
/-- 选取x控制2 -/
theorem restrict2 (e:ℕ): ∃ x c c₂ C:ℕ,2 ≤ c ∧ c^e ≤ x ∧ 2 ≤ c₂ ∧ c₂^2 ≤ 2^C ∧ x ≤ C ∧ ValFrame2 x c c₂ C:= by
  obtain ⟨l,analyticAtA,inr2⟩:= MatIsSymmCases.exValFrame
  obtain ⟨x,j,hj,hx⟩:= MatIsSymmCases.powBd361 e l
  obtain ⟨C₁,tr⟩:= transfer (x+1) (2*(x+2)) (by omega)
  obtain ⟨C₂,ins⟩:= exVal x C₁
  obtain ⟨E,hE⟩: ∃ E,C₂+1 = E:= ⟨_,rfl⟩
  obtain ⟨C,c1,c2,c3A⟩: ∃ C,(l*(j+1)*2^j*64)^2 ≤ C ∧ 8*(x+2)+j+E ≤ C ∧
      400000*(E+2)+E*(2*(1000*(x+1+2)^2)+6)+5*(l*8^j*64) ≤ C :=
    ⟨_,le_max_left _ _,by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1:0 < l^2*(j+1)^5:= by positivity
  have p2:0 < l*(j+1)*2^j:= by positivity
  refine ⟨x,_,l*(j+1)*2^j*64,C,by rw [mul_assoc]; omega,hx,by omega,c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V frameA T h i₀ i₁ v₀ K n ⟨hF,hΔ,hT, -, -, hK,C₀,C₀',β,φ,⟨-, hφ⟩,hasAux,e1,e2,e3A,e4⟩ i W W' N k τ w p
    i0 i1A hN hk hw minAnalyticAt hNorm24 hW hWDvdN hPtSmBd hvAux hc pb Q J smEnd Kv _ _ _ _ hQ hJA hAevalGt_2 hKEqPeriodPair
  have hECImpl:E ≤ C:= by omega
  have padicNat3:E*(τ+1) ≤ w:= (Nat.mul_le_mul_right _ hECImpl).trans hw
  have w1A:τ+C₂+1 ≤ w:= by
    rw [← hE,add_mul,mul_add] at padicNat3; omega
  have w2A:k+6 ≤ w:= le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have submoduleMatrix:1 ≤ N:= Nat.pos_of_ne_zero fun o => by rw [o] at hPtSmBd; omega
  have smoothCurve_4:C ≤ W:= (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have hWT:W ≤ 2^T :=
    (Nat.le_mul_of_pos_right _ submoduleMatrix).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hWDvdN)
  have evalEval14:T/2+C ≤ T:= (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hWT)
  have hNt:C ≤ 2^T*W*N :=
    smoothCurve_4.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ submoduleMatrix))
  have hv':v₀*2^T ≤ 2^T*W*N*w:= (Nat.mul_le_mul_right _ hvAux).trans_eq (by ring)
  have ws:w ≤ K*w*logAbs w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold logAbs; positivity))
  have distBd4:= fun i' x' a b c => hφ V frameA.D i' w x' (hasAux i' a b) e4 minAnalyticAt hNorm24 c
  have HI:= ins V frameA.D i _ w _ (MatIsSymmCases.smLeRight (elimA62 (distBd4 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V frameA.D (i+1) _ x' w _ a (elim57 (distBd4 (i+1) x' (by omega) (by omega) a) a ws)
  have completionGt:= MatIsSymmCases.oneLeLeTrans (K:= K) (by omega) (show 1 ≤ w by omega) hNt
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 e3A
  have step:= MatIsSymmCases.exCardVal HI (hF.midFldGt i0 (by omega) i1A) Q J smEnd hQ hJA hN hAevalGt_2 hk (by omega) (by omega) padicNat3
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl) hWDvdN)
    (MatIsSymmCases.leLeLeft completionGt (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hECImpl)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => inr2 Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) hWT (by omega) hPtSmBd w1A w2A (by omega) hc pb
  obtain ⟨b1A,b2A⟩:= MatIsSymmCases.boxFrame2 (U:= C*K*(W*N*w)*logAbs w) c3A (by omega) ws
    (MatIsSymmCases.idealLeBd (by omega) hW (by omega) hPtSmBd) (by ring)
  refine MatIsSymmCases.boxLePow (MatIsSymmCases.boxFrame3 (by simpa using hKEqPeriodPair) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add406 ..)) (Nat.add_le_add_right b1A p.cm)
  · exact le_trans (le_of_eq (add406 ..)) (Nat.add_le_add_right b2A p.s)
  · exact le_of_eq (show W*(N*(x*w)) = x*(W*N*w) by ring)
end
end APF.DCB
end
