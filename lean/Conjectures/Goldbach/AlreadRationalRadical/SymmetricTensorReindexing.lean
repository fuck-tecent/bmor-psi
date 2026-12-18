import Conjectures.Goldbach.AlreadRationalRadical.SymmetricLevelBounds
import Conjectures.Goldbach.AlreadRationalRadical.MatrixProductBounds
import Conjectures.Goldbach.AlreadRationalRadical.ResidueStabilizerModels
import Conjectures.Goldbach.AlreadRationalRadical.PairedResidueBounds

/-! 比较张量的对称变换与坐标拉回，并估计模坐标滤过之间的距离。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M65225 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
section tot
variable (a:kronT) {M:Type} [Fintype M] (v₀:a.V)
/-- 将suppLeUniv写作a.suppLeUniv值 -/
theorem inl6 {Q:Type} [Fintype Q] [DecidableEq Q] (c:a.X v₀ → M) (q:Q → EuPl) (z) :
    (a.recGt v₀ c q).suppLeUniv z = a.suppLeUniv fun v => z (.inl v):= by
  have:(a.recGt v₀ c q).suppLeUniv z = (∑ v,a.wt v (z (.inl v)) + ∑ _p:Q,0)+a.finsuppStrictBd :=
    congrArg (· + a.finsuppStrictBd) (Fintype.sum_sum_type _)
  simpa [kronT.suppLeUniv] using this
/-- 环化简，把suppLeUniv化为和 -/
theorem add138 (g:a.X v₀ → ℝ) (x):(a.rec3 v₀ g).suppLeUniv x = a.suppLeUniv x+g (x v₀):= by
  have:(a.rec3 v₀ g).suppLeUniv x = ∑ v:a.V,(a.wt v (x v)+if h:v = v₀ then g (h ▸ x v) else 0)+a.finsuppStrictBd:= by
    congr!
  rw [this,sum_add_distrib,Finset.sum_dite_eq']
  simp only [mem_univ,ite_true,kronT.suppLeUniv]
  ring
/-- 环化简，把suppLeUniv化为和 -/
theorem inl14 (c:a.X v₀ → M) (Y:M → kronT) (z):(a.recInl2 v₀ c Y).suppLeUniv z =
    a.suppLeUniv (fun v => z (.inl v))+(Y (c (z (.inl v₀)))).finsuppStrictBd +
      ∑ m, ∑ v,Option.elim (z (.inr ⟨m,v⟩)) 0 ((Y m).wt v):= by
  have:(a.recInl2 v₀ c Y).suppLeUniv z =
      (∑ v:a.V,(a.wt v (z (.inl v))+if h:v = v₀ then (Y (c (h ▸ z (.inl v)))).finsuppStrictBd else 0) +
        ∑ p:Σ m,(Y m).V,Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2))+a.finsuppStrictBd:= by
    refine (congrArg (· + a.finsuppStrictBd) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this,sum_add_distrib,Finset.sum_dite_eq',Fintype.sum_sigma]
  simp only [mem_univ,ite_true,kronT.suppLeUniv]
  ring
end tot
/-- 由kronT.mvPE构造triv -/
def triv:kronT:= kronT.mvPE (V:= Empty) Unit Empty.elim
/-- 化简得triv.T x=1 -/
theorem trivEqOne (x):triv.T x = 1:= by simp [triv,kronT.mvPE]
/-- 高斯模型中triv.T非零 -/
theorem trivNeZero:triv.T ≠ 0:= fun h => one_ne_zero ((trivEqOne fun u:Empty => u.elim).symm.trans (congrFun h _))
namespace sr5
variable {H:PostCarrier2} {K K':Type} [Fintype K] [Fintype K']
open Classical in
/-- 由O和Z构造cutWtGt -/
abbrev cutWtGt (H:PostCarrier2) (K:Type) [Fintype K]:sr5 H K where
  O:= Unit
  Z:= K
  T _ b k x:= if b = k ∧ x = H.blank then 1 else 0
  w _:= 0
variable (P:sr5 H K') (Z:sr5 H K) (h s:ℝ)
/-- 由Bool.rec构造cardEqMap -/
def cardEqMap:Bool → kronT:= Bool.rec triv (P.recZMod h h)
/-- 用recInl2定义comap2 -/
def comap2:kronT:= ((sr5.add (cutWtGt H K) Z).recZMod h s).recInl2 .o (lab (cutWtGt H K) Z h s .o) (cardEqMap P h)
/-- 用recGt定义symNeMod -/
def symNeMod:kronT:= ((sr5.add (P.symNe K) Z).recZMod h s).recGt .o (lab (P.symNe K) Z h s .o) H.d
/-- 由Sum.rec构造rec10 -/
def rec10 (a:P.O ⊕ Z.O) (b:((P.Z × K') × K) ⊕ Z.Z) (k:K) (x: ∀ l,H.X l) (β:H.L → Bool) :
    ∀ v,(symNeMod P Z h s).X v:= Sum.rec (curveSubm.rec4 a b k x) β
/-- 由Sum.rec构造comap18 -/
def comap18 (a:Unit ⊕ Z.O) (b:K ⊕ Z.Z) (k:K) (x: ∀ l,H.X l) (y: ∀ v,Option ((P.recZMod h h).X v)) :
    ∀ v,(comap2 P Z h s).X v :=
  Sum.rec (curveSubm.rec4 a b k x) fun p => match p with
    | ⟨false,e⟩ => e.elim
    | ⟨true,v⟩ => y v
/-- 选取a实现x等式 -/
theorem xEqRec (x: ∀ v,(symNeMod P Z h s).X v): ∃ a b k y β,x = rec10 P Z h s a b k y β :=
  ⟨x (.inl .o),x (.inl .z),x (.inl .t),fun l => x (.inl (.hidAux l)),fun l => x (.inr l),by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩
/-- 选取a实现x等式 -/
theorem xEqComap2 (x: ∀ v,(comap2 P Z h s).X v): ∃ a b k x' y,x = comap18 P Z h s a b k x' y :=
  ⟨x (.inl .o),x (.inl .z),x (.inl .t),fun l => x (.inl (.hidAux l)),fun v => x (.inr ⟨true,v⟩),by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _,v⟩
    exacts [rfl,rfl,rfl,rfl,v.elim,rfl]⟩
/-- 由curveSubm.rec构造recZMod2 -/
def recZMod2 (a:P.O ⊕ Z.O) (b:((P.Z × K') × K) ⊕ Z.Z) (x: ∀ l,H.X l) (β:H.L → Bool) :
    ∀ v,Option ((P.recZMod h h).X v) :=
  curveSubm.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none
/-- 按条件分段定义blankA -/
def blankA (x: ∀ l,H.X l) (β:H.L → Bool): ∀ l,H.X l:= fun l => if β l then H.blank l else x l
/-- 由comap18构造split -/
def split (x: ∀ v,(symNeMod P Z h s).X v): ∀ v,(comap2 P Z h s).X v :=
  comap18 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (blankA (fun l => x (.inl (.hidAux l))) fun l => x (.inr l))
    (recZMod2 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.hidAux l))) fun l => x (.inr l))
/-- 按定义，把split化为comap18 -/
theorem recEqComap4 (a b k x β):split P Z h s (rec10 P Z h s a b k x β) =
    comap18 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankA x β) (recZMod2 P Z h a b x β):= rfl
/-- 用congrArg推出Loc -/
theorem locComap:Loc (symNeMod P Z h s) (comap2 P Z h s) (split P Z h s):= by
  rintro ((_ | _ | _ | l) | ⟨_ | _,v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β:Bool) (x:H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.hidAux l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b:((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b:((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β:Bool) (x:H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.hidAux l)) rfl)
/-- 逐点证split为单射 -/
theorem inj25:Function.Injective (split P Z h s):= by
  intro x x' e
  obtain ⟨a,b,k,x,β,rfl⟩:= xEqRec P Z h s x
  obtain ⟨a',b',k',x',β',rfl⟩:= xEqRec P Z h s x'
  have a1:a.map (fun _ => ()) id = a'.map (fun _ => ()) id:= congrFun e (.inl .o)
  have a2:a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have b1A:b.map (·.2) id = b'.map (·.2) id:= congrFun e (.inl .z)
  have b2A:b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1):= congrFun e (.inr ⟨true, .z⟩)
  have b3A:b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2):= congrFun e (.inr ⟨true, .t⟩)
  have k1A:k = k':= congrFun e (.inl .t)
  have x1: ∀ l,β l = β' l ∧ x l = x' l:= fun l => by
    have e1:(if β l then H.blank l else x l) = if β' l then H.blank l else x' l:= congrFun e (.inl (.hidAux l))
    have e2:(if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .hidAux l⟩)
    cases h1:β l <;> cases h2:β' l <;> simp_all
  obtain rfl:a = a':= by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl:b = b':= by
    rcases b with ⟨⟨_,_⟩,_⟩ | b <;> rcases b' with ⟨⟨_,_⟩,_⟩ | b' <;> simp_all
  obtain rfl:β = β':= funext fun l => (x1 l).1
  obtain rfl:x = x':= funext fun l => (x1 l).2
  rw [k1A]
open Classical in
/-- 按定义证核对T与分段式相等 -/
theorem recEqIsLeft (a b k x β):(symNeMod P Z h s).T (rec10 P Z h s a b k x β) =
    if ∀ l,β l = a.isLeft then (sr5.add (P.symNe K) Z).T a b k x else 0:= by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
/-- 反证，把kronT.recA化为P.T -/
theorem comapInr {a b k x y a' b' k' x'} (hy: ∀ v,y v = some (curveSubm.rec4 a' b' k' x' v)) :
    kronT.recA (X:= fun m => (cardEqMap P h m).X) true (cardEqMap P h true).T (fun p => comap18 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  arAct21 (X:= fun m => (cardEqMap P h m).X) (i:= true) (x:= curveSubm.rec4 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim,absurd rfl hj]) hy
/-- 反证证kronT.recA为一 -/
theorem comapInr2 {a b k x y} (hy: ∀ v,y v = none) :
    kronT.recA (X:= fun m => (cardEqMap P h m).X) false (cardEqMap P h false).T (fun p => comap18 P Z h s a b k x y (.inr p)) = 1 :=
  (arAct21 (x:= fun e:Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj,hy l])
    fun e:Empty => e.elim).trans (trivEqOne _)
/-- 按定义，把T化为积 -/
theorem comap37 (a b k x y):(comap2 P Z h s).T (comap18 P Z h s a b k x y) = (sr5.add (cutWtGt H K) Z).T a b k x *
    kronT.recA (X:= fun m => (cardEqMap P h m).X) a.isLeft (cardEqMap P h a.isLeft).T fun p => comap18 P Z h s a b k x y (.inr p) :=
  rfl
/-- 由comap37推得inl64 -/
theorem inl64 {a b k x y} (hx:(comap2 P Z h s).T (comap18 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v,y v = some (curveSubm.rec4 a' b' k' x' v)) ∨
      (∃ a' b',a = .inr a' ∧ b = .inr b' ∧ ∀ v,y v = none):= by
  classical
  rw [comap37] at hx
  have h1:= left_ne_zero_of_mul hx
  have h2:= iteNeRightIffNeZeroNeNe (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl,rfl⟩:= (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y',hy, -⟩:= h2
    obtain ⟨a',b',k',x',rfl⟩:= curveSubm.ptsNeMvPoly y'
    exact .inl ⟨rfl,rfl,rfl,a',b',k',x',hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a,b,rfl,rfl,fun v => h2.1 true v (by simp)⟩
/-- 逐点，把split化为comap18 -/
theorem recEqComap2 (a b k' k x):split P Z h s (rec10 P Z h s (.inl a) (.inl ((b,k'),k)) k x fun _ => true) =
    comap18 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (curveSubm.rec4 a b k' x v):= by
  rw [recEqComap4]
  congr 1
  funext v
  cases v <;> rfl
/-- 逐点，把split化为comap18 -/
theorem recEqComap (a b k x):split P Z h s (rec10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    comap18 P Z h s (.inr a) (.inr b) k x fun _ => none:= by
  rw [recEqComap4]
  congr 1
  funext v
  cases v <;> rfl
/-- 由recEqComap2推得rec5 -/
theorem rec5 (x) (hx:(comap2 P Z h s).T x ≠ 0):(∃ a b k' k y,
    x = split P Z h s (rec10 P Z h s (.inl a) (.inl ((b,k'),k)) k y fun _ => true)) ∨
      ∃ a b k y,x = split P Z h s (rec10 P Z h s (.inr a) (.inr b) k y fun _ => false):= by
  obtain ⟨a,b,k,x,y,rfl⟩:= xEqComap2 P Z h s x
  rcases inl64 P Z h s hx with ⟨rfl,rfl,rfl,a',b',k',x',hy⟩ | ⟨a',b',rfl,rfl,hy⟩
  · exact .inl ⟨a',b',k',k,x',by rw [recEqComap2,funext hy]⟩
  · exact .inr ⟨a',b',k,x,by rw [recEqComap,funext hy]⟩
/-- 由recEqIsLeft推得recE2 -/
theorem recE2 (x) (hx:(symNeMod P Z h s).T x ≠ 0) :
    (∃ a b k' k y,x = rec10 P Z h s (.inl a) (.inl ((b,k'),k)) k y fun _ => true) ∨
      ∃ a b k y,x = rec10 P Z h s (.inr a) (.inr b) k y fun _ => false:= by
  classical
  obtain ⟨a,b,k,x,β,rfl⟩:= xEqRec P Z h s x
  rw [recEqIsLeft] at hx
  obtain ⟨h1,h2⟩:= ite_ne_right_iff.1 hx
  obtain rfl:β = fun _ => a.isLeft:= funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b,k'⟩,k''⟩ | b
  · obtain rfl:k'' = k:= (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_,_,_,_,_,rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_,_,_,_,rfl⟩
/-- 由recEqComap2推得recEqComap5 -/
theorem recEqComap5 (a b k' k x):(symNeMod P Z h s).T (rec10 P Z h s (.inl a) (.inl ((b,k'),k)) k x fun _ => true) =
    (comap2 P Z h s).T (split P Z h s (rec10 P Z h s (.inl a) (.inl ((b,k'),k)) k x fun _ => true)):= by
  rw [recEqComap2,comap37,recEqIsLeft]
  exact Eq.trans (by simp) (congrArg _ (comapInr P Z h s fun _ => rfl).symm)
/-- 由recEqComap推得recEqComap3 -/
theorem recEqComap3 (a b k x):(symNeMod P Z h s).T (rec10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (comap2 P Z h s).T (split P Z h s (rec10 P Z h s (.inr a) (.inr b) k x fun _ => false)):= by
  rw [recEqComap,comap37,recEqIsLeft]
  exact Eq.trans (by simp) (congrArg _ (comapInr2 P Z h s fun _ => rfl).symm)
/-- 由hNeA推得comap28 -/
theorem comap28 (x):(symNeMod P Z h s).T x = (comap2 P Z h s).T (split P Z h s x):= by
  by_cases h1:(symNeMod P Z h s).T x = 0
  · by_contra hNeA
    rcases rec5 P Z h s _ fun h2 => hNeA (h1.trans h2.symm) with ⟨a,b,k',k,y,e⟩ | ⟨a,b,k,y,e⟩
    · exact hNeA (inj25 P Z h s e ▸ recEqComap5 P Z h s a b k' k y)
    · exact hNeA (inj25 P Z h s e ▸ recEqComap3 P Z h s a b k y)
  · rcases recE2 P Z h s x h1 with ⟨a,b,k',k,y,rfl⟩ | ⟨a,b,k,y,rfl⟩
    exacts [recEqComap5 P Z h s a b k' k y,recEqComap3 P Z h s a b k y]
/-- 把suppLeUniv化为和 -/
theorem comapIdEqElim (a b k x y):(comap2 P Z h s).suppLeUniv (comap18 P Z h s a b k x y) =
    (sr5.add (cutWtGt H K) Z).w a + ∑ l,H.wt l (x l) + ∑ v,(y v).elim 0 ((P.recZMod h h).wt v):= by
  have h0: ∀ m,(cardEqMap P h m).finsuppStrictBd = 0:= by rintro (_ | _) <;> rfl
  refine (inl14 _ _ _ _ _).trans ?_
  rw [h0,add_zero,Fintype.sum_bool, ← recEqSum (sr5.add (cutWtGt H K) Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι:= Empty) _)
/-- 由recEqComap2推得comap32 -/
theorem comap32 (x) (hx:(symNeMod P Z h s).T x ≠ 0):(symNeMod P Z h s).suppLeUniv x = (comap2 P Z h s).suppLeUniv (split P Z h s x):= by
  refine (inl6 _ _ _ _ _).trans ?_
  rcases recE2 P Z h s x hx with ⟨a,b,k',k,y,rfl⟩ | ⟨a,b,k,y,rfl⟩
  · rw [recEqComap2,comapIdEqElim]
    refine (recEqSum (sr5.add (P.symNe K) Z) h s _ _ _ _).trans ?_
    have:= recEqSum P h h a b k' y
    simp only [kronT.suppLeUniv,add_zero] at this
    simp [H.hBlankEqZero,this]
  · rw [recEqComap,comapIdEqElim]
    refine (recEqSum (sr5.add (P.symNe K) Z) h s _ _ _ _).trans ?_
    simp
/-- 构造zComap的见证 -/
theorem zComap:(symNeMod P Z h s).ZXH (comap2 P Z h s) ∧ (comap2 P Z h s).ZXH (symNeMod P Z h s) :=
  pushInj (split P Z h s) (locComap P Z h s) (inj25 P Z h s) (comap28 P Z h s)
    (fun x hx => by rcases rec5 P Z h s x hx with ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> exact ⟨_,e.symm⟩)
    (comap32 P Z h s)
end sr5
end APF.FlatR.BlankFlat
end
end

/- P.M55600 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat.sr5
open Flat (Vleft)
variable {H:PostCarrier2} {K K' K'':Type} [Fintype K] [Fintype K'] [Fintype K''] (F:Flat) {h s G R:ℝ}
/-- 用指数定义addBd20 -/
def addBd20 (R G:ℝ):ℝ:= Real.exp (Real.pi*R*Real.log 2/G)
/-- 高斯模型中有0<addBd20 R G -/
theorem addBdPos2 (R G:ℝ):0 < addBd20 R G:= Real.exp_pos _
/-- 用addBd20 R G控制基数 -/
theorem expLeAddBd {Q:Type} [Fintype Q] (q:Q → EuPl) (hG:0 < G) (hh:0 ≤ h) (hR:0 ≤ R)
    (hq: ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0,h]) :
    Real.exp ((Vleft (Sum.elim (fun v:evalMem H.L => H.surjIffVal h s v) q)-Vleft fun v:evalMem H.L => H.surjIffVal h s v) *
      Real.log (Fintype.card Bool)/G) ≤ addBd20 R G:= by
  have h1:Vleft (Sum.elim (fun v:evalMem H.L => H.surjIffVal h s v) q) ≤ h+Real.pi*R:= by
    refine vleftLeAdd _ hh hR ?_
    rintro (⟨v,hvAux⟩ | p)
    · simp only [evalMem,mem_insert,mem_singleton] at hvAux
      rcases hvAux with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h,⟨hh,le_rfl⟩,rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h,⟨hh,le_rfl⟩,e⟩
  have h2:= H.hLeVleft hh s
  have h3:0 ≤ Real.log 2:= Real.log_nonneg one_le_two
  rw [addBd20,Fintype.card_bool,Nat.cast_ofNat]
  gcongr
  linarith
/-- 用rec3定义recZLab -/
def recZLab (P:sr5 H K') (Z:sr5 H K) (h s:ℝ):kronT :=
  ((sr5.add (cutWtGt H K) Z).recZMod h s).rec3 .o fun x => (cardEqMap P h (lab (cutWtGt H K) Z h s .o x)).zMod7 F
/-- 推出(cardEqMap P h m).T≠0 -/
theorem nodeNeZero2 {P:sr5 H K'} (hP:(P.recZMod h h).T ≠ 0): ∀ m,(cardEqMap P h m).T ≠ 0:= by
  rintro (_ | _)
  exacts [trivNeZero,hP]
/-- 分情形时用积控制ex -/
theorem symNeLeBd {P:sr5 H K'} (hP:(P.recZMod h h).T ≠ 0) (Z:sr5 H K) (hG:0 < G) (hh:0 ≤ h) (hR:0 ≤ R)
    (hd: ∀ l, ‖H.d l‖ ≤ R):(sr5.add (P.symNe K) Z).ex F h s G ≤ (recZLab F P Z h s).ex F G*addBd20 R G:= by
  have h1:= ((kronT.evalDistinct_6 ((sr5.add (P.symNe K) Z).recZMod h s) .o (lab (P.symNe K) Z h s .o) H.d).trans
    (zComap P Z h s).1).sumLeCard F hG
  have h2:= kronT.zModBd8 F ((sr5.add (cutWtGt H K) Z).recZMod h s) (evalMem H.L) (lab (cutWtGt H K) Z h s) (recEvalMem _ _ h s) aevalMemMem
    (cardEqMap P h) (nodeNeZero2 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (expLeAddBd _ hG hh hR ?_) (kronT.valNonneg16 F _ _)))
  rintro ⟨_ | _,v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]
/-- 用积控制ex -/
theorem symNeBd {P:sr5 H K'} (hP:(P.recZMod h h).T ≠ 0) (Z:sr5 H K) (hG:0 < G) (hh:0 ≤ h) (hR:0 ≤ R)
    (hd: ∀ l, ‖H.d l‖ ≤ R):(recZLab F P Z h s).ex F G ≤ (sr5.add (P.symNe K) Z).ex F h s G*addBd20 R G:= by
  have h1:= kronT.zModBd16 F ((sr5.add (cutWtGt H K) Z).recZMod h s) .o (lab (cutWtGt H K) Z h s .o) (cardEqMap P h) (nodeNeZero2 hP) hG
  have h2:= kronT.expBd16 F ((sr5.add (P.symNe K) Z).recZMod h s) (evalMem H.L) (lab (P.symNe K) Z h s) (recEvalMem _ _ h s) aevalMemMem H.d hG
  exact h1.trans (((zComap P Z h s).2.sumLeCard F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (expLeAddBd _ hG hh hR fun l => .inl (hd l)) (kronT.valNonneg16 F _ _))))
/-- 由keyZero推得zX14 -/
theorem zX14 {P:sr5 H K'} {P':sr5 H K''} (hvAux:(P.recZMod h h).zMod7 F ≤ (P'.recZMod h h).zMod7 F) (Z:sr5 H K) :
    (recZLab F P Z h s).ZXH (recZLab F P' Z h s):= by
  refine keyZero id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e:= fun g => add138 ((sr5.add (cutWtGt H K) Z).recZMod h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a,b,k,x,rfl⟩:= curveSubm.ptsNeMvPoly x
  rcases a with a | a
  exacts [hvAux,le_rfl]
/-- 改写证环化简验证Le -/
theorem addSymNe {P:sr5 H K'} {P':sr5 H K''} (hP:(P.recZMod h h).T ≠ 0) (hvAux:P.ex F h h h ≤ P'.ex F h h h)
    (hG:0 < G) (hh:0 < h) (hR:0 ≤ R) (hd: ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (addBd20 R G^2) (P.symNe K) (P'.symNe K):= by
  intro Z
  have hP':(P'.recZMod h h).T ≠ 0:= fun h0 => (kronT.valPos29 F h hP).not_ge (hvAux.trans_eq (ite_eq_left h0))
  have hv':(P.recZMod h h).zMod7 F ≤ (P'.recZMod h h).zMod7 F:= by
    rwa [ex,ex,kronT.ex,kronT.ex,ite_eq_right hP,ite_eq_right hP',Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at hvAux
  have h1:= symNeLeBd F (s:= s) hP Z hG hh.le hR hd
  have h2:= ((zX14 F (s:= s) hv' Z).sumLeCard F hG).trans (symNeBd F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (addBdPos2 R G).le).trans_eq ?_)
  ring
end APF.FlatR.BlankFlat.sr5
end
end

/- P.M02418 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat.sr5
variable {H:PostCarrier2} {K:Type} [Fintype K] {F:Flat} {h s G R c:ℝ}
omit [Fintype K] in
/-- 由le_rfl推得elimInr58 -/
theorem elimInr58 (A B C:sr5 H K):(sr5.add A (sr5.add B C)).MesEquiv (sr5.add B (sr5.add A C)) :=
  .iteMulNeRightIff (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)
/-- 对n归纳传递Le条件 -/
theorem Le.iterate {A B C:sr5 H K} (h₁:Le F h s G c (sr5.add A C) (sr5.add B C)) (hc:0 ≤ c) (hG:0 < G) (n:ℕ) :
    Le F h s G (c^n) (sr5.add (exMatDiagonal (Fin n) A) C) (sr5.add (exMatDiagonal (Fin n) B) C):= by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (MesEquiv.elimSumType (A:= exMatDiagonal (Fin 0) A) (B:= exMatDiagonal (Fin 0) B) (.iteMulNeRightIff (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn:= pow_nonneg hc n
    have hn':= mul_nonneg hn hc
    have step:Le F h s G (c^n*c) (sr5.add A (sr5.add (exMatDiagonal (Fin n) A) C)) (sr5.add B (sr5.add (exMatDiagonal (Fin n) B) C)) :=
      (((ih.mulOneA A hn hG).mulOne2 (elimInr58 _ _ _) hn hG).trans (h₁.mulOneA _ hc hG) hn).mulOne2
        (elimInr58 _ _ _) hn' hG
    rw [pow_succ]
    refine ((itePropext A _ (finSuccEquiv n).injective).elimSumType C).oneZeroLeOne ?_ hG
    refine ((elimInl7 A).elimSumType C).oneZeroLeOne ((equivSumAssoc _ _ _).oneZeroLeOne ?_ hG) hG
    refine Le.mulOne2 ?_ ((itePropext B _ (finSuccEquiv n).symm.injective).elimSumType C) hn' hG
    exact (step.mulOne2 (equivAssoc2 _ _ _) hn' hG).mulOne2 ((elimExacts B).elimSumType C) hn' hG
variable [Nonempty K] {Y:sr5 H K} {ι:Type} [Fintype ι] {J:ι → Y.O} {g:ℝ}
/-- 改写验证Le -/
theorem sLeStep (k₀:K) (hY:(smMem2 H K).MesEquiv Y) (hg:Y.ex F h h h ≤ (Y.midFldGt J).ex F h h h+Real.exp (g/h))
    (hG:0 < G) (hh:0 < h) (hR:0 ≤ R) (hd: ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (addBd20 R G^2) (sr5.add (smMem2 H K) ((Y.midFldGt J).symNe K)) (sr5.add (sr5.add (Y.midFldGt J) ((mvPEqEval H k₀ g).symNe K)) ((Y.midFldGt J).symNe K)):= by
  have hc:0 ≤ addBd20 R G^2:= sq_nonneg _
  have h0:(Y.recZMod h h).T ≠ 0:= fun e =>
    (Real.exp_pos _).not_ge (((expLeSmMem F hh hh.le).trans (hY.sumLeCard F hh)).trans_eq (ite_eq_left e))
  have hvAux:Y.ex F h h h ≤ (sr5.add (Y.midFldGt J) (mvPEqEval H k₀ g)).ex F h h h :=
    hg.trans (evalNeZero_6 F k₀ g hh ▸ addBd160 F (Y.midFldGt J) (mvPEqEval H k₀ g) hh le_rfl)
  have h1:Le F h s G (addBd20 R G^2) (Y.symNe K) (sr5.add ((mvPEqEval H k₀ g).symNe K) ((Y.midFldGt J).symNe K)) :=
    ((addSymNe F h0 hvAux hG hh hR hd).mulOne2 (symNe2 _ _) hc hG).mulOne2 (swapLeRfl _ _) hc hG
  have h2:= (valBd3 Y J hG).trans (h1.elimSumType (Y.midFldGt J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.elimSumType _).oneZeroLeOne ((h2.mulOne2 (swapLeRfl _ _) hc hG).mulOne2 (equivAssoc2 _ _ _) hc hG) hG
/-- 线性组合估计积的上界 -/
theorem dAt (hY:(smMem2 H K).MesEquiv Y) (hg:Y.ex F h h h ≤ (Y.midFldGt J).ex F h h h+Real.exp (g/h))
    (hh:0 < h) (hs:h ≤ s) (hR:0 ≤ R) (hd: ∀ l, ‖H.d l‖ ≤ R) (hG:s+Real.pi*R ≤ G) (n:ℕ) :
    Real.exp (h*Real.log (n+1)/G)*Real.exp (s*Real.log (Fintype.card K)/G) ≤ (addBd20 R G^2)^(n+1) *
      (Real.exp (h*Real.log (n+1)/G) *
        ((Y.midFldGt J).ex F h s G+Real.exp (g/G)*Real.exp ((s-h)*Real.log (Fintype.card K)/G)) +
        2*((Y.midFldGt J).ex F h h G*Real.exp ((s-h)*Real.log (Fintype.card K)/G))):= by
  obtain ⟨k₀⟩:= ‹Nonempty K›
  have hG0Aux:0 < G:= by nlinarith [Real.pi_pos]
  have hV:= (H.vleftLeAdd2 hh.le hs hR hd).trans hG
  have key:= (sLeStep (s:= s) k₀ hY hg hG0Aux hh hR hd).iterate (sq_nonneg _) hG0Aux (n+1) ((Y.midFldGt J).symNe K)
  have hcard:(Fintype.card (Fin (n+1)):ℝ) = n+1:= by simp
  have low:Real.exp (h*Real.log (n+1)/G)*Real.exp (s*Real.log (Fintype.card K)/G) ≤
      (exMatDiagonal (Fin (n+1)) (smMem2 H K)).ex F h s G:= by
    rw [exp47 F _ hG0Aux hh.le,hcard]
    exact mul_le_mul_of_nonneg_left (expLeSmMem F hG0Aux (hh.le.trans hs)) (Real.exp_pos _).le
  have hD:= symNeLeExp (K:= K) F (Y.midFldGt J) hG0Aux hs
  have hp:= symNeLeExp (K:= K) F (mvPEqEval H k₀ g) hG0Aux hs
  rw [evalNeZero_6 F k₀ g hG0Aux] at hp
  have hX:= (addBd182 F (Y.midFldGt J) ((mvPEqEval H k₀ g).symNe K) hG0Aux hV).trans (add_le_add le_rfl hp)
  have hC:= mul_le_mul_of_nonneg_left hX (Real.exp_pos (h*Real.log (n+1)/G)).le
  rw [← hcard, ← exp47 F _ hG0Aux hh.le,hcard] at hC
  refine low.trans ((((inlLeRfl2 _ _).sumLeCard F hG0Aux).trans ((inlLeRfl2 _ _).sumLeCard F hG0Aux)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (addBd182 F _ _ hG0Aux hV).trans ((add_le_add (addBd182 F _ _ hG0Aux hV) le_rfl).trans ?_)
  linarith
end APF.FlatR.BlankFlat.sr5
end
end

/- P.M74479 -/
section
open Finset
noncomputable section
namespace APF.FlatR.BlankFlat
variable {A ι ρ:Type} [Fintype A] [Fintype ι] [Fintype ρ]
open Classical in
/-- 由L和p构造elimBlank -/
abbrev elimBlank (a:ι → mvMat A):PostCarrier2 where
  L:= Σ i,(a i).L
  X p:= Option ((a p.1).X p.2)
  d p:= (a p.1).d p.2
  wt p o:= o.elim 0 ((a p.1).wt p.2)
  blank _:= none
  hBlankEqZero _:= rfl
/-- 用积定义evalE17 -/
abbrev evalE17 (a:ι → mvMat A) (v:Matrix ρ ι ℚ):sr5 (elimBlank a) (ρ × A) where
  O:= ι
  Z:= Unit
  T i _ k x:= v k.1 i*kronT.recA (X:= fun i => (a i).X) i ((a i).T k.2) x
  w i:= (a i).finsuppStrictBd
/-- 取cardFin为(mvMat.sub9 A).up c -/
def cardFin (ρ A:Type) [Fintype A] (c:ℝ):ρ → mvMat A:= fun _ => (mvMat.sub9 A).up c
open Classical in
/-- 由Option.rec构造rec11 -/
def rec11 (c:ℝ) (k:ρ × A): ∀ l,(mvMat.detCol (cardFin ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none
/-- 改写证rec11为单射 -/
theorem injRec (c:ℝ):Function.Injective (rec11 (ρ:= ρ) (A:= A) c):= by
  classical
  rintro ⟨r,ω⟩ ⟨r',ω'⟩ e
  obtain rfl:r = r':= congrFun e none
  have key: ∀ ω:A,rec11 c (r,ω) (some ⟨r,()⟩) = some ω:= fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]
/-- 按定义证T为一 -/
theorem recEqOne (c:ℝ) (k:ρ × A):(mvMat.detCol (cardFin ρ A c)).T k (rec11 c k) = 1:= by
  refine (ite_eq_left rfl).trans ((arAct21 (X:= fun r => (cardFin ρ A c r).X) (x:= fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))
/-- 逐点得z=rec11 c k -/
theorem jId5 {c:ℝ} {k:ρ × A} {z} (h:(mvMat.detCol (cardFin ρ A c)).T k z ≠ 0):z = rec11 c k:= by
  classical
  obtain ⟨h1,h2⟩:= ite_ne_right_iff.1 h
  obtain ⟨h3,x,hx,h4⟩:= iteNeRightIffNeZeroNeNe h2
  have h5:x () = k.2:= (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r,l⟩
  · exact h1
  · by_cases hr:r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm
variable (s c:ℝ) (a:ι → mvMat A) (v:Matrix ρ ι ℚ)
/-- 由Sum.rec构造adj16 -/
def adj16 (i:ι) (k:ρ × A) (x: ∀ l,(elimBlank a).X l): ∀ l,(adjE s (cardFin ρ A c) a v).X l :=
  Sum.rec (rec11 c k) (Option.rec i x)
/-- 用外延性证明adjEqInl2 -/
theorem adjEqInl2 (i k x):(adjE s (cardFin ρ A c) a v).T (adj16 s c a v i k x) = (evalE17 a v).T i () k x:= by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (injRec c (jId5 h)).symm
  · refine (sum_eq_single (i,k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1:k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2:i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (recEqOne c k)).trans (mul_one _))
        (ite_eq_left rfl)
/-- 推出∃i k x,z=adj16 s c a v i k x -/
theorem zEqAdj (z) (h:(adjE s (cardFin ρ A c) a v).T z ≠ 0): ∃ i k x,z = adj16 s c a v i k x:= by
  obtain ⟨β, -, h1⟩:= exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩:= exists_ne_zero_of_sum_ne_zero h1
  have h3:= jId5 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none),β,fun p => z (.inr (some p)),funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l,rfl,rfl]
/-- 环化简，把suppLeUniv化为和 -/
theorem adjEqBlank (i k x):(adjE s (cardFin ρ A c) a v).suppLeUniv (adj16 s c a v i k x) =
    c+((a i).finsuppStrictBd + ∑ l,(elimBlank a).wt l (x l))-s*Real.log (Fintype.card A):= by
  have h1: ∑ l,(mvMat.detCol (cardFin ρ A c)).wt l (rec11 c k l) = c:= by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (rec11 c k (some p)) 0 (fun _ => (0:ℝ)) = 0
    cases rec11 c k (some p) <;> rfl
  have h2: ∑ l,(mvMat.detCol a).wt l (Option.rec (motive:= (mvMat.detCol a).X) i x l) =
      (a i).finsuppStrictBd + ∑ l,(elimBlank a).wt l (x l):= Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _+(0+0 + -(s*Real.log (Fintype.card A))) = _
  ring
/-- 双向比较，把ex化为积 -/
theorem adjEqExp2 (F:Flat) {c G:ℝ} (hc:c = 0) (hG:0 < G):(adjE s (cardFin ρ A c) a v).ex F G =
    Real.exp (-(s*Real.log (Fintype.card A))/G)*(evalE17 a v).ex F s s G:= by
  let b:= ((evalE17 a v).recZMod s s).up (-(s*Real.log (Fintype.card A)))
  have key:b.ZXH (adjE s (cardFin ρ A c) a v) ∧ (adjE s (cardFin ρ A c) a v).ZXH b:= by
    refine pushInj (fun x => adj16 s c a v (x .o) (x .t) fun l => x (.hidAux l)) ?_ (fun x x' e => ?_)
      (fun x => (adjEqInl2 s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have:x₁ .t = x₂ .t:= e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (rec11 c) this) l
      exacts [e .o rfl,e (.hidAux p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none),rfl,injRec c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i,k,x,rfl⟩:= zEqAdj s c a v z hz
      exact ⟨curveSubm.rec4 i () k x,rfl⟩
    · obtain ⟨i,_,k,x,rfl⟩:= curveSubm.ptsNeMvPoly x
      refine Eq.trans ?_ (adjEqBlank s c a v i k x).symm
      have:= (evalE17 a v).recEqSum s s i () k x
      simp only [kronT.suppLeUniv,add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _+(0 + -(s*Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.sumLeCard F hG) (key.1.sumLeCard F hG)).trans (kronT.exp8 F _ _)
/-- 由O和Z构造srBlank -/
abbrev srBlank:sr5 (elimBlank a) (ρ × A) where
  O:= ι ⊕ ρ × A
  Z:= Unit
  T:= Sum.elim (evalE17 a v).T (sr5.smMem2 (elimBlank a) (ρ × A)).T
  w:= Sum.elim (evalE17 a v).w fun _ => 0
/-- 按定义证明srSmMem -/
theorem srSmMem:(sr5.smMem2 (elimBlank a) (ρ × A)).MesEquiv (srBlank a v) :=
  .iteMulNeRightIff .inr id (fun _ _ => rfl) fun _ => le_rfl
/-- 把midFldGt化为evalE17 a v -/
theorem inlEqEval:(srBlank a v).midFldGt .inl = evalE17 a v:= rfl
/-- 分支取a和cardFin -/
def elim60 (ρ:Type) (a:ι → mvMat A):ι ⊕ ρ → mvMat A:= Sum.elim a (cardFin ρ A 0)
open Classical in
/-- 逐分支定义elimBlankElim -/
def elimBlankElim (o:ι ⊕ ρ × A) (x: ∀ l,(elimBlank a).X l): ∀ l,(elimBlank (elim60 ρ a)).X l
  | ⟨.inl i,l⟩ => x ⟨i,l⟩
  | ⟨.inr r,_⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none
/-- 分类核对kronT.recA的等式 -/
theorem elimInl12 (i:ι) (T:(∀ l,(a i).X l) → ℚ) (x) :
    kronT.recA (X:= fun i => (a i).X) i T x =
      kronT.recA (X:= fun j => (elim60 ρ a j).X) (.inl i) T (elimBlankElim a (.inl i) x):= by
  by_cases h:(∀ j l,j ≠ i → x ⟨j,l⟩ = none) ∧ ∃ y: ∀ l,(a i).X l, ∀ l,x ⟨i,l⟩ = some (y l)
  · obtain ⟨h1,y,hy⟩:= h
    refine (arAct21 h1 hy).trans (arAct21 (X:= fun j => (elim60 ρ a j).X) (i:= .inl i) (x:= y)
      (z:= elimBlankElim a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e),rfl]
  · refine Eq.trans (b:= 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1,y,hy, -⟩:= iteNeRightIffNeZeroNeNe h'
      exact ⟨h1,y,hy⟩
    · obtain ⟨h1,y,hy, -⟩:= iteNeRightIffNeZeroNeNe h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e),y,hy⟩
open Classical in
/-- 构造kronT.recA所需见证 -/
theorem elimInr55 (k:ρ × A) (ω:A) (x) :
    kronT.recA (X:= fun j => (elim60 ρ a j).X) (.inr k.1) ((mvMat.sub9 A).T ω) (elimBlankElim a (.inr k) x) =
      if k.2 = ω ∧ x = (elimBlank a).blank then 1 else 0:= by
  by_cases hx:x = (elimBlank a).blank
  · refine (arAct21 (X:= fun j => (elim60 ρ a j).X) (i:= .inr k.1) (x:= fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j,l⟩,ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (iteNeRightIffNeZeroNeNe h').1 (.inl p.1) p.2 Sum.inl_ne_inr
/-- 由sum_sigma推得elimBlankE -/
theorem elimBlankE (o:ι ⊕ ρ × A) (x) :
    ∑ l,(elimBlank (elim60 ρ a)).wt l (elimBlankElim a o x l) = ∑ l,(elimBlank a).wt l (x l):= by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (elimBlankElim a o x ⟨.inr r,l⟩) 0 (fun _ => (0:ℝ)) = 0
  cases elimBlankElim a o x ⟨.inr r,l⟩ <;> rfl
/-- 由one_apply推得recZX -/
theorem recZX [DecidableEq ρ] (h:ℝ) :
    ((srBlank a v).recZMod h s).ZXH ((evalE17 (elim60 ρ a) (Matrix.fromCols v 1)).recZMod h s):= by
  classical
  refine keyZero (fun x => curveSubm.rec4 (Sum.map id Prod.fst (x .o)) () (x .t) (elimBlankElim a (x .o) fun l => x (.hidAux l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r,l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl),rfl,e .t rfl,e (.hidAux ⟨i,l⟩) rfl,
      congrArg (fun o => elimBlankElim a o (fun l => x₁ (.hidAux l)) ⟨.inr r,l⟩) (e .o rfl)]
  · obtain ⟨o,_,k,x,rfl⟩:= curveSubm.ptsNeMvPoly x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (elimInl12 a i _ x)
    · refine Eq.trans ?_ (congrArg ((1:Matrix ρ ρ ℚ) k.1 k'.1 * ·) (elimInr55 a k' k.2 x).symm)
      change (sr5.smMem2 (elimBlank a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply,Prod.ext_iff,ite_mul,one_mul,zero_mul,eq_comm (a:= k.1),and_assoc,ite_and]
  · obtain ⟨o,_,k,x,rfl⟩:= curveSubm.ptsNeMvPoly x
    refine (sr5.recEqSum _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (sr5.recEqSum _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (elimBlankE a o x).ge
    rcases o with i | k'
    exacts [le_rfl,(add_zero (0:ℝ)).ge]
end APF.FlatR.BlankFlat
end
end

/- P.M01027 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.BlankFlat
/-- 用积定义bound -/
def bound (h s L p:ℝ) (n:ℕ) (R G bs discriminantDeriv:ℝ):ℝ :=
  (sr5.addBd20 R G^2)^(n+1)*(Real.exp (h*Real.log (n+1)/G) *
    (bs^(s/G)+Real.exp (h*Real.log p/G)*Real.exp ((s-h)*L/G)) +
      2*(discriminantDeriv^(h/G)*Real.exp ((s-h)*L/G)))
/-- 用bound控制积 -/
theorem expLeBd (F:Flat) {A ι ρ:Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a:ι → mvMat A) (v:Matrix ρ ι ℚ) {h s R G p c c':ℝ} (hh:0 < h) (hs:h ≤ s) (hR:0 ≤ R)
    (ha: ∀ i,(a i).idealMem ≤ R) (hG:s+Real.pi*R ≤ G) (hp:0 < p) (hc:c = 0) (hc':c' = 0)
    {a':ι ⊕ ρ → mvMat A} (ha': ∀ j,(elim60 ρ a j).ZXH (a' j))
    (hY:(adjE h (cardFin ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (adjE h (cardFin ρ A c) a v).ex F h+p)
    (n:ℕ) :
    Real.exp (h*Real.log (n+1)/G)*Real.exp (s*Real.log (Fintype.card ρ)/G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((adjE s (cardFin ρ A c') a v).ex F s)
        ((adjE h (cardFin ρ A c) a v).ex F h):= by
  have hG0Aux:0 < G:= by nlinarith [Real.pi_pos]
  set Λ:= Real.log (Fintype.card A) with hΛ
  set L:= Real.log (Fintype.card ρ) with hL
  have hK:Real.log (Fintype.card (ρ × A)) = L+Λ:= by
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg:(srBlank a v).ex F h h h ≤ (evalE17 a v).ex F h h h+Real.exp (h*(Real.log p+Λ)/h):= by
    have h1:= ((matComapSm (fun _ => mvMat.ZXH.reflA _) ha' _).sumLeCard F hh).trans hY
    rw [adjEqExp2 _ _ _ F hc hh,adjEqExp2 _ _ _ F hc hh, ← hΛ,neg_div,mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne',Real.exp_add,Real.exp_log hp]
    refine ((recZX h a v h).sumLeCard F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add,mul_left_comm, ← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have key:= sr5.dAt (Y:= srBlank a v) (J:= Sum.inl) (srSmMem a v) hg hh hs hR
    (fun l => ((a l.1).normBd6 l.2).trans (ha l.1)) hG n
  rw [inlEqEval,hK] at key
  have e1:= adjEqExp2 s a v F hc' hG0Aux
  have e2:= adjEqExp2 h a v F hc hG0Aux
  rw [kronT.pow34 F (hh.trans_le hs) hG0Aux, ← hΛ] at e1
  rw [kronT.pow34 F hh hG0Aux, ← hΛ] at e2
  have e3A:= sr5.recLeRflLe F (evalE17 a v) h s s hG0Aux
  rw [bound,e1,e2]
  have f1:Real.exp (s*(L+Λ)/G)*Real.exp (-(s*Λ)/G) = Real.exp (s*L/G):= by
    rw [← Real.exp_add]; congr 1; ring
  have f2:Real.exp ((s-h)*(L+Λ)/G)*Real.exp (-(s*Λ)/G) =
      Real.exp (-(h*Λ)/G)*Real.exp ((s-h)*L/G):= by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have f3A:Real.exp (h*(Real.log p+Λ)/G)*Real.exp (-(h*Λ)/G) = Real.exp (h*Real.log p/G):= by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← f3A, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have e4:= mul_le_mul_of_nonneg_left e3A
    (mul_pos (Real.exp_pos (h*Real.log (n+1)/G)) (Real.exp_pos (-(s*Λ)/G))).le
  linear_combination e4+(Real.exp (h*Real.log (n+1)/G)*Real.exp (h*(Real.log p+Λ)/G) +
    2*(evalE17 a v).ex F h h G)*f2
/-- 验证tendstoGtLog3 -/
theorem tendstoGtLog3 {S:Type} {𝒰:Filter S} {h s:ℝ} (hh:0 < h) (hs:0 < s) (L p:ℝ) (n:ℕ)
    {R G bs discriminantDeriv:S → ℝ} {AnalyticAt3 discriminantDerivTendsto:ℝ} (hR:Tendsto R 𝒰 (𝓝 0)) (hG:Tendsto G 𝒰 (𝓝 s)) (hbs:Tendsto bs 𝒰 (𝓝 AnalyticAt3))
    (tendsto16:Tendsto discriminantDeriv 𝒰 (𝓝 discriminantDerivTendsto)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (discriminantDeriv σ)) 𝒰 (𝓝 (bound h s L p n 0 s AnalyticAt3 discriminantDerivTendsto)):= by
  have hexpAux: ∀ c:ℝ,Tendsto (fun σ => Real.exp (c/G σ)) 𝒰 (𝓝 (Real.exp (c/s))):= fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have hRk36:Tendsto (fun σ => sr5.addBd20 (R σ) (G σ)) 𝒰 (𝓝 (sr5.addBd20 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1:= hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2:= tendsto16.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((hRk36.pow 2).pow _).mul
    (((hexpAux _).mul (h1.add ((hexpAux _).mul (hexpAux _)))).add ((h2.mul (hexpAux _)).const_mul 2))
/-- 清分母时用和控制ϱ -/
theorem powBd335 {h s ϱ p AnalyticAt3 discriminantDerivTendsto:ℝ} (hh:0 < h) (hs:0 < s) (hLamBd3:0 < ϱ) (hp:0 < p)
    (H: ∀ n:ℕ,Real.exp (h*Real.log (n+1)/s)*Real.exp (s*Real.log ϱ/s) ≤
      bound h s (Real.log ϱ) p n 0 s AnalyticAt3 discriminantDerivTendsto):ϱ ≤ AnalyticAt3+ϱ^(1-h/s)*p^(h/s):= by
  have e1:Real.exp (s*Real.log ϱ/s) = ϱ:= by rw [mul_div_cancel_left₀ _ hs.ne',Real.exp_log hLamBd3]
  have e2:Real.exp (h*Real.log p/s) = p^(h/s):= by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have e3A:Real.exp ((s-h)*Real.log ϱ/s) = ϱ^(1-h/s):= by
    rw [Real.rpow_def_of_pos hLamBd3]; congr 1; field_simp
  have e4:sr5.addBd20 0 s = 1:= by simp [sr5.addBd20]
  simp only [bound,e1,e2,e3A,e4,one_pow,one_mul,div_self hs.ne',Real.rpow_one] at H
  have hx:Tendsto (fun n:ℕ => Real.exp (h*Real.log (n+1)/s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n,hn⟩:= ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2*(discriminantDerivTendsto^(h/s)*ϱ^(1-h/s)))).exists
  nlinarith [H n]
/-- 高斯模型中有x≤y+c*D^e -/
theorem xLePow14 {x y c D e:ℝ} (he:0 < e) (H: ∀ p,D < p → x ≤ y+c*p^e):x ≤ y+c*D^e:= by
  have h1:Tendsto (fun p:ℝ => y+c*p^e) (𝓝[>] D) (𝓝 (y+c*D^e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)
end APF.FlatR.BlankFlat
end
end

/- P.M03856 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open BlankFlat in
/-- 清分母时用和控制基数 -/
theorem cardLeSubm (F:Flat) {S C:Type} {𝒰:Filter S} [𝒰.NeBot] {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)]
    (hA: ∀ᶠ σ in 𝒰,Nonempty (𝒜 σ)) {u:C → ∀ σ,mvMat (𝒜 σ)} (hu:TendstoIdealMemH 𝒰 u) {c₀:C}
    (h₀: ∀ᶠ σ in 𝒰,(u c₀ σ).MvPLenD) {h s:ℝ} (hh:0 < h) (hs:h < s) {comapA2 sm2:CardMono C Unit}
    (ValuationMatrixCondition:TagMat3 F 𝒰 h u (fun _ σ => mvMat.sub9 (𝒜 σ)) comapA2) (HsA:TagMat3 F 𝒰 s u (fun _ σ => mvMat.sub9 (𝒜 σ)) sm2)
    {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a:ι → Tag C) (v:Matrix ρ ι ℚ) :
    (Fintype.card ρ:ℝ) ≤ sm2.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,h/s*(a i).h⟩) v +
      (Fintype.card ρ:ℝ)^(1-h/s) *
        ((comapA2.N (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1):ℝ) -
          comapA2.N (fun _:ρ => ⟨(),0⟩) a v)^(h/s):= by
  classical
  have hs0:= hh.trans hs
  have hD:(0:ℝ) ≤ comapA2.N (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1) -
      comapA2.N (fun _:ρ => ⟨(),0⟩) a v:= by
    have:= comapA2.col (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl:i = i':= not_not.1 fun hNeA => hi (Matrix.one_apply_ne hNeA)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine xLePow14 (div_pos hh hs0) fun p hp => ?_
  have hp0:= hD.trans_lt hp
  have hB:= ValuationMatrixCondition (fun _:ρ => ⟨(),0⟩) a v
  have hY:= ValuationMatrixCondition (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1)
  have hBs:= HsA (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,h/s*(a i).h⟩) v
  have hw: ∀ x:ℝ,s*(h/s*x) = h*x:= fun x => by field_simp
  simp only [hw] at hBs
  have hR:Tendsto (fun σ => ∑ i,(u (a i).c σ).idealMem) 𝒰 (𝓝 0):= by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG:Tendsto (fun σ => s+Real.pi * ∑ i,(u (a i).c σ).idealMem) 𝒰 (𝓝 s):= by
    simpa using (hR.const_mul Real.pi).const_add s
  refine powBd335 (discriminantDerivTendsto:= comapA2.N (fun _:ρ => ⟨(),0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (tendstoGtLog3 hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA,h₀,(hY.sub hB).eventually_lt_const hp] with σ hσ hplAux hlt
  refine expLeBd F (fun i => (u (a i).c σ).up (h*(a i).h)) v hh hs.le
    (sum_nonneg fun i _ => mvMat.valNonneg30 _)
    (fun i => single_le_sum (f:= fun i => (u (a i).c σ).idealMem) (fun i _ => mvMat.valNonneg30 _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [mvMat.ZXH.reflA _,hplAux.2.up (mul_zero h).ge]
end APF.FlatR
end
end

/- P.M93518 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.KroneckerTag
section unique
variable {F:Flat} {S C R:Type} {𝒰:Filter S} {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)] {s s':ℝ}
  {u:C → ∀ σ,mvMat (𝒜 σ)} {t:R → ∀ σ,mvMat (𝒜 σ)} {r r':CardMono C R}
/-- 将N值化为r'.N b a m -/
theorem tendstoUniqueEq2 [𝒰.NeBot] (h:TagMat3 F 𝒰 s u t r) (h':TagMat3 F 𝒰 s u t r') {ι κ:Type} [Fintype ι]
    [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ):(r.N b a m:ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)
/-- 改写得TagMat3 F 𝒰 s' u t r -/
theorem hUnique [𝒰.NeBot] (h:TagMat3 F 𝒰 s u t r) (h':TagMat3 F 𝒰 s u t r') (h'':TagMat3 F 𝒰 s' u t r') :
    TagMat3 F 𝒰 s' u t r:= by
  intro ι κ _ _ b a m
  rw [tendstoUniqueEq2 h h']
  exact h'' b a m
end unique
/-- 要求PairUpper含nonempty及idealMem -/
structure PairUpper (F:Flat) {S C:Type} (𝒱:Ultrafilter S) {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)]
    (u:C → ∀ σ,mvMat (𝒜 σ)) (c₀:C) (r:CardMono C Unit):Prop where
  nonempty: ∀ᶠ σ in (𝒱:Filter S),Nonempty (𝒜 σ)
  idealMem:IdealMem (𝒱:Filter S) u
  mvPLeCard:IocEvalIffH F (𝒱:Filter S) u fun (_:Unit) σ => mvMat.sub9 (𝒜 σ)
  plain: ∀ᶠ σ in (𝒱:Filter S),(u c₀ σ).MvPLenD
  hElimNe:TagMat3 F (A:= fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) 1 (injEqMap u)
    (fun _ z => mvMat.sub9 (𝒜 z.2)) r
section topE
variable {A B:Type} [Fintype A] [Fintype B]
/-- 化简得(mvMat.sub9 A).idealMem=0 -/
theorem idealEqZero:(mvMat.sub9 A).idealMem = 0:= by simp [mvMat.idealMem,mvMat.sub9]
/-- 推出(e.evalIff t).MvPLenD -/
theorem evalIff14 {e:mvMat A} (h:e.MvPLenD) {t:ℝ} (ht:0 ≤ t):(e.evalIff t).MvPLenD :=
  ⟨(h.1.evalIff ht).trans (mvMat.evalIff14 t).1,(mvMat.evalIff14 t).2.trans (h.2.evalIff ht)⟩
/-- 推出(e.mul e').MvPLenD -/
theorem inlInr58 {e:mvMat A} {e':mvMat B} (h:e.MvPLenD) (h':e'.MvPLenD):(e.mul e').MvPLenD :=
  ⟨(h.1.mul h'.1).trans mvMat.inlInr58.1,mvMat.inlInr58.2.trans (h.2.mul h'.2)⟩
/-- 双向比较证ex为一 -/
theorem one480 (F:Flat) [Nonempty A] {e:mvMat A} (h:e.MvPLenD) :
    (evalEqZero 1 (mvMat.sub9 A) e).ex F 1 = 1 :=
  (le_antisymm ((mat132 (.reflA _) h.1).sumLeCard F one_pos) ((mat132 (.reflA _) h.2).sumLeCard F one_pos)).trans
    (one13 F zero_le_one 1)
end topE
variable {F:Flat} {S C:Type} {𝒱:Ultrafilter S} {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)]
  {u:C → ∀ σ,mvMat (𝒜 σ)} {c₀:C} {r:CardMono C Unit}
/-- 选取r满足TagMat3 -/
theorem exTagMat (hF:F.IsPoslyHomog) (hu:IdealMem (𝒱:Filter S) u)
    (hb:IocEvalIffH F (𝒱:Filter S) u fun (_:Unit) σ => mvMat.sub9 (𝒜 σ)): ∃ r:CardMono C Unit,r.LocSm2 ∧
      ∀ s > (0:ℝ),TagMat3 F (A:= fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) s (injEqMap u)
        (fun _ z => mvMat.sub9 (𝒜 z.2)) r:= by
  obtain ⟨r,hr,h⟩:= exElimNeFilter hF hu (fun _ => ⟨0,Eventually.of_forall fun _ => idealEqZero.le⟩) hb
  exact ⟨r,hr,fun s hs => TagMat3.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.reflA _, .reflA _⟩)
    fun _ => Eventually.of_forall fun _ => mvMat.evalIff14 _⟩
namespace PairUpper
variable (hF:F.IsPoslyHomog) (W:PairUpper F 𝒱 u c₀ r)
include W
include hF in
set_option maxHeartbeats 600000 in
/-- 用hUnique推出TagMat3 -/
theorem elimNeFilter4 {s:ℝ} (hs:0 < s):TagMat3 F (A:= fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) s
    (injEqMap u) (fun _ z => mvMat.sub9 (𝒜 z.2)) r:= by
  obtain ⟨r', -, h⟩:= exTagMat hF W.idealMem W.mvPLeCard
  exact hUnique (𝒜:= fun z:ℕ × S => 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= injEqMap u) (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2)) W.hElimNe (h 1 one_pos) (h s hs)
include hF in
set_option maxHeartbeats 600000 in
/-- 将r.N化为积 -/
theorem exp55 {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag Unit) (a:ι → C) (m:Matrix κ ι ℚ) (c:ℝ) :
    (r.N b (fun i => ⟨a i,c⟩) m:ℝ) = Real.exp c*r.N b (fun i => ⟨a i,0⟩) m:= by
  obtain ⟨r',mat95,h⟩:= exTagMat hF W.idealMem W.mvPLeCard
  rw [tendstoUniqueEq2 (𝒜:= fun z:ℕ × S => 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= injEqMap u) (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2)) W.hElimNe (h 1 one_pos),tendstoUniqueEq2 (𝒜:= fun z:ℕ × S => 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= injEqMap u) (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2)) W.hElimNe (h 1 one_pos), ← mat95.col]
  simp only [Function.comp_def,Tag.up,zero_add]
/-- 最终有Nonempty (𝒜 z.2) -/
theorem elimNeFilter2: ∀ᶠ z in (isHomEqMat elimNe 𝒱:Filter (ℕ × S)),Nonempty (𝒜 z.2) :=
  filterIff3.2 (Eventually.of_forall fun _ => W.nonempty)
/-- 最终满足MvPLenD条件 -/
theorem elimNeFilter3: ∀ᶠ z in (isHomEqMat elimNe 𝒱:Filter (ℕ × S)),(injEqMap u c₀ z).MvPLenD :=
  filterIff3.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => evalIff14 h (by positivity))
set_option maxHeartbeats 600000 in
/-- 由同余性证r.ackMem为一 -/
theorem ackEqExp:r.ackMem ⟨(),0⟩ ⟨c₀,0⟩ = 1:= by
  refine tendsto_nhds_unique (TagMat3.ackMem (𝒜:= fun z:ℕ × S => 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= injEqMap u) (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2)) F W.hElimNe c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.elimNeFilter3,W.elimNeFilter2] with z hz hA
  exact (one480 F hz).symm
include hF in
/-- 反证时用r.N控制基数 -/
theorem cardLeMul4 {l:ℝ} (h0:0 < l) (h1:l < 1) {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a:ι → Tag C) (v:Matrix ρ ι ℚ) :
    l*(r.N (fun _:ρ => ⟨(),0⟩) a v+Fintype.card ρ -
      r.N (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,l*(a i).h⟩) v:= by
  classical
  have frob:= cardLeSubm F W.elimNeFilter2 W.idealMem.arFm3 W.elimNeFilter3 h0 h1 (W.elimNeFilter4 hF h0)
    W.hElimNe a v
  have hD:(0:ℝ) ≤ r.N (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1) -
      r.N (fun _:ρ => ⟨(),0⟩) a v:= by
    have:= r.col (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl:i = i':= not_not.1 fun hNeA => hi (Matrix.one_apply_ne hNeA)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean:= Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith
include hF in
set_option maxHeartbeats 950000 in
/-- 选取r₂满足PairUpper -/
theorem tagEqMul: ∃ r₂:CardMono (C × C) Unit,
    PairUpper F 𝒱 (fun (c:C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀,c₀) r₂ ∧
    ∀ {ι ρ ι' ρ':Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a:ι → Tag C) (v:Matrix ρ ι ℚ)
      (a':ι' → Tag C) (v':Matrix ρ' ι' ℚ),
      r₂.N (fun _:ρ × ρ' => ⟨(),0⟩) (fun i:ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(),0⟩) a v*r.N (fun _ => ⟨(),0⟩) a' v':= by
  have idealMem:IdealMem (𝒱:Filter S) fun (c:C × C) σ => (u c.1 σ).mul (u c.2 σ):= fun c => by
    obtain ⟨B,hB⟩:= W.idealMem c.1
    obtain ⟨B',hB'⟩:= W.idealMem c.2
    exact ⟨max B B',(hB.and hB').mono fun σ h => (mvMat.max4 ..).trans_le (max_le_max h.1 h.2)⟩
  have mvPLeCard:IocEvalIffH F (𝒱:Filter S) (fun (c:C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_:Unit) σ => mvMat.sub9 (𝒜 σ × 𝒜 σ):= fun c _ => by
    obtain ⟨B,hB⟩:= W.mvPLeCard c.1 ()
    obtain ⟨B',hB'⟩:= W.mvPLeCard c.2 ()
    refine ⟨B*B',fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (kronT.valNonneg16 ..) ((kronT.valNonneg16 ..).trans h.1))
    rw [← mul69,TagTranspose.evalIffE2]
    exact (mat132 ((mvMat.evalIff14 η).1.trans (inlInr58 (mvMat.evalIff14 η) (mvMat.evalIff14 η)).2)
      (.reflA _)).sumLeCard F one_pos
  obtain ⟨r₂, -, h₂⟩:= exTagMat hF idealMem mvPLeCard
  refine ⟨r₂,⟨W.nonempty.mono fun _ _ => inferInstance,idealMem,mvPLeCard,W.plain.mono fun _ h => inlInr58 h h,
    h₂ 1 one_pos⟩,fun a v a' v' => ?_⟩
  have arFm3:TendstoIdealMemH (A:= fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S))
      fun (_:Unit) z => mvMat.sub9 (𝒜 z.2):= fun _ => by simpa only [idealEqZero] using tendsto_const_nhds
  have pulled:TagMat3 F (A:= fun z:ℕ × S => 𝒜 z.2 × 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) 1
      (fun (c:C × C) z => (injEqMap u c.1 z).mul (injEqMap u c.2 z))
      (fun (_:Unit × Unit) z => (mvMat.sub9 (𝒜 z.2)).mul (mvMat.sub9 (𝒜 z.2)))
      (r₂.pull (Tag.tagA id) (Tag.tagA fun _ => ())):= by
    refine TagMat3.congr (𝒜:= fun z:ℕ × S => 𝒜 z.2 × 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= (injEqMap (fun (c:C × C) σ => (u c.1 σ).mul (u c.2 σ))) ∘ id)
      (t:= fun (_:Unit × Unit) z => mvMat.sub9 (𝒜 z.2 × 𝒜 z.2))
      (u':= fun (c:C × C) z => (injEqMap u c.1 z).mul (injEqMap u c.2 z))
      (t':= fun (_:Unit × Unit) z => (mvMat.sub9 (𝒜 z.2)).mul (mvMat.sub9 (𝒜 z.2)))
      (r:= r₂.pull (Tag.tagA id) (Tag.tagA fun _ => ())) F one_pos (TagMat3.pull (𝒜:= fun z:ℕ × S => 𝒜 z.2 × 𝒜 z.2) (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (C:= C × C) (R:= Unit) (s:= 1) (r:= r₂) (u:= injEqMap (fun (c:C × C) σ => (u c.1 σ).mul (u c.2 σ))) (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2 × 𝒜 z.2)) F (h₂ 1 one_pos) id fun _:Unit × Unit => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨mvMat.inlInr58.2,mvMat.inlInr58.1⟩
    rw [injEqMap,injEqMap, ← TagTranspose.evalIffE2]
    exact ⟨.reflA _, .reflA _⟩
  have product:= TagMat3.mul (𝒜:= fun z:ℕ × S => 𝒜 z.2) (ℬ:= fun z:ℕ × S => 𝒜 z.2)
    (𝒰:= (isHomEqMat elimNe 𝒱:Filter (ℕ × S))) (u:= injEqMap u) (u':= injEqMap u)
    (t:= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2)) (t':= fun (_:Unit) z => mvMat.sub9 (𝒜 z.2))
    (r:= r) (r':= r) (r₂:= r₂.pull (Tag.tagA id) (Tag.tagA fun _ => ())) F one_pos W.hElimNe W.hElimNe pulled
    W.idealMem.arFm3 arFm3 W.idealMem.arFm3 arFm3 (W.elimNeFilter2.mono fun _ h => ⟨h,h⟩)
    (fun _ => ⟨(),0⟩) a v (fun _ => ⟨(),0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(),h⟩) _ _) (add_zero 0).symm).trans product
end PairUpper
end APF.FlatR.KroneckerTag
end
end

/- P.M54107 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 用和定义cardElim4 -/
def cardElim4 {C:Type} (r:CardMono C Unit) (c₀:C) {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a:ι → Tag C) (v:Matrix ρ ι ℚ):ℝ :=
  r.N (fun _:ρ => ⟨(),0⟩) a v+Fintype.card ρ -
    r.N (fun _:ρ => ⟨(),0⟩) (Sum.elim a fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1)
open KroneckerTag in
/-- 用cardElim4控制积 -/
theorem cardElimBd {C C':Type} {r:CardMono C Unit} {r':CardMono C' Unit} {r₂:CardMono (C × C') Unit} {c₀:C} {tag10:C'}
    (h₀:r.ackMem ⟨(),0⟩ ⟨c₀,0⟩ = 1) (h₀':r'.ackMem ⟨(),0⟩ ⟨tag10,0⟩ = 1)
    (mul: ∀ {ι ρ ι' ρ':Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a:ι → Tag C) (v:Matrix ρ ι ℚ)
      (a':ι' → Tag C') (v':Matrix ρ' ι' ℚ),
      r₂.N (fun _:ρ × ρ' => ⟨(),0⟩) (fun i:ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(),0⟩) a v*r'.N (fun _ => ⟨(),0⟩) a' v')
    {ι ρ ι' ρ':Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a:ι → Tag C) (v:Matrix ρ ι ℚ) (a':ι' → Tag C') (v':Matrix ρ' ι' ℚ) :
    cardElim4 r c₀ a v*cardElim4 r' tag10 a' v' ≤ cardElim4 r₂ (c₀,tag10) (fun i:ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v'):= by
  obtain ⟨ω⟩:= r₂.hcolsMat
  let e:ρ → Tag C:= fun _ => ⟨c₀,0⟩
  let e':ρ' → Tag C':= fun _ => ⟨tag10,0⟩
  let k:Tag Unit:= ⟨(),0⟩
  have he:(r.N (fun _:ρ => k) e 1:ℝ) = Fintype.card ρ:= by rw [card54,h₀,mul_one]
  have heAux:(r'.N (fun _:ρ' => k) e' 1:ℝ) = Fintype.card ρ':= by rw [card54,h₀',mul_one]
  have len {ι ι':Type} [Fintype ι] [Fintype ι'] (a:ι → Tag C) (v:Matrix ρ ι ℚ) (a':ι' → Tag C')
      (v':Matrix ρ' ι' ℚ):relReal2 ω.M.toMSys (.pow (ρ × ρ') (ω.K k)) (suppLeCard ω k a v a' v') =
        r.N (fun _ => k) a v*r'.N (fun _ => k) a' v':= by
    rw [suppLeCard,eNNRealToRealGt,mul,NNReal.coe_mul]
  have fin {ι ι':Type} [Fintype ι] [Fintype ι'] (a:ι → Tag C) (v:Matrix ρ ι ℚ) (a':ι' → Tag C')
      (v':Matrix ρ' ι' ℚ):ω.M.rel (suppLeCard ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    relNe11 ω k _ _
  have meet {ι':Type} [Fintype ι'] (a':ι' → Tag C') (v':Matrix ρ' ι' ℚ) :
      relReal2 ω.M.toMSys (.pow (ρ × ρ') (ω.K k)) (suppLeCard ω k a v a' v' ⊓ suppLeCard ω k e 1 a' v') =
        cardElim4 r c₀ a v*r'.N (fun _ => k) a' v':= by
    rw [add205 (T:= suppLeCard ω k a v a' v' ⊔ suppLeCard ω k e 1 a' v') (by rw [elim22]; exact fin _ _ _ _)
      (leSupRightLe3 ..) (leSupRightLe3 ..) le_sup_left le_sup_right,elim22,len,len,len,he,cardElim4]
    ring
  have four:= addBd145 (leSupRightLe3 ω k a v a' v') (leSupRightLe3 ω k a v e' 1) (leSupRightLe3 ω k e 1 a' v')
    (leSupRightLe3 ω k e 1 e' 1) (by rw [elim25,elim25,elim22]; exact fin _ _ _ _)
  rw [elim25,elim25,meet,meet,meet,heAux] at four
  have unit:suppLeCard (σ:= ρ) (σ':= ρ') ω k e 1 e' 1 =
      isUnitGtElim ω k (fun _:ρ × ρ' => ⟨(c₀,tag10),0⟩) (1:Matrix (ρ × ρ') (ρ × ρ') ℚ):= by
    simp only [suppLeCard,e,e',Tag.mul,add_zero,Matrix.one_kronecker_one]
  have hLen2:= len e 1 e' 1
  rw [unit,eNNRealToRealGt,he,heAux] at hLen2
  rw [unit,suppLeCard,elim28,hLen2] at four
  rw [cardElim4.eq_1 r',cardElim4.eq_1 r₂,Fintype.card_prod,Nat.cast_mul]
  linarith
section powers
variable {F:Flat} (hF:F.IsPoslyHomog) {S:Type} {𝒱:Ultrafilter S} {l:ℝ} (h0:0 < l) (h1:l < 1)
include hF h0 h1
/-- 归纳时用幂控制乘l的积 -/
private theorem tagLePow (k:ℕ): ∀ {C:Type} {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)] {u:C → ∀ σ,mvMat (𝒜 σ)}
    {c₀:C} {r:CardMono C Unit},KroneckerTag.PairUpper F 𝒱 u c₀ r → ∀ {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a:ι → Tag C) (v:Matrix ρ ι ℚ),l*cardElim4 r c₀ a v^2^k ≤
      (r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,l*(a i).h⟩) v:ℝ)^2^k:= by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero,pow_one,cardElim4] using W.cardLeMul4 hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂,W₂,mul⟩:= W.tagEqMul hF
    have square:= ih W₂ (fun i:ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have cone19:= mul (fun i => ⟨(a i).c,l*(a i).h⟩) v (fun i => ⟨(a i).c,l*(a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at cone19
    simp only [Tag.mul] at square
    rw [cone19,NNReal.coe_mul, ← sq] at square
    have fromColsBound:= cardElimBd W.ackEqExp W.ackEqExp mul a v a v
    rw [pow_succ' 2,pow_mul,pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]
/-- 用r.N控制cardElim4 -/
private theorem cardElimLeMul {C:Type} {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)] {u:C → ∀ σ,mvMat (𝒜 σ)} {c₀:C}
    {r:CardMono C Unit} (W:KroneckerTag.PairUpper F 𝒱 u c₀ r) {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a:ι → Tag C) (v:Matrix ρ ι ℚ) :
    cardElim4 r c₀ a v ≤ r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,l*(a i).h⟩) v:= by
  set N:ℝ:= ↑(r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨(a i).c,l*(a i).h⟩) v)
  have hN:0 ≤ N:= NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα:= hN.trans_lt hlt
  have small:Tendsto (fun k:ℕ => (N/cardElim4 r c₀ a v)^2^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow,le_div_iff₀ (pow_pos hα _)]
  exact tagLePow hF h0 h1 k W a v
end powers
/-- 双向比较，将r.N化为和 -/
theorem elimNeFilter {F:Flat} (hF:F.IsPoslyHomog) {S C:Type} {𝒱:Ultrafilter S} {𝒜:S → Type} [∀ σ,Fintype (𝒜 σ)]
    (hA: ∀ᶠ σ in (𝒱:Filter S),Nonempty (𝒜 σ)) {u:C → ∀ σ,mvMat (𝒜 σ)} (hu:IdealMem (𝒱:Filter S) u)
    (hb:IocEvalIffH F (𝒱:Filter S) u fun (_:Unit) σ => mvMat.sub9 (𝒜 σ)) {c₀:C}
    (h₀: ∀ᶠ σ in (𝒱:Filter S),(u c₀ σ).MvPLenD) {r:CardMono C Unit}
    (hr:TagMat3 F (A:= fun z:ℕ × S => 𝒜 z.2) (isHomEqMat elimNe 𝒱:Filter (ℕ × S)) 1 (injEqMap u)
      (fun _ z => mvMat.sub9 (𝒜 z.2)) r) (hc: ∀ c,r.TagMat c c₀)
    {ι ρ:Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a:ι → C) (v:Matrix ρ ι ℚ) {c:ℝ} (h0:0 ≤ c) :
    (r.N (fun _:ρ => ⟨(),0⟩) (Sum.elim (fun i => ⟨a i,c⟩) fun _:ρ => ⟨c₀,0⟩) (Matrix.fromCols v 1):ℝ) =
      (Real.exp c-1)*r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨a i,0⟩) v+Fintype.card ρ:= by
  have W:KroneckerTag.PairUpper F 𝒱 u c₀ r:= ⟨hA,hu,hb,h₀,hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h:= KroneckerTag.elimLeAdd r ⟨(),0⟩ hc a v h0
    rw [W.exp55 hF _ a v c,KroneckerTag.card54,W.ackEqExp] at h
    linarith
  ·
    have bound:cardElim4 r c₀ (fun i => ⟨a i,c⟩) v ≤ r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨a i,0⟩) v:= by
      have cont:Continuous fun l:ℝ => Real.exp (l*c)*r.N (fun _:ρ => ⟨(),0⟩) (fun i => ⟨a i,0⟩) v:= by
        fun_prop
      have lim:= (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:= Set.Ioi 0))
      rw [zero_mul,Real.exp_zero,one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (cardElimLeMul hF hl.1 hl.2 W _ v).trans_eq (W.exp55 hF _ a v (l*c))
    rw [cardElim4,W.exp55 hF _ a v c] at bound
    linarith
end APF.FlatR
end
end

/- P.M71891 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.TranscendentalEval
end APF.ResGeo.TranscendentalEval
open APF
open APF.ResGeo
open APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 由单调性证明ar23 -/
theorem Arithmetic.Reg.ar23 {s:Sc} {𝒮:Arithmetic.Reg.FamA A n C₀ s} {x} {z ε ε' D D':ℝ} (h:Arithmetic.Reg.IsRatVal d 𝒮 x z ε D) (hε:ε ≤ ε')
    (hD:D ≤ D'):Arithmetic.Reg.IsRatVal d 𝒮 x z ε' D':= fun L hL =>
  let ⟨y,hy,hl⟩:= h L hL
  ⟨y,hy.mono le_rfl hD,hl.mono hε hε⟩
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
/-- 由单调性证最终满足和条件 -/
theorem Arithmetic.Reg.inj2
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) x (y:A.M.F) (L:MSS → ℤ) (z ς e ε D:ℝ),
    (∀ p,Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y ((Arithmetic.Reg.sumEv s)+1) D →
    Arithmetic.Reg.RedFun 𝒮 ς e y x L → ς ≤ ε → e+s.tiA 1 ≤ ε → Arithmetic.Reg.IsRatVal d 𝒮 x z ε D:= by
  filter_upwards [Arithmetic.Reg.arSubIff8 (A:= A) (n:= n) h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.arSubIff7 n (C₀:= C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g,hg⟩:= hL.conj hL'
  exact ⟨g • y,hy.g hA g,
    (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
/-- 选取C满足j -/
theorem Arithmetic.Reg.lamBd28 (C₁:ℕ)
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)] [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:30*C₁+79 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ,C' = 30*C₁+77 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) (j:ℕ) (α z ς e ε D:ℝ) (L:MSS → ℤ)
    (w:A.M.F) (u: ∀ p,(𝒮 p).W.M.F),j < n → α ∈ Set.Icc (0:ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam^C₁) D → D ≤ 2*s.J^2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E,FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) →
    ς+s.tiA 1 ≤ ε → e+4*s.tiA 1 ≤ ε → ε ≤ 1/2 →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D+s.lam^C')):= by
  obtain ⟨C',hAr2,hproj⟩:= Arithmetic.Reg.bLeIsRat (n:= n) hA h₀ (C₁+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C',by omega, ?_⟩
  filter_upwards [hproj,
    Arithmetic.Reg.arSubIff3 (n:= n) hA h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.inj2 (n:= n) hA h₀,
    Arithmetic.Reg.arSubIff7 n (C₀:= C₀) (by omega),
    Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.powBdA19 n 0 1 (Arithmetic.Reg.xLeSr2 (n:ℝ)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s hproj hSupE htrAux mulEqCard ⟨_,erA,pos,anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  clear hAddLeAr hAr2
  have tiA:s.tiA (C₁+1) ≤ s.tiA 1:= anti (by omega)
  have hw₀:0 ≤ winMass (Arithmetic.Reg.srMem s):= by linarith [hw.hLe_7,hw.pos]
  obtain ⟨w',hRatCard, -, hred⟩:= hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift:Arithmetic.Reg.RedFun 𝒮 (ς+s.tiA 1) (e+2*s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L :=
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁,h₂⟩ E hE => by
      have h₃:= hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit: √(n*winMass (Arithmetic.Reg.srMem s)) ≤ 1:= by
    have h₁:(Arithmetic.Reg.erA s) 1 ≤ 1:= by simpa [Arithmetic.Reg.erA] using erA (Nat.zero_le 1)
    have h₂:n*winMass (Arithmetic.Reg.srMem s) ≤ n*(Arithmetic.Reg.erA s) 2:= by gcongr; exact hw.expBd2
    rw [pow_zero,mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y,hy,hlift⟩:= hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit,((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRatCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv,loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)
end
end
end
end

/- P.M88380 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo
end APF.ResGeo
open APF
open APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ} (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
omit h₀ in
/-- 由单调性证明ar30 -/
theorem Arithmetic.Reg.ar30 (C₁:ℝ) (a:ℕ):Arithmetic.Reg.SubIffFam4 d n C₀ C₁ 0 a 0:= by
  filter_upwards [Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.evalEqDep 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s ⟨pos,_⟩ ht 𝒮 z _ _ L _
  refine ⟨0,(IsRat.aevalIff hA).mono (by linarith) (by simp),EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1,DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end
end
end
end

/- P.M17545 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero43
/-- 逐项相加控制距离 -/
theorem distBd28 {X σ:Type} [MetricSpace X] [RMA X] [CAT0 X] (s:Finset σ) (x y:σ → X) :
    dist (boxSum s x) (boxSum s y) ≤ ∑ a ∈ s,dist (x a) (y a):= by
  rw [boxSum,boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    exact (distBd _ _ _ _).trans (add_le_add le_rfl ih)
/-- 化简传递LocU条件 -/
theorem evalModGt {k N:ℕ} [NeZero N] {E:MSS → Fin k → ZMod N} (hE:LocU E) (a:Fin k) :
    LocU fun ω => E ω a :=
  hE.comp (cardEqSubtype (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y,by simp⟩)
/-- 逐点得LocU (smZMod26 E i v) -/
theorem zHom {n N:ℕ} [NeZero N] {E:MSS → Fin (n+1) → ZMod N} (hE:LocU E) (i:Fin n) (v:ℤ) :
    LocU (smZMod26 E i v):= by
  let φ:(Fin (n+1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc+v*e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases h:a = i
      · simp [h]
        ring
      · simp [h]
  have ne:i.succ ≠ i.castSucc:= (Fin.castSucc_lt_succ (i:= i)).ne'
  have surj:Function.Surjective φ:= fun y => by
    let y':Fin (n+1) → ZMod N:= Fin.snoc (α:= fun _ => ZMod N) y 0
    refine ⟨fun b => y' b-if b = i.castSucc then v*y' i.succ else 0,funext fun a => ?_⟩
    by_cases ha:a = i
    · subst ha
      simp [φ,y',ne,Fin.snoc_castSucc]
    · simp [φ,y',ha,Fin.snoc_castSucc]
  exact hE.comp (cardEqSubtype φ surj)
/-- 对b归纳得q b<q a -/
theorem succStepLt {n:ℕ} {q:ℕ → ℕ} {J:ℝ} (hJA:1 < J) (hq: ∀ i < n,(q (i+1):ℝ)*J^45 ≤ q i)
    (hq2Aux: ∀ i,2 ≤ q i) {a b:ℕ} (hab:a < b) (hb:b ≤ n):q b < q a:= by
  induction b with
  | zero => omega
  | succ b ih =>
    have step:q (b+1) < q b:= by
      have h1:= hq b (by omega)
      have h2:(1:ℝ) < J^45:= one_lt_pow₀ hJA (by norm_num)
      have h3:(2:ℝ) ≤ q (b+1):= by exact_mod_cast hq2Aux (b+1)
      exact_mod_cast (by nlinarith:(q (b+1):ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step
/-- 整数运算得c.name a≠c.name b -/
theorem nameNe {n:ℕ} {q:ℕ → ℕ} [∀ i,NeZero (q i)] (c:MvPCases n q) {J:ℝ} (hJA:1 < J)
    (hq: ∀ i < n,(q (i+1):ℝ)*J^45 ≤ q i) (hq2Aux: ∀ i,2 ≤ q i) {a b:ℕ} (hab:a ≠ b) (ha:a ≤ n)
    (hb:b ≤ n):c.name a ≠ c.name b:= by
  intro h
  have e:q a-2 = q b-2:= congrArg Prod.fst h
  have:= hq2Aux a
  have:= hq2Aux b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have:= succStepLt hJA hq hq2Aux h' hb
    omega
  · have:= succStepLt hJA hq hq2Aux h' ha
    omega
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense]
/-- 逐点，将数乘写作univA值 -/
theorem univ25 {n:ℕ} {l:ℝ≥0} {η:ℝ} {D:DigMod W} (L:GoodTower D η l) (h:ResGeo.WinOK p η l)
    {F:MSS → Fin n → ZMod (p^n)} (hF:LocU F) (g:MixRen):g • univA L n F = univA L n (moveVar g F):= by
  rw [univA,univA,span2]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm,((L.good (n-a)).matGtBase h (Nat.sub_le n a)).1.eqv g _ (evalModGt hF a)]
  rfl
/-- 用1/2控制距离 -/
theorem distBd162 {n:ℕ} {l θ R:ℝ≥0} {t J η:ℝ} {D:DigMod W} (L:GoodTower D η l)
    (h:ResGeo.WinOK p η l) (hN:NumHt p n l θ R t J) {j:ℕ} (hj:j ≤ n) {A C:MSS → ZMod (p^n)}
    (hA:LocU A) (hC:LocU C) (hτ:eventProb (fun ω => A ω ≠ C ω) ≤ 2*J⁻¹^3) :
    dist (toNNRealSubm2 η l • (L.G j).up n A) (toNNRealSubm2 η l • (L.G j).up n C) ≤ 1/2:= by
  have r:= (L.good j).matGtBase h hj
  have hJA:16 ≤ J:= by nlinarith [hN.existsNeZeroInjective.2.1,hN.existsNeZeroInjective.2.2]
  have hi:J⁻¹ ≤ 1/16:= by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJA
  have hi0Aux:0 ≤ J⁻¹:= inv_nonneg.2 (by linarith)
  have inl57:0 ≤ 2*J⁻¹^3:= by positivity
  have hτ2:2*J⁻¹^3 ≤ 1/2:= by
    have:= pow_le_pow_left₀ hi0Aux hi 3
    norm_num at this ⊢
    linarith
  have m:= distLeBinEnt2 (eqvSmul r.1.eqv (toNNRealSubm2 η l)) (valIffComap.1 (r.2.2.1.smul (toNNRealSubm2 η l))) hA hC hτ hτ2
  have hcard:Real.log (Fintype.card (ZMod (p^n))) ≤ J:= by
    rw [ZMod.card,Nat.cast_pow,Real.log_pow]
    exact hN.existsNeZeroInjective.1.trans hN.existsNeZeroInjective.2.2
  have hlo:(toNNRealSubm2 η l:ℝ) ≤ l:= by
    rw [toNNRealSubm2,Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.eta_pos,l.2]
  have hsq: √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*Real.log (Fintype.card (ZMod (p^n)))) ≤
      √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f:= hN.binBd
  have s0:= Real.sqrt_nonneg (Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)
  have s1:= Real.sqrt_nonneg
    (Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*Real.log (Fintype.card (ZMod (p^n))))
  have analyticAtA:(0:ℝ) ≤ toNNRealSubm2 η l:= NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]
end PrNeZero43
/-- 用δ+1/2控制距离 -/
theorem top10:PrNeZero43:= by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq hq2Aux hI hu hA hvAux hE dependsOn18
  have hJA:16 ≤ J:= by nlinarith [hN.existsNeZeroInjective.2.1,hN.existsNeZeroInjective.2.2]
  have hJ1:(1:ℝ) < J:= by linarith
  have hi1:(i:ℕ)+1 ≤ n:= i.2
  have hSumNeZero:= (c.topE i).1
  have hLLeY:= (c.topE i).2
  set g:= (c.box i).g v with hg
  have hEval4:Renaming g.1 I:= by
    refine ((c.box i).suppAlg v).mono ?_
    rw [hSumNeZero,hLLeY]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le,Finset.singleton_subset_iff.2 (hI (i+1) hi1)⟩
  have hfix: ∀ a:Fin n,a ≠ i → moveVar g (c.X a) = c.X a:= by
    intro a ha
    by_cases ha':(a:ℕ) = i+1
    · have:= (c.box i).mvPolynomialInl_2 v
      rw [hLLeY] at this
      rcases a with ⟨a,ha2Aux⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.zId2 ((c.box i).suppAlg v) ?_ (dependsCoord _ _)
      rw [hSumNeZero,hLLeY,Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨PrNeZero43.nameNe c hJ1 hq hq2Aux (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        PrNeZero43.nameNe c hJ1 hq hq2Aux ha' a.2.le hi1⟩
  have hSmSF2:moveVar g (c.X i) = mvPPoly2 (c.X i) fun ω => (v:ℤ)*lieLeNorm (c.X (i+1)) ω:= by
    have:= (c.box i).mvPolynomialInl v
    rw [hSumNeZero,hLLeY] at this
    exact this
  have hUnitGt: ∀ a:ℕ,a ≤ n → DetBy (c.X a) (smSz I):= fun a ha =>
    ILeSqLe.smSz2 ((dependsCoord _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs: ∀ {k:ℕ} (f:Fin k → ℕ),(∀ a,f a ≤ n) →
      DetBy (fun ω a => sm2 (p^n) (lieLeNorm (c.X (f a))) ω) (smSz I):= fun f hf ω ω' e =>
    funext fun a => by
      show ((lieLeNorm (c.X (f a)) ω:ℤ):ZMod (p^n)) = ((lieLeNorm (c.X (f a)) ω':ℤ):ZMod (p^n))
      rw [lieLeNorm,lieLeNorm,hUnitGt _ (hf a) ω ω' e]
  have hB:LocU (smZMod26 E i v):= PrNeZero43.zHom hE i v
  have hBI:Indep (smZMod26 E i v) (smSz I) :=
    ENNIsDns.indep3 dependsOn18 fun ω ω' e => by unfold smZMod26; rw [e]
  have adicAbvA:DetBy (smSz I) (moveVar g⁻¹ (smSz I)):= by
    have d:DetBy (moveVar g (smSz I)) (smSz I) :=
      ILeSqLe.smSz2 (ExpDep.dependsOn5 hEval4 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [zId8] using DependsA.loc14 d g⁻¹
  have hF:LocU (moveVar g⁻¹ (smZMod26 E i v)):= hB.locA g⁻¹
  have hFI:Indep (moveVar g⁻¹ (smZMod26 E i v)) (smSz I):= ENNIsDns.indep2 (hBI.locA g⁻¹) adicAbvA
  set F':MSS → Fin n → ZMod (p^n):= fun ω a => moveVar g⁻¹ (smZMod26 E i v) ω a+sm2 _ (lieLeNorm (c.X a)) ω with submoduleZMod_137
  have hF':LocU F':= (ENNIsDns.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key:= hA _ hF hFI
  rw [← dist_smul g,isoWithEq,isoWithEq,PrNeZero43.univ25 L hP hF' g,PrNeZero43.univ25 L hP hF g,
    zId7] at key
  have hC: ∀ ω a,moveVar g F' ω a = smZMod26 E i v ω a+sm2 _ (lieLeNorm (moveVar g (c.X a))) ω:= fun ω a => by
    rw [← congrFun (congrFun (zId7 g (smZMod26 E i v)) ω) a]
    rfl
  have hAU:LocU (smZMod26 (fun ω a => E ω a+sm2 _ (lieLeNorm (c.X a)) ω) i v) :=
    PrNeZero43.zHom (ENNIsDns.shift hE dependsOn18 (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC: ∀ a,a ≠ i → (fun ω => smZMod26 (fun ω a => E ω a+sm2 _ (lieLeNorm (c.X a)) ω) i v ω a) =
      fun ω => moveVar g F' ω a:= fun a ha => funext fun ω => by
    rw [hC,hfix a ha]
    simp [smZMod26,ha]
  have hNeA:c.name i ≠ c.name (i+1):= PrNeZero43.nameNe c hJ1 hq hq2Aux (by omega) i.2.le hi1
  have hind:Indep (c.X i) fun ω => (v:ℤ)*lieLeNorm (c.X (i+1)) ω :=
    ENNIsDns.indep2 (AbsLeEqCard.indepCoord hNeA) fun ω ω' e => by simp only [lieLeNorm,e]
  have hInrGt_2:= smLePow (AbsLeEqCard.coord2 (hq2Aux i) _) hind (m:= v*q (i+1)) fun ω => by
    have hlt:= ZMod.val_lt (c.X (i+1) ω)
    simp only [lieLeNorm]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have htRank: ∀ ω,smZMod26 (fun ω a => E ω a+sm2 _ (lieLeNorm (c.X a)) ω) i v ω i ≠ moveVar g F' ω i →
      lieLeNorm (mvPPoly2 (c.X i) fun ω => (v:ℤ)*lieLeNorm (c.X (i+1)) ω) ω ≠ lieLeNorm (c.X i) ω+(v:ℤ)*lieLeNorm (c.X (i+1)) ω:= by
    intro ω hNeA heq
    apply hNeA
    rw [hC,hSmSF2]
    have e1:lieLeNorm (c.X (i.castSucc:ℕ)) ω = lieLeNorm (c.X i) ω:= rfl
    have e2:lieLeNorm (c.X (i.succ:ℕ)) ω = lieLeNorm (c.X (i+1)) ω:= rfl
    simp only [smZMod26,sm2,heq]
    push_cast
    rw [e1,e2]
    ring
  have bound:((v:ℝ)*q (i+1))/q i ≤ 2*J⁻¹^3:= by
    have hDegNeZero:(0:ℝ) < q i:= by
      have:= hq2Aux i
      exact_mod_cast (by omega:0 < q i)
    have hq1Aux:= hq i i.2
    have hJ0Aux:0 < J:= by linarith
    have hi0Aux:0 ≤ J⁻¹:= inv_nonneg.2 hJ0Aux.le
    have hOneBd48:J⁻¹ ≤ 1:= inv_le_one_of_one_le₀ hJ1.le
    have h5:J⁻¹^5 ≤ 2*J⁻¹^3:= by
      have:= pow_le_pow_of_le_one hi0Aux hOneBd48 (by norm_num:3 ≤ 5)
      have:= pow_nonneg hi0Aux 3
      linarith
    have e:J⁻¹^5*((q (i+1):ℝ)*J^45) = q (i+1)*J^40:= by
      field_simp
    rw [div_le_iff₀ hDegNeZero]
    calc (v:ℝ)*q (i+1) ≤ q (i+1)*J^40:= by
          rw [mul_comm]
          gcongr
      _ = J⁻¹^5*((q (i+1):ℝ)*J^45):= e.symm
      _ ≤ J⁻¹^5*q i:= by gcongr
      _ ≤ 2*J⁻¹^3*q i:= by gcongr
  have hτ:= (ENNIsDns.mesSmLe htRank).trans (hInrGt_2.trans bound)
  refine (dist_triangle _ (APF.RMA.box (univA L n (moveVar g F')) (g • u)) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((distBd17 _ _ _).trans ((PrNeZero43.distBd28 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha,dist_self]) (by simp)]
  exact PrNeZero43.distBd162 L hP hN (Nat.sub_le _ _) (PrNeZero43.evalModGt hAU i)
    (PrNeZero43.evalModGt (hF'.locA g) i) hτ
end Arithmetic.E.DnsEstimates
end
end

/- P.M12213 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul APF.ResGeo.ENNIsDns RMA
namespace PrNeZero32
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {Q:ℕ} [NeZero Q] {Δ Γ Θ:Type}
omit [NeZero p] in
/-- 改写证合并两次box运算 -/
theorem smulMatEq {D:MSS → Γ} {T:MSS → Θ} {V:MSS → Δ} (h:Indep D T) (hV:DetBy V T) {a:W.M.F}
    (ha:ResGeo.StabFix T a) (l:ℝ≥0):(APF.RMA.box (l • entF W D) (APF.RMA.box a (l • entF W V))) = (APF.RMA.box a (l • entF W (pairV D V))):= by
  have boundRange:= (matH (W:= W) h.1).smul l
  have mvPLam:ResGeo.StabFix D (l • entF W D):= smMat7 (smMat3 h.1) l
  have fVA:ResGeo.StabFix T (l • entF W V):= (smMat7 (smMat3 (h.2.1.rootConjecture hV)) l).mono hV
  rw [(entropyindep (indep2 h hV)).1,boxE,boxMidEqL a,(dist3 h boundRange mvPLam fVA ha).2]
  exact boxMidEqL _ _
omit [NeZero Q] in
/-- 把APF.RMA.box化为stabProj -/
theorem indepIndepEq {j:ℕ} {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} {l:ℝ≥0} {Y:PPF W j}
    (hY:EqvIndep Z x a l Y) (ha:ResGeo.StabFix Z a) {D E:MSS → ZMod (p^j)} (hu:LocU (pairV D E))
    (hi:Indep (pairV D E) Z) :
    (APF.RMA.box (l • entF W D) (Y E)) = stabProj (pairV D E) (APF.RMA.box a (l • entF W (pairV D (mvPPoly2 (x ∘ Z) (lieLeNorm E))))):= by
  obtain ⟨-, sub14,hIndep44⟩:= indepIff.1 hu
  have frameFrame:Indep D (pairV Z E):= indep2 (indepGt2 hIndep44 hi) (zAux (smInj2 _ _) (smInj _ _))
  have fVA:DetBy (mvPPoly2 (x ∘ Z) (lieLeNorm E)) (pairV Z E):= by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,mvPPoly2,lieLeNorm] at heq ⊢; simp [heq])
  have prA:ResGeo.StabFix (pairV Z E) (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E)))) :=
    smMatGt (ha.mono (smInj _ _)) (smMat7 (smMat3 ((frameFrame.2.1).rootConjecture fVA)) l |>.mono fVA)
  rw [hY.2 E sub14 (indep3 hi (smInj2 _ _)),eqvIndep,projMonoEq (by (intro ω ω' heq; simp only [lieLeNorm] at heq ⊢; simp [heq])) (zInj E),
    ← distUEq frameFrame (smInj2 _ _) ((matH (W:= W) frameFrame.1).smul l) (smMat7 (smMat3 frameFrame.1) l) prA,
    smulMatEq frameFrame fVA (ha.mono (smInj _ _))]
/-- 由单调性证J对积的封闭性 -/
theorem powLeBinEnt {n j:ℕ} {l θ R:ℝ≥0} {t J:ℝ} (hN:NumHt p n l θ R t J) (hj:j ≤ n) (hQ:Real.log Q ≤ J) :
    J⁻¹^3 ≤ 1/2 ∧
      4*l * √(Real.binEntropy (J⁻¹^3)+J⁻¹^3*Real.log (Fintype.card (ZMod (p^j) × ZMod Q))) ≤ 1:= by
  obtain ⟨hn,ht,htJ⟩:= hN.existsNeZeroInjective
  have hJA:16 ≤ J:= by nlinarith
  have hp:(1:ℝ) ≤ p:= by exact_mod_cast (Fact.out:p.Prime).one_le
  have lp:0 ≤ Real.log p:= Real.log_nonneg hp
  have card:Real.log (Fintype.card (ZMod (p^j) × ZMod Q)) ≤ 2*J:= by
    rw [Fintype.card_prod,ZMod.card,ZMod.card,Nat.cast_mul,Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q),Real.log_pow]
    have:(j:ℝ)*Real.log p ≤ n*Real.log p:= mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have mvPowerSeriesConstantCoeff_5:0 < J⁻¹^3:= by positivity
  have hOneBd28:2*J⁻¹^3 ≤ 2⁻¹:= by
    have:J⁻¹ ≤ 16⁻¹:= inv_anti₀ (by norm_num) hJA
    have:J⁻¹^3 ≤ 16⁻¹^3:= pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono:Real.binEntropy (J⁻¹^3) ≤ Real.binEntropy (2*J⁻¹^3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨mvPowerSeriesConstantCoeff_5.le,by linarith⟩ ⟨by linarith,hOneBd28⟩ (by linarith)
  have inner:J⁻¹^3*Real.log (Fintype.card (ZMod (p^j) × ZMod Q)) ≤ 2*J⁻¹^3*J:= by
    nlinarith
  have root:= Real.sqrt_le_sqrt (add_le_add mono inner)
  have:= hN.binBd
  have analyticAtA:(0:ℝ) ≤ l:= l.2
  have s0:= Real.sqrt_nonneg (Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)
  exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_left root analyticAtA]⟩
end PrNeZero32
open PrNeZero32 in
/-- 验证数乘满足NumHt -/
theorem zModLoc3:PrNeZero32:= by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E,sub14,hBddDeg2⟩:= isRatLeSqrt (ZMod (p^j)) hs.loc
  obtain ⟨D,uD,frameFrame⟩:= isRatLeSqrt (ZMod (p^j)) (sub14.1.evalEqZero hs.loc)
  have hIndep44:Indep D E:= indep2 frameFrame (smInj _ _)
  have hOneVec:Indep (pairV D E) Z:= (indep12 frameFrame hBddDeg2).symm
  set E':MSS → ZMod (p^j):= fun ω => E ω+D ω with hEImpl
  have hAdjE:DetBy E' (pairV D E):= by rw [hEImpl]; (intro ω ω' heq; simp only [pairV,Prod.mk.injEq] at heq ⊢; simp [heq])
  obtain ⟨eAux,hShift_6⟩:= shift sub14 hIndep44.symm (smInjSm D)
  have part:DetBy (pairV D E) (pairV D E'):= fun ω ω' e => by
    simp only [pairV,Prod.mk.injEq,hEImpl] at e ⊢
    exact ⟨e.1,by simpa [e.1] using e.2⟩
  have hIndep68:Indep (pairV D E') Z:= indep3 hOneVec (zAux (smInj _ _) hAdjE)
  refine sumA3 hY.1 (eqvSmul eqvSm l) (finLI sub14 uD hIndep44.symm) ?_
  rw [boxMidEqL (Y _),boxMidEqL (Y E),indepIndepEq hY hs.fix (finLI uD eAux hShift_6.symm) hIndep68,
    indepIndepEq hY hs.fix (finLI uD sub14 hIndep44) hOneVec,projMonoEq (zAux (smInj _ _) hAdjE) part]
  set S:ZMod (p^j) × ZMod (p^j) → ℤ:= fun c => (c.1.val:ℤ)+c.2.val-((c.2+c.1).val:ℤ) with hS
  have size: ∀ ω, |(S (pairV D E ω):ℝ)| ≤ m ∧ (p:ℤ)^j ∣ S (pairV D E ω):= fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁:= (ZMod.val_lt (D ω)); have h₂:= ZMod.val_lt (E ω); have h₃:= ZMod.val_lt (E ω+D ω)
      have b₁:((D ω).val:ℝ) ≤ (p:ℝ)^j:= by exact_mod_cast h₁.le
      have b₂:((E ω).val:ℝ) ≤ (p:ℝ)^j:= by exact_mod_cast h₂.le
      have b₃:((E ω+D ω).val:ℝ) ≤ (p:ℝ)^j:= by exact_mod_cast h₃.le
      simp only [hS,pairV]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1,(Nat.cast_nonneg (D ω).val:(0:ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val:(0:ℝ) ≤ _),(Nat.cast_nonneg (E ω+D ω).val:(0:ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS,pairV]
      push_cast
      simp
      abel
  obtain ⟨g,⟨dualNumberModel,mvPolynomialInl⟩,ga⟩:= hP (pairV D E) S hOneVec size
  have explicitBounds_11:moveVar g D = D:= vIdL dualNumberModel (smInj _ _)
  have hLocEqV:moveVar g E' = E':= vIdL dualNumberModel hAdjE
  set V:= pairV D (mvPPoly2 (x ∘ Z) (lieLeNorm E')) with hV
  have fVA:DetBy V (pairV Z (pairV D E)):= by rw [hV,hEImpl]; (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,mvPPoly2,lieLeNorm] at heq ⊢; simp [heq])
  have locFinrankCondition:Loc V:= (hs.loc.evalEqZero hOneVec.1).rootConjecture fVA
  rw [← smMat11 (pairV D E) _ g dualNumberModel,loc3,dualNumberModel]
  refine (distBd12 _ _ _).trans ?_
  have gVA:moveVar g V = pairV D (mvPPoly2 (moveVar g (x ∘ Z)) (lieLeNorm E')):= by
    show pairV (moveVar g D) (mvPPoly2 (moveVar g (x ∘ Z)) (lieLeNorm (moveVar g E'))) = _
    rw [explicitBounds_11,hLocEqV]
  rw [isoWithEq,smul_comm,locE g locFinrankCondition,gVA]
  refine (distBd _ _ _ _).trans ?_
  have iX:Indep (x ∘ Z) (pairV D E):= indep3 hOneVec.symm fun ω ω' e => by simp only [Function.comp,e]
  obtain ⟨u₁,i₁⟩:= indep7 (V:= lieLeNorm E') hs.valE2 iX (by rw [hEImpl]; (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,lieLeNorm] at heq ⊢; simp [heq]))
  obtain ⟨lamSm,i₂⟩:= indep7 (V:= lieLeNorm E) hs.valE2 iX (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,lieLeNorm] at heq ⊢; simp [heq]))
  obtain ⟨u₃,i₃⟩:= indep7 (V:= lieLeNorm D) lamSm i₂ (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,lieLeNorm] at heq ⊢; simp [heq]))
  have hRangeEqZMod:LocU V:= finLI uD u₁ (indep2 i₁ (smInj _ _)).symm
  have hHV:= hRangeEqZMod.locA g
  rw [gVA] at hHV
  have hValEqValIff:= finLI uD u₃ (indep2 i₃ (smInj _ _)).symm
  have statement_eq_proof_type:entF W (pairV D (mvPPoly2 (x ∘ Z) (lieLeNorm E))) = entF W (pairV D (mvPPoly2 (mvPPoly2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D))):= by
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [pairV,mvPPoly2,lieLeNorm,Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁,e₂⟩:= e
    · rw [e₁] at e₂
      exact ⟨e₁,add_right_cancel e₂⟩
    · exact ⟨e₁,by rw [e₂,e₁]⟩
  have hpr:eventProb (fun ω => pairV D (mvPPoly2 (moveVar g (x ∘ Z)) (lieLeNorm E')) ω ≠ pairV D (mvPPoly2 (mvPPoly2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D)) ω) ≤
      J⁻¹^3:= by
    refine (mesSmLe fun ω hNeA => ?_).trans mvPolynomialInl
    intro heq
    apply hNeA
    simp only [pairV,mvPPoly2,Prod.mk.injEq,true_and]
    rw [heq]
    simp only [mvPPoly2,hS,lieLeNorm,hEImpl,pairV,Function.comp]
    push_cast
    ring
  obtain ⟨mulReal,dimA⟩:= powLeBinEnt hN hj hs.size.2.2
  have opTgt:= distLeBinEnt2 (eqvSmul (eqvSm (W:= W)) l) (valIffComap.1 ((sm68 (W:= W)).smul l)) hHV hValEqValIff hpr mulReal
  rw [statement_eq_proof_type]
  linarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M40101 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 构造LocU所需见证 -/
private theorem bijIffInverseGt {α β:Type} [Fintype α] [Fintype β] {V:MSS → α} (h:LocU V) (f:α → β) (g:β → α)
    (hl: ∀ x,g (f x) = x) (hr: ∀ y,f (g y) = y):LocU fun ω => f (V ω) :=
  IndepIsDns.equivOfBijective h (Function.bijective_iff_has_inverse.2 ⟨g,hl,hr⟩)
/-- 改写证核对hyEq的box变换 -/
private theorem hyEq {Γ Δ:Type} {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {Z:MSS → Γ} {Z':MSS → Δ}
    (h:Indep Z Z') {x y y':W.M.F} (hN:IsPolar x) (hx:StabFix Z x) (hy:StabFix Z' y) (hy':StabFix Z' y') :
    (APF.RMA.box y' (APF.RMA.box x y)) = (APF.RMA.box x (APF.RMA.box y y')):= by
  rw [boxMidEqL y' (APF.RMA.box x y),(dist3 h hN hx hy hy').2]
/-- 化简证shiftProj与pre换序 -/
theorem hEInd:PrNeZero52:= by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E',hEImpl,ind⟩:= isRatLeSqrt (ZMod (p^(j+1))) hE.1
  have u:LocU (pairV E E'):= indepIff.2 ⟨hE,hEImpl,ind.symm⟩
  obtain ⟨κ,hκ⟩:= zMod20 (p:= p) j
  have four:LocU fun ω => ((digitAt p 0 (E ω),digitAt p 0 (E' ω)),(down p j (E ω),down p j (E' ω))) :=
    (IndepIsDns.equivOfBijective u ((bijGtMod2 j).prodMap (bijGtMod2 j))).comp
      (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _))
  let N:MSS → ZMod p:= digitAt p 0 ∘ E
  let N':MSS → ZMod p:= digitAt p 0 ∘ E'
  let L:MSS → ZMod (p^j):= down p j ∘ E
  let L':MSS → ZMod (p^j):= down p j ∘ E'
  let S:MSS → ZMod (p^j):= fun ω => L ω+L' ω
  have hA:LocU (pairV N (pairV N' (pairV L' S))):= bijIffInverseGt four (fun x => (x.1.1,(x.1.2,(x.2.2,x.2.1+x.2.2))))
    (fun y => ((y.1,y.2.1),(y.2.2.2-y.2.2.1,y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB:LocU (pairV N' (pairV N (pairV S L'))):= bijIffInverseGt four (fun x => (x.1.2,(x.1.1,(x.2.1+x.2.2,x.2.2))))
    (fun y => ((y.2.1,y.1),(y.2.2.1-y.2.2.2,y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC:LocU (pairV N (pairV N' (pairV L L'))):= bijIffInverseGt four (fun x => (x.1.1,(x.1.2,x.2)))
    (fun y => ((y.1,y.2.1),y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨iccSelf,hA₁,iA⟩:= indepIff.1 hA
  obtain ⟨hIndepIff_12,hA₂,hIndep7⟩:= indepIff.1 hA₁
  obtain ⟨hIndepIff5,uS, -⟩:= indepIff.1 hA₂
  obtain ⟨-, hB₁,iMemRules⟩:= indepIff.1 hB
  obtain ⟨-, -, iB'⟩:= indepIff.1 hB₁
  obtain ⟨-, hC₁,iC⟩:= indepIff.1 hC
  obtain ⟨-, hMono10,fractionRing_15⟩:= indepIff.1 hC₁
  obtain ⟨hIndepIffAddGt, -, hFilter5⟩:= indepIff.1 (IndepIsDns.addGt2 u)
  have hAdd76:DetBy (pairV N' fun ω => E ω+E' ω) (pairV N' (pairV N S)):= fun ω ω' e => by
    simp only [pairV,Prod.mk.injEq,N,N',S,L,L',Function.comp] at e ⊢
    refine ⟨e.1,(bijGtMod2 j).1 ?_⟩
    simp only [Prod.mk.injEq,zMod5,hκ]
    rw [e.2.2,e.1,e.2.1]
    exact ⟨rfl,rfl⟩
  have hAdd95:DetBy (pairV N' (pairV N S)) (pairV N' fun ω => E ω+E' ω):= fun ω ω' e => by
    simp only [pairV,Prod.mk.injEq,N,N',S,L,L',Function.comp] at e ⊢
    have d:= congrArg (digitAt p 0) e.2
    have h:= congrArg (down p j) e.2
    rw [zMod5,zMod5,e.1] at d
    have mat52:= add_right_cancel d
    rw [hκ,hκ,e.1,mat52] at h
    exact ⟨e.1,mat52,add_right_cancel h⟩
  have eqv:Eqv fun E => ρ • q E:= fun g E hE => by
    show g • ρ • q E = ρ • q (moveVar g E)
    rw [smul_comm,hq.eqv g E hE]
  have hEqv2:Eqv fun E => ρ • pre R q E:= fun g E hE => by
    obtain ⟨e,L₁, -⟩:= (indepIff (E:= digitAt p 0 ∘ E) (E':= down p j ∘ E)).1
      (IndepIsDns.equivOfBijective hE (bijGtMod2 j))
    show g • ρ • pre R q E = ρ • pre R q (moveVar g E)
    rw [smul_comm,pre,pre,isoWithEq,smul_comm g R,locE g e.1,hq.eqv g _ L₁]
    rfl
  obtain ⟨s,hs⟩: ∃ s:ℝ≥0,s+l = ρ*R:= ⟨ρ*R-l,tsub_add_cancel_of_le hl⟩
  set a:= entF W N'
  set Q:= ρ • q L'
  set F':= l • entF W fun ω => E ω+E' ω with hF'
  have sumLeMul:IsPolar a:= matH hIndepIff_12.1
  have fa:StabFix N' a:= smMat3 hIndepIff_12.1
  have nb:IsPolar (l • entF W N):= (matH iccSelf.1).smul l
  have fb:StabFix N (l • entF W N):= (smMatCl N).1.smul l _ (smMat3 iccSelf.1)
  have traceEqZero:StabFix S (l • entF W S):= (smMatCl S).1.smul l _ (smMat3 uS.1)
  have mvPolynomialEval_2:StabFix L' Q:= (smMatCl L').1.smul ρ _ (hq.eqv.evalEqU hIndepIff5)
  have hLamEqSm:IsPolar F':= (matH hIndepIffAddGt.1).smul l
  have submoduleZMod_2:StabFix (fun ω => E ω+E' ω) F':= (smMatCl _).1.smul l _ (smMat3 hIndepIffAddGt.1)
  have isBigOA:DetBy N' E':= fun _ _ e => congrArg (digitAt p 0) e
  have hPre:DetBy L' E':= fun _ _ e => congrArg (down p j) e
  have hSmEqSmul5: ∀ c:ℝ≥0,StabFix N' (c • a):= fun c => (smMatCl N').1.smul c _ fa
  have submoduleZMod_11:StabFix E' (APF.RMA.box Q (s • a)):= (smMatCl E').1.box _ (mvPolynomialEval_2.mono hPre) _ ((hSmEqSmul5 s).mono isBigOA)
  have key:(APF.RMA.box (ρ • pre R q E') F') = (APF.RMA.box (l • entF W N) (APF.RMA.box ((ρ*R) • a) (APF.RMA.box Q (l • entF W S)))):= by
    have hIndepEqMono_8:Indep N' (pairV N S):= iMemRules.mono (DependsA.smInjSm _) fun _ _ e => by
      simp only [pairV,Prod.mk.injEq] at e ⊢
      exact ⟨e.1,e.2.1⟩
    have split:(APF.RMA.box (l • a) F') = (APF.RMA.box (l • a) (APF.RMA.box (l • entF W N) (l • entF W S))):= by
      rw [hF', ← boxE, ← boxE, ← boxE, ← (entropyindep (hFilter5.symm.mono isBigOA (DependsA.smInjSm _))).1,
        leBdEq hAdd76 hAdd95,(entropyindep hIndepEqMono_8).1,(entropyindep (iB'.mono (DependsA.smInjSm _) (DependsA.smInj _ _))).1]
    have o₁:DetBy S (pairV N' (pairV L' S)):= fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂:DetBy N' (pairV N' (pairV L' S)):= fun _ _ e => congrArg (fun x => x.1) e
    have curA:DetBy L' (pairV N' (pairV L' S)):= fun _ _ e => congrArg (fun x => x.2.1) e
    have hSmEqBox2:StabFix (pairV N' (pairV L' S)) (APF.RMA.box (l • entF W S) (l • a)):= (smMatCl _).1.box _ (traceEqZero.mono o₁) _ ((hSmEqSmul5 l).mono o₂)
    have hSmEqBox:StabFix (pairV N' (pairV L' S)) (APF.RMA.box Q (s • a)):= (smMatCl _).1.box _ (mvPolynomialEval_2.mono curA) _ ((hSmEqSmul5 s).mono o₂)
    have prod:= (dist2 hIndep7 (sumLeMul.smul l) (sumLeMul.smul s) (by rw [add5]; exact sumLeMul.smul _) (hSmEqSmul5 l) (hSmEqSmul5 s)
      (traceEqZero.mono (DependsA.smInj2 _ _)) (mvPolynomialEval_2.mono (DependsA.smInj _ _))).2.2
    rw [pre,boxE,smul_smul,boxMidEqL _ Q, ← hs, ← ZeroSpace.add100,
      boxMidEqL (APF.RMA.box (APF.RMA.box Q (s • a)) (l • a)) F',boxMidEqL (APF.RMA.box Q (s • a)) (l • a),
      ← hyEq hFilter5 hLamEqSm submoduleZMod_2 ((hSmEqSmul5 l).mono isBigOA) submoduleZMod_11,boxMidEqL F' (l • a),split,
      hyEq iA nb fb (traceEqZero.mono o₁) ((hSmEqSmul5 l).mono o₂),hyEq iA nb fb hSmEqBox2 hSmEqBox,boxMidEqL (l • entF W S) (l • a),
      boxMidEqL Q (s • a),prod,add5,add_comm l s,boxMidEqL (l • entF W S) Q]
  have fU:StabFix (pairV L L') (APF.RMA.box Q (l • entF W S)):= (smMatCl _).1.box _ (mvPolynomialEval_2.mono (DependsA.smInj2 _ _)) _
    (traceEqZero.mono fun _ _ e => by simp only [pairV,Prod.mk.injEq] at e; simp only [S,e.1,e.2])
  have hPre_5:DetBy E (pairV N L):= fun _ _ e => (bijGtMod2 j).1 e
  have hPre_4:DetBy (pairV N L) E:= fun _ _ e => by simp only [pairV,N,L,Function.comp,e]
  calc shiftProj W l (fun E => ρ • pre R q E) E = stabProj E (APF.RMA.box (ρ • pre R q E') F'):= add17 hEqv2 l u
    _ = stabProj (pairV N L) (APF.RMA.box (l • entF W N) (APF.RMA.box ((ρ*R) • a) (APF.RMA.box Q (l • entF W S)))):= by rw [key,projMonoEq hPre_5 hPre_4]
    _ = (APF.RMA.box (l • entF W N) (stabProj L (APF.RMA.box Q (l • entF W S)))) :=
      boxMonoEq iC fractionRing_15 (DependsA.smInj _ _) nb fb (sumLeMul.smul _) (hSmEqSmul5 _) fU
    _ = pre l (shiftProj W l fun E => ρ • q E) E:= by rw [pre,add17 eqv l hMono10]
end Arithmetic.E.DnsEstimates
end
end

/- P.M94300 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 由单调性得DistSm (d+1) r Y -/
theorem zModLoc2:PrNeZero13:= by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P,hUNotMemP,hEvalDistinctEqPull⟩:= isRatLeSqrt (ZMod (p^j) × ZMod (p^j)) hS.loc
  set A:MSS → ZMod (p^j):= fun ω => (P ω).1
  set E:MSS → ZMod (p^j):= fun ω => (P ω).2
  have hP:pairV A E = P:= rfl
  rw [← hP] at hUNotMemP hEvalDistinctEqPull
  refine sumA3 hr.eqv hY.1 hUNotMemP ?_
  obtain ⟨powMemMem,sub14,hIndepIff_32⟩:= indepIff.1 hUNotMemP
  have iA:Indep A (pairV E Z):= indepGt2 hIndepIff_32 hEvalDistinctEqPull
  have submoduleZMod:DetBy E (pairV E Z):= ENNIsDns.smInj _ _
  have hValEqStep:DetBy Z (pairV E Z):= ENNIsDns.smInj2 _ _
  set X:MSS → ZMod Q:= x ∘ Z with hX
  set arRoth:MSS → ZMod Q:= mvPPoly2 X (lieLeNorm E) with hAlgCoeff
  set F:W.M.F:= l • entF W arRoth with hF
  have hArRoth3:DetBy arRoth (pairV E Z):= fun ω ω' h => by
    simp only [pairV,Prod.mk.injEq] at h
    simp [hAlgCoeff,hX,mvPPoly2,lieLeNorm,h.1,h.2]
  have fa:StabFix (pairV E Z) a:= hS.fix.mono hValEqStep
  have submoduleZMod_2:StabFix (pairV E Z) F:= smMat7 ((smMat3 ((sub14.1.evalEqZero hS.loc).rootConjecture hArRoth3)).mono hArRoth3) l
  have prA:StabFix (pairV E Z) (APF.RMA.box a F):= smMatGt fa submoduleZMod_2
  have hYE:Y E = stabProj E (APF.RMA.box a F):= by
    rw [hY.2 E sub14 (ENNIsDns.indep3 hEvalDistinctEqPull (ENNIsDns.smInj2 A E)),eqvIndep]
    refine projMonoEq (fun ω ω' h => by simp [lieLeNorm,h]) (fun ω ω' h => ?_) _
    have:= congrArg (Int.cast:ℤ → ZMod (p^j)) h
    rwa [ENNIsDns.zMod13,ENNIsDns.zMod13] at this
  have proj: ∀ S:MSS → ZMod (p^j),LocU S → Indep S (pairV E Z) →
      stabProj (pairV S E) (APF.RMA.box (r S) (APF.RMA.box a F)) = (APF.RMA.box (r S) (Y E)):= fun S uS algebraMapIdeal => by
    rw [hYE]
    exact distUEq algebraMapIdeal submoduleZMod (hr.isCentered S uS) (hr.eqv.evalEqU uS) prA
  obtain ⟨-, -, -, ⟨diffExp,ht,htJ⟩,hCardEqBy⟩:= hN
  have hJA:16 ≤ J:= by nlinarith
  have hJ0Aux:0 < J:= by linarith
  have hQ:(0:ℝ) < Q:= by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv:J⁻¹ ≤ 1/16:= by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hDivPos:0 ≤ J⁻¹:= inv_nonneg.2 hJ0Aux.le
  have h3:J⁻¹^3 ≤ J⁻¹:= pow_le_of_le_one hDivPos (by linarith) (by norm_num)
  have hPowEqPowLePowOfLeOne_3:J⁻¹^5 ≤ J⁻¹^3:= pow_le_pow_of_le_one hDivPos (by linarith) (by norm_num)
  have hpj:(0:ℝ) ≤ (p:ℝ)^j:= by positivity
  obtain ⟨hZMod28,hShiftMod⟩:= ENNIsDns.shift powMemMem iA submoduleZMod
  set Rx:MSS → ZMod (p^j):= fun ω => ((x (Z ω)).val:ZMod (p^j)) with castAdd7
  obtain ⟨uD,frameFrame⟩:= ENNIsDns.shift (f:= fun ω => -Rx ω) powMemMem iA fun ω ω' h => by
    simp only [pairV,Prod.mk.injEq] at h
    simp [castAdd7,h.2]
  set D:MSS → ZMod (p^j):= fun ω => A ω + -Rx ω with hD
  set κ:ZMod Q → ZMod (p^j):= fun w => (w.val:ZMod (p^j)) with hκ
  obtain ⟨hShiftRoth2,hShiftRoth⟩:= ENNIsDns.shift (f:= fun ω => κ (arRoth ω)) uD frameFrame fun ω ω' h => congrArg κ (hArRoth3 ω ω' h)
  have wrap:eventProb (fun ω => A ω+E ω ≠ D ω+κ (arRoth ω)) ≤ 2*J⁻¹^3:= by
    have sub: ∀ ω,lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω = lieLeNorm X ω+lieLeNorm E ω → A ω+E ω = D ω+κ (arRoth ω):= fun ω hw => by
      have h2:= congrArg (Int.cast:ℤ → ZMod (p^j)) hw
      simp only [lieLeNorm,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] at h2
      simp only [hD,hκ,castAdd7,hAlgCoeff,hX]
      rw [show ((mvPPoly2 (x ∘ Z) (lieLeNorm E) ω).val:ZMod (p^j)) = ((x (Z ω)).val:ZMod (p^j))+E ω from h2]
      ring
    refine (ENNIsDns.mesSmLe (B:= fun ω => lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω ≠ lieLeNorm X ω+lieLeNorm E ω)
      fun ω hNeA hw => hNeA (sub ω hw)).trans ?_
    have iX:Indep X (lieLeNorm E):= ENNIsDns.indep2 (ENNIsDns.indep3 hEvalDistinctEqPull.symm fun ω ω' h => by simp [hX,h])
      fun ω ω' h => by simp [pairV,lieLeNorm] at h ⊢; rw [h.2]
    refine (smLePow hS.valE2 iX (m:= m) fun ω => (ENNIsDns.qBd E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e:J⁻¹^5*J^5 = 1:= by rw [← mul_pow,inv_mul_cancel₀ hJ0Aux.ne',one_pow]
      have m0:0 ≤ m:= by linarith [hS.size.1]
      nlinarith [hS.size.2.1,pow_nonneg hDivPos 5,pow_nonneg hDivPos 3]
  have c1:dist (r (fun ω => A ω+E ω)) (r fun ω => D ω+κ (arRoth ω)) ≤ 1:= by
    refine (distLeBinEnt2 hr.eqv (valIffComap.1 hle) hZMod28 hShiftRoth2 wrap (by linarith)).trans ?_
    have card:Real.log (Fintype.card (ZMod (p^j))) ≤ J:= by
      rw [ZMod.card,Nat.cast_pow,Real.log_pow]
      have:= Real.log_nonneg (Nat.one_le_cast.2 (Fact.out:p.Prime).one_lt.le)
      calc (j:ℝ)*Real.log p ≤ n*Real.log p:= by gcongr
        _ ≤ J:= diffExp.trans htJ
    have le: √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*Real.log (Fintype.card (ZMod (p^j)))) ≤
        √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J):= by
      gcongr
    have analyticAtA:(0:ℝ) ≤ l:= l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J)]
  have boundRange:= hr.isCentered D uD
  have c2:(APF.RMA.box (r (fun ω => D ω+κ (arRoth ω))) (APF.RMA.box a F)) = (APF.RMA.box (APF.RMA.box (r D) a) F):= by
    calc (APF.RMA.box (r (fun ω => D ω+κ (arRoth ω))) (APF.RMA.box a F)) = (APF.RMA.box (r (fun ω => D ω+κ (arRoth ω))) (APF.RMA.box F a)):= by rw [boxMidEqL a F]
      _ = (APF.RMA.box (APF.RMA.box (r (fun ω => D ω+κ (arRoth ω))) F) a) :=
          (dist3 hShiftRoth (hr.isCentered _ hShiftRoth2) (hr.eqv.evalEqU hShiftRoth2) submoduleZMod_2 fa).2
      _ = (APF.RMA.box (APF.RMA.box (r D) F) a):= by rw [hF,add10 hr.eqv hle uD (ENNIsDns.indep2 frameFrame hArRoth3)             κ]
      _ = (APF.RMA.box (r D) (APF.RMA.box a F)):= by rw [← (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) submoduleZMod_2 fa).2,boxMidEqL F a]
      _ = (APF.RMA.box (APF.RMA.box (r D) a) F):= (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) fa submoduleZMod_2).2
  have c3A:dist (APF.RMA.box (APF.RMA.box (r D) a) F) (APF.RMA.box (r A) (APF.RMA.box a F)) ≤ d:= by
    rw [(dist3 iA (hr.isCentered A powMemMem) (hr.eqv.evalEqU powMemMem) fa submoduleZMod_2).2]
    refine (distBd17 _ _ _).trans ?_
    have back:(fun ω => D ω+((x (Z ω)).val:ZMod (p^j))) = A:= funext fun ω => by simp [hD,castAdd7]
    have:= hlo D uD (ENNIsDns.indep2 frameFrame hValEqStep)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hZMod28 hShiftMod, ← proj _ powMemMem iA,projMonoEq (Z':= pairV A E) (fun ω ω' h => by
      simp only [pairV,Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1,h.2],h.2⟩) (fun ω ω' h => by
      simp only [pairV,Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1,h.2⟩)]
  refine (distBd12 _ _ _).trans ((dist_triangle _ (APF.RMA.box (r (fun ω => D ω+κ (arRoth ω))) (APF.RMA.box a F)) _).trans ?_)
  have hCardEqGcongr:= (distBd17 _ _ (APF.RMA.box a F)).trans c1
  rw [c2] at hCardEqGcongr ⊢
  linarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M70643 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero35
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense]
/-- 由单调性证距离不超过一 -/
theorem distLeOne6 {n Q:ℕ} [NeZero Q] {l θ R:ℝ≥0} {t J:ℝ} (hN:NumHt p n l θ R t J)
    (hQ:Real.log Q ≤ J) {A B:MSS → ZMod Q} (hA:LocU A) (hB:LocU B)
    (hAB:eventProb (fun ω => A ω ≠ B ω) ≤ 2*J⁻¹^3):dist (l • entF W A) (l • entF W B) ≤ 1:= by
  have hJA:16 ≤ J:= by nlinarith [hN.existsNeZeroInjective.2.1,hN.existsNeZeroInjective.2.2]
  have idealCondition:J⁻¹^3 ≤ 1/4:= by
    rw [inv_pow]
    have h4:(4:ℝ) ≤ J^3:= le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJA 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div,inv_inv]; exact h4)
  have inl57:0 ≤ 2*J⁻¹^3:= by positivity
  have h:= distLeBinEnt2 (x:= fun E:MSS → ZMod Q => l • entF W E) (eqvSmul eqvSm l) (valIffComap.1 (sm68.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs: √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*Real.log Q) ≤
      √(Real.binEntropy (2*J⁻¹^3)+2*J⁻¹^3*J):= by
    gcongr
  have hl:0 ≤ (l:ℝ):= l.coe_nonneg
  nlinarith [hN.binBd,mul_le_mul_of_nonneg_left hs hl]
end PrNeZero35
open PrNeZero35 in
/-- 分类时用d+1控制距离 -/
theorem locHat (res21:SmIndep2):PrNeZero35:= by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V iVA hV E sub14 hat
  obtain ⟨g,gVA,hOneVec⟩:= res21 iVA sub14.1
  have eAux:LocU (moveVar g E):= sub14.locA g
  have hatAux:eventProb (fun ω => moveVar g E ω ≠ sm2 _ V ω) ≤ J⁻¹^4:= by
    have loc:Loc fun ω => E ω ≠ sm2 (p^j) V ω:= (sub14.1.evalEqZero iVA.1).rootConjecture (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,sm2] at heq ⊢; simp [heq]))
    rw [← gVA]
    exact (locE2 g loc).trans_le hat
  have red:dist (eqvIndep Z x a l V) (Y E) = dist (eqvIndep Z x a l V) (Y (moveVar g E)):= by
    have ptsImage:g • eqvIndep Z x a l V = eqvIndep Z x a l V:= smMat11 V _ g gVA
    rw [← hY.1 g E sub14, ← dist_smul g,ptsImage]
  rw [red,hY.2 _ eAux (ENNIsDns.indep3 hOneVec (ENNIsDns.smInj _ _))]
  clear red hat
  generalize moveVar g E = E' at eAux hatAux hOneVec
  let S:ZMod (p^j) × ℤ → ℤ:= fun e => if e.1 = (e.2:ZMod (p^j)) then e.2-((e.1.val:ℕ):ℤ) else 0
  have hS': ∀ ω,E' ω = sm2 _ V ω → S (pairV E' V ω) = V ω-lieLeNorm E' ω:= fun ω e => ite_eq_left e
  obtain ⟨h,⟨hT,hsh⟩,ha⟩:= hP (pairV E' V) S hOneVec fun ω => by
    have hm:= hS.size.1
    have hvAux:= abs_le.1 (show |(V ω:ℝ)| ≤ m/2 by linarith [hV ω])
    have h₁:((E' ω).val:ℝ) ≤ (p:ℝ)^j:= by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e:E' ω = sm2 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [lieLeNorm]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α:= ℝ)]
      · have c:((V ω-lieLeNorm E' ω:ℤ):ZMod (p^j)) = 0:= by
          rw [Int.cast_sub,ENNIsDns.zMod13,e,sm2,sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^j)).1 c
    · have:S (pairV E' V ω) = 0:= ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero,abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p:(0:ℝ) ≤ p) j],dvd_zero _⟩
  have hEImpl:moveVar h E' = E':= vIdL hT (ENNIsDns.smInj _ _)
  have iX:Indep (x ∘ Z) (pairV E' V):= ENNIsDns.indep3 hOneVec.symm fun _ _ e => congrArg x e
  obtain ⟨powMemMem, -⟩:= ENNIsDns.indep7 (V:= lieLeNorm E') hS.valE2 iX (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,lieLeNorm] at heq ⊢; simp [heq]))
  obtain ⟨hComapEqHB, -⟩:= ENNIsDns.indep7 (V:= V) hS.valE2 iX (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq] at heq ⊢; simp [heq]))
  have homMove:moveVar h (mvPPoly2 (x ∘ Z) (lieLeNorm E')) = mvPPoly2 (moveVar h (x ∘ Z)) (lieLeNorm E'):= by
    conv_rhs => rw [← hEImpl]
    rfl
  have signE:eventProb (fun ω => mvPPoly2 (moveVar h (x ∘ Z)) (lieLeNorm E') ω ≠ mvPPoly2 (x ∘ Z) V ω) ≤ 2*J⁻¹^3:= by
    have hJA:1 ≤ J:= by nlinarith [hN.existsNeZeroInjective.2.1,hN.existsNeZeroInjective.2.2]
    have ideal69:J⁻¹^4 ≤ J⁻¹^3:= pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num)
    refine (ENNIsDns.addBd5 hsh hatAux fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [mvPPoly2] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu:dist (h • (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E'))))) (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) V))) ≤ d+1:= by
    rw [isoWithEq,smul_comm h l,eqvSm h _ powMemMem,homMove]
    exact (distBd _ _ _ _).trans (add_le_add ha
      (distLeOne6 hN hS.size.2.2 (homMove ▸ powMemMem.locA h) hComapEqHB signE))
  have f₁:StabFix (pairV Z E') (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E')))) :=
    smMatGt (hS.fix.mono (ENNIsDns.smInj _ _)) (smMat7 ((eqvSm.evalEqU powMemMem).mono (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,mvPPoly2,lieLeNorm] at heq ⊢; simp [heq]))) l)
  have f₂:StabFix (pairV Z V) (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) V))) :=
    smMatGt (hS.fix.mono (ENNIsDns.smInj _ _)) (smMat7 ((eqvSm.evalEqU hComapEqHB).mono (by (intro ω ω' heq; simp only [pairV,Prod.mk.injEq,mvPPoly2] at heq ⊢; simp [heq]))) l)
  have p₁:= eqvEq hOneVec.symm (ENNIsDns.smInj _ _) f₁
  rw [projMonoEq (ENNIsDns.zInj E') (by (intro ω ω' heq; simp only [lieLeNorm] at heq ⊢; simp [heq]))] at p₁
  have p₂:= eqvEq hOneVec.symm (ENNIsDns.smInj2 _ _) f₂
  have p₃:= loc3 h (pairV E' V) (APF.RMA.box a (l • entF W (mvPPoly2 (x ∘ Z) (lieLeNorm E'))))
  rw [hT,smMat11 _ _ h hT] at p₃
  unfold eqvIndep
  rw [← p₁, ← p₂,p₃,dist_comm]
  exact (distBd12 _ _ _).trans hu
end Arithmetic.E.DnsEstimates
end
end

/- P.M98555 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 推出CtrEqv (x.up (j+1)) -/
private theorem eqvLeSucc {x:PPF W j} (hx:CtrEqv x):CtrEqv (x.up (j+1)) :=
  ⟨hx.eqv.comp (polyMod (Nat.le_succ j)),fun _ hE => hx.isCentered _ (hE.comp (polyMod (Nat.le_succ j)))⟩
/-- 逐点得lowExt x=pre 1 x -/
private theorem pre3 (x:PPF W j):lowExt x = pre 1 x:= funext fun L => by simp [lowExt,pre]
/-- 整数运算，把up化为lowExt -/
private theorem add328 (x:PPF W j):(lowExt x).up (j+1+1) = lowExt (x.up (j+1)):= funext fun L => by
  have low:digitAt p 0 ∘ lowDigits p (j+1) ∘ L = digitAt p 0 ∘ L:= funext fun ω => zModE7 (by omega) (by omega) _
  have high:down p j ∘ lowDigits p (j+1) ∘ L = lowDigits p j ∘ down p (j+1) ∘ L :=
    funext fun ω => (IndepIsDns.polyId8L (Nat.le_succ j) _).symm
  simp only [PPF.up,lowExt,low,high]
/-- 由单调性传递EqvSource条件 -/
theorem casesZero2 (pre6:PrNeZero15) (pre5:PrNeZero8):PrNeZero53:= by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨casesZero,hPow28,instValSubrMax⟩,⟨lx,hCasesZero,lq⟩,split⟩:= h
  have one: ∀ {k} {y:PPF W k},Le y (entF W) → Le y fun E => (1:ℝ≥0) • entF W E:= fun hy => by simpa using hy
  have hSr2:= pre5 casesZero (one lx)
  have hPre_3:= pre5 hPow28 (one hCasesZero)
  have lamToNNReal:= pre5 instValSubrMax lq
  have nu:= eqvLeSucc hPow28
  refine ⟨⟨pre3 x ▸ hSr2.1,pre3 x' ▸ hPre_3.1,lamToNNReal.1⟩,⟨?_, ?_,lamToNNReal.2.1⟩, ?_⟩
  · rw [pre3]
    simpa using hSr2.2.1
  · rw [pre3]
    simpa using hPre_3.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all:LocU (pairV (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂))) :=
    (IndepIsDns.equivOfBijective hA ((bijGtMod2 (j+1)).prodMap (bijGtMod2 (j+1)))).comp
      (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN,hB,hNB⟩:= indepIff.1 all
  have hIndep39:Indep (pairV (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂))) Z :=
    hi.mono (IndepIsDns.dependsGt (fun a:ZMod (p^(j+1+1)) × ZMod (p^(j+1+1)) =>
      ((digitAt p 0 a.1,digitAt p 0 a.2),(down p (j+1) a.1,down p (j+1) a.2))) (pairV A₁ A₂)) fun _ _ e => e
  have hNZ:= indepGt2 hNB hIndep39
  have hBZ:= ENNIsDns.indep3 hIndep39 (ENNIsDns.smInj2 _ _)
  have hAdd50:DetBy (down p (j+1) ∘ A₁) (pairV (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hAdd96:DetBy (down p (j+1) ∘ A₂) (pairV (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hPre_2: ∀ (y:PPF W (j+1)),CtrEqv y → ∀ s:ℤ,
      StabFix (pairV (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂)) Z) (y (isHomMap (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.evalEqU (indepIff.1 (shiftMod hB s)).1).mono (shiftMod2 hAdd50 hAdd96 s)
  have hEqv3:= (nu.eqv.evalEqU (indepIff.1 hB).2.1).mono hAdd96
  have isCartanEqC: ∀ v,StabFix (pairV (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ENNIsDns.smInj2 _ _)
  have hSmMat: ∀ v:Fin 3,StabFix (pairV (pairV (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂)) Z)
      (APF.RMA.box (APF.RMA.box (l • x (isHomMap (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂) (toNNRealSubm v))) (l • x'.up (j+1) (down p (j+1) ∘ A₂))) (c v)) :=
    fun v => smMatGt (smMatGt (smMat7 (hPre_2 x casesZero _) l) (smMat7 hEqv3 l)) (isCartanEqC v)
  have label: ∀ v:Fin 3,(APF.RMA.box (APF.RMA.box (l • lowExt x (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (lowExt x').up (j+1+1) A₂)) (c v)) =
      (APF.RMA.box (l • entF W (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))) (APF.RMA.box (APF.RMA.box (l • x (isHomMap (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂) (toNNRealSubm v))) (l • x'.up (j+1) (down p (j+1) ∘ A₂))) (c v))):= by
    intro v
    rw [add328,pre3,pre3, ← boxE,pre6 casesZero (one lx) nu A₁ A₂ hA,one_smul,boxE,boxE]
    exact (dist3 hNZ ((matH hN.1).smul l) (smMat7 (smMat3 hN.1) l)
      (smMatGt (smMat7 (hPre_2 x casesZero _) l) (smMat7 hEqv3 l)) (isCartanEqC v)).2.symm
  have hAdd89:(isDnsSm θ fun v => (APF.RMA.box (APF.RMA.box (l • lowExt x (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (lowExt x').up (j+1+1) A₂)) (c v))) =
      (APF.RMA.box (R • entF W (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))) (isDnsSm θ fun v =>
        (APF.RMA.box (APF.RMA.box (l • x (isHomMap (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂) (toNNRealSubm v))) (l • x'.up (j+1) (down p (j+1) ∘ A₂))) (c v)))):= by
    have weight:θ ≤ 3*l:= hsum ▸ le_self_add
    have sumSm2:3*l-θ = R:= by rw [← hsum,add_tsub_cancel_left]
    simp only [label]
    rw [isDnsSm,mul104 (injGtCl hp) hN hNZ hSmMat l 6,Nat.cast_ofNat,
      lamSmE hN hNZ (injCl (injGtCl hp) hSmMat 6) weight,sumSm2]
  have hPre2:(APF.RMA.box (APF.RMA.box (pre R q (isHomMap A₁ A₂ 6)) (R • (lowExt x').up (j+1+1) A₂)) (isDnsSm θ c)) =
      (APF.RMA.box (R • entF W (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂))) (APF.RMA.box (APF.RMA.box (q (isHomMap (down p (j+1) ∘ A₁) (down p (j+1) ∘ A₂) 6)) (R • x'.up (j+1) (down p (j+1) ∘ A₂))) (isDnsSm θ c))):= by
    have injEqMap:R • lowExt (x'.up (j+1)) A₂ = pre R (fun E => R • x'.up (j+1) E) A₂:= by
      simp only [lowExt,pre,boxE]
    rw [add328,injEqMap,pre6 instValSubrMax lq (LevelLift.eqvSmulGt nu R) A₁ A₂ hA 6]
    exact (dist3 hNZ ((matH hN.1).smul R) (smMat7 (smMat3 hN.1) R)
      (smMatGt (hPre_2 q instValSubrMax 6) (smMat7 hEqv3 R)) (smLoc hp hNZ.2.1 isCartanEqC θ)).2.symm
  rw [hAdd89,hPre2]
  exact (pow_le_pow_left₀ dist_nonneg (ShareSmul.distBd18 _ _ _) 2).trans (split _ _ Z c hB hBZ hc)
end Arithmetic.E.DnsEstimates
end
end

/- P.M10175 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero9
/-- 选取E满足Indep -/
theorem zModE161 {N n:ℕ} [NeZero N] {Δ:Type} {E:MSS → Fin n → ZMod N} {Z:MSS → Δ} (hE:LocU E)
    (hi:Indep E Z): ∃ E':MSS → Fin (n+1) → ZMod N,LocU E' ∧ Indep E' Z ∧
      ∀ ω (a:Fin n),E' ω a.castSucc = E ω a:= by
  obtain ⟨F,hF,hFi⟩:= isRatLeSqrt (ZMod N) (hE.1.evalEqZero hi.2.1)
  have hFE:Indep F E:= hFi.mono (ExpDep.smInjSm F) (ExpDep.smInj E Z)
  have hu:LocU (pairV E F):= indepIff.2 ⟨hE,hF,hFE.symm⟩
  have hEF:Indep (pairV E F) Z:= (hFi.elimA hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (ExpDep.smInjSm Z)
  let e:(Fin n → ZMod N) × ZMod N ≃ (Fin (n+1) → ZMod N) :=
    { toFun:= fun x => Fin.snoc (α:= fun _ => ZMod N) x.1 x.2
      invFun:= fun f => (Fin.init f,f (Fin.last n))
      left_inv:= fun x => by simp
      right_inv:= fun f => by simp }
  refine ⟨fun ω => e (pairV E F ω),ExpDep.smIndep hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (ExpDep.smInjSm Z),fun ω a => ?_⟩
  simp [e,pairV]
end PrNeZero9
/-- 用hI推出StabFix -/
theorem boxBox (label2:PrNeZero47) (labelA:PrNeZero43):PrNeZero9:= by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hq2Aux hη hI hu hA hk hlk hvAux hinj
  have hsub:(c.box i).I ⊆ I:= by
    intro x hx
    simp only [Box.I,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.topE i).1]
      exact hI i (by omega)
    · rw [(c.topE i).2]
      exact hI (i+1) (by omega)
  have label: ∀ a,StabFix (smSz I) ((c.box i).g (v a) • u):= fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).suppAlg (v a)).mono hsub).fderivE).2 ω ω' e
  have hcP:Function.Injective fun a => ((v a:ℤ):ZMod p):= fun a b h => hinj (by simpa using h)
  have hcKAux:Function.Injective fun a => ((v a:ℤ):AlgebraicClosure (ZMod p)):= fun a b h =>
    hcP ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨smMat7 (injCl hcKAux label 0) _,fun E hE hi => ?_⟩
  obtain ⟨E',hEImpl,hi',hHEHi⟩:= PrNeZero9.zModE161 hE hi
  have hf:DetBy (fun ω (a:Fin (n+1)) => sm2 (p^n) (lieLeNorm (c.X a)) ω) (smSz I):= fun ω ω' e => funext fun a => by
    have h:= congrFun e ⟨c.name a,hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [sm2,lieLeNorm,MvPCases.X,coordVar,smSz] at h ⊢
    rw [h]
  have hE'':LocU (fun ω a => E' ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω):= (ENNIsDns.shift hEImpl hi' hf).1
  have hi'':Indep (fun ω a => E' ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω) (smSz I):= (ENNIsDns.shift hEImpl hi' hf).2
  have s0:smZMod26 E' i 0 = E:= by
    funext ω a
    simp [smZMod26,hHEHi]
  have hValueNeZero_29:smZMod26 (fun ω a => E' ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω) i 0 =
      fun ω a => E ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω:= by
    funext ω a
    simp [smZMod26,hHEHi]
  have ht:0 < t:= by linarith [hN.existsNeZeroInjective.2.1]
  have one:= label2 L (c:= fun a => (v a:ℤ)) (y:= fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hEImpl hi' label
  have two:= label2 L (c:= fun a => (v a:ℤ)) (y:= fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hE'' hi'' label
  rw [s0] at one
  rw [hValueNeZero_29] at two
  have evalBd:= distBd19 p hcKAux
    (fun a => (APF.RMA.box (univA L n (smZMod26 (fun ω a => E' ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω) i (v a))) ((c.box i).g (v a) • u)))
    (fun a => (APF.RMA.box (univA L n (smZMod26 E' i (v a))) ((c.box i).g (v a) • u))) 0
  have sum:= Finset.sum_le_card_nsmul Finset.univ _ (δ+1/2) fun a _ =>
    labelA L c i (v a) hN hP hq hq2Aux hI hu hA (hvAux a) hEImpl hi'
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hk0Aux:(0:ℝ) < k:= by exact_mod_cast (by omega:0 < k)
  have mid:dist ((k:ℝ≥0)⁻¹ • hZImpl p (fun a => (v a:ℤ)) (fun a =>
        (APF.RMA.box (univA L n (smZMod26 (fun ω a => E' ω a+sm2 (p^n) (lieLeNorm (c.X a)) ω) i (v a))) ((c.box i).g (v a) • u))) 0)
      ((k:ℝ≥0)⁻¹ • hZImpl p (fun a => (v a:ℤ)) (fun a =>
        (APF.RMA.box (univA L n (smZMod26 E' i (v a))) ((c.box i).g (v a) • u))) 0) ≤ δ+1/2:= by
    rw [RMA.distE,NNReal.coe_inv,NNReal.coe_natCast,inv_mul_le_iff₀ hk0Aux]
    exact evalBd.trans sum
  have h2t:2/t ≤ 1/2:= by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.existsNeZeroInjective.2.1]
  calc _ ≤ _:= dist_triangle4 _ _ _ _
    _ ≤ 2/t+(δ+1/2)+2/t:= add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ+2:= by linarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M76008 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul APF.ResGeo.IndepIsDns RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 稠密几何中传递LocU条件 -/
private theorem zIndep {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L')) :
    LocU (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ∧ LocU (pairV (down p j ∘ L) (down p j ∘ L')) ∧
      Indep (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairV (down p j ∘ L) (down p j ∘ L')) :=
  indepIff.1 ((equivOfBijective hL ((bijGtMod2 j).prodMap (bijGtMod2 j))).comp
    (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _)))
/-- 由smA推得zMod94 -/
private theorem zMod94 [W.IsDense] (c:ℝ≥0) {L L':MSS → ZMod (p^(j+1))} (hL:LocU (pairV L L'))
    {x y:W.M.F} (hx:StabFix (down p j ∘ L) x) (hy:StabFix (down p j ∘ L') y) :
    (APF.RMA.box (APF.RMA.box (c • entF W (digitAt p 0 ∘ L)) x) (APF.RMA.box (c • entF W (digitAt p 0 ∘ L')) y)) =
      (APF.RMA.box (c • entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) ∧
    (APF.RMA.box (c • entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) (APF.RMA.box x y)) =
      (APF.RMA.box (APF.RMA.box (c • entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))) x) y):= by
  obtain ⟨low, -, ind⟩:= zIndep hL
  obtain ⟨e,e',algebraicIndependentNeZero⟩:= indepIff.1 low
  have hx:= hx.mono (smInj _ (down p j ∘ L'))
  have hy:= hy.mono (smInj2 (down p j ∘ L) _)
  have smA:c • entF W (pairV (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) =
      (APF.RMA.box (c • entF W (digitAt p 0 ∘ L)) (c • entF W (digitAt p 0 ∘ L'))):= by
    rw [(entropyindep algebraicIndependentNeZero).1,boxE]
  refine ⟨?_,(dist3 ind ((matH low.1).smul c) (smMat7 (smMat3 low.1) c) hx hy).2⟩
  rw [smA]
  exact (dist2 ind ((matH e.1).smul c) ((matH e'.1).smul c) (smA ▸ (matH low.1).smul c)
    (smMat7 ((smMat3 e.1).mono (smInj _ _)) c) (smMat7 ((smMat3 e'.1).mono (smInj2 _ _)) c) hx hy).2.2
/-- 选取κ实现down等式 -/
private theorem zMod108 (s:ℤ): ∃ κ:ZMod p × ZMod p → ZMod (p^j), ∀ x y:ZMod (p^(j+1)),
    down p j (x+(s:ZMod (p^(j+1)))*y) = down p j x+(s:ZMod (p^j))*down p j y+κ (digitAt p 0 x,digitAt p 0 y):= by
  obtain ⟨κ₁,h₁⟩:= zMod20 (p:= p) j
  obtain ⟨κ₂,h₂⟩:= zEqPoly (p:= p) j (s:ZMod (p^(j+1)))
  refine ⟨fun a => κ₁ a.1 (digitAt p 0 (s:ZMod (p^(j+1)))*a.2)+κ₂ a.2,fun x y => ?_⟩
  rw [h₁,h₂,zMod6,polyEqMod (Nat.le_succ j),map_intCast]
  ring
/-- 化简证核对pairV对entF的影响 -/
private theorem zModE112 (A₁ A₂:MSS → ZMod (p^(j+1))) (s:ℤ) :
    entF W (pairV (digitAt p 0 ∘ isHomMap A₁ A₂ s) (digitAt p 0 ∘ A₂)) = entF W (pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)):= by
  refine leBdEq (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pairV,isHomMap,Prod.mk.injEq,Function.comp,zMod5,zMod6] at e ⊢
  · exact ⟨by rw [e.1,e.2],e.2⟩
  · exact ⟨by simpa [e.2] using e.1,e.2⟩
/-- 逐点证核对hxMod的box变换 -/
theorem hxMod:PrNeZero15:= by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL:= shiftMod hA s
  obtain ⟨-, hIndA, -⟩:= zIndep hL
  obtain ⟨affA,lamSm, -⟩:= indepIff.1 hIndA
  obtain ⟨low,high,ind⟩:= zIndep hA
  obtain ⟨-, hIndepIff3, -⟩:= indepIff.1 high
  obtain ⟨s₁,s₂⟩:= zMod94 c hL (hx.eqv.evalEqU affA) (hx'.eqv.evalEqU lamSm)
  obtain ⟨κ,hκ⟩:= zMod108 (p:= p) (j:= j) s
  set sr37:= pairV (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)
  set H:= isHomMap (down p j ∘ A₁) (down p j ∘ A₂) s
  have uH:LocU H:= (indepIff.1 (shiftMod high s)).1
  have frameIsForm:DetBy H (pairV (down p j ∘ A₁) (down p j ∘ A₂)):= shiftMod2 (smInj _ _) (smInj2 _ _) s
  have log5:down p j ∘ isHomMap A₁ A₂ s = fun ω => H ω+κ (sr37 ω):= funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry:(APF.RMA.box (c • entF W sr37) (x (fun ω => H ω+κ (sr37 ω)))) = (APF.RMA.box (c • entF W sr37) (x H)):= by
    rw [boxMidEqL,add10 hx.eqv hxF uH (ind.symm.mono frameIsForm fun _ _ e => e) κ,boxMidEqL]
  show (APF.RMA.box (APF.RMA.box (c • entF W (digitAt p 0 ∘ isHomMap A₁ A₂ s)) (x (down p j ∘ isHomMap A₁ A₂ s))) (APF.RMA.box (c • entF W (digitAt p 0 ∘ A₂)) (x' (down p j ∘ A₂)))) = _
  rw [s₁,s₂,zModE112,log5,carry]
  exact (dist3 ind ((matH low.1).smul c) (smMat7 (smMat3 low.1) c) ((hx.eqv.evalEqU uH).mono frameIsForm)
    ((hx'.eqv.evalEqU hIndepIff3).mono (smInj2 _ _))).2.symm
end Arithmetic.E.DnsEstimates
end
end

/- P.M89353 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul APF.ResGeo.DependsA RMA
/-- 由boxMidEqL推得monoInjEq -/
private theorem monoInjEq {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {Γ Δ:Type} [Fintype Γ]
    {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) {A D:MSS → Γ} {Z:MSS → Δ}
    {z:W.M.F} (hz:StabFix Z z) (t:LeadInlCarrier A D Z) :
    (APF.RMA.box (y D) (APF.RMA.box (x A) z)) = (APF.RMA.box (APF.RMA.box (x A) (y D)) z) ∧ (APF.RMA.box (y D) (APF.RMA.box (x A) z)) = (APF.RMA.box (APF.RMA.box (y D) z) (x A)):= by
  have fx:= (hx.evalEqU t.indAA).mono (smInj A Z)
  have sr8:= hz.mono (smInj2 A Z)
  have n:= hy.isCentered D t.indA2
  have xEqZero:= hy.eqv.evalEqU t.indA2
  exact ⟨by rw [(dist3 t.indep8 n xEqZero fx sr8).2,boxMidEqL (y D)],
    by rw [boxMidEqL (x A),(dist3 t.indep8 n xEqZero sr8 fx).2]⟩
/-- 用a控制距离 -/
private theorem distLeA {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {Γ Δ:Type} [Fintype Γ]
    [AddCommGroup Γ] {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) {A D:MSS → Γ} {Z:MSS → Δ}
    {z:W.M.F} {a:ℝ} (hz:StabFix Z z) (h:DistSm a x y) (t:LeadInlCarrier A D Z) :
    dist (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => A ω+D ω)) z)) (APF.RMA.box (y D) (APF.RMA.box (x A) z)) ≤ a:= by
  rw [(monoInjEq hx hy hz (t.left Prod.fst)).1,(monoInjEq hx hy hz t).1]
  exact (distBd17 _ _ _).trans (h _ _ t.valE2)
/-- 用b控制距离 -/
private theorem distLeB {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {Γ Δ:Type} [Fintype Γ]
    [AddCommGroup Γ] {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) {A D:MSS → Γ} {Z:MSS → Δ}
    {f:Δ → Γ} {z:W.M.F} {b:ℝ} (hz:StabFix Z z) (h:IndepDist b y Z f z) (t:LeadInlCarrier A D Z) :
    dist (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x A) z)) (APF.RMA.box (y D) (APF.RMA.box (x A) z)) ≤ b:= by
  rw [(monoInjEq hx hy hz (t.right f)).2,(monoInjEq hx hy hz t).2]
  exact (distBd17 _ _ _).trans (h _ t.indA2 t.valueEqZero_69)
/-- 逐点得IndepDist (2*a+2*b) x Z f z -/
theorem zAbel:PrNeZero26:= by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D,t⟩:= qEqZero hE hi
  have zMod8:(fun ω => E ω+f (Z ω)+D ω) = fun ω => E ω+(D ω+f (Z ω)):= funext fun _ => by abel
  have f₁:StabFix (pairV E Z) (x fun ω => E ω+f (Z ω)) :=
    (hx.evalEqU (shift hE hi f).1).mono (dependsGt (fun q:Γ × Δ => q.1+f q.2) (pairV E Z))
  have sr8:= hz.mono (smInj2 E Z)
  rw [← (dist3 t.indep8 (hy.isCentered D t.indA2) (hy.eqv.evalEqU t.indA2) ((smMatCl _).1.box _ f₁ _ sr8)
    ((smMatCl _).1.box _ ((hx.evalEqU hE).mono (smInj E Z)) _ sr8)).1]
  have s₁:dist (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω)+D ω)) z)) (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω))) z)) ≤ a :=
    distLeA hx hy hz h (t.left fun q => f q.2)
  have s₂:dist (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x (fun ω => E ω+f (Z ω)+D ω)) z))
      (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω)+D ω)) z)) ≤ b :=
    distLeB hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃:dist (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x (fun ω => E ω+(D ω+f (Z ω)))) z))
      (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x E) z)) ≤ a :=
    distLeA hx hy hz h (t.right f)
  have s₄:= distLeB hx hy hz h' t (x:= x) (A:= E)
  rw [zMod8] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω))) z))
    (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+(D ω+f (Z ω)))) z))
    (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x (fun ω => E ω+(D ω+f (Z ω)))) z))
    (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x E) z)),
    dist_triangle (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω))) z)) (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x E) z))
      (APF.RMA.box (y D) (APF.RMA.box (x E) z))]
end Arithmetic.E.DnsEstimates
end
end
