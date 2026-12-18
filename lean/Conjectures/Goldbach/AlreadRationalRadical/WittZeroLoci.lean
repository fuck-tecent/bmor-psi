import Conjectures.Goldbach.AlreadRationalRadical.ColumnRankLifts
import Conjectures.Goldbach.AlreadRationalRadical.CellFiltrationLimits

/-! 用可测事件表示维特坐标方程的公共零点，并利用偏导数判断多项式的可约性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M32817 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- SASupp含π及idem -/
structure SASupp (M:FMS.{0} K) (ι:Type) where
  π:ι →₀ M.toSMS.saEnd
  idem: ∀ i, π i*π i = π i
  suppE: ∀ i i', i ≠ i' → π i*π i' = 0
  total:π.sum (fun _ f => f) = 1
namespace SASupp
variable {ι:Type} (G:SASupp M ι)
open Classical in
/-- 用和定义degMinpoly -/
def degMinpoly (s:Set ι):M.toSMS.saEnd := G.π.sum fun i f => if i ∈ s then f else 0
/-- 由Sub.sub3构造midFldGt -/
def midFldGt (s:Set ι):M.Sub Unit := Sub.sub3 (G.degMinpoly s) ⊤
/-- 要求S.sub3 (G.π i)≤S -/
def IsLocalIdeal (S:M.Sub Unit):Prop := ∀ i, S.sub3 (G.π i) ≤ S
open Classical in
/-- 将G.degMinpoly展开为有限和 -/
private theorem inl3 (s:Set ι):G.degMinpoly s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
/-- 化简证核对积与分段式相等 -/
private theorem mul88 (s:Set ι) (i:ι):G.degMinpoly s*G.π i = if i ∈ s then G.π i else 0 := by
  rw [inl3, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [ite_mul, G.idem, zero_mul]
  · intro j _ hj
    rw [ite_mul, G.suppE j i hj, zero_mul, ite_self]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]
/-- 将degMinpoly值化为G.π i -/
theorem inlEqSingleEq (i:ι):G.degMinpoly {i} = G.π i := by
  rw [inl3, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun hi => by simp [Finsupp.notMem_support_iff.1 hi]
/-- 逐项，将积写作G.degMinpoly值 -/
theorem mulEqInter (s s':Set ι):G.degMinpoly s*G.degMinpoly s' = G.degMinpoly (s ∩ s') := by
  rw [G.inl3 s', inl3 G (s ∩ s'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h:i ∈ s <;> by_cases h':i ∈ s' <;> simp [h, h', mul88]
/-- 化简得G.degMinpoly Set.univ=1 -/
theorem univEqOne2:G.degMinpoly Set.univ = 1 := by
  simpa [degMinpoly] using G.total
/-- 逐项，将G.degMinpoly化为和 -/
theorem unionEqAdd {s s':Set ι} (h:Disjoint s s'):G.degMinpoly (s ∪ s') = G.degMinpoly s+G.degMinpoly s' := by
  rw [inl3, inl3, inl3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi:i ∈ s
  · simp [hi, Set.disjoint_left.1 h hi]
  · by_cases hi':i ∈ s' <;> simp [hi, hi']
/-- 由同余性证明inter6 -/
private theorem inter6 (s s':Set ι) (w:M.toSMS.W):(G.degMinpoly s).1 ((G.degMinpoly s').1 w) = (G.degMinpoly (s ∩ s')).1 w :=
  LinearMap.congr_fun (congrArg Subtype.val (G.mulEqInter s s')) w
/-- 属于(G.midFldGt s).1的判据 -/
private theorem iffSelf {s:Set ι} {x:Unit → M.toSMS.W}:x ∈ (G.midFldGt s).1 ↔ (G.degMinpoly s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.inter6 s s _).trans (by rw [Set.inter_self]; rfl)
/-- 分类得A.sub3 (G.degMinpoly s)≤S -/
private theorem sBd20 {s:Set ι} {A S:M.Sub Unit} (h: ∀ i ∈ s, A.sub3 (G.π i) ≤ S) :
    A.sub3 (G.degMinpoly s) ≤ S := by
  classical
  rw [inl3]
  refine Finset.sum_induction _ (fun f => A.sub3 f ≤ S)
    (fun f g hf hg => (Sub.addBd11 f g A).trans (sup_le hf hg)) ((Sub.botE A).trans_le bot_le)
    fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · exact (Sub.botE A).trans_le bot_le
/-- 把G.midFldGt化为Sub.sub3 -/
private theorem sub114 (i:ι):G.midFldGt {i} = Sub.sub3 (G.π i) ⊤ := by rw [midFldGt, inlEqSingleEq]
/-- 用G.midFldGt s控制A.sub3 -/
private theorem mulBd264 (s:Set ι) (f:M.toSMS.saEnd) (A:M.Sub Unit) :
    A.sub3 (G.degMinpoly s*f) ≤ G.midFldGt s := (Sub.mul15 _ _ A).trans_le ((Sub.galConnectionSub _).monotone_l le_top)
/-- 分类得G.midFldGt s≤G.midFldGt s' -/
theorem sSubLe {s s':Set ι} (h: ∀ i ∈ s, G.π i ≠ 0 → i ∈ s'):G.midFldGt s ≤ G.midFldGt s' := by
  refine G.sBd20 fun i hi => ?_
  by_cases h₀:G.π i = 0
  · rw [h₀, Sub.botE]
    exact bot_le
  · have := G.mulBd264 s' (G.π i) ⊤
    rwa [mul88, ite_eq_left (h i hi h₀)] at this
/-- 推出G.midFldGt ∅=⊥ -/
theorem emptyEqBot:G.midFldGt ∅ = ⊥ := bot_unique (G.sBd20 fun _ hi => hi.elim)
/-- 双向比较，将G.midFldGt化为交 -/
theorem inter3 (s s':Set ι):G.midFldGt (s ∩ s') = G.midFldGt s ⊓ G.midFldGt s' := by
  refine le_antisymm (le_inf (G.sSubLe fun _ hi _ => hi.1) (G.sSubLe fun _ hi _ => hi.2)) fun x hx => ?_
  rw [iffSelf, ← inter6, G.iffSelf.1 hx.2, G.iffSelf.1 hx.1]
/-- 推出G.midFldGt s≤S -/
theorem coordLeZero {s:Set ι} {S:M.Sub Unit} (h: ∀ i ∈ s, G.midFldGt {i} ≤ S):G.midFldGt s ≤ S :=
  G.sBd20 fun i hi => G.sub114 i ▸ h i hi
/-- 推出(G.midFldGt s).sub3 f≤S -/
theorem sBd3 {s:Set ι} {S:M.Sub Unit} {f:M.toSMS.saEnd} (h: ∀ i ∈ s, (G.midFldGt {i}).sub3 f ≤ S) :
    (G.midFldGt s).sub3 f ≤ S :=
  (Sub.galConnectionSub f _ _).2 (G.coordLeZero fun i hi => (Sub.galConnectionSub f _ _).1 (h i hi))
/-- 用G.midFldGt控制sub3 -/
theorem sBdSubIdLe {f:M.toSMS.saEnd} {φ:ι → ι} (h: ∀ i, f*G.π i = G.π (φ i)*f*G.π i)
    (s:Set ι):(G.midFldGt s).sub3 f ≤ G.midFldGt (φ '' s) := by
  refine G.sBd3 fun i hi => ?_
  rw [sub114, ← Sub.mul15, h i, mul_assoc, ← G.inlEqSingleEq (φ i)]
  exact (G.mulBd264 _ _ ⊤).trans (G.sSubLe fun _ e _ => ⟨i, hi, e.symm⟩)
/-- 推出G.IsLocalIdeal (Sub.sub18 f⊥) -/
theorem sub79 {f:M.toSMS.saEnd} {φ:ι → ι} (h: ∀ i, f*G.π i = G.π (φ i)*f) :
    G.IsLocalIdeal (Sub.sub18 f ⊥) := fun i => by
  rw [← Sub.galConnectionSub f, ← Sub.mul15, h i, Sub.mul15]
  exact ((Sub.galConnectionSub _).monotone_l ((Sub.galConnectionSub f).l_u_le ⊥)).trans (Sub.galConnectionSub _).l_bot.le
/-- 用交与并展开S -/
private theorem IsLocalIdeal.union14 {G:SASupp M ι} {S:M.Sub Unit} (h:G.IsLocalIdeal S) {s s':Set ι}
    (hs:Disjoint s s'):S ⊓ G.midFldGt (s ∪ s') = S ⊓ G.midFldGt s ⊔ S ⊓ G.midFldGt s' := by
  refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ (G.sSubLe fun _ hi _ => .inl hi))
    (inf_le_inf_left _ (G.sSubLe fun _ hi _ => .inr hi)))
  have part: ∀ u, (fun k => (G.degMinpoly u).1 (x k)) ∈ (S ⊓ G.midFldGt u).1 := fun u =>
    ⟨G.sBd20 (fun i _ => h i) ⟨x, hx.1, rfl⟩, x, trivial, rfl⟩
  have e := G.iffSelf.1 hx.2
  rw [G.unionEqAdd hs] at e
  exact Submodule.mem_sup.2 ⟨_, part s, _, part s', funext fun _ => e⟩
/-- 将rank化为和 -/
private theorem IsLocalIdeal.unionEqAdd7 {G:SASupp M ι} {S:M.Sub Unit} (h:G.IsLocalIdeal S) {s s':Set ι}
    (hs:Disjoint s s'):rank (S ⊓ G.midFldGt (s ∪ s')) = rank (S ⊓ G.midFldGt s)+rank (S ⊓ G.midFldGt s') := by
  rw [← rankinf, ← h.union14 hs, ← inf_inf_distrib_left, ← inter3, hs.inter_eq, emptyEqBot, inf_bot_eq,
    FMS.rank_bot, add_zero]
/-- 将rank展开为有限和 -/
theorem IsLocalIdeal.sum93 {G:SASupp M ι} {S:M.Sub Unit} (h:G.IsLocalIdeal S) {κ:Type} (t:Finset κ) (s:κ → Set ι)
    (hs:(t:Set κ).PairwiseDisjoint s):rank (S ⊓ G.midFldGt (⋃ k ∈ t, s k)) = ∑ k ∈ t, rank (S ⊓ G.midFldGt (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [emptyEqBot, FMS.rank_bot]
  | insert k t hk ih =>
    have disjointSpan:Disjoint (s k) (⋃ j ∈ t, s j) := Set.disjoint_iUnion₂_right.2 fun j hj =>
      hs (by simp) (by simp [hj]) (ne_of_mem_of_not_mem hj hk).symm
    rw [Finset.set_biUnion_insert, h.unionEqAdd7 disjointSpan, Finset.sum_insert hk, ih (hs.subset (by simp))]
end SASupp
section monotoneL
variable {ι:Type} [Fintype ι]
end monotoneL
section Matrix2g
variable {κ:Type} [Fintype κ] {A B:M.Sub κ}
/-- 选取g实现g.1等式 -/
theorem sm32 (hBA:B ≤ A) (t:Matrix κ κ M.toSMS.saEnd) (hA:A.sub34 t ≤ A) (hB:B.sub34 t ≤ B) :
    ∃ g:(M.toCMS.sNeMass A B hBA (relNe _ _)).toSMS.saEnd, ∀ x:A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ :=
  EvalQ.sm32 hBA t hA hB
/-- 由条件集构造子代数 -/
def subalgSubalgEnd (b a:M.Sub Unit):Subalgebra K M.toSMS.saEnd := {
  carrier := {f | a.sub3 f ≤ a ∧ b.sub3 f ≤ b}
  mul_mem' {f g} hf hg := ⟨(Sub.mul15 f g a).trans_le (((Sub.galConnectionSub f).monotone_l hg.1).trans hf.1),
    (Sub.mul15 f g b).trans_le (((Sub.galConnectionSub f).monotone_l hg.2).trans hf.2)⟩, add_mem' {f g} hf hg := ⟨(Sub.addBd11 f g a).trans (sup_le hf.1 hg.1),
    (Sub.addBd11 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx }
/-- 化简证使sub3与sub31相等 -/
theorem exSubalgEndSub {b a:M.Sub Unit} (h:b ≤ a): ∃ ψ:subalgSubalgEnd b a →ₐ[K] (M.relDistinctSubmSys b a h).toSMS.saEnd,
    (∀ f (S:M.Sub Unit), S ≤ a → (sub31 h Unit S).sub3 (ψ f) = sub31 h Unit (S.sub3 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.sub3 f.1 ≤ b := by
  choose g hg using fun f:subalgSubalgEnd b a => EvalQ.exActMat h f.1 f.2.1 f.2.2
  have scalar: ∀ r, g (algebraMap K _ r) = algebraMap K _ r := fun r =>
    (hg _).isomorphicA (EvalQ.algMapA29 h r) (algebraMap K (subalgSubalgEnd b a) r).2.1
  exact ⟨{ toFun := g
           map_one' := by simpa using scalar 1
           map_zero' := by simpa using scalar 0
           map_mul' f f' := (hg _).isomorphicA ((hg f).mul (hg f') f'.2.1) (f*f').2.1
           map_add' f f' := (hg _).isomorphicA ((hg f).add (hg f') f.2.1 f'.2.1) (f+f').2.1
           commutes' := scalar },
    fun f _ hS => (hg f).subLEq f.2.1 hS, fun f => (hg f).iffGE f.2.1⟩
end Matrix2g
end APF.PPM.WittGeo
end
end

/- P.M08625 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityRepMem
open FMS SMS
variable {K:Type} [Field K] {M:FMS.{0} K} {κ:Type} [Fintype κ]
/-- FldZeroZero含N及rep -/
structure FldZeroZero (A:M.Sub κ) (c:ℝ) where
  N:FMS.{0} K
  rep:N.toSMS.W →ₗ[K] (κ → M.toSMS.W)
  inj:Function.Injective rep
  rep_mem: ∀ y, rep y ∈ A.1
  lift:M.Sub Unit → N.Sub Unit
  mem_lift: ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _:Unit => rep (y ()) k) ∈ S.1
  subLeLift: ∀ S, rank (lift S) = c*rank (S.pow κ ⊓ A)
  op: ∀ t:Matrix κ κ M.toSMS.saEnd, A.sub34 t ≤ A → ∃ g:N.toSMS.saEnd, ∀ y, rep (g.1 y) = linProj t (rep y)
section Construction
variable (A:M.Sub κ)
/-- 通过sNeMass构造sq0A -/
abbrev sq0A:FMS.{0} K := M.toCMS.sNeMass A ⊥ bot_le (relNe _ _)
/-- 用liftQ定义subComap -/
def subComap:(sq0A A).toSMS.W →ₗ[K] (κ → M.toSMS.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx
/-- 选取x实现mk等式 -/
theorem smEqY (y:(sq0A A).toSMS.W): ∃ x:A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y
/-- 用外延性证subComap A为单射 -/
theorem injComap:Function.Injective (subComap A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := smEqY A y
  obtain ⟨x', rfl⟩ := smEqY A y'
  exact congrArg _ (Subtype.ext e)
/-- 由CMS.rkBd构造evalE39 -/
def evalE39 (S:M.Sub Unit):(sq0A A).Sub Unit := CMS.rkBd bot_le (relNe _ _) ((S.pow κ).mvPIffEval Unit)
/-- 把提升化为mvPIffEval -/
theorem lift29 (S:M.Sub Unit):CMS.lift (evalE39 A S) = (S.pow κ ⊓ A).mvPIffEval Unit := by
  have bot:(⊥ : M.Sub κ).mvPIffEval Unit ≤ (S.pow κ).mvPIffEval Unit ⊓ A.mvPIffEval Unit := fun x hx =>
    ⟨Sub.subIff7.2 fun i => (bot_le: ⊥ ≤ S.pow κ) (Sub.subIff7.1 hx i),
      Sub.subIff7.2 fun i => (bot_le: ⊥ ≤ A) (Sub.subIff7.1 hx i)⟩
  rw [evalE39, CMS.liftE4, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.subMatEq, Submodule.mem_inf, Sub.subIff7, forall_and]
/-- 属于(evalE39 A S).1的判据 -/
theorem evalIffComap (S:M.Sub Unit) (y:Unit → (sq0A A).toSMS.W) :
    y ∈ (evalE39 A S).1 ↔ ∀ k, (fun _:Unit => subComap A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := smEqY A (y ())
  obtain rfl:(fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above:(fun _ => Submodule.Quotient.mk x) ∈ (evalE39 A S).1 ↔
      (fun q:Unit × κ => x.1 q.2) ∈ (CMS.lift (evalE39 A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift29, Sub.subIff7]
  exact ⟨fun h => Sub.evalSm3.1 (h ()).1, fun h _ => ⟨Sub.evalSm3.2 h, x.2⟩⟩
/-- 化简证核对evalE39对秩的影响 -/
theorem eval30 (S:M.Sub Unit):rank (evalE39 A S) = rank (S.pow κ ⊓ A) := by
  rw [CMS.rel19, lift29, M.relEqCard2, rank]
  simp
/-- 选取g实现subComap等式 -/
theorem subComapE (t:Matrix κ κ M.toSMS.saEnd) (ht:A.sub34 t ≤ A) :
    ∃ g:(sq0A A).toSMS.saEnd, ∀ y, subComap A (g.1 y) = linProj t (subComap A y) := by
  have bot:(⊥ : M.Sub κ).sub34 t ≤ ⊥ := (Submodule.map_bot (linProj t)).le
  obtain ⟨g, hg⟩ := sm32 bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := smEqY A y
  exact congrArg (subComap A) (hg x)
/-- 由同余性证FldZeroZero非空 -/
theorem tendstoNeRep (c:ℝ≥0) (hc:c ≠ 0):Nonempty (FldZeroZero A c) :=
  ⟨{ N := (sq0A A).tendstoNe c hc
     rep := subComap A
     inj := injComap A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := smEqY A y
       exact x.2
     lift := evalE39 A
     mem_lift := evalIffComap A
     subLeLift S := (tendstoNeReal _ c hc _).trans (congrArg _ (eval30 A S))
     op := subComapE A }⟩
end Construction
namespace FldZeroZero
variable {A:M.Sub κ} {c:ℝ} (Z:FldZeroZero A c)
/-- 逐点证lift保持交 -/
theorem infEqRk (S S':M.Sub Unit):Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.subMatEq, Submodule.mem_inf, Z.mem_lift, forall_and]
/-- 维特几何中有Z.lift⊤=⊤ -/
theorem liftEqCastSucc:Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial
/-- 用外延性得g=g' -/
theorem gE11 {g g':Z.N.toSMS.saEnd} (h: ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)):g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))
/-- 用基数控制秩 -/
theorem liftLeDep (hc:0 ≤ c) (S:M.Sub Unit):rank (Z.lift S) ≤ c*(Fintype.card κ*rank S) := by
  rw [Z.subLeLift, ← subEqCard2]
  exact mul_le_mul_of_nonneg_left (strictrank.monotone inf_le_left) hc
/-- 分类时用秩控制基数 -/
theorem depLeLift (hc:0 ≤ c) {ι:Type} [Fintype ι] {f:ι → κ} (hf:Function.Injective f)
    (hA: ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S:M.Sub Unit) :
    c*(Fintype.card ι*rank S) ≤ rank (Z.lift S) := by
  have gEqInl:S.pow ι ≤ (S.pow κ ⊓ A).map (selA K f) := fun x hx => by
    refine Sub.selIff.2 ⟨Function.extend f x 0, ⟨Sub.evalSm3.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk: ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.evalSm3.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.subLeLift, ← subEqCard2]
  exact mul_le_mul_of_nonneg_left ((strictrank.monotone gEqInl).trans (subBd3 _ _)) hc
end FldZeroZero
end APF.PPM.WittGeo.ProbabilityRepMem
end
end

/- P.M32697 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityRepMem
open FMS SMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} (G:SASupp M ι)
/-- 由同余性证明inter4 -/
theorem inter4 (s s':Set ι) (v:M.toSMS.W):(G.degMinpoly s).1 ((G.degMinpoly s').1 v) = (G.degMinpoly (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.mulEqInter s s')) v
/-- 用G.degMinpoly刻画Unit -/
theorem iffSelf {s:Set ι} {v:M.toSMS.W}:(fun _:Unit => v) ∈ (G.midFldGt s).1 ↔ (G.degMinpoly s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e:(G.degMinpoly s).1 (u ()) = v := congrFun e ()
  rw [← e, inter4, Set.inter_self]
/-- 函数属于(G.midFldGt s).1 -/
theorem disjointRightMem (s:Set ι) (v:M.toSMS.W):(fun _:Unit => (G.degMinpoly s).1 v) ∈ (G.midFldGt s).1 :=
  ⟨fun _ => v, trivial, rfl⟩
/-- 化简得G.degMinpoly ∅=0 -/
theorem emptyEqZero:G.degMinpoly ∅ = 0 := by simp [SASupp.degMinpoly]
/-- 分类证函数属于(G.midFldGt s).1 -/
theorem disjointRightSelfMem {s:Set ι} {v:M.toSMS.W} (h: ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _:Unit => v) ∈ (G.midFldGt s).1 := by
  have split:G.degMinpoly s+G.degMinpoly sᶜ = 1 := by rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne2]
  have off:(G.degMinpoly sᶜ).1 v = 0 := by
    rw [SASupp.degMinpoly, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum:(G.degMinpoly s).1 v+(G.degMinpoly sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← iffSelf] at sum
/-- 函数属于(G.midFldGt s').1 -/
theorem hiMapMem {s s':Set ι} {f:M.toSMS.saEnd} (hf: ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i'*f*G.π i = 0)
    {v:M.toSMS.W} (hvAux:(fun _:Unit => v) ∈ (G.midFldGt s).1):(fun _:Unit => f.1 v) ∈ (G.midFldGt s').1 := by
  refine G.sBd3 (f := f) (fun i hi => ?_) ⟨_, hvAux, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine disjointRightSelfMem G (v := f.1 ((G.degMinpoly {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.inlEqSingleEq]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())
/-- 反证证绝对值和为一 -/
theorem sumEqOne2 {δ:Type} (φ:ι → δ) {D:Finset δ} (hD: ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.degMinpoly {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [SASupp.degMinpoly, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]
/-- 推出G.degMinpoly s=0 -/
theorem valEqZero213 {s:Set ι} (h: ∀ i ∈ G.π.support, i ∉ s):G.degMinpoly s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)
end APF.PPM.WittGeo.ProbabilityRepMem
end
end

/- P.M31764 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
/-- 定义midCl -/
abbrev midCl (p:ℕ) [Fact p.Prime]:Type := AlgebraicClosure (ZMod p)
section CoeffH
variable {B:Type} [Fintype B]
/-- 取srA为B→ℝ×ℝ -/
abbrev srA (B:Type):Type := B → ℝ × ℝ
/-- 由Measure.pi构造exCastSubmat -/
def exCastSubmat (j:B → ℕ) (κ:ℝ):Measure (srA B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β+1)*κ).toNNReal).prod (gaussianReal 0 ((j β+1)*κ).toNNReal)
/-- 用求和定义degNeEval -/
def degNeEval (s t:B → ℝ≥0) (ω:srA B):ℝ := ∑ β, (s β*(ω β).1+t β*(ω β).2)
/-- 取morGt为(ω β).1+(ω β).2 -/
def morGt (ω:srA B) (β:B):ℝ := (ω β).1+(ω β).2
/-- 按条件分段定义eval3 -/
def eval3 [DecidableEq B] (T:Finset B):B → ℝ≥0 := fun β => if β ∈ T then 1 else 0
/-- BindD含A及N -/
structure BindD where
  A:ℝ
  N:ℝ
  Δ:ℝ
  R:ℝ
  ε:ℝ
  r:ℝ
  s:ℝ
namespace BindD
variable (P:BindD)
/-- 用条件集定义sr28 -/
def sr28:Set (srA B) := {ω | ∀ β, P.A ≤ morGt ω β ∧ 0 ≤ (ω β).2}
/-- 用交定义sr50 -/
def sr50:Set (srA B) := P.sr28 ∩ ({ω | ∃ β, P.A+P.Δ ≤ morGt ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
/-- 用条件集定义sr49 -/
def sr49:Set (srA B) := {ω | ∀ β, P.A ≤ morGt ω β ∧ morGt ω β < P.A+P.Δ}
/-- 用交定义srCl -/
def srCl:Set (srA B) := P.sr49 ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
/-- 取y为P.A+P.Δ-(ω β).1 -/
def y (ω:srA B) (β:B):ℝ := P.A+P.Δ-(ω β).1
end BindD
end CoeffH
section Geometry
variable {B:Type} [Fintype B] [DecidableEq B] (p:ℕ) [Fact p.Prime]
/-- MatZeroLocus含C及law -/
structure MatZeroLocus (Ω:FMS.{0} (midCl p)) (j:B → ℕ) (κ:ℝ) where
  C:MsSpaceCell (srA B) (Ω.Sub Unit)
  law:C.ν = exCastSubmat j κ
  Y:(B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  one7: ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ degNeEval s t ω}
  fix: ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move: ∀ z, ∃ g:Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  single26: ∀ β c (F:Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p^j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p^j β)) (Pi.single β 1) 0 c ⊓ C.cell (morGt ⁻¹' F) ⊔
        Y (Pi.single β (p^j β)) (Pi.single β 1) 0 c ⊓ C.cell (morGt ⁻¹' F)ᶜ
  meet: ∀ β (E:Set (srA B)) (a a' s:ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1+(j β*(ω β).1+(ω β).2)/(j β+1)+s ≤ a+a') →
    rank (C.cell E ⊓ Y (Pi.single β (p^j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s^2/(4*κ))*C.ν.real E
/-- 取elimInrDep为j β+1 -/
abbrev elimInrDep (j:B → ℕ):B → ℕ := fun β => j β+1
variable {p} {j:B → ℕ}
/-- 取idealSpan为WCP.val T ε -/
abbrev idealSpan {A:Type} [Ring A] [Algebra (midCl p) A] (T:WCP.ProjH (elimInrDep j) →₀ A) (ε:WCP.Pt p B (midCl p)):A :=
  WCP.val T ε
namespace MatZeroLocus
variable {Ω:FMS.{0} (midCl p)} {κ:ℝ} (X:MatZeroLocus p Ω j κ)
/-- 取e为(smsLeS X.C).choose -/
def e:Set (srA B) → Ω.toSMS.saEnd := (smsLeS X.C).choose
/-- 用条件集定义maxE -/
def maxE (D:ℕ) (k:B → ℤ):Set (srA B) := {ω | ∀ β, ⌊(ω β).1*(p:ℝ)^D⌋ = k β}
/-- 取M为X.C.cell P.sr28 -/
def M (P:BindD):Ω.Sub Unit := X.C.cell P.sr28
/-- 取psIdl为X.C.cell P.sr50 -/
def psIdl (P:BindD):Ω.Sub Unit := X.C.cell P.sr50
/-- 由X.C.cell构造smMat5 -/
def smMat5 (P:BindD):Ω.Sub Unit := X.C.cell (P.sr28 \ P.srCl)
/-- 要求存在co满足各项条件 -/
def SAEndSupp (D:ℕ) (F:WCP.Pt p B (midCl p) → Ω.toSMS.saEnd):Prop :=
  ∀ k k':B → ℤ, ∃ co:WCP.ProjH (elimInrDep j) →₀ Ω.toSMS.saEnd,
    (∀ I ∈ co.support, ∀ β, (WCP.domDeg p I β:ℤ) = (k β-k' β)*p^j β) ∧
    ∀ ξ, X.e (maxE (p := p) D k')*F ξ*X.e (maxE (p := p) D k) = idealSpan co ξ
end MatZeroLocus
/-- SACell含U及zero -/
structure SACell {Ω:FMS.{0} (midCl p)} {κ:ℝ} (X:MatZeroLocus p Ω j κ) (D c:ℕ) where
  U:WCP.Pt p B (midCl p) → Ω.toSMS.saEndˣ
  zero:U 0 = 1
  poly:X.SAEndSupp D fun ξ => (U ξ).1
  hGt_5:X.SAEndSupp D fun ξ => (U ξ)⁻¹.1
  measurableSetCommute: ∀ ξ (F:Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (morGt ⁻¹' F))
  hCell3: ∀ ξ β (a:ℝ), (X.C.cell {ω | a ≤ (ω β).2}).sub3 (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  castGtNe: ∀ ξ ε β (a:ℝ), (X.C.cell {ω | a ≤ (ω β).1}).sub3 ((U ε)⁻¹*(U ξ)⁻¹*U (ξ+ε)).1 ≤
    X.C.cell {ω | a-c/(p:ℝ)^D ≤ (ω β).1}
  pt: ∀ (z:B → ℤ) (T:Finset B) (a:ℝ), (X.Y 0 (eval3 T) 0 a).sub3 (U (WCP.wittVec2 p (midCl p) z)).1 ≤
    X.Y z (eval3 T) 0 (a-c/(p:ℝ)^D)
/-- SubRead含G及U -/
structure SubRead (M:FMS.{0} (midCl p)) (j:B → ℕ) (c:ℕ) where
  G:SASupp M (B → ℕ)
  U:WCP.Pt p B (midCl p) → M.toSMS.saEndˣ
  zero:U 0 = 1
  co:WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd
  optionEquivLeftCoeff:WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd
  U_eq: ∀ ξ, (U ξ).1 = idealSpan co ξ
  inv_eq: ∀ ξ, (U ξ)⁻¹.1 = idealSpan optionEquivLeftCoeff ξ
  hom: ∀ I h h', G.π h'*co I*G.π h ≠ 0 ∨ G.π h'*optionEquivLeftCoeff I*G.π h ≠ 0 →
    ∀ β, h' β*p^j β = h β*p^j β+WCP.domDeg p I β
  castGtNe: ∀ ξ ε h h' β, h β+c < h' β → G.π h'*((U ε)⁻¹*(U ξ)⁻¹*U (ξ+ε)).1*G.π h = 0
/-- SAEndCell含G及T -/
structure SAEndCell (N:FMS.{0} (midCl p)) (j:B → ℕ) where
  G:SASupp N (B → ℕ)
  T:WCP.ProjH (elimInrDep j) →₀ N.toSMS.saEnd
  rep:WCP.SmBd p (midCl p) T
  hMulEqAdd_2: ∀ I d, T I*G.π d = G.π (d+WCP.domDeg p I)*T I
/-- 取值为d β/(p:ℝ)^(D+j β) -/
def comapA (p:ℕ) (j:B → ℕ) (D:ℕ) (d:B → ℕ) (β:B):ℝ := d β/(p:ℝ)^(D+j β)
end Geometry
end APF.PPM.WittGeo
end
end

/- P.M89446 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B:Type} [Fintype B]
/-- 由preimage推得ncardLeCard2 -/
private theorem ncardLeCard2 {σ:Type} [Fintype σ] (n:ℕ):{a:σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h:{f:σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn
/-- 用幂控制条件集 -/
private theorem ncardLeCard5 {σ:Type} [Fintype σ] (n:ℕ) :
    {a:σ →₀ ℕ | ∀ v, a v ≤ n}.ncard ≤ (n+1)^Fintype.card σ := by
  classical
  have h := Set.ncard_le_ncard_of_injOn (s := {a:σ →₀ ℕ | ∀ v, a v ≤ n})
    (t := ↑(Fintype.piFinset fun _:σ => Finset.range (n+1))) (fun a => ⇑a)
    (fun a ha => by simpa [Nat.lt_succ_iff] using ha) DFunLike.coe_injective.injOn (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at h
/-- 归纳得∃i,f (i+1)≤(1+η)*f i -/
private theorem addBd289 {f:ℕ → ℝ} {M k:ℕ} {η:ℝ} (hη:0 < η) (h₀:1 ≤ f 0)
    (hf: ∀ i, f i ≤ (i*M+1)^k): ∃ i, f (i+1) ≤ (1+η)*f i := by
  by_contra! hc
  have hgeAux: ∀ i, (1+η)^i ≤ f i := fun i => by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hc i).le
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k (lt_add_of_pos_right 1 hη)).const_mul (((M:ℝ)+1)^k)
  rw [mul_zero] at hlim
  obtain ⟨i, hi, hi₁⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at hi
  have hi₂:(1:ℝ) ≤ i := by exact_mod_cast hi₁
  have:((i:ℝ)*M+1)^k ≤ ((M+1)*i)^k := by
    gcongr
    linarith
  linarith [hgeAux i, hf i]
omit [Fintype B] in
/-- 化简得I v≤WCP.domDeg p I v.1.1 -/
private theorem xBound [DecidableEq B] {p:ℕ} (hp:0 < p) {dep:B → ℕ} (I:WCP.ProjH dep) (v:WCP.inrE dep) :
    I v ≤ WCP.domDeg p I v.1.1 :=
  Finsupp.le_weight _ (by simp [hp.ne']) I
omit [Fintype B] in
/-- 条件集包含于条件集 -/
private theorem depInc [DecidableEq B] {p:ℕ} (hp:0 < p) {dep s:B → ℕ} {n:ℕ} (hn: ∀ β, s β ≤ n) :
    {I:WCP.ProjH dep | ∀ β, WCP.domDeg p I β ≤ s β} ⊆ {I | ∀ v, I v ≤ n} := fun I hI v =>
  (xBound hp I v).trans ((hI _).trans (hn _))
/-- 构造depE23的见证 -/
theorem depE23 [DecidableEq B] (p:ℕ) (hp:0 < p) (j s:B → ℕ) :
    {I:WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le s
  exact (ncardLeCard2 n).subset (depInc hp hn)
/-- 选取s控制条件集 -/
theorem ncardBd4 [DecidableEq B] (p:ℕ) (hp:0 < p) (j c:B → ℕ) {η:ℝ} (hη:0 < η): ∃ s:B → ℕ,
    ({I:WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β+c β}.ncard:ℝ) ≤
      (1+η)*{I:WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard := by
  obtain ⟨M, hM⟩ := Finite.exists_le c
  let f:ℕ → ℝ := fun i => {I:WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ i*c β}.ncard
  have h₀:1 ≤ f 0 := by
    have:0 < {I:WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ 0*c β}.ncard :=
      (Set.ncard_pos (depE23 p hp j _)).mpr ⟨0, fun β => by simp [WCP.domDeg]⟩
    exact Nat.one_le_cast.mpr this
  have hf: ∀ i, f i ≤ (i*M+1)^Fintype.card (WCP.inrE (elimInrDep j)) := fun i => by
    have h := (Set.ncard_le_ncard (depInc hp (dep := elimInrDep j) fun β => Nat.mul_le_mul_left i (hM β))
      (ncardLeCard2 _)).trans (ncardLeCard5 _)
    simp only [f]
    exact_mod_cast h
  obtain ⟨i, hi⟩ := addBd289 hη h₀ hf
  refine ⟨fun β => i*c β, ?_⟩
  simpa only [f, Nat.succ_mul, add_one_mul] using hi
end APF.PPM.WittGeo
end
end

/- P.M32309 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.IntgGeLe
variable {B:Type} [Fintype B]
/-- 维特几何中((i:ℝ)+1)*κ为正 -/
theorem addPos9 (i:ℕ) {κ:ℝ} (hκ:0 < κ):0 < ((i:ℝ)+1)*κ := by positivity
/-- 用和式控制real -/
theorem realLeSum (j:B → ℕ) {κ R:ℝ} (hκ:0 < κ) (hR:0 < R) :
    (exCastSubmat j κ).real {ω | ∃ β, R ≤ (ω β).2} ≤ (∑ β, ((j β:ℝ)+1))*κ/R^2 := by
  have:IsProbabilityMeasure (exCastSubmat j κ) := by unfold exCastSubmat; infer_instance
  have h₁: ∀ β, (exCastSubmat j κ).real {ω | R ≤ (ω β).2} ≤ (j β+1)*κ/R^2 := fun β => by
    have hvAux := addPos9 (j β) hκ
    have hmp:MeasurePreserving (fun ω:srA B => (ω β).2) (exCastSubmat j κ) (gaussianReal 0 ((j β+1)*κ).toNNReal) :=
      measurePreserving_snd.comp (measurePreserving_eval _ β)
    have hch := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := ((j β+1)*κ).toNNReal) 2) hR
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hvAux.le] at hch
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hch)
    refine (hmp.measure_preimage (measurableSet_Ici (a := R)).nullMeasurableSet).le.trans (measure_mono ?_)
    intro x hx
    simpa using le_trans hx (le_abs_self x)
  rw [Set.ofPred_exists, Finset.sum_mul, Finset.sum_div]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun β _ => h₁ β)
end APF.PPM.WittGeo.IntgGeLe
end
end

/- P.M59107 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B:Type} [Fintype B]
/-- 验证exCastSubmat总测度为一 -/
instance (j:B → ℕ) (κ:ℝ):IsProbabilityMeasure (exCastSubmat j κ) := by unfold exCastSubmat; infer_instance
/-- 展开证degNeEval可测 -/
theorem ms4 (s t:B → ℝ≥0):Measurable (degNeEval s t) := by
  unfold degNeEval
  fun_prop
omit [Fintype B] in
/-- 展开证morGt可测 -/
theorem msMorGt:Measurable (morGt:srA B → B → ℝ) := by
  unfold morGt
  fun_prop
/-- MeasurableSet对条件集的封闭性 -/
private theorem msSet28 {q:B → srA B → Prop} (h: ∀ β, MeasurableSet {ω | q β ω}) :
    MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h
omit [Fintype B] in
/-- 维特几何中函数可测 -/
private theorem msGtMorGt (β:B):Measurable fun ω:srA B => morGt ω β := (measurable_pi_apply β).comp msMorGt
namespace BindD
variable (P:BindD)
/-- 验证维特几何的MeasurableSet -/
theorem msSetSr:MeasurableSet (P.sr28:Set (srA B)) :=
  msSet28 fun β => (measurableSet_le measurable_const (msGtMorGt β)).inter
    (measurableSet_le measurable_const (by fun_prop:Measurable fun ω:srA B => (ω β).2))
/-- 用iUnion推出MeasurableSet -/
theorem msSetSr3:MeasurableSet (P.sr50:Set (srA B)) := by
  refine P.msSetSr.inter (.union ?_ (measurableSet_le measurable_const (by fun_prop)))
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun β => measurableSet_le measurable_const (msGtMorGt β)
/-- 验证维特几何的MeasurableSet -/
theorem msSetSr4:MeasurableSet (P.sr49:Set (srA B)) :=
  msSet28 fun β => (measurableSet_le measurable_const (msGtMorGt β)).inter
    (measurableSet_lt (msGtMorGt β) measurable_const)
/-- 验证维特几何的MeasurableSet -/
theorem msSetSr2:MeasurableSet (P.srCl:Set (srA B)) :=
  P.msSetSr4.inter <| msSet28 fun β =>
    have h:Measurable fun ω:srA B => (ω β).2 := by fun_prop
    (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)
omit [Fintype B] in
/-- 展开证P.y可测 -/
theorem msSr:Measurable (P.y:srA B → B → ℝ) := by
  unfold y
  fun_prop
end BindD
end APF.PPM.WittGeo
end
end

/- P.M13501 -/
section
noncomputable section
namespace APF.PPM.WittGeo.InvEqUEq
open FMS SMS MvPolynomial
section dep18
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} (G:SASupp M ι)
/-- 将t展开为二重和 -/
theorem tEqSupp2 (t:M.toSMS.saEnd):t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h'*t*G.π h := by
  have h1: ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]
/-- 化简得t=0 -/
theorem tEqZero5 {t:M.toSMS.saEnd} (h: ∀ h' h, G.π h'*t*G.π h = 0):t = 0 := by
  rw [tEqSupp2 G t]
  simp only [h, Finset.sum_const_zero]
/-- 选取k使k≠0 -/
theorem mulNe12 {a b:M.toSMS.saEnd} {h' h:ι} (hNeA:G.π h'*(a*b)*G.π h ≠ 0) :
    ∃ k, G.π h'*a*G.π k ≠ 0 ∧ G.π k*b*G.π h ≠ 0 := by
  have h1: ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e:G.π h'*(a*b)*G.π h = ∑ k ∈ G.π.support, (G.π h'*a*G.π k)*(G.π k*b*G.π h) := by
    have: ∀ k, (G.π h'*a*G.π k)*(G.π k*b*G.π h) = G.π h'*a*(G.π k*G.π k)*(b*G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at hNeA
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeA
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
/-- 核对t*G.degMinpoly S与积相等 -/
theorem mul182 {t:M.toSMS.saEnd} {S S':Set ι} (hS: ∀ h' h, G.π h'*t*G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t*G.degMinpoly S = G.degMinpoly S'*t := by
  classical
  have h1: ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁:t*G.degMinpoly S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h'*t*G.π h else 0 := by
    rw [← one_mul (t*_), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [SASupp.degMinpoly, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂:G.degMinpoly S'*t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h'*t*G.π h else 0 := by
    rw [← mul_one (_*t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [SASupp.degMinpoly, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0:G.π h'*t*G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end dep18
variable {B:Type} [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {M:FMS.{0} (midCl p)} {c:ℕ}
  (w:SubRead M j c)
/-- 用复合定义evRange -/
abbrev evRange (l r:M.toSMS.saEnd):M.toSMS.saEnd →ₗ[midCl p] M.toSMS.saEnd :=
  LinearMap.mulRight (midCl p) r ∘ₗ LinearMap.mulLeft (midCl p) l
/-- 按定义得evRange l r a=l*a*r -/
theorem mul65 (l r a:M.toSMS.saEnd):evRange l r a = l*a*r := rfl
/-- 反证得h β≤h' β -/
theorem invEqInrLe {ε:WCP.Pt p B (midCl p)} {h h':B → ℕ} (hNeA:w.G.π h'*(w.U ε)⁻¹.1*w.G.π h ≠ 0) (β:B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at hNeA
  refine hNeA (nMem3 (N := ⊥) (evRange (w.G.π h') (w.G.π h)) (x := w.optionEquivLeftCoeff) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out:p.Prime).pos (j β))
  omega
/-- 用二重和定义scalarIm -/
def scalarIm (I:WCP.ProjH (elimInrDep j)):WCP.ProjH (elimInrDep j) →₀ WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd :=
  ∑ a ∈ w.optionEquivLeftCoeff.support, ∑ b ∈ w.co.support, shift p a (monomial (b+I) (1:midCl p)) (w.optionEquivLeftCoeff a*w.co b)
/-- 逐项，将polyMvP3化为数乘 -/
theorem scalarEqAdd (I:WCP.ProjH (elimInrDep j)) (ξ ε:WCP.Pt p B (midCl p)) :
    polyMvP3 ξ (polyMvP3 ε (scalarIm w I)) = valStrictBd (ξ+ε) I • ((w.U ξ)⁻¹*w.U (ξ+ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [scalarIm, map_sum, shiftEqDep, idealSpan, WCP.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e:(monomial (b+I) 1:WCP.psIdl (midCl p) (elimInrDep j)) = monomial b 1*monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring
/-- 由scalarIm推得pow104 -/
theorem pow104 {I J I':WCP.ProjH (elimInrDep j)} {h h':B → ℕ} (hNeA:w.G.π h'*scalarIm w I J I'*w.G.π h ≠ 0) (β:B) :
    h' β*p^j β+WCP.domDeg p I β = h β*p^j β+WCP.domDeg p I' β+WCP.domDeg p J β := by
  simp only [scalarIm, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at hNeA
  obtain ⟨a, -, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeA
  obtain ⟨b, -, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeA
  have e := congrFun (add200 fun h0 => hNeA (by rw [h0, mul_zero, zero_mul])) β
  have hab:w.G.π h'*(w.optionEquivLeftCoeff a*w.co b)*w.G.π h ≠ 0 := fun h0 => hNeA (by
    rw [shiftEqMonomial, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := mulNe12 w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [add15, Pi.add_apply] at e
  omega
/-- 反证得scalarIm w I J I'=0 -/
theorem scalarEqZero {I I':WCP.ProjH (elimInrDep j)} {β:B} (hI:WCP.domDeg p I β+c*p^j β < WCP.domDeg p I' β)
    (J:WCP.ProjH (elimInrDep j)):scalarIm w I J I' = 0 := by
  refine coeffEqZero2 (p := p) (Finsupp.lapply (R := midCl p) I') (fun ε => ?_) J
  suffices hz:(w.U ε)⁻¹.1*polyMvP3 (V := WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd) ε (scalarIm w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine tEqZero5 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc:h β+c < h' β
  ·
    refine coeffEqZero2 (p := p) (evRange (w.G.π h'*(w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.castGtNe ξ ε h h' β hc
    rw [scalarEqAdd, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [mul65, Units.val_mul, mul_assoc] using e
  ·
    refine nMem3 (V' := WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd) (x := scalarIm w I) (N := ⊥) (evRange (w.G.π h'*(w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra hNeA
    have hne':w.G.π h'*((w.U ε)⁻¹.1*scalarIm w I J I')*w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := mulNe12 w.G hne'
    have e := pow104 w hk β
    have hle := Nat.mul_le_mul_right (p^j β) ((invEqInrLe w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega
end APF.PPM.WittGeo.InvEqUEq
end
end

/- P.M33397 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {M:FMS.{0} (midCl p)} {c:ℕ}
/-- 按条件筛出sm39 -/
def sm39 (p:ℕ) (j s:B → ℕ):Type := {I:WCP.ProjH (elimInrDep j) // ∀ β, WCP.domDeg p I β ≤ s β}
/-- 赋予sm39 p j s有限枚举 -/
instance (j s:B → ℕ):Fintype (sm39 p j s) := (depE23 p (Fact.out:p.Prime).pos j s).fintype
/-- 用求和定义mvPMonomial -/
def mvPMonomial {s:B → ℕ} (ξ:WCP.Pt p B (midCl p)) (x:sm39 p j s → M.toSMS.W):M.toSMS.W :=
  ∑ I, WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial I.1 1) • x I
omit [Fintype B] [DecidableEq B] in
/-- 维特几何中有x=0 -/
theorem xEqZero10 {V:Type} [AddCommGroup V] [Module (midCl p) V] (x:WCP.ProjH (elimInrDep j) →₀ V)
    (h: ∀ ξ:WCP.Pt p B (midCl p), (x.sum fun I v => WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := InvEqUEq.xEqY29 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
omit [Fintype B] [DecidableEq B] in
/-- x J属于张成空间 -/
theorem smMem62 {V:Type} [AddCommGroup V] [Module (midCl p) V] (x:WCP.ProjH (elimInrDep j) →₀ V) (J:WCP.ProjH (elimInrDep j)) :
    x J ∈ Submodule.span (midCl p) (Set.range fun ξ:WCP.Pt p B (midCl p) =>
      x.sum fun I v => WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • v) :=
  InvEqUEq.rangeNonneg (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
/-- 取维特几何中的求和 -/
private def ext {s:B → ℕ} (x:sm39 p j s → M.toSMS.W):WCP.ProjH (elimInrDep j) →₀ M.toSMS.W := ∑ I, Finsupp.single I.1 (x I)
/-- 核对polyMvP3与mvPMonomial相等 -/
private theorem mapFinsuppEq {s:B → ℕ} (ξ:WCP.Pt p B (midCl p)) (x:sm39 p j s → M.toSMS.W):InvEqUEq.polyMvP3 ξ (ext x) = mvPMonomial ξ x := by
  simp only [ext, mvPMonomial, map_sum, InvEqUEq.finsupp33]
/-- 反证得ext x I.1=x I -/
private theorem finsuppApplyEq2 {s:B → ℕ} (x:sm39 p j s → M.toSMS.W) (I:sm39 p j s):ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
/-- 用外延性得ext x I=0 -/
private theorem valEqZero558 {s:B → ℕ} (x:sm39 p j s → M.toSMS.W) {I:WCP.ProjH (elimInrDep j)}
    (hI: ¬ ∀ β, WCP.domDeg p I β ≤ s β):ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
/-- 逐点得x=0 -/
theorem xEqZero18 {s:B → ℕ} {x:sm39 p j s → M.toSMS.W} (h: ∀ ξ:WCP.Pt p B (midCl p), mvPMonomial ξ x = 0):x = 0 := by
  have h0:ext x = 0 := xEqZero10 _ fun ξ => (mapFinsuppEq ξ x).trans (h ξ)
  funext I
  rw [← finsuppApplyEq2 x I, h0]
  rfl
open Classical in
/-- 通过diagonal构造rHEqSupp -/
def SubRead.rHEqSupp (w:SubRead M j c) (s d:B → ℕ):Matrix (sm39 p j s) (sm39 p j s) M.toSMS.saEnd :=
  Matrix.diagonal fun I => w.G.degMinpoly {h | ∀ β, h β*p^j β+s β = d β+WCP.domDeg p I.1 β}
/-- ClDim2含𝕄及τ -/
structure ClDim2 (w:SubRead M j c) (s:B → ℕ) where
  𝕄:M.Sub (sm39 p j fun β => s β+c*p^j β)
  τ:WCP.ProjH (elimInrDep j) →₀ Matrix (sm39 p j fun β => s β+c*p^j β) (sm39 p j fun β => s β+c*p^j β) M.toSMS.saEnd
  base: ∀ x, (∀ I, ¬ (∀ β, WCP.domDeg p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  adjLeSm: ∀ J, 𝕄.sub34 (τ J) ≤ 𝕄
  zero: ∀ x ∈ 𝕄.1, linProj (τ 0) x = x
  val: ∀ x ∈ 𝕄.1, ∀ ξ ε:WCP.Pt p B (midCl p),
    mvPMonomial ξ (τ.sum fun J t => WCP.ev (midCl p) (elimInrDep j) ε (MvPolynomial.monomial J 1) • linProj t x) =
      ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) x)
  smE: ∀ d, 𝕄.sub34 (w.rHEqSupp _ d) ≤ 𝕄
  hom: ∀ x ∈ 𝕄.1, ∀ J d, linProj (τ J) (linProj (w.rHEqSupp _ d) x) = linProj (w.rHEqSupp _ (d+WCP.domDeg p J)) (linProj (τ J) x)
section Proof
open InvEqUEq
variable (w:SubRead M j c) {b:B → ℕ}
/-- 将linProj值化为(f I).1 (x I) -/
private theorem mat842 {_:DecidableEq (sm39 p j b)} (f:sm39 p j b → M.toSMS.saEnd) (x:sm39 p j b → M.toSMS.W)
    (I:sm39 p j b):linProj (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [sum15, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
/-- 改写求linProj的值 -/
private theorem pow638 (d:B → ℕ) (x:sm39 p j b → M.toSMS.W) (I:sm39 p j b):linProj (w.rHEqSupp b d) x I =
    (w.G.degMinpoly {h | ∀ β, h β*p^j β+b β = d β+WCP.domDeg p I.1 β}).1 (x I) := by
  rw [SubRead.rHEqSupp, mat842]
/-- 由t和t构造mat44 -/
private def mat44 (x:sm39 p j b → M.toSMS.W) :
    Matrix (sm39 p j b) (sm39 p j b) M.toSMS.saEnd →ₗ[midCl p] (sm39 p j b → M.toSMS.W) where
  toFun t := linProj t x
  map_add' t t' := by
    funext I
    simp [sum15, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [sum15, Finset.smul_sum]
variable (b) in
open Classical in
/-- 按支撑构造有限支撑函数 -/
private def rankLeMinpoly:WCP.ProjH (elimInrDep j) →₀ Matrix (sm39 p j b) (sm39 p j b) M.toSMS.saEnd :=
  Finsupp.onFinset (Finset.univ.biUnion fun I:sm39 p j b => (scalarIm w I.1).support)
    (fun J => Matrix.of fun I' I => scalarIm w I.1 J I'.1) fun J h => by
      by_contra hJA
      refine h (Matrix.ext fun I' I => ?_)
      have:scalarIm w I.1 J = 0 := by
        by_contra hNeA
        exact hJA (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 hNeA⟩)
      rw [Matrix.of_apply, this]
      rfl
/-- 把rankLeMinpoly化为scalarIm -/
private theorem scalarIm9 (J:WCP.ProjH (elimInrDep j)) (I' I:sm39 p j b):rankLeMinpoly w b J I' I = scalarIm w I.1 J I'.1 := rfl
/-- 由linProj构造sumEv -/
private def sumEv (ε:WCP.Pt p B (midCl p)):Module.End (midCl p) (sm39 p j b → M.toSMS.W) := linProj (polyMvP3 ε (rankLeMinpoly w b))
/-- 将sumEv化为数乘 -/
private theorem sum301 (ε:WCP.Pt p B (midCl p)) (x:sm39 p j b → M.toSMS.W):sumEv w ε x =
    (rankLeMinpoly w b).sum fun J t => WCP.ev (midCl p) (elimInrDep j) ε (MvPolynomial.monomial J 1) • linProj t x := by
  change mat44 x (polyMvP3 ε (rankLeMinpoly w b)) = _
  rw [sum123, map_finsuppSum]
  simp only [map_smul]
  rfl
/-- 用复合定义saEnd10 -/
private def saEnd10 (v:M.toSMS.W):M.toSMS.saEnd →ₗ[midCl p] M.toSMS.W :=
  LinearMap.applyₗ v ∘ₗ M.toSMS.saEnd.val.toLinearMap
/-- 用求和定义smMem2 -/
private def smMem2 (ε:WCP.Pt p B (midCl p)) (y:sm39 p j b → M.toSMS.W):WCP.ProjH (elimInrDep j) →₀ M.toSMS.W :=
  ∑ I, Finsupp.mapRange (saEnd10 (y I)) (map_zero _) (polyMvP3 ε (scalarIm w I.1))
/-- 将smMem2 w ε y I'展开为求和 -/
private theorem smEqColumn (ε:WCP.Pt p B (midCl p)) (y:sm39 p j b → M.toSMS.W) (I':WCP.ProjH (elimInrDep j)) :
    smMem2 w ε y I' = ∑ I, (polyMvP3 (V := WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd) ε (scalarIm w I.1) I').1 (y I) := by
  rw [smMem2, Finsupp.finsetSum_apply]
  rfl
/-- 按定义求polyMvP3的值 -/
private theorem smEqAdd (ξ ε:WCP.Pt p B (midCl p)) (y:sm39 p j b → M.toSMS.W) :
    polyMvP3 ξ (smMem2 w ε y) = ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) y) := by
  simp only [smMem2, mvPMonomial, map_sum, ← finsupp28, scalarEqAdd, map_smul]
  rfl
/-- 逐项，把sumEv化为smMem2 -/
private theorem smMemId2 (ε:WCP.Pt p B (midCl p)) (y:sm39 p j b → M.toSMS.W) (I':sm39 p j b) :
    sumEv w ε y I' = smMem2 w ε y I'.1 := by
  rw [smEqColumn, sumEv, sum15]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e:Matrix.entryLinearMap (midCl p) M.toSMS.saEnd I' I (polyMvP3 ε (rankLeMinpoly w b)) =
      Finsupp.lapply (R := midCl p) I'.1 (polyMvP3 ε (scalarIm w I.1)) := by
    rw [finsupp28]
    refine Eq.trans ?_ (finsupp28 (V := WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd) (V' := M.toSMS.saEnd) (Finsupp.lapply (R := midCl p) I'.1) ε (scalarIm w I.1)).symm
    exact congrArg (polyMvP3 ε) (Finsupp.ext fun J => scalarIm9 w J I' I)
  exact congrArg (fun a:M.toSMS.saEnd => a.1 (y I)) e
/-- 逐点得sumEv w ε y=z -/
private theorem zE39 {ε:WCP.Pt p B (midCl p)} {y z:sm39 p j b → M.toSMS.W}
    (h: ∀ ξ, mvPMonomial ξ z = ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) y)):sumEv w ε y = z := by
  have e:smMem2 w ε y = ext z := xEqY29 (p := p) fun ξ => by rw [smEqAdd, mapFinsuppEq, h]
  funext I'
  rw [smMemId2, e, finsuppApplyEq2]
/-- 改写得sumEv w 0 y=y -/
private theorem yE83 (y:sm39 p j b → M.toSMS.W):sumEv w 0 y = y :=
  zE39 w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl
/-- 将linProj值化为y -/
private theorem yE38 (y:sm39 p j b → M.toSMS.W):linProj (rankLeMinpoly w b 0) y = y := by
  rw [← sumFinsuppEq (p := p) (K := midCl p) (rankLeMinpoly w b)]
  exact yE83 w y
/-- 证明mvPMonomial保持加法 -/
private theorem add511 (ξ:WCP.Pt p B (midCl p)) (x y:sm39 p j b → M.toSMS.W):mvPMonomial ξ (x+y) = mvPMonomial ξ x+mvPMonomial ξ y := by
  simp only [mvPMonomial, Pi.add_apply, smul_add, Finset.sum_add_distrib]
/-- 证明mvPMonomial与数乘相容 -/
private theorem smulSumEq (ξ:WCP.Pt p B (midCl p)) (r:midCl p) (x:sm39 p j b → M.toSMS.W) :
    mvPMonomial ξ (r • x) = r • mvPMonomial ξ x := by
  simp only [mvPMonomial, Pi.smul_apply, Finset.smul_sum, smul_comm r]
variable (b) in
/-- 用条件集定义mulEqCard -/
private def mulEqCard:Submodule (midCl p) (sm39 p j b → M.toSMS.W) := {
  carrier := {y | ∀ ξ ε, mvPMonomial ξ (sumEv w ε y) = ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) y)}, add_mem' hx hy ξ ε := by rw [map_add, add511, add511, map_add, hx, hy]
  zero_mem' ξ ε := by simp [mvPMonomial]
  smul_mem' r x hx ξ ε := by rw [map_smul, smulSumEq, smulSumEq, map_smul, hx] }
/-- 改写核对sumEv的等式 -/
private theorem add611 {y:sm39 p j b → M.toSMS.W} (hy:y ∈ mulEqCard w b) (ε ε':WCP.Pt p B (midCl p)) :
    sumEv w ε' (sumEv w ε y) = sumEv w (ε'+ε) y := by
  refine zE39 w fun ξ => ?_
  rw [hy, hy, add_assoc, ← mul_apply_eq_comp, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]
/-- 改写得sumEv w ε y∈mulEqCard w b -/
private theorem addAssocMem {y:sm39 p j b → M.toSMS.W} (hy:y ∈ mulEqCard w b) (ε:WCP.Pt p B (midCl p)) :
    sumEv w ε y ∈ mulEqCard w b := fun ξ ε' => by
  rw [add611 w hy, hy, hy, add_assoc, ← mul_apply_eq_comp, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]
/-- linProj属于N -/
private theorem nMem4 {N:Submodule (midCl p) (sm39 p j b → M.toSMS.W)} {y:sm39 p j b → M.toSMS.W}
    (h: ∀ ε, sumEv w ε y ∈ N) (J:WCP.ProjH (elimInrDep j)):linProj (rankLeMinpoly w b J) y ∈ N := rangeNonneg (p := p) (mat44 y) h J
/-- 推出sumEv w ε y∈N -/
private theorem nMem16 {N:Submodule (midCl p) (sm39 p j b → M.toSMS.W)} {y:sm39 p j b → M.toSMS.W}
    (h: ∀ J, linProj (rankLeMinpoly w b J) y ∈ N) (ε:WCP.Pt p B (midCl p)):sumEv w ε y ∈ N := nMem3 (mat44 y) h ε
/-- 用外延性得y∈mulEqCard w b -/
private theorem yMem12 {s:B → ℕ} (hb: ∀ β, s β+c*p^j β ≤ b β) {y:sm39 p j b → M.toSMS.W}
    (hy: ∀ I, ¬ (∀ β, WCP.domDeg p I.1 β ≤ s β) → y I = 0):y ∈ mulEqCard w b := fun ξ ε => by
  rw [← smEqAdd, ← mapFinsuppEq]
  congr 1
  ext I'
  by_cases hI': ∀ β, WCP.domDeg p I' β ≤ b β
  · exact (finsuppApplyEq2 _ ⟨I', hI'⟩).trans (smMemId2 w ε y ⟨I', hI'⟩)
  rw [valEqZero558 _ hI', smEqColumn]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI: ∀ β, WCP.domDeg p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt:WCP.domDeg p I.1 β+c*p^j β < WCP.domDeg p I' β := by have := hI β; have := hb β; omega
    have h0:polyMvP3 (V := WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd) ε (scalarIm w I.1) I' = 0 :=
      nMem3 (N := ⊥) (Finsupp.lapply (R := midCl p) I') (fun J => scalarEqZero w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]
open Classical in
/-- 逐项证合并两次linProj运算 -/
private theorem pow370 (J:WCP.ProjH (elimInrDep j)) (d:B → ℕ) (x:sm39 p j b → M.toSMS.W) :
    linProj (w.rHEqSupp b d) (linProj (rankLeMinpoly w b J) x) = linProj (rankLeMinpoly w b J) fun I =>
      (w.G.degMinpoly {h | ∀ β, h β*p^j β+WCP.domDeg p J β+b β = d β+WCP.domDeg p I.1 β}).1 (x I) := by
  funext I'
  rw [pow638, sum15, sum15, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, scalarIm9]
  refine congrArg (fun a:M.toSMS.saEnd => a.1 (x I)) (mul182 w.G fun h' h hNeA => forall_congr' fun β => ?_).symm
  have := pow104 w hNeA β
  omega
open Classical in
/-- 由Sub.sub34构造small -/
private def small (M:FMS.{0} (midCl p)) (s b:B → ℕ):M.Sub (sm39 p j b) :=
  Sub.sub34 (Matrix.diagonal fun I:sm39 p j b => if ∀ β, WCP.domDeg p I.1 β ≤ s β then 1 else 0) ⊤
/-- 属于(small M s b).1的判据 -/
private theorem valEqZero750 {s:B → ℕ} {x:sm39 p j b → M.toSMS.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, WCP.domDeg p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [mat842, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [mat842]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm
variable (b) in
/-- 用支撑定义exSmAt -/
private def exSmAt (s:B → ℕ):M.Sub (sm39 p j b) :=
  (rankLeMinpoly w b).support.sup fun J => (small M s b).sub34 (rankLeMinpoly w b J)
/-- linProj属于(exSmAt w b s).1 -/
private theorem suppLeSupMem {s:B → ℕ} {x:sm39 p j b → M.toSMS.W} (hx:x ∈ (small M s b).1)
    (J:WCP.ProjH (elimInrDep j)):linProj (rankLeMinpoly w b J) x ∈ (exSmAt w b s).1 := by
  by_cases hJA:J ∈ (rankLeMinpoly w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).sub34 (rankLeMinpoly w b J)) hJA ⟨x, hx, rfl⟩
  · change mat44 x (rankLeMinpoly w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 hJA, map_zero]
    exact zero_mem _
/-- 按定义得(exSmAt w b s).1≤N -/
private theorem nBd25 {s:B → ℕ} {N:Submodule (midCl p) (sm39 p j b → M.toSMS.W)}
    (h: ∀ x ∈ (small M s b).1, ∀ J, linProj (rankLeMinpoly w b J) x ∈ N):(exSmAt w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A:M.Sub (sm39 p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof
/-- 逐点证ClDim2 w s非空 -/
theorem algNumsEqConj (w:SubRead M j c) (s:B → ℕ):Nonempty (ClDim2 w s) := by
  have elimSym_2: ∀ x ∈ (small M s fun β => s β+c*p^j β).1, x ∈ mulEqCard w _ := fun x hx =>
    yMem12 w (fun _ => le_rfl) (valEqZero750.1 hx)
  refine ⟨⟨exSmAt w _ s, rankLeMinpoly w _, fun x hx => ?_, fun J => ?_, fun x _ => yE38 w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← yE38 w x]
    exact suppLeSupMem w (valEqZero750.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (nBd25 w fun x hx => nMem4 w fun ε => ?_)
    refine nMem4 w (fun ε' => ?_) J
    rw [add611 w (elimSym_2 x hx)]
    exact nMem16 w (suppLeSupMem w hx) _
  · rw [← sum301]
    exact nBd25 w (fun x hx => nMem4 w (addAssocMem w (elimSym_2 x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (nBd25 w fun x hx J => ?_)
    rw [Submodule.mem_comap, pow370]
    exact suppLeSupMem w (valEqZero750.2 fun I hI => by rw [valEqZero750.1 hx I hI, map_zero]) J
  · rw [pow370]
    congr 1
    funext I
    rw [pow638]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega
end APF.PPM.WittGeo
end
end

/- P.M78226 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityRepMem
open FMS SMS
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {M:FMS.{0} (midCl p)} {c:ℕ}
section Values
variable {s:B → ℕ}
/-- 证明mvPMonomial保持减法 -/
theorem sub275 (ξ:WCP.Pt p B (midCl p)) (x x':sm39 p j s → M.toSMS.W):mvPMonomial ξ (x-x') = mvPMonomial ξ x-mvPMonomial ξ x' := by
  simp only [mvPMonomial, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
/-- 改写得x=x' -/
theorem xE117 {x x':sm39 p j s → M.toSMS.W} (h: ∀ ξ:WCP.Pt p B (midCl p), mvPMonomial ξ x = mvPMonomial ξ x'):x = x' :=
  sub_eq_zero.1 (xEqZero18 fun ξ => by rw [sub275, h, sub_self])
/-- 化简证mvPMonomial与1换序 -/
theorem mapSmulGt (ξ:WCP.Pt p B (midCl p)) (f:M.toSMS.saEnd) (x:sm39 p j s → M.toSMS.W) :
    mvPMonomial ξ (fun I => f.1 (x I)) = f.1 (mvPMonomial ξ x) := by
  simp only [mvPMonomial, map_sum, map_smul]
/-- 逐点证mvPMonomial属于S.1 -/
theorem sumMemMem {S:M.Sub Unit} {x:sm39 p j s → M.toSMS.W} (h: ∀ I, (fun _:Unit => x I) ∈ S.1)
    (ξ:WCP.Pt p B (midCl p)):(fun _:Unit => mvPMonomial ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [mvPMonomial, Finset.sum_apply, Pi.smul_apply]) sum
/-- 函数属于(G.midFldGt H).1 -/
theorem xValuesMem {ι:Type} (G:SASupp M ι) {H:Set ι} {x:sm39 p j s → M.toSMS.W}
    (h: ∀ ξ:WCP.Pt p B (midCl p), (fun _:Unit => mvPMonomial ξ x) ∈ (G.midFldGt H).1) (I:sm39 p j s) :
    (fun _:Unit => x I) ∈ (G.midFldGt H).1 :=
  (iffSelf G).2 (congrFun (xE117 fun ξ => (mapSmulGt ξ (G.degMinpoly H) x).trans ((iffSelf G).1 (h ξ))) I)
end Values
section Degree
variable (w:SubRead M j c) {s:B → ℕ}
/-- 按定义求linProj的值 -/
theorem pow518 (d:B → ℕ) (x:sm39 p j s → M.toSMS.W) (I:sm39 p j s):linProj (w.rHEqSupp s d) x I =
    (w.G.degMinpoly {h | ∀ β, h β*p^j β+s β = d β+WCP.domDeg p I.1 β}).1 (x I) := by
  classical
  rw [sum15, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [SubRead.rHEqSupp, Matrix.diagonal_apply_eq]
  · rw [SubRead.rHEqSupp, Matrix.diagonal_apply_ne _ hI.symm]
    rfl
/-- 用和定义repMem -/
def repMem (I:sm39 p j s) (h:B → ℕ):B → ℕ := fun β => h β*p^j β+s β-WCP.domDeg p I.1 β
/-- 用外延性求linProj的值 -/
theorem stmtEqEqEq (d:B → ℕ) (x:sm39 p j s → M.toSMS.W) (I:sm39 p j s) :
    linProj (w.rHEqSupp s d) x I = (w.G.degMinpoly {h | repMem I h = d}).1 (x I) := by
  have statement_eq_proof_type:{h:B → ℕ | ∀ β, h β*p^j β+s β = d β+WCP.domDeg p I.1 β} = {h | repMem I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, repMem, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [pow518, statement_eq_proof_type]
omit [Fintype B] [Fact p.Prime] in
/-- 整数运算证repMem的上下界 -/
theorem powLeRepMem (I:sm39 p j s) (h:B → ℕ) (β:B) :
    h β*p^j β ≤ repMem I h β ∧ repMem I h β ≤ h β*p^j β+s β := by
  have := I.2 β
  simp only [repMem]
  omega
variable {A:M.Sub (sm39 p j s)} {r:ℝ} (Z:FldZeroZero A r)
/-- 选取G实现Z.rep等式 -/
theorem rep15 (hA: ∀ d, A.sub34 (w.rHEqSupp s d) ≤ A) :
    ∃ G:SASupp Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = linProj (w.rHEqSupp s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.rHEqSupp s d) (hA d)
  let D:Finset (B → ℕ) := Finset.image₂ repMem (Finset.univ:Finset (sm39 p j s)) w.G.π.support
  have off: ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.gE11 fun y => funext fun I => by
    have zero:w.G.degMinpoly {h | repMem I h = d} = 0 := valEqZero213 w.G fun h hh (e:repMem I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, stmtEqEqEq, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul: ∀ d d' y I, Z.rep ((g d*g d').1 y) I =
      (w.G.degMinpoly ({h | repMem I h = d} ∩ {h | repMem I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← inter4, ← stmtEqEqEq, ← stmtEqEqEq, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.gE11 fun y => funext fun I => ?_,
    fun d d' hd => Z.gE11 fun y => funext fun I => ?_, Z.gE11 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, stmtEqEqEq]
  · have empty:{h | repMem I h = d} ∩ {h | repMem I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, emptyEqZero]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sumEqOne2 w.G (repMem I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, stmtEqEqEq]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree
variable {w:SubRead M j c} {s:B → ℕ} (C:ClDim2 w s) {r:ℝ} (Z:FldZeroZero C.𝕄 r)
/-- 要求MatRepMem含matMem及val -/
structure MatRepMem (a:SAEndCell Z.N j):Prop where
  matMem: ∀ d y, Z.rep ((a.G.π d).1 y) = linProj (w.rHEqSupp _ d) (Z.rep y)
  val: ∀ (ξ ε:WCP.Pt p B (midCl p)) y,
    mvPMonomial ξ (Z.rep ((idealSpan a.T ε).1 y)) = ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) (Z.rep y))
/-- 逐项证使Z.rep与linProj相等 -/
theorem derEqMap: ∃ T:WCP.ProjH (elimInrDep j) →₀ Z.N.toSMS.saEnd,
    (∀ J y, Z.rep ((T J).1 y) = linProj (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε:WCP.Pt p B (midCl p)) y,
      mvPMonomial ξ (Z.rep ((idealSpan T ε).1 y)) = ((w.U ξ)⁻¹*w.U (ξ+ε)).1.1 (mvPMonomial (ξ+ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.adjLeSm J)
  have off: ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun hJA => Z.gE11 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 hJA]
    exact funext fun I => by simp [sum15]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), idealSpan, WCP.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl
/-- 选取a使MatRepMem C Z a -/
theorem exRepSm: ∃ a:SAEndCell Z.N j, MatRepMem C Z a := by
  obtain ⟨G, hG⟩ := rep15 w Z C.smE
  obtain ⟨T, hT, val⟩ := derEqMap C Z
  refine ⟨⟨G, T, ⟨Z.gE11 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.gE11 fun y => xE117 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle:(w.U ξ)⁻¹*w.U (ξ+ε)*((w.U (ξ+ε))⁻¹*w.U (ξ+ε+ε')) =
        (w.U ξ)⁻¹*w.U (ξ+ε+ε') := by group
    refine (val ξ ε ((idealSpan T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.gE11 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d
end APF.PPM.WittGeo.ProbabilityRepMem
end
end

/- P.M19940 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityRepMem
open FMS SMS
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {M:FMS.{0} (midCl p)} {c:ℕ}
  {w:SubRead M j c} {s:B → ℕ} {C:ClDim2 w s} {r:ℝ} {Z:FldZeroZero C.𝕄 r} {a:SAEndCell Z.N j}
namespace MatRepMem
variable (ha:MatRepMem C Z a)
include ha
/-- 改写证函数属于w.G.midFldGt -/
theorem rangeNonneg {d:B → ℕ} {y:Z.N.toSMS.W} (hy:(fun _:Unit => y) ∈ (a.G.midFldGt {d}).1) (I) :
    (fun _:Unit => Z.rep y I) ∈ (w.G.midFldGt {h | repMem I h = d}).1 := by
  have fixed:(a.G.π d).1 y = y := by rwa [iffSelf, a.G.inlEqSingleEq] at hy
  rw [← fixed, ha.matMem, stmtEqEqEq]
  exact disjointRightMem _ _ _
/-- 用提升控制a.G.midFldGt -/
theorem liftBd {t:ℕ} (ht: ∀ β, s β+c*p^j β ≤ t) (d:B → ℕ) :
    a.G.midFldGt {d} ≤ Z.lift (w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β ∧ d β ≤ h β*p^j β+t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.sSubLe ?_ (ha.rangeNonneg hy I)
  rintro h rfl-β
  exact ⟨(powLeRepMem I h β).1, (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩
/-- 用a.G.midFldGt控制提升 -/
theorem liftLePow {t:ℕ} (ht: ∀ β, s β+c*p^j β ≤ t) (H:Set (B → ℕ)):Z.lift (w.G.midFldGt H) ≤
    a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β*p^j β ≤ d β ∧ d β ≤ h β*p^j β+t} := fun y hy => by
  refine disjointRightSelfMem a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty:{h | repMem I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(powLeRepMem I h β).1, (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.matMem, stmtEqEqEq, ← (iffSelf w.G).1 ((Z.mem_lift _ y).1 hy I), inter4, empty, emptyEqZero, map_zero]
  rfl
/-- 用提升控制sub3 -/
theorem move (ε:WCP.Pt p B (midCl p)) (d:B → ℕ):(a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤
    Z.lift ((w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β+c*p^j β}).sub3 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low: ∀ I, (fun _:Unit => Z.rep (y ()) I) ∈ (w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β}).1 := fun I => by
    refine w.G.sSubLe ?_ (ha.rangeNonneg hy I)
    rintro h rfl-β
    exact (powLeRepMem I h β).1
  have values: ∀ ξ:WCP.Pt p B (midCl p),
      (fun _:Unit => mvPMonomial ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((idealSpan a.T ε).1 (y ())) I)) ∈
        (w.G.midFldGt {h | ∀ β, h β*p^j β ≤ d β+c*p^j β}).1 := fun ξ => by
    rw [mapSmulGt, ha.val]
    refine hiMapMem w.G (f := ((w.U ε)⁻¹*(w.U ξ)⁻¹*w.U (ξ+ε)).1) (fun h hh h' hh' => ?_)
      (sumMemMem low (ξ+ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.castGtNe ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p^j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, xValuesMem w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end MatRepMem
end APF.PPM.WittGeo.ProbabilityRepMem
end
end

/- P.M79861 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.SumPoly
open FMS SMS
section Action
variable {K:Type} [Field K] {M:FMS.{0} K} {b a:M.Sub Unit} (h:b ≤ a)
/-- 选取满足条件的saEnd7 -/
def saEnd7:subalgSubalgEnd b a →ₐ[K] (M.relDistinctSubmSys b a h).toSMS.saEnd := (exSubalgEndSub h).choose
open Classical in
/-- 按条件分段定义arActA -/
def arActA (f:M.toSMS.saEnd):(M.relDistinctSubmSys b a h).toSMS.saEnd := if hf:f ∈ subalgSubalgEnd b a then saEnd7 h ⟨f, hf⟩ else 0
variable {h} {f g:M.toSMS.saEnd}
/-- 推出arActA h f=saEnd7 h ⟨f,hf⟩ -/
theorem arAct9 (hf:f ∈ subalgSubalgEnd b a):arActA h f = saEnd7 h ⟨f, hf⟩ := dite_eq_left hf
/-- 分次算子中有arActA h 1=1 -/
theorem arEqEval:arActA h 1 = 1 := (arAct9 (one_mem _)).trans (map_one (saEnd7 h))
/-- 分次算子中有arActA h 0=0 -/
theorem arEqZero:arActA h 0 = 0 := (arAct9 (zero_mem _)).trans (map_zero (saEnd7 h))
/-- 证明arActA保持乘法 -/
theorem arActE (hf:f ∈ subalgSubalgEnd b a) (hg:g ∈ subalgSubalgEnd b a):arActA h (f*g) = arActA h f*arActA h g := by
  rw [arAct9 hf, arAct9 hg, arAct9 (mul_mem hf hg), ← map_mul]
  rfl
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 850000 in
/-- 证明arActA保持加法 -/
theorem arAct5 (hf:f ∈ subalgSubalgEnd b a) (hg:g ∈ subalgSubalgEnd b a):arActA h (f+g) = arActA h f+arActA h g := by
  rw [arAct9 hf, arAct9 hg, arAct9 (add_mem hf hg), ← map_add]
  rfl
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 850000 in
/-- 证明arActA与数乘相容 -/
theorem actE (r:K) (hf:f ∈ subalgSubalgEnd b a):arActA h (r • f) = r • arActA h f := by
  rw [arAct9 hf, arAct9 (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl
/-- 将arActA展开为有限和 -/
theorem arAct44 {ι:Type} (s:Finset ι) {F:ι → M.toSMS.saEnd} (hF: ∀ i ∈ s, F i ∈ subalgSubalgEnd b a) :
    arActA h (∑ i ∈ s, F i) = ∑ i ∈ s, arActA h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using arEqZero
  | insert i s hi ih =>
    have hs: ∀ k ∈ s, F k ∈ subalgSubalgEnd b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, arAct5 (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]
/-- 把sub3化为sub31 -/
theorem arAct49 (hf:f ∈ subalgSubalgEnd b a) {S:M.Sub Unit} (hS:S ≤ a) :
    (sub31 h Unit S).sub3 (arActA h f) = sub31 h Unit (S.sub3 f) := by
  rw [arAct9 hf]
  exact (exSubalgEndSub h).choose_spec.1 ⟨f, hf⟩ S hS
/-- 由Units.mk构造saEnd6 -/
def saEnd6 (u:M.toSMS.saEndˣ) (hu:u.1 ∈ subalgSubalgEnd b a) (hu':u⁻¹.1 ∈ subalgSubalgEnd b a) :
    (M.relDistinctSubmSys b a h).toSMS.saEndˣ :=
  Units.mk (arActA h u.1) (arActA h u⁻¹.1) (by rw [← arActE hu hu', Units.mul_inv, arEqEval])
    (by rw [← arActE hu' hu, Units.inv_mul, arEqEval])
variable (h)
/-- 用S⊓a≤T⊓a⊔b刻画sub31 -/
theorem rkBdIff {S T:M.Sub Unit}:sub31 h Unit S ≤ sub31 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [iffSupLeIffIffLeft, Sub.nId, Sub.nId]
/-- 双向比较得sub31 h Unit a=⊤ -/
theorem rkEqTop:sub31 h Unit a = ⊤ := by
  rw [← top6 h Unit]
  exact le_antisymm ((sub31 h Unit).mono le_top) ((rkBdIff h).2 (by simp))
/-- 将sub31值化为sub31 h Unit S -/
theorem leInfLeLeftEq (S:M.Sub Unit):sub31 h Unit (S ⊓ a ⊔ b) = sub31 h Unit S :=
  le_antisymm ((rkBdIff h).2 inf_le_left)
    ((rkBdIff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
/-- 将rank化为差 -/
theorem rkBdE (S:M.Sub Unit):rank (sub31 h Unit S) = rank (S ⊓ a)-rank (S ⊓ b) := by
  rw [subE21, Sub.nId, Sub.nId]
end Action
section Poly
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ}
omit [Fintype B] [DecidableEq B] in
/-- 分次算子中有T I∈V -/
theorem rangeNonneg {A:Type} [Ring A] [Algebra (midCl p) A] (T:WCP.ProjH (elimInrDep j) →₀ A) (V:Submodule (midCl p) A)
    (h: ∀ ξ:WCP.Pt p B (midCl p), idealSpan T ξ ∈ V) (I:WCP.ProjH (elimInrDep j)):T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (smMem62 T I)
omit [Fintype B] [DecidableEq B] in
/-- 将idealSpan展开为有限和 -/
theorem idealSpanE25 {A ι:Type} [Ring A] [Algebra (midCl p) A] (s:Finset ι) (T:ι → WCP.ProjH (elimInrDep j) →₀ A)
    (ξ:WCP.Pt p B (midCl p)):idealSpan (∑ i ∈ s, T i) ξ = ∑ i ∈ s, idealSpan (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm
omit [Fintype B] [DecidableEq B] in
/-- 逐项证idealSpan与arActA换序 -/
theorem idealSpanEqAct {M:FMS.{0} (midCl p)} {b a:M.Sub Unit} (h:b ≤ a) (T:WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd)
    (hT: ∀ I, T I ∈ subalgSubalgEnd b a) (ξ:WCP.Pt p B (midCl p)) :
    idealSpan (T.mapRange (arActA h) arEqZero) ξ = arActA h (idealSpan T ξ) := by
  rw [idealSpan, WCP.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, idealSpan, WCP.val, Finsupp.sum, Finsupp.sum,
    arAct44 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (actE _ (hT I)).symm
omit [Fintype B] [DecidableEq B] in
/-- 逐项得x*T I*y=T' I -/
theorem mul583 {A:Type} [Ring A] [Algebra (midCl p) A] {T T':WCP.ProjH (elimInrDep j) →₀ A} {x y:A}
    (h: ∀ ξ:WCP.Pt p B (midCl p), x*idealSpan T ξ*y = idealSpan T' ξ) (I:WCP.ProjH (elimInrDep j)):x*T I*y = T' I := by
  have h0:x*0*y = 0 := by rw [mul_zero, zero_mul]
  have zero:T.mapRange (fun t => x*t*y) h0-T' = 0 := xEqZero10 (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [idealSpan, WCP.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I
omit [Fintype B] [DecidableEq B] in
/-- 选取co满足Q -/
theorem toRHId {M:FMS.{0} (midCl p)} {ι:Type} (G:SASupp M ι) (F:WCP.Pt p B (midCl p) → M.toSMS.saEnd)
    (Q:WCP.ProjH (elimInrDep j) → ι → ι → Prop)
    (hF: ∀ h h', ∃ co:WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h'*F ξ*G.π h = idealSpan co ξ) :
    ∃ co:WCP.ProjH (elimInrDep j) →₀ M.toSMS.saEnd, (∀ ξ, F ξ = idealSpan co ξ) ∧
      ∀ I h h', G.π h'*co I*G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total: ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq: ∀ ξ, F ξ = idealSpan (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [idealSpanE25, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← mul583 (fun ξ => by rw [← eq, val]) I]
end Poly
end APF.PPM.WittGeo.SumPoly
end
end

/- P.M17319 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {Ω:FMS.{0} (midCl p)} {κ:ℝ}
namespace MatZeroLocus
variable (X:MatZeroLocus p Ω j κ)
/-- 用量化式刻画X.e -/
theorem subLeS:X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E*X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E+X.e F) ∧
    (∀ E, MeasurableSet E → Sub.sub3 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.MsSetCell S ↔ ∀ E, MeasurableSet E → Sub.sub3 (X.e E) S ≤ S := (smsLeS X.C).choose_spec
/-- 推出X.smMat5 P≤X.M P -/
theorem diffSubsetLe (P:BindD):X.smMat5 P ≤ X.M P :=
  X.C.cellBd (P.msSetSr.diff P.msSetSr2) P.msSetSr Set.sdiff_subset.eventuallySubset
/-- 定义FlipH -/
abbrev FlipH (P:BindD):FMS.{0} (midCl p) := Ω.relDistinctSubmSys (X.smMat5 P) (X.M P) (X.diffSubsetLe P)
/-- 由sub31构造algIndepEqZero -/
abbrev algIndepEqZero (P:BindD) (S:Ω.Sub Unit):(X.FlipH P).Sub Unit := sub31 (X.diffSubsetLe P) Unit S
/-- 用下取整定义mvPEqZero -/
def mvPEqZero (P:BindD) (D:ℕ) (ω:srA B) (β:B):ℤ := ⌊(P.A+P.Δ)*(p:ℝ)^D⌋ - ⌊(ω β).1*(p:ℝ)^D⌋
/-- 比较cell在E和F处 -/
private theorem expLeRange {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF h.eventuallySubset
/-- 把sub3化为X.C.cell -/
private theorem cell13 {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F) :
    (X.C.cell F).sub3 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.subLeS.2.2.2.1 F hF, ← Sub.mul15, ← X.subLeS.2.1 E F hE hF, X.subLeS.2.2.2.1 _ (hE.inter hF)]
/-- 验证分次算子的MeasurableSet -/
private def Stab (f:Ω.toSMS.saEnd) (E:Set (srA B)):Prop :=
  MeasurableSet E ∧ (X.C.cell E).sub3 f ≤ X.C.cell E
variable {X} in
/-- 改写得X.Stab f (E ∩ F) -/
private theorem Stab.eval24 {f:Ω.toSMS.saEnd} {E F:Set (srA B)} (hE:X.Stab f E) (hF:X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.hCellE E F hE.1 hF.1]
  exact le_inf ((ComplUnion.monotoneLLe f inf_le_left).trans hE.2) ((ComplUnion.monotoneLLe f inf_le_right).trans hF.2)
variable {X} in
/-- 改写得X.Stab f (E ∪ F) -/
private theorem Stab.mvPNeEval2 {f:Ω.toSMS.saEnd} {E F:Set (srA B)} (hE:X.Stab f E) (hF:X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.hCell2 E F hE.1 hF.1]
  exact (Sub.galConnectionSub f).l_sup.trans_le (sup_le_sup hE.2 hF.2)
/-- 归纳得X.Stab f (⋂ β∈s,E β) -/
private theorem stabMem {f:Ω.toSMS.saEnd} {E:B → Set (srA B)} (hE: ∀ β, X.Stab f (E β)) (s:Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.hCellEqTop.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).eval24 ih
/-- 归纳得X.Stab f (⋃ β∈s,E β) -/
private theorem stabMem2 {f:Ω.toSMS.saEnd} {E:B → Set (srA B)} (hE: ∀ β, X.Stab f (E β)) (s:Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.cellEqBot]; exact (Sub.galConnectionSub f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).mvPNeEval2 ih
/-- 改写得X.Stab f E -/
private theorem stab22 {f:Ω.toSMS.saEnd} {E:Set (srA B)} (hE:MeasurableSet E)
    (h:Commute f (X.e E)):X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.subLeS.2.2.2.1 E hE, ← Sub.mul15, h.eq]
  exact ComplUnion.subBd9 _ _
omit [Fintype B] [DecidableEq B] in
/-- 证明ω β可测 -/
private theorem msGt24 (β:B):Measurable fun ω:srA B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
/-- 证明ω β可测 -/
private theorem msGt22 (β:B):Measurable fun ω:srA B => (ω β).2 := (measurable_pi_apply β).snd
/-- 反证证f属于subalgSubalgEnd -/
private theorem fMem20 (P:BindD) {f:Ω.toSMS.saEnd}
    (hvAux: ∀ F:Set (B → ℝ), MeasurableSet F → Commute f (X.e (morGt ⁻¹' F)))
    (hx: ∀ β (a:ℝ), (X.C.cell {ω | a ≤ (ω β).2}).sub3 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) := by
  have mvP9: ∀ β (a:ℝ), X.Stab f {ω | a ≤ morGt ω β} := fun β a =>
    have hF:MeasurableSet {v:B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.stab22 (msMorGt hF) (hvAux _ hF)
  have mvPBd2: ∀ β (a:ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (msGt22 β), hx β a⟩
  have hM:X.Stab f P.sr28 := by
    convert X.stabMem (fun β => (mvP9 β P.A).eval24 (mvPBd2 β 0)) Finset.univ using 1
    ext ω
    simp [BindD.sr28]
  have hK:X.Stab f (P.sr28 \ P.srCl) := by
    convert hM.eval24 (X.stabMem2 (fun β => (mvP9 β (P.A+P.Δ)).mvPNeEval2 (mvPBd2 β P.R)) Finset.univ) using 1
    ext ω
    simp only [BindD.sr28, BindD.srCl, BindD.sr49, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩
/-- X.e E属于subalgSubalgEnd -/
private theorem univMem2 (P:BindD) {E:Set (srA B)} (hE:MeasurableSet E):X.e E ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) :=
  ⟨(X.subLeS.2.2.2.2 _).1 (X.C.cellA2 P.msSetSr) E hE,
    (X.subLeS.2.2.2.2 _).1 (X.C.cellA2 (P.msSetSr.diff P.msSetSr2)) E hE⟩
/-- 分类估计X.algIndepEqZero的上界 -/
private theorem cellBd2 (P:BindD) {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:E ∩ P.srCl ⊆ F):X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR:ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
/-- 通过arActA构造etaleLam -/
private def etaleLam (P:BindD) (E:Set (srA B)):(X.FlipH P).toSMS.saEnd := SumPoly.arActA (X.diffSubsetLe P) (X.e E)
/-- 改写证计算sub3在顶元处的值 -/
private theorem subEqCell2 (P:BindD) {E:Set (srA B)} (hE:MeasurableSet E) :
    Sub.sub3 (X.etaleLam P E) ⊤ = X.algIndepEqZero P (X.C.cell E) := by
  have hM:MeasurableSet (P.sr28:Set (srA B)) := P.msSetSr
  have cut:(X.M P).sub3 (X.e E) = X.C.cell (E ∩ P.sr28) := X.cell13 hE hM
  rw [← SumPoly.rkEqTop (X.diffSubsetLe P), etaleLam, SumPoly.arAct49 (X.univMem2 P hE) le_rfl, cut]
  exact le_antisymm (X.cellBd2 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.cellBd2 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)
/-- 改写得X.etaleLam P E=0 -/
private theorem etaleEqZero (P:BindD) {E:Set (srA B)} (hE:MeasurableSet E) (h:E ∩ P.srCl ⊆ ∅):X.etaleLam P E = 0 := by
  rw [← ComplUnion.subIff8, X.subEqCell2 P hE, ← le_bot_iff, ← bot5 (X.diffSubsetLe P) Unit, ← X.C.cellEqBot]
  exact X.cellBd2 P hE .empty h
/-- 将X.etaleLam化为积 -/
private theorem etaleLam3 (P:BindD) {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F) :
    X.etaleLam P (E ∩ F) = X.etaleLam P E*X.etaleLam P F := by
  rw [etaleLam, X.subLeS.2.1 E F hE hF, SumPoly.arActE (X.univMem2 P hE) (X.univMem2 P hF), etaleLam, etaleLam]
/-- 将X.etaleLam化为和 -/
private theorem etaleLamE (P:BindD) {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:Disjoint E F):X.etaleLam P (E ∪ F) = X.etaleLam P E+X.etaleLam P F := by
  rw [etaleLam, X.subLeS.2.2.1 E F hE hF h, SumPoly.arAct5 (X.univMem2 P hE) (X.univMem2 P hF), etaleLam, etaleLam]
/-- 改写证E换成F不改变etaleLam -/
private theorem etaleLam2 (P:BindD) {E F:Set (srA B)} (hE:MeasurableSet E) (hF:MeasurableSet F)
    (h:E ∩ P.srCl = F ∩ P.srCl):X.etaleLam P E = X.etaleLam P F := by
  have hR:MeasurableSet (P.srCl:Set (srA B)) := P.msSetSr2
  have cut: ∀ E, MeasurableSet E → X.etaleLam P E = X.etaleLam P (E ∩ P.srCl) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.srCl]
    rw [X.etaleLamE P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.etaleEqZero P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]
variable (p) in
/-- 用条件集定义rHBd -/
private def rHBd (P:BindD) (D:ℕ) (H:Set (B → ℕ)):Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 用m推出MeasurableSet -/
private theorem msSet21 (D:ℕ) (k:B → ℤ):MeasurableSet (maxE (p := p) D k) := by
  have m:Measurable fun (ω:srA B) β => ⌊(ω β).1*(p:ℝ)^D⌋ :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 推出MeasurableSet (rHBd p P D H) -/
private theorem msSet20 (P:BindD) (D:ℕ) (H:Set (B → ℕ)):MeasurableSet (rHBd p P D H) := by
  have m:Measurable (mvPEqZero (p := p) P D:srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β:ℤ)}))
variable (p) in
/-- 用下取整定义subMemL -/
private def subMemL (P:BindD) (D:ℕ) (h:B → ℕ):B → ℤ := fun β => ⌊(P.A+P.Δ)*(p:ℝ)^D⌋ - h β
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 用外延性，把rHBd化为maxE -/
private theorem subIffEq (P:BindD) (D:ℕ) (h:B → ℕ):rHBd p P D {h} = maxE (p := p) D (subMemL p P D h) := by
  ext ω
  simp only [rHBd, maxE, subMemL, mvPEqZero, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 逐点证rHBd保持并 -/
private theorem union20 (P:BindD) (D:ℕ) (H H':Set (B → ℕ)) :
    rHBd p P D (H ∪ H') = rHBd p P D H ∪ rHBd p P D H' := by
  ext ω
  simp only [rHBd, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 由disjoint_left推得disjoint14 -/
private theorem disjoint14 (P:BindD) (D:ℕ) {H H':Set (B → ℕ)} (h:Disjoint H H') :
    Disjoint (rHBd p P D H) (rHBd p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, singleIdentity⟩ ⟨b, hb, evalIdentity⟩
  obtain rfl:a = b := funext fun β => Nat.cast_injective (R := ℤ) ((singleIdentity β).symm.trans (evalIdentity β))
  exact Set.disjoint_left.1 h ha hb
variable (p B) in
/-- 构造逐坐标受限的函数集 -/
private def box (P:BindD) (D:ℕ):Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A+P.Δ)*(p:ℝ)^D⌋ - ⌊(P.A-P.R)*(p:ℝ)^D⌋).toNat+1)
omit [Fact p.Prime] in
/-- 推出ω∈rHBd p P D (box B p P D) -/
private theorem boxMem4 (P:BindD) (D:ℕ) {ω:srA B} (hω:ω ∈ P.srCl):ω ∈ rHBd p P D (box B p P D) := by
  have hq:(0:ℝ) ≤ (p:ℝ)^D := by positivity
  have normLeEval: ∀ β, ⌊(P.A-P.R)*(p:ℝ)^D⌋ ≤ ⌊(ω β).1*(p:ℝ)^D⌋ ∧
      ⌊(ω β).1*(p:ℝ)^D⌋ ≤ ⌊(P.A+P.Δ)*(p:ℝ)^D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega
omit [Fact p.Prime] in
/-- 由antisymm推得boxEqInter -/
private theorem boxEqInter (P:BindD) (D:ℕ) (H:Set (B → ℕ)) :
    rHBd p P D (H ∩ box B p P D) ∩ P.srCl = rHBd p P D H ∩ P.srCl := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := boxMem4 (p := p) P D hω
  obtain rfl:h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩
/-- 把和式化为X.etaleLam -/
private theorem etaleLam4 (P:BindD) (D:ℕ) (s:Finset (B → ℕ)) :
    ∑ h ∈ s, X.etaleLam P (rHBd p P D {h}) = X.etaleLam P (rHBd p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.etaleEqZero P (msSet20 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, union20, X.etaleLamE P
      (msSet20 P D _) (msSet20 P D _) (disjoint14 P D (Set.disjoint_singleton_left.2 hs))]
/-- 反证得h∈box B p P D -/
private theorem hMemBox (P:BindD) (D:ℕ) (h:B → ℕ) (ne:X.etaleLam P (rHBd p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.etaleEqZero P (msSet20 P D _) ?_)
  rw [← boxEqInter]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb
/-- 按支撑构造有限支撑函数 -/
private def msLeVolume (P:BindD) (D:ℕ):(B → ℕ) →₀ (X.FlipH P).toSMS.saEnd :=
  Finsupp.onFinset (box B p P D) (fun h => X.etaleLam P (rHBd p P D {h})) (X.hMemBox P D)
/-- 改写证和为一 -/
private theorem sumEqOne7 (P:BindD) (D:ℕ):(X.msLeVolume P D).sum (fun _ f => f) = 1 := by
  rw [msLeVolume, Finsupp.onFinset_sum _ fun _ => rfl, etaleLam4,
    X.etaleLam2 P (msSet20 P D _) .univ, etaleLam, X.subLeS.1, SumPoly.arEqEval]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => boxMem4 P D
/-- 由π和h构造matMem -/
private def matMem (P:BindD) (D:ℕ):SASupp (X.FlipH P) (B → ℕ) where
  π := X.msLeVolume P D
  idem h := (X.etaleLam3 P (msSet20 P D _) (msSet20 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  suppE h h' ne := (X.etaleLam3 P (msSet20 P D _) (msSet20 P D _)).symm.trans (by
    rw [(disjoint14 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.etaleEqZero P .empty Set.inter_subset_left)
  total := X.sumEqOne7 P D
/-- 将π写作SumPoly.arActA值 -/
private theorem matEqAct (P:BindD) (D:ℕ) (h:B → ℕ) :
    (X.matMem P D).π h = SumPoly.arActA (X.diffSubsetLe P) (X.e (maxE (p := p) D (subMemL p P D h))) := by
  rw [← subIffEq]
  rfl
/-- 将midFldGt写作X.algIndepEqZero值 -/
private theorem matEqCell (P:BindD) (D:ℕ) (H:Set (B → ℕ)) :
    (X.matMem P D).midFldGt H = X.algIndepEqZero P (X.C.cell (rHBd p P D H)) := by
  classical
  have pr:(X.matMem P D).degMinpoly H = X.etaleLam P (rHBd p P D H) := by
    change (X.msLeVolume P D).sum _ = _
    rw [msLeVolume, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, etaleLam4]
    refine X.etaleLam2 P (msSet20 P D _) (msSet20 P D _) ?_
    rw [← boxEqInter P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [SASupp.midFldGt, pr, X.subEqCell2 P (msSet20 P D H)]
/-- 使乘h' β的积与和相等 -/
private theorem exCommuteStab (P:BindD) {D:ℕ} {F:WCP.Pt p B (midCl p) → Ω.toSMS.saEnd} (hF:X.SAEndSupp D F)
    (keep: ∀ ξ, F ξ ∈ subalgSubalgEnd (X.smMat5 P) (X.M P)) :
    ∃ co:WCP.ProjH (elimInrDep j) →₀ (X.FlipH P).toSMS.saEnd, (∀ ξ, SumPoly.arActA (X.diffSubsetLe P) (F ξ) = idealSpan co ξ) ∧
      ∀ I h h', (X.matMem P D).π h'*co I*(X.matMem P D).π h ≠ 0 →
        ∀ β, h' β*p^j β = h β*p^j β+WCP.domDeg p I β := by
  refine SumPoly.toRHId (X.matMem P D) _ (fun I h h' => ∀ β, h' β*p^j β = h β*p^j β+WCP.domDeg p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (subMemL p P D h) (subMemL p P D h')
  have m := X.univMem2 P (msSet21 (p := p) D (subMemL p P D h))
  have m' := X.univMem2 P (msSet21 (p := p) D (subMemL p P D h'))
  have mem: ∀ I, co I ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) :=
    SumPoly.rangeNonneg (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ SumPoly.arEqZero, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [subMemL] at this
    zify
    linear_combination -this
  · rw [SumPoly.idealSpanEqAct _ co mem, ← val, SumPoly.arActE (mul_mem m' (keep ξ)) m, SumPoly.arActE m' (keep ξ), matEqAct, matEqAct]
/-- 整数运算证积为零 -/
private theorem powPosPos2 {D c:ℕ} {f:Ω.toSMS.saEnd} {β:B} (hf: ∀ a:ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).sub3 f ≤ X.C.cell {ω | a-c/(p:ℝ)^D ≤ (ω β).1})
    {k k':B → ℤ} (h:k' β+c < k β):X.e (maxE (p := p) D k')*f*X.e (maxE (p := p) D k) = 0 := by
  have hq:(0:ℝ) < (p:ℝ)^D := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) D
  have m: ∀ a:ℝ, MeasurableSet {ω:srA B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (msGt24 β)
  have up:X.C.cell (maxE (p := p) D k) ≤ X.C.cell {ω | k β/(p:ℝ)^D ≤ (ω β).1} :=
    X.expLeRange (msSet21 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← ComplUnion.subIff8, Sub.mul15, Sub.mul15, X.subLeS.2.2.2.1 _ (msSet21 D k),
    ← le_bot_iff]
  refine (ComplUnion.monotoneLLe _ ((ComplUnion.monotoneLLe f up).trans (hf _))).trans ?_
  rw [X.cell13 (msSet21 D k') (m _), ← X.C.cellEqBot]
  refine X.expLeRange ((msSet21 D k').inter (m _)) .empty fun ω hω => ?_
  have low:k β/(p:ℝ)^D-c/(p:ℝ)^D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have:k β-c ≤ ⌊(ω β).1*(p:ℝ)^D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end MatZeroLocus
namespace SACell
variable {X:MatZeroLocus p Ω j κ} {D c:ℕ} (u:SACell X D c) (P:BindD)
/-- (u.U ξ).1属于subalgSubalgEnd -/
private theorem fMemMem (ξ:WCP.Pt p B (midCl p)):(u.U ξ).1 ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) :=
  X.fMem20 P (u.measurableSetCommute ξ) fun β a => (u.hCell3 ξ β a).le
/-- (u.U ξ)⁻¹.1属于subalgSubalgEnd -/
private theorem detNe (ξ:WCP.Pt p B (midCl p)):(u.U ξ)⁻¹.1 ∈ subalgSubalgEnd (X.smMat5 P) (X.M P) :=
  X.fMem20 P (fun F hF => (u.measurableSetCommute ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.hCell3 ξ β a]
    rw [← Sub.mul15, Units.inv_mul, Sub.aId4]
/-- 通过saEnd6构造detNe7 -/
private def detNe7 (ξ:WCP.Pt p B (midCl p)):(X.FlipH P).toSMS.saEndˣ := SumPoly.saEnd6 (u.U ξ) (u.fMemMem P ξ) (u.detNe P ξ)
/-- 化简证整数运算证积为零 -/
private theorem matMemEqZero (ξ ε:WCP.Pt p B (midCl p)) (h h':B → ℕ) (β:B) (hh:h β+(c+1) < h' β) :
    (X.matMem P D).π h'*((u.detNe7 P ε)⁻¹*(u.detNe7 P ξ)⁻¹*u.detNe7 P (ξ+ε)).1*(X.matMem P D).π h = 0 := by
  have m := fun h => X.univMem2 P (MatZeroLocus.msSet21 (p := p) D (MatZeroLocus.subMemL p P D h))
  have hProdSr := mul_mem (u.detNe P ε) (u.detNe P ξ)
  have mat8 := mul_mem hProdSr (u.fMemMem P (ξ+ε))
  have eq:((u.detNe7 P ε)⁻¹*(u.detNe7 P ξ)⁻¹*u.detNe7 P (ξ+ε)).1 =
      SumPoly.arActA (X.diffSubsetLe P) ((u.U ε)⁻¹.1*(u.U ξ)⁻¹.1*(u.U (ξ+ε)).1) := by
    rw [SumPoly.arActE hProdSr (u.fMemMem P _), SumPoly.arActE (u.detNe P ε) (u.detNe P ξ)]
    rfl
  rw [eq, MatZeroLocus.matEqAct, MatZeroLocus.matEqAct, ← SumPoly.arActE (m h') mat8, ← SumPoly.arActE (mul_mem (m h') mat8) (m h),
    ← Units.val_mul, ← Units.val_mul, X.powPosPos2 (u.castGtNe ξ ε β) (by simp only [MatZeroLocus.subMemL]; omega), SumPoly.arEqZero]
end SACell
/-- 选取w满足有界条件 -/
theorem prLeIcc {X:MatZeroLocus p Ω j κ} {D c:ℕ} (u:SACell X D c) (P:BindD) :
    ∃ w:SubRead (X.FlipH P) j (c+1),
      (∀ H:Set (B → ℕ), w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.exCommuteStab P u.poly (u.fMemMem P)
  obtain ⟨optionEquivLeftCoeff, val', hom'⟩ := X.exCommuteStab P u.hGt_5 (u.detNe P)
  have zero:u.detNe7 P 0 = 1 := Units.ext ((congrArg (fun v:Ω.toSMS.saEndˣ => SumPoly.arActA _ v.1) u.zero).trans SumPoly.arEqEval)
  exact ⟨⟨X.matMem P D, u.detNe7 P, zero, co, optionEquivLeftCoeff, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.matMemEqZero P⟩, X.matEqCell P D, fun ξ S hS => SumPoly.arAct49 (u.fMemMem P ξ) hS⟩









end APF.PPM.WittGeo
end
end

/- P.M29448 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ)
/-- 取fIff为β.1.2 -/
abbrev fIff:WCP.inrE dep → ℕ := fun β => β.1.2
variable {dep}
/-- 将β.1.1∈T代入Finset.univ.filter -/
def evalEqZero3 (dep:ι → ℕ) (T:Finset ι):Finset (WCP.inrE dep) := Finset.univ.filter fun β => β.1.1 ∈ T



end APF.PPM.WittGeo
end
end

/- P.M04207 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.MesGeLeDual
/-- 清分母时用指数控制real -/
theorem gsRealLeExp {v:ℝ≥0} {c s:ℝ} (hc:0 < c) (hvAux:(v:ℝ) ≤ c) (hs:0 ≤ s) :
    (gaussianReal 0 v).real (Set.Ici s) ≤ Real.exp (-s^2/(2*c)) := by
  have powLeMul4 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := s/c) s (by positivity)
    (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at powLeMul4
  refine powLeMul4.trans (Real.exp_le_exp.2 ?_)
  have var:(v:ℝ)*(s/c)^2 ≤ c*(s/c)^2 := by gcongr
  have: -(s/c)*s+c*(s/c)^2/2 = -s^2/(2*c) := by field_simp; ring
  linarith
variable {J:Type} [Fintype J]
/-- 选取c实现⇑φ等式 -/
private theorem isHomIffCl (φ:StrongDual ℝ ((J → ℝ) × ℝ)): ∃ (c:J → ℝ) (b:ℝ),
    ⇑φ = fun q => ∑ i, c i*q.1 i+b*q.2 := by
  classical
  refine ⟨fun i => φ (Pi.single i 1, 0), φ (0, 1), funext fun q => ?_⟩
  have split:q = ∑ i, q.1 i • ((Pi.single i 1, 0):(J → ℝ) × ℝ)+q.2 • (0, 1) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [split]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
/-- 逐项，将μ.map化为积 -/
theorem sumEqProd8 (μ:Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r:J → ℝ} {N:ℝ} (hvAux: ∀ i, 0 ≤ v i)
    (hN: ∑ i, r i^2*v i ≤ N)
    (law: ∀ (c:J → ℝ) (b:ℝ), μ.map (fun q => ∑ i, c i*q.1 i+b*q.2) =
      gaussianReal 0 (∑ i, c i^2*v i+2*b * ∑ i, c i*(r i*v i)+b^2*N).toNNReal) :
    μ.map (fun q => (q.1, q.2 - ∑ i, r i*q.1 i)) =
      (μ.map Prod.fst).prod (gaussianReal 0 (N - ∑ i, r i^2*v i).toNNReal) := by
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  obtain ⟨c, b, form⟩ := isHomIffCl φ
  have left: ⇑(φ.comp (.inl ℝ (J → ℝ) ℝ)) ∘ Prod.fst = fun q:(J → ℝ) × ℝ => ∑ i, c i*q.1 i+0*q.2 :=
    funext fun q => by simp [form]
  have right: ⇑(φ.comp (.inr ℝ (J → ℝ) ℝ)) = (b * ·) := funext fun t => by simp [form]
  have both:(⇑φ ∘ fun q:(J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i*q.1 i)) =
      fun q => ∑ i, (c i-b*r i)*q.1 i+b*q.2 := funext fun q => by
    simp only [form, Function.comp, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have var: ∑ i, (c i-b*r i)^2*v i+2*b * ∑ i, (c i-b*r i)*(r i*v i)+b^2*N =
      ∑ i, c i^2*v i+b^2*(N - ∑ i, r i^2*v i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_sub_left_comm, ← Finset.sum_sub_distrib,
      (add_comm)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have pos:0 ≤ ∑ i, c i^2*v i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hvAux i)
  have pos' := sub_nonneg.2 hN
  rw [charFunDual_prod]
  simp only [charFunDual_eq_charFun_map_one]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) measurable_fst, left, right, both,
    law, law, var, gaussianReal_map_const_mul]
  simp only [charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp [Real.coe_toNNReal _ pos, Real.coe_toNNReal _ pos', add_div,
    Real.coe_toNNReal _ (add_nonneg pos (mul_nonneg (sq_nonneg b) pos'))]
  ring
/-- 用指数控制μ.real -/
theorem realLeExp (μ:Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r:J → ℝ} {N w:ℝ}
    (hvAux: ∀ i, 0 ≤ v i) (hN: ∑ i, r i^2*v i ≤ N) (hw:0 < w) (hN':N - ∑ i, r i^2*v i ≤ w)
    (law: ∀ (c:J → ℝ) (b:ℝ), μ.map (fun q => ∑ i, c i*q.1 i+b*q.2) =
      gaussianReal 0 (∑ i, c i^2*v i+2*b * ∑ i, c i*(r i*v i)+b^2*N).toNNReal)
    {A:Set (J → ℝ)} (hA:MeasurableSet A) {a s:ℝ} (hs:0 ≤ s) (h: ∀ q ∈ A, ∑ i, r i*q i+s ≤ a) :
    μ.real (A ×ˢ Set.Ici a) ≤ Real.exp (-s^2/(2*w))*(μ.map Prod.fst).real A := by
  have sub:A ×ˢ Set.Ici a ⊆ (fun q:(J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i*q.1 i)) ⁻¹' (A ×ˢ Set.Ici s) :=
    fun q hq => ⟨hq.1, le_sub_iff_add_le'.2 ((h _ hq.1).trans hq.2)⟩
  refine (measureReal_mono sub).trans ?_
  rw [← map_measureReal_apply (by fun_prop) (hA.prod measurableSet_Ici), sumEqProd8 μ hvAux hN law, measureReal_prod_prod,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (gsRealLeExp hw ((Real.coe_toNNReal _ (sub_nonneg.2 hN)).trans_le hN') hs)
    measureReal_nonneg
/-- 由q和β构造flat -/
def flat (B:Type):srA B ≃ᵐ (B × Bool → ℝ) where
  toFun ω q := if q.2 then (ω q.1).2 else (ω q.1).1
  invFun x β := (x (β, false), x (β, true))
  left_inv ω := by simp
  right_inv x := funext fun ⟨β, b⟩ => by cases b <;> simp
  measurable_toFun := measurable_pi_iff.2 fun ⟨β, b⟩ => by cases b <;> simp <;> fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop
/-- 推出flat B ω (β,false)=(ω β).1 -/
theorem flat14 {B:Type} (ω:srA B) (β:B):flat B ω (β, false) = (ω β).1 := rfl
/-- 推出flat B ω (β,true)=(ω β).2 -/
theorem flat13 {B:Type} (ω:srA B) (β:B):flat B ω (β, true) = (ω β).2 := rfl
/-- 把映射化为Measure.pi -/
theorem flatEqMes {B:Type} [Fintype B] (j:B → ℕ) (κ:ℝ) :
    (exCastSubmat j κ).map (flat B) = Measure.pi fun q => gaussianReal 0 ((j q.1+1)*κ).toNNReal := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have pre:flat B ⁻¹' Set.univ.pi s = Set.univ.pi fun β => s (β, false) ×ˢ s (β, true) := by
    ext ω
    simp [flat14, flat13, forall_and]
  rw [MeasurableEquiv.map_apply, pre, exCastSubmat, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.prod_prod, Fintype.prod_bool, mul_comm]
end APF.PPM.WittGeo.MesGeLeDual
end
end

/- P.M42264 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
variable {K:Type} [Field K] [Infinite K] {E:Type} [Ring E] [Algebra K E] {t:WCP.ProjH dep →₀ E}
omit [Fintype ι] in
/-- 按定义得Commute x y -/
theorem commute9 (h:WCP.SmBd p K t) {Q Q':(ι → ℕ) → Prop} {x y:E} (hx:x ∈ WCP.iteratedPreimage p K t Q)
    (hy:y ∈ WCP.iteratedPreimage p K t Q'):Commute x y := by
  refine Commute.span_right ?_ y hy
  rintro _ ⟨J, -, rfl⟩
  refine Commute.span_left ?_ x hx
  rintro _ ⟨I, -, rfl⟩
  exact h.commute6 I J
omit [Fact p.Prime] in
/-- 将WCP.finsuppWt展开为求和 -/
theorem elimInrE (ω:ι → ℝ) (a:WCP.ProjH dep):WCP.finsuppWt p ω a = ∑ l, ω l*WCP.finsuppWt p (WCP.valLtOne2 {l}) a := by
  simp only [WCP.finsuppWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [WCP.valLtOne2, hl.symm]) (by simp)]
  simp only [WCP.valLtOne2, Finset.mem_singleton, ite_true, nsmul_eq_mul]
  ring
omit [Fact p.Prime] in
/-- 化简证s换成a不改变finsuppWt -/
theorem finsuppWtE {s a:WCP.ProjH dep} (h: ∀ l, WCP.finsuppWt p (WCP.valLtOne2 {l}) s = WCP.finsuppWt p (WCP.valLtOne2 {l}) a) (ω:ι → ℝ) :
    WCP.finsuppWt p ω s = WCP.finsuppWt p ω a := by
  simp only [elimInrE ω, h]
end APF.PPM.WittGeo.RestrictRight
end
end

/- P.M83421 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} (G:SASupp M ι)
/-- 化简得G.degMinpoly ∅=0 -/
theorem emptyEqZero:G.degMinpoly ∅ = 0 := by simp [SASupp.degMinpoly]
/-- 改写得G.degMinpoly s*G.π i=G.π i -/
theorem mul552 {s:Set ι} {i:ι} (h:i ∈ s):G.degMinpoly s*G.π i = G.π i := by
  rw [← G.inlEqSingleEq, G.mulEqInter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
/-- 改写得G.degMinpoly s*G.π i=0 -/
theorem mulEqZero45 {s:Set ι} {i:ι} (h:i ∉ s):G.degMinpoly s*G.π i = 0 := by
  rw [← G.inlEqSingleEq, G.mulEqInter, Set.inter_singleton_eq_empty.2 h, emptyEqZero G]
/-- 核对f*G.degMinpoly s与积相等 -/
theorem mul713 {f g:M.toSMS.saEnd} {s:Set ι} (h: ∀ i ∈ s, f*G.π i = g*G.π i) :
    f*G.degMinpoly s = g*G.degMinpoly s := by
  simp only [SASupp.degMinpoly, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]
/-- 改写得f=0 -/
theorem fEqZero5 {f:M.toSMS.saEnd} (h: ∀ i, f*G.π i = 0):f = 0 := by
  rw [← mul_one f, ← G.univEqOne2, mul713 G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]
section shift
variable {f:M.toSMS.saEnd} {φ:ι → ι} (h: ∀ i, f*G.π i = G.π (φ i)*f) {s s':Set ι}
include h
/-- 推出f*G.π i=G.π (φ i)*f*G.π i -/
theorem mul1364 (i:ι):f*G.π i = G.π (φ i)*f*G.π i := by
  rw [← h, mul_assoc, G.idem]
/-- 核对积与f*G.degMinpoly s相等 -/
theorem mul224 (hs: ∀ i ∈ s, φ i ∈ s'):G.degMinpoly s'*f*G.degMinpoly s = f*G.degMinpoly s :=
  mul713 G fun i hi => by rw [mul_assoc, h, ← mul_assoc, mul552 G (hs i hi)]
/-- 改写证积为零 -/
theorem mulEqZero13 (hs: ∀ i ∈ s, φ i ∉ s'):G.degMinpoly s'*f*G.degMinpoly s = 0 := by
  rw [mul713 G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, mulEqZero45 G (hs i hi), zero_mul, zero_mul], zero_mul]
/-- 用G.midFldGt s'控制sub3 -/
theorem hneSuppLe (hs: ∀ i ∈ s, φ i ∈ s'):(G.midFldGt s).sub3 f ≤ G.midFldGt s' :=
  (G.sBdSubIdLe (mul1364 G h) s).trans (G.sSubLe fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)
end shift
/-- 用条件集定义submSubalgEnd -/
def submSubalgEnd (A B:M.Sub Unit):Submodule K M.toSMS.saEnd := {
  carrier := {f | A.sub3 f ≤ B}, add_mem' {f g} hf hg := (Sub.addBd11 f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.botE A).trans_le bot_le
  smul_mem' c f hf := (Sub.smulMemLe c f A).trans hf }
end APF.PPM.WittGeo.RestrictRight
end
end

/- Q.M56470 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial
variable {p:ℕ} [Fact p.Prime] {n:ℕ} {k:Type*} [Field k] [CharP k p]
namespace XEqX
/-- 对hf归纳得δ f∈supported k s -/
theorem suppMem2 {σ:Type*} {δ:Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    {s:Set σ} (h: ∀ u ∈ s, δ (X u) ∈ supported k s) {f:MvPolynomial σ k}
    (hf:f ∈ supported k s):δ f ∈ supported k s := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨u, hu, rfl⟩ := hx; exact h u hu
  | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)
/-- 用条件集定义subMemL -/
def subMemL (i:Fin n) (j:ℕ):Set (V n) := {v | v.1 ≠ i ∨ v.2 < j}
/-- 要求pderiv (i,l) f=0 -/
def Pderiv2 (i:Fin n) (f:MvPolynomial (V n) k):Prop := ∀ l, pderiv (i, l) f = 0
/-- 比较supported第2参数的影响 -/
theorem suppBd {i:Fin n} {j j':ℕ} (h:j ≤ j') :
    supported k (subMemL i j) ≤ supported k (subMemL i j') :=
  supported_mono fun v hvAux => by
    rcases hvAux with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)
/-- 验证变量支撑限制 -/
theorem mvPSupported3 {i:Fin n} {l j:ℕ} (h:l < j) :
    (X (i, l):MvPolynomial (V n) k) ∈ supported k (subMemL i j) :=
  X_mem_supported.mpr (Or.inr h)
/-- 整数运算得pderiv (i,l) f=0 -/
theorem jNotVars {i:Fin n} {j l:ℕ} {f:MvPolynomial (V n) k} (hf:f ∈ supported k (subMemL i j))
    (hl:j ≤ l):pderiv (i, l) f = 0 := by
  have := derivation_eqOn_supported (D₁ := pderiv (i, l)) (D₂ := 0) (s := subMemL i j)
    (fun u hu => by
      have hu':u ≠ (i, l) := by
        rintro rfl
        simp [subMemL] at hu
        omega
      simp [pderiv_X, hu']) hf
  simpa using this
/-- 验证变量支撑限制 -/
theorem pderivMemSupp {i:Fin n} {j:ℕ} (l:ℕ) {f:MvPolynomial (V n) k}
    (hf:f ∈ supported k (subMemL i j)):pderiv (i, l) f ∈ supported k (subMemL i j) :=
  suppMem2 (fun u _ => by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hf
section Main
variable (i:Fin n) (D:Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
omit [Fact (Nat.Prime p)] [CharP k p] in
/-- 将D化为积 -/
theorem range9 (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0)
    (j:ℕ) (hj:1 ≤ j):D (X (i, j)) =
      -∑ l ∈ Finset.range j, (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) := by
  have := hrec j hj
  simp only [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact this
omit [Fact (Nat.Prime p)] [CharP k p] in
/-- 验证变量支撑限制 -/
theorem suppMem (h0:D (X (i, 0)) = 1)
    (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0)
    (j:ℕ):D (X (i, j)) ∈ supported k (subMemL i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0]; exact Subalgebra.one_mem _
    · rw [range9 i D hrec j hj]
      refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
      have hl:l < j := Finset.mem_range.mp hl
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mvPSupported3 hl) _) (suppBd hl.le (ih l hl))
omit [Fact (Nat.Prime p)] [CharP k p] in
/-- 整数运算证明addEqMvP -/
theorem addEqMvP (h0:D (X (i, 0)) = 1)
    (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0)
    (j:ℕ): ∃ tendstoGtAtTop ∈ supported k (subMemL i j),
      D (X (i, j+1)) = -((X (i, j):MvPolynomial (V n) k)^(p-1)*D (X (i, j)))+tendstoGtAtTop := by
  refine ⟨-∑ l ∈ Finset.range j,
    (X (i, l):MvPolynomial (V n) k)^(p^(j+1-l)-1)*D (X (i, l)), ?_, ?_⟩
  · refine Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun l hl => ?_)
    have hl:l < j := Finset.mem_range.mp hl
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mvPSupported3 hl) _)
      (suppBd hl.le (suppMem i D h0 hrec l))
  · rw [range9 i D hrec (j+1) (by omega), Finset.sum_range_succ, show j+1-j = 1 by omega,
      pow_one]
    ring
omit [Fact (Nat.Prime p)] [CharP k p] in
/-- 推出D f∈supported k (subMemL i j) -/
theorem suppMem3 (hNeA: ∀ v:V n, v.1 ≠ i → D (X v) = 0) (h0:D (X (i, 0)) = 1)
    (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0)
    {j:ℕ} {f:MvPolynomial (V n) k} (hf:f ∈ supported k (subMemL i j)) :
    D f ∈ supported k (subMemL i j) := by
  refine suppMem2 (fun u hu => ?_) hf
  by_cases h1:u.1 = i
  · obtain ⟨a, b⟩ := u
    simp only at h1
    subst h1
    have hb:b < j := by simpa [subMemL] using hu
    exact suppBd hb.le (suppMem a D h0 hrec b)
  · rw [hNeA u h1]; exact Subalgebra.zero_mem _
omit [Fact (Nat.Prime p)] in
/-- 改写得x=0 -/
theorem xEqZero36 {x:MvPolynomial (V n) k} {m:ℕ} (hm: ¬ p ∣ m)
    (h:x*(m:MvPolynomial (V n) k) = 0):x = 0 := by
  have hne0:(m:MvPolynomial (V n) k) ≠ 0 := by
    rw [← map_natCast (C:k →+* MvPolynomial (V n) k), Ne, C_eq_zero,
      CharP.cast_eq_zero_iff k p]
    exact hm
  exact (mul_eq_zero.mp h).resolve_right hne0

/-- 对j归纳得b=0∧Pderiv2 i f -/
theorem binLam (hNeA: ∀ v:V n, v.1 ≠ i → D (X v) = 0) (h0:D (X (i, 0)) = 1)
    (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0) :
    ∀ j, ∀ f b:MvPolynomial (V n) k, f ∈ supported k (subMemL i j) → b ∈ supported k (subMemL i j) →
      Pderiv2 i b → D f = b*D (X (i, j)) → b = 0 ∧ Pderiv2 i f := by
  intro j
  induction j with
  | zero =>
    intro f b hf hb _ hD
    have hD0:D f = 0 := by
      have := derivation_eqOn_supported (D₁ := D) (D₂ := 0) (s := subMemL i 0)
        (fun u hu => by
          have hu':u.1 ≠ i := by simpa [subMemL] using hu
          simp [hNeA u hu']) hf
      simpa using this
    rw [hD0, h0, mul_one] at hD
    exact ⟨hD.symm, fun l => jNotVars hf (Nat.zero_le l)⟩
  | succ j ih =>
    intro f b hf hb hbc hD
    have hvAux:((i, j):V n) ∉ subMemL i j := by simp [subMemL]
    have hsetAux:subMemL i (j+1) \ {((i, j):V n)} = subMemL i j := by
      ext ⟨a, c⟩
      by_cases ha:a = i
      · subst ha; simp [subMemL]; omega
      · simp [subMemL, ha]
    have hP:Coeff15 (supported k (subMemL i j)) (eval4 (i, j) f) := by
      have := coeffCondSupp (k := k) (v := ((i, j):V n)) hf
      rwa [hsetAux] at this
    have hB:Coeff15 (supported k (subMemL i j)) (eval4 (i, j) b) := by
      have := coeffCondSupp (k := k) (v := ((i, j):V n)) hb
      rwa [hsetAux] at this
    have hfP:f = (eval4 (i, j) f).eval (X (i, j)) := (evalEqF _ f).symm
    have hStepEqLeISup:b = (eval4 (i, j) b).eval (X (i, j)) := (evalEqF _ b).symm
    set P := eval4 (k := k) ((i, j):V n) f with hPdef
    set B := eval4 (k := k) ((i, j):V n) b with hBdefA
    set cjA := D (X (i, j)) with suppAux8
    have hcj:cjA ∈ supported k (subMemL i j) := suppMem i D h0 hrec j
    obtain ⟨tendstoGtAtTop, hr0, hc⟩ := addEqMvP i D h0 hrec j
    rw [← suppAux8] at hc
    have hBc: ∀ r l, pderiv (i, l) (B.coeff r) = 0 := by
      intro r l
      by_cases hl:j ≤ l
      · exact jNotVars (hB r) hl
      · have hne':((i, j):V n) ≠ (i, l) := by
          intro h; simp at h; omega
        have h1 := eval126 (pderiv (i, l)) B (X (i, j))
        rw [← hStepEqLeISup, hbc l, pderiv_X, Pi.single_apply, ite_eq_right hne', mul_zero, add_zero] at h1
        have h2 := pEqZero4 hvAux (fun r => by rw [coeff59]; exact pderivMemSupp l (hB r)) h1.symm
        have h3 := Finsupp.ext_iff.mp (AddMonoidAlgebra.ext_iff.mp h2) r
        rwa [coeff59, Polynomial.coeff_zero] at h3
    have hBLtP: ∀ r, ¬ p ∣ r → B.coeff r = 0 := by
      have h1 := eval126 (pderiv ((i, j):V n)) B (X (i, j))
      rw [← hStepEqLeISup, hbc j, pderiv_X_self, mul_one] at h1
      have hdc:suppEqUpdate (pderiv ((i, j):V n)) B = 0 := by
        refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
        intro r
        rw [coeff59, Polynomial.coeff_zero]; exact jNotVars (hB r) le_rfl
      rw [hdc, Polynomial.eval_zero, zero_add] at h1
      have h2 := pEqZero4 hvAux hB.derivPS h1.symm
      intro r hr
      obtain ⟨r', rfl⟩: ∃ r', r = r'+1 :=
        ⟨r-1, by
          have:r ≠ 0 := by rintro rfl; exact hr (dvd_zero p)
          omega⟩
      have h3 := Finsupp.ext_iff.mp (AddMonoidAlgebra.ext_iff.mp h2) r'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h3
      exact xEqZero36 hr (by push_cast; exact h3)
    have hQ:(suppEqUpdate D P+Polynomial.C cjA*Polynomial.derivative P -
        B*(Polynomial.C tendstoGtAtTop-Polynomial.X^(p-1)*Polynomial.C cjA)).eval (X (i, j)) = 0 := by
      have h1 := eval126 D P (X (i, j))
      rw [← hfP, ← suppAux8] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hStepEqLeISup]
      have h2:D f = b*(-((X (i, j):MvPolynomial (V n) k)^(p-1)*cjA)+tendstoGtAtTop) := by
        rw [hD, hc]
      rw [h1] at h2
      linear_combination h2
    have hCoeff6:Coeff15 (supported k (subMemL i j)) (suppEqUpdate D P) := fun r => by
      rw [coeff59]; exact suppMem3 i D hNeA h0 hrec (hP r)
    have hAevalGtElim := pEqZero4 hvAux
      ((hCoeff6.add ((Coeff15.C hcj).mul hP.derivPS)).midFldGt
        (hB.mul ((Coeff15.C hr0).midFldGt ((Coeff15.polyMvP16 _).mul (Coeff15.C hcj))))) hQ
    have hE: ∀ r, D (P.coeff r)+cjA*(P.coeff (r+1)*((r:MvPolynomial (V n) k)+1)) -
        (B.coeff r*tendstoGtAtTop-(if p-1 ≤ r then B.coeff (r-(p-1)) else 0)*cjA) = 0 := by
      intro r
      have h1 := Finsupp.ext_iff.mp (AddMonoidAlgebra.ext_iff.mp hAevalGtElim) r
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add, coeff59,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C, ← mul_assoc B, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_pow'] at h1
      linear_combination h1
    have hp2:2 ≤ p := (Fact.out:p.Prime).two_le
    have hB0:B = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
      intro r

      rw [Polynomial.coeff_zero]
      by_cases hr:p ∣ r
      · obtain ⟨m, rfl⟩ := hr
        have e := hE (p*m+(p-1))
        have hnd: ¬ p ∣ p*m+(p-1) := by
          intro h
          have h' := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
          have := Nat.le_of_dvd (by omega) h'
          omega
        have hcast:((p*m+(p-1):ℕ):MvPolynomial (V n) k)+1 = 0 := by
          have := (CharP.cast_eq_zero_iff (MvPolynomial (V n) k) p (p*m+(p-1)+1)).mpr
            ⟨m+1, by rw [Nat.mul_succ]; omega⟩
          rwa [Nat.cast_succ] at this
        rw [hBLtP _ hnd, ite_eq_left (by omega), show p*m+(p-1)-(p-1) = p*m by omega,
          hcast] at e
        have hDx:D (P.coeff (p*m+(p-1))) = (-B.coeff (p*m))*cjA := by
          linear_combination e
        have := ih _ _ (hP _) (Subalgebra.neg_mem _ (hB _))
          (fun l => by rw [map_neg, hBc, neg_zero]) hDx
        exact neg_eq_zero.mp this.1
      · exact hBLtP r hr
    have hb0Aux:b = 0 := by rw [hStepEqLeISup, hB0, Polynomial.eval_zero]
    have hEImpl: ∀ r, D (P.coeff r) = (-(P.coeff (r+1)*((r:MvPolynomial (V n) k)+1)))*cjA := by
      intro r
      have e := hE r
      rw [hB0] at e
      simp only [Polynomial.coeff_zero, ite_self] at e
      linear_combination e
    have hconst: ∀ d r, P.natDegree ≤ r+d →
        Pderiv2 i (P.coeff r) ∧ P.coeff (r+1)*((r:MvPolynomial (V n) k)+1) = 0 := by
      intro d
      induction d with
      | zero =>
        intro r hr
        have hz:P.coeff (r+1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        refine ⟨(ih _ 0 (hP r) (Subalgebra.zero_mem _) (fun l => map_zero _)
          (by rw [hEImpl r, hz]; ring)).2, by rw [hz, zero_mul]⟩
      | succ d succ14 =>
        intro r hr
        have h1 := (succ14 (r+1) (by omega)).1
        have := ih _ _ (hP r) (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hP _)
          (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ r) (Subalgebra.one_mem _))))
          (fun l => by simp [h1 l]) (hEImpl r)
        exact ⟨this.2, neg_eq_zero.mp this.1⟩
    refine ⟨hb0Aux, fun l => ?_⟩
    have h1 := eval126 (pderiv (i, l)) P (X (i, j))
    rw [← hfP] at h1
    rw [h1]
    have hdc:suppEqUpdate (pderiv (i, l)) P = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
      intro r
      rw [coeff59, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).1 l
    have hderAux:Polynomial.derivative P = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
      intro r
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
      exact (hconst P.natDegree r (by omega)).2
    rw [hdc, hderAux]
    simp
end Main
end XEqX
open XEqX in

/-- 改写得pderiv (i,j) F=0 -/
theorem pderivEqZero7 (i:Fin n)
    (D:Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k))
    (hNeA: ∀ v:V n, v.1 ≠ i → D (X v) = 0) (h0:D (X (i, 0)) = 1)
    (hrec: ∀ j, 1 ≤ j → ∑ l ∈ Finset.range (j+1),
      (X (i, l):MvPolynomial (V n) k)^(p^(j-l)-1)*D (X (i, l)) = 0)
    {F:MvPolynomial (V n) k} (hF:D F = 0) (j:ℕ):pderiv (i, j) F = 0 := by
  have hF':F ∈ supported k (subMemL i (F.vars.sup fun v => v.2+1)) := by
    rw [mem_supported]
    intro v hvAux
    exact Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.le_sup (f := fun v:V n => v.2+1) (Finset.mem_coe.mp hvAux)))
  have := binLam i D hNeA h0 hrec _ F 0 hF' (Subalgebra.zero_mem _) (fun l => map_zero _)
    (by rw [hF, zero_mul])
  exact this.2 j
/-- 反证得¬ Irreducible F -/
theorem notIrr {σ:Type*} [PerfectRing k p] {F:MvPolynomial σ k}
    (h: ∀ v, pderiv v F = 0): ¬ Irreducible F := by
  classical
  have hdvd: ∀ m ∈ F.support, ∀ v, p ∣ m v := by
    intro m hm v
    rcases Nat.eq_zero_or_pos (m v) with h0 | hpos
    · rw [h0]; exact dvd_zero p
    have h1 := coeff_pderiv (i := v) F (m-Finsupp.single v 1)
    rw [h v, hahnEqPS] at h1
    have hm':m-Finsupp.single v 1+Finsupp.single v 1 = m := by
      ext u
      by_cases hu:u = v
      · subst hu; simp; omega
      · simp [Ne.symm hu]
    rw [hm'] at h1
    have hc:AddMonoidAlgebra.coeff F m ≠ 0 := mem_support_iff.mp hm
    have h2:(((m-Finsupp.single v 1:σ →₀ ℕ) v:ℕ):k)+1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hc
      · exact h2
    have e:((m-Finsupp.single v 1:σ →₀ ℕ) v)+1 = m v := by simp; omega
    have h3:((m v:ℕ):k) = 0 := by rw [← e]; push_cast; exact h2
    exact (CharP.cast_eq_zero_iff k p _).mp h3
  set G:MvPolynomial σ k := ∑ m ∈ F.support,
    monomial (Finsupp.mapRange (fun x => x/p) (Nat.zero_div p) m)
      ((frobeniusEquiv k p).symm (AddMonoidAlgebra.coeff F m)) with hGdef
  have hG:G^p = F := by
    rw [hGdef, sum_pow_char]
    conv_rhs => rw [← support_sum_monomial_coeff F]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmm:p • Finsupp.mapRange (fun x => x/p) (Nat.zero_div p) m = m := by
      ext v; simp [Nat.mul_div_cancel' (hdvd m hm v)]
    have hfr := frobenius_apply_frobeniusEquiv_symm k p (AddMonoidAlgebra.coeff F m)
    rw [frobenius_def] at hfr
    rw [monomial_pow, hmm, hfr]
  intro hirr
  have hp2:2 ≤ p := (Fact.out:p.Prime).two_le
  rw [← hG] at hirr
  rcases hirr.isUnit_or_isUnit (a := G^(p-1)) (b := G)
    (by rw [← pow_succ]; congr 1; omega) with hu | hu
  · exact hirr.not_isUnit (by
      have:IsUnit G := (isUnit_pow_iff (by omega)).mp hu
      exact this.pow p)
  · exact hirr.not_isUnit (hu.pow p)
end WVD
end
end

/- P.M21700 -/
section
open scoped ENNReal
noncomputable section
namespace APF.AddNeTopLeAdd
open CSys SAIsRing
variable {T:CSys} {ι:Type} [Fintype ι] {S S' B:T.Sub ι} {φ:ℝ}
/-- 推出T.rel S (T.subA φ X)≠∞ -/
theorem relNe4 (ho:S ≤ T.o.pow ι) (hφ:0 ≤ φ) (X:T.Sub ι):T.rel S (T.subA φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (relNe2 ho hφ) (T.relBd S le_sup_right)
/-- 用和控制T.rel -/
theorem relBd47 (φ:ℝ) (X Y Z:T.Sub ι) :
    T.rel X (T.subA φ Z) ≤ T.rel X (T.subA φ Y)+T.rel Y (T.subA φ Z) := by
  refine (T.relBd2 X (T.subA φ Y) _).trans_eq (congrArg _ ?_)
  rw [subA, sup_comm]
  exact T.rel9 le_sup_right Y
/-- 用和控制T.rel B X -/
theorem relBd23 (B S S' X:T.Sub ι):T.rel B X ≤ T.rel S X+T.rel S' X+T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.relBd2 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.relBd19 S S' X)))
/-- 改写证证rel对交次可加 -/
private theorem relBd14 (X Y Y':T.Sub ι):T.rel X (Y ⊓ Y') ≤ T.rel X Y+T.rel X Y' := by
  refine (T.relBd2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBd7 X Y Y') le_rfl
/-- 把T.rel化为实数嵌入 -/
private theorem relEqReal26 (h:T.IsPure S) (hφ:0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ*T.locRank S) := by
  rw [← eNNRealId3 h.2.1 hφ, (mul63 h.1 h.2.1).1 h φ hφ]
/-- 推出0≤T.locRank S -/
private theorem valNonneg36 (S:T.Sub ι):0 ≤ T.locRank S := ENNReal.toReal_nonneg
/-- 改写证rel保持加法 -/
private theorem rel91 (h:T.IsPure S) (h':T.IsPure S') (hB:T.IsPure B)
    (rk:T.locRank B+T.locRank (S ⊓ S') = T.locRank S+T.locRank S') (hφ:0 ≤ φ) :
    T.rel B (T.scale φ (T.o.pow ι))+T.rel (S ⊓ S') (T.scale φ (T.o.pow ι)) =
      T.rel S (T.scale φ (T.o.pow ι))+T.rel S' (T.scale φ (T.o.pow ι)) := by
  have nonneg := fun X:T.Sub ι => mul_nonneg hφ (valNonneg36 X)
  rw [relEqReal26 h hφ, relEqReal26 h' hφ, relEqReal26 hB hφ, relEqReal26 (h.degLeN h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]
/-- 改写比较T.rel的取值 -/
private theorem relBd35 (h:T.IsPure S) (h':T.IsPure S') (hB:T.IsPure B)
    (rk:T.locRank B+T.locRank (S ⊓ S') = T.locRank S+T.locRank S') (hφ:0 ≤ φ) :
    T.rel (T.subA φ S ⊓ T.subA φ S') (T.subA φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := rel18 (S := T.subA φ S ⊓ T.subA φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have cNePow := T.rel5 (A := T.subA φ S) (B := T.subA φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, subA, subA, T.relE, T.relE, ← sup_sup_distrib_right, T.relE,
    ← rel91 h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (relNe2 (h.degLeN h').2.1 hφ)] at cNePow
  have triangle := T.relBd2 B (S ⊔ S') (T.scale φ (T.o.pow ι))
  rw [cNePow, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (relNe2 (sup_le h.2.1 h'.2.1) hφ)).1 triangle
/-- 证rel对交次可加 -/
theorem relBd36 (h:T.IsPure S) (h':T.IsPure S') (hB:T.IsPure B)
    (rk:T.locRank B+T.locRank (S ⊓ S') = T.locRank S+T.locRank S') (hφ:0 ≤ φ) (X:T.Sub ι) :
    T.rel X (T.subA φ (S ⊓ S')) ≤ T.rel X (T.subA φ S)+T.rel X (T.subA φ S')+T.rel B (S ⊔ S') :=
  (T.relBd2 X (T.subA φ S ⊓ T.subA φ S') _).trans
    (add_le_add (relBd14 X _ _) (relBd35 h h' hB rk hφ))
/-- 用和控制实数嵌入 -/
theorem eNNRealLeRel (h':T.IsPure S') (hB:T.IsPure B) (le:S' ≤ B) (hφ:0 ≤ φ) (S:T.Sub ι) :
    ENNReal.ofReal (φ*(T.locRank B-T.locRank S')) ≤ T.rel S (T.subA φ S')+T.rel B (S ⊔ S') := by
  have split := rel18 le φ
  rw [relEqReal26 hB hφ, relEqReal26 h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (valNonneg36 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero:T.rel S' (T.subA φ S') = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using relBd23 B S S' (T.subA φ S')
end APF.AddNeTopLeAdd
end
end

/- P.M29515 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
/-- 比较idealDep在c和c'处 -/
theorem idealBd {c c':ℝ} (h:c ≤ c') (Q:psIdl K dep):idealDep p c Q ≤ idealDep p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩
omit [Fintype ι] [DecidableEq ι] in
/-- 推出D p K I Q∈idealDep p c Q -/
theorem suppMem3 {c:ℝ} {I:ProjH dep} (h:idlEqP p 1 I ≤ c) (Q:psIdl K dep):D p K I Q ∈ idealDep p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 导数理想中idlEqP为零 -/
theorem depEqZero3 (ω:ι → ℝ):idlEqP p ω (0:ProjH dep) = 0 := map_zero _
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 将idlEqP值化为k*natBd p v -/
theorem finsuppEqMul (v:inrE dep) (k:ℕ):idlEqP p 1 (Finsupp.single v k) = k*natBd p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])
omit [Fintype ι] [DecidableEq ι] in
/-- 推出0≤idlEqP p 1 a -/
theorem valNonneg32 (a:ProjH dep):0 ≤ idlEqP p 1 a := degNonneg (fun _ => zero_le_one) a
omit [Fact (Nat.Prime p)] in
/-- 环化简，将idlEqP化为和 -/
theorem add582 {I J L:ProjH dep} (h:domDeg p L = domDeg p I+domDeg p J):idlEqP p 1 L = idlEqP p 1 I+idlEqP p 1 J := by
  rw [depE, depE, depE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring
/-- 改写证D属于idealDep -/
theorem idealDepMem3 (I J:ProjH dep) (Q:psIdl K dep):D p K I (D p K J Q) ∈ idealDep p (idlEqP p 1 J+idlEqP p 1 I) Q := by
  rw [← mul_apply_eq_comp, mulEqDep, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (suppMem3 (by rw [add582 hL, add_comm]) Q)
/-- 归纳证D p K I R属于idealDep -/
theorem idealDepMem {c:ℝ} {Q R:psIdl K dep} (h:R ∈ idealDep p c Q) (I:ProjH dep) :
    D p K I R ∈ idealDep p (c+idlEqP p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJA, rfl⟩ := hx
    exact idealBd (by linarith) Q (idealDepMem3 I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, mulEqHasAntidiagonal]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (idealBd ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, mLeAdd]
    linarith [valNonneg32 (p := p) q.1]
omit [Fintype ι] [DecidableEq ι] in
/-- 改写得0≤γ -/
theorem valNonneg67 {Q:psIdl K dep} {γ:ℝ} (hQ:Q ≠ 0) (h:Q ∈ smDep2 p dep K 1 γ):0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← depIffSupp2.1 h a ha]
  exact valNonneg32 a
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 改写证单项式属于smDep2 -/
theorem monomialDep3 (ω:ι → ℝ) (a:ProjH dep) (c:K):monomial a c ∈ smDep2 p dep K ω (idlEqP p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl
section smE
open Classical in
variable (p dep K) in
/-- 给出comp的取值规则 -/
def comp (δ:ℝ):psIdl K dep →ₗ[K] psIdl K dep :=
  weightedHomogeneousComponent (fun v:inrE dep => (1:ι → ℝ) v.1.1*natBd p v) δ
omit [Fintype ι] [DecidableEq ι] in
omit [Fact (Nat.Prime p)] in
/-- 导数理想中inrE加权齐次 -/
theorem isWtInr {Q:psIdl K dep} {γ:ℝ} (h:Q ∈ smDep2 p dep K 1 γ) :
    IsWeightedHomogeneous (fun v:inrE dep => (1:ι → ℝ) v.1.1*natBd p v) Q γ :=
  fun a ha => depIffSupp2.1 h a (mem_support_iff.2 ha)
omit [Fintype ι] [DecidableEq ι] in
omit [Fact (Nat.Prime p)] in
/-- 推出comp p dep K γ Q=Q -/
theorem depEqQ2 {Q:psIdl K dep} {γ:ℝ} (h:Q ∈ smDep2 p dep K 1 γ):comp p dep K γ Q = Q :=
  (isWtInr h).weightedHomogeneousComponent_same
omit [Fintype ι] [DecidableEq ι] in
omit [Fact (Nat.Prime p)] in
/-- 推出comp p dep K δ Q=0 -/
theorem depEqZero12 {Q:psIdl K dep} {γ δ:ℝ} (h:Q ∈ smDep2 p dep K 1 γ) (hδ:δ ≠ γ):comp p dep K δ Q = 0 :=
  (isWtInr h).weightedHomogeneousComponent_ne δ hδ
/-- 归纳证comp属于张成空间 -/
theorem depSm {c γ δ:ℝ} {Q R:psIdl K dep} (hQ:Q ∈ smDep2 p dep K 1 γ) (h:R ∈ idealDep p c Q) (B:psIdl K dep) :
    comp p dep K δ (R*B) ∈
      Submodule.span K {x | ∃ I:ProjH dep, idlEqP p 1 I ≤ c ∧ ∃ A ∈ smDep p dep K 1 δ, x = D p K I Q*A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0:D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := depMem10 I hQ
      have hx := mulDep3 hD (monomialDep3 1 a b)
      by_cases hδ:δ = γ-idlEqP p 1 I+idlEqP p 1 a
      · rw [← hδ] at hx
        rw [depEqQ2 hx]
        refine Submodule.subset_span ⟨I, hI, _, depIffSupp.2 fun a' ha' => ?_, rfl⟩
        linarith [depIffSupp2.1 (monomialDep3 (p := p) 1 a b) a' ha', valNonneg67 h0 hD]
      · rw [depEqZero12 hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end smE
end APF.PPM.WCP.FinsuppWt
end
end
