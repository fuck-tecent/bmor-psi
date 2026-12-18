import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFamilyData
import Conjectures.Goldbach.AlreadRationalRadical.TensorValueExtensions
import Conjectures.Goldbach.AlreadRationalRadical.GradedRankComparisons

/-! 构造有序延拓族的上确界，并借助余有限收敛控制极限处的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M15565 -/
section
open Filter Topology
noncomputable section
namespace APF
namespace BinFm
namespace CofiniteLat
open RLat
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 用e推出SMonOnePt -/
theorem sGt (S:M.Sub Unit):SMonOnePt Λ fun _ => S := by
  have e:(SatF.const S).at Λ 0 = fun _ => S := funext fun s => SatF.constEqS S _
  exact e ▸ monEnd2.genEnd (SatF.constEqZero S).1 0
/-- 改写证rkLeMinpoly严格单调 -/
theorem strictEnd:StrictMono (monEnd2.rkLeMinpoly:monEnd2 Λ M → ℝ) := fun x y h => by
  have hle:x.rkLeMinpoly ≤ y.rkLeMinpoly := strictMonotoneLe (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (monEnd2.ext fun s => aEqB3 (h.le s) ?_)
  rw [evalEqEval2, evalEqEval2, e]
/-- 化简得SMonOnePt Λ g -/
theorem tendstoOnePt {g:OnePoint K → M.Sub Unit} {a:ℕ → monEnd2 Λ M}
    (lim: ∀ s, Tendsto (fun n => (a n).rkLeMinpoly) atTop (𝓝 (val (g s))))
    (h: ∀ n s, rkDist (g s) ((a n).1 s) = |val (g s)-(a n).rkLeMinpoly|):SMonOnePt Λ g := halfPos fun ε hε => by
  have h₀:Tendsto (fun n => |val (g OnePoint.infty)-(a n).rkLeMinpoly|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩
/-- 选取b控制a n -/
theorem tendstoBd5 (a:ℕ → monEnd2 Λ M) (h:Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).rkLeMinpoly) atTop (𝓝 b.rkLeMinpoly) := by
  have le: ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim: ∀ s, Tendsto (fun n => (a n).rkLeMinpoly) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [evalEqEval2] using CRL.tendstoGtTop7 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, tendstoOnePt lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [supInfCommEq, subE3 (le n s), ← evalEqEval2 (a n) s, abs_of_nonneg (sub_nonneg.2 (strictMonotoneLe (le n s)))]
/-- 选取b控制b -/
theorem tendstoBd13 (a:ℕ → monEnd2 Λ M) (h:Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).rkLeMinpoly) atTop (𝓝 b.rkLeMinpoly) := by
  have le: ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim: ∀ s, Tendsto (fun n => (a n).rkLeMinpoly) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [evalEqEval2] using CRL.tendstoGtTop6 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, tendstoOnePt lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [subE3 (le n s), ← evalEqEval2 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (strictMonotoneLe (le n s)))]
/-- 改写核对Tendsto条件 -/
theorem tendstoGtCofin5 {c:monEnd2 Λ M} {g:OnePoint K → M.Sub Unit}
    (h:Tendsto (fun s => rkDist (c.1 s) (g s)) cofinite (𝓝 0)):Tendsto (fun s => val (g s)) cofinite (𝓝 c.rkLeMinpoly) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← evalEqEval2 c s]
    exact subBd _ _) h)
/-- 线性组合得rel a b≤rkDist a b -/
private theorem relBd10 {L:Type*} [Lattice L] [RLat L] (a b:L):rel a b ≤ rkDist a b := by
  linarith [rel2 a b, relNonneg b a]
variable [Infinite K]
section GenusConditionSubmoduleCondition
variable {𝔞 𝔟:SatF M} (ha:𝔞.HasDeg) (hb:𝔟.HasDeg) (f:ℕ)
include ha hb
/-- 化简证极限为零 -/
theorem tendstoGtCofin :
    Tendsto (fun s => rkDist ((𝔞.degLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le: ∀ s, (𝔞.degLeN 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (SatF.iSupMonoSubmSysLe (SatF.iffIffConst.2 fun _ => inf_le_left) _) (SatF.iSupMonoSubmSysLe (SatF.iffIffConst.2 fun _ => inf_le_right) _)
  simpa only [subE3 (le _), cofinEq, sub_self] using
    (tendstoGtCofin4 (Λ := Λ) ha hb f).sub_const (𝔞.degLeN 𝔟).rank
/-- 化简证线性组合证极限为零 -/
theorem tendstoGtCofin3 :
    Tendsto (fun s => rkDist ((𝔞.algIndepAlg 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le: ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.algIndepAlg 𝔟).at Λ f s := fun s =>
    sup_le (SatF.iSupMonoSubmSysLe SatF.leSupLeftLeSupRightLe _) (SatF.iSupMonoSubmSysLe SatF.leSupRightLe2 _)
  have e: ∀ s, rkDist ((𝔞.algIndepAlg 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)-(𝔞.degLeN 𝔟).rank := fun s => by
    have := val_sup_add_val_inf (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [cofinEq, cofinEq] at this
    rw [supInfCommEq, subE3 (le s), cofinEq]
    linarith [SatF.add132 ha hb]
  simpa only [e, sub_self] using (tendstoGtCofin4 (Λ := Λ) ha hb f).sub_const (𝔞.degLeN 𝔟).rank
end GenusConditionSubmoduleCondition
/-- 选取m满足Tendsto -/
theorem tendstoGtCofin11 (x y:monEnd2 Λ M): ∃ m:monEnd2 Λ M, Tendsto (fun s => rkDist (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  ncardEqMap fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exHaLeMaxLeft x y (ε := ε/3) (by positivity)
    refine ⟨monEnd2.gen Λ f _ (ha.1.degLeN hb.1), ?_⟩
    filter_upwards [(tendstoGtCofin (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε/3) (by positivity)] with s hs
    have h₁ := relBd4 ((𝔞.degLeN 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := addBd31 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [supInfCommEq] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])
/-- 选取j满足Tendsto -/
theorem grpEqReal (x y:monEnd2 Λ M): ∃ j:monEnd2 Λ M, Tendsto (fun s => rkDist (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  ncardEqMap fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exHaLeMaxLeft x y (ε := ε/3) (by positivity)
    refine ⟨monEnd2.gen Λ f _ (ha.1.algIndepAlg hb.1), ?_⟩
    filter_upwards [(tendstoGtCofin3 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε/3) (by positivity)] with s hs
    have h₁ := relBd4 ((𝔞.algIndepAlg 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := addBd39 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [supInfCommEq] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])
/-- 由supInfCommEq推得isGLBAux -/
theorem isGLBAux {x y m:monEnd2 Λ M} (h:Tendsto (fun s => rkDist (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => xLeY3 h fun s => (relBd _ ?_).trans (relBd10 _ _),
    fun w hw => xLeY3 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [supInfCommEq]
    exact (relBd3 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (relBd10 _ _)
/-- 由supInfCommEq推得isLUBAux -/
theorem isLUBAux {x y j:monEnd2 Λ M} (h:Tendsto (fun s => rkDist (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => xLeY3 h fun s => ?_,
    fun w hw => xLeY3 h fun s => (relBd _ ?_).trans (relBd10 _ _)⟩
  · rw [supInfCommEq]
    refine (relBd3 ?_ _).trans (relBd10 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)
/-- 改写证极限为零 -/
theorem tendstoGtCofin8 {x y m:monEnd2 Λ M} (h:IsGLB {x, y} m) :
    Tendsto (fun s => rkDist (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendstoGtCofin11 x y
  rwa [h.unique (isGLBAux hm)]
/-- 改写证极限为零 -/
theorem tendstoGtCofin10 {x y j:monEnd2 Λ M} (h:IsLUB {x, y} j) :
    Tendsto (fun s => rkDist (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := grpEqReal x y
  rwa [h.unique (isLUBAux hj)]
/-- 化简证明add152 -/
theorem add152 {x y j m:monEnd2 Λ M} (hj:IsLUB {x, y} j) (hm:IsGLB {x, y} m) :
    j.rkLeMinpoly+m.rkLeMinpoly = x.rkLeMinpoly+y.rkLeMinpoly := by
  have h := (tendstoGtCofin5 (tendstoGtCofin10 hj)).add (tendstoGtCofin5 (tendstoGtCofin8 hm))
  simp only [val_sup_add_val_inf, evalEqEval2] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
/-- 化简得∃b,IsLUB S b -/
theorem exIsLUB (S:Set (monEnd2 Λ M)): ∃ b, IsLUB S b := by
  choose j hj using fun x y:monEnd2 Λ M => (grpEqReal x y).imp fun _ => isLUBAux
  choose m hm using fun x y:monEnd2 Λ M => (tendstoGtCofin11 x y).imp fun _ => isGLBAux
  let:Lattice (monEnd2 Λ M) :=
    { (inferInstance:PartialOrder (monEnd2 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let:BoundedOrder (monEnd2 Λ M) :=
    { top := ⟨_, sGt ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, sGt ⊥⟩, bot_le := fun _ _ => bot_le }
  let:RLat (monEnd2 Λ M) :=
    ⟨monEnd2.rkLeMinpoly, fun x y => add152 (hj x y) (hm x y), strictEnd, fun a h _ => tendstoBd5 a h, fun a h _ => tendstoBd13 a h⟩
  exact exIsLUB2 S
end CofiniteLat
end BinFm
end APF
end
end

/- P.M82466 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd2
/-- 选取b使IsLUB S b -/
theorem exIsLUB3 (S:Set (monEnd2 Λ M)): ∃ b, IsLUB S b := CofiniteLat.exIsLUB S
/-- 为monEnd2 Λ M给出SupSet -/
instance:SupSet (monEnd2 Λ M) := ⟨fun S => (exIsLUB3 S).choose⟩
/-- 赋予monEnd2 Λ M完备格 -/
instance:CompleteLattice (monEnd2 Λ M) := completeLatticeOfSup _ fun S => (exIsLUB3 S).choose_spec
/-- rkLeMinpoly保持加法 -/
theorem add152 (x y:monEnd2 Λ M):rkLeMinpoly (x ⊔ y)+rkLeMinpoly (x ⊓ y) = rkLeMinpoly x+rkLeMinpoly y :=
  CofiniteLat.add152 isLUB_pair isGLB_pair
omit [Infinite K] in
/-- rkLeMinpoly严格单调 -/
theorem strictEnd:StrictMono (rkLeMinpoly:monEnd2 Λ M → ℝ) := CofiniteLat.strictEnd
omit [Infinite K] in
/-- 选取b控制a n -/
theorem tendstoBd5 (a:ℕ → monEnd2 Λ M) (h:Monotone a) (_hb:BddAbove (Set.range fun n => rkLeMinpoly (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rkLeMinpoly (a n)) atTop (𝓝 (rkLeMinpoly b)) := CofiniteLat.tendstoBd5 a h
omit [Infinite K] in
/-- 选取b控制b -/
theorem tendstoBd13 (a:ℕ → monEnd2 Λ M) (h:Antitone a) (_hb:BddBelow (Set.range fun n => rkLeMinpoly (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rkLeMinpoly (a n)) atTop (𝓝 (rkLeMinpoly b)) := CofiniteLat.tendstoBd13 a h
/-- 子模系中monEnd2为底元 -/
private theorem sMonEqBot2 (s:OnePoint K):(⊥ : monEnd2 Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le:(⊥ : monEnd2 Λ M) ≤ ⟨_, CofiniteLat.sGt ⊥⟩) s)
/-- 改写证rkLeMinpoly为零 -/
theorem subEqZero10:rkLeMinpoly (⊥ : monEnd2 Λ M) = 0 := by rw [rkLeMinpoly, sMonEqBot2, FMS.rank_bot]
/-- 为monEnd2 Λ M给出CRL -/
instance:CRL (monEnd2 Λ M) where
  val := rkLeMinpoly
  val_sup_add_val_inf := add152
  strict := strictEnd
  up := tendstoBd5
  down := tendstoBd13
  val_bot := subEqZero10
/-- x.1 s换成x不改变val -/
theorem evalEqEval2 (s:OnePoint K) (x:monEnd2 Λ M):val (x.1 s) = val x := CofiniteLat.evalEqEval2 x s
/-- 子模系中monEnd2为顶元 -/
theorem sMonEqTop (s:OnePoint K):(⊤ : monEnd2 Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := monEnd2 Λ M) (a := ⟨_, CofiniteLat.sGt ⊤⟩) s)
/-- 子模系中monEnd2为底元 -/
theorem sMonEqBot (s:OnePoint K):(⊥ : monEnd2 Λ M).1 s = ⊥ := sMonEqBot2 s
/-- 推出totalRank (monEnd2 Λ M)=M.mass -/
theorem matEqRange:totalRank (monEnd2 Λ M) = M.mass := congrArg FMS.rank (sMonEqTop OnePoint.infty)
/-- 组合monEnd2数据得到ev -/
def ev (s:OnePoint K):monEnd2 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
/-- 验证tendstoGt2 -/
theorem tendstoGt2 (x y:monEnd2 Λ M):Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  CofiniteLat.tendstoGtCofin5 (CofiniteLat.tendstoGtCofin8 isGLB_pair)
/-- 用量化式刻画RLat.rkDist -/
theorem iffMonotone (x y:monEnd2 Λ M) (ε:ℝ):RLat.rkDist x y ≤ ε ↔ ∀ s, RLat.rkDist (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (RLat.subBd4 (ev s).monotone (evalEqEval2 s) x y).trans h, fun h => ?_⟩
  simp only [RLat.add27, evalEqEval2] at h ⊢
  exact le_of_tendsto' (((tendstoGt2 x y).const_mul 2).const_sub (val x+val y)) h
/-- 推出val (gen Λ f 𝔟 h)=𝔟.rank -/
theorem gen7 (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg):val (gen Λ f 𝔟 h) = 𝔟.rank := CofiniteLat.cofinEq 𝔟 f _
/-- 将gen化为交 -/
theorem gen2 (f:ℕ) {𝔟 lim3:SatF M} (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    gen Λ f (𝔟.degLeN lim3) (h.degLeN h') = gen Λ f 𝔟 h ⊓ gen Λ f lim3 h' :=
  IsGLB.unique (CofiniteLat.isGLBAux (x := gen Λ f 𝔟 h) (y := gen Λ f lim3 h') (CofiniteLat.tendstoGtCofin h h' f)) isGLB_pair
/-- 将gen化为并 -/
theorem gen8 (f:ℕ) {𝔟 lim3:SatF M} (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    gen Λ f (𝔟.algIndepAlg lim3) (h.algIndepAlg h') = gen Λ f 𝔟 h ⊔ gen Λ f lim3 h' :=
  IsLUB.unique (CofiniteLat.isLUBAux (x := gen Λ f 𝔟 h) (y := gen Λ f lim3 h') (CofiniteLat.tendstoGtCofin3 h h' f)) isLUB_pair
omit [Infinite K] in
/-- 用外延性核对gen的等式 -/
theorem sfEqMap (f:ℕ) {𝔟:SatF M} (h:𝔟.HasDeg) :
    gen Λ (f+1) (𝔟.pull Λ) ((𝔟.pull2 Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (CofiniteLat.pull14 𝔟 f)
omit [Infinite K] in
/-- 验证子模系的SMonOnePt -/
theorem sGt (S:M.Sub Unit):SMonOnePt Λ fun _ => S := CofiniteLat.sGt S
/-- 组合monEnd2数据得到coeffEqSupp -/
def coeffEqSupp (Λ:Frobenius K) (S:M.Sub Unit):monEnd2 Λ M := ⟨_, sGt S⟩
/-- 证明coeffEqSupp保持交 -/
theorem isGLBUniqueEq (S T:M.Sub Unit):coeffEqSupp Λ (S ⊓ T) = coeffEqSupp Λ S ⊓ coeffEqSupp Λ T :=
  (CofiniteLat.isGLBAux (by simp [coeffEqSupp, RLat.valEqZero30])).unique isGLB_pair
/-- 证明coeffEqSupp保持并 -/
theorem isLUBUniqueEq (S T:M.Sub Unit):coeffEqSupp Λ (S ⊔ T) = coeffEqSupp Λ S ⊔ coeffEqSupp Λ T :=
  (CofiniteLat.isLUBAux (by simp [coeffEqSupp, RLat.valEqZero30])).unique isLUB_pair
/-- 用外延性证coeffEqSupp为顶元 -/
theorem subEqTop4:coeffEqSupp Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (sMonEqTop s).symm
/-- 用外延性证coeffEqSupp为底元 -/
theorem subEqBot7:coeffEqSupp Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (sMonEqBot s).symm
/-- 由toFun构造bddHomSub -/
def bddHomSub (Λ:Frobenius K) (M:FMS.{0} K):BoundedLatticeHom (M.Sub Unit) (monEnd2 Λ M) where
  toFun := coeffEqSupp Λ
  map_sup' := isLUBUniqueEq
  map_inf' := isGLBUniqueEq
  map_top' := subEqTop4
  map_bot' := subEqBot7
/-- 子模系中有x≤y -/
theorem xLeY3 {x y:monEnd2 Λ M} (h:Tendsto (fun s => RLat.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := CofiniteLat.xLeY3 h fun _ => le_rfl
/-- 选取c满足Tendsto -/
theorem ncardEqMap {g:OnePoint K → M.Sub Unit}
    (h: ∀ ε > 0, ∃ c:monEnd2 Λ M, ∀ᶠ s in cofinite, RLat.rkDist (c.1 s) (g s) ≤ ε) :
    ∃ c:monEnd2 Λ M, Tendsto (fun s => RLat.rkDist (c.1 s) (g s)) cofinite (𝓝 0) := CofiniteLat.ncardEqMap h
/-- 选取f控制RLat.rkDist -/
theorem genBd4 (x y:monEnd2 Λ M) {ε:ℝ} (hε:0 < ε): ∃ f 𝔞 𝔟 ha hb,
    RLat.rkDist x (gen Λ f 𝔞 ha) ≤ ε ∧ RLat.rkDist y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := CofiniteLat.exHaLeMaxLeft x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (iffMonotone ..).2 ha.2, (iffMonotone ..).2 hb.2⟩
end monEnd2
end BinFm
end APF
end
end

/- P.M47344 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 用幂律得Λ.Q (f+1)=Λ.q*Λ.Q f -/
theorem addEqMul6 (Λ:Frobenius K) (f:ℕ):Λ.Q (f+1) = Λ.q*Λ.Q f := by
  simp [Frobenius.Q, pow_succ']
/-- 用Λ.Q f控制0:ℝ -/
theorem starPosLt (Λ:Frobenius K) (f:ℕ):(0:ℝ) < Λ.Q f := Λ.starPos f
/-- 改写证行列式非零 -/
theorem matNeZero4 (s:OnePoint K):(toZeroMat s).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
/-- 核对商与𝔟.degree/Λ.Q f相等 -/
theorem pull6 (𝔟:SatF M) (f:ℕ):(𝔟.pull Λ).degree/Λ.Q (f+1) = 𝔟.degree/Λ.Q f := by
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull2 Λ).2.2, addEqMul6, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]
/-- 由sMonMonomial推得pull7 -/
theorem pull7 (𝔟:SatF M) (f:ℕ) (s:OnePoint K) (z:M.F) :
    (𝔟.pull Λ).sMonMonomial Λ (f+1) s z = 𝔟.sMonMonomial Λ f s z := by
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [SatF.sMonMonomial, SatF.sMonMonomial, addEqMul6, mul_smul, SatF.pullEqMul, Frobenius.add84, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]
variable [Infinite K]
omit [Infinite K] in
/-- 选取𝔠满足𝔠.degree -/
theorem exliftA {f g:ℕ} {𝔟:SatF M} (h:𝔟.HasDeg) (hfg:f ≤ g): ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degree/Λ.Q g = 𝔟.degree/Λ.Q f ∧ ∀ s z, 𝔠.sMonMonomial Λ g s z = 𝔟.sMonMonomial Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (sfEqMap _ hc).trans e, (pull6 𝔠 _).trans deg,
      fun s z => (pull7 𝔠 _ s z).trans (con s z)⟩
/-- 用rkDist刻画SuccH -/
theorem genIff {x:monEnd2 Λ M} {f:ℕ} {𝔟:SatF M} (h:𝔟.HasDeg) {ε:ℝ} :
    SuccH Λ x.1 f 𝔟 ε ↔ rkDist x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (iffMonotone x (gen Λ f 𝔟 h) ε).symm
omit [Infinite K] in
/-- 把coeffEqSupp化为gen -/
theorem genE6 (S:M.Sub Unit):coeffEqSupp Λ S = gen Λ 0 (SatF.const S) (SatF.constEqZero S).1 :=
  monEnd2.ext fun _ => (SatF.constEqS S _).symm
/-- 取子模系中的下确界 -/
def eNNRealOfReal_3 (x:monEnd2 Λ M) (ε:ℝ):ℝ≥0∞ :=
  ⨅ (f:ℕ) (𝔟:SatF M) (_:SuccH Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree/Λ.Q f)
omit [Infinite K] in
/-- 把rHEqSupp x化为上确界 -/
theorem adjEqPow (x:monEnd2 Λ M):rHEqSupp x = ⨆ ε ∈ Set.Ioi (0:ℝ), eNNRealOfReal_3 x ε := rfl
/-- 用实数嵌入控制eNNRealOfReal_3 -/
theorem eNNRealBd31 {x:monEnd2 Λ M} {f:ℕ} {𝔟:SatF M} {h:𝔟.HasDeg} {ε:ℝ} (opTgt:rkDist x (gen Λ f 𝔟 h) ≤ ε) :
    eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree/Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((genIff h).2 opTgt) le_rfl))
/-- 用实数嵌入控制rHEqSupp -/
theorem genLeReal (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg):rHEqSupp (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree/Λ.Q f) :=
  iSup₂_le fun _ hε => eNNRealBd31 (h := h) ((valEqZero30 _).trans_le hε.le)
/-- 化简证最终满足和条件 -/
theorem genEqEval (x:monEnd2 Λ M) (hx:rHEqSupp x ≠ ∞) {ε:ℝ} (hε:0 < ε): ∀ᶠ g in atTop,
    ∃ 𝔠 hc, rkDist x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degree/Λ.Q g ≤ (rHEqSupp x).toReal+ε := by
  have lt:eNNRealOfReal_3 x ε < ENNReal.ofReal ((rHEqSupp x).toReal+ε) :=
    calc eNNRealOfReal_3 x ε ≤ rHEqSupp x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (rHEqSupp x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [eNNRealOfReal_3, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, opTgt, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, totalDegreeLeMul, -⟩ := exliftA (Λ := Λ) opTgt.1 hg
  exact ⟨𝔠, hc, e ▸ (genIff opTgt.1).1 opTgt,
    totalDegreeLeMul ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩
/-- 推出rHEqSupp x≤ENNReal.ofReal c -/
theorem eNNRealBd23 {x:monEnd2 Λ M} {c:ℝ}
    (h: ∀ ε > 0, ∃ f 𝔟 hb, rkDist x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree/Λ.Q f ≤ c+ε):rHEqSupp x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, opTgt, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc eNNRealOfReal_3 x ε ≤ ENNReal.ofReal (𝔟.degree/Λ.Q f) := eNNRealBd31 (opTgt.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c+δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
/-- 线性组合得rHEqSupp y≤c -/
theorem cBd2 (x:ℕ → monEnd2 Λ M) (y:monEnd2 Λ M) (c:ℝ≥0∞) (h:Tendsto (fun i => rkDist (x i) y) atTop (𝓝 0))
    (hc: ∀ i, rHEqSupp (x i) ≤ c):rHEqSupp y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (eNNRealBd23 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, opTgt, deg⟩ := (genEqEval (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [relBd4 y (x i) (gen Λ f 𝔟 hb), supInfCommEq y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]
/-- 用实数嵌入控制和 -/
theorem eNNRealBd25 {u v:monEnd2 Λ M} {r c:ℝ} (hr:0 ≤ r)
    (h: ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, rkDist u (gen Λ f 𝔞 ha) ≤ ε ∧ rkDist v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degree/Λ.Q f+𝔟.degree/Λ.Q f+r ≤ c+ε):rHEqSupp u+rHEqSupp v+ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [adjEqPow, adjEqPow, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, fldNorm, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have hValBd := div_nonneg 𝔞.valNonneg33 (starPosLt Λ f).le
  have hConstBd := div_nonneg 𝔟.valNonneg33 (starPosLt Λ f).le
  calc eNNRealOfReal_3 v ε'+(eNNRealOfReal_3 u ε+ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.degree/Λ.Q f)+(ENNReal.ofReal (𝔞.degree/Λ.Q f)+ENNReal.ofReal r) :=
        (add_le_add) (eNNRealBd31 (fldNorm.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (eNNRealBd31 (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.degree/Λ.Q f+(𝔞.degree/Λ.Q f+r)) := by
        rw [ENNReal.ofReal_add hConstBd (add_nonneg hValBd hr), ENNReal.ofReal_add hValBd hr]
    _ ≤ ENNReal.ofReal (c+δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
/-- 线性组合证2*η同时作上界 -/
theorem genBd7 {x y:monEnd2 Λ M} {f:ℕ} {𝔞 𝔟:SatF M} {ha:𝔞.HasDeg} {hb:𝔟.HasDeg} {η:ℝ}
    (casesZero:rkDist x (gen Λ f 𝔞 ha) ≤ η) (ny:rkDist y (gen Λ f 𝔟 hb) ≤ η) :
    rkDist (x ⊔ y) (gen Λ f _ (ha.algIndepAlg hb)) ≤ 2*η ∧ rkDist (x ⊓ y) (gen Λ f _ (ha.degLeN hb)) ≤ 2*η := by
  have := addBd35 x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen8, ← gen2] at this
  constructor <;> linarith [valNonneg8 (x ⊔ y) (gen Λ f _ (ha.algIndepAlg hb)), valNonneg8 (x ⊓ y) (gen Λ f _ (ha.degLeN hb))]
omit [Infinite K] in
/-- 将ofReal值化为a+b -/
private theorem eNNRealEqAdd {a b:ℝ≥0∞} (ha:a ≠ ∞) (hb:b ≠ ∞) :
    ENNReal.ofReal (a.toReal+b.toReal) = a+b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
/-- 线性组合估计和的上界 -/
theorem addBd63 (x y:monEnd2 Λ M):rHEqSupp (x ⊔ y)+rHEqSupp (x ⊓ y) ≤ rHEqSupp x+rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x+rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← eNNRealEqAdd hx hy, ← add_zero (rHEqSupp (x ⊔ y)+_), ← ENNReal.ofReal_zero]
  refine eNNRealBd25 le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ :=
    ((genEqEval x hx (half_pos hε)).and (genEqEval y hy (half_pos hε))).exists
  obtain ⟨matrixCons, sr24⟩ := genBd7 casesZero ny
  have drop := div_le_div_of_nonneg_right (SatF.drop ha hb ∅) (starPosLt Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩
end BiSupIoi
end BinFm
end APF
end
end

/- P.M24748 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2 RMA
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 选取函数c控制c x-c y -/
theorem subBd37 {X I:Type*} [Nonempty I] {ρ:X → X → ℝ} (self: ∀ x, ρ x x = 0)
    (triA: ∀ x y w, ρ x w ≤ ρ x y+ρ y w) {g:I → X} {v:I → ℝ} (hvAux: ∀ i j, v i-v j ≤ ρ (g i) (g j)) :
    ∃ c:X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x-c y ≤ ρ x y := by
  have bdd: ∀ x, BddBelow (Set.range fun i => v i+ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j-ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [hvAux j i, triA (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i+ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [hvAux j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, triA x y (g i)]
/-- 用和控制√(rkDist x w) -/
theorem addBd372 {L:Type*} [Lattice L] [RLat L] (x y w:L): √(rkDist x w) ≤ √(rkDist x y) + √(rkDist y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (relBd4 x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (valNonneg8 x y), Real.sq_sqrt (valNonneg8 y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (rkDist x y))) (Real.sqrt_nonneg (rkDist y w))]
variable [Infinite K]
/-- 用积控制差 -/
theorem subLeGen {f g:ℕ} {𝔞 𝔟:SatF M} (ha:𝔞.HasDeg) (hb:𝔟.HasDeg) (s:OnePoint K) (z:M.F) :
    𝔞.sMonMonomial Λ f s z-𝔟.sMonMonomial Λ g s z ≤ radius z * √(rkDist (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨hHaSingle, ha', singleIdentity, -, caA⟩ := exliftA (Λ := Λ) ha (le_max_left f g)
  obtain ⟨lim3, hb', evalIdentity, -, cbA⟩ := exliftA (Λ := Λ) hb (le_max_right f g)
  rw [← singleIdentity, ← evalIdentity, ← caA, ← cbA, add27, ← gen2, gen7, gen7, gen7, SatF.sMonMonomial, SatF.sMonMonomial, ← sub_div,
    div_le_iff₀' (starPosLt Λ _), ← mul_assoc, ← val3]
  exact SatF.subLeMat (matNeZero4 _) _ _ ha' hb' _
/-- 定义Gen4 -/
def Gen4 (s:OnePoint K) (z:M.F) (c:monEnd2 Λ M → ℝ):Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.sMonMonomial Λ f s z) ∧ ∀ x y, c x-c y ≤ radius z * √(rkDist x y)
/-- 选取c使Gen4 s z c -/
theorem exSMonGen (s:OnePoint K) (z:M.F): ∃ c:monEnd2 Λ M → ℝ, Gen4 s z c := by
  have:Nonempty (ℕ × {𝔟:SatF M // 𝔟.HasDeg}) := ⟨0, _, (SatF.constEqZero ⊥).1⟩
  obtain ⟨c, ext, evalBd⟩ := subBd37 (ρ := fun x y:monEnd2 Λ M => radius z * √(rkDist x y))
    (fun x => by rw [valEqZero30, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (addBd372 x y w) (valNN z)).trans_eq (mul_add ..))
    (g := fun i:ℕ × {𝔟:SatF M // 𝔟.HasDeg} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.sMonMonomial Λ i.1 s z)
    fun i j => subLeGen i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), evalBd⟩
/-- 由const_mul推得tendstoGtTop79 -/
theorem tendstoGtTop79 {L:Type*} [Lattice L] [RLat L] {c:L → ℝ} {C:ℝ}
    (evalBd: ∀ x y, c x-c y ≤ C * √(rkDist x y)) {u:ℕ → L} {x:L} (h:Tendsto (fun n => rkDist x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨supInfCommEq x (u n) ▸ evalBd _ _, evalBd _ _⟩
/-- 验证tendstoGtTop8 -/
theorem tendstoGtTop8 {L:Type*} [Lattice L] [RLat L] {u:ℕ → L} {x:L}
    (h:Tendsto (fun n => rkDist x (u n)) atTop (𝓝 0)):Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (subBd _ _).trans_eq (supInfCommEq _ x)) h)
/-- 选取函数f控制𝔟 n -/
theorem tendstoBd24 {x y:monEnd2 Λ M} (h:y ≤ x): ∃ (f:ℕ → ℕ) (𝔞 𝔟:ℕ → SatF M) (ha: ∀ n, (𝔞 n).HasDeg)
    (hb: ∀ n, (𝔟 n).HasDeg), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => rkDist x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => rkDist y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb casesZero ny using fun n:ℕ => genBd4 x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).degLeN (𝔟 n), ha, fun n => (ha n).degLeN (hb n), fun n => SatF.iffIffConst.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => valNonneg8 _ _) casesZero lim,
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (genBd7 (casesZero n) (ny n)).2
/-- 选取函数f满足Tendsto -/
theorem evalEqGerm (x:monEnd2 Λ M): ∃ (f:ℕ → ℕ) (𝔞:ℕ → SatF M) (ha: ∀ n, (𝔞 n).HasDeg),
    Tendsto (fun n => rkDist x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := tendstoBd24 (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩
section Level
omit [Infinite K]
variable (𝔟:SatF M) (f:ℕ) (s:OnePoint K)
/-- 核对sMonMonomial与intSubr相等 -/
theorem mat801 (z:M.F):𝔟.sMonMonomial Λ 0 s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial, Frobenius.Q]
/-- 改写得𝔟.sMonMonomial Λ f s 0=0 -/
theorem valEqZero560:𝔟.sMonMonomial Λ f s 0 = 0 := by
  rw [SatF.sMonMonomial, RMA.valEqZero10, SatF.isConstructibleIdeal (matNeZero4 _), zero_div]
/-- 核对sMonMonomial与和相等 -/
theorem natAbsEqAdd4 (z:M.F) (a:ℝ):𝔟.sMonMonomial Λ f s (z.shift a) = 𝔟.sMonMonomial Λ f s z+a*𝔟.rank := by
  have hQ := (starPosLt Λ f).ne'
  have e:Λ.Q f • z.shift a = (Λ.Q f • z).shift (Λ.Q f*a) := L2F.ext (funext fun b => by
    rw [L2F.natAbsEqStep, L2F.stepBd (Λ.starPos f).ne', L2F.stepBd (Λ.starPos f).ne', L2F.natAbsEqStep, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [SatF.sMonMonomial, SatF.sMonMonomial, e, SatF.natAbsEqAdd2 (matNeZero4 _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]
/-- 化简估计差的上界 -/
theorem subBd38 {lim3:SatF M} (h:lim3 ≤ 𝔟) {z z':M.F} (hz: ∀ a, z.step a ≤ z'.step a) :
    𝔟.sMonMonomial Λ f s z-lim3.sMonMonomial Λ f s z ≤ 𝔟.sMonMonomial Λ f s z'-lim3.sMonMonomial Λ f s z' := by
  simp only [SatF.sMonMonomial, ← sub_div]
  refine div_le_div_of_nonneg_right (SatF.subBd11 (matNeZero4 _) _ _ h fun a => ?_) (starPosLt Λ f).le
  rw [L2F.stepBd (Λ.starPos f).ne', L2F.stepBd (Λ.starPos f).ne']
  exact hz _
end Level
namespace Gen4
variable {s:OnePoint K} {z z':M.F} {c c':monEnd2 Λ M → ℝ}
/-- 化简证明tendstoGtTop5 -/
theorem tendstoGtTop5 (h:Gen4 s z c) {x:monEnd2 Λ M} {f:ℕ → ℕ} {𝔞:ℕ → SatF M} {ha: ∀ n, (𝔞 n).HasDeg}
    (lim:Tendsto (fun n => rkDist x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).sMonMonomial Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendstoGtTop79 h.2 lim
/-- 改写求c的值 -/
theorem coeffEqSupp (h:Gen4 s z c) (S:M.Sub Unit):c (coeffEqSupp Λ S) = cPair (L2F.ofLatEl S) z := by
  rw [genE6, h.1, mat801, SatF.constEqMat2 (matNeZero4 _)]
/-- 化简得c x=0 -/
theorem aevalIff (h:Gen4 s 0 c) (x:monEnd2 Λ M):c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  exact tendsto_nhds_unique (by simpa only [valEqZero560] using h.tendstoGtTop5 lim) tendsto_const_nhds
/-- 化简得c' x=c x+a*val x -/
theorem natAbsA {a:ℝ} (h:Gen4 s z c) (h':Gen4 s (z.shift a) c') (x:monEnd2 Λ M) :
    c' x = c x+a*val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  refine tendsto_nhds_unique (h'.tendstoGtTop5 lim) ?_
  simpa only [natAbsEqAdd4, gen7] using (h.tendstoGtTop5 lim).add ((tendstoGtTop8 lim).const_mul a)
/-- 推出c x-c y≤c' x-c' y -/
theorem monotoneGtAdd (h:Gen4 s z c) (h':Gen4 s z' c') {x y:monEnd2 Λ M} (hxy:y ≤ x)
    (hz: ∀ a, z.step a ≤ z'.step a):c x-c y ≤ c' x-c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := tendstoBd24 hxy
  exact le_of_tendsto_of_tendsto' ((h.tendstoGtTop5 lx).sub (h.tendstoGtTop5 ly)) ((h'.tendstoGtTop5 lx).sub (h'.tendstoGtTop5 ly))
    fun n => subBd38 _ _ _ (le n) hz
end Gen4
end BiSupIoi
end BinFm
end APF
end
end

/- P.M84529 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd2
/-- 选取函数c控制c x-c y -/
theorem genLeMul (s:OnePoint K) (z:M.F): ∃ c:monEnd2 Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.sMonMonomial Λ f s z) ∧ ∀ x y, c x-c y ≤ radius z * √(RLat.rkDist x y) := BiSupIoi.exSMonGen s z
/-- 取值为(genLeMul s z).choose -/
def intSubr (s:OnePoint K) (z:M.F):monEnd2 Λ M → ℝ := (genLeMul s z).choose
/-- 核对intSubr与sMonMonomial相等 -/
theorem gen4 (s:OnePoint K) (z:M.F) (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg) :
    intSubr s z (gen Λ f 𝔟 h) = 𝔟.sMonMonomial Λ f s z := (genLeMul s z).choose_spec.1 f 𝔟 h
/-- 用积控制差 -/
theorem subLeMat (s:OnePoint K) (z:M.F) (x y:monEnd2 Λ M) :
    intSubr s z x-intSubr s z y ≤ radius z * √(RLat.rkDist x y) := (genLeMul s z).choose_spec.2 x y
/-- 验证子模系的BiSupIoi.Gen4 -/
private theorem genH6 (s:OnePoint K) (z:M.F):BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
/-- 用实数嵌入控制rHEqSupp -/
theorem genLeReal (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg):rHEqSupp (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree/Λ.Q f) :=
  BiSupIoi.genLeReal f 𝔟 h
/-- 化简证rHEqSupp为零 -/
theorem valEqZero43 (S:M.Sub Unit):rHEqSupp (coeffEqSupp Λ S) = 0 := by
  simpa [BiSupIoi.genE6, (SatF.constEqZero S).2] using genLeReal (Λ := Λ) 0 _ (SatF.constEqZero S).1
/-- 子模系中有rHEqSupp y≤c -/
theorem cBd2 (x:ℕ → monEnd2 Λ M) (y:monEnd2 Λ M) (c:ℝ≥0∞) (h:Tendsto (fun i => RLat.rkDist (x i) y) atTop (𝓝 0))
    (hc: ∀ i, rHEqSupp (x i) ≤ c):rHEqSupp y ≤ c := BiSupIoi.cBd2 x y c h hc
/-- 选取f控制商 -/
theorem genEqEval (x:monEnd2 Λ M) (h:rHEqSupp x ≠ ∞) {ε:ℝ} (hε:0 < ε) (f₀:ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, SuccH Λ x.1 f 𝔟 ε ∧ 𝔟.degree/Λ.Q f ≤ (rHEqSupp x).toReal+ε := by
  obtain ⟨f, hf, 𝔟, hb, opTgt, deg⟩ := ((eventually_ge_atTop f₀).and (BiSupIoi.genEqEval x h hε)).exists
  exact ⟨f, hf, 𝔟, (BiSupIoi.genIff hb).2 opTgt, deg⟩
/-- 子模系中和的上界 -/
theorem addBd63 (x y:monEnd2 Λ M):rHEqSupp (x ⊔ y)+rHEqSupp (x ⊓ y) ≤ rHEqSupp x+rHEqSupp y := BiSupIoi.addBd63 x y
/-- 把intSubr化为cPair -/
theorem mat50 (s:OnePoint K) (z:M.F) (S:M.Sub Unit):intSubr s z (coeffEqSupp Λ S) = cPair (L2F.ofLatEl S) z := (genH6 s z).coeffEqSupp S
/-- 子模系中intSubr为零 -/
theorem isConstructibleIdeal (s:OnePoint K) (x:monEnd2 Λ M):intSubr s (0:M.F) x = 0 := (genH6 s 0).aevalIff x
/-- 将intSubr化为和 -/
theorem natAbsEqAdd2 (s:OnePoint K) (z:M.F) (a:ℝ) (x:monEnd2 Λ M) :
    intSubr s (z.shift a) x = intSubr s z x+a*val x := (genH6 s z).natAbsA (genH6 s _) x
/-- 子模系中差的上界 -/
theorem subBd11 (s:OnePoint K) {x y:monEnd2 Λ M} (h:y ≤ x) {z z':M.F} (hz: ∀ a, z.step a ≤ z'.step a) :
    intSubr s z x-intSubr s z y ≤ intSubr s z' x-intSubr s z' y := (genH6 s z).monotoneGtAdd (genH6 s z') h hz
end monEnd2
end BinFm
end APF
end
end

/- P.M75643 -/
section
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace MulInfNeCofinite
open RLat
variable {K:Type} [Field K] {Λ:Frobenius K} {M N:FMS.{0} K}
section Hom
variable (φ:M.toSMS.Hom N.toSMS) (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
include hφ
/-- 核对𝔟.hom与φ.app相等 -/
theorem app18 (𝔟:SatF M) (f:ℕ) (s:OnePoint K):(𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.app5 φ hφ _
/-- 由单调性传递SuccH条件 -/
theorem appApp {x:OnePoint K → M.Sub Unit} {f:ℕ} {𝔟:SatF M} {ε:ℝ} (h:SuccH Λ x f 𝔟 ε) :
    SuccH Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.iffSupCongr φ hφ).2.1.2 h.1, fun s => by
    rw [app18 φ hφ]
    exact (subBd4 (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩
/-- 由sMonMonomial推得coneE19 -/
theorem coneE19 (𝔟:SatF M) (f:ℕ) (s:OnePoint K) (z:M.F) :
    (𝔟.hom φ).sMonMonomial Λ f s (FMS.mapF φ hφ z) = 𝔟.sMonMonomial Λ f s z := by
  rw [SatF.sMonMonomial, ← FMS.cone2, SatF.monotoneZeroLeOneEq (by simp [matEqOne2]), SatF.sMonMonomial]
end Hom
section monotone97
variable [DecidableEq K]
/-- 证明map与数乘相容 -/
theorem oneEqMat3 (ψ:K →+* K) (γ:GL (Fin 2) K) (s:OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h:γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e: ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0*ψ a+Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0*a+γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h:γ 1 0*a+γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl
/-- 用映射定义residualPow -/
def residualPow (Λ:Frobenius K) (f:ℕ) (γ:GL (Fin 2) K):GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm:K →+* K)^f) γ
/-- 证明down与数乘相容 -/
theorem residualPow3 (f:ℕ) (γ:GL (Fin 2) K) (s:OnePoint K) :
    Λ.down f (γ • s) = residualPow Λ f γ • Λ.down f s := by
  simpa only [Frobenius.down, residualPow, RingHom.coe_pow, RingHom.coe_coe] using oneEqMat3 ((Λ.φ.symm:K →+* K)^f) γ s
/-- 核对𝔟.algMap7与𝔟.at相等 -/
theorem algMap88 (γ:GL (Fin 2) K) (𝔟:SatF M) (f:ℕ) (s:OnePoint K) :
    (𝔟.algMap7 (residualPow Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := depIdEq (residualPow Λ f γ) (Λ.down f s)
  rw [SatF.at, SatF.at, SatF.algEqAdd, e, SatF.matMatIdEq _ _ hc, residualPow3]
/-- 构造SuccH所需见证 -/
theorem algMapGt4 (γ:GL (Fin 2) K) {x:OnePoint K → M.Sub Unit} {f:ℕ} {𝔟:SatF M} {ε:ℝ}
    (h:SuccH Λ x f 𝔟 ε):SuccH Λ (fun s => x (γ • s)) f (𝔟.algMap7 (residualPow Λ f γ)) ε :=
  ⟨(𝔟.algMap32 _).2.1.2 h.1, fun s => (algMap88 γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩
omit [DecidableEq K] in
/-- 选取a实现r等式 -/
theorem rId8 {r:Fin 2 → K} {s:OnePoint K} (h:r 0*(homCoords s).1+r 1*(homCoords s).2 = 0) :
    ∃ a:K, r = a • toZeroMat s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [homCoords, toZeroMat] using h, by simp [toZeroMat]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [toZeroMat], ?_⟩)⟩
    simpa [homCoords, toZeroMat] using eq_neg_of_add_eq_zero_right h
/-- 将intSubr写作𝔟.intSubr值 -/
theorem algMapE152 (γ:GL (Fin 2) K) (𝔟:SatF M) (s:OnePoint K) (z:M.F) :
    (𝔟.algMap7 γ).intSubr (toZeroMat s) z = 𝔟.intSubr (toZeroMat (γ • s)) z := by
  have det: ∀ v:OnePoint K, (toZeroMat v).det ≠ 0 := fun v => by simp [matEqOne2]
  obtain ⟨c, -, e⟩ := depIdEq γ s
  obtain ⟨a, ha⟩ := rId8 (r := (toZeroMat (γ • s)*(γ:Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination toZeroMat (γ • s) 0 0*h₀+toZeroMat (γ • s) 0 1*h₁ +
      c*(matIff5 (γ • s) (γ • s)).2 rfl
  rw [← SatF.algMap34 (g := toZeroMat (γ • s)) 𝔟 γ,
    SatF.addHgEq (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]
/-- 由sMonMonomial推得algMap91 -/
theorem algMap91 (γ:GL (Fin 2) K) (𝔟:SatF M) (f:ℕ) (s:OnePoint K) (z:M.F) :
    (𝔟.algMap7 (residualPow Λ f γ)).sMonMonomial Λ f s z = 𝔟.sMonMonomial Λ f (γ • s) z := by
  rw [SatF.sMonMonomial, SatF.sMonMonomial, algMapE152, residualPow3]
end monotone97
/-- 核对𝔟.pull与𝔟.at相等 -/
theorem pull12 (𝔟:SatF M) (f:ℕ) (s:OnePoint K):(𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [SatF.at, SatF.at, SatF.pull3 _ _ _ (valNeZero4 _), ← Frobenius.suppMonomialEq2, Frobenius.inftyCommuteEq]
/-- 分情形核对𝔟.at的等式 -/
theorem add377 (𝔟:SatF M) (f:ℕ) (s:OnePoint K):𝔟.at Λ (f+1) s = 𝔟.at Λ f (Λ.down 1 s) := by
  cases s <;> rfl
/-- 构造SuccH所需见证 -/
theorem matLow {x:OnePoint K → M.Sub Unit} {f:ℕ} {𝔟:SatF M} {ε:ℝ} (h:SuccH Λ x f 𝔟 ε) :
    SuccH Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull2 Λ).2.1.2 h.1, fun s => (pull12 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩
/-- 构造SuccH所需见证 -/
theorem unfoldInl2 {x:OnePoint K → M.Sub Unit} {f:ℕ} {𝔟:SatF M} {ε:ℝ} (h:SuccH Λ x f 𝔟 ε) :
    SuccH Λ (fun s => x (Λ.down 1 s)) (f+1) 𝔟 ε :=
  ⟨h.1, fun s => (add377 𝔟 f s).symm ▸ h.2 (Λ.down 1 s)⟩
/-- 把sMonMonomial化为积 -/
theorem pull7 (𝔟:SatF M) (f:ℕ) (s:OnePoint K) (z:M.F) :
    (𝔟.pull Λ).sMonMonomial Λ f s ((Λ.q:ℝ≥0) • z) = Λ.q*𝔟.sMonMonomial Λ f (Λ.up 1 s) z := by
  rw [SatF.sMonMonomial, SatF.sMonMonomial, ← mul_smul, mul_comm (Λ.Q f), mul_smul, SatF.pullEqMul, Frobenius.inftyCommuteEq, mul_div_assoc]
/-- 化简得Λ.q*(D/Λ.Q (f+1))=D/Λ.Q f -/
theorem add221 (D:ℝ) (f:ℕ):Λ.q*(D/Λ.Q (f+1)) = D/Λ.Q f := by
  have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [Frobenius.Q, pow_succ]
  push_cast
  field_simp
/-- 化简得a*y.rHEqSupp≤b*x.rHEqSupp -/
theorem mulBd72 {x:monEnd2 Λ M} {y:monEnd2 Λ N} {a b:ℕ} (ha:a ≠ 0) (hb:b ≠ 0)
    (h: ∀ ε f 𝔟, SuccH Λ x.1 f 𝔟 ε → ∃ g 𝔠, SuccH Λ y.1 g 𝔠 ε ∧ a*(𝔠.degree/Λ.Q g) ≤ b*(𝔟.degree/Λ.Q f)) :
    a*y.rHEqSupp ≤ b*x.rHEqSupp := by
  simp only [monEnd2.rHEqSupp, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun opTgt => ?_
  obtain ⟨g, 𝔠, valuationIff_2, le⟩ := h ε f 𝔟 opTgt
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le valuationIff_2 ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le
/-- 化简得y.rHEqSupp≤x.rHEqSupp -/
theorem curBd {x:monEnd2 Λ M} {y:monEnd2 Λ N}
    (h: ∀ ε f 𝔟, SuccH Λ x.1 f 𝔟 ε → ∃ 𝔠, SuccH Λ y.1 f 𝔠 ε ∧ 𝔠.degree ≤ 𝔟.degree):y.rHEqSupp ≤ x.rHEqSupp := by
  simpa using mulBd72 one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩
variable [Infinite K]
/-- 化简证线性组合得c x≤c' x -/
theorem clLeSubsetLe {c c':monEnd2 Λ M → ℝ} {A A':ℝ} (hA:0 ≤ A) (hA':0 ≤ A')
    (hc: ∀ x y, c x-c y ≤ A * √(rkDist x y)) (hc': ∀ x y, c' x-c' y ≤ A' * √(rkDist x y))
    (h: ∀ f 𝔟 h, c (monEnd2.gen Λ f 𝔟 h) ≤ c' (monEnd2.gen Λ f 𝔟 h)) (x:monEnd2 Λ M):c x ≤ c' x := by
  have lim:Tendsto (fun ε:ℝ => c' x+(A+A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have opTgt: √(rkDist x (monEnd2.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((monEnd2.iffMonotone ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left opTgt hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (supInfCommEq x _ ▸ opTgt) hA')
  linarith [h f 𝔟 hb.1]
/-- 将monEnd2.intSubr化为积 -/
theorem sMonEnd4 {F:monEnd2 Λ M → monEnd2 Λ N} (hF:Monotone F) (hvAux: ∀ x, val (F x) = val x) {k:ℝ} (hk:0 ≤ k)
    {s s':OnePoint K} {z:M.F} {z':N.F}
    (h: ∀ f 𝔟 h, monEnd2.intSubr s' z' (F (monEnd2.gen Λ f 𝔟 h)) = k*𝔟.sMonMonomial Λ f s z) (x:monEnd2 Λ M) :
    monEnd2.intSubr s' z' (F x) = k*monEnd2.intSubr s z x := by
  have left: ∀ x y, monEnd2.intSubr s' z' (F x)-monEnd2.intSubr s' z' (F y) ≤ radius z' * √(rkDist x y) := fun x y =>
    (monEnd2.subLeMat ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (subBd4 hF hvAux x y)) (valNN _))
  have right: ∀ x y:monEnd2 Λ M, k*monEnd2.intSubr s z x-k*monEnd2.intSubr s z y ≤ k*radius z * √(rkDist x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (monEnd2.subLeMat ..) hk
  have hz := mul_nonneg hk (valNN z)
  exact le_antisymm (clLeSubsetLe (valNN _) hz left right (fun f 𝔟 hb => by rw [h, monEnd2.gen4]) x)
    (clLeSubsetLe hz (valNN _) right left (fun f 𝔟 hb => by rw [h, monEnd2.gen4]) x)
section LaxHom
variable (d:FMS.LaxHom M N)
omit [Infinite K] in
/-- 用rkDist A B控制rkDist -/
theorem subSubLe (A B:M.Sub Unit):rkDist (d.app Unit A) (d.app Unit B) ≤ rkDist A B :=
  subBd4 (L' := N.Sub Unit) (d.app Unit).monotone (d.rank_app Unit) A B
/-- 子模系中极限为零 -/
theorem tendstoGtCofin7 {𝔟:SatF M} (h:𝔟.HasDeg) (f:ℕ) :
    Tendsto (fun s => rkDist ((𝔟.valPolyLe d).at Λ f s) (d.app Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendsto2 d h).2.2.2.comp (Function.LeftInverse.injective (Λ.sId5 f)).tendsto_cofinite
/-- 选取c满足Tendsto -/
theorem tendstoGtCofin2 (x:monEnd2 Λ M) :
    ∃ c:monEnd2 Λ N, Tendsto (fun s => rkDist (c.1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) :=
  monEnd2.ncardEqMap fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨monEnd2.gen Λ f _ (𝔟.tendsto2 d hb.1).1, ?_⟩
    filter_upwards [(tendstoGtCofin7 (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := relBd4 ((𝔟.valPolyLe d).at Λ f s) (d.app Unit (𝔟.at Λ f s)) (d.app Unit (x.1 s))
    have h₂ := subSubLe d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, supInfCommEq (x.1 s) (𝔟.at Λ f s)])
end LaxHom
section FilterH
variable {x y:monEnd2 Λ M} {g g':OnePoint K → M.Sub Unit}
/-- 化简证线性组合得x≤y -/
theorem xLeY6 (hx:Tendsto (fun s => rkDist (x.1 s) (g s)) cofinite (𝓝 0))
    (hy:Tendsto (fun s => rkDist (y.1 s) (g' s)) cofinite (𝓝 0)) (h: ∀ s, g s ≤ g' s):x ≤ y := by
  refine monEnd2.xLeY3 (squeeze_zero (fun _ => relNonneg _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [relBd2 (x.1 s) (g s) (y.1 s), relBd3 (h s) (y.1 s), rel2 (x.1 s) (g s),
    rel2 (y.1 s) (g' s), relNonneg (g s) (x.1 s), relNonneg (y.1 s) (g' s)]
/-- 双向比较得x=y -/
theorem hEqSpec (hx:Tendsto (fun s => rkDist (x.1 s) (g s)) cofinite (𝓝 0))
    (hy:Tendsto (fun s => rkDist (y.1 s) (g s)) cofinite (𝓝 0)):x = y :=
  (xLeY6 hx hy fun _ => le_rfl).antisymm (xLeY6 hy hx fun _ => le_rfl)
/-- 改写得val x=r -/
theorem rId2 (hx:Tendsto (fun s => rkDist (x.1 s) (g s)) cofinite (𝓝 0)) {r:ℝ} (h: ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← monEnd2.evalEqEval2 s x, ← h s]
    exact subBd _ _))
end FilterH
end MulInfNeCofinite
end BinFm
end APF
end
end

/- P.M14359 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd2
section Hom
variable {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
  (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
include hφ in
omit [Infinite K] in
/-- 构造SMonOnePt所需见证 -/
theorem appEnd2 (x:monEnd2 Λ M):SMonOnePt Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, MulInfNeCofinite.appApp φ hφ h⟩
/-- 组合monEnd2数据得到hom -/
def hom:monEnd2 Λ M →o monEnd2 Λ N := ⟨fun x => ⟨_, appEnd2 φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
/-- 推出val (hom φ hφ x)=val x -/
theorem sMonAppEq (x:monEnd2 Λ M):val (hom φ hφ x) = val x := hφ _
/-- 用外延性证hom为顶元 -/
theorem sMonEqTop2:hom φ hφ (⊤ : monEnd2 Λ M) = ⊤ :=
  monEnd2.ext fun s => (congrArg (φ.app Unit) (sMonEqTop s)).trans (φ.appEqTop.trans (sMonEqTop s).symm)
omit [Infinite K] in
/-- 用外延性，把hom化为gen -/
private theorem gen14 (f:ℕ) {𝔟:SatF M} (h:𝔟.HasDeg) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.iffSupCongr φ hφ).2.1.2 h) :=
  monEnd2.ext fun s => (MulInfNeCofinite.app18 φ hφ 𝔟 f s).symm
/-- 化简证映射后intSubr不变 -/
theorem monotoneZeroLeOneEq (s:OnePoint K) (z:M.F) (x:monEnd2 Λ M):intSubr s (FMS.mapF φ hφ z) (hom φ hφ x) = intSubr s z x := by
  simpa using MulInfNeCofinite.sMonEnd4 (hom φ hφ).monotone (sMonAppEq φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [gen14, gen4, MulInfNeCofinite.coneE19, one_mul]) x
end Hom
section monotone97
variable [DecidableEq K] (γ:GL (Fin 2) K)
omit [Infinite K] in
/-- 构造SMonOnePt所需见证 -/
theorem sMonMapGt (x:monEnd2 Λ M):SMonOnePt Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, MulInfNeCofinite.algMapGt4 γ h⟩
/-- 组合monEnd2数据得到sMonEnd13 -/
def sMonEnd13 (x:monEnd2 Λ M):monEnd2 Λ M := ⟨fun s => x.1 (γ • s), sMonMapGt γ x⟩
/-- 由toFun和invFun构造algMap7 -/
def algMap7:monEnd2 Λ M ≃o monEnd2 Λ M where
  toFun := sMonEnd13 γ
  invFun := sMonEnd13 γ⁻¹
  left_inv x := monEnd2.ext fun s => by simp [sMonEnd13]
  right_inv x := monEnd2.ext fun s => by simp [sMonEnd13]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [sMonEnd13] using this, fun h s => h _⟩
/-- 推出val (algMap7 γ x)=val x -/
theorem algMap53 (x:monEnd2 Λ M):val (algMap7 γ x) = val x := evalEqEval2 _ x
omit [Infinite K] in
/-- 核对algMap7对rHEqSupp的影响 -/
theorem algMap103 (x:monEnd2 Λ M):rHEqSupp (algMap7 γ x) = rHEqSupp x := by
  have le: ∀ (γ:GL (Fin 2) K) (x:monEnd2 Λ M), rHEqSupp (algMap7 γ x) ≤ rHEqSupp x := fun γ x =>
    MulInfNeCofinite.curBd fun _ _ 𝔟 h => ⟨_, MulInfNeCofinite.algMapGt4 γ h, (𝔟.algMap32 _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg rHEqSupp ((algMap7 γ).left_inv x)).ge.trans (le γ⁻¹ _))
/-- 用外延性核对intSubr的等式 -/
theorem algMap34 (s:OnePoint K) (z:M.F) (x:monEnd2 Λ M):intSubr s z (algMap7 γ x) = intSubr (γ • s) z x := by
  refine (MulInfNeCofinite.sMonEnd4 (algMap7 γ).monotone (algMap53 γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e:algMap7 γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.algMap7 (MulInfNeCofinite.residualPow Λ f γ)) ((𝔟.algMap32 _).2.1.2 h) :=
    monEnd2.ext fun s => (MulInfNeCofinite.algMap88 γ 𝔟 f s).symm
  rw [e, gen4, MulInfNeCofinite.algMap91, one_mul]
end monotone97
omit [Infinite K] in
/-- 构造SMonOnePt所需见证 -/
theorem sMonEndGt2 (x:monEnd2 Λ M):SMonOnePt Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, MulInfNeCofinite.matLow h⟩
omit [Infinite K] in
/-- 构造SMonOnePt所需见证 -/
theorem sMonFunGt (x:monEnd2 Λ M):SMonOnePt Λ fun s => x.1 (Λ.down 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, MulInfNeCofinite.unfoldInl2 h⟩
/-- 组合monEnd2数据得到sMonEnd15 -/
def sMonEnd15 (x:monEnd2 Λ M):monEnd2 Λ M := ⟨fun s => x.1 (Λ.up 1 s), sMonEndGt2 x⟩
/-- 组合monEnd2数据得到sMonEnd11 -/
def sMonEnd11 (x:monEnd2 Λ M):monEnd2 Λ M := ⟨fun s => x.1 (Λ.down 1 s), sMonFunGt x⟩
/-- 由toFun和invFun构造valBd3 -/
def valBd3:monEnd2 Λ M ≃o monEnd2 Λ M where
  toFun := sMonEnd15
  invFun := sMonEnd11
  left_inv x := monEnd2.ext fun s => by simp [sMonEnd15, sMonEnd11, Frobenius.sId5]
  right_inv x := monEnd2.ext fun s => by simp [sMonEnd15, sMonEnd11, Frobenius.sId7]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.down 1 s)
    simpa [sMonEnd15, Frobenius.sId5] using this, fun h s => h _⟩
omit [Infinite K] in
/-- 推出(valBd3 x).1 s=x.1 (Λ.up 1 s) -/
theorem valBd33 (x:monEnd2 Λ M) (s:OnePoint K):(valBd3 x).1 s = x.1 (Λ.up 1 s) := rfl
/-- valBd3 x换成x不改变val -/
theorem valBd19 (x:monEnd2 Λ M):val (valBd3 x) = val x := evalEqEval2 _ x
omit [Infinite K] in
/-- 双向比较，将rHEqSupp化为积 -/
theorem valEqMul2 (x:monEnd2 Λ M):rHEqSupp (valBd3 x) = Λ.q*rHEqSupp x := by
  rw [← one_mul (rHEqSupp (valBd3 x)), ← Nat.cast_one]
  refine le_antisymm (MulInfNeCofinite.mulBd72 one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h => ⟨f, _, MulInfNeCofinite.matLow h, ?_⟩)
    (MulInfNeCofinite.mulBd72 Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f+1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull2 Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [valBd33, Frobenius.sId5] using MulInfNeCofinite.unfoldInl2 h
  · rw [MulInfNeCofinite.add221, Nat.cast_one, one_mul]
omit [Infinite K] in
/-- 用外延性，把valBd3化为gen -/
private theorem valEqGen (f:ℕ) {𝔟:SatF M} (h:𝔟.HasDeg) :
    valBd3 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull2 Λ).2.1.2 h) :=
  monEnd2.ext fun s => (MulInfNeCofinite.pull12 𝔟 f s).symm
/-- 将intSubr化为积 -/
theorem valBdEqMul (s:OnePoint K) (z:M.F) (x:monEnd2 Λ M) :
    intSubr s ((Λ.q:ℝ≥0) • z) (valBd3 x) = Λ.q*intSubr (Λ.up 1 s) z x :=
  MulInfNeCofinite.sMonEnd4 valBd3.monotone valBd19 Λ.q.cast_nonneg (fun f 𝔟 h => by rw [valEqGen, gen4, MulInfNeCofinite.pull7]) x
section LaxHom
variable {N:FMS.{0} K} (d:FMS.LaxHom M N)
/-- 选取函数F满足F -/
theorem cls2: ∃ F:monEnd2 Λ M →o monEnd2 Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => RLat.rkDist ((F x).1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using MulInfNeCofinite.tendstoGtCofin2 (Λ := Λ) d
  refine ⟨⟨F, fun x y h => MulInfNeCofinite.xLeY6 (hF x) (hF y) fun s => (d.app Unit).monotone (h s)⟩,
    fun x => MulInfNeCofinite.rId2 (hF x) fun s => (d.rank_app Unit _).trans (evalEqEval2 s x),
    MulInfNeCofinite.hEqSpec (hF ⊤) ?_, hF⟩
  simp only [sMonEqTop, d.app_top, RLat.valEqZero30, tendsto_const_nhds]
/-- 取valPolyLe为(cls2 d).choose -/
def valPolyLe:monEnd2 Λ M →o monEnd2 Λ N := (cls2 d).choose
/-- 推出val (valPolyLe d x)=val x -/
theorem clsEndEq (x:monEnd2 Λ M):val (valPolyLe d x) = val x := (cls2 d).choose_spec.1 x
/-- 子模系中valPolyLe为顶元 -/
theorem sMonEqTop3:valPolyLe d (⊤ : monEnd2 Λ M) = ⊤ := (cls2 d).choose_spec.2.1
/-- 子模系中极限为零 -/
theorem tendstoGtCofin9 (x:monEnd2 Λ M) :
    Tendsto (fun s => RLat.rkDist ((valPolyLe d x).1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) :=
  (cls2 d).choose_spec.2.2 x
/-- 把valPolyLe化为gen -/
theorem gen15 (f:ℕ) {𝔟:SatF M} (h:𝔟.HasDeg) :
    valPolyLe d (gen Λ f 𝔟 h) = gen Λ f (𝔟.valPolyLe d) (𝔟.tendsto2 d h).1 :=
  MulInfNeCofinite.hEqSpec (tendstoGtCofin9 d _) (MulInfNeCofinite.tendstoGtCofin7 d h f)
/-- 比较rHEqSupp第1参数的影响 -/
theorem finGenLe (x:monEnd2 Λ M):rHEqSupp (valPolyLe d x) ≤ rHEqSupp x := by
  refine MulInfNeCofinite.curBd fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.tendsto2 d h.1
  have opTgt := (iffMonotone x (gen Λ f 𝔟 h.1) ε).2 h.2
  have valuationIff_2 := (RLat.subBd4 (valPolyLe d).monotone (clsEndEq d) x (gen Λ f 𝔟 h.1)).trans opTgt
  rw [gen15] at valuationIff_2
  exact ⟨𝔟.valPolyLe d, ⟨fin, (iffMonotone (valPolyLe d x) (gen Λ f _ fin) ε).1 valuationIff_2⟩, le⟩
end LaxHom
end monEnd2
end BinFm
end APF
end
end

/- P.M77685 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 由smul3推得smul9 -/
theorem smul9 (c:TSmul M) (a b:ℕ):((c.smul a).smul b).z = (c.smul (b*a)).z := by
  rw [smul3, smul3, smul3, ← mul_smul, Nat.cast_mul]
/-- 由smul2推得smul5 -/
theorem smul5 (c:TSmul M) (a b:ℕ):((c.smul a).smul b).z' = (c.smul (b*a)).z' := by
  rw [smul2, smul2, smul2, ← mul_smul, Nat.cast_mul]
/-- 由𝔟.sub12构造sub82 -/
def sub82 (Λ:Frobenius K) (f:ℕ) (s:OnePoint K) (c:TSmul M) (𝔟:SatF M):M.Sub Unit :=
  𝔟.sub12 (toZeroMat (Λ.down f s)) c
/-- c'换成c不改变sub82 -/
theorem hzEq {f:ℕ} {s:OnePoint K} {c c':TSmul M} (𝔟:SatF M) (hz:c'.z = c.z) (hz':c'.z' = c.z') :
    sub82 Λ f s c' 𝔟 = sub82 Λ f s c 𝔟 := oneHzEq (matNeZero3 _) 𝔟 hz hz'
/-- 化简证核对smul对sub82的影响 -/
theorem smul15 (f:ℕ) (s:OnePoint K) (c:TSmul M) (𝔟:SatF M) :
    sub82 Λ f s (c.smul (Λ.q^0)) 𝔟 = sub82 Λ f s c 𝔟 :=
  hzEq 𝔟 (by simp [smul3]) (by simp [smul2])
/-- 把数乘化为sub82 -/
theorem smul17 (f:ℕ) (s:OnePoint K) (c:TSmul M) (𝔟:SatF M) :
    sub82 Λ (f+1) s (c.smul Λ.q) (𝔟.pull Λ) = sub82 Λ f s c 𝔟 := by
  rw [sub82, SatF.pullE4, Λ.add84, sub82]
variable [Infinite K]
omit [Infinite K] in
/-- 使monEnd2.gen与monEnd2.gen相等 -/
theorem exliftA (f k:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg): ∃ lim3 h', monEnd2.gen Λ (f+k) lim3 h' = monEnd2.gen Λ f 𝔟 h ∧
    ∀ s c, sub82 Λ (f+k) s (c.smul (Λ.q^k)) lim3 = sub82 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => smul15 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨lim3, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨lim3.pull Λ, (lim3.pull2 Λ).2.1.2 h', by rw [monEnd2.sfEqMap _ h', e], fun s c => ?_⟩
    rw [← e', ← smul17 (f+k) s]
    exact hzEq _ (by rw [smul9, pow_succ']) (by rw [smul5, pow_succ'])
/-- 用条件集定义evalEqZero3 -/
def evalEqZero3 (Λ:Frobenius K) (M:FMS.{0} K) (j:ℕ):Set (monEnd2 Λ M) := {x | ∃ i 𝔟 h, x = monEnd2.gen Λ (j+i) 𝔟 h}
/-- 改写证x属于RLat.isAlgIsRing -/
theorem xMem9 (j:ℕ) (x:monEnd2 Λ M):x ∈ RLat.isAlgIsRing (evalEqZero3 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, opTgt⟩ := x.2 _ (half_pos hε)
  obtain ⟨lim3, h', e, -⟩ := exliftA (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨monEnd2.gen Λ f 𝔟 h, ⟨f, lim3, h', e.symm⟩,
    ((monEnd2.iffMonotone x (monEnd2.gen Λ f 𝔟 h) _).2 opTgt).trans_lt (half_lt_self hε)⟩
/-- 线性组合比较RLat.rel的取值 -/
private theorem relBd68 (f:ℕ) (s:OnePoint K) (c:TSmul M) {𝔟 lim3:SatF M} (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    RLat.rel (sub82 Λ f s c 𝔟) (sub82 Λ f s c lim3) ≤ RLat.rel (monEnd2.gen Λ f 𝔟 h) (monEnd2.gen Λ f lim3 h') := by
  have le:sub82 Λ f s c (𝔟.degLeN lim3) ≤ sub82 Λ f s c 𝔟 ⊓ sub82 Λ f s c lim3 :=
    le_inf (SatF.iSupInfLeInfRightLe c (SatF.iffIffConst.2 fun _ => inf_le_left)) (SatF.iSupInfLeInfRightLe c (SatF.iffIffConst.2 fun _ => inf_le_right))
  have := FMS.powSucc le
  rw [sub82, SatF.swapEq (matNeZero3 _)] at this
  rw [RLat.rel, RLat.rel, ← monEnd2.gen2, monEnd2.gen7, monEnd2.gen7, FMS.subCardEq, FMS.subCardEq]
  rw [sub82, SatF.swapEq (matNeZero3 _), ← sub82]
  linarith
/-- 要求OneGen含val及gen -/
structure OneGen (j:ℕ) (s:OnePoint K) (c:TSmul M) (F:monEnd2 Λ M →o M.Sub Unit):Prop where
  val: ∀ x, val (F x) = val x
  gen: ∀ i 𝔟 h, F (monEnd2.gen Λ (j+i) 𝔟 h) = sub82 Λ (j+i) s (c.smul (Λ.q^i)) 𝔟
/-- 选取F使OneGen j s c F -/
theorem exSMonEndSub (j:ℕ) (s:OnePoint K) (c:TSmul M): ∃ F:monEnd2 Λ M →o M.Sub Unit, OneGen j s c F := by
  let P:monEnd2 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = monEnd2.gen Λ (j+i) 𝔟 h ∧ S = sub82 Λ (j+i) s (c.smul (Λ.q^i)) 𝔟
  have lift: ∀ {i 𝔟 h} (k:ℕ), ∃ lim3 h', monEnd2.gen Λ (j+i) 𝔟 h = monEnd2.gen Λ (j+(i+k)) lim3 h' ∧
      sub82 Λ (j+i) s (c.smul (Λ.q^i)) 𝔟 = sub82 Λ (j+(i+k)) s (c.smul (Λ.q^(i+k))) lim3 := by
    intro i 𝔟 h k
    obtain ⟨lim3, h', e, e'⟩ := exliftA (Λ := Λ) (j+i) k 𝔟 h
    refine ⟨lim3, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact hzEq _ (by rw [smul9, pow_add, mul_comm]) (by rw [smul5, pow_add, mul_comm])
  refine (RLat.exShortDns (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, lim3, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨hLift_8, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact relBd68 _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, opTgt⟩ := xMem9 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, opTgt⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [monEnd2.gen7, FMS.subCardEq, sub82, SatF.swapEq (matNeZero3 _)]
/-- 按定义得F x=G x -/
theorem xBdEq (j:ℕ) {L:Type*} [CRL L] {F G:monEnd2 Λ M → L} (hF:Monotone F) (hG:Monotone G)
    (zMod25: ∀ x, val (F x) = val x) (gen25: ∀ x, val (G x) = val x)
    (h: ∀ i 𝔟 h, F (monEnd2.gen Λ (j+i) 𝔟 h) = G (monEnd2.gen Λ (j+i) 𝔟 h)) (x:monEnd2 Λ M):F x = G x :=
  RLat.leLePosLeAddEq (xMem9 j) (RLat.subBd4 hF zMod25) (RLat.subBd4 hG gen25)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x
omit [Infinite K] in
/-- 核对coeffEqSupp与gen相等 -/
theorem genE6 (f:ℕ) (S:M.Sub Unit):monEnd2.coeffEqSupp Λ S = monEnd2.gen Λ f (SatF.const S) (SatF.constEqZero S).1 :=
  monEnd2.ext fun _ => (SatF.constEqS S _).symm
namespace OneGen
variable {j:ℕ} {s:OnePoint K} {c:TSmul M} {F:monEnd2 Λ M →o M.Sub Unit} (hF:OneGen j s c F)
include hF
/-- 用RLat.rkDist x y控制RLat.rkDist -/
theorem rankBdL (x y:monEnd2 Λ M):RLat.rkDist (F x) (F y) ≤ RLat.rkDist x y := RLat.subBd4 F.mono hF.val x y
/-- 子模系中有F⊤=⊤ -/
theorem top:F ⊤ = ⊤ := CRL.aEqTop ((hF.val ⊤).trans monEnd2.matEqRange).ge
/-- 子模系中有F⊥=⊥ -/
theorem numEqOne:F ⊥ = ⊥ := L2F.bot2 F hF.val
/-- 核对F与sub82相等 -/
theorem sMonEnd9 (𝔟:SatF M) (h:𝔟.HasDeg):F (monEnd2.gen Λ j 𝔟 h) = sub82 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (smul15 j s c 𝔟)
/-- 将F值化为c.sub27 Unit S -/
theorem coeffEqSupp (S:M.Sub Unit):F (monEnd2.coeffEqSupp Λ S) = c.sub27 Unit S := by
  rw [genE6 j, hF.sMonEnd9, sub82, SatF.const5 (matNeZero3 _)]
/-- 把数乘化为c.sub27 -/
theorem smul7 (i:ℕ) (S:M.Sub Unit):(c.smul (Λ.q^i)).sub27 Unit S = c.sub27 Unit S := by
  rw [← hF.coeffEqSupp, genE6 (j+i), hF.gen, sub82, SatF.const5 (matNeZero3 _)]
/-- 由单调性得F x≤A -/
theorem aBd4 {A:M.Sub Unit} (hA:L2F.PairingsAt c.z c.z' A) {x:monEnd2 Λ M} (hx:x ≤ monEnd2.coeffEqSupp Λ A):F x ≤ A :=
  (F.mono hx).trans_eq ((hF.coeffEqSupp A).trans (c.sId8 hA))
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M68084 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
omit [Infinite K] in
/-- 把monEnd2.hom化为monEnd2.gen -/
theorem gen14 {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg) :
    monEnd2.hom φ hφ (monEnd2.gen Λ f 𝔟 h) = monEnd2.gen Λ f (𝔟.hom φ) ((𝔟.iffSupCongr φ hφ).2.1.2 h) :=
  monEnd2.ext fun _ => (𝔟.app5 φ hφ _).symm
section monotone97
variable [DecidableEq K] (γ:GL (Fin 2) K)
omit [Infinite K] in
/-- 选取γ实现Λ.down等式 -/
theorem exOneHom (f:ℕ): ∃ γ':GL (Fin 2) K, ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s := by
  let ψ:K →+* K := (Λ.φ.symm:K →+* K)^f
  have e:Λ.down f = OnePoint.map ψ := by rw [Frobenius.down, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩
omit [Infinite K] in
/-- 改写求monEnd2.algMap7的值 -/
theorem sMonEnd10 {f:ℕ} {γ':GL (Fin 2) K} (hγ: ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s) (𝔟:SatF M)
    (h:𝔟.HasDeg):monEnd2.algMap7 γ (monEnd2.gen Λ f 𝔟 h) = monEnd2.gen Λ f (𝔟.algMap7 γ') ((𝔟.algMap32 γ').2.1.2 h) := monEnd2.ext fun s => by
  change 𝔟.fiber (homCoords (Λ.down f (γ • s))) = (𝔟.algMap7 γ').fiber (homCoords (Λ.down f s))
  obtain ⟨u, hu, e⟩ := depIdEq γ' (Λ.down f s)
  rw [𝔟.algEqAdd, e, 𝔟.matMatIdEq _ hu, hγ]
end monotone97
omit [Infinite K] in
/-- 二元型滤过中Λ.q^i非零 -/
theorem algNeZero3 (i:ℕ):Λ.q^i ≠ 0 := (pow_pos Λ.q_pos i).ne'
namespace OneGen
variable {j:ℕ} {s:OnePoint K} {c c':TSmul M} {F F':monEnd2 Λ M →o M.Sub Unit} (hF:OneGen j s c F)
include hF
/-- 推出L2F.PairingsAt c.z c.z' (F x) -/
theorem comapBdL (x:monEnd2 Λ M):L2F.PairingsAt c.z c.z' (F x) := by
  refine c.topA.supInc.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, opTgt⟩ := xMem9 j x ε hε
  refine ⟨_, ?_, (hF.rankBdL _ _).trans_lt opTgt⟩
  have comapBd := 𝔟.sMonBd (g := toZeroMat (Λ.down (j+i) s)) (c.smul (Λ.q^i))
  rw [L2F.PairingsAt, smul3, smul2, matE2, matE2, ← mul_add, mul_eq_zero] at comapBd
  rw [hF.gen]
  exact comapBd.resolve_left (by exact_mod_cast algNeZero3 i)
/-- 推出OneGen (j+1) s (c.smul Λ.q) F -/
theorem succA:OneGen (j+1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact hzEq _ (by rw [smul9, pow_add, pow_one, mul_comm]) (by rw [smul5, pow_add, pow_one, mul_comm])
/-- 改写得OneGen j s c' F -/
theorem congr (m:ℤ) (hz:c'.z = c.z.shift m) (hz':c'.z' = c.z'.shift (-m)):OneGen j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.sMonIsomorphicEq (matNeZero3 _) _ (matNeZero3 _) (one_smul K _).symm _ ((Λ.q^i:ℕ)*m) ?_ ?_).symm
  · rw [smul3, smul3, hz, natAbs9 (algNeZero3 i), Int.cast_mul, Int.cast_natCast]
  · rw [smul2, smul2, hz', natAbs9 (algNeZero3 i), Int.cast_mul, Int.cast_natCast, mul_neg]
/-- 由单调性得F x=F' x -/
theorem isomorphicA (hF':OneGen j s c F') (x:monEnd2 Λ M):F x = F' x :=
  xBdEq j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x
/-- 推出F' (monEnd2.algMap7 γ x)=F x -/
theorem algMap7 [DecidableEq K] (γ:GL (Fin 2) K) {t:OnePoint K} (hF':OneGen j t c F') (e:s = γ • t) (x:monEnd2 Λ M) :
    F' (monEnd2.algMap7 γ x) = F x := by
  refine xBdEq j (F := fun x => F' (monEnd2.algMap7 γ x)) (F'.mono.comp (monEnd2.algMap7 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (monEnd2.algMap53 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := exOneHom (Λ := Λ) γ (j+i)
  rw [sMonEnd10 γ hγ, hF'.gen, hF.gen, e, sub82, sub82, algMap29, hγ]
/-- 由单调性求G的值 -/
theorem hom {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) {d:TSmul N} {G:monEnd2 Λ N →o N.Sub Unit}
    (hG:OneGen j s d G) (hz:d.z = FMS.mapF φ hφ c.z) (hz':d.z' = FMS.mapF φ hφ c.z') (x:monEnd2 Λ M) :
    G (monEnd2.hom φ hφ x) = φ.app Unit (F x) := by
  refine xBdEq j (L := N.Sub Unit) (F := fun x => G (monEnd2.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (monEnd2.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (monEnd2.sMonAppEq φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [gen14, hG.gen, hF.gen]
  refine 𝔟.appHz (matNeZero3 _) _ φ hφ _ ?_ ?_
  · rw [smul3, smul3, hz, FMS.mapF, FMS.mapF, L2F.lipschitzOneEq]
  · rw [smul2, smul2, hz', FMS.mapF, FMS.mapF, L2F.lipschitzOneEq]
/-- 用4*FMS.rank B控制RLat.rkDist -/
theorem mulBd54 (hF':OneGen j s c' F') {A B:M.Sub Unit} (hAB:IsCompl A B)
    (hs: ∀ a, LowAct A B (c.z.step a) ∧ LowAct A B (c.z'.step a) ∧ LowAct A B (c'.z.step a) ∧
      LowAct A B (c'.z'.step a))
    (he: ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x:monEnd2 Λ M) :
    RLat.rkDist (F x) (F' x) ≤ 4*FMS.rank B := by
  refine RLat.cBd5 (xMem9 j) (f := fun x => RLat.rkDist (F x) (F' x))
    (fun x ε hε => ⟨ε/2, half_pos hε, fun y opTgt => ?_⟩) ?_ x
  · linarith [RLat.relBd4 (F x) (F y) (F' x), RLat.relBd4 (F y) (F' y) (F' x), hF.rankBdL x y,
      hF'.rankBdL y x, RLat.supInfCommEq y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq:((Λ.q^i:ℕ):ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (algNeZero3 i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.stepLeMul (matNeZero3 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul3, smul2, L2F.stepBd hq]
    exacts [hs _, he _]
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M82523 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 取monEnd为L2F (monEnd2 Λ M) -/
abbrev monEnd (Λ:Frobenius K) (M:FMS.{0} K) := L2F (monEnd2 Λ M)
namespace monEnd
/-- 由L2F.mapRank构造rHBd -/
def rHBd (ξ:monEnd Λ M) (s:OnePoint K):M.F := L2F.mapRank (monEnd2.ev s) (monEnd2.evalEqEval2 s) (monEnd2.sMonEqTop s) ξ
/-- 核对coeffEqSupp对val的影响 -/
theorem orderMonoEq (S:M.Sub Unit):val (monEnd2.coeffEqSupp Λ S) = val S := rfl
/-- 由L2F.mapRank构造coeffEqSupp -/
def coeffEqSupp (Λ:Frobenius K) (z:M.F):monEnd Λ M :=
  L2F.mapRank (⟨monEnd2.coeffEqSupp Λ, OrderHomClass.mono (monEnd2.bddHomSub Λ M)⟩:M.Sub Unit →o monEnd2 Λ M) orderMonoEq monEnd2.subEqTop4 z
/-- 通过integratedDeg构造intSubr -/
def intSubr (s:OnePoint K) (z:M.F) (ξ:monEnd Λ M):ℝ := L2F.integratedDeg (monEnd2.intSubr s z) ξ
/-- 用积分定义mat16 -/
def mat16 (ξ:monEnd Λ M):ℝ≥0∞ := ∫⁻ a, monEnd2.rHEqSupp (ξ.step a)
/-- 要求ξ.mat16≠∞ -/
def MatEnd (ξ:monEnd Λ M):Prop := ξ.mat16 ≠ ∞
/-- 取rHEqSupp为ξ.mat16.toReal -/
def rHEqSupp (ξ:monEnd Λ M):ℝ := ξ.mat16.toReal
/-- 用有限和定义TotalTop -/
def TotalTop (N:Finset (OnePoint K)) (z:OnePoint K → M.F) (ξ:monEnd Λ M):ℝ := ∑ v ∈ N, intSubr v (z v) ξ-ξ.rHEqSupp
/-- 由L2F.mapRank构造hom -/
def hom {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (ξ:monEnd Λ M):monEnd Λ N :=
  L2F.mapRank (monEnd2.hom φ hφ) (monEnd2.sMonAppEq φ hφ) (monEnd2.sMonEqTop2 φ hφ) ξ
/-- 由L2F.mapRank构造algMap7 -/
def algMap7 [DecidableEq K] (γ:GL (Fin 2) K) (ξ:monEnd Λ M):monEnd Λ M :=
  L2F.mapRank (monEnd2.algMap7 γ).toOrderEmbedding.toOrderHom (monEnd2.algMap53 γ) (monEnd2.algMap7 γ).map_top ξ
/-- 由L2F.mapRank构造valBd3 -/
def valBd3 (ξ:monEnd Λ M):monEnd Λ M := L2F.mapRank monEnd2.valBd3.toOrderEmbedding.toOrderHom monEnd2.valBd19 monEnd2.valBd3.map_top ξ
/-- 由L2F.mapRank构造valPolyLe -/
def valPolyLe {N:FMS.{0} K} (d:FMS.LaxHom M N) (ξ:monEnd Λ M):monEnd Λ N :=
  L2F.mapRank (monEnd2.valPolyLe d) (monEnd2.clsEndEq d) (monEnd2.sMonEqTop3 d) ξ
end monEnd
/-- 构造IsL2Fil所需见证 -/
theorem SaturatedFil.sMonEndGt (c:SaturatedFil M) (Λ:Frobenius K) (f:ℕ):IsL2Fil fun a => monEnd2.gen Λ f (c.step a) (c.deg a) := by
  have const: ∀ a S, c.step a = SatF.const S → monEnd2.gen Λ f (c.step a) (c.deg a) = monEnd2.coeffEqSupp Λ S := fun a S h =>
    monEnd2.ext fun s => (congrArg (fun 𝔟 => SatF.at 𝔟 Λ f s) h).trans (SatF.constEqS S _)
  refine IsL2Fil.lowInt (fun a b h s => SatF.iSupMonoSubmSysLe (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans monEnd2.subEqTop4) (c.high.imp fun a h => (const a _ h).trans monEnd2.subEqBot7)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => monEnd2.ext fun s => congrArg (fun 𝔟 => SatF.at 𝔟 Λ f s) (h b hb)⟩
/-- 用toL2F定义sMonEnd3 -/
def SaturatedFil.sMonEnd3 (c:SaturatedFil M) (Λ:Frobenius K) (f:ℕ):monEnd Λ M := (c.sMonEndGt Λ f).toL2F
end BinFm
end APF
end
end

/- P.M74339 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace MonotoneReal
/-- 取eReal5为-(x.rHEqSupp:EReal) -/
def eReal5 (x:monEnd2 Λ M):EReal := -(x.rHEqSupp:EReal)
/-- monEnd2.rHEqSupp为零 -/
theorem sMonEqZero2:monEnd2.rHEqSupp (⊤ : monEnd2 Λ M) = 0 := monEnd2.subEqTop4 (Λ := Λ) (M := M) ▸ monEnd2.valEqZero43 ⊤
/-- monEnd2.rHEqSupp为零 -/
theorem bot7:monEnd2.rHEqSupp (⊥ : monEnd2 Λ M) = 0 := monEnd2.subEqBot7 (Λ := Λ) (M := M) ▸ monEnd2.valEqZero43 ⊥
omit [Infinite K] in
/-- 用c刻画c≤eReal5 x -/
private theorem eIffReal {x:monEnd2 Λ M} {c:EReal}:c ≤ eReal5 x ↔ c ≤ 0 ∧ x.rHEqSupp ≤ (-c).toENNReal := by
  rw [eReal5, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2
/-- 用addBd63推出L2F.DegBot -/
theorem eEnd2:L2F.DegBot (eReal5:monEnd2 Λ M → EReal) where
  bot := by simp [eReal5, bot7]
  top := by simp [eReal5, sMonEqZero2]
  ne_top x := by simp [eReal5]
  sup x y := by
    have neg: ∀ a b:ℝ≥0∞, -(a:EReal) + -(b:EReal) = -((a+b:ℝ≥0∞):EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [eReal5, eReal5, eReal5, eReal5, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact monEnd2.addBd63 x y
  existsIdealWellFoundedGt := by
    let := RLat.metSpace (L := monEnd2 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact eIffReal.2 ⟨(eIffReal.1 (hx 0)).1, monEnd2.cBd2 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (eIffReal.1 (hx i)).2⟩
/-- 构造L2F.DegMat所需见证 -/
theorem eEnd:L2F.DegMat (eReal5:monEnd2 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [eReal5, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [L2F.stepEqBot]
  split_ifs <;> simp [eReal5, sMonEqZero2, bot7]
/-- 将polyMvP2值化为ξ.mat16 -/
theorem intgEqStep3 (ξ:monEnd Λ M):L2F.polyMvP2 eReal5 0 ξ = ξ.mat16 := by
  simp [L2F.polyMvP2, monEnd.mat16, eReal5, sub_eq_add_neg]
/-- 逐点证明lowerMat -/
theorem lowerMat:LowerSemicontinuous (monEnd.mat16:monEnd Λ M → ℝ≥0∞) :=
  funext (intgEqStep3 (Λ := Λ) (M := M)) ▸ eEnd.lowerDeg eEnd2
/-- 化简得(ξ.step a).rHEqSupp≠∞ -/
theorem stepNe3 {ξ:monEnd Λ M} (fin:(range ξ.step).Finite) (h:ξ.MatEnd) (a:ℝ):(ξ.step a).rHEqSupp ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := L2F.stepE19 fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]
/-- 把ξ.mat16化为积分 -/
theorem matEqReal {ξ:monEnd Λ M} (fin:(range ξ.step).Finite) (h: ∀ a, (ξ.step a).rHEqSupp ≠ ∞) :
    ξ.mat16 = ENNReal.ofReal (∫ a, (ξ.step a).rHEqSupp.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (L2F.intgGtStep3 fin (fun S => S.rHEqSupp.toReal) (by simp [bot7]) (by simp [sMonEqZero2]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), monEnd.mat16]
/-- 改写证在二元型滤过中选取y -/
theorem rangeBd3 {ξ:monEnd Λ M} (h:ξ.MatEnd) {ε:ℝ} (hε:0 < ε): ∃ y:monEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).rHEqSupp ≠ ∞) ∧ dist ξ y < ε ∧ y.rHEqSupp ≤ ξ.rHEqSupp := by
  obtain ⟨y, fin, -, opTgt, le⟩ := eEnd.rangeLtDeg eEnd2 ξ hε
  rw [intgEqStep3, intgEqStep3] at le
  exact ⟨y, fin, stepNe3 fin (ne_top_of_le_ne_top h le), opTgt, ENNReal.toReal_mono h le⟩
/-- 化简证在二元型滤过中选取y -/
theorem exIsEval (ξ:monEnd Λ M) {ε:ℝ} (hε:0 < ε): ∃ y:monEnd Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).rHEqSupp ≠ ∞) ∧ dist ξ y < ε := by
  have dense := L2F.dnsMem (𝒟 := {x:monEnd2 Λ M | x.rHEqSupp ≠ ∞}) (by simp [sMonEqZero2]) (by simp [bot7])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (monEnd2.addBd63 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, opTgt⟩ := x.2 _ (half_pos hδ)
      exact ⟨monEnd2.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (monEnd2.genLeReal f 𝔟 h),
        ((monEnd2.iffMonotone x (monEnd2.gen Λ f 𝔟 h) _).2 opTgt).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, opTgt⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, opTgt⟩
end MonotoneReal
end BinFm
end APF
end
end

/- P.M72701 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace MonotoneReal
/-- 要求ValH含fin及opTgt -/
structure ValH (x:monEnd2 Λ M) (f:ℕ) (𝔟:SatF M) (ε:ℝ):Prop where
  fin:𝔟.HasDeg
  opTgt:rkDist x (monEnd2.gen Λ f 𝔟 fin) ≤ ε
  dg:𝔟.degree/Λ.Q f ≤ x.rHEqSupp.toReal+ε
/-- 推出ValH x f 𝔟 ε' -/
theorem ValH.mono {x:monEnd2 Λ M} {f:ℕ} {𝔟:SatF M} {ε ε':ℝ} (h:ValH x f 𝔟 ε) (le:ε ≤ ε'):ValH x f 𝔟 ε' :=
  ⟨h.fin, h.opTgt.trans le, h.dg.trans (add_le_add_right le _)⟩
/-- 推出ValH x (f+1) (𝔟.pull Λ) ε -/
theorem ValH.pull {x:monEnd2 Λ M} {f:ℕ} {𝔟:SatF M} {ε:ℝ} (h:ValH x f 𝔟 ε):ValH x (f+1) (𝔟.pull Λ) ε where
  fin := (𝔟.pull2 Λ).2.1.2 h.fin
  opTgt := by rw [monEnd2.sfEqMap f h.fin]; exact h.opTgt
  dg := by
    have hq:(Λ.q:ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
    have hQ:(Λ.Q (f+1):ℝ) = Λ.q*Λ.Q f := by simp [Frobenius.Q, pow_succ']
    rw [(𝔟.pull2 Λ).2.2, hQ, mul_div_mul_left _ _ hq]
    exact h.dg
/-- 最终有ValH x f 𝔟 ε -/
theorem latNeExcept {x:monEnd2 Λ M} (hx:x.rHEqSupp ≠ ∞) {ε:ℝ} (hε:0 < ε): ∀ᶠ f in atTop, ∃ 𝔟, ValH x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, opTgt, dg⟩ := monEnd2.genEqEval x hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction ⟨𝔟, opTgt.1, ?_, dg⟩ fun f _ ⟨𝔠, h⟩ => ⟨_, h.pull⟩⟩
  exact (monEnd2.iffMonotone x (monEnd2.gen Λ f₀ 𝔟 opTgt.1) ε).2 opTgt.2
omit [Infinite K] in
/-- 核对monEnd2.gen与函数相等 -/
theorem sMonEnd7 (f:ℕ) (S:M.Sub Unit) (h):(monEnd2.gen Λ f (SatF.const S) h).1 = fun _ => S :=
  funext fun _ => SatF.constEqS S _
/-- 用外延性验证ValH -/
theorem valMap3 (f:ℕ) (S:M.Sub Unit) {ε:ℝ} (hε:0 ≤ ε):ValH (monEnd2.coeffEqSupp Λ S) f (SatF.const S) ε where
  fin := (SatF.constEqZero S).1
  opTgt := by rwa [show monEnd2.gen Λ f (SatF.const S) _ = monEnd2.coeffEqSupp Λ S from Subtype.ext (sMonEnd7 f S _), valEqZero30]
  dg := by rw [(SatF.constEqZero S).2, monEnd2.valEqZero43]; simpa using hε
/-- 选取η控制差 -/
theorem toRealBd {x:monEnd2 Λ M} (hx:x.rHEqSupp ≠ ∞) {ε:ℝ} (hε:0 < ε): ∃ η > 0, ∀ f 𝔡 (h:𝔡.HasDeg),
    rkDist x (monEnd2.gen Λ f 𝔡 h) ≤ η → x.rHEqSupp.toReal-ε ≤ 𝔡.degree/Λ.Q f := by
  have nonneg: ∀ f (𝔡:SatF M), 0 ≤ 𝔡.degree/Λ.Q f := fun f 𝔡 => div_nonneg 𝔡.valNonneg33 (Λ.Q f).coe_nonneg
  rcases le_or_gt (x.rHEqSupp.toReal-ε) 0 with h₀ | h₀
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h₀.trans (nonneg f 𝔡)⟩
  have lt:ENNReal.ofReal (x.rHEqSupp.toReal-ε) < x.rHEqSupp := (ENNReal.ofReal_lt_iff_lt_toReal h₀.le hx).2 (by linarith)
  obtain ⟨η, lt⟩ := lt_iSup_iff.1 lt
  obtain ⟨hη, lt⟩ := lt_iSup_iff.1 lt
  refine ⟨η, hη, fun f 𝔡 h opTgt => (ENNReal.ofReal_le_ofReal_iff (nonneg f 𝔡)).1 (lt.le.trans ?_)⟩
  exact iInf₂_le_of_le f 𝔡 (iInf_le _ ⟨h, (monEnd2.iffMonotone x (monEnd2.gen Λ f 𝔡 h) η).1 opTgt⟩)
/-- 选取δ满足ValH -/
theorem appEqRel {x y:monEnd2 Λ M} (le:y ≤ x) (hx:x.rHEqSupp ≠ ∞) (hy:y.rHEqSupp ≠ ∞) {ε:ℝ} (hε:0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, ValH x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, ValH y f 𝔟 ε := by
  obtain ⟨η, hη, env⟩ := toRealBd hx (ε := ε/3) (by positivity)
  have hδ:0 < min (ε/3) (η/2) := by positivity
  have δ₁ := min_le_left (ε/3) (η/2)
  have δ₂ := min_le_right (ε/3) (η/2)
  refine ⟨_, hδ, (latNeExcept hy hδ).mono fun f ⟨𝔟, hConstBd⟩ 𝔠 hMulRightApply => ?_⟩
  have both := addBd35 y (monEnd2.gen Λ f 𝔟 hConstBd.fin) x (monEnd2.gen Λ f 𝔠 hMulRightApply.fin)
  rw [sup_eq_right.2 le, inf_eq_left.2 le, ← monEnd2.gen2, ← monEnd2.gen8] at both
  have liftBd := hConstBd.opTgt
  have liftLePow := hMulRightApply.opTgt
  refine ⟨𝔟.degLeN 𝔠, fun _ => inf_le_right, hConstBd.fin.degLeN hMulRightApply.fin, ?_, ?_⟩
  · linarith [valNonneg8 x (monEnd2.gen Λ f (𝔟.algIndepAlg 𝔠) (hConstBd.fin.algIndepAlg hMulRightApply.fin))]
  · have join := env f _ (hConstBd.fin.algIndepAlg hMulRightApply.fin)
      (by linarith [valNonneg8 y (monEnd2.gen Λ f (𝔟.degLeN 𝔠) (hConstBd.fin.degLeN hMulRightApply.fin))])
    have sub := div_le_div_of_nonneg_right (SatF.drop hConstBd.fin hMulRightApply.fin ∅) (Λ.Q f).coe_nonneg
    rw [Finset.sum_empty, add_zero, add_div, add_div] at sub
    linarith [hConstBd.dg, hMulRightApply.dg]
/-- 有限集归纳证明monotoneVal -/
theorem monotoneVal (s:Finset (monEnd2 Λ M)) (chain:IsChain (· ≤ ·) (s:Set (monEnd2 Λ M))) (hs: ∀ x ∈ s, x.rHEqSupp ≠ ∞)
    {ε:ℝ} (hε:0 < ε): ∀ᶠ f in atTop, ∃ F:monEnd2 Λ M → SatF M, MonotoneOn F s ∧ ∀ x ∈ s, ValH x f (F x) ε := by
  classical
  induction s using Finset.induction_on_min_value (val:monEnd2 Λ M → ℝ) generalizing ε with
  | empty => exact .of_forall fun f => ⟨fun _ => SatF.const ⊤, monotoneOn_const, by simp⟩
  | insert y s hy low ih =>
    have hs': ∀ x ∈ s, x.rHEqSupp ≠ ∞ := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have fderivEqEval:IsChain (· ≤ ·) (s:Set (monEnd2 Λ M)) := chain.mono (by simp)
    have cmp: ∀ x ∈ insert y s, ∀ x' ∈ insert y s, val x ≤ val x' → x ≤ x' := fun x hx x' hx' h =>
      (chain.total hx hx').elim id fun h' => (aEqB3 h' h).ge
    obtain ⟨x, hx, le, least⟩: ∃ x:monEnd2 Λ M, x.rHEqSupp ≠ ∞ ∧ y ≤ x ∧ ∀ f δ (F:monEnd2 Λ M → SatF M), 0 ≤ δ →
        MonotoneOn F s → (∀ x ∈ s, ValH x f (F x) δ) → ∃ 𝔠, ValH x f 𝔠 δ ∧ ∀ x' ∈ s, 𝔠 ≤ F x' := by
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨monEnd2.coeffEqSupp Λ ⊤, by simp [monEnd2.valEqZero43], le_top.trans monEnd2.subEqTop4.ge,
          fun f δ F hδ _ _ => ⟨_, valMap3 f ⊤ hδ, by simp⟩⟩
      · obtain ⟨x, hx, min⟩ := s.exists_min_image val ne
        exact ⟨x, hs' x hx, cmp _ (by simp) _ (by simp [hx]) (low x hx), fun f δ F _ mono good =>
          ⟨F x, good x hx, fun x' hx' => mono hx hx' (cmp _ (by simp [hx]) _ (by simp [hx']) (min x' hx'))⟩⟩
    obtain ⟨δ, hδ, ext⟩ := appEqRel le hx (hs y (by simp)) hε
    filter_upwards [ext, ih fderivEqEval hs' (lt_min hδ hε)] with f ext ⟨F, mono, good⟩
    obtain ⟨𝔠, hMulRightApply, below⟩ := least f δ F hδ.le mono fun x hx => (good x hx).mono (min_le_left _ _)
    obtain ⟨𝔟, hIsChain, hConstBd⟩ := ext 𝔠 hMulRightApply
    have toLexE: ∀ x ∈ s, Function.update F y 𝔟 x = F x := fun x hx =>
      Function.update_of_ne (ne_of_mem_of_not_mem hx hy) _ _
    refine ⟨Function.update F y 𝔟, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact le_rfl
      · rw [toLexE b hb', Function.update_self]; exact hIsChain.trans (below b hb')
      · rw [hab.antisymm (cmp _ hb _ ha (low a ha'))]
      · rw [toLexE a ha', toLexE b hb']; exact mono ha' hb' hab
    · rcases Finset.mem_insert.1 ha with rfl | ha'
      · rwa [Function.update_self]
      · rw [toLexE a ha']; exact (good a ha').mono (min_le_right _ _)
omit [Infinite K] in
/-- 推出𝔟≤SatF.const⊤ -/
theorem constBd (𝔟:SatF M):𝔟 ≤ SatF.const ⊤ := fun e => le_top.trans (SatF.constEqTop e).ge
omit [Infinite K] in
/-- 推出SatF.const⊥≤𝔟 -/
theorem constBd2 (𝔟:SatF M):SatF.const ⊥ ≤ 𝔟 := fun e => (SatF.constEqBot2 e).le.trans bot_le
/-- 分类核对MonotoneOn条件 -/
theorem monotoneEqConst (s:Finset (monEnd2 Λ M)) (chain:IsChain (· ≤ ·) (s:Set (monEnd2 Λ M)))
    (hs: ∀ x ∈ s, x.rHEqSupp ≠ ∞) {ε:ℝ} (hε:0 < ε): ∀ᶠ f in atTop, ∃ F:monEnd2 Λ M → SatF M, MonotoneOn F s ∧
      (∀ x ∈ s, ValH x f (F x) ε) ∧ F ⊤ = SatF.const ⊤ ∧ F ⊥ = SatF.const ⊥ := by
  classical
  filter_upwards [monotoneVal s chain hs hε] with f ⟨F, mono, good⟩
  let G:monEnd2 Λ M → SatF M := fun x => if x = ⊤ ∨ x = ⊥ then SatF.const (x.1 OnePoint.infty) else F x
  have top:G ⊤ = SatF.const ⊤ := by simp [G, monEnd2.sMonEqTop]
  have bot:G ⊥ = SatF.const ⊥ := by simp [G, monEnd2.sMonEqBot]
  refine ⟨G, fun a ha b hb hab => ?_, fun a ha => ?_, top, bot⟩
  · by_cases hb':b = ⊤
    · rw [hb', top]; exact constBd _
    by_cases ha':a = ⊥
    · rw [ha', bot]; exact constBd2 _
    have h₁: ¬(a = ⊤ ∨ a = ⊥) := not_or.2 ⟨fun e => hb' (top_le_iff.1 (e ▸ hab)), ha'⟩
    have h₂: ¬(b = ⊤ ∨ b = ⊥) := not_or.2 ⟨hb', fun e => ha' (le_bot_iff.1 (e ▸ hab))⟩
    simpa only [G, ite_eq_right h₁, ite_eq_right h₂] using mono ha hb hab
  · by_cases h:a = ⊤ ∨ a = ⊥
    · rcases h with rfl | rfl
      · rw [top, ← monEnd2.subEqTop4]; exact valMap3 f ⊤ hε.le
      · rw [bot, ← monEnd2.subEqBot7]; exact valMap3 f ⊥ hε.le
    · simpa only [G, ite_eq_right h] using good a ha
end MonotoneReal
end BinFm
end APF
end
end

/- P.M81303 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace MonotoneReal
omit [Infinite K] in
/-- 双向比较证函数可积 -/
theorem intgGtStep4 (c:SaturatedFil M) (χ:SatF M → ℝ) (h₀:χ (SatF.const ⊥) = 0) :
    Integrable fun a => χ (c.step a)-if a ≤ 0 then χ (SatF.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact intgGtSub c.anti c.fin (fun a ha => (constBd _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (constBd2 _)) χ h₀
omit [Infinite K] in
/-- 证明c.step a可积 -/
theorem intgGtStep6 (c:SaturatedFil M):Integrable fun a => (c.step a).degree := by
  simpa [(SatF.constEqZero _).2] using intgGtStep4 c SatF.degree (SatF.constEqZero _).2
/-- 取二元型滤过中的阶梯值 -/
def rootConjecture4 (y:monEnd Λ M) (fin:(range y.step).Finite) (F:monEnd2 Λ M → SatF M) (mono:MonotoneOn F (range y.step))
    (deg: ∀ a, (F (y.step a)).HasDeg) (top:F ⊤ = SatF.const ⊤) (bot:F ⊥ = SatF.const ⊥):SaturatedFil M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := L2F.stepE19 fin a
    refine ⟨a-b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := L2F.exHxStep fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := L2F.exHxStep fin
    exact ⟨R+1, by rw [hR.high _ (lt_add_one _), bot]⟩
omit [Infinite K] in
/-- 用外延性求monEnd2.gen的值 -/
theorem sMonEnd8 {f:ℕ} {𝔟:SatF M} {S:M.Sub Unit} (e:𝔟 = SatF.const S) (h:𝔟.HasDeg) :
    monEnd2.gen Λ f 𝔟 h = monEnd2.coeffEqSupp Λ S := by
  subst e; exact Subtype.ext (sMonEnd7 f S h)
/-- 由单调性证最终满足和条件 -/
theorem distLeAdd34 {y:monEnd Λ M} (fin:(range y.step).Finite) (hy: ∀ a, (y.step a).rHEqSupp ≠ ∞) {ε:ℝ}
    (hε:0 < ε): ∀ᶠ f in atTop, ∃ c:SaturatedFil M, dist y (c.sMonEnd3 Λ f) ≤ ε ∧ c.rHEqSupp/Λ.Q f ≤ y.rHEqSupp+ε := by
  obtain ⟨R, hR⟩ := L2F.exHxStep fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩: ∃ δ > 0, 16*(R:ℝ)^2*δ ≤ ε^2 ∧ 2*R*δ ≤ ε := by
    have small: ∀ (C:ℝ) {e:ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0:ℝ), C*δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem: ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [monotoneEqConst fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := rootConjecture4 y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc:L2F.LowS (c.sMonEnd3 Λ f) R :=
    ⟨fun a ha => (sMonEnd8 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans monEnd2.subEqTop4,
      fun a ha => (sMonEnd8 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans monEnd2.subEqBot7⟩
  have opTgt: ∀ a, rkDist (y.step a) ((c.sMonEnd3 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).opTgt
  refine ⟨c, (L2F.distBd35 R.coe_nonneg hR hc (fun a => (relBd10 _ _).trans (opTgt a))
    fun a => (relBd10 _ _).trans ((supInfCommEq _ _).trans_le (opTgt a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have intCoeff: ∫ a, ((c.step a).degree/Λ.Q f-(y.step a).rHEqSupp.toReal) ≤ 2*R*δ :=
    hR.tailLeReal R.coe_nonneg fin (fun x => (F x).degree/Λ.Q f-x.rHEqSupp.toReal)
      (by simp [bot, (SatF.constEqZero _).2, bot7]) (by simp [top, (SatF.constEqZero _).2, sMonEqZero2])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((intgGtStep6 c).div_const _)
    (L2F.intgGtStep3 fin (fun S => S.rHEqSupp.toReal) (by simp [bot7]) (by simp [sMonEqZero2])), integral_div] at intCoeff
  rw [monEnd.rHEqSupp, matEqReal fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 intCoeff).trans (add_le_add_right δ₂ _)
/-- 最终满足距离条件 -/
theorem distBd134 (ξ:monEnd Λ M) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ f in atTop, ∃ c:SaturatedFil M, dist ξ (c.sMonEnd3 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, opTgt⟩ := exIsEval ξ (half_pos hε)
  filter_upwards [distLeAdd34 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.sMonEnd3 Λ f)]⟩
/-- 线性组合证最终满足和条件 -/
theorem distLeAdd24 {ξ:monEnd Λ M} (h:ξ.MatEnd) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ f in atTop, ∃ c:SaturatedFil M, dist ξ (c.sMonEnd3 Λ f) ≤ ε ∧ c.rHEqSupp/Λ.Q f ≤ ξ.rHEqSupp+ε := by
  obtain ⟨y, fin, hy, opTgt, le⟩ := rangeBd3 h (half_pos hε)
  filter_upwards [distLeAdd34 fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.sMonEnd3 Λ f)], by linarith⟩
end MonotoneReal
end BinFm
end APF
end
end

/- P.M41177 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 验证tendstoGtMat -/
private theorem tendstoGtMat (ξ η:monEnd Λ M) :
    Tendsto (fun s => cPair (ξ.rHBd s) (η.rHBd s)) cofinite (𝓝 (cPair ξ η)) :=
  L2F.tendstoGtMat8 (L' := M.Sub Unit) (l := cofinite) monEnd2.ev monEnd2.evalEqEval2 monEnd2.sMonEqTop
    (fun x y => monEnd2.tendstoGt2 x y) ξ η
namespace SaturatedFil
variable (c c':SaturatedFil M) (f:ℕ)
/-- 按定义，把rHBd化为c.fiber -/
theorem matUniqueEq (s:OnePoint K):(c.sMonEnd3 Λ f).rHBd s = c.fiber (homCoords (Λ.down f s)) := rfl
/-- 把cPair化为c.limCofinite -/
theorem mat123:cPair (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f) = c.limCofinite c' :=
  tendsto_nhds_unique (tendstoGtMat _ _)
    ((c.tendstoGtMat7 c').comp (Function.LeftInverse.injective (Λ.sId5 f)).tendsto_cofinite)
/-- 将monEnd.intSubr化为商 -/
theorem constEndEq (s:OnePoint K) (z:M.F) :
    monEnd.intSubr s z (c.sMonEnd3 Λ f) = c.intSubr (toZeroMat (Λ.down f s)) (Λ.Q f • z)/Λ.Q f := by
  have const: ∀ S, (SatF.const S).sMonMonomial Λ f s z = monEnd2.intSubr s z (monEnd2.coeffEqSupp Λ S) := fun S => by
    rw [← monEnd2.gen4 s z f _ (SatF.constEqZero S).1, MonotoneReal.sMonEnd8 rfl]
  have top:monEnd2.intSubr s z (⊤ : monEnd2 Λ M) = z.mom1 := by rw [← monEnd2.subEqTop4, monEnd2.mat50, L2F.top3]
  have step: ∀ a, monEnd2.intSubr s z ((c.sMonEnd3 Λ f).step a) = (c.step a).sMonMonomial Λ f s z := fun a =>
    monEnd2.gen4 s z f _ (c.deg a)
  have int := MonotoneReal.intgGtStep4 c (·.sMonMonomial Λ f s z) (by rw [const, monEnd2.mat50, L2F.botEqZero, matEqZero2])
  rw [const, monEnd2.subEqTop4] at int
  rw [monEnd.intSubr, L2F.deg2 (by simpa only [step] using int), SaturatedFil.intSubr, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
  have hQ:(Λ.Q f:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.starPos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, L2F.mul2, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, SatF.sMonMonomial]
/-- 改写合并MatEnd与商的条件 -/
theorem matRealLe:(c.sMonEnd3 Λ f).MatEnd ∧ (c.sMonEnd3 Λ f).rHEqSupp ≤ c.rHEqSupp/Λ.Q f := by
  have le:(c.sMonEnd3 Λ f).mat16 ≤ ENNReal.ofReal (c.rHEqSupp/Λ.Q f) := by
    rw [SaturatedFil.rHEqSupp, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((MonotoneReal.intgGtStep6 c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).valNonneg33 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => monEnd2.genLeReal f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.valNonneg33 (Λ.Q f).coe_nonneg) le⟩
end SaturatedFil
namespace monEnd
variable (ξ η:monEnd Λ M) (s:OnePoint K) (z z':M.F)
/-- 选取f控制距离 -/
theorem admEqRange {ε:ℝ} (hε:0 < ε) (f₀:ℕ) :
    ∃ f ≥ f₀, ∃ c c':SaturatedFil M, dist ξ (c.sMonEnd3 Λ f) ≤ ε ∧ dist η (c'.sMonEnd3 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((MonotoneReal.distBd134 ξ hε).and (MonotoneReal.distBd134 η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
/-- 选取f控制距离 -/
theorem distLeAdd15 (h:ξ.MatEnd) {ε:ℝ} (hε:0 < ε) (f₀:ℕ) :
    ∃ f ≥ f₀, ∃ c:SaturatedFil M, dist ξ (c.sMonEnd3 Λ f) ≤ ε ∧ c.rHEqSupp/Λ.Q f ≤ ξ.rHEqSupp+ε :=
  ((eventually_ge_atTop f₀).and (MonotoneReal.distLeAdd24 h hε)).exists
/-- 用liminf控制ξ.mat16 -/
theorem matLeLiminf (x:ℕ → monEnd Λ M) (h:Tendsto x atTop (𝓝 ξ)):ξ.mat16 ≤ liminf (fun n => (x n).mat16) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (MonotoneReal.lowerMat ξ c hc)).mono fun _ => le_of_lt)
/-- 推出(ξ.rHBd s).rankMes=ξ.rankMes -/
theorem arActNe2:(ξ.rHBd s).rankMes = ξ.rankMes := L2F.stepIdEq ..
/-- 推出radius (ξ.rHBd s)=radius ξ -/
theorem matMatEq:radius (ξ.rHBd s) = radius ξ := (L2F.mat18 _ _ _ ξ ξ).2
/-- 推出(a•ξ).rHBd s=a•ξ.rHBd s -/
theorem matMatIdEq (a:ℝ≥0):(a • ξ).rHBd s = a • ξ.rHBd s := L2F.lipschitzOneEq ..
/-- 用cPair控制cPair ξ η -/
theorem matBd5:cPair ξ η ≤ cPair (ξ.rHBd s) (η.rHBd s) := (L2F.mat18 _ _ _ ξ η).1
/-- 用dist ξ η控制距离 -/
theorem distBd21:dist (ξ.rHBd s) (η.rHBd s) ≤ dist ξ η :=
  ((L2F.lipschitzWithA (monEnd2.ev s) (monEnd2.evalEqEval2 s) (monEnd2.sMonEqTop s)).dist_le_mul ξ η).trans_eq (by simp)
/-- 验证tendstoGtMat -/
theorem tendstoGtMat:Tendsto (fun s => cPair (ξ.rHBd s) (η.rHBd s)) cofinite (𝓝 (cPair ξ η)) :=
  BinFm.tendstoGtMat ξ η
/-- 把rHBd化为APF.RMA.box -/
theorem antisymmBdEq2 (h:cPair (ξ.rHBd s) (η.rHBd s) ≤ cPair ξ η):rHBd (APF.RMA.box ξ η) s = (APF.RMA.box (ξ.rHBd s) (η.rHBd s)) :=
  L2F.distIdEq _ _ _ ξ η (h.antisymm (matBd5 ξ η s))
/-- 逐点得ξ=η -/
theorem sMonStepEq (h: ∀ s, ξ.rHBd s = η.rHBd s):ξ = η :=
  L2F.ext (funext fun a => monEnd2.ext fun s => congrArg (·.step a) (h s))
/-- 展开得(coeffEqSupp Λ z).rHBd s=z -/
theorem zId3:(coeffEqSupp Λ z).rHBd s = z := rfl
/-- 将cPair值化为cPair z z' -/
theorem mat67:cPair (coeffEqSupp Λ z) (coeffEqSupp Λ z') = cPair z z' := L2F.mat92 _ _ _ monEnd2.isGLBUniqueEq z z'
/-- 证明coeffEqSupp与数乘相容 -/
theorem matCongrEq (a:ℝ≥0):coeffEqSupp Λ (a • z) = a • coeffEqSupp Λ z := L2F.lipschitzOneEq ..
/-- 推出(coeffEqSupp Λ z).mat16=0 -/
theorem matEqZero9:(coeffEqSupp Λ z).mat16 = 0 := (lintegral_congr fun a => monEnd2.valEqZero43 (z.step a)).trans lintegral_zero
end monEnd
end BinFm
end APF
end
end

/- P.M27107 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
section Lattice
variable {L:Type*} [CRL L]
/-- 线性组合传递L2F.stepCan条件 -/
theorem matNonposMat2 {n n' z z':L2F L} (hn:L2F.IsOpp n n') (hz:L2F.IsOpp z z') (k:L2F.stepCan n n' z)
    (k':L2F.stepCan n n' z'):L2F.stepCan z z' n ∧ L2F.stepCan z z' n' := by
  have h₁ := (hn.sEqStep z).1 k
  have h₂ := (hn.sEqStep z').1 k'
  have h₃ := hz.matNonpos n
  have h₄ := hz.matNonpos n'
  rw [hz.sEqStep, hz.sEqStep]
  rw [matE z n, matE z n'] at h₁
  rw [matE z' n, matE z' n'] at h₂
  constructor <;> linarith
/-- 线性组合得val S≤val A+val B -/
theorem addBd375 {S A B:L} (h:S = A ⊔ B):val S ≤ val A+val B := by
  rw [h]
  linarith [RLat.val_sup_add_val_inf A B, CRL.padicNonneg (A ⊓ B)]
end Lattice
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
variable [Infinite K]
/-- 证val对交次可加 -/
theorem sMonBd22 (x:monEnd2 Λ M) {S A B:M.Sub Unit}
    (h: ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A)+val (x.1 t ⊓ B)) :
    val (x ⊓ monEnd2.coeffEqSupp Λ S) ≤ val (x ⊓ monEnd2.coeffEqSupp Λ A)+val (x ⊓ monEnd2.coeffEqSupp Λ B) :=
  le_of_tendsto_of_tendsto' (monEnd2.tendstoGt2 x (monEnd2.coeffEqSupp Λ S))
    ((monEnd2.tendstoGt2 x (monEnd2.coeffEqSupp Λ A)).add (monEnd2.tendstoGt2 x (monEnd2.coeffEqSupp Λ B))) h
namespace OneGen
variable {j:ℕ} {s:OnePoint K} {c:TSmul M} {F F':monEnd2 Λ M →o M.Sub Unit} (hF:OneGen j s c F)
include hF
/-- 用交与并展开F -/
theorem sMonEnd19 (x:monEnd2 Λ M) {S A B:M.Sub Unit} (hA:A ≤ S) (hB:B ≤ S) (hAB:Disjoint A B)
    (powEqMul:L2F.PairingsAt c.z c.z' A) (powEqMul2:L2F.PairingsAt c.z c.z' B) (h: ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ monEnd2.coeffEqSupp Λ S) = F (x ⊓ monEnd2.coeffEqSupp Λ A) ⊔ F (x ⊓ monEnd2.coeffEqSupp Λ B) :=
  CRL.supLeIndEq F.mono hF.val (inf_le_inf_left x fun _ => hA) (inf_le_inf_left x fun _ => hB)
    (sMonBd22 x fun t => addBd375 (h t))
    (hAB.mono (hF.aBd4 powEqMul inf_le_right) (hF.aBd4 powEqMul2 inf_le_right))
/-- 改写得L2F.PairingsAt n n' (F x) -/
theorem topHz {n n':M.F} (hn:L2F.IsOpp n n') (hz:L2F.stepCan n n' c.z) (hz':L2F.stepCan n n' c.z')
    {x:monEnd2 Λ M} (hx: ∀ t, L2F.PairingsAt n n' (x.1 t)):L2F.PairingsAt n n' (F x) := by
  obtain ⟨k, k'⟩ := matNonposMat2 hn c.topA hz hz'
  refine (hn.sEqStep2 _).2 fun a ha => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  have split := hF.sMonEnd19 x le_top le_top (hn.isComplMap ha).disjoint (k a) (k' (-a)) fun t => by
    rw [inf_top_eq]
    exact (hn.sEqStep2 _).1 (hx t) a ha
  rw [monEnd2.subEqTop4, inf_top_eq] at split
  exact split.trans_le (sup_le_sup (le_inf (F.mono inf_le_left) (hF.aBd4 (k a) inf_le_right))
    (le_inf (F.mono inf_le_left) (hF.aBd4 (k' (-a)) inf_le_right)))
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M67200 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace OfLeWith
/-- 改写证monEnd2.intSubr为零 -/
theorem sMonEqZero (s:OnePoint K) (z:M.F):monEnd2.intSubr s z (⊥ : monEnd2 Λ M) = 0 := by
  rw [← monEnd2.subEqBot7, monEnd2.mat50, L2F.botEqZero, matEqZero2]
/-- 将intSubr的顶元值化为mom1 -/
theorem sMonEnd2 (s:OnePoint K) (z:M.F):monEnd2.intSubr s z (⊤ : monEnd2 Λ M) = z.mom1 := by
  rw [← monEnd2.subEqTop4, monEnd2.mat50, L2F.top3]
/-- 核验二元型滤过中的intSubr -/
theorem sMonEnd (s:OnePoint K) (z:M.F) (x:monEnd2 Λ M):monEnd.intSubr s z (L2F.ofLatEl x) = monEnd2.intSubr s z x :=
  L2F.stepIocEq (sMonEqZero s z) x
/-- 将monEnd.intSubr化为积 -/
theorem mul37 (s:OnePoint K) (z:M.F) (a:ℝ≥0) (ξ:monEnd Λ M):monEnd.intSubr s z (a • ξ) = a*monEnd.intSubr s z ξ :=
  L2F.mul265 (sMonEqZero s z) a ξ
omit [Infinite K] in
/-- 用阶梯值定义stepFin -/
def stepFin (c:SaturatedFil M) (a:ℝ) (ha:0 < a):SaturatedFil M where
  step b := c.step (b/a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b/a)
    refine ⟨ε*a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b*a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b*a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
/-- 逐点，把sMonEnd3化为数乘 -/
theorem stepFinE (c:SaturatedFil M) {a:ℝ≥0} (ha:0 < a) (f:ℕ) :
    (stepFin c a ha).sMonEnd3 Λ f = a • c.sMonEnd3 Λ f :=
  L2F.ext (funext fun b => (L2F.stepBd ha.ne' (c.sMonEnd3 Λ f) b).symm)
omit [Infinite K] in
/-- 用阶梯值定义stepConst -/
def stepConst (𝔟:SatF M) (h:𝔟.HasDeg):SaturatedFil M where
  step a := if a ≤ 0 then SatF.const ⊤ else if a ≤ 1 then 𝔟 else SatF.const ⊥
  fin := (toFinite {SatF.const ⊤, 𝔟, SatF.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(SatF.constEqZero _).1, h, (SatF.constEqZero _).1]
  anti a b hab := by
    have top: ∀ 𝔠:SatF M, 𝔠 ≤ SatF.const ⊤ := fun 𝔠 e => le_top.trans (SatF.constEqTop e).ge
    have bot: ∀ 𝔠:SatF M, SatF.const ⊥ ≤ 𝔠 := fun 𝔠 e => (SatF.constEqBot2 e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a-1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩
/-- 逐点，把sMonEnd3化为L2F.ofLatEl -/
theorem stepEqEnd (𝔟:SatF M) (h:𝔟.HasDeg) (f:ℕ) :
    (stepConst 𝔟 h).sMonEnd3 Λ f = L2F.ofLatEl (monEnd2.gen Λ f 𝔟 h) := by
  refine monEnd.sMonStepEq _ _ fun s => L2F.ext (funext fun a => ?_)
  change SatF.fiber (if a ≤ 0 then SatF.const ⊤ else if a ≤ 1 then 𝔟 else SatF.const ⊥) _ =
    ((L2F.ofLatEl (monEnd2.gen Λ f 𝔟 h)).step a).1 s
  rw [L2F.stepEqBot2]
  split_ifs
  exacts [(SatF.constEqS ..).trans (monEnd2.sMonEqTop s).symm, rfl, (SatF.constEqS ..).trans (monEnd2.sMonEqBot s).symm]
variable (c c':SaturatedFil M) (f:ℕ) (s:OnePoint K) (z z':M.F)
omit [Infinite K] in
/-- 改写证行列式非零 -/
private theorem matNeZero3:(toZeroMat s).det ≠ 0 := by rw [matEqOne2]; exact one_ne_zero
omit [Infinite K] in
/-- 用Λ.Q f控制0:ℝ -/
private theorem starPos:(0:ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.starPos f)
/-- 将c.intSubr化为积 -/
private theorem sub13:c.intSubr (toZeroMat (Λ.down f s)) (Λ.Q f • z) = Λ.Q f*monEnd.intSubr s z (c.sMonEnd3 Λ f) := by
  rw [SaturatedFil.constEndEq, mul_div_cancel₀ _ (starPos f).ne']
/-- 由mat123推得matSqEq -/
private theorem matSqEq: √(c.limCofinite c) = radius (c.sMonEnd3 Λ f) := by
  rw [← SaturatedFil.mat123 (Λ := Λ) c c f, matEqPow, Real.sqrt_sq (valNN _)]
/-- 把c.matStep化为距离 -/
private theorem dist122:c.matStep c' = dist (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f) := by
  rw [SaturatedFil.matStep, ← SaturatedFil.mat123 (Λ := Λ) c c f, ← SaturatedFil.mat123 (Λ := Λ) c' c' f,
    ← SaturatedFil.mat123 (Λ := Λ) c c' f, matEqPow, matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg]
/-- 逐点，把c.fiber化为rHBd -/
private theorem negOneNegNeZeroEq:c.fiber (oneMat (toZeroMat (Λ.down f s))) = (c.sMonEnd3 Λ f).rHBd s := by
  rw [SaturatedFil.matUniqueEq]
  rcases oneNegEqZeroEq (Λ.down f s) with e | e
  · rw [e]
  · refine L2F.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).matMatIdEq _ (neg_ne_zero.2 one_ne_zero)
/-- 由comp_def推得tendstoGtMat22 -/
private theorem tendstoGtMat22 :
    Tendsto (fun v:OnePoint K => cPair z (c.fiber (homCoords v))) cofinite (𝓝 (cPair (monEnd.coeffEqSupp Λ z) (c.sMonEnd3 Λ f))) := by
  have := (monEnd.tendstoGtMat (monEnd.coeffEqSupp Λ z) (c.sMonEnd3 Λ f)).comp
    (Function.LeftInverse.injective (Λ.sId7 f)).tendsto_cofinite
  simpa only [Function.comp_def, monEnd.zId3, SaturatedFil.matUniqueEq, Λ.sId7] using this
/-- 用monEnd.intSubr控制和 -/
theorem piIccLe:monEnd.intSubr s z (c.sMonEnd3 Λ f)+cPair (monEnd.coeffEqSupp Λ z') (c.sMonEnd3 Λ f) ≤ monEnd.intSubr s (APF.RMA.box z z') (c.sMonEnd3 Λ f) := by
  have := c.addBd8 (matNeZero3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') (tendstoGtMat22 (Λ := Λ) c f _)
  rw [← boxE, sub13, sub13, monEnd.matCongrEq, mat4, ← mul_add] at this
  exact le_of_mul_le_mul_left this (starPos f)
/-- 用cPair控制monEnd.intSubr -/
theorem matBd46:monEnd.intSubr s z (c.sMonEnd3 Λ f) ≤ cPair z ((c.sMonEnd3 Λ f).rHBd s) := by
  have := c.matBd3 (matNeZero3 (Λ.down f s)) (Λ.Q f • z)
  rw [sub13, negOneNegNeZeroEq, mat4] at this
  exact le_of_mul_le_mul_left this (starPos f)
/-- 用积控制差 -/
theorem subLeDist14:(monEnd.intSubr s z (c.sMonEnd3 Λ f)-monEnd.intSubr s z' (c.sMonEnd3 Λ f)) -
    (monEnd.intSubr s z (c'.sMonEnd3 Λ f)-monEnd.intSubr s z' (c'.sMonEnd3 Λ f)) ≤ dist z z'*dist (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f) := by
  have := c.subLeDist7 (matNeZero3 (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [sub13, sub13, sub13, sub13, RMA.distE, dist122 (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (starPos f)
/-- 用积控制差 -/
theorem subLeDist17:monEnd.intSubr s z (c.sMonEnd3 Λ f)-monEnd.intSubr s z' (c.sMonEnd3 Λ f) ≤ dist z z'*radius (c.sMonEnd3 Λ f) := by
  have := c.subLeDist (matNeZero3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [sub13, sub13, RMA.distE, matSqEq (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (starPos f)
/-- 由isoClEq推得subLeftCommGt -/
theorem subLeftCommGt:IsGeodesicallyConcave fun z => monEnd.intSubr s z (c.sMonEnd3 Λ f) := fun z z' t ht => by
  have := c.leConstMul (matNeZero3 (Λ.down f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← RMA.isoClEq _ _ _ ht, sub13, sub13, sub13, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (starPos f)
/-- 环化简估计差的上界 -/
theorem matLeSub3:cPair (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f) - √(dist z z'^2+radius (c.sMonEnd3 Λ f)^2 -
    2*(monEnd.intSubr s z' (c.sMonEnd3 Λ f)-monEnd.intSubr s z (c.sMonEnd3 Λ f)))*radius (c'.sMonEnd3 Λ f) ≤
      monEnd.intSubr s z' (c'.sMonEnd3 Λ f)-monEnd.intSubr s z (c'.sMonEnd3 Λ f) := by
  have := (stepFin c (Λ.Q f) (Λ.starPos f)).matLeGam (matNeZero3 (Λ.down f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [sub13, sub13, sub13, sub13, matSqEq (Λ := Λ) c' f, ← SaturatedFil.mat123 (Λ := Λ) _ _ f,
    ← SaturatedFil.mat123 (Λ := Λ) _ _ f, stepFinE c (Λ.starPos f), mul37, mul37, matEqPow, val3,
    mat4, RMA.distE] at this
  have root: ∀ d n u v:ℝ, √((Λ.Q f*d)^2+(Λ.Q f*n)^2-2*(Λ.Q f*(Λ.Q f*u)-Λ.Q f*(Λ.Q f*v))) =
      Λ.Q f * √(d^2+n^2-2*(u-v)) := fun d n u v => by
    rw [← Real.sqrt_sq (starPos (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (starPos f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (starPos f)
end OfLeWith
end BinFm
end APF
end
end

/- P.M58672 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace OfLeWith
variable (ξ η:monEnd Λ M) (s:OnePoint K) (z z':M.F) (x:monEnd2 Λ M)
section Density
/-- 为monEnd2 Λ M给出MetricSpace -/
local instance instMetricSpaceSubmonEnd:MetricSpace (monEnd2 Λ M) := RLat.metSpace
/-- 化简证F连续 -/
private theorem cont37 {Y:Type*} [PseudoMetricSpace Y] {F:monEnd2 Λ M → Y} (C:ℝ)
    (h: ∀ x y, dist (F x) (F y) ≤ C * √(rkDist x y)):Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim:Tendsto (fun x => rkDist x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C
/-- monEnd2.intSubr连续 -/
private theorem contEnd:Continuous (monEnd2.intSubr s z:monEnd2 Λ M → ℝ) := cont37 (radius z) fun x y =>
  abs_sub_le_iff.2 ⟨monEnd2.subLeMat s z x y, supInfCommEq x y ▸ monEnd2.subLeMat s z y x⟩
/-- 改写证L2F.ofLatEl连续 -/
private theorem contEnd2:Continuous (L2F.ofLatEl:monEnd2 Λ M → monEnd Λ M) := cont37 1 fun x y => by
  rw [← L2F.dist19, Real.sqrt_sq dist_nonneg, one_mul]
/-- 二元型滤过中有F x≤G x -/
private theorem clLeSubsetLe {F G:monEnd2 Λ M → ℝ} (hF:Continuous F) (hG:Continuous G)
    (h: ∀ x f (c:SaturatedFil M), c.sMonEnd3 Λ f = L2F.ofLatEl x → F x ≤ G x) (x:monEnd2 Λ M):F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, opTgt, -⟩ := monEnd2.genBd4 x x (half_pos hε)
  exact ⟨_, h _ f _ (stepEqEnd 𝔟 fin f), opTgt.trans_lt (half_lt_self hε)⟩
/-- 用monEnd2.intSubr控制cPair -/
theorem matLeEnd3:cPair (L2F.ofLatEl x) (monEnd.coeffEqSupp Λ z) ≤ monEnd2.intSubr s z x := by
  refine clLeSubsetLe (contGtMat.comp (contEnd2.prodMk continuous_const)) (contEnd s z)
    (fun x f c e => ?_) x
  have := piIccLe (Λ := Λ) c f s 0 z
  rwa [e, xIdL, sMonEnd, sMonEnd, monEnd2.isConstructibleIdeal, zero_add, matE] at this
/-- 用cPair控制monEnd2.intSubr -/
theorem sMonLeMat4:monEnd2.intSubr s z x ≤ cPair (L2F.ofLatEl (x.1 s)) z := by
  have fib: ∀ x:monEnd2 Λ M, monEnd.rHBd (L2F.ofLatEl x) s = L2F.ofLatEl (x.1 s) := fun x => L2F.stepIteEq ..
  have cont:Continuous fun x:monEnd2 Λ M => monEnd.rHBd (L2F.ofLatEl x) s :=
    (L2F.lipschitzWithA (monEnd2.ev s) (monEnd2.evalEqEval2 s) (monEnd2.sMonEqTop s)).continuous.comp contEnd2
  rw [← fib]
  refine clLeSubsetLe (contEnd s z) (contGtMat.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := matBd46 (Λ := Λ) c f s z
  rwa [e, sMonEnd, matE] at this
/-- 用积控制差 -/
theorem sMonLeDist:monEnd2.intSubr s z x-monEnd2.intSubr s z' x ≤ dist z z'*radius (L2F.ofLatEl x) := by
  refine clLeSubsetLe ((contEnd s z).sub (contEnd s z'))
    ((contEnd2.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := subLeDist17 (Λ := Λ) c f s z z'
  rwa [e, sMonEnd, sMonEnd] at this
end Density
/-- 线性组合证函数连续 -/
theorem contGtEnd:Continuous fun z:M.F => monEnd2.intSubr s z x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2F.ofLatEl x)) fun z z' => ?_).continuous
  linarith [sMonLeDist s z z' x]
/-- 证明ξ.step a可测 -/
theorem msGtStep:Measurable fun a => monEnd2.intSubr s z (ξ.step a) := by
  have botBotGt: ∀ {y y':M.F}, y ≤ y' → Measurable fun a => monEnd2.intSubr s y' (ξ.step a)-monEnd2.intSubr s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [monEnd2.subBd11 s (ξ.anti hab) h]
  simpa [monEnd2.isConstructibleIdeal] using (botBotGt (le_sup_right:0 ≤ z ⊔ 0)).fun_sub (botBotGt (le_sup_left:z ≤ z ⊔ 0))
/-- 化简证L2F.step9可积 -/
theorem intgStep2:Integrable (L2F.step9 (monEnd2.intSubr s z) ξ) := by
  refine L2F.intgStep (msGtStep ξ s z) ?_ ?_
    fun a => ⟨matLeEnd3 s z _, sMonLeMat4 s z _⟩
  · simpa only [sMonEnd2, monEnd.coeffEqSupp, L2F.msSndEq] using L2F.intgGtStep2 ξ (monEnd.coeffEqSupp Λ z)
  · simpa only [sMonEnd2] using! L2F.intgGtStep2 (ξ.rHBd s) z
/-- 分类估计绝对值的上界 -/
private theorem stepEnd {z₁ z z₂:M.F} (h₁:z₁ ≤ z) (h₂:z ≤ z₂) (a:ℝ) :
    |L2F.step9 (monEnd2.intSubr s z) ξ a| ≤ |L2F.step9 (monEnd2.intSubr s z₁) ξ a| + |L2F.step9 (monEnd2.intSubr s z₂) ξ a| := by
  simp only [L2F.step9]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [monEnd2.subBd11 s (le_top:ξ.step a ≤ ⊤) h₂]
    · linarith [monEnd2.subBd11 s (le_top:ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [sMonEqZero] using monEnd2.subBd11 s (bot_le: ⊥ ≤ ξ.step a) h₁
    · simpa only [sMonEqZero] using monEnd2.subBd11 s (bot_le: ⊥ ≤ ξ.step a) h₂
/-- 由intSubr推得tendstoGtTop13 -/
theorem tendstoGtTop13:Tendsto (fun A:ℝ≥0 => monEnd.intSubr s (z.truncate A) ξ) atTop (𝓝 (monEnd.intSubr s z ξ)) := by
  simp only [monEnd.intSubr, L2F.step30 (intgStep2 ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (intgStep2 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => stepEnd ξ s (z.iccMem6 A).1 (z.iccMem6 A).2 a)
    ((intgStep2 ξ s _).abs.add (intgStep2 ξ s _).abs) (.of_forall fun a => ?_)
  have lim: ∀ x:monEnd2 Λ M, Tendsto (fun A:ℝ≥0 => monEnd2.intSubr s (z.truncate A) x) atTop (𝓝 (monEnd2.intSubr s z x)) := fun x =>
    ((contGtEnd s x).tendsto z).comp z.tendstoGeTop
  simp only [L2F.step9]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]
/-- 以乘R的积约束两项之差 -/
private theorem sMonConst {R:ℝ} (hz:z.LowS R) (x y:monEnd2 Λ M) (h:y ≤ x) :
    |monEnd2.intSubr s z x-monEnd2.intSubr s z y| ≤ R*(val x-val y) := by
  have const: ∀ c (x:monEnd2 Λ M), monEnd2.intSubr s (L2F.const c:M.F) x = c*val x := fun c x => by
    rw [← L2F.natAbsEqConst, monEnd2.natAbsEqAdd2, monEnd2.isConstructibleIdeal, zero_add]
  have low := monEnd2.subBd11 s h (z := L2F.const (-R)) (z' := z) fun a => by
    rw [L2F.constEqBot]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := monEnd2.subBd11 s h (z := z) (z' := L2F.const R) fun a => by
    rw [L2F.constEqBot]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith
/-- monEnd.intSubr连续 -/
theorem cont16 (A:ℝ≥0):Continuous (monEnd.intSubr s (z.truncate A):monEnd Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(totalRank (monEnd2 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (L2F.subLeDist25 A.coe_nonneg
    (subLeMul3 (sMonConst s _ (z.lowEqLeft A))) (intgStep2 ξ s _) (intgStep2 η s _))
end OfLeWith
end BinFm
end APF
end
end

/- P.M41269 -/
section
open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace OfLeWith
/-- 推出F ξ η≤G ξ η -/
theorem clLeSubsetLe2 {F G:monEnd Λ M → monEnd Λ M → ℝ} (hF:Continuous fun p:monEnd Λ M × monEnd Λ M => F p.1 p.2)
    (hG:Continuous fun p:monEnd Λ M × monEnd Λ M => G p.1 p.2)
    (h: ∀ f (c c':SaturatedFil M), F (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f) ≤ G (c.sMonEnd3 Λ f) (c'.sMonEnd3 Λ f)) (ξ η:monEnd Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', opTgt, valuationIff_2⟩ := monEnd.admEqRange ξ η (half_pos hε) 0
  exact ⟨(c.sMonEnd3 Λ f, c'.sMonEnd3 Λ f), h f c c', (max_le opTgt valuationIff_2).trans_lt (half_lt_self hε)⟩
/-- 二元型滤过中有F ξ≤G ξ -/
theorem contFstLe {F G:monEnd Λ M → ℝ} (hF:Continuous F) (hG:Continuous G)
    (h: ∀ f (c:SaturatedFil M), F (c.sMonEnd3 Λ f) ≤ G (c.sMonEnd3 Λ f)) (ξ:monEnd Λ M):F ξ ≤ G ξ :=
  clLeSubsetLe2 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ
variable (ξ η:monEnd Λ M) (s:OnePoint K) (z z':M.F)
/-- 化简证monEnd.intSubr为零 -/
theorem valEqZero29:monEnd.intSubr s (0:M.F) ξ = 0 := by simp [monEnd.intSubr, L2F.integratedDeg, monEnd2.isConstructibleIdeal]
/-- 用积控制差 -/
theorem subLeDist5:monEnd.intSubr s z ξ-monEnd.intSubr s z η ≤ radius z*dist ξ η := by
  have clip: ∀ A:ℝ≥0, monEnd.intSubr s (z.truncate A) ξ-monEnd.intSubr s (z.truncate A) η ≤ dist (z.truncate A) 0*dist ξ η := fun A =>
    clLeSubsetLe2 (F := fun ξ η => monEnd.intSubr s (z.truncate A) ξ-monEnd.intSubr s (z.truncate A) η)
      (G := fun ξ η => dist (z.truncate A) 0*dist ξ η)
      (((cont16 s z A).comp continuous_fst).sub ((cont16 s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [valEqZero29, sub_zero] using subLeDist14 c c' f s (z.truncate A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendstoGtTop13 ξ s z).sub (tendstoGtTop13 η s z))
    ((z.tendstoGeTop.dist tendsto_const_nhds).mul_const _) clip
/-- monEnd.intSubr连续 -/
theorem cont8:Continuous (monEnd.intSubr s z:monEnd Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (radius z) fun ξ η => sub_le_iff_le_add'.1 (subLeDist5 ξ η s z)).continuous
/-- 二元型滤过中函数连续 -/
theorem contGt7:Continuous fun ξ:monEnd Λ M => ξ.rHBd s :=
  (LipschitzWith.mk_one fun ξ η => monEnd.distBd21 ξ η s).continuous
end OfLeWith
end BinFm
end APF
end
end

/- P.M77331 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd
variable (ξ η:monEnd Λ M) (s:OnePoint K) (z z':M.F)
/-- 将intSubr值化为cPair z z' -/
theorem mat50:intSubr s z (coeffEqSupp Λ z') = cPair z z' := by
  rw [intSubr, coeffEqSupp, L2F.ioiDeg, matE, L2F.degTopGt]
  exact congrArg (L2F.integratedDeg · z') (funext fun S => monEnd2.mat50 s z S)
/-- 二元型滤过中intSubr为零 -/
theorem valEqZero29:intSubr s (0:M.F) ξ = 0 := OfLeWith.valEqZero29 ξ s
/-- 二元型滤过中intSubr为零 -/
theorem valEqZero801:intSubr s z (0:monEnd Λ M) = 0 := L2F.ioiEqZero (OfLeWith.sMonEqZero s z)
/-- 将intSubr化为积 -/
theorem mul37 (a:ℝ≥0):intSubr s z (a • ξ) = a*intSubr s z ξ := OfLeWith.mul37 s z a ξ
/-- 推出mat16 (a•ξ)=a*ξ.mat16 -/
theorem mat64 (a:ℝ≥0):mat16 (a • ξ) = a*ξ.mat16 :=
  L2F.step48 (monEnd2.subEqBot7 (Λ := Λ) (M := M) ▸ monEnd2.valEqZero43 ⊥) (monEnd2.subEqTop4 (Λ := Λ) (M := M) ▸ monEnd2.valEqZero43 ⊤) a ξ
/-- 用积控制差 -/
theorem subLeDist5:intSubr s z ξ-intSubr s z η ≤ radius z*dist ξ η := OfLeWith.subLeDist5 ξ η s z
/-- 用intSubr控制和 -/
theorem addBd8:intSubr s z ξ+cPair (coeffEqSupp Λ z') ξ ≤ intSubr s (APF.RMA.box z z') ξ :=
  OfLeWith.contFstLe (F := fun ξ => intSubr s z ξ+cPair (coeffEqSupp Λ z') ξ) (by unfold cPair radius; have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop)
    (fun f c => OfLeWith.piIccLe c f s z z') ξ
/-- 用cPair控制intSubr -/
theorem matBd3:intSubr s z ξ ≤ cPair z (ξ.rHBd s) :=
  OfLeWith.contFstLe (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (contGtMat.comp (continuous_const.prodMk (OfLeWith.contGt7 s)))
    (fun f c => OfLeWith.matBd46 c f s z) ξ
/-- 用积控制差 -/
theorem subLeDist7:(intSubr s z ξ-intSubr s z' ξ)-(intSubr s z η-intSubr s z' η) ≤ dist z z'*dist ξ η :=
  OfLeWith.clLeSubsetLe2 (F := fun ξ η => (intSubr s z ξ-intSubr s z' ξ)-(intSubr s z η-intSubr s z' η))
    (G := fun ξ η => dist z z'*dist ξ η) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (fun f c c' => OfLeWith.subLeDist14 c c' f s z z') ξ η
/-- 用积控制差 -/
theorem subLeDist:intSubr s z ξ-intSubr s z' ξ ≤ dist z z'*radius ξ := by
  simpa only [valEqZero801, sub_zero, radius] using subLeDist7 ξ 0 s z z'
/-- 验证leConstMul -/
theorem leConstMul:IsGeodesicallyConcave fun z => intSubr s z ξ := fun z z' t ht =>
  OfLeWith.contFstLe (F := fun ξ => (1-t)*intSubr s z ξ+t*intSubr s z' ξ) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop)
    (fun f c => OfLeWith.subLeftCommGt c f s z z' t ht) ξ
/-- 展开估计差的上界 -/
theorem matLeSub:cPair ξ η - √(dist z z'^2+radius ξ^2-2*(intSubr s z' ξ-intSubr s z ξ))*radius η ≤
    intSubr s z' η-intSubr s z η :=
  OfLeWith.clLeSubsetLe2
    (F := fun ξ η => cPair ξ η - √(dist z z'^2+radius ξ^2-2*(intSubr s z' ξ-intSubr s z ξ))*radius η)
    (G := fun _ η => intSubr s z' η-intSubr s z η) (by unfold cPair radius; have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop) (by have hc : ∀ w:M.F, Continuous (intSubr s w : monEnd Λ M → ℝ) := fun w => OfLeWith.cont8 s w; fun_prop)
    (fun f c c' => OfLeWith.matLeSub3 c c' f s z z') ξ η
/-- 线性组合估计积的上界 -/
theorem matLeGam (h:dist z z'*radius ξ ≤ intSubr s z' ξ-intSubr s z ξ) :
    dist z z'*cPair ξ η ≤ radius ξ*(intSubr s z' η-intSubr s z η) := by
  rcases (valNN ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, iffEqZeroDist.1 h₀.symm, matEqZero2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩: ∃ a:ℝ≥0, dist z z' = a*radius ξ :=
    ⟨⟨dist z z'/radius ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := matLeSub (a • ξ) η s z z'
  rw [mul37, mul37, val3, mat4, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
  (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
/-- 按定义，把rHBd化为FMS.mapF -/
theorem app5:(ξ.hom φ hφ).rHBd s = FMS.mapF φ hφ (ξ.rHBd s) := rfl
/-- 逐点证映射后intSubr不变 -/
theorem monotoneZeroLeOneEq:intSubr s (FMS.mapF φ hφ z) (ξ.hom φ hφ) = intSubr s z ξ := by
  rw [intSubr, hom, L2F.ioiDeg, funext (monEnd2.monotoneZeroLeOneEq φ hφ s z), intSubr]
end
/-- 按定义，将rHBd写作ξ.rHBd值 -/
theorem algEqAdd [DecidableEq K] (γ:GL (Fin 2) K):(ξ.algMap7 γ).rHBd s = ξ.rHBd (γ • s) := rfl
/-- 构造cPair所需见证 -/
theorem matE137 [DecidableEq K] (γ:GL (Fin 2) K):cPair (ξ.algMap7 γ) (η.algMap7 γ) = cPair ξ η ∧ (ξ.algMap7 γ).mat16 = ξ.mat16 ∧
    intSubr s z (ξ.algMap7 γ) = intSubr (γ • s) z ξ :=
  ⟨L2F.mat92 _ _ _ (monEnd2.algMap7 γ).map_inf ξ η, lintegral_congr fun a => monEnd2.algMap103 γ (ξ.step a),
    (L2F.ioiDeg ..).trans (congrArg (L2F.integratedDeg · ξ) (funext (monEnd2.algMap34 γ s z)))⟩
/-- 按定义求ξ.valBd3.rHBd的值 -/
theorem valBd15:ξ.valBd3.rHBd s = ξ.rHBd (Λ.up 1 s) := rfl
/-- 验证积满足cPair -/
theorem mat252:cPair ξ.valBd3 η.valBd3 = cPair ξ η ∧ ξ.valBd3.mat16 = Λ.q*ξ.mat16 ∧
    intSubr s ((Λ.q:ℝ≥0) • z) ξ.valBd3 = Λ.q*intSubr (Λ.up 1 s) z ξ :=
  ⟨L2F.mat92 _ _ _ (monEnd2.valBd3 (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => monEnd2.valEqMul2 (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (L2F.ioiDeg ..).trans ((congrArg (L2F.integratedDeg · ξ) (funext (monEnd2.valBdEqMul s z))).trans
      (L2F.mul135 ..))⟩
/-- 验证二元型滤过的cPair -/
theorem mat322 {N:FMS.{0} K} (d:FMS.LaxHom M N) :
    cPair ξ η ≤ cPair (ξ.valPolyLe d) (η.valPolyLe d) ∧ radius (ξ.valPolyLe d) = radius ξ := L2F.mat18 _ _ _ ξ η
end monEnd
end BinFm
end APF
end
end

/- P.M64527 -/
section
open Finset Filter Topology
namespace APF
section
variable {P Z Ω:Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F:TensVal P} {O:MemMaxMax} {w:Ω → ℝ} {σ:Ω → Z → P} {X:P → Type} [∀ p, Fintype (X p)]
  {ι:Type} [Fintype ι] [DecidableEq ι] {W:ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]
/-- 选取G满足G.distLeAdd -/
theorem TensVal.distLeAdd.comapSm97 (hF:F.distLeAdd O) (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) (σ:Ω → Z → P) :
    ∃ G:TensVal (P ⊕ Z), G.distLeAdd O ∧ G.comapSm Sum.inl = F ∧
      ∀ x:LabTens (P ⊕ Z), G.val x ≤ ∑ ω, w ω*(F.comapSm (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact SubInt.IndepH.comapSm20 ⟨O, F, w, σ, hF, hw, hw1⟩
end
/-- 选取G满足G.distLeAdd -/
theorem TensVal.comapSm40 {P Z Ω:Type} [Fintype Ω] (F:TensVal P) (O:MemMaxMax) (hF:F.distLeAdd O) (w:Ω → ℝ)
    (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) (σ:Ω → Z → P) :
    ∃ G:TensVal (P ⊕ Z), G.distLeAdd O ∧ G.comapSm Sum.inl = F ∧
      ∀ x:LabTens (P ⊕ Z), G.val x ≤ ∑ ω, w ω*(F.comapSm (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (SpaceAt.comapSm33 F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin:SpaceAt.ComapInlRight w fun G => G.distLeAdd O :=
    ⟨fun f h => TensVal.distLeAdd.comapSm h f, fun F σ h => TensVal.distLeAdd.comapSm97 h hw hw1 σ⟩
  exact (fin.comapSmId7 F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩
end APF
end
