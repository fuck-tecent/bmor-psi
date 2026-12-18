import Conjectures.Goldbach.AlreadRationalRadical.FiniteCoordinateEncoding

/-! 以局部亏损控制整数矩阵约化前后的秩距离，并建立直和的次数公式。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M18843 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 取函数hMap_5作上确界 -/
theorem CSys.contGtOver (T:CSys) {𝔏:Type} [CRL 𝔏] (hm:totalRank 𝔏 = 1) (grpOver:𝔏 →o T.toSMS.Sub Unit)
    (pure: ∀ S, T.IsPure (grpOver S)) (hGrpOver4: ∀ S, T.locRank (grpOver S) = val S) :
    ∃ hMap_5:L2F 𝔏 → T.toLatSys.X, Continuous hMap_5 ∧ ∀ y:L2F 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β:ℝ => T.scale (-β) (grpOver (y.step β))) (hMap_5 y).pt.1 :=
  CSys.ClCmp.contGtOver ⟨hm, grpOver, pure, hGrpOver4⟩
/-- GeoPlace含T及realize -/
structure GeoPlace (𝔏:Type) [CRL 𝔏] where
  T:CSys
  totalRank_eq_one:totalRank 𝔏 = 1
  realize:𝔏 →o T.toSMS.Sub Unit
  pure: ∀ S, T.IsPure (realize S)
  rank_realize: ∀ S, T.locRank (realize S) = val S
  B:Set T.toLatSys.X
  closedConvex:ClNonemp B
  realizeFiltration:L2F 𝔏 → T.toLatSys.X
  realizeFiltration_mem: ∀ y, realizeFiltration y ∈ B
  continuous_realizeFiltration:Continuous realizeFiltration
  isLUB_realizeFilt: ∀ y:L2F 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β:ℝ => T.scale (-β) (realize (y.step β))) (realizeFiltration y).pt.1
namespace GeoPlace
variable {𝔏:Type} [CRL 𝔏] (v:GeoPlace 𝔏)
/-- 通过logIdx构造intE -/
def intE (n:v.T.toLatSys.X):ℝ := v.T.toLatSys.logIdx n.pt.1
/-- 定义isUnitIffEval -/
def isUnitIffEval (y:L2F 𝔏):v.T.toLatSys.X := v.realizeFiltration y.negShift
/-- 由limTop构造b -/
def b (y:L2F 𝔏) (n:v.T.toLatSys.X):ℝ := limTop (fun ξ:ℝ≥0 => v.isUnitIffEval (ξ • y)) n
open CSys.ClCmp
/-- 组合ClCmp数据得到pre -/
private def pre:v.T.ClCmp 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
/-- 验证阶梯值满足v.pre.RangeStep3 -/
private theorem preStep {y:L2F 𝔏} (hy:(Set.range y.step).Finite):v.pre.RangeStep3 y.step (v.realizeFiltration y).pt.1 :=
  v.isLUB_realizeFilt y hy
/-- 高斯模型中有f y=g y -/
private theorem extRangeEq {Y:Type} [MetricSpace Y] {f g:L2F 𝔏 → Y} (hf:Continuous f) (hg:Continuous g)
    (h: ∀ y:L2F 𝔏, (Set.range y.step).Finite → f y = g y) (y:L2F 𝔏):f y = g y :=
  congrFun (hf.ext_on L2F.dnsRange hg h) y
/-- 推出LipschitzWith 1 f -/
private theorem denseLip {X Y : Type} [MetricSpace X] [MetricSpace Y] {D : Set X} {f : X → Y}
    (hd : Dense D) (hf : Continuous f) (h : ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) ≤ dist x y) :
    LipschitzWith 1 f := by
  refine LipschitzWith.mk_one fun x y => ?_
  have closed : IsClosed {p : X × X | dist (f p.1) (f p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((hf.comp continuous_fst).dist (hf.comp continuous_snd)) continuous_dist
  exact closure_minimal (s := D ×ˢ D) (fun q hq => h _ hq.1 _ hq.2) closed (hd.prod hd (x,y))
set_option maxHeartbeats 800000 in
/-- 验证高斯模型的LipschitzWith -/
theorem lipschitzWith5:LipschitzWith 1 v.realizeFiltration := by
  refine denseLip L2F.dnsRange v.continuous_realizeFiltration ?_
  intro y hy z hz
  exact (v.preStep hy).filterLeDist (v.preStep hz) (L2F.stepA2 hy) (L2F.stepA2 hz)
/-- 将intE值化为y.mom1 -/
theorem intE8 (y:L2F 𝔏):v.intE (v.realizeFiltration y) = y.mom1 :=
  extRangeEq (L2Pt.contInt.comp v.continuous_realizeFiltration) L2F.cont7 (fun _ hz =>
    ((v.preStep hz).intE (L2F.stepA2 hz)).trans (L2F.stepA2 hz).addEqRange.symm) y
/-- 把pt化为缩放 -/
theorem natAbs10 (y:L2F 𝔏) (c:ℝ):(v.realizeFiltration (y.shift c)).pt.1 = v.T.scale (-c) (v.realizeFiltration y).pt.1 := by
  have iso:Isometry (L2Pt.shift c:v.T.toLatSys.X → _) := Isometry.of_dist_eq (L2Pt.dist67 c)
  have e:v.realizeFiltration (y.shift c) = (v.realizeFiltration y).shift c := by
    refine extRangeEq (v.continuous_realizeFiltration.comp (L2F.isoGtAbs c).continuous) (iso.continuous.comp v.continuous_realizeFiltration)
      (fun z hz => fEqG11 ?_) y
    exact ((v.preStep (L2F.rangeAbs hz c)).unique ((v.preStep hz).rkEqSm (L2F.stepA2 hz) c)).trans
      (shift7 c _).symm
  rw [e, L2Pt.shiftE2, shift7]
/-- 把pt化为缩放 -/
theorem negNegStepEq (y:L2F 𝔏):(v.isUnitIffEval y).pt.1 = v.T.scale y.mom1 (v.realizeFiltration y).pt.1 := by
  rw [isUnitIffEval, L2F.negShift, natAbs10, neg_neg]
/-- 推出v.realizeFiltration 0=L2Pt.o -/
private theorem preStepEq:v.realizeFiltration 0 = L2Pt.o :=
  fEqG11 (((v.preStep L2F.rangeStep2).unique stepA7).trans shiftNegNegEq.symm)
/-- 改写得v.isUnitIffEval 0=L2Pt.o -/
theorem intEq:v.isUnitIffEval 0 = L2Pt.o := by rw [isUnitIffEval, L2F.valEqZero42, preStepEq]
/-- 高斯模型中有v.intE L2Pt.o=0 -/
theorem intEqZero:v.intE L2Pt.o = 0 := v.T.toLatSys.intEqZero Unit
/-- 将dist值化为radius y -/
private theorem dist113 (y:L2F 𝔏):dist (v.realizeFiltration y) L2Pt.o = radius y :=
  extRangeEq (v.continuous_realizeFiltration.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.preStep hz).dist84 (L2F.stepA2 hz)) y
/-- 改写证双向比较验证DistUnder -/
private theorem leWithGe (y:L2F 𝔏):DistUnder (fun ξ:ℝ≥0 => v.realizeFiltration (ξ • y)) (radius y) := fun s t => by
  refine le_antisymm ((v.lipschitzWith5.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, mulMatGe y s t]
  · have := abs_dist_sub_le (v.realizeFiltration (s • y)) (v.realizeFiltration (t • y)) L2Pt.o
    rwa [dist113, dist113, val3, val3, ← sub_mul, abs_mul, abs_of_nonneg (valNN y),
      mul_comm] at this
/-- 改写求v.isUnitIffEval的值 -/
private theorem placeEq (ξ:ℝ≥0) (y:L2F 𝔏):v.isUnitIffEval (ξ • y) = v.realizeFiltration (ξ • y.negShift) := by rw [isUnitIffEval, L2F.eqNeSimpEq]
/-- 用leWithGe推出DistUnder -/
private theorem placeEqGe (y:L2F 𝔏):DistUnder (fun ξ:ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.negShift) := by
  simp only [placeEq]
  exact v.leWithGe y.negShift
/-- 将isUnitIffEval值化为L2Pt.o -/
private theorem placeGe (y:L2F 𝔏):v.isUnitIffEval ((0:ℝ≥0) • y) = L2Pt.o := by rw [RMA.valEqZero3, intEq]
/-- 按定义，将v.b y n展开为积分 -/
theorem grpOver2 (y:L2F 𝔏) (hy:(Set.range y.step).Finite) (n) (h0:v.intE n = 0) :
    v.b y n = ∫ β, v.T.limTop2 (v.realize (y.step β)) n.pt.1 := by
  have hy':(Set.range y.negShift.step).Finite := L2F.rangeAbs hy _
  rw [b, intId14 (P := v.pre) hy' (fun ξ => ?_) (v.placeEqGe y) (v.placeGe y),
    ← integral_sub_right_eq_self (fun β => v.T.limTop2 (v.realize (y.step β)) n.pt.1) (-y.mom1)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [grpStep, show v.T.toLatSys.logIdx n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [placeEq]
    exact v.preStep (L2F.rangeStep3 hy' ξ)
/-- 用积控制两项之差 -/
theorem intgIdL (y y':L2F 𝔏):dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y.negShift y'.negShift ∧ v.intE (v.isUnitIffEval y) = 0 ∧
    DistUnder (fun ξ:ℝ≥0 => v.isUnitIffEval (ξ • y)) (radius y.negShift) ∧ v.isUnitIffEval ((0:ℝ≥0) • y) = L2Pt.o ∧
    ∀ n n', v.intE n = 0 → v.intE n' = 0 →
      |(v.b y n-v.b y' n)-(v.b y n'-v.b y' n')| ≤ dist y.negShift y'.negShift*dist n n' := by
  refine ⟨by simpa [isUnitIffEval] using v.lipschitzWith5.dist_le_mul y.negShift y'.negShift, by rw [isUnitIffEval, intE8, L2F.valEqZero13 v.totalRank_eq_one],
    v.placeEqGe y, v.placeGe y, fun n n' _ _ => ?_⟩
  refine (v.placeEqGe y).subLeDist24 (v.placeEqGe y') (fun t => ?_) n n'
  refine (v.lipschitzWith5.dist_le_mul _ _).trans_eq ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_one, one_mul, mul_comm]
/-- 改写得v.b y L2Pt.o=0 -/
theorem valEqZero16 (y:L2F 𝔏):v.b y L2Pt.o = 0 := by
  rw [← v.placeGe y]
  exact lamEqZero fun ξ:ℝ≥0 => v.isUnitIffEval (ξ • y)
/-- 逐点，将b值化为ξ*v.b y n -/
theorem natAbsEqMul (ξ:ℝ≥0) (c:ℝ) (y:L2F 𝔏) (n):v.b ((ξ • y).shift c) n = ξ*v.b y n := by
  have e:(fun t:ℝ≥0 => v.isUnitIffEval (t • (ξ • y).shift c)) = fun t:ℝ≥0 => v.isUnitIffEval ((t*ξ) • y) := funext fun t => by
    rw [v.placeEq t, v.placeEq (t*ξ), L2F.natAbs6 v.totalRank_eq_one, L2F.eqNeSimpEq ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.placeEqGe y).mul315 ξ n
/-- 推出IsGeodesicallyConcave (v.b y) -/
theorem distZero (y:L2F 𝔏):IsGeodesicallyConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact distProj (v.placeEqGe y) n n' t ht
/-- 用积控制绝对值 -/
theorem distBd13 (y:L2F 𝔏) (n): |v.b y n| ≤ radius y.negShift*dist n L2Pt.o := by
  have := (v.placeEqGe y).subLeDist11 n L2Pt.o
  rwa [show limTop (fun ξ:ℝ≥0 => v.isUnitIffEval (ξ • y)) L2Pt.o = 0 from v.valEqZero16 y, sub_zero] at this
/-- 把距离化为半径 -/
theorem dist5 (y:L2F 𝔏):dist (v.isUnitIffEval y) L2Pt.o = radius y.negShift := v.dist113 y.negShift
/-- 用和控制幂 -/
theorem matEqDist (y z:L2F 𝔏):cPair y.negShift z.negShift ≤ v.b y (v.isUnitIffEval z) ∧ ∀ n, v.intE n = 0 →
    dist n (v.isUnitIffEval y)^2 ≤ dist n L2Pt.o^2+radius y.negShift^2-2*v.b y n := by
  constructor
  · rw [← tendstoEqGe]
    refine le_of_tendsto_of_tendsto' ((mulMatGe y.negShift).tendstoDist z.negShift) ((v.placeEqGe y).tendstoDist (v.isUnitIffEval z))
      fun t => ?_
    have short:dist (v.isUnitIffEval z) (v.isUnitIffEval (t • y)) ≤ dist z.negShift (t • y.negShift) := L2F.eqNeSimpEq t y ▸ (v.intgIdL z (t • y)).1
    rw [distA2, distA2, (mulMatGe y.negShift).dist46, (v.placeEqGe y).dist46]
    gcongr
  · intro n _
    have := (v.placeEqGe y).distBd127 n
    rwa [one_smul, placeGe] at this
/-- 用extRangeEq推出v.isUnitIffEval -/
theorem contPlaceEq (g:v.T.toLatSys.X → v.T.toLatSys.X) (hg:Isometry g) (γ:L2F 𝔏 → L2F 𝔏)
    (hγ:Continuous γ) (hs: ∀ (ξ:ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc: ∀ y, γ y.negShift = (γ y).negShift)
    (h: ∀ y, (Set.range y.step).Finite → v.realizeFiltration (γ y) = g (v.realizeFiltration y)) (y:L2F 𝔏) (n) :
    v.isUnitIffEval (γ y) = g (v.isUnitIffEval y) ∧ v.b (γ y) (g n) = v.b y n := by
  have prodEqVolume: ∀ z, v.isUnitIffEval (γ z) = g (v.isUnitIffEval z) := fun z => by
    rw [isUnitIffEval, ← hc]
    exact extRangeEq (v.continuous_realizeFiltration.comp hγ) (hg.continuous.comp v.continuous_realizeFiltration) h z.negShift
  refine ⟨prodEqVolume y, ?_⟩
  simp only [b, ← hs, prodEqVolume]
  exact distEqGt hg _ n
end GeoPlace
end APF
end
end

/- P.M32461 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 定义AlgClosZMod -/
abbrev AlgClosZMod (P:Nat.Primes):Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
/-- 赋予AlgClosZMod P域结构 -/
instance (P:Nat.Primes):Field (AlgClosZMod P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
/-- 为AlgClosZMod给出Infinite -/
instance (P:Nat.Primes):Infinite (AlgClosZMod P) := IsAlgClosed.instInfinite
/-- 为AlgClosZMod给出CharP -/
instance (P:Nat.Primes):CharP (AlgClosZMod P) P.1 :=
  haveI:Fact P.1.Prime := ⟨P.2⟩
  (inferInstance:CharP (AlgebraicClosure (ZMod P.1)) P.1)
/-- AGG含积及dense -/
structure AGG extends GsGeo ℚ where
  prod:IndepMultiply PathP.FSF F
  dense: ∀ ι [Fintype ι] (S:M.Sub ι), ∀ ε > 0, ∃ S', toGsGeo.StepGen S' ∧ RLat.rkDist S S' < ε
  pl:Nat.Primes → GeoPlace (M.Sub Unit)
  B_pl_eq_univ: ∀ ℓ, (pl ℓ).B = Set.univ
  map_smul_eq_scale_padicValInt: ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q:ℤ, q ≠ 0 →
    SMS.Sub.map (q • (1:Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  realize: ∀ ℓ {ι:Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSMS.Sub ι
  realize_eq_pl: ∀ ℓ S, realize ℓ S = (pl ℓ).realize S
  isPurerank: ∀ ℓ {ι} [Fintype ι] (S:M.Sub ι), (pl ℓ).T.IsPure (realize ℓ S) ∧ (pl ℓ).T.locRank (realize ℓ S) = FMS.rank S
  realize_directSum: ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S:M.Sub ι) (S':M.Sub κ),
    realize ℓ (S.directSum S':M.Sub (ι ⊕ κ)) = (realize ℓ S).directSum (realize ℓ S')
  realize_inf_comap: ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι) (S':M.Sub κ),
    realize ℓ (S ⊓ S'.comap (matZ ℚ t)) = realize ℓ S ⊓ (realize ℓ S').comap t
  map_realize_le: ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι),
    (realize ℓ S).map t ≤ realize ℓ (S.map (matZ ℚ t))
  localAct: ∀ ℓ, (pl ℓ).T.Action (renamingGroup MAI)
  localAct_realize: ∀ ℓ g ι [Fintype ι] (S:M.Sub ι), (localAct ℓ).app g (realize ℓ S) = realize ℓ ((act.hom g).app ι S)
  primeDefectBound: ∀ {ρ:Type} [Fintype ρ] [DecidableEq ρ] (n:ℕ) (U:ρ → M.Sub Unit) (v:Matrix ρ (Fin n) ℤ)
    (S:ℕ → M.Sub ρ), (∀ j, U j ∈ toGsGeo.stepSubsps) → S 0 = BinFm.piSp U →
    (∀ i:Fin n, S (i+1) = S i ⊔ SMS.Sub.colImage (fun j => (v j i:ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsRowAllocation (Matrix.fromCols (1:Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FMS.rank (U j)) fun i:Fin n => FMS.rank (S (i+1))-FMS.rank (S i)) w ∧
      ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i:Fin n, (pl ℓ).T.rel (realize ℓ (S (i+1)))
        (realize ℓ (S i) ⊔ SMS.Sub.colImage (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (logEntropy (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) w)
  res: ∀ P:Nat.Primes, GsGeo (AlgClosZMod P)
  red: ∀ P {ι:Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  rank_red: ∀ P {ι} [Fintype ι] (S:M.Sub ι), FMS.rank (M := (res P).M) (red P S) = FMS.rank S
  red_step_F: ∀ P (x:PathP MAI) a, x.FSF → red P ((F x).step a) = ((res P).F x).step a
  red_act: ∀ P g ι [Fintype ι] (S:M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_directSum: ∀ P {ι κ} [Fintype ι] [Fintype κ] (S:M.Sub ι) (S':M.Sub κ),
    red P (S.directSum S':M.Sub (ι ⊕ κ)) = (red P S).directSum (red P S')
  map_red_le_and_rel_le: ∀ P {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι),
    (red P S).map (matZ _ t) ≤ red P (S.map (matZ ℚ t)) ∧
    (res P).M.rel (red P (S.map (matZ ℚ t))) ((red P S).map (matZ _ t)) ≤
      (pl P).T.rel (realize P (S.map (matZ ℚ t))) ((realize P S).map t)
namespace AGG
variable (A:AGG) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用实数值定义localDefect -/
def localDefect (ℓ:Nat.Primes) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ (S.map (matZ ℚ t))) ((A.realize ℓ S).map t)).toReal
/-- 以对数和定义globalDefect -/
def globalDefect (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ℝ := ∑' ℓ:Nat.Primes, Real.log ℓ*A.localDefect ℓ t S
/-- 高斯模型中A.red为顶元 -/
theorem redEqTop2 (P:Nat.Primes):A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  CRL.aEqTop (L := (A.res P).M.Sub Unit) (((A.rank_red P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
/-- 由L2F.mapRank构造reduceFil -/
def reduceFil (P:Nat.Primes) (y:A.M.F):(A.res P).M.F :=
  L2F.mapRank (L' := (A.res P).M.Sub Unit) (A.red P) (A.rank_red P) (A.redEqTop2 P) y
/-- 定义IsFinGenerated -/
def IsFinGenerated (y:A.M.F):Prop := (Set.range y.step).Finite ∧ ∀ a, A.toGsGeo.StepGen (y.step a)
/-- 用T定义X -/
abbrev X (ℓ:Nat.Primes) := (A.pl ℓ).T.toLatSys.X
/-- 实现MulAction实例 -/
instance (ℓ:Nat.Primes):MulAction (renamingGroup MAI) (A.X ℓ) := (A.localAct ℓ).mulAct
/-- 实现IsIsometricSMul实例 -/
instance (ℓ:Nat.Primes):IsIsometricSMul (renamingGroup MAI) (A.X ℓ) := ⟨(A.localAct ℓ).iso3⟩
/-- 合并intE与数乘的条件 -/
theorem intE3 (ℓ) (g:renamingGroup MAI) (n:A.X ℓ) :
    (A.pl ℓ).intE (g • n) = (A.pl ℓ).intE n ∧ g • (L2Pt.o:A.X ℓ) = L2Pt.o :=
  ⟨(A.localAct ℓ).intE g n.pt.2, (A.localAct ℓ).baseActEq g⟩
/-- 推出(A.pl ℓ).T.SMSSub ℓ -/
theorem sgProd (ℓ:Nat.Primes):(A.pl ℓ).T.SMSSub ℓ := A.map_smul_eq_scale_padicValInt ℓ
/-- 高斯模型中有y.negShift=0 -/
theorem valEqZero97 (y:A.M.F) (h: ∀ g:renamingGroup MAI, A.toGsGeo.actFil g y = y):y.negShift = 0 :=
  A.toGsGeo.valEqZero97 A.prod (A.dense Unit) y h
/-- 组合ClPure数据得到grpPrimes2 -/
def grpPrimes2 (ℓ:Nat.Primes):ClPure A.M (A.pl ℓ).T :=
  ⟨A.realize ℓ, A.isPurerank ℓ, A.realize_directSum ℓ, A.realize_inf_comap ℓ, A.map_realize_le ℓ⟩
/-- 将reduceFil值化为(A.res P).F x -/
theorem res8 (P:Nat.Primes) {x:PathP MAI} (h:x.FSF):A.reduceFil P (A.F x) = (A.res P).F x :=
  L2F.ext (funext fun a => A.red_step_F P x a h)
/-- 核对A.pl与shiftBdSubty相等 -/
private theorem hyRangeEq (ℓ) (g:renamingGroup MAI) {y:A.M.F} (hy:(Set.range y.step).Finite) :
    (A.pl ℓ).realizeFiltration (A.toGsGeo.actFil g y) = (A.localAct ℓ).shiftBdSubty g ((A.pl ℓ).realizeFiltration y) := by
  have hy':(Set.range (A.toGsGeo.actFil g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC: ∀ S, (A.pl ℓ).realize S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine L2Pt.ext (Subtype.ext ((A.localAct ℓ).app16 g (fun β => (A.pl ℓ).T.scaleC _ _ (hC _))
    ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration y).pt.2) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2) ((A.pl ℓ).isLUB_realizeFilt y hy) ?_))
  simp only [(A.localAct ℓ).scale g _ _ (hC _)]
  simpa only [← A.realize_eq_pl, A.localAct_realize, GsGeo.stepEqAct] using (A.pl ℓ).isLUB_realizeFilt _ hy'
/-- 改写合并数乘与b的条件 -/
theorem placeEq (ℓ) (g:renamingGroup MAI) (y z:A.M.F) (n:A.X ℓ) :
    (A.pl ℓ).isUnitIffEval (A.toGsGeo.actFil g y) = g • (A.pl ℓ).isUnitIffEval y ∧
    (A.pl ℓ).b (A.toGsGeo.actFil g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).contPlaceEq _ ((A.localAct ℓ).iso3 g) (A.toGsGeo.actFil g)
    (A.toGsGeo.isoAux2 g).continuous (A.toGsGeo.sgAbsEq g)
    (fun y => by rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3])
    fun _ hy => A.hyRangeEq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end AGG
end APF
end
end

/- P.M33392 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 用上确界定义maxAbs -/
def maxAbs {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ):ℕ :=
  Finset.univ.sup fun p:κ × ι => (t p.1 p.2).natAbs
open Classical in
/-- 按条件分段定义projLeftMat -/
def projLeftMat (ι κ:Type):Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
/-- 按条件分段定义inclRightMat -/
def inclRightMat (ι κ:Type):Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0
open Classical in
/-- 按条件分段定义reindexMat -/
def reindexMat (R:Type) [CommRing R] {ι κ:Type} (e:ι ≃ κ):Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
/-- 以对数和定义logCost -/
def logCost {ι κ:Type} [Fintype ι] [Fintype κ] (g:Matrix κ ι ℤ):ℝ :=
  ∑ k, Real.log (1+(Finset.univ.filter fun i => g k i ≠ 0).card)
namespace AGG
variable (A:AGG) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用T定义localReal -/
def localReal (ℓ:Nat.Primes) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.realize ℓ (S.map (matZ ℚ t))) ((A.realize ℓ S).map t)
/-- 以对数和定义globalReal -/
def globalReal (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ℝ≥0∞ :=
  ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*A.localReal ℓ t S
/-- 用实数值定义locJoinDefect -/
def locJoinDefect (ℓ:Nat.Primes) (S S':A.M.Sub ι):ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S')).toReal
variable {A}
/-- 用映射定义ratIm -/
abbrev ratIm (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.M.Sub κ := SMS.Sub.map (matZ ℚ t) S
/-- 取子模系中的交 -/
abbrev restrictedKernel (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.M.Sub ι := S ⊓ SMS.Sub.comap (matZ ℚ t) ⊥
/-- 用逆像定义flat -/
abbrev flat (S:A.M.Sub (ι ⊕ κ)):A.M.Sub κ := SMS.Sub.comap (matZ ℚ (inclRightMat ι κ)) S
/-- 用映射定义firstProj -/
abbrev firstProj (S:A.M.Sub (ι ⊕ κ)):A.M.Sub ι := SMS.Sub.map (matZ ℚ (projLeftMat ι κ)) S
/-- 用映射定义reindexSp -/
abbrev reindexSp (e:ι ≃ κ) (S:A.M.Sub ι):A.M.Sub κ := SMS.Sub.map (reindexMat ℚ e) S
/-- 取值为SMS.Sub.directSum S S' -/
abbrev dirSp (S:A.M.Sub ι) (S':A.M.Sub κ):A.M.Sub (ι ⊕ κ) := SMS.Sub.directSum S S'
/-- 由SMS.Sub.pi构造exMatDiagonal -/
abbrev exMatDiagonal (n:ℕ) (S:A.M.Sub ι):A.M.Sub (ι × Fin n) := SMS.Sub.pi fun _:Fin n => S
end AGG
open AGG in
/-- ArakDeg含deg及summable -/
structure ArakDeg (A:AGG) where
  deg: ∀ {ι:Type} [Fintype ι], A.M.Sub ι → ℝ
  summable: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:A.M.Sub ι), A.StepGen S → A.globalReal t S ≠ ∞
  nonpos: ∀ {ι} [Fintype ι] (S:A.M.Sub ι), A.StepGen S → deg S ≤ 0
  directSum: ∀ {ι κ} [Fintype ι] [Fintype κ] (S:A.M.Sub ι) (S':A.M.Sub κ), A.StepGen S → A.StepGen S' →
    deg (dirSp S S') = deg S+deg S'
  reindex: ∀ {ι κ} [Fintype ι] [Fintype κ] (e:ι ≃ κ) (S:A.M.Sub ι), A.StepGen S → deg (reindexSp e S) = deg S
  act: ∀ g {ι} [Fintype ι] (S:A.M.Sub ι), A.StepGen S → deg ((A.act.hom g).app ι S) = deg S
  step: ∀ U ∈ A.stepSubsps, -Real.binEntropy (FMS.rank U) ≤ deg U
  ratIm: ∀ {ι κ} [Fintype ι] [Fintype κ] (g:Matrix κ ι ℤ) (S:A.M.Sub ι), A.StepGen S →
    Function.Injective g.mulVec →
    deg S+A.globalDefect g S-FMS.rank S*Real.log (maxAbs g)-logCost g ≤ deg (AGG.ratIm g S)
  cut: ∀ {ι κ} [Fintype ι] [Fintype κ] (S:A.M.Sub (ι ⊕ κ)), A.StepGen S →
    deg S+A.globalDefect (projLeftMat ι κ) S-Fintype.card (ι ⊕ κ)*Real.log 2 ≤ deg (flat S)+deg (firstProj S)
end APF
end
end

/- P.M87063 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace AGG
open SMS.Sub
variable {A:AGG} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 属于(reindexSp e S).1的判据 -/
private theorem iffSub {e:ι ≃ κ} {S:A.M.Sub ι} {x:κ → A.M.W} :
    x ∈ (reindexSp e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key: ∀ z:ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) :=
    arAct10 e.symm _ (by simp [reindexMat]) fun k i hi => by simpa [reindexMat, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp
/-- 化简证属于(flat S).1的判据 -/
private theorem flatIffElim {S:A.M.Sub (ι ⊕ κ)} {x:κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0:ι → A.M.W) x ∈ S.1 := by
  have key:APF.arAct A.M.W (matZ ℚ (inclRightMat ι κ)) x = Sum.elim (0:ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [arEqSum, inclRightMat, Sum.inr.injEq]
  rw [sysActIff, key]
/-- 用存在性刻画x -/
private theorem castIffElim {S:A.M.Sub (ι ⊕ κ)} {x:ι → A.M.W} :
    x ∈ (firstProj S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key: ∀ z:ι ⊕ κ → A.M.W, APF.arAct A.M.W (matZ ℚ (projLeftMat ι κ)) z = fun i => z (.inl i) :=
    arAct10 Sum.inl _ (by simp [projLeftMat]) (by simp +contextual [projLeftMat])
  simp only [specIffTop, key]
/-- 取mat662为Matrix.fromRows t 1 -/
private def mat662 [DecidableEq ι] (t:Matrix κ ι ℤ):Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
/-- 通过fromBlocks构造mat521 -/
private def mat521 [DecidableEq ι] [DecidableEq κ] (t:Matrix κ ι ℤ):Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0
omit [Fintype κ] in
/-- 逐点证mulVec为单射 -/
private theorem injMat22 [DecidableEq ι] (t:Matrix κ ι ℤ):Function.Injective (mat662 t).mulVec := by
  intro x y h
  funext i
  simpa [mat662, Matrix.fromRows_mulVec] using congrFun h (.inr i)
/-- 逐点证mulVec为单射 -/
private theorem injMat25 [DecidableEq ι] [DecidableEq κ] (t:Matrix κ ι ℤ) :
    Function.Injective (mat521 t).mulVec := by
  intro x y h
  have h₁:x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [mat521, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂:x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [mat521, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]
omit [Fintype ι] in
/-- 子模系中matZ为一 -/
private theorem matEqOne10 [DecidableEq ι]:matZ ℚ (1:Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype κ] in
/-- 把APF.arAct化为Sum.elim -/
private theorem arEqElim3 [DecidableEq ι] (t:Matrix κ ι ℤ) (x:ι → A.M.W) :
    APF.arAct A.M.W (matZ ℚ (mat662 t)) x = Sum.elim (APF.arAct A.M.W (matZ ℚ t) x) x := by
  rw [mat662, matZ, Matrix.fromRows_map, arEqElim, ← matZ, ← matZ, matEqOne10, arEqEval]
/-- 把APF.arAct化为Sum.elim -/
private theorem arEqElim5 [DecidableEq ι] [DecidableEq κ] (t:Matrix κ ι ℤ) (x:ι ⊕ κ → A.M.W) :
    APF.arAct A.M.W (matZ ℚ (mat521 t)) x =
      Sum.elim (APF.arAct A.M.W (matZ ℚ t) (fun i => x (.inl i))-fun k => x (.inr k)) fun i => x (.inl i) := by
  have e:matZ ℚ (mat521 t) = Matrix.fromBlocks (matZ ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [mat521, Matrix.one_apply]
  rw [e, arEqElim2, arAct11, arEqEval, arEqEval, arEqZero, add_zero, sub_eq_add_neg]
/-- 将firstProj值化为ratIm t S -/
private theorem elimEqEvalNe [DecidableEq ι] (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    firstProj (ratIm (mat662 t) S) = ratIm t S := by
  refine aEqB fun y => ?_
  rw [castIffElim]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, arEqElim3]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [arEqElim3, e]; rfl⟩⟩
/-- 逐点，将flat化为交 -/
private theorem flatEqSubmSys [DecidableEq ι] [DecidableEq κ] (t:Matrix κ ι ℤ) (S:A.M.Sub ι) (S':A.M.Sub κ) :
    flat (ratIm (mat521 t) (dirSp S S')) = S ⊓ SMS.Sub.comap (matZ ℚ t) S' := by
  refine aEqB fun x => ?_
  rw [flatIffElim, iffIff, sysActIff, specIffTop]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [arEqElim5] at e
    have e₁:(fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂:APF.arAct A.M.W (matZ ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (APF.arAct A.M.W (matZ ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [arEqElim5]
    simp
/-- 按定义，将ratIm值化为S⊔S' -/
private theorem evalNe11 [DecidableEq ι] (S S':A.M.Sub ι) :
    ratIm (Matrix.fromCols 1 1) (dirSp S S') = S ⊔ S' := by
  have key: ∀ z:ι ⊕ ι → A.M.W, APF.arAct A.M.W (matZ ℚ (Matrix.fromCols (1:Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i))+fun i => z (.inr i) := fun z => by
    rw [matZ, Matrix.fromCols_map, arAct6, ← matZ, matEqOne10, arEqEval, arEqEval]
  refine aEqB fun x => ?_
  rw [addIff3, specIffTop]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩
/-- 选取c满足IsUnit -/
private theorem isUnit4 (t:Matrix κ ι ℚ): ∃ (c:ℚ) (t':Matrix κ ι ℤ), IsUnit c ∧ t = c • matZ ℚ t' :=
  ⟨(t.den:ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩
/-- 要求SubTopPerm含top及和 -/
structure SubTopPerm (Q: ∀ (ι:Type) [Fintype ι], A.M.Sub ι → Prop):Prop where
  top:Q Unit ⊤
  sum: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] {S:A.M.Sub ι} {S':A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (dirSp S S')
  perm: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (e:ι ≃ κ) {S:A.M.Sub ι}, Q ι S → Q κ (reindexSp e S)
  evalNe: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (g:Matrix κ ι ℤ) {S:A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (ratIm g S)
  flat: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] {S:A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  elimA3: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] {S:A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (firstProj S)
namespace SubTopPerm
variable {Q: ∀ (ι:Type) [Fintype ι], A.M.Sub ι → Prop} (hQ:SubTopPerm Q)
include hQ
/-- 改写得Q κ S -/
theorem flatPerm [IsEmpty κ] (S:A.M.Sub κ):Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [sId2 (AGG.flat _) S] at this
/-- 改写得Q ι⊥ -/
theorem evalNeMat (ι:Type) [Fintype ι]:Q ι ⊥ := by
  have := hQ.evalNe (0:Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.flatPerm ⊥)
  rwa [AGG.ratIm, SMS.Sub.subEqBot2] at this
/-- 子模系中有Q κ⊤ -/
theorem subIffTrue (e:ι ≃ κ) (h:Q ι ⊤):Q κ ⊤ := by
  have e':AGG.reindexSp e (⊤ : A.M.Sub ι) = ⊤ := aEqB fun x => iff_of_true (iffSub.2 (xMemSub _)) (xMemSub x)
  exact e' ▸ hQ.perm e h
/-- 改写得Q ι⊤ -/
theorem cone10 (ι:Type) [Fintype ι]:Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @subIffTrue _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.flatPerm ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [dirSp, subEqTop11] at this
  exact hQ.subIffTrue (Equiv.optionEquivSumPUnit α).symm this
/-- 推出Q κ (AGG.ratIm t S) -/
theorem evalNe15 (t:Matrix κ ι ℤ) {S:A.M.Sub ι} (h:Q ι S):Q κ (AGG.ratIm t S) := by
  classical
  exact elimEqEvalNe t S ▸ hQ.elimA3 (hQ.evalNe _ (injMat22 t) h)
/-- 取逆像保持Q -/
theorem smsSub4 (t:Matrix κ ι ℤ) {S:A.M.Sub ι} {S':A.M.Sub κ} (h:Q ι S) (h':Q κ S') :
    Q ι (S ⊓ SMS.Sub.comap (matZ ℚ t) S') := by
  classical
  exact flatEqSubmSys t S S' ▸ hQ.flat (hQ.evalNe _ (injMat25 t) (hQ.sum h h'))
/-- 对h归纳得Q ι S -/
theorem genBot {𝒰:Set (A.M.Sub Unit)} (h𝒰: ∀ U ∈ 𝒰, Q Unit U) {S:A.M.Sub ι} (h:SMS.GeneratedBy 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.evalNeMat ι
  | inf _ _ h h' =>
    have := hQ.smsSub4 1 h h'
    rwa [matEqOne10, comapIffVal4] at this
  | sup _ _ h h' =>
    rw [← evalNe11]
    exact hQ.evalNe15 _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnit4 t
    rw [smulSmulEq hc]
    exact hQ.evalNe15 t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := isUnit4 t
    have := hQ.smsSub4 t' (hQ.cone10 _) h
    rwa [top_inf_eq, ← comapSm6 hc] at this
end SubTopPerm
end AGG
end APF
end
end

/- P.M05498 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
namespace FinOver
variable {A:AGG} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] in
/-- 用外延性得S=S' -/
theorem sId6 {S S':A.M.Sub ι} (h: ∀ x, x ∈ S.1 ↔ x ∈ S'.1):S = S' :=
  Subtype.ext (Submodule.ext h)
omit [Fintype κ] in
/-- 将arAct A.M.W t x k展开为求和 -/
theorem arEqSum (t:Matrix κ ι ℚ) (x:ι → A.M.W) (k:κ):arAct A.M.W t x k = ∑ i, t k i • x i := rfl
/-- 用存在性刻画x -/
theorem specIffTop (t:Matrix κ ι ℚ) (S:A.M.Sub ι) (x:κ → A.M.W) :
    x ∈ (SMS.Sub.map t S).1 ↔ ∃ y ∈ S.1, arAct A.M.W t y = x := Submodule.mem_map
/-- 用arAct刻画x -/
theorem sysActIff (t:Matrix κ ι ℚ) (S:A.M.Sub κ) (x:ι → A.M.W) :
    x ∈ (SMS.Sub.comap t S).1 ↔ arAct A.M.W t x ∈ S.1 := Submodule.mem_comap
/-- 用inl刻画x∈(dirSp S S').1 -/
theorem inlIff (S:A.M.Sub ι) (S':A.M.Sub κ) (x:ι ⊕ κ → A.M.W) :
    x ∈ (dirSp S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl
/-- 属于SMS.Sub.pi的判据 -/
theorem smsIff {J:Type} [Fintype J] (S:J → A.M.Sub ι) (x:ι × J → A.M.W) :
    x ∈ (SMS.Sub.pi S:A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _
/-- 属于(⊥:A.M.Sub ι).1的判据 -/
theorem subIff3 (x:ι → A.M.W):x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ
/-- 按定义证属于(S⊓S').1的判据 -/
theorem iffIff (S S':A.M.Sub ι) (x:ι → A.M.W):x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl
omit [Fintype κ] in
/-- 用外延性求arAct的值 -/
theorem arAct15 (e:ι ≃ κ) (x:ι → A.M.W):arAct A.M.W (reindexMat ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [arEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMat]
  · intro i _ hi
    have:e i ≠ k := fun h => hi (by simp [← h])
    simp [reindexMat, this]
  · simp
/-- 把arAct化为x (.inl i) -/
theorem arEqInl (x:ι ⊕ κ → A.M.W):arAct A.M.W (matZ ℚ (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arEqSum, projLeftMat, apply_ite (Int.cast (R := ℚ))]
omit [Fintype ι] in
/-- 用外延性，把arAct化为Sum.elim -/
theorem arHom (x:κ → A.M.W):arAct A.M.W (matZ ℚ (inclRightMat ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [arEqSum, inclRightMat, apply_ite (Int.cast (R := ℚ))]
/-- 属于(reindexSp e S).1的判据 -/
theorem iffSub (e:ι ≃ κ) (S:A.M.Sub ι) (x:κ → A.M.W):x ∈ (reindexSp e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [specIffTop]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [arAct15] using hy
  · intro h
    exact ⟨_, h, by simp [arAct15]⟩
/-- 用存在性刻画x -/
theorem castIffElim (S:A.M.Sub (ι ⊕ κ)) (x:ι → A.M.W):x ∈ (firstProj S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [specIffTop]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [arEqInl]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [arEqInl]⟩
/-- 改写证属于(flat S).1的判据 -/
theorem flatIffElim (S:A.M.Sub (ι ⊕ κ)) (x:κ → A.M.W):x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [sysActIff, arHom]
open Classical in
/-- 用外延性，把arAct化为x j -/
theorem arAct120 (j:ι) (x:ι → A.M.W) :
    arAct A.M.W (fun (_:Unit) i => if i = j then (1:ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1:ℚ) else 0) • x i = x j
  simp
/-- 把BinFm.piSp化为reindexSp -/
theorem equiv4 (U:ι → A.M.Sub Unit):BinFm.piSp U = reindexSp (Equiv.uniqueProd ι Unit) (SMS.Sub.pi U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [iffSub, smsIff]
    intro j
    have := (sysActIff _ _ _).1 ((iInf_le _ j:BinFm.piSp U ≤ _) hx)
    rwa [arAct120] at this
  · rw [iffSub, smsIff] at hx
    refine (sysActIff _ _ _).2 ?_
    rw [arAct120]
    exact hx j
/-- 属于(BinFm.piSp U).1的判据 -/
theorem iffEquiv (U:ι → A.M.Sub Unit) (x:ι → A.M.W):x ∈ (BinFm.piSp U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [equiv4, iffSub, smsIff]
  rfl
end FinOver
end AGG
end APF
end
end

/- P.M78089 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A:AGG} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- ⊤:A.M.Sub Unit属于A.stepSubsps -/
theorem subMem2 (A:AGG):(⊤ : A.M.Sub Unit) ∈ A.stepSubsps := A.toGsGeo.subMem2
/-- ⊥:A.M.Sub Unit属于A.stepSubsps -/
theorem subMem3 (A:AGG):(⊥ : A.M.Sub Unit) ∈ A.stepSubsps := A.toGsGeo.subMem3
/-- 子模系中有A.StepGen U -/
theorem smsGen {U:A.M.Sub Unit} (h:U ∈ A.stepSubsps):A.StepGen U := SMS.GeneratedBy.gen h
/-- 验证子模系的A.StepGen -/
theorem sub21:A.StepGen (⊥ : A.M.Sub ι) := SMS.GeneratedBy.bot ι
/-- 验证子模系的A.StepGen -/
theorem sub24:A.StepGen (⊤ : A.M.Sub ι) := SMS.GeneratedBy.top ι
/-- 推出A.StepGen (S⊓S') -/
theorem smsInf {S S':A.M.Sub ι} (h:A.StepGen S) (h':A.StepGen S'):A.StepGen (S ⊓ S') := SMS.GeneratedBy.inf h h'
/-- 推出A.StepGen (S⊔S') -/
theorem smsSup {S S':A.M.Sub ι} (h:A.StepGen S) (h':A.StepGen S'):A.StepGen (S ⊔ S') := SMS.GeneratedBy.sup h h'
/-- 映射保持A.StepGen -/
theorem sub16 (t:Matrix κ ι ℚ) {S:A.M.Sub ι} (h:A.StepGen S):A.StepGen (S.map t:A.M.Sub κ) := SMS.GeneratedBy.map t h
/-- 取逆像保持A.StepGen -/
theorem comapSmSub (t:Matrix κ ι ℚ) {S:A.M.Sub κ} (h:A.StepGen S):A.StepGen (S.comap t:A.M.Sub ι) :=
  SMS.GeneratedBy.comap t h
/-- 子模系中传递A.StepGen条件 -/
theorem subSubmSys (t:Matrix κ ι ℤ) {S:A.M.Sub ι} (h:A.StepGen S):A.StepGen (restrictedKernel t S) :=
  smsInf h (comapSmSub _ sub21)
/-- 推出A.StepGen (dirSp S S') -/
theorem smsSubmodules {S:A.M.Sub ι} {S':A.M.Sub κ} (h:A.StepGen S) (h':A.StepGen S'):A.StepGen (dirSp S S') :=
  SMS.GeneratedBy.dirSubmodules h h'
/-- 验证ι满足A.StepGen -/
theorem smsSub3 {J:Type} [Fintype J] {S:J → A.M.Sub ι} (h: ∀ j, A.StepGen (S j)) :
    A.StepGen (SMS.Sub.pi S:A.M.Sub (ι × J)) := SMS.GeneratedBy.prodSubms h
/-- 推出A.StepGen (⨅ j,S j) -/
theorem smsSub {J:Type} [Finite J] {S:J → A.M.Sub ι} (h: ∀ j, A.StepGen (S j)):A.StepGen (⨅ j, S j) :=
  FMS.smsSInf (Set.finite_range _) (Set.forall_mem_range.2 h)
/-- 推出A.StepGen (BinFm.piSp U) -/
theorem submSys {U:ι → A.M.Sub Unit} (h: ∀ j, A.StepGen (U j)):A.StepGen (BinFm.piSp U) :=
  smsSub fun j => comapSmSub _ (h j)
/-- A.StepGen对app的封闭性 -/
theorem actApp (g:renamingGroup MAI) {S:A.M.Sub ι} (h:A.StepGen S):A.StepGen ((A.act.hom g).app ι S) := h.arActA g
/-- 子模系中有P ι S -/
theorem clSub {P: ∀ (ι:Type) [Fintype ι], A.M.Sub ι → Prop}
    (step: ∀ U ∈ A.stepSubsps, P Unit U)
    (hsum: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (S:A.M.Sub ι) (S':A.M.Sub κ), A.StepGen S → A.StepGen S' →
      P ι S → P κ S' → P (ι ⊕ κ) (dirSp S S'))
    (perm11: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (e:ι ≃ κ) (S:A.M.Sub ι), A.StepGen S → P ι S → P κ (reindexSp e S))
    (himgAux: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (g:Matrix κ ι ℤ) (S:A.M.Sub ι), A.StepGen S →
      Function.Injective g.mulVec → P ι S → P κ (ratIm g S))
    (hCutEqMin: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (S:A.M.Sub (ι ⊕ κ)), A.StepGen S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (firstProj S))
    {S:A.M.Sub ι} (h:A.StepGen S):P ι S := by
  have closed:SubTopPerm fun ι _ (S:A.M.Sub ι) => A.StepGen S ∧ P ι S :=
    { top := ⟨sub24, step ⊤ A.subMem2⟩
      sum := fun h h' => ⟨smsSubmodules h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨sub16 _ h.1, perm11 e _ h.1 h.2⟩
      evalNe := fun g _ hg h => ⟨sub16 _ h.1, himgAux g _ h.1 hg h.2⟩
      flat := fun h => ⟨comapSmSub _ h.1, (hCutEqMin _ h.1 h.2).1⟩
      elimA3 := fun h => ⟨sub16 _ h.1, (hCutEqMin _ h.1 h.2).2⟩ }
  exact (closed.genBot (fun U hU => ⟨smsGen hU, step U hU⟩) h).2
variable {y z:A.M.F}
/-- 分情形得A.IsFinGenerated y -/
theorem IsFinGenerated.totalEqC {s:Set (A.M.Sub Unit)} (fin:s.Finite) (hs: ∀ S ∈ s, A.StepGen S)
    (h: ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s):A.IsFinGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ sub24, e ▸ sub21, hs _ e]
/-- 推出A.IsFinGenerated y -/
theorem IsFinGenerated.subBd6 (hz:A.IsFinGenerated z) (h: ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFinGenerated y :=
  IsFinGenerated.totalEqC hz.1 (Set.forall_mem_range.2 hz.2) h
/-- 分类得A.IsFinGenerated 0 -/
theorem IsFinGenerated.aevalIff:A.IsFinGenerated 0 :=
  IsFinGenerated.totalEqC Set.finite_empty (by simp) fun a => by rw [L2F.stepEqBot]; split_ifs <;> simp
/-- L2F.ofLatEl S满足A.IsFinGenerated -/
theorem IsFinGenerated.adjTop {S:A.M.Sub Unit} (h:A.StepGen S):A.IsFinGenerated (L2F.ofLatEl S) :=
  IsFinGenerated.totalEqC (Set.finite_singleton S) (by simpa using h) fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp
/-- 分情形得A.IsFinGenerated (ξ•y) -/
theorem IsFinGenerated.smul (h:A.IsFinGenerated y) (ξ:ℝ≥0):A.IsFinGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul']; exact IsFinGenerated.aevalIff
  · exact h.subBd6 fun a => .inr (.inr ⟨_, (L2F.stepBd hξ y a).symm⟩)
/-- 推出A.IsFinGenerated (y.shift c) -/
theorem IsFinGenerated.natAbsA (h:A.IsFinGenerated y) (c:ℝ):A.IsFinGenerated (y.shift c) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 推出A.IsFinGenerated (y.truncate a) -/
theorem IsFinGenerated.inlLeDist (h:A.IsFinGenerated y) (a:ℝ≥0):A.IsFinGenerated (y.truncate a) :=
  h.subBd6 fun b => by rw [L2F.stepE]; split_ifs <;> simp
/-- 按定义传递A.IsFinGenerated条件 -/
theorem IsFinGenerated.inlBd (h:A.IsFinGenerated y) {δ:ℝ} (θ:ℝ) (hδ:0 < δ):A.IsFinGenerated (y.discretize δ θ hδ) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 按定义传递A.IsFinGenerated条件 -/
theorem IsFinGenerated.valStrictBd (h:A.IsFinGenerated y) (g:renamingGroup MAI):A.IsFinGenerated (A.toGsGeo.actFil g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => actApp g (h.2 a)⟩
/-- 构造A.IsFinGenerated所需见证 -/
theorem IsFinGenerated.box (h:A.IsFinGenerated y) (h':A.IsFinGenerated z):A.IsFinGenerated (APF.RMA.box y z) :=
  ⟨L2F.rangeStep4 h.1 h'.1, L2F.stepMem (𝒟 := {S | A.StepGen S}) (fun _ => FMS.smsSSup)
    (fun _ => FMS.smsSInf) h.1 h'.1 h.2 h'.2⟩
variable (P:Nat.Primes)
/-- 按定义，把阶梯值化为A.red -/
theorem resEqRed (y:A.M.F) (a:ℝ):(A.reduceFil P y).step a = A.red P (y.step a) := rfl
/-- 证明reduceFil与数乘相容 -/
theorem resE (ξ:ℝ≥0) (y:A.M.F):A.reduceFil P (ξ • y) = ξ • A.reduceFil P y := L2F.lipschitzOneEq _ _ _ ξ y
/-- 把A.reduceFil化为平移 -/
theorem res9 (y:A.M.F) (c:ℝ):A.reduceFil P (y.shift c) = (A.reduceFil P y).shift c := rfl
/-- 把A.reduceFil化为truncate -/
theorem res10 (y:A.M.F) (a:ℝ≥0):A.reduceFil P (y.truncate a) = (A.reduceFil P y).truncate a :=
  L2F.stepIteEq2 _ _ _ a y
/-- 逐点，把A.reduceFil化为actFil -/
theorem res5 (g:renamingGroup MAI) (y:A.M.F):A.reduceFil P (A.toGsGeo.actFil g y) = (A.res P).actFil g (A.reduceFil P y) :=
  L2F.ext (funext fun a => A.red_act P g Unit (y.step a))
/-- 把A.reduceFil化为L2F.ofLatEl -/
theorem resEqRed2 (S:A.M.Sub Unit):A.reduceFil P (L2F.ofLatEl S) = L2F.ofLatEl (A.red P S) := L2F.stepIteEq _ _ _ S
/-- 推出(A.reduceFil P y).mom1=y.mom1 -/
theorem resE2 (y:A.M.F):(A.reduceFil P y).mom1 = y.mom1 := L2F.msSndEq _ _ _ y
/-- 核对reduceFil对半径的影响 -/
theorem res3 (y:A.M.F):radius (A.reduceFil P y) = radius y := (L2F.mat18 _ _ _ y y).2
/-- 推出LipschitzWith 1 (A.reduceFil P) -/
theorem distBd3:LipschitzWith 1 (A.reduceFil P) := L2F.lipschitzWithA _ (A.rank_red P) (A.redEqTop2 P)
/-- 用cPair控制cPair y z -/
theorem matBd4 (y z:A.M.F):cPair y z ≤ cPair (A.reduceFil P y) (A.reduceFil P z) := (L2F.mat18 _ _ _ y z).1
/-- 由同余性传递BinFm.IntStep条件 -/
theorem suppRes {y:A.M.F} {R:ℕ} (h:BinFm.IntStep y R):BinFm.IntStep (A.reduceFil P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.redEqTop2 P),
    (congrArg (A.red P) h.2.2).trans (L2F.bot2 _ (A.rank_red P))⟩
end AGG
end APF
end
end

/- P.M69642 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 取lamBinEnt为m*Real.log (2*m) -/
def lamBinEnt (m:ℕ):ℝ := m*Real.log (2*m)
/-- 用连乘定义denMat -/
def denMat {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ):ℕ := ∏ p:κ × ι, (t p.1 p.2).den
/-- 用num定义mat195 -/
def mat195 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ):Matrix κ ι ℤ :=
  fun k i => ((denMat t:ℚ)*t k i).num
/-- 用N控制绝对值 -/
def StepLog2 {ι κ:Type} (t:Matrix κ ι ℚ) (N:ℝ):Prop := ∀ k i, |(t k i:ℝ)| ≤ N
/-- 定义StepLog -/
def StepLog {L:Type} [CRL L] (y:L2F L) (δ R:ℝ):Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a/δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
/-- 用对数定义ht -/
def ht (p:ℤ × ℤ):ℝ := Real.log (max p.1.natAbs p.2.natAbs:ℕ)
/-- 由p.1构造atTopElim -/
def atTopElim (p:ℤ × ℤ):ℚ × ℚ := (p.1, p.2)
namespace AGG
variable (A:AGG)
/-- 用积分定义scalarIm -/
def scalarIm (ℓ:Nat.Primes) (y z:A.M.F):ℝ :=
  ∫ c, (⨅ s:Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((APF.RMA.box y z).step c))
    (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c-a)))).toReal
/-- 用T定义grpPrimes -/
def grpPrimes (ℓ:Nat.Primes) {ι:Type} [Fintype ι] (S:A.M.Sub ι) (n:A.X ℓ):ℝ :=
  (A.pl ℓ).T.limTop2 (A.realize ℓ S) n.pt.1
/-- 用和定义evalNeSupp -/
def evalNeSupp (ℓ:Nat.Primes) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:A.M.Sub ι)
    (n:A.X ℓ):ℝ :=
  A.localDefect ℓ t S-A.grpPrimes ℓ S n+A.grpPrimes ℓ (restrictedKernel t S) n+A.grpPrimes ℓ (ratIm t S) n
/-- CharZeroInj含supp及n -/
structure CharZeroInj (A:AGG) where
  supp:Finset Nat.Primes
  n: ∀ ℓ, A.X ℓ
  intE: ∀ ℓ, (A.pl ℓ).intE (n ℓ) = 0
/-- 用积定义logInt -/
def logInt (ℓ:Nat.Primes) (u:ℤ) (y z:A.M.F):ℝ :=
  Real.log ℓ*(A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z))
/-- 用求和定义mvP4 -/
def mvP4 (u:ℤ) (y z:A.M.F):ℝ := ∑ᶠ ℓ:Nat.Primes, A.logInt ℓ u y z
/-- SuppDeg含exIsFac及cast -/
structure SuppDeg (A:AGG) (k:ℕ) extends BinFm.Data A.M k where
  exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast: ∀ v, g v = matZ ℚ (exIsFac v)
  one: ∀ v, (exIsFac v).det = 1
  fin: ∀ v, A.IsFinGenerated (z v)
  H:ℕ
  bound: ∀ v, maxAbs (exIsFac v) ≤ H
variable {A}
/-- 用和定义u -/
def SuppDeg.u {k} (E:SuppDeg A k) (v:Fin k) (p:ℤ × ℤ):ℤ := E.exIsFac v 0 0*p.1+E.exIsFac v 0 1*p.2
/-- 定义ResH -/
def SuppDeg.ResH {k} (E:SuppDeg A k) (P:Nat.Primes) (E':BinFm.Data (A.res P).M k):Prop :=
  (∀ v, E'.g v = matZ _ (E.exIsFac v)) ∧ (∀ v, E'.z v = A.reduceFil P (E.z v)) ∧ E'.R = E.R
/-- 以∅为首项构造triv -/
def CharZeroInj.triv (A:AGG):CharZeroInj A := ⟨∅, fun ℓ => (A.pl ℓ).isUnitIffEval 0, fun ℓ => ((A.pl ℓ).intgIdL 0 0).2.1⟩
end AGG
section
namespace ArakDeg
end ArakDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用相反数定义D -/
def ArakDeg.D (y:A.M.F):ℝ := -∫ a, d.deg (y.step a)
/-- 用和定义intDefect -/
def ArakDeg.intDefect (S:A.M.Sub ι) (t:Matrix κ ι ℤ):ℝ :=
  d.deg S-d.deg (restrictedKernel t S)-d.deg (AGG.ratIm t S)+A.globalDefect t S
/-- 用差定义ratDefect -/
def ArakDeg.ratDefect (S:A.M.Sub ι) (t:Matrix κ ι ℚ):ℝ :=
  d.intDefect S (mat195 t)-FMS.rank (M := A.M) (S.map t)*Real.log (denMat t)
/-- 由d.ratDefect构造suppGtLog -/
def ArakDeg.suppGtLog (S₀:A.M.Sub ι) (t:Matrix Unit ι ℚ) (S:A.M.Sub Unit):ℝ := d.ratDefect (S₀ ⊓ S.comap t) t
/-- 由BinFm.piSp构造sub37 -/
def AGG.sub37 (z:A.M.F) (R:ℕ):A.M.Sub (Fin (2*R+1)) :=
  BinFm.piSp fun i => z.step (((i:ℕ):ℝ)-R)
/-- 取mat110为x^(((i:ℕ):ℤ)-R) -/
def mat110 (x:ℚ) (R:ℕ):Matrix Unit (Fin (2*R+1)) ℚ := fun _ i => x^(((i:ℕ):ℤ)-R)
/-- 以对数和定义logBd16 -/
def ArakDeg.logBd16 (y z:A.M.F) (R' R:ℕ) (x:ℚ):ℝ :=
  ∑ i ∈ Finset.Ioc (-(R':ℤ)) R', (d.suppGtLog (sub37 z R) (mat110 x R) (y.step i) -
    FMS.rank (y.step i)*(z.mom1*Real.log |(x:ℝ)|))
/-- 对各项的对数加权求和 -/
def ArakDeg.degSupp (ν:CharZeroInj A) (S:A.M.Sub ι):ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ*A.grpPrimes ℓ S (ν.n ℓ)
/-- 对各项的对数加权求和 -/
def ArakDeg.suppLog (ν:CharZeroInj A) (y:A.M.F):ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ*(A.pl ℓ).b y (ν.n ℓ)
/-- 对各项的对数加权求和 -/
def ArakDeg.primesLog (y z:A.M.F):ℝ :=
  d.D y+d.D z-d.D (APF.RMA.box y z) - ∑' ℓ:Nat.Primes, Real.log ℓ*A.scalarIm ℓ y z
variable (C:ℝ)
/-- 验证积满足A.IsFinGenerated -/
def ArakDeg.InlBd:Prop := ∀ (x:PathP MAI) δ θ (h:0 < δ) (a:ℝ≥0), x.FSF →
  A.IsFinGenerated (((A.F x).discretize δ θ h).truncate a) ∧ d.D (((A.F x).discretize δ θ h).truncate a) ≤ C*(radius (A.F x)+δ)
/-- 用d.primesLog控制相反数 -/
def ArakDeg.LogLog:Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
  -(C*R*Real.log (2*R/δ)) ≤ d.primesLog y z
/-- 用和控制相反数 -/
def ArakDeg.SgPrimes:Prop :=
  ∀ (B:ℕ) (I:Fin B → Finset MAI) (g:renamingGroup MAI) (ν:CharZeroInj A) (c:Nat.Primes → Fin B) (a:ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), (g*h*g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) L2Pt.o*Real.log ℓ ≤ a) →
    ∀ y (R:ℕ), A.IsFinGenerated y → BinFm.IntStep y R → -d.suppLog ν y ≤
      5*(B:ℝ)^(3/4:ℝ)*a*radius y.negShift+C*(B:ℝ)^(3/2:ℝ)*R*Real.log (2+R*B*a)
/-- 用对数和控制d.D -/
def ArakDeg.IsCoprimeLog:Prop := ∀ {k} (E:SuppDeg A k) (p:ℤ × ℤ), IsCoprime p.1 p.2 → E.saMvP (atTopElim p) →
  d.D (E.rHBd (atTopElim p)) ≤ ∑ v, d.D (E.z v)+E.sumR^2*ht p+C*E.sumR^2*Real.log (2*E.H*E.sumR)
/-- 用和定义log7 -/
def log7 (C:ℝ) (k R H:ℕ):ℝ :=
  C*k^3*R^2*Real.log (2*H)+C*(k*R)^2*Real.log (2*k*R)
/-- 要求算术度数中差与和不等 -/
def ArakDeg.IsCoprimeSupp:Prop :=
  ∀ {k} (E:SuppDeg A k) (R:ℕ) (p:ℤ × ℤ) (ν:CharZeroInj A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.saMvP (atTopElim p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ:ℕ):ℤ) ∣ E.u v p) →
    (ht p*radius (E.rHBd (atTopElim p)).negShift^2 - ∑ v, d.suppLog ν (E.z v)-log7 C k R E.H -
        4*k*R^2 * ∑ v, max (ht p-Real.log |(E.u v p:ℝ)|) 0 ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v)-d.suppLog ν (E.rHBd (atTopElim p))) ∧
    (∀ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ht p*radius (E.z v).negShift*radius (E.rHBd (atTopElim p)).negShift+log7 C k R E.H) ∧
    ∀ v₀, E.exIsFac v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p*radius (E.rHBd (atTopElim p)).negShift^2 - ∑ v, d.suppLog ν (E.z v)-log7 C k R E.H -
        4*k*R^2 * ∑ v with v ≠ v₀, max (ht p-Real.log |(E.u v p:ℝ)|) 0 ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) +
        d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k*R) R (p.2/p.1)-d.suppLog ν (E.rHBd (atTopElim p))
/-- 要求存在evalA2满足有界条件 -/
def ArakDeg.EvalPrimes:Prop := ∀ {k} (E:SuppDeg A k), ∃ evalA2:Nat.Primes → ℝ, (∀ P, 0 ≤ evalA2 P) ∧
  (∀ s:Finset Nat.Primes, ∑ P ∈ s, evalA2 P*Real.log P ≤
    2*E.sumR*(∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR))) ∧
  ∀ P (E':BinFm.Data (A.res P).M k), E.ResH P E' →
    (∀ (p:ℚ × ℚ) (p':AlgClosZMod P × AlgClosZMod P), p ≠ 0 → p' ≠ 0 →
      radius ((E'.h (A.res P).mass).fiber p')^2 = radius ((E.h A.mass).fiber p)^2+2*evalA2 P) ∧
    ∀ p:ℤ × ℤ, E'.saMvP (p.1, p.2) →
      dist (A.reduceFil P (E.rHBd (atTopElim p))) (E'.rHBd (p.1, p.2))^2 ≤ 4*E.sumR*evalA2 P
/-- 对各项的对数加权求和 -/
def ArakDeg.log14 {k} (E:SuppDeg A k) (p:ℤ × ℤ):ℝ :=
  C*(E.sumR+1)^2*(∑ v, d.D (E.z v)+(E.sumR+1)^2*(Real.log (2*E.H*(E.sumR+1))+ht p))
/-- 用4*E.sumR*err P控制幂 -/
def ArakDeg.IsCoprimeMass:Prop := ∀ {k} (E:SuppDeg A k) (p:ℤ × ℤ), IsCoprime p.1 p.2 →
  A.IsFinGenerated ((E.h A.mass).fiber (atTopElim p)) ∧ d.D ((E.h A.mass).fiber (atTopElim p)) ≤ d.log14 C E p ∧
  ∃ err:Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s:Finset Nat.Primes, ∑ P ∈ s, err P*Real.log P ≤ d.log14 C E p) ∧
    ∀ P (E':BinFm.Data (A.res P).M k), E.ResH P E' →
      dist (A.reduceFil P ((E.h A.mass).fiber (atTopElim p))) ((E'.h (A.res P).mass).fiber (p.1, p.2))^2 ≤ 4*E.sumR*err P
/-- 要求存在τ₀满足有界条件 -/
def ArakDeg.PrimesLog3:Prop := ∀ {k} (E:SuppDeg A k), E.saMvP (0, 1) → ∃ τ₀:Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s:Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ*Real.log ℓ ≤
    ∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR)) ∧
  ∀ (u:ℤ) (ℓ:Nat.Primes) (z':A.M.F) (R':ℕ), u ≠ 0 → E.saMvP (u, 1) → A.IsFinGenerated z' → BinFm.IntStep z' R' →
    padicValInt ℓ u*((E.h A.mass).matUnder 1 z' R'-z'.mom1 * ∑ v, (E.z v).mom1)-2*R'*τ₀ ℓ ≤
      (A.pl ℓ).b (E.rHBd (u, 1)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z'))
/-- 要求算术度数中和的上界 -/
def ArakDeg.SuppMonomialH:Prop :=
  ∀ (a b c:ℕ) (E:BinFm.Data A.M 4) (R₀ R₁:ℕ) (ν:CharZeroInj A), 1 ≤ a → a ≤ b → a+b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.IsFinGenerated (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c:ℚ), -(a:ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ:ℕ) ∣ a*b*c*(a+c)) →
    -d.suppLog ν (E.z 3)+A.mvP4 a (E.z 3) (E.z 0)+A.mvP4 b (E.z 3) (E.z 1)+A.mvP4 c (E.z 3) (E.z 2) +
        d.logBd16 (E.z 3) (E.z 0) R₁ R₀ (c/a) ≤
      Real.log c*radius (E.z 3).negShift*radius (E.rHBd (1, -1)).negShift+9*R₁^2*Real.log c +
        (d.suppLog ν (E.z 0)+d.suppLog ν (E.z 1)+d.suppLog ν (E.z 2))-d.suppLog ν (E.rHBd (1, -1)) +
        C*E.sumR^3*Real.log (2*E.sumR)
/-- 要求NumMap含nonneg及filterLoc -/
structure ArakDeg.NumMap:Prop where
  nonneg:0 ≤ C
  filterLoc:d.InlBd C
  box:d.LogLog C
  clsA5:d.SgPrimes C
  clsA:d.IsCoprimeLog C
  clsA3:d.IsCoprimeSupp C
  goodReduction:d.EvalPrimes C
  node:d.IsCoprimeMass C
  stepBd2:d.PrimesLog3 C
  cls4:d.SuppMonomialH C
end
end APF
end
end

/- P.M17767 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
namespace AnalyticKronecker
variable {A:AGG} {ι κ μ ν:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
omit [Fintype ι] in
/-- 用外延性得S=T -/
theorem sId6 {S T:A.M.Sub ι} (h: ∀ x, x ∈ S.1 ↔ x ∈ T.1):S = T := Subtype.ext (Submodule.ext h)
omit [Fintype κ] in
/-- 逐点，将arAct值化为x∘e.symm -/
theorem arAct15 (e:ι ≃ κ) (x:ι → A.M.W):APF.arAct A.M.W (reindexMat ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [APF.arAct, reindexMat, ← Equiv.eq_symm_apply]
/-- 逐点，将arAct值化为x∘Sum.inl -/
theorem arEqInl (x:ι ⊕ κ → A.M.W):APF.arAct A.M.W (matZ ℚ (projLeftMat ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [APF.arAct, projLeftMat]
omit [Fintype ι] in
/-- 逐点，把APF.arAct化为Sum.elim -/
theorem arHom (x:κ → A.M.W):APF.arAct A.M.W (matZ ℚ (inclRightMat ι κ)) x = Sum.elim (0:ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [APF.arAct, inclRightMat, Sum.inr.injEq]
/-- 属于(⊥:A.M.Sub ι).1的判据 -/
theorem subIff3 {x:ι → A.M.W}:x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ
/-- 用复合刻画x∈(dirSp S T).1 -/
theorem inlIff {S:A.M.Sub ι} {T:A.M.Sub κ} {x:ι ⊕ κ → A.M.W} :
    x ∈ (dirSp S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl
/-- 属于(reindexSp e S).1的判据 -/
theorem iffSub {e:ι ≃ κ} {S:A.M.Sub ι} {x:κ → A.M.W}:x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [arAct15]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [arAct15]; funext k; simp⟩
/-- 改写证属于(flat S).1的判据 -/
theorem flatIffElim {S:A.M.Sub (ι ⊕ κ)} {x:κ → A.M.W}:x ∈ (flat S).1 ↔ Sum.elim (0:ι → A.M.W) x ∈ S.1 := by
  rw [← arHom]
  rfl
/-- 用存在性刻画x -/
theorem castIffElim {S:A.M.Sub (ι ⊕ κ)} {x:ι → A.M.W}:x ∈ (firstProj S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [arEqInl, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [arEqInl]; rfl⟩
/-- 对s归纳证x的等价判据 -/
theorem iffInf {B:κ → A.M.Sub ι} {x:ι → A.M.W}:x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key: ∀ s:Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp
/-- 属于(BinFm.piSp U).1的判据 -/
theorem iffEquiv {U:ι → A.M.Sub Unit} {x:ι → A.M.W} :
    x ∈ (BinFm.piSp U).1 ↔ ∀ j, (fun _:Unit => x j) ∈ (U j).1 := by
  rw [BinFm.piSp, iffInf]
  refine forall_congr' fun j => ?_
  change APF.arAct A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [APF.arAct]
/-- 化简证x的等价判据 -/
theorem iffSubmSysSub {n:ℕ} {S:A.M.Sub ι} {x:ι × Fin n → A.M.W} :
    x ∈ (exMatDiagonal n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [exMatDiagonal, SMS.Sub.pi, Submodule.mem_iInf]
  rfl
variable {S:A.M.Sub ι} {T:A.M.Sub κ} {V:A.M.Sub μ}
/-- 推出reindexSp (Equiv.refl ι) S=S -/
theorem equivEqS:reindexSp (Equiv.refl ι) S = S := sId6 fun _ => iffSub
/-- 化简核对reindexSp的等式 -/
theorem sEq (e:ι ≃ κ) (f:κ ≃ μ):reindexSp (e.trans f) S = reindexSp f (reindexSp e S) :=
  sId6 fun _ => by simp only [iffSub]; rfl
/-- 改写得reindexSp e.symm T=S -/
theorem sE14 {e:ι ≃ κ} (h:reindexSp e S = T):reindexSp e.symm T = S := by
  rw [← h, ← sEq, Equiv.self_trans_symm, equivEqS]
/-- 化简证reindexSp与dirSp换序 -/
theorem sumCongrE {ι' κ':Type} [Fintype ι'] [Fintype κ'] (e:ι ≃ ι') (f:κ ≃ κ') :
    reindexSp (e.sumCongr f) (dirSp S T) = dirSp (reindexSp e S) (reindexSp f T) :=
  sId6 fun _ => by simp only [iffSub, inlIff]; rfl
/-- 将reindexSp值化为dirSp T S -/
theorem equiv14:reindexSp (Equiv.sumComm ι κ) (dirSp S T) = dirSp T S :=
  sId6 fun _ => by simp only [iffSub, inlIff]; exact and_comm
/-- 把reindexSp化为dirSp -/
theorem equiv6:reindexSp (Equiv.sumAssoc ι κ μ) (dirSp (dirSp S T) V) = dirSp S (dirSp T V) :=
  sId6 fun _ => by simp only [iffSub, inlIff]; exact and_assoc
/-- 由toFun和invFun构造toFunElim3 -/
def toFunElim3 (ι κ μ:Type):ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl
/-- 把reindexSp化为dirSp -/
theorem sInlIffEq:reindexSp (toFunElim3 ι κ μ) (dirSp S (dirSp T V)) = dirSp T (dirSp S V) :=
  sId6 fun _ => by simp only [iffSub, inlIff]; exact and_left_comm
/-- 将reindexSp值化为S -/
theorem equivEqS2 [IsEmpty κ]:reindexSp (Equiv.sumEmpty ι κ) (dirSp S T) = S := by
  refine sId6 fun x => ?_
  rw [iffSub, inlIff, Subsingleton.elim (_ ∘ Sum.inr) (0:κ → A.M.W)]
  exact and_iff_left T.1.zero_mem
omit [Fintype ι] in
/-- 改写得S=S' -/
theorem sId2 [IsEmpty ι] (S S':A.M.Sub ι):S = S' := by
  refine sId6 fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem
/-- 按定义，把BinFm.piSp化为dirSp -/
theorem elim5 (U:ι → A.M.Sub Unit) (U':κ → A.M.Sub Unit) :
    BinFm.piSp (Sum.elim U U') = dirSp (BinFm.piSp U) (BinFm.piSp U') :=
  sId6 fun _ => by simp only [inlIff, iffEquiv, Sum.forall]; rfl
/-- 把reindexSp化为BinFm.piSp -/
theorem sEq2 (e:ι ≃ κ) (U:ι → A.M.Sub Unit):reindexSp e (BinFm.piSp U) = BinFm.piSp (U ∘ e.symm) := by
  refine sId6 fun x => ?_
  simp only [iffSub, iffEquiv]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩
/-- 将piSp值化为U -/
theorem uId (U:A.M.Sub Unit):BinFm.piSp (fun _:Unit => U) = U := by
  refine sId6 fun x => ?_
  rw [iffEquiv, Unique.forall_iff]
/-- 化简证BinFm.piSp为底元 -/
theorem subEqBot6:BinFm.piSp (fun _:ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine sId6 fun x => ?_
  simp only [iffEquiv, subIff3, funext_iff, Pi.zero_apply, forall_const]
/-- 由toFun和p构造toFunElim5 -/
def toFunElim5 (ι:Type) (n:ℕ):ι ⊕ ι × Fin n ≃ ι × Fin (n+1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl
/-- 把reindexSp化为exMatDiagonal -/
theorem add242 (n:ℕ):reindexSp (toFunElim5 ι n) (dirSp S (exMatDiagonal n S)) = exMatDiagonal (n+1) S :=
  sId6 fun _ => by simp only [iffSub, inlIff, iffSubmSysSub, Fin.forall_fin_succ]; rfl
variable {Q:A.M.Sub (ι ⊕ κ)} {T':A.M.Sub ν}
/-- 由同余性证flat与dirSp换序 -/
theorem flatE:flat (reindexSp (Equiv.sumSumSumComm ι κ μ ν) (dirSp Q (dirSp V T'))) = dirSp (flat Q) T' := by
  refine sId6 fun x => ?_
  simp only [flatIffElim, iffSub, inlIff]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl
/-- 逐点证firstProj与dirSp换序 -/
theorem elim33:firstProj (reindexSp (Equiv.sumSumSumComm ι κ μ ν) (dirSp Q (dirSp V T'))) = dirSp (firstProj Q) V := by
  refine sId6 fun x => ?_
  simp only [castIffElim, iffSub, inlIff]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
/-- 把projLeftMat化为submatrix -/
theorem mat368:projLeftMat (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (projLeftMat ι κ) 0 0 (projLeftMat μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeftMat, Sum.inl.injEq, Sum.inr.injEq]
/-- 用外延性，将积写作t值 -/
theorem matEqT [DecidableEq ι] (t:Matrix κ ι ℤ) :
    projLeftMat κ ι*Matrix.fromRows t (1:Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [projLeftMat, Matrix.mul_apply]
end AnalyticKronecker
end AGG
end APF
end
end

/- P.M16208 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
namespace FinOver
variable {A:AGG} {ι κ μ ν:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
/-- 要求存在e使reindexSp e S=S' -/
def depSR (S:A.M.Sub ι) (S':A.M.Sub κ):Prop := ∃ e:ι ≃ κ, reindexSp e S = S'
/-- 推出reindexSp e S=S' -/
theorem sEq4 {S:A.M.Sub ι} {S':A.M.Sub κ} (e:ι ≃ κ)
    (h: ∀ x:κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1):reindexSp e S = S' :=
  sId6 fun x => (iffSub e S x).trans (h x)
/-- 改写证属于S.1的判据 -/
theorem iffIffSub6 {S:A.M.Sub ι} {S':A.M.Sub κ} {e:ι ≃ κ} (h:reindexSp e S = S') (x:κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, iffSub]
/-- 按定义得depSR S S -/
theorem depSR.reflA (S:A.M.Sub ι):depSR S S := ⟨.refl ι, sEq4 _ fun _ => Iff.rfl⟩
/-- 化简得depSR S' S -/
theorem depSR.symm {S:A.M.Sub ι} {S':A.M.Sub κ} (h:depSR S S'):depSR S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, sEq4 _ fun x => ?_⟩
  rw [← iffIffSub6 h]
  simp
/-- 改写得depSR S S'' -/
theorem depSR.trans {S:A.M.Sub ι} {S':A.M.Sub κ} {S'':A.M.Sub μ} (h:depSR S S') (h':depSR S' S'') :
    depSR S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', sEq4 _ fun x => ?_⟩
  rw [← iffIffSub6 h', ← iffIffSub6 h]
  rfl
/-- 推出depSR (dirSp S T) (dirSp S' T') -/
theorem depSR.sub5 {S:A.M.Sub ι} {S':A.M.Sub κ} {T:A.M.Sub μ} {T':A.M.Sub ν} (h:depSR S S') (h':depSR T T') :
    depSR (dirSp S T) (dirSp S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', sEq4 _ fun x => ?_⟩
  rw [inlIff, inlIff, ← iffIffSub6 h', ← iffIffSub6 h]
  rfl
/-- 改写传递depSR条件 -/
theorem depSR.exMatDiagonal {S:A.M.Sub ι} {S':A.M.Sub κ} (h:depSR S S') (n:ℕ):depSR (exMatDiagonal n S) (exMatDiagonal n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), sEq4 _ fun x => ?_⟩
  rw [smsIff, smsIff]
  refine forall_congr' fun j => ?_
  rw [← iffIffSub6 h]
  rfl
/-- 推出depSR (dirSp S T) (dirSp T S) -/
theorem ssrDep14 (S:A.M.Sub ι) (T:A.M.Sub κ):depSR (dirSp S T) (dirSp T S) :=
  ⟨Equiv.sumComm ι κ, sEq4 _ fun x => by rw [inlIff, inlIff, and_comm]; rfl⟩
/-- 构造depSR所需见证 -/
theorem ssrDep13 (S:A.M.Sub ι) (T:A.M.Sub κ) (V:A.M.Sub μ) :
    depSR (dirSp (dirSp S T) V) (dirSp S (dirSp T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, sEq4 _ fun x => by simp only [inlIff, and_assoc]; rfl⟩
/-- 改写得depSR (dirSp S T) S -/
theorem ssrDep15 [IsEmpty κ] (S:A.M.Sub ι) (T:A.M.Sub κ):depSR (dirSp S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, sEq4 _ fun x => ?_⟩
  rw [inlIff, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem
/-- 构造depSR所需见证 -/
theorem ssrDep19 (n:ℕ) (S:A.M.Sub ι) (T:A.M.Sub κ) :
    depSR (exMatDiagonal n (dirSp S T)) (dirSp (exMatDiagonal n S) (exMatDiagonal n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, sEq4 _ fun x => by simp only [inlIff, smsIff, forall_and]; rfl⟩
/-- 把exMatDiagonal化为BinFm.piSp -/
theorem sCommGt (n:ℕ) (U:ι → A.M.Sub Unit) :
    exMatDiagonal n (BinFm.piSp U) = BinFm.piSp fun p:ι × Fin n => U p.1 :=
  sId6 fun x => by
    simp only [smsIff, iffEquiv, Prod.forall]
    exact forall_comm
/-- 构造depSR所需见证 -/
theorem ssrDep17 (m n:ℕ) (S:A.M.Sub ι):depSR (exMatDiagonal m (exMatDiagonal n S)) (exMatDiagonal (n*m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), sEq4 _ fun x => ?_⟩
  simp only [smsIff]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl
/-- 由toFun和p构造toFunElim2 -/
def toFunElim2 (ι:Type) (n:ℕ):ι ⊕ ι × Fin n ≃ ι × Fin (n+1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp
/-- 将reindexSp值化为SMS.Sub.pi S -/
theorem sms27 {n:ℕ} (S:Fin (n+1) → A.M.Sub ι) :
    reindexSp (toFunElim2 ι n) (dirSp (S 0) (SMS.Sub.pi fun j:Fin n => S j.succ)) = SMS.Sub.pi S :=
  sEq4 _ fun x => by
    rw [inlIff, smsIff, smsIff, Fin.forall_fin_succ]
    rfl
/-- 构造depSR所需见证 -/
theorem ssrDep18 (n:ℕ) (S:A.M.Sub ι):depSR (dirSp S (exMatDiagonal n S)) (exMatDiagonal (n+1) S) :=
  ⟨toFunElim2 ι n, sms27 fun _ => S⟩
/-- 改写证映射保持秩 -/
theorem sms12 {t:Matrix κ ι ℚ} (ht:Function.Injective (arAct A.M.W t)) (S:A.M.Sub ι) :
    FMS.rank (SMS.Sub.map t S:A.M.Sub κ) = FMS.rank S := by
  have hk:S ⊓ SMS.Sub.comap t ⊥ = ⊥ := sId6 fun x => by
    rw [iffIff, sysActIff, subIff3, subIff3, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [FMS.rankMapKer t S, hk, FMS.rank_bot, add_zero]
/-- 用外延性得FMS.rank S=FMS.rank S' -/
theorem depSR.rel11 {S:A.M.Sub ι} {S':A.M.Sub κ} (h:depSR S S'):FMS.rank S = FMS.rank S' := by
  obtain ⟨e, rfl⟩ := h
  refine (sms12 (fun x y h => ?_) S).symm
  rw [arAct15, arAct15] at h
  ext i
  simpa using congrFun h (e i)
/-- 改写得FMS.rank S=0 -/
theorem valEqZero666 [IsEmpty ι] (S:A.M.Sub ι):FMS.rank S = 0 := by
  have:S = ⊥ := sId6 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, FMS.rank_bot]
/-- 归纳，将FMS.rank展开为求和 -/
theorem smsEqSum5 {n:ℕ} (S:Fin n → A.M.Sub ι) :
    FMS.rank (SMS.Sub.pi S:A.M.Sub (ι × Fin n)) = ∑ j, FMS.rank (S j) := by
  induction n with
  | zero => simp [valEqZero666]
  | succ n ih => rw [← depSR.rel11 ⟨_, sms27 S⟩, FMS.rank_directSum, ih, Fin.sum_univ_succ]
/-- 将rank值化为n*FMS.rank S -/
theorem mul209 (n:ℕ) (S:A.M.Sub ι):FMS.rank (exMatDiagonal n S) = n*FMS.rank S := by
  simp [smsEqSum5]
/-- 将FMS.rank展开为求和 -/
theorem sum7 (U:ι → A.M.Sub Unit):FMS.rank (BinFm.piSp U) = ∑ j, FMS.rank (U j) := by
  let e := (Fintype.equivFin ι).symm
  have:depSR (SMS.Sub.pi (fun j => U (e j)):A.M.Sub (Unit × Fin _)) (BinFm.piSp U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, sEq4 _ fun x => by
      rw [smsIff, iffEquiv, ← e.forall_congr_right]
      rfl⟩
  rw [← this.rel11, smsEqSum5, e.sum_comp fun j => FMS.rank (U j)]
/-- 用外延性，把和化为秩 -/
theorem flatE3 (S:A.M.Sub (ι ⊕ κ)):FMS.rank (flat S)+FMS.rank (firstProj S) = FMS.rank S := by
  have hk:S ⊓ SMS.Sub.comap (matZ ℚ (projLeftMat ι κ)) ⊥ = ratIm (inclRightMat ι κ) (flat S) := sId6 fun x => by
    rw [iffIff, sysActIff, subIff3, specIffTop, arEqInl]
    constructor
    · rintro ⟨hx, h0⟩
      have e:Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [flatIffElim, e], by rwa [arHom]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [arHom]
      exact ⟨(flatIffElim S y).1 hy, rfl⟩
  have hi:Function.Injective (arAct A.M.W (matZ ℚ (inclRightMat ι κ))) := fun x y h => by
    rw [arHom, arHom] at h
    ext k
    exact congrFun h (.inr k)
  rw [FMS.rankMapKer (matZ ℚ (projLeftMat ι κ)) S, hk, sms12 hi, add_comm]
omit [Fintype κ] in
/-- 用外延性核对arAct的等式 -/
theorem arActE (s:Matrix κ μ ℚ) (t:Matrix μ ι ℚ) (x:ι → A.M.W) :
    arAct A.M.W (s*t) x = arAct A.M.W s (arAct A.M.W t x) := by
  ext k
  simp only [arEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
/-- 用外延性证arAct为单射 -/
theorem injAct2 {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) :
    Function.Injective (arAct A.M.W (matZ ℚ g)) := by
  classical
  have hq:Function.Injective (matZ ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e:(matZ ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (matZ ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1:LinearMap.toMatrix' s*matZ ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x:ι → A.M.W):arAct A.M.W (LinearMap.toMatrix' s) (arAct A.M.W (matZ ℚ g) x) = x := by
    rw [← arActE, h1]
    ext i
    simp []
  exact Function.LeftInverse.injective h2
/-- 推出FMS.rank (ratIm g S)=FMS.rank S -/
theorem evalNeId2 {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) (S:A.M.Sub ι) :
    FMS.rank (ratIm g S) = FMS.rank S := sms12 (injAct2 hg) S
/-- 算术度数中Real.binEntropy非负 -/
theorem binNonneg (U:A.M.Sub Unit):0 ≤ Real.binEntropy (FMS.rank U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((FMS.strictrank.monotone le_top).trans A.mass.le)
end FinOver
end AGG
end APF
end
end

/- P.M50779 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A:AGG} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ:Nat.Primes)
open SMS SMS.Sub
section Cast
variable (R:Type) [CommRing R]
omit [Fintype ι] in
/-- 算术度数中matZ为一 -/
private theorem one8 [DecidableEq ι]:matZ R (1:Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
/-- 证明matZ保持乘法 -/
private theorem cast3 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ):matZ R (s*t) = matZ R s*matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
/-- 推出matZ R (mat76 ℤ f)=mat76 R f -/
private theorem castTransposeEq (f:κ → ι):matZ R (mat76 ℤ f) = mat76 R f := matE112 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
/-- 按定义，把matZ化为转置 -/
private theorem transpose2 (f:κ → ι):matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castTransposeEq R]; rfl
omit [Fintype ι] [Fintype κ] in
/-- 推出reindexMat R e=mat76 R e.symm -/
private theorem mat1297 (e:ι ≃ κ):reindexMat R e = mat76 R e.symm := by
  ext k i
  by_cases h:e i = k <;> simp [reindexMat, mat76, h, e.eq_symm_apply]
end Cast
/-- 改写核对ratIm的等式 -/
private theorem evalNeE (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm (s*t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← Sub.hIdL]
/-- 把BinFm.piSp化为下确界 -/
private theorem equiv4 {K:Type} [Field K] {M:FMS.{0} K} (U:ι → M.Sub Unit) :
    BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm
/-- 核验算术度数中的IsPure -/
private theorem appE4 (S:A.M.Sub ι):(A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPurerank ℓ S).1
/-- A.realize属于(A.pl ℓ).T.C ι -/
private theorem mvPNeIsHom (S:A.M.Sub ι):A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appE4 ℓ S).1
/-- 用T控制A.realize -/
private theorem stepLeN (S:A.M.Sub ι):A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appE4 ℓ S).2.1
/-- 计算realize在顶元处的值 -/
theorem subE2:A.realize ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (appE4 ℓ ⊤) EvalNeZero.card5 (stepLeN ℓ ⊤) (by
    rw [(A.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.mass, mul_one])
/-- 改写证A.realize为底元 -/
theorem subEqBot:A.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (appE4 ℓ ⊥) bot_le (by rw [(A.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 证明realize保持交 -/
theorem comapMatEq (S S':A.M.Sub ι):A.realize ℓ (S ⊓ S') = A.realize ℓ S ⊓ A.realize ℓ S' := by
  classical
  simpa only [one8, comapIffVal4] using A.realize_inf_comap ℓ 1 S S'
/-- 将A.realize化为交 -/
theorem sms4 (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.realize ℓ (restrictedKernel t S) = A.realize ℓ S ⊓ SMS.Sub.comap t ⊥ := by
  rw [A.realize_inf_comap, subEqBot]
/-- 对s归纳，将A.realize化为交 -/
private theorem grpEqInf {J:Type} (s:Finset J) (t:J → Matrix κ ι ℤ) (S:J → A.M.Sub κ) :
    A.realize ℓ (s.inf fun j => (S j).comap (matZ ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.realize ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subE2 ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.realize_inf_comap, ih, inf_assoc, inf_comm (s.inf _)]
/-- 化简证realize与pi换序 -/
theorem grpOverEqSubmSys {J:Type} [Fintype J] (S:J → A.M.Sub ι) :
    A.realize ℓ (SMS.Sub.pi S:A.M.Sub (ι × J)) = SMS.Sub.pi fun j => A.realize ℓ (S j) := by
  have h := grpEqInf ℓ Finset.univ (fun j => mat76 ℤ fun i:ι => (i, j)) S
  simp only [castTransposeEq, ← prodEqUniv] at h
  rw [h, inf_eq_right]
  exact fun x hx => evalSm3.2 fun p => evalSm3.1 (stepLeN ℓ (S p.2) (smsIff.1 hx p.2)) p.1
open Classical in
/-- 把A.realize化为下确界 -/
theorem grpEqUniv (U:ι → A.M.Sub Unit):A.realize ℓ (BinFm.piSp U) =
    Finset.univ.inf fun j => (A.realize ℓ (U j)).comap fun (_:Unit) i => if i = j then 1 else 0 := by
  have h := grpEqInf ℓ Finset.univ (fun j:ι => mat76 ℤ fun _:Unit => j) U
  simp only [castTransposeEq] at h
  rw [equiv4, h]
  refine inf_eq_right.2 fun x hx => evalSm3.2 fun j => ?_
  have := stepLeN ℓ (U j) (comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nId] at this
/-- 把A.realize化为映射 -/
theorem grpOver3 [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (S:A.M.Sub ι) :
    A.realize ℓ (ratIm t S) = (A.realize ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_realize_le ℓ t S)
  have h':matZ ℚ s*matZ ℚ t = 1 := by rw [← cast3, h, one8]
  have e:(1-matZ ℚ t*matZ ℚ s) = matZ ℚ (1-t*s) := by
    rw [← cast3, ← one8 ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [ratIm, comapSm13 h', comapSm13 h, A.realize_inf_comap, e, ← top_inf_eq (Sub.comap _ ⊥), sms4]
  exact inf_le_inf_right _ inf_le_right
/-- 把T化为实数嵌入 -/
theorem relEqReal14 (t:Matrix κ ι ℤ) (S:A.M.Sub ι) {ϑ:ℝ} (h:0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.realize ℓ S).map t) ((A.pl ℓ).T.scale ϑ ((A.realize ℓ S).map t)) =
      ENNReal.ofReal (ϑ*FMS.rank (ratIm t S)) := by
  have e := EvalNeZero.relEqReal11 t (appE4 ℓ S) (sms4 ℓ t S ▸ appE4 ℓ (restrictedKernel t S)) h
  rw [← sms4, (A.isPurerank ℓ S).2, (A.isPurerank ℓ _).2, FMS.rankMapKer (matZ ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FMS.valNonneg5 _)) (mul_nonneg h (FMS.valNonneg5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
/-- 推出A.localReal ℓ t S=0 -/
theorem localImInverse [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (S:A.M.Sub ι) :
    A.localReal ℓ t S = 0 :=
  (A.pl ℓ).T.rel_eq_zero_of_le (grpOver3 ℓ h S).le
/-- 改写证localReal保持加法 -/
theorem relEqEvalNe (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.localReal ℓ (s*t) S+(A.pl ℓ).T.rel (A.realize ℓ (restrictedKernel s (ratIm t S))) ((A.realize ℓ (restrictedKernel (s*t) S)).map t) =
      A.localReal ℓ s (ratIm t S)+A.localReal ℓ t S := by
  have hXY:(A.realize ℓ S).map t ≤ A.realize ℓ (ratIm t S) := A.map_realize_le ℓ t S
  have hK:A.realize ℓ (ratIm t S) ⊓ Sub.comap s ⊥ ⊓ (A.realize ℓ S).map t = (A.realize ℓ S ⊓ Sub.comap (s*t) ⊥).map t := by
    rw [← Sub.comapEqV, comapSm2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁:A.localReal ℓ (s*t) S = A.localReal ℓ s (ratIm t S) +
      (A.pl ℓ).T.rel ((A.realize ℓ (ratIm t S)).map s) (((A.realize ℓ S).map t).map s) := by
    rw [localReal, cast3, ← Sub.hIdL, ← Sub.hIdL]
    exact (A.pl ℓ).T.rel_add (Sub.monoE s hXY) (A.map_realize_le ℓ s (ratIm t S))
  have h₂ := (A.pl ℓ).T.rel8 s hXY
  rw [← (A.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  rw [h₁, sms4, sms4, add_assoc, ← h₂]
  rfl
/-- 用和控制A.localReal -/
theorem localle (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.localReal ℓ (s*t) S ≤ A.localReal ℓ s (ratIm t S)+A.localReal ℓ t S :=
  le_self_add.trans (relEqEvalNe ℓ s t S).le
/-- 将A.localReal化为和 -/
theorem localzsmul {q:ℤ} (hq:q ≠ 0) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.localReal ℓ (q • t) S = A.localReal ℓ t S+ENNReal.ofReal (padicValInt ℓ q*FMS.rank (ratIm t S)) := by
  classical
  have e:matZ ℚ (q • t) = (q:ℚ) • matZ ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)
  have e':(A.realize ℓ S).map (q • t) = (A.pl ℓ).T.scale (padicValInt ℓ q) ((A.realize ℓ S).map t) := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ hC q hq, Sub.hIdL, Matrix.smul_mul, Matrix.one_mul]
  rw [localReal, e, smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (matLeS q t _) (A.map_realize_le ℓ t S), e', relEqReal14 ℓ t S (Nat.cast_nonneg _), localReal]
/-- 将A.localReal化为和 -/
theorem localDiagonal {ι' κ':Type} [Fintype ι'] [Fintype κ'] (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ)
    (S:A.M.Sub ι) (S':A.M.Sub ι') :
    A.localReal ℓ (Matrix.fromBlocks t 0 0 t') (dirSp S S') = A.localReal ℓ t S+A.localReal ℓ t' S' := by
  have e:matZ ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matZ ℚ t) 0 0 (matZ ℚ t') := by
    simp [matZ, Matrix.fromBlocks_map]
  rw [localReal, e, dirSubmodules6, A.realize_directSum, A.realize_directSum, dirSubmodules6, MSys.rel13, localReal, localReal]
/-- 展开核对A.localReal的等式 -/
theorem submatId4 {ι' κ':Type} [Fintype ι'] [Fintype κ'] (e:ι ≃ ι') (f:κ ≃ κ') (t:Matrix κ ι ℤ)
    (S:A.M.Sub ι):A.localReal ℓ (t.submatrix f.symm e.symm) (reindexSp e S) = A.localReal ℓ t S := by
  classical
  have he:mat76 ℤ e*mat76 ℤ e.symm = 1 := by ext; simp [matEqSubmat, mat76, Matrix.one_apply, eq_comm]
  have hf:mat76 ℤ f*mat76 ℤ f.symm = 1 := by ext; simp [matEqSubmat, mat76, Matrix.one_apply, eq_comm]
  have hc:t.submatrix f.symm e.symm*mat76 ℤ e.symm = mat76 ℤ f.symm*t := by
    rw [matEqSubmat f.symm]
    ext; simp [mat76, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁:ratIm (t.submatrix f.symm e.symm) (ratIm (mat76 ℤ e.symm) S) = ratIm (mat76 ℤ f.symm) (ratIm t S) := by
    rw [← evalNeE, hc, evalNeE]
  have h₂ := grpOver3 ℓ he S
  have h₃ := grpOver3 ℓ hf (ratIm t S)
  unfold ratIm at h₁ h₂ h₃
  rw [localReal, reindexSp, mat1297, ← castTransposeEq, h₁, h₂, h₃, Sub.hIdL, hc, ← Sub.hIdL, MSys.rel10 _ hf,
    localReal]
/-- 改写证作用保持localReal -/
theorem act5 (g:renamingGroup MAI) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.localReal ℓ t ((A.act.hom g).app ι S) = A.localReal ℓ t S := by
  rw [localReal, ← (A.act.hom g).app_map, ← A.localAct_realize, ← A.localAct_realize, ← (A.localAct ℓ).map g t _ (mvPNeIsHom ℓ S),
    (A.localAct ℓ).rel g _ (mvPNeIsHom ℓ _) _ ((A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)), localReal]
/-- 化简求A.locJoinDefect的值 -/
theorem mat86 [DecidableEq ι] (S S':A.M.Sub ι) :
    A.locJoinDefect ℓ S S' = A.localDefect ℓ (Matrix.fromCols (1:Matrix ι ι ℤ) 1) (dirSp S S') := by
  have e:matZ ℚ (Matrix.fromCols (1:Matrix ι ι ℤ) (1:Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [matZ, Matrix.fromCols_map, ← matZ, one8]
  rw [localDefect, e, directSumSubmsId, A.realize_directSum, directSumSubmsId, locJoinDefect]
  simp only [Sub.matEqS]
/-- 把A.localDefect化为实数值 -/
theorem toRealE (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.localDefect ℓ t S = (A.localReal ℓ t S).toReal := rfl
/-- 改写得A.localReal ℓ t S≠∞ -/
theorem matNe {t:Matrix κ ι ℤ} {S:A.M.Sub ι} (h:A.globalReal t S ≠ ∞):A.localReal ℓ t S ≠ ∞ := by
  have hℓ:ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 把实数值化为积 -/
private theorem eNNRealEqLog (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ)*A.localReal ℓ t S).toReal = Real.log ℓ*A.localDefect ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), toRealE]
/-- 将A.globalDefect化为实数值 -/
theorem primesReal {t:Matrix κ ι ℤ} {S:A.M.Sub ι} (h:A.globalReal t S ≠ ∞):A.globalDefect t S = (A.globalReal t S).toReal := by
  rw [globalReal, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top h), globalDefect]
  simp only [eNNRealEqLog]
/-- 化简证函数可求和 -/
theorem summGtLog {t:Matrix κ ι ℤ} {S:A.M.Sub ι} (h:A.globalReal t S ≠ ∞) :
    Summable fun ℓ:Nat.Primes => Real.log ℓ*A.localDefect ℓ t S := by
  simpa only [eNNRealEqLog] using ENNReal.summable_toReal h
/-- 逐项，将A.globalReal化为和 -/
theorem primesReal2 {q:ℤ} (hq:q ≠ 0) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.globalReal (q • t) S = A.globalReal t S+ENNReal.ofReal (FMS.rank (ratIm t S)*Real.log |(q:ℝ)|) := by
  have hsum := (hasInt q).mul_left (FMS.rank (ratIm t S))
  have hpos: ∀ ℓ:Nat.Primes, 0 ≤ FMS.rank (ratIm t S)*(Real.log ℓ*padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (FMS.valNonneg5 _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, globalReal, globalReal, ← tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [localzsmul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring
variable (P:Nat.Primes)
/-- 改写证A.red为顶元 -/
theorem redEqTop:A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  FMS.aEqB4 le_top (by rw [A.rank_red, FMS.rankmass, FMS.rankmass, A.mass, (A.res P).mass])
/-- 改写证A.red为底元 -/
theorem redEqBot:A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (FMS.aEqB4 bot_le (by rw [A.rank_red, FMS.rank_bot, FMS.rank_bot])).symm
/-- 用A.red P S'控制映射 -/
private theorem redBd2 {t:Matrix κ ι ℤ} {S:A.M.Sub ι} {S':A.M.Sub κ} (h:S.map (matZ ℚ t) ≤ S') :
    (A.red P S).map (matZ _ t) ≤ A.red P S' := (A.map_red_le_and_rel_le P t S).1.trans ((A.red P).monotone h)
/-- 双向比较证red与piSp换序 -/
theorem redEqMonomial (U:ι → A.M.Sub Unit):A.red P (BinFm.piSp U) = BinFm.piSp fun j => A.red P (U j) := by
  classical
  rw [equiv4, equiv4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne16 _ ι) fun j => ?_)
  · rw [← castTransposeEq]
    exact comapSmIff3.1 (redBd2 P (comapSmIff3.2 (castTransposeEq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transpose2]
    exact redBd2 P (transpose2 ℚ _ ▸ matLeUniv U j)
/-- 双向比较证red与pi换序 -/
theorem redEqSubmSys {J:Type} [Fintype J] (S:J → A.M.Sub ι) :
    A.red P (SMS.Sub.pi S:A.M.Sub (ι × J)) = SMS.Sub.pi fun j => A.red P (S j) := by
  classical
  rw [prodEqUniv fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne32 _ ι J) fun j => ?_)
  · rw [← castTransposeEq, prodEqUniv]
    exact comapSmIff3.1 (redBd2 P (comapSmIff3.2 (castTransposeEq ℚ _ ▸ Finset.inf_le hj)))
  · rw [← transpose2]
    exact redBd2 P (transpose2 ℚ _ ▸ matLeProdSubms S j)
/-- 用交控制A.red -/
theorem redBd (t:Matrix κ ι ℤ) (S:A.M.Sub ι) (S':A.M.Sub κ) :
    A.red P (S ⊓ S'.comap (matZ ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap (matZ _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (comapSmIff3.1 (redBd2 P (comapSmIff3.2 inf_le_right)))
/-- 线性组合估计和的上界 -/
theorem redBd5 (t:Matrix κ ι ℤ) (S:A.M.Sub ι) (X:(A.res P).M.Sub ι) (h:A.localReal P t S ≠ ∞) :
    RLat.rkDist (A.red P (ratIm t S)) (X.map (matZ _ t):(A.res P).M.Sub κ) +
      RLat.rkDist (A.red P (restrictedKernel t S)) (X ⊓ SMS.Sub.comap (matZ _ t) ⊥) ≤
    RLat.rkDist (A.red P S) X+2*A.localDefect P t S := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P t S
  have hkerAux:A.red P (restrictedKernel t S) ≤ A.red P S ⊓ Sub.comap (matZ _ t) ⊥ := redEqBot (ι := κ) P ▸ redBd P t S ⊥
  have h₁:RLat.rkDist (A.red P (ratIm t S)) ((A.red P S).map (matZ _ t):(A.res P).M.Sub κ) ≤ A.localDefect P t S := by
    rw [FMS.subE3 hle, ← FMS.relEqSub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂:RLat.rkDist (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (matZ _ t) ⊥) =
      RLat.rkDist (A.red P (ratIm t S)) ((A.red P S).map (matZ _ t):(A.res P).M.Sub κ) := by
    have e := FMS.rankMapKer (matZ ℚ t) S
    have e' := FMS.rankMapKer (matZ _ t) (A.red P S)
    rw [RLat.supInfCommEq, FMS.subE3 hkerAux, FMS.subE3 hle, A.rank_red, A.rank_red]
    rw [A.rank_red] at e'
    linarith
  have h₃ := FMS.subBd17 (matZ _ t) (A.red P S) X
  have h₄ := RLat.relBd4 (A.red P (ratIm t S)) ((A.red P S).map (matZ _ t):(A.res P).M.Sub κ)
    (X.map (matZ _ t))
  have h₅ := RLat.relBd4 (A.red P (restrictedKernel t S)) (A.red P S ⊓ Sub.comap (matZ _ t) ⊥)
    (X ⊓ Sub.comap (matZ _ t) ⊥)
  linarith
end AGG
end APF
end
end

/- P.M97536 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ:Type}
/-- 算术度数中matZ为一 -/
theorem one8 [DecidableEq ι]:matZ ℚ (1:Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 算术度数中matZ为零 -/
theorem matEqZero27:matZ ℚ (0:Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
/-- 证明matZ保持乘法 -/
theorem cast3 [Fintype κ] (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ):matZ ℚ (s*t) = matZ ℚ s*matZ ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
/-- 证明matZ保持减法 -/
theorem cast4 (s t:Matrix κ ι ℤ):matZ ℚ (s-t) = matZ ℚ s-matZ ℚ t := Matrix.map_sub _ Int.cast_sub _ _
/-- 证明matZ与数乘相容 -/
theorem mat148 (q:ℤ) (t:Matrix κ ι ℤ):matZ ℚ (q • t) = (q:ℚ) • matZ ℚ t := by ext; simp
/-- matZ与fromCols换序 -/
theorem mat118 (t:Matrix κ ι ℤ) (t':Matrix κ ι' ℤ) :
    matZ ℚ (fromCols t t') = fromCols (matZ ℚ t) (matZ ℚ t') := Matrix.fromCols_map _ _ _
/-- matZ与fromRows换序 -/
theorem matEqRows (t:Matrix κ ι ℤ) (t':Matrix κ' ι ℤ) :
    matZ ℚ (fromRows t t') = fromRows (matZ ℚ t) (matZ ℚ t') := Matrix.fromRows_map _ _ _
/-- 化简证matZ与fromBlocks换序 -/
theorem mat140 (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ) :
    matZ ℚ (fromBlocks t 0 0 t') = fromBlocks (matZ ℚ t) 0 0 (matZ ℚ t') := by
  simp [matZ, Matrix.fromBlocks_map]
/-- 算术度数中matZ为单射 -/
theorem injMat11:Function.Injective (matZ ℚ:Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective
variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
/-- 算术度数中有0<denMat t -/
theorem valPos34 (t:Matrix κ ι ℚ):0 < denMat t := Finset.prod_pos fun _ _ => Rat.den_pos _
/-- 用外延性，将matZ化为数乘 -/
theorem matEqMat (t:Matrix κ ι ℚ):matZ ℚ (mat195 t) = (denMat t:ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩:(t k i).den ∣ denMat t :=
    Finset.dvd_prod_of_mem (fun p:κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int:(denMat t:ℚ)*t k i = ((c*(t k i).num:ℤ):ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, mat195, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]
/-- 使matZ ℚ u与(q:ℚ)•t相等 -/
theorem finEqMap (t:Matrix κ ι ℚ): ∃ (q:ℤ) (u:Matrix κ ι ℤ), q ≠ 0 ∧ matZ ℚ u = (q:ℚ) • t :=
  ⟨denMat t, mat195 t, by exact_mod_cast (valPos34 t).ne', by exact_mod_cast matEqMat t⟩
/-- 选取q满足matZ -/
theorem qNeMat (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ): ∃ (q:ℤ) (u:Matrix κ ι ℤ) (u':Matrix κ' ι' ℤ),
    q ≠ 0 ∧ matZ ℚ u = (q:ℚ) • t ∧ matZ ℚ u' = (q:ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := finEqMap t
  obtain ⟨q', u', hq', h'⟩ := finEqMap t'
  refine ⟨q*q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [mat148, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [mat148, h', smul_smul, Int.cast_mul]
section Ring
variable {R:Type} [CommRing R] {M:SMS.{0} R} {X:M.Sub ι} {t t':Matrix κ ι R}
/-- 改写得arAct M.W t x=arAct M.W t' x -/
theorem arAct88 (h:X ≤ comap (t-t') ⊥) {x} (hx:x ∈ X.1):arAct M.W t x = arAct M.W t' x := by
  have := subIff3.1 (sysActIff.1 (h hx))
  rwa [arAct8, sub_eq_zero] at this
/-- 改写得X.map t=X.map t' -/
theorem coeCongrEq (h:X ≤ comap (t-t') ⊥):X.map t = X.map t' :=
  aEqB fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [arAct88 h hx]
/-- 推出X⊓comap t⊥=X⊓comap t'⊥ -/
theorem kercongr (h:X ≤ comap (t-t') ⊥):X ⊓ comap t ⊥ = X ⊓ comap t' ⊥ :=
  aEqB fun _ => and_congr_right fun hx => sysActIff.trans (arAct88 h hx ▸ sysActIff.symm)
/-- 把映射化为交 -/
theorem dirEqComap4 [DecidableEq ι'] (X:M.Sub ι) (X':M.Sub ι') (t:Matrix κ ι R) (t':Matrix κ ι' R) :
    (X.directSum X' ⊓ comap (fromCols t t') ⊥).map (fromCols (0:Matrix ι' ι R) (1:Matrix ι' ι' R)) =
      X' ⊓ comap t' (X.map t) := aEqB fun y => by
  simp only [specIffTop, iffIff, dirIffInl, sysActIff, subIff3, arAct6, arEqZero, arEqEval, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change arAct M.W t (-x)+arAct M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]
/-- 计算directSum在底元处的值 -/
theorem dirEqComap3 [DecidableEq ι'] (X:M.Sub ι) (X':M.Sub ι') (t:Matrix κ ι R) (t':Matrix κ ι' R) :
    X.directSum X' ⊓ comap (fromCols t t') ⊥ ⊓ comap (fromCols (0:Matrix ι' ι R) (1:Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap t ⊥).directSum ⊥ := aEqB fun x => by
  simp only [iffIff, dirIffInl, sysActIff, subIff3, arAct6, arEqZero, arEqEval, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]
/-- 计算directSum在底元处的值 -/
theorem dirEqComap2 (X:M.Sub ι) (X':M.Sub ι') (t:Matrix κ ι R) (t':Matrix κ' ι' R) :
    X.directSum X' ⊓ comap (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap t ⊥).directSum (X' ⊓ comap t' ⊥) := aEqB fun x => by
  simp only [iffIff, dirIffInl, sysActIff, subIff3, arEqElim2, arEqZero, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring
variable {A:AGG} {S:A.M.Sub ι}
/-- 改写得ratIm u S=S.map t -/
theorem suppEqStep {t:Matrix κ ι ℚ} {u:Matrix κ ι ℤ} {q:ℚ} (hq:q ≠ 0) (h:matZ ℚ u = q • t)
    (S:A.M.Sub ι):ratIm u S = S.map t := by rw [ratIm, h, smulSmulEq hq.isUnit]
/-- 将restrictedKernel化为交 -/
theorem idealEqRH {t:Matrix κ ι ℚ} {u:Matrix κ ι ℤ} {q:ℚ} (hq:q ≠ 0) (h:matZ ℚ u = q • t)
    (S:A.M.Sub ι):restrictedKernel u S = S ⊓ comap t ⊥ := by rw [restrictedKernel, h, comapSm6 hq.isUnit]
/-- 改写核对ratIm的等式 -/
theorem evalNeE (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm (s*t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← SMS.Sub.hIdL]
/-- ratIm与restrictedKernel换序 -/
theorem evalNe4 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    ratIm t (restrictedKernel (s*t) S) = restrictedKernel s (ratIm t S) := by rw [restrictedKernel, cast3, ← comapEqV, ratIm, comapSm2]
/-- 改写求restrictedKernel的值 -/
theorem sms8 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):restrictedKernel t (restrictedKernel (s*t) S) = restrictedKernel t S := by
  rw [restrictedKernel, restrictedKernel, cast3, ← comapEqV, inf_assoc, ← comapSmId3, inf_bot_eq]
omit [Fintype κ] in
/-- 化简求arAct的值 -/
theorem arAct15 (e:ι ≃ κ) (x:ι → A.M.W):arAct A.M.W (reindexMat ℚ e) x = fun k => x (e.symm k) :=
  arAct10 e.symm _ (fun k => by simp [reindexMat]) (fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]) x
/-- 属于(reindexSp e S).1的判据 -/
theorem iffSub {e:ι ≃ κ} {x:κ → A.M.W}:x ∈ (reindexSp e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [arAct15] using hz
  · exact fun h => ⟨_, h, by simp [arAct15]⟩
/-- 把arAct化为x (.inl i) -/
theorem arEqInl (x:ι ⊕ κ → A.M.W):arAct A.M.W (matZ ℚ (projLeftMat ι κ)) x = fun i => x (.inl i) :=
  arAct10 Sum.inl _ (fun k => by simp [projLeftMat]) (fun k i h => by simp [projLeftMat, h]) x
omit [Fintype ι] in
/-- 用外延性，把arAct化为Sum.elim -/
theorem arHom (x:κ → A.M.W):arAct A.M.W (matZ ℚ (inclRightMat ι κ)) x = Sum.elim (0:ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [arEqSum, inclRightMat]
omit [Fintype ι] [Fintype κ] in
/-- 用外延性，将elim值化为x -/
theorem elimEqX {W:Type} (x:ι ⊕ κ → W):Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl
/-- 化简求restrictedKernel的值 -/
theorem matEqEvalNe (X:A.M.Sub (ι ⊕ κ)):restrictedKernel (projLeftMat ι κ) X = dirSp ⊥ (flat X) := aEqB fun x => by
  simp only [iffIff, sysActIff, dirIffInl, subIff3, arEqInl, arHom]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, elimEqX]
/-- 将ratIm值化为dirSp⊥X -/
theorem evalNeEqBot (X:A.M.Sub κ):ratIm (inclRightMat ι κ) X = dirSp ⊥ X := aEqB fun y => by
  simp only [specIffTop, dirIffInl, subIff3, arHom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, elimEqX]⟩
/-- 把映射化为reindexSp -/
theorem submatId11 (e:ι ≃ ι') (f:κ ≃ κ') (t:Matrix κ ι ℚ) (S:A.M.Sub ι) :
    (reindexSp e S).map (t.submatrix f.symm e.symm) = reindexSp f (S.map t) := by
  refine Subtype.ext ?_
  simp only [arAct14, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [arAct15, arAct18, Function.comp_def]
/-- 计算reindexSp在底元处的值 -/
theorem comapSm37 (e:ι ≃ ι') (f:κ ≃ κ') (t:Matrix κ ι ℚ) (S:A.M.Sub ι) :
    reindexSp e S ⊓ comap (t.submatrix f.symm e.symm) ⊥ = reindexSp e (S ⊓ comap t ⊥) := aEqB fun x => by
  simp only [iffIff, iffSub, sysActIff, subIff3, arAct18, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => arAct A.M.W t (fun i => x (e i)) k = 0)
/-- 核对reindexSp对秩的影响 -/
theorem subMatEq3 (e:ι ≃ κ) (S:A.M.Sub ι):FMS.rank (reindexSp e S) = FMS.rank S := by
  have:S ⊓ comap (reindexMat ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := subIff3.1 (sysActIff.1 hx.2)
    rw [arAct15] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FMS.rankMapKer (reindexMat ℚ e) S, this, FMS.rank_bot, add_zero]
variable (d:ArakDeg A)
/-- 由同余性得d.deg T=d.deg S -/
theorem deg8 (e:ι ≃ κ) (hS:A.StepGen S) {T:A.M.Sub κ} (h: ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (aEqB fun x => (h x).trans iffSub.symm)
/-- 改写证线性组合得d.deg S=0 -/
theorem degEqZero3 [IsEmpty ι] (S:A.M.Sub ι):d.deg S = 0 := by
  have hS:A.StepGen S := sId2 ⊥ S ▸ sub21
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (smsSubmodules hS hS)
  rw [sId2 (reindexSp _ _) S, d.directSum S S hS hS] at h
  linarith
/-- 按定义，将d.deg展开为求和 -/
theorem subEqDeg (J:Type) [Fintype J]: ∀ S:J → A.M.Sub ι, (∀ j, A.StepGen (S j)) →
    d.deg (pi S:A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S:J → A.M.Sub ι, (∀ j, A.StepGen (S j)) →
    d.deg (pi S:A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg8 d ((Equiv.refl ι).prodCongr e) (smsSub3 fun j => hS (e j)) fun x => ?_
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero3 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS': ∀ j, A.StepGen (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.directSum _ _ (hS none) (smsSub3 hS')]
    let e:ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg8 d e (smsSubmodules (hS none) (smsSub3 hS')) fun x => ?_
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 按定义，将d.deg展开为求和 -/
theorem deg3 {U:ι → A.M.Sub Unit} (h: ∀ j, A.StepGen (U j)):d.deg (BinFm.piSp U) = ∑ j, d.deg (U j) := by
  rw [← subEqDeg d ι U h]
  refine deg8 d (Equiv.uniqueProd ι Unit) (smsSub3 h) fun x => ?_
  rw [BinFm.iffEquiv, smsIff]
  rfl
/-- 化简证双向比较证d.deg为零 -/
theorem degEqZero:d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit:d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ sub21) (by
    simpa [FMS.rank_bot] using d.step ⊥ A.subMem3)
  have e:(⊥ : A.M.Sub ι) = BinFm.piSp fun _ => ⊥ := aEqB fun x => by
    simp only [BinFm.iffEquiv, subIff3, funext_iff, forall_const, Pi.zero_apply]
  rw [e, deg3 d fun _ => sub21, unit, Finset.sum_const_zero]
/-- 化简证双向比较证d.deg为零 -/
theorem degEqZero2:d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit:d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ sub24) (by
    simpa [FMS.rankmass, A.mass] using d.step ⊤ A.subMem2)
  have e:(⊤ : A.M.Sub ι) = BinFm.piSp fun _ => ⊤ := aEqB fun x => by
    simp only [BinFm.iffEquiv, xMemSub, implies_true]
  rw [e, deg3 d fun _ => sub24, unit, Finset.sum_const_zero]
end MatCalculus
end APF
end
end

/- P.M33949 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 以对数和定义PrimesReal -/
def PrimesReal (f:Nat.Primes → ℝ≥0∞):Prop := ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*f ℓ ≠ ∞
namespace PrimesReal
variable {f g:Nat.Primes → ℝ≥0∞}
/-- 化简验证PrimesReal -/
theorem aevalIff:PrimesReal fun _ => 0 := by simp [PrimesReal]
/-- 逐项比较得PrimesReal f -/
theorem mono (hg:PrimesReal g) (h: ∀ ℓ, f ℓ ≤ g ℓ):PrimesReal f :=
  ne_top_of_le_ne_top hg (tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
/-- 化简传递PrimesReal条件 -/
theorem add (hf:PrimesReal f) (hg:PrimesReal g):PrimesReal fun ℓ => f ℓ+g ℓ := by
  simp only [PrimesReal, mul_add, tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
/-- 化简证转换数域得f ℓ≠∞ -/
theorem comapTop (hf:PrimesReal f) (ℓ:Nat.Primes):f ℓ ≠ ∞ := fun h => by
  have hl:0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
/-- 化简证函数可求和 -/
theorem summGtLog4 (hf:PrimesReal f):Summable fun ℓ:Nat.Primes => Real.log ℓ*(f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
/-- 改写证函数可求和 -/
theorem summGtToReal (hf:PrimesReal f) {w:Nat.Primes → ℝ} {c:ℝ} (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ) :
    Summable fun ℓ => w ℓ*(f ℓ).toReal :=
  (hf.summGtLog4.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end PrimesReal
namespace AGG
variable {A:AGG}
/-- 用外延性，把A.localReal化为T -/
private theorem matEqRel2 (ℓ:Nat.Primes) (S S':A.M.Sub Unit) :
    A.localReal ℓ (Matrix.fromCols (1:Matrix Unit Unit ℤ) 1) (dirSp S S') =
      (A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S') := by
  have:matZ ℚ (Matrix.fromCols (1:Matrix Unit Unit ℤ) (1:Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matZ]
  rw [localReal, this, A.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]
variable (A) in
/-- 由A.M.Sub构造InrInlH3 -/
abbrev InrInlH3 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toSMS.Sub Unit
/-- 赋予A.InrInlH3模律 -/
instance:IsModularLattice A.InrInlH3 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩
/-- 将A.realize ℓ S)代入(S, -/
def cutWtGt (S:A.M.Sub Unit):A.InrInlH3 := (S, fun ℓ => A.realize ℓ S)
namespace InrInlH3
/-- 用T定义adjTop -/
def adjTop (a:A.InrInlH3) (ℓ:Nat.Primes):ℝ≥0∞ := (A.pl ℓ).T.rel (A.realize ℓ a.1) (a.2 ℓ)
/-- 要求ValH含word及le -/
structure ValH (a:A.InrInlH3):Prop where
  word:A.StepGen a.1
  le: ∀ ℓ, a.2 ℓ ≤ A.realize ℓ a.1
  fin:PrimesReal a.adjTop
variable {a b:A.InrInlH3}
/-- 推出(cutWtGt S).adjTop ℓ=0 -/
theorem valEqZero598 (S:A.M.Sub Unit) (ℓ:Nat.Primes):(cutWtGt S).adjTop ℓ = 0 := (A.pl ℓ).T.rel_eq_zero_of_le le_rfl
/-- 由单调性得(cutWtGt S).ValH -/
theorem val12 {S:A.M.Sub Unit} (h:A.StepGen S):(cutWtGt S).ValH :=
  ⟨h, fun _ => le_rfl, PrimesReal.aevalIff.mono fun ℓ => (valEqZero598 S ℓ).le⟩
/-- 由comapMatEq推得addEqRel2 -/
theorem addEqRel2 (ha:a.ValH) (hb:b.ValH) (ℓ:Nat.Primes) :
    (a ⊔ b).adjTop ℓ+(a ⊓ b).adjTop ℓ =
      a.adjTop ℓ+b.adjTop ℓ+(A.pl ℓ).T.rel (A.realize ℓ (a.1 ⊔ b.1)) (A.realize ℓ a.1 ⊔ A.realize ℓ b.1) := by
  have hle:A.realize ℓ a.1 ⊔ A.realize ℓ b.1 ≤ A.realize ℓ (a.1 ⊔ b.1) := (A.realize ℓ).mono.le_map_sup _ _
  simp only [adjTop, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatEq, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel5 (ha.le ℓ) (hb.le ℓ), add_comm]
variable (d:ArakDeg A)
include d
/-- 用summable推出PrimesReal -/
theorem relGt7 (ha:a.ValH) (hb:b.ValH) :
    PrimesReal fun ℓ => (A.pl ℓ).T.rel (A.realize ℓ (a.1 ⊔ b.1)) (A.realize ℓ a.1 ⊔ A.realize ℓ b.1) := by
  simp only [← matEqRel2]
  exact d.summable _ _ (smsSubmodules ha.word hb.word)
/-- 由单调性得(a⊔b).ValH -/
theorem ValH.smEqTop (ha:a.ValH) (hb:b.ValH):(a ⊔ b).ValH where
  word := smsSup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.realize ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt7 d ha hb)).mono fun ℓ =>
    le_self_add.trans (addEqRel2 ha hb ℓ).le
/-- 由单调性得(a⊓b).ValH -/
theorem ValH.degLeN (ha:a.ValH) (hb:b.ValH):(a ⊓ b).ValH where
  word := smsInf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt7 d ha hb)).mono fun ℓ =>
    le_add_self.trans (addEqRel2 ha hb ℓ).le
/-- 由mul_add推得toReal2 -/
theorem toReal2 (ha:a.ValH) (hb:b.ValH) {w:Nat.Primes → ℝ} {c:ℝ}
    (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ) :
    ∑' ℓ, w ℓ*((a ⊔ b).adjTop ℓ).toReal + ∑' ℓ, w ℓ*((a ⊓ b).adjTop ℓ).toReal =
      ∑' ℓ, w ℓ*(a.adjTop ℓ).toReal + ∑' ℓ, w ℓ*(b.adjTop ℓ).toReal + ∑' ℓ, w ℓ*A.locJoinDefect ℓ a.1 b.1 := by
  have hs := relGt7 d ha hb
  rw [← ((ha.smEqTop d hb).fin.summGtToReal hw).tsum_add ((ha.degLeN d hb).fin.summGtToReal hw),
    ← (ha.fin.summGtToReal hw).tsum_add (hb.fin.summGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summGtToReal hw).add (hb.fin.summGtToReal hw)).tsum_add (hs.summGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.smEqTop d hb).fin.comapTop ℓ) ((ha.degLeN d hb).fin.comapTop ℓ),
    addEqRel2 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapTop ℓ) (hs.comapTop ℓ),
    ENNReal.toReal_add (ha.fin.comapTop ℓ) (hb.fin.comapTop ℓ), mul_add, mul_add]
  rfl
end InrInlH3
variable {r:ℕ} {Y Z:ℤ → A.M.Sub Unit}
/-- 逐点证cutWtGt为底元 -/
theorem subEqBot13:cutWtGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)
/-- 由单调性证cutWtGt单调 -/
theorem monotoneSub2:Monotone (cutWtGt:A.M.Sub Unit → A.InrInlH3) := fun _ _ h => ⟨h, fun ℓ => (A.realize ℓ).mono h⟩
/-- 改写核对cutWtGt条件 -/
theorem monotoneAntitoneGt (hY:NumRk10.AntiTopInfLeRightLe r Y):NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩
/-- 由NumRk10.conv构造convA -/
def convA (r:ℕ) (Y Z:ℤ → A.M.Sub Unit) (i:ℤ):A.InrInlH3 :=
  NumRk10.conv r (fun j => cutWtGt (Y j)) (fun j => cutWtGt (Z j)) i
/-- 核对(convA r Y Z i).1与conv相等 -/
theorem convE (i:ℤ):(convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a:A.InrInlH3 => a.1) (fun _ _ => rfl) rfl
/-- 核对convA与上确界相等 -/
theorem convEqIcc (i:ℤ) (ℓ:Nat.Primes) :
    (convA r Y Z i).2 ℓ = (Finset.Icc (-(r:ℤ)) r).sup fun j => A.realize ℓ (Y j ⊓ Z (i-j)) := by
  simp only [comapMatEq]
  exact Finset.apply_sup_eq_sup_comp (fun a:A.InrInlH3 => a.2 ℓ) (fun _ _ => rfl) rfl
/-- 展开得(convA r Y Z i).ValH -/
theorem convVal (d:ArakDeg A) (h: ∀ j, A.StepGen (Y j) ∧ A.StepGen (Z j)) (i:ℤ):(convA r Y Z i).ValH := by
  unfold convA NumRk10.conv
  exact Finset.sup_induction (subEqBot13 ▸ InrInlH3.val12 sub21) (fun _ ha _ hb => InrInlH3.ValH.smEqTop d ha hb)
    fun j _ => (InrInlH3.val12 (h j).1).degLeN d (InrInlH3.val12 (h (i-j)).2)
/-- 由valEqZero598推得iocBd2 -/
theorem iocBd2 (d:ArakDeg A) (hY:NumRk10.AntiTopInfLeRightLe r Y) (hZImpl:NumRk10.AntiTopInfLeRightLe r Z) {q:ℕ}
    (hq:2*r ≤ 2^q) (h0:Y (-r) = Z (-r)) (h: ∀ j, A.StepGen (Y j) ∧ A.StepGen (Z j))
    (χ:A.M.Sub Unit → ℝ) (h₀:χ ⊥ = 0) {w:Nat.Primes → ℝ} {c:ℝ} (hw: ∀ ℓ, |w ℓ| ≤ c*Real.log ℓ)
    {e:ℝ} (hχ: ∀ S S', A.StepGen S → A.StepGen S' →
      χ S+χ S' + ∑' ℓ, w ℓ*A.locJoinDefect ℓ S S'-e ≤ χ (S ⊔ S')+χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r:ℤ)) r, (χ (Y i)+χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2*r:ℤ)) (2*r), ∑' ℓ, w ℓ*((convA r Y Z i).adjTop ℓ).toReal-2^q*(q+1)*e ≤
      ∑ i ∈ Finset.Ioc (-(2*r:ℤ)) (2*r), χ (NumRk10.conv r Y Z i) := by
  have key := NumRk10.iocBd (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl) hq (congrArg cutWtGt h0) InrInlH3.ValH
    (fun j => ⟨InrInlH3.val12 (h j).1, InrInlH3.val12 (h j).2⟩) (fun _ _ => InrInlH3.ValH.smEqTop d)
    (fun _ _ => InrInlH3.ValH.degLeN d) (fun a => χ a.1 - ∑' ℓ, w ℓ*(a.adjTop ℓ).toReal)
    (by rw [← subEqBot13]; simp only [InrInlH3.valEqZero598]; simpa [cutWtGt] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := InrInlH3.toReal2 d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [InrInlH3.valEqZero598, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convE]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convA, cutWtGt] at this ⊢; linarith)
end AGG
end APF
end
end

/- P.M66627 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A:AGG} {S:A.M.Sub ι} {S':A.M.Sub ι'}
/-- 改写证t换成t'不改变localReal -/
theorem grpSmEq (ℓ:Nat.Primes) {t t':Matrix κ ι ℤ} (h:S ≤ comap (matZ ℚ t-matZ ℚ t') ⊥) :
    A.localReal ℓ t S = A.localReal ℓ t' S := by
  have hEq34:A.realize ℓ S ≤ comap (t-t') ⊥ := by
    rw [← inf_eq_left.2 h, ← cast4, sms4]
    exact inf_le_right
  rw [localReal, localReal, coeCongrEq h, coeCongrEq hEq34]
/-- 将A.localReal化为和 -/
theorem fromCols2 [DecidableEq ι'] (ℓ:Nat.Primes) {t:Matrix κ ι ℤ} {t':Matrix κ ι' ℤ}
    (h:ratIm t' S' ≤ ratIm t S) :
    A.localReal ℓ t S = A.localReal ℓ (fromCols t t') (dirSp S S') +
      A.localReal ℓ (fromCols (0:Matrix ι' ι ℤ) (1:Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (dirSp S S')) := by
  have hle:(A.realize ℓ S).map t ⊔ (A.realize ℓ S').map t' ≤ A.realize ℓ (ratIm t S) :=
    sup_le (A.map_realize_le ℓ t S) ((A.map_realize_le ℓ t' S').trans ((A.realize ℓ).monotone h))
  have hproj := dirEqComap4 S S' (matZ ℚ t) (matZ ℚ t')
  rw [inf_eq_left.2 (comapSmIff3.1 h)] at hproj
  rw [localReal, localReal, localReal, sms4, A.realize_directSum, dirEqComap4, restrictedKernel, mat118, mat118, matEqZero27,
    one8, hproj, (A.pl ℓ).T.rel_inf, ← MSys.rel6, directSumSubmsId, directSumSubmsId, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, MSys.rel7]
/-- 化简核对A.globalDefect的等式 -/
theorem summEq {t:Matrix κ ι ℤ} {t':Matrix κ' ι' ℤ} (h: ∀ ℓ, A.localReal ℓ t S = A.localReal ℓ t' S') :
    A.globalDefect t S = A.globalDefect t' S' := by simp only [globalDefect, toRealE, h]
/-- 化简得A.globalDefect t S=0 -/
theorem valEqZero331 {t:Matrix κ ι ℤ} (h: ∀ ℓ, A.localReal ℓ t S = 0):A.globalDefect t S = 0 := by
  simp [globalDefect, toRealE, h]
/-- 推出A.globalDefect t S=0 -/
theorem globalInverse [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1):A.globalDefect t S = 0 :=
  valEqZero331 fun ℓ => localImInverse ℓ h S
/-- 以对数和定义logSumA -/
def logSumA (f:Nat.Primes → ℝ≥0∞):ℝ≥0∞ := ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*f ℓ
/-- 证明logSumA保持加法 -/
theorem logSumE (f g:Nat.Primes → ℝ≥0∞):logSumA (fun ℓ => f ℓ+g ℓ) = logSumA f+logSumA g := by
  simp only [logSumA, mul_add, tsum_add]
/-- 把A.globalReal化为logSumA -/
theorem primesEqSum (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.globalReal t S = logSumA fun ℓ => A.localReal ℓ t S := rfl
/-- 改写证对数非负 -/
theorem logNonneg39 (q:ℤ):0 ≤ Real.log |(q:ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q
variable (d:ArakDeg A)
include d
/-- 把和化为实数值 -/
theorem addEqPrimes (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ) :
    A.globalDefect t S+A.globalDefect t' S' = (logSumA fun ℓ => A.localReal ℓ t S+A.localReal ℓ t' S').toReal := by
  rw [logSumE, primesReal (d.summable t S hS), primesReal (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), primesEqSum, primesEqSum]
/-- 逐点，将A.globalDefect化为和 -/
theorem add376 {μ':Type} [Fintype μ'] {X:A.M.Sub μ} (hX:A.StepGen X) (hS:A.StepGen S) (hS':A.StepGen S')
    {u:Matrix μ' μ ℤ} {t:Matrix κ ι ℤ} {t':Matrix κ' ι' ℤ}
    (h: ∀ ℓ, A.localReal ℓ u X = A.localReal ℓ t S+A.localReal ℓ t' S'):A.globalDefect u X = A.globalDefect t S+A.globalDefect t' S' := by
  rw [addEqPrimes d hS hS', primesReal (d.summable u X hX), primesEqSum, funext h]
/-- 将A.globalDefect化为和 -/
theorem globalzsmul (hS:A.StepGen S) {q:ℤ} (hq:q ≠ 0) (t:Matrix κ ι ℤ) :
    A.globalDefect (q • t) S = A.globalDefect t S+FMS.rank (ratIm t S)*Real.log |(q:ℝ)| := by
  rw [primesReal (d.summable _ S hS), primesReal (d.summable t S hS), primesReal2 hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (FMS.valNonneg5 _) (logNonneg39 q))]
/-- 逐点证globalDefect保持加法 -/
theorem globalKernel (hS:A.StepGen S) (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) :
    A.globalDefect (s*t) S+A.globalDefect t (restrictedKernel (s*t) S) = A.globalDefect s (ratIm t S)+A.globalDefect t S := by
  rw [addEqPrimes d hS (subSubmSys _ hS), addEqPrimes d (sub16 _ hS) hS]
  refine congrArg (fun f => (logSumA f).toReal) (funext fun ℓ => ?_)
  rw [← relEqEvalNe, ← evalNe4]
  rfl
/-- 将d.intDefect化为和 -/
theorem intE3 (hS:A.StepGen S) {q:ℤ} (hq:q ≠ 0) (t:Matrix κ ι ℤ) :
    d.intDefect S (q • t) = d.intDefect S t+FMS.rank (ratIm t S)*Real.log |(q:ℝ)| := by
  have hq':(q:ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [ArakDeg.intDefect, ArakDeg.intDefect, globalzsmul d hS hq, suppEqStep hq' (mat148 q t), idealEqRH hq' (mat148 q t), add_assoc]
/-- 改写证t换成t'不改变intDefect -/
theorem int7 {t t':Matrix κ ι ℤ} (h:S ≤ comap (matZ ℚ t-matZ ℚ t') ⊥):d.intDefect S t = d.intDefect S t' := by
  rw [ArakDeg.intDefect, ArakDeg.intDefect, summEq fun ℓ => grpSmEq ℓ h, restrictedKernel, kercongr h, ratIm, coeCongrEq h]
/-- 环化简得d.intDefect S t=0 -/
theorem intEqZero3 {t:Matrix κ ι ℤ} (h:ratIm t S = ⊥):d.intDefect S t = 0 := by
  have hkerAux:restrictedKernel t S = S := inf_eq_left.2 (comapSmIff3.1 h.le)
  have hUnfoldE:A.globalDefect t S = 0 := valEqZero331 fun ℓ => (A.pl ℓ).T.rel_eq_zero_of_le (by
    rw [show S.map (matZ ℚ t) = ⊥ from h, subEqBot]
    exact bot_le)
  rw [ArakDeg.intDefect, hkerAux, h, hUnfoldE, degEqZero]
  ring
/-- 将d.intDefect化为差 -/
theorem intEqDeg [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) :
    d.intDefect S t = d.deg S-d.deg (ratIm t S) := by
  have h':matZ ℚ s*matZ ℚ t = 1 := by rw [← cast3, h, one8]
  rw [ArakDeg.intDefect, globalInverse h, restrictedKernel, comapSmEqBot h', inf_bot_eq, degEqZero, sub_zero, add_zero]
/-- 环化简，将d.intDefect化为和 -/
theorem int14 (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ) :
    d.intDefect (dirSp S S') (fromBlocks t 0 0 t') = d.intDefect S t+d.intDefect S' t' := by
  rw [ArakDeg.intDefect, add376 d (smsSubmodules hS hS') hS hS' fun ℓ => localDiagonal ℓ t t' S S', restrictedKernel, ratIm,
    mat140, dirEqComap2, dirSubmodules6, d.directSum _ _ hS hS', d.directSum _ _ (subSubmSys t hS) (subSubmSys t' hS'),
    d.directSum _ _ (sub16 _ hS) (sub16 _ hS'), ArakDeg.intDefect, ArakDeg.intDefect]
  ring
/-- 改写核对d.intDefect的等式 -/
theorem int23 (e:ι ≃ ι') (f:κ ≃ κ') (hS:A.StepGen S) (t:Matrix κ ι ℤ) :
    d.intDefect (reindexSp e S) (t.submatrix f.symm e.symm) = d.intDefect S t := by
  have cast:matZ ℚ (t.submatrix f.symm e.symm) = (matZ ℚ t).submatrix f.symm e.symm := rfl
  rw [ArakDeg.intDefect, summEq fun ℓ => submatId4 ℓ e f t S, restrictedKernel, ratIm, cast, comapSm37, submatId11, d.reindex e _ hS,
    d.reindex e _ (subSubmSys t hS), d.reindex f _ (sub16 _ hS), ArakDeg.intDefect]
/-- 线性组合证intDefect保持加法 -/
theorem intEqDet (hS:A.StepGen S) (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) :
    d.intDefect S (s*t)+d.intDefect (restrictedKernel (s*t) S) t = d.intDefect S t+d.intDefect (ratIm t S) s := by
  have := globalKernel d hS s t
  simp only [ArakDeg.intDefect, sms8, evalNe4, evalNeE]
  linarith
/-- 将d.intDefect化为差 -/
theorem int22 [DecidableEq ι'] (hS:A.StepGen S) (hS':A.StepGen S') {t:Matrix κ ι ℤ} {t':Matrix κ ι' ℤ}
    (h:ratIm t' S' ≤ ratIm t S) :
    d.intDefect (dirSp S S') (fromCols t t') = d.intDefect S t -
      d.intDefect (restrictedKernel (fromCols t t') (dirSp S S')) (fromCols (0:Matrix ι' ι ℤ) (1:Matrix ι' ι' ℤ)) := by
  have hX := smsSubmodules hS hS'
  have hUnfoldE := add376 d hS hX (subSubmSys _ hX) fun ℓ => fromCols2 ℓ h
  have himgAux:ratIm (fromCols t t') (dirSp S S') = ratIm t S := by
    rw [ratIm, mat118, directSumSubmsId, sup_eq_left.2 h]
  have hproj:ratIm (fromCols (0:Matrix ι' ι ℤ) (1:Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (dirSp S S')) = S' := by
    rw [ratIm, restrictedKernel, mat118, mat118, matEqZero27, one8, dirEqComap4]
    exact inf_eq_left.2 (comapSmIff3.1 h)
  have hkerAux:restrictedKernel (fromCols (0:Matrix ι' ι ℤ) (1:Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (dirSp S S')) =
      dirSp (restrictedKernel t S) ⊥ := by
    rw [restrictedKernel, restrictedKernel, mat118, mat118, matEqZero27, one8, dirEqComap3]
  simp only [ArakDeg.intDefect, himgAux, hproj, hkerAux]
  rw [d.directSum _ _ hS hS', d.directSum _ _ (subSubmSys t hS) sub21, degEqZero]
  linarith
end MatCalculus
end APF
end
end

/- P.M08141 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι κ κ':Type} [Fintype ι] [Fintype κ] [Fintype κ']
/-- 将logCost化为和 -/
theorem matEqAdd9 (g:Matrix κ ι ℤ) (g':Matrix κ' ι ℤ):logCost (fromRows g g') = logCost g+logCost g' :=
  Fintype.sum_sum_type _
/-- 用基数控制logCost g -/
theorem cardBd11 {g:Matrix κ ι ℤ} {n:ℕ} (h: ∀ k, ∃ s:Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    logCost g ≤ Fintype.card κ*Real.log (1+n) := by
  rw [logCost, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have:(Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1
/-- 推出m*Real.log x≤lamBinEnt m -/
theorem logBd147 {m:ℕ} {x:ℝ} (hx:0 < x) (h:x ≤ 1+m):m*Real.log x ≤ lamBinEnt m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEnt]
  · have:(1:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)
/-- 推出m*Real.log 2≤lamBinEnt m -/
theorem logBd132 (m:ℕ):m*Real.log 2 ≤ lamBinEnt m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEnt]
  · have:(1:ℝ) ≤ m := by exact_mod_cast hm
    exact logBd147 two_pos     (by linarith)
/-- 比较log第1参数的影响 -/
theorem logBd122 {g:Matrix κ ι ℤ} {q:ℕ} (h: ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (maxAbs g) ≤ Real.log q := by
  rcases (maxAbs g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))
variable {A:AGG} (d:ArakDeg A) {S S':A.M.Sub ι}
/-- 用对数控制d.intDefect -/
theorem intLeLog2 [DecidableEq ι] (hS:A.StepGen S) {g:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} {c:ℤ} (hc:c ≠ 0)
    (hs:s*g = c • 1) {q:ℕ} (hq: ∀ k i, (g k i).natAbs ≤ q) :
    d.intDefect S g ≤ FMS.rank S*Real.log q+logCost g := by
  have inj:Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs':((c:ℚ)⁻¹ • matZ ℚ s)*matZ ℚ g = 1 := by
    rw [Matrix.smul_mul, ← cast3, hs, mat148, one8, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.ratIm g S hS inj
  have := mul_le_mul_of_nonneg_left (logBd122 hq) (FMS.valNonneg5 S)
  rw [ArakDeg.intDefect, restrictedKernel, comapSmEqBot hs', inf_bot_eq, degEqZero]
  linarith
/-- 用基数控制d.intDefect -/
theorem intLeCard {X:A.M.Sub (ι ⊕ κ)} (hX:A.StepGen X) :
    d.intDefect X (projLeftMat ι κ) ≤ Fintype.card (ι ⊕ κ)*Real.log 2 := by
  have := d.cut X hX
  rw [ArakDeg.intDefect, matEqEvalNe, d.directSum _ _ sub21 (comapSmSub _ hX), degEqZero]
  linarith
/-- 环化简，将d.intDefect化为积 -/
theorem intEqLog (hS:A.StepGen S) {q:ℤ} (hq:q ≠ 0) :
    d.intDefect S (q • inclRightMat κ ι) = FMS.rank S*Real.log |(q:ℝ)| := by
  classical
  have split:fromCols (0:Matrix ι κ ℤ) (1:Matrix ι ι ℤ)*inclRightMat κ ι = 1 := by
    ext i j
    simp [Matrix.mul_apply,inclRightMat,Matrix.one_apply]
  rw [intE3 d hS hq, intEqDeg d split, evalNeEqBot, d.directSum _ _ sub21 hS, degEqZero, FMS.rank_directSum, FMS.rank_bot]
  ring
/-- 分类时用基数控制d.intDefect -/
theorem intLeEvalNe (hS:A.StepGen S) {t:Matrix κ ι ℤ} {q:ℕ} (hq:q ≠ 0) (ht: ∀ k i, (t k i).natAbs ≤ q) :
    d.intDefect S t ≤ FMS.rank (ratIm t S)*Real.log q+2*lamBinEnt (Fintype.card ι+Fintype.card κ) := by
  classical
  have hq':(q:ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g:Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q:ℤ) • 1)
  have proj:projLeftMat κ ι*g = t := by
    ext k i
    simp [g,Matrix.mul_apply,projLeftMat]
  have left:fromCols (0:Matrix ι κ ℤ) (1:Matrix ι ι ℤ)*g = (q:ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm: ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q:ℤ)*(1:Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [Matrix.one_apply]
      split_ifs <;> simp
  have hComapSm4:restrictedKernel t S ≤ comap (matZ ℚ g-matZ ℚ ((q:ℤ) • inclRightMat κ ι)) ⊥ := fun x hx => by
    rw [sysActIff, subIff3, arAct8, sub_eq_zero, matEqRows, arEqElim, subIff3.1 (sysActIff.1 hx.2),
      mat148, mat148, actE, actE, one8, arEqEval, arHom]
    ext (k | i) <;> simp
  have hmul := intEqDet d hS (projLeftMat κ ι) g
  rw [proj, int7 d hComapSm4, intEqLog d (subSubmSys t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have himgAux := intLeLog2 d hS hq' left norm
  have hCutEqMin := intLeCard d (sub16 (matZ ℚ g) hS)
  have hrows := cardBd11 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := logBd147 (m := Fintype.card (κ ⊕ ι)) (x := 1+Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := logBd132 (Fintype.card (κ ⊕ ι))
  rw [FMS.rankMapKer (matZ ℚ t) S, add_mul] at himgAux
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith
/-- 用和控制基数 -/
theorem degBd [DecidableEq ι] (hS:A.StepGen S) (hS':A.StepGen S') :
    d.deg S+d.deg S'+A.globalDefect (fromCols (1:Matrix ι ι ℤ) 1) (dirSp S S')-4*Fintype.card ι ≤
      d.deg (S ⊔ S')+d.deg (S ⊓ S') := by
  have hX := smsSubmodules hS hS'
  let g:Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split:fromBlocks 1 (-1) 0 1*g = 1 := by simp [g, fromBlocks_multiply]
  have proj:projLeftMat ι ι*g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g,Matrix.mul_apply,projLeftMat]
  have cast:matZ ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g,Matrix.one_apply,matZ]
  have himageA:firstProj (ratIm g (dirSp S S')) = S ⊔ S' := by
    rw [firstProj, ← ratIm, ← evalNeE, proj, ratIm, mat118, one8, directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS]
  have hflatA:flat (ratIm g (dirSp S S')) = S ⊓ S' := aEqB fun y => by
    simp only [sysActIff, specIffTop, iffIff, dirIffInl, arHom, cast, arEqElim2, arEqEval, arEqZero, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁:((fun i => x (.inl i))+fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl:(fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm: ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h:k = i <;> simp [g, h]
  have hrows:logCost g ≤ Fintype.card ι*Real.log (1+(2:ℕ))+Fintype.card ι*Real.log (1+(1:ℕ)) := by
    refine (matEqAdd9 (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (cardBd11 fun k => ?_)
      (cardBd11 fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [eq_comm,Matrix.one_apply]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [eq_comm,Matrix.one_apply]
  have hUnfoldE := globalKernel d hX (projLeftMat ι ι) g
  rw [proj, globalInverse split, globalInverse split] at hUnfoldE
  have himgAux := intLeLog2 d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [intEqDeg d split, d.directSum _ _ hS hS', Nat.cast_one, Real.log_one] at himgAux
  have hCutEqMin := d.cut _ (sub16 (matZ ℚ g) hX)
  rw [himageA, hflatA, Fintype.card_sum] at hCutEqMin
  have oneLeLog_6:Real.log (1+(2:ℕ)) ≤ 2*Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 := Real.log_two_lt_d9
  have card:(0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at hCutEqMin
  nlinarith
end MatCalculus
end APF
end
end
