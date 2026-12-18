import Conjectures.Goldbach.AlreadRationalRadical.LiftedHyperplaneModels

/-! 逐素数比较滤过约化后的距离，把坐标取值的变化控制在指定误差内。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType94 {T:Sort*} (_:T) := T

/- P.M12603 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section AevalIdentityDenseConditionCondition
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
/-- 由frobLim构造hZImpl -/
def hZImpl {k:ℕ} (c:Fin k → ℤ) (z:Fin k → M.F) (s:ℤ):M.F :=
  frobLim p (Finset.univ.image fun i => ((c i:K):OnePoint K))
    (fun v => if h: ∃ i, ((c i:K):OnePoint K) = v then z h.choose else 0) ((s:K):OnePoint K)
end AevalIdentityDenseConditionCondition
/-- 用向量定义toNNRealSubm -/
def toNNRealSubm:Fin 3 → ℕ := ![0, 2, 3]
/-- 取值为(l*(2-η/2)).toNNReal -/
def toNNRealSubm3 (η l:ℝ):ℝ≥0 := (l*(2-η/2)).toNNReal
/-- 取值为(hiEnd η l).toNNReal -/
def hiN (η l:ℝ):ℝ≥0 := (hiEnd η l).toNNReal
/-- 取toNNRealSubm2为(lo η l).toNNReal -/
def toNNRealSubm2 (η l:ℝ):ℝ≥0 := (lo η l).toNNReal
/-- 用和定义isHomMap -/
def isHomMap {m:ℕ} (E₁ E₂:MSS → ZMod m) (s:ℤ):MSS → ZMod m := fun ω => E₁ ω+(s:ZMod m)*E₂ ω
/-- 由APF.RMA.box构造toNNRealAux10 -/
def toNNRealAux10 {X:Type} [MetricSpace X] [RMA X] [CAT0 X] (α:ℝ) (x y:X):X :=
  (APF.RMA.box ((1-α).toNNReal • x) (α.toNNReal • y))
variable {p:ℕ} [Fact p.Prime] [NeZero p]
/-- TowerConstsAux含G及q -/
structure TowerConstsAux (W:ResGG p) (n:ℕ) (lam η:ℝ) where
  G:ℕ → (MSS → ZMod (p^n)) → W.M.F
  q:ℕ → (MSS → ZMod (p^n)) → W.M.F
  f:ℕ → (MSS → ZMod (p^n)) → W.M.F
  valEqZero21: ∀ E, LocU E → G 0 E = 0
  eqvReflMat: ∀ j ≤ n, CtrEqv (G j)
  hLe_15: ∀ j ≤ n, Le (G j) (G j)
  hLe_22: ∀ j ≤ n, ∀ E, LocU E → G j (fun ω => -E ω) = G j E
  zMod_24: ∀ j ≤ n, ∀ E E', LocU E → LocU E' → (∀ ω, (p:ZMod (p^n))^j ∣ E ω-E' ω) → G j E = G j E'
  diffHj: ∀ j ≤ n, Le (G j) (entF W)
  hPowEqMul: ∀ j ≤ n, ∀ E, LocU E → radius (G j E)^2 = j*winMass η ∧ IntgFac (G j E)
  zModGt2: ∀ j < n, ∀ α ∈ Set.Icc (0:ℝ) 1, CtrEqv fun E => toNNRealAux10 α (G j E) (G (j+1) E)
  zModGt_5: ∀ j < n, ∀ α ∈ Set.Icc (0:ℝ) 1, Le (fun E => toNNRealAux10 α (G j E) (G (j+1) E)) (entF W)
  toNNRealEqPow: ∀ j < n, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ E, LocU E → IntgFac (toNNRealAux10 α (G j E) (G (j+1) E)) ∧
    radius (toNNRealAux10 α (G j E) (G (j+1) E))^2 ≤ (j+1)*winMass η ∧
    dist (toNNRealAux10 α (G j E) (G (j+1) E)) (G (j+1) E)^2 = (1-α)^2*winMass η
  hLt2: ∀ j < n, CtrEqv (q j)
  diagonalLePow: ∀ j < n, Le (q j) fun E => hiN η lam • entF W E
  hLamBd: ∀ j < n, ∀ E, LocU E → radius (q j E) ≤ 2*lam * √(n+1)
  eqvInd: ∀ j < n, CtrEqv (f j)
  valuationLeOne_2: ∀ j < n, Le (f j) (entF W)
  hPowEqLog: ∀ j < n, ∀ E, LocU E → radius (f j E)^2 = Real.log p+j*winMass η
  lam12: ∀ j < n, ∀ E₁ E₂, LocU (pairV E₁ E₂) → IntgFac (APF.RMA.box (q j E₁) (hiN η lam • G j E₂))
  hSubDvd: ∀ j < n, ∀ E₁ E₂ (s s':ℤ), LocU (pairV E₁ E₂) → (p:ℤ) ∣ s-s' →
    (APF.RMA.box (q j (isHomMap E₁ E₂ s)) (hiN η lam • G j E₂)) = (APF.RMA.box (q j (isHomMap E₁ E₂ s')) (hiN η lam • G j E₂))
  toNNRealSubm4: ∀ j < n, ∀ (r:(MSS → ZMod (p^n)) → W.M.F), r = f j ∨ r = G (j+1) → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    let x := fun v:Fin 3 => (APF.RMA.box (lam.toNNReal • r (isHomMap E₁ E₂ (toNNRealSubm v))) (lam.toNNReal • G j E₂))
    let u := hZImpl p (fun v => (toNNRealSubm v:ℤ)) x 6
    IsPolar u ∧ evRange W (toNNRealSubm3 η lam) u = (APF.RMA.box (q j (isHomMap E₁ E₂ 6)) (hiN η lam • G j E₂)) ∧
    ∀ {Δ:Type} (Z:MSS → Δ) (y:Fin 3 → W.M.F), Indep (pairV E₁ E₂) Z → (∀ v, StabFix Z (y v)) →
      hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => (APF.RMA.box (x v) (y v))) 6 = (APF.RMA.box u (hZImpl p (fun v => (toNNRealSubm v:ℤ)) y 6))
  hLamGt: ∀ j < n, ∀ ρ:ℝ≥0, 1 ≤ ρ → ∀ E, LocU E → IsPolar (shiftProj W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (shiftProj W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j+1) E)^2 ≤ lam^2/ρ
  lam13: ∀ j < n, ∀ ϱ:ℝ≥0, lam ≤ ϱ → ∀ E E', LocU (pairV E E') →
    stabProj E (APF.RMA.box (lam.toNNReal • entF W (isHomMap E E' p)) (ϱ • G j E')) = lam.toNNReal • f j E
  toNNRealDist: ∀ j < n, ∀ (k:ℕ) (c:Fin k → ℤ) (s:ℤ) (α:ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i:ZMod p)) → 2*Real.exp (winMass η)/k ≤ α → α ≤ 1 → LocU (pairV E₁ E₂) →
    let x := fun v:Fin k => toNNRealSubm2 η lam • (APF.RMA.box (toNNRealAux10 α (G j (isHomMap E₁ E₂ (c v))) (G (j+1) (isHomMap E₁ E₂ (c v)))) (G j E₂))
    (∀ v, (k*radius (x v))^2-radius (hZImpl p c x s)^2 ≤ 2*k*lo η lam*(hiEnd η lam-lo η lam)) ∧
    dist (((k:ℝ≥0)*toNNRealSubm2 η lam)⁻¹ • hZImpl p c x s)
      (APF.RMA.box (toNNRealAux10 (α-1/k) (G j (isHomMap E₁ E₂ s)) (G (j+1) (isHomMap E₁ E₂ s))) (toNNRealAux10 (1/k) (G j E₂) (G (j+1) E₂))) ≤
        η * √(2*winMass η)/k
  distLeMul6: ∀ j < n, ∀ (k:ℕ) (c:Fin k → ℤ) (s:ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i:ZMod p)) → LocU (pairV E₁ E₂) →
    dist (hZImpl p c (fun v => (APF.RMA.box (q j (isHomMap E₁ E₂ (c v))) (hiN η lam • G j E₂))) s)
      ((k:ℝ≥0) • (APF.RMA.box (q j (isHomMap E₁ E₂ s)) (hiN η lam • G j E₂))) ≤ 7*lam * √(winMass η)
/-- 由toNNRealAux10构造ValMvPH -/
def TowerConstsAux.ValMvPH {W:ResGG p} {n:ℕ} {lam η:ℝ} (T:TowerConstsAux W n lam η) (j:ℕ) (α:ℝ) (E:MSS → ZMod (p^n)) :
    W.M.F := toNNRealAux10 α (T.G j E) (T.G (j+1) E)
/-- DenseD含W及dense -/
structure DenseD (sm29:ResGG p) (n:ℕ) (lam η:ℝ) where
  W:ResGG p
  [dense:W.IsDense]
  φ:W.M.toSMS.Hom sm29.M.toSMS
  logAbs: ∀ S:W.M.Sub Unit, FMS.rank (M := sm29.M) (φ.app Unit S) = FMS.rank S
  smLocEq: ∀ (g:MixRen) (y:W.M.F), FMS.mapF φ logAbs (g • y) = g • FMS.mapF φ logAbs y
  hConeEqSm: ∀ x:PathP MAI, x.FSF → FMS.mapF φ logAbs (W.F x) = sm29.F x
  T:TowerConstsAux W n lam η
/-- 实现projectionType94实例 -/
instance gi1504x89x0:projectionType94 @DenseD.dense := @DenseD.dense
/-- 由FMS.mapF构造evalEqZero2 -/
def DenseD.evalEqZero2 {sm29:ResGG p} {n:ℕ} {lam η:ℝ} (S:DenseD sm29 n lam η) (y:S.W.M.F):sm29.M.F := FMS.mapF S.φ S.logAbs y
end APF.ResGeo
end
end

/- P.M04225 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section AevalIdentityDenseConditionCondition
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k:ℕ} {c:Fin k → ℤ}
open Classical in
/-- 用像定义rangeBd -/
private def rangeBd (K:Type) [Field K] (c:Fin k → ℤ):Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i:K):OnePoint K)
open Classical in
/-- 按条件分段定义oneInf -/
private def oneInf (c:Fin k → ℤ) (z:Fin k → M.F) (v:OnePoint K):M.F :=
  if h: ∃ i, ((c i:K):OnePoint K) = v then z h.choose else 0
/-- 按定义，把hZImpl化为frobLim -/
private theorem rangeBd5 (z:Fin k → M.F) (s:ℤ) :
    hZImpl p c z s = frobLim p (rangeBd K c) (oneInf c z) ((s:K):OnePoint K) := rfl
omit [Infinite K] in
/-- 化简证属于rangeBd的判据 -/
private theorem rangeIffOnePt {v:OnePoint K}:v ∈ rangeBd K c ↔ ∃ i, ((c i:K):OnePoint K) = v := by simp [rangeBd]
variable (hc:Function.Injective fun i => (c i:K))
include hc
omit [Infinite K] in
/-- 按定义，将oneInf值化为z i -/
private theorem onePt32 (z:Fin k → M.F) (i:Fin k):oneInf c z ((c i:K):OnePoint K) = z i := by
  have h: ∃ i', ((c i':K):OnePoint K) = ((c i:K):OnePoint K) := ⟨i, rfl⟩
  rw [oneInf, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
/-- 把有限和化为求和 -/
private theorem coeffEqRange {A:Type} [AddCommMonoid A] (f:OnePoint K → A) :
    ∑ v ∈ rangeBd K c, f v = ∑ i, f ((c i:K):OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
/-- 按定义，把hZImpl化为frobLim -/
private theorem rangeBd6 {z:Fin k → M.F} {w:OnePoint K → M.F} (h: ∀ i, w ((c i:K):OnePoint K) = z i)
    (s:ℤ):hZImpl p c z s = frobLim p (rangeBd K c) w ((s:K):OnePoint K) := by
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, rfl⟩ := rangeIffOnePt.1 hvAux
  exact (onePt32 hc z i).trans (h i).symm
/-- 逐项相加控制距离 -/
theorem distBd19 (z z':Fin k → M.F) (s:ℤ):dist (hZImpl p c z s) (hZImpl p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (distBd8 p (rangeBd K c) (oneInf c z) (oneInf c z') _).trans_eq ?_
  simp only [coeffEqRange hc, onePt32 hc]
/-- 用和式控制半径 -/
theorem sumBd9 (z:Fin k → M.F) (s:ℤ):radius (hZImpl p c z s) ≤ ∑ v, radius (z v) := by
  refine (sumBd5 p (rangeBd K c) (oneInf c z) _).trans_eq ?_
  simp only [coeffEqRange hc, onePt32 hc]
/-- 改写证hZImpl与mapF换序 -/
theorem appA {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ S:M.Sub Unit, FMS.rank (M := N) (φ.app Unit S) = FMS.rank S) (z:Fin k → M.F) (s:ℤ) :
    hZImpl p c (fun v => FMS.mapF φ hφ (z v)) s = FMS.mapF φ hφ (hZImpl p c z s) := by
  rw [rangeBd6 p hc (w := fun v => FMS.mapF φ hφ (oneInf c z v)) fun i => by rw [onePt32 hc]]
  exact appRange p _ _ _ φ hφ
/-- 把hZImpl化为fiber -/
theorem rangeBdOnePtEq (hM:M.mass = 1) (D:BinFm.Data M k) (hg: ∀ v, D.g v = BinFm.toZeroMat ((c v:K):OnePoint K)) (s:ℤ) :
    hZImpl p c D.z s = (D.h hM).fiber ((s:K), 1) :=
  singleLeZeroLeEq p (rangeBd K c) (oneInf c D.z) _ D (fun i => ((c i:K):OnePoint K)) (fun _ => rangeIffOnePt)
    (fun v => by simp [BinFm.Data.degNeEval, hg, BinFm.toZeroMat, BinFm.homCoords]) fun v => (onePt32 hc _ v).symm
/-- 化简证hZImpl与box换序 -/
theorem mul245 {a a':M.F} (h:L2F.IsOpp a a') {y:Fin k → M.F} (hy: ∀ v, L2F.stepCan a a' (y v)) (α:ℝ≥0)
    (s:ℤ):hZImpl p c (fun v => (APF.RMA.box (y v) (α • a))) s = (APF.RMA.box (hZImpl p c y s) (((k:ℝ≥0)*α) • a)) := by
  rw [rangeBd6 p hc (w := fun v => (APF.RMA.box (oneInf c y v) (α • a))) fun i => by rw [onePt32 hc],
    sum6 p _ _ _ h (fun v hvAux => ?_) fun _ => α, coeffEqRange hc, rangeBd5]
  · simp
  · obtain ⟨i, rfl⟩ := rangeIffOnePt.1 hvAux
    rw [onePt32 hc]
    exact hy i
end AevalIdentityDenseConditionCondition
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ Δ:Type}
/-- 将数乘写作hZImpl值 -/
theorem appActGt {k:ℕ} {c:Fin k → ℤ} (hc:Function.Injective fun i => (c i:AlgebraicClosure (ZMod p)))
    (g:MixRen) (z:Fin k → W.M.F) (s:ℤ):g • hZImpl p c z s = hZImpl p c (fun v => g • z v) s :=
  (appA p hc (W.act.hom g) (W.rank_act g Unit) z s).symm
/-- 逐点得StabFix Z (hZImpl p c z s) -/
theorem injCl {k:ℕ} {c:Fin k → ℤ} (hc:Function.Injective fun i => (c i:AlgebraicClosure (ZMod p)))
    {Z:MSS → Γ} {z:Fin k → W.M.F} (hz: ∀ v, StabFix Z (z v)) (s:ℤ):StabFix Z (hZImpl p c z s) := fun g hg => by
  rw [appActGt hc]
  exact congrArg (hZImpl p c · s) (funext fun v => hz v g hg)
/-- 整数运算证函数为单射 -/
theorem injGtCl (hp:7 ≤ p):Function.Injective fun i => ((toNNRealSubm i:ℤ):AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt: ∀ i, toNNRealSubm i ∈ Set.Iio p := fun i => by
    have:toNNRealSubm i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj:Function.Injective toNNRealSubm := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
/-- 化简证hZImpl与box换序 -/
theorem mul104 [Fintype Γ] {k:ℕ} {c:Fin k → ℤ}
    (hc:Function.Injective fun i => (c i:AlgebraicClosure (ZMod p))) {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E)
    (hi:Indep E Z) {y:Fin k → W.M.F} (hy: ∀ v, StabFix Z (y v)) (α:ℝ≥0) (s:ℤ) :
    hZImpl p c (fun v => (APF.RMA.box (α • entF W E) (y v))) s = (APF.RMA.box (((k:ℝ≥0)*α) • entF W E) (hZImpl p c y s)) := by
  obtain ⟨B, hB, hZ'⟩ := hE.rangeE hi
  simp only [← hB.top, boxMidEqL (_ • B.top W)]
  exact mul245 p hc B.topA (fun v => InrD.lam4 ((hy v).exMvPEval hZ')) α s
end APF.ResGeo
end
end

/- P.M89781 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A:AGG}
/-- 要求d.NumMap C -/
abbrev NumMap (d:ArakDeg A) (C:ℝ):Prop := d.NumMap C
/-- 要求IsRat含fin及mean -/
structure IsRat (d:ArakDeg A) (y:A.M.F) (R B:ℝ):Prop where
  fin:A.IsFinGenerated y
  mean:y.mom1 = 0
  range:StepH y R
  ht:d.D y ≤ B
/-- 构造A.toGsGeo.IsDense所需见证 -/
theorem isDns3 (A:AGG):A.toGsGeo.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
/-- 实现IsDense实例 -/
instance:A.toGsGeo.IsDense := isDns3 A
/-- 推出totalRank (A.M.Sub Unit)=1 -/
theorem subEqOne (A:AGG):totalRank (A.M.Sub Unit) = 1 := A.mass
/-- 证明reduceFil与数乘相容 -/
theorem res7 (P) (g:MixRen) (y:A.M.F):A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
/-- 合并mom1与半径的条件 -/
theorem resE2 (P) (y:A.M.F):(A.reduceFil P y).mom1 = y.mom1 ∧ radius (A.reduceFil P y) = radius y :=
  ⟨AGG.resE2 P y, AGG.res3 P y⟩
/-- 用dist y z控制距离 -/
theorem distBd3 (P) (y z:A.M.F):dist (A.reduceFil P y) (A.reduceFil P z) ≤ dist y z := by
  simpa using (AGG.distBd3 P).dist_le_mul y z
/-- 把A.reduceFil化为entF -/
theorem res4 (P) {Γ:Type} {Z:MSS → Γ} (h:Loc Z):A.reduceFil P (entF A.toGsGeo Z) = entF (A.res P) Z :=
  A.res8 P (setoidKer h)
/-- 把A.reduceFil化为negFil -/
theorem res14 (P) (I:Finset MAI):A.reduceFil P (negFil A.toGsGeo I) = negFil (A.res P) I :=
  A.res8 P (smH I)
/-- 滤过积分中有IsPolar y -/
theorem matH2 {y:A.M.F} (h:y.mom1 = 0):IsPolar y := matH4 A.prod h
variable {d:ArakDeg A} {C:ℝ}
/-- 化简得d.D (y.shift c)=d.D y -/
private theorem natAbs5 (y:A.M.F) (c:ℝ):d.D (y.shift c) = d.D y := by simpa using d.natAbsEqMul2 1 c y
namespace IsRat
variable {y:A.M.F} {R B:ℝ}
/-- 由单调性得IsRat d y R' B' -/
theorem mono (h:IsRat d y R B) {R' B':ℝ} (hR:R ≤ R') (hB:B ≤ B'):IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
/-- 化简得IsRat d 0 0 0 -/
theorem aevalIff (_hA:NumMap d C):IsRat d 0 0 0 :=
  ⟨.aevalIff, L2F.valEqZero6, ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩, d.depEqOne.le⟩
/-- 推出IsRat d (g•y) R B -/
theorem g (_hA:NumMap d C) (h:IsRat d y R B) (g:MixRen):IsRat d (g • y) R B :=
  ⟨h.fin.valStrictBd g, (actIndEq g y).2.trans h.mean, (stepH3 (δ := 0) g).1 h.range, (d.actAbsEq g h.fin).trans_le h.ht⟩
/-- 改写得IsRat d (c•y) (c*R) (c*B) -/
theorem smul (_hA:NumMap d C) (h:IsRat d y R B) (c:ℝ≥0):IsRat d (c • y) (c*R) (c*B) :=
  ⟨h.fin.smul c, by rw [L2F.mul2, h.mean, mul_zero], h.range.smul c, by
    rw [← natAbs5 _ 0, d.natAbsEqMul2]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
/-- 构造IsRat所需见证 -/
theorem isMaxIffAlgMap (_hA:NumMap d C) (h:A.IsFinGenerated y) (hR:StepH y R):IsRat d y.negShift (R + |y.mom1|) (d.D y) :=
  ⟨h.natAbsA _, L2F.valEqZero13 (subEqOne A) y, abs_neg y.mom1 ▸ hR.natAbsA _, (natAbs5 y _).le⟩
/-- 由单调性传递IsRat条件 -/
theorem inlLeDist (hA:NumMap d C) (h:IsRat d y R B) (a:ℝ≥0) :
    IsRat d (y.truncate a).negShift (a + |(y.truncate a).mom1|) B :=
  (isMaxIffAlgMap hA (h.fin.inlLeDist a) (stepH2 a y)).mono le_rfl ((d.negLeNegMonoLe h.fin a).trans h.ht)
/-- 选取w满足A.IsFinGenerated -/
theorem inlBd (_hA:NumMap d C) (h:IsRat d y R B) {δ R':ℝ} (hδ:0 < δ) (hR:R+2*δ ≤ R') :
    ∃ w, A.IsFinGenerated w ∧ StepStep w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2*δ ∧ |w.mom1| ≤ 2*δ := by
  obtain ⟨θ, ⟨realA3, θ₁⟩, hD⟩ := d.mul24 h.fin hδ
  have step: ∀ a, ((y.discretize δ θ hδ).shift (-θ)).step a = y.step (θ+δ * ⌈a/δ⌉) := fun a => by simp
  have opTgt:dist ((y.discretize δ θ hδ).shift (-θ)) y ≤ 2*δ := by
    have shift := L2F.dist14 (subEqOne A) (y.discretize δ θ hδ) (-θ)
    have round := L2F.distLeMul (θ := θ) hδ y
    rw [subEqOne A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg realA3] at shift
    linarith [dist_triangle ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) y]
  refine ⟨_, (h.fin.inlBd θ hδ).natAbsA _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, opTgt,
    (distBd2 (subEqOne A) _ h.mean).2.trans opTgt⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R'/δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a/δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (natAbs5 _ _).trans_le (hD.trans h.ht)
end IsRat
/-- 选取y控制dist y' y -/
theorem distBd31 (hA:NumMap d C) {y z:A.M.F} {R R' B B' δ S:ℝ} (hy:IsRat d y R B) (hz:IsRat d z R' B')
    (hδ:0 < δ) (hR:R+2*δ ≤ S) (hR':R'+2*δ ≤ S): ∃ (y' z':A.M.F) (f:Nat.Primes → ℝ),
      dist y' y ≤ 2*δ ∧ dist z' z ≤ 2*δ ∧ A.IsFinGenerated (APF.RMA.box y' z') ∧ StepH (APF.RMA.box y' z') (R+R'+4*δ) ∧
      d.D (APF.RMA.box y' z') ≤ B+B'+C*S*(2*S/δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T:Finset Nat.Primes, ∑ P ∈ T, f P*Real.log (P:ℕ) ≤ B+B'+C*S*(2*S/δ)) ∧
      ∀ P, dist (A.reduceFil P (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil P y') (A.reduceFil P z'))^2 ≤ 8*S*f P ∧
        dist y' z'^2 ≤ dist (A.reduceFil P y') (A.reduceFil P z')^2+8*S*f P := by
  obtain ⟨y', xEqZero, my, algMap8, ny, -⟩ := hy.inlBd hA hδ le_rfl
  obtain ⟨z', sr8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, nz, -⟩ := hz.inlBd hA hδ le_rfl
  have hMsE:StepLog y' δ S := ⟨my.1, my.2.mono hR⟩
  have algebraMapGt_11:StepLog z' δ S := ⟨idealMvPolynomial.1, idealMvPolynomial.2.mono hR'⟩
  have hS:δ ≤ S := by linarith [hy.range.szLePow (subEqOne A)]
  have hCard4:0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS xEqZero sr8 hMsE algebraMapGt_11
  have log:C*S*Real.log (2*S/δ) ≤ C*S*(2*S/δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg hCard4)
  have part: ∀ T:Finset Nat.Primes, ∑ P ∈ T, A.scalarIm P y' z'*Real.log (P:ℕ)+d.D (APF.RMA.box y' z') ≤
      B+B'+C*S*(2*S/δ) := fun T => by
    have := (d.summGtLog2 hδ xEqZero sr8 hMsE algebraMapGt_11).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y' z')
    simp only [ArakDeg.primesLog] at box
    simp only [mul_comm (A.scalarIm _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.scalarIm P y' z', ny, nz, xEqZero.box sr8, (my.2.box idealMvPolynomial.2).mono (by linarith),
    by simpa using part ∅, fun P => AGG.scalarNonneg P y' z',
    fun T => by linarith [part T, d.valNonneg4 (xEqZero.box sr8)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.distLeIm hδ xEqZero sr8 hMsE algebraMapGt_11 P
  refine ⟨gp, ?_⟩
  rw [intIoi, intIoi, AGG.res3, AGG.res3]
  linarith
end APF.ResGeo
end
end

/- P.M15416 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA CAT0
/-- 由carrier和hh构造sg23 -/
def sg23 {Γ:Type} (Z:MSS → Γ) (I:Finset MAI):Subgroup MixRen where
  carrier := {g | moveVar g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨setoidIff2.2 (mul_mem (setoidIff2.1 hg.1) (setoidIff2.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.ackMem I⟩
  inv_mem' hg := ⟨setoidIff2.2 (inv_mem (setoidIff2.1 hg.1)), hg.2.fderivE⟩
/-- 用外延性证sg23 Z I有限 -/
theorem sg26 {Γ:Type} (Z:MSS → Γ) (I:Finset MAI):Finite (sg23 Z I) :=
  haveI := sgEquiv11 I
  Finite.of_injective (fun g:sg23 Z I => (⟨g.1.1, g.2.2⟩:sgEquiv7 I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X]
/-- 用投影定义projA -/
abbrev projA (S:Subgroup MixRen) (u:X):X := proj {y | ∀ g ∈ S, g • y = y} u
/-- 验证条件集满足ClNonemp -/
theorem mulFixPoints (S:Subgroup MixRen):ClNonemp {y:X | ∀ g ∈ S, g • y = y} :=
  (cl2 (S:Set MixRen)).1.projSmul (cl2 (S:Set MixRen)).2
/-- 用dist u u'控制距离 -/
theorem distBd59 (S:Subgroup MixRen) (u u':X):dist (projA S u) (projA S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzProj (mulFixPoints S)).dist_le_mul u u'
/-- 改写证最终满足距离条件 -/
theorem distBd27 {Γ:Type} {Z:MSS → Γ} (hZImpl:Loc Z) (u:X) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ I in atTop, dist (projA (sg23 Z I) u) (stabProj Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := exDistProj hZImpl u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e:{y:X | ∀ g ∈ sg23 Z I', g • y = y} = {y | ∀ g:MixRen, moveVar g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [projA, e]
  exact hI I' hI'
/-- 按条件分段定义lift7 -/
def lift7 {S:Subgroup MixRen} {N:ℕ} (θ:Fin N → S) (u:X) (i:ℕ):X :=
  if h:i < N then (θ ⟨i, h⟩).1 • u else u
/-- 用R^2/N控制幂 -/
theorem distLePow (S:Subgroup MixRen) [Fintype S] {u:X} {R:ℝ} (hu:radius u ≤ R) {N:ℕ} (hN:0 < N) :
    (𝔼 θ:Fin N → S, dist (spanList (lift7 θ u) N) (projA S u)^2) ≤ R^2/N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (distLePow16 S u hN).trans ?_
  gcongr
  exact valNN u
end Cone
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
/-- 分类证reduceFil与lift7换序 -/
theorem unfoldExactsEq (P) {S:Subgroup MixRen} {N:ℕ} (θ:Fin N → S) (v:A.M.F) (i:ℕ) :
    A.reduceFil P (lift7 θ v i) = lift7 θ (A.reduceFil P v) i := by
  unfold lift7
  split_ifs
  exacts [res7 P _ v, rfl]
end APF.ResGeo.Lift
end
end

/- P.M45816 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace Sc
/-- 取logLeRk2为s.algMap n C₀^k+2 -/
def logLeRk2 (s:Sc) (n C₀ k:ℕ):ℕ := s.algMap n C₀^k+2
/-- 赋予s.logLeRk2非零性 -/
instance (s:Sc) (n C₀ k:ℕ):NeZero (s.logLeRk2 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
/-- 推出2≤s.logLeRk2 n C₀ k -/
theorem leLeftLamLe (s:Sc) (n C₀ k:ℕ):2 ≤ s.logLeRk2 n C₀ k := Nat.le_add_left _ _
/-- 取lamE为s.lam.toNNReal -/
def lamE (s:Sc):ℝ≥0 := s.lam.toNNReal
end Sc
/-- 取ex为50+2*(n-j) -/
def ex (n j:ℕ):ℕ := 50+2*(n-j)
/-- 取boxMod2为((i:ℕ)+1:ℕ):K -/
def boxMod2 (K:Type) [Field K] {m:ℕ} (i:Fin (m+1)):K := (((i:ℕ)+1:ℕ):K)
/-- 取smZMod5为moveVar (B.g 6) B.X -/
def Box.smZMod5 {q q':ℕ} (B:Box q q'):MSS → ZMod q := moveVar (B.g 6) B.X
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {lam η:ℝ} (T:TowerConstsAux W n lam η)
variable {q:ℕ} [NeZero q]
/-- 由evRange构造ctbleAlgNums -/
def ctbleAlgNums {q q':ℕ} (θ:ℝ≥0) (B:Box q q') (z:W.M.F):W.M.F :=
  evRange W θ (hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => B.g (toNNRealSubm v) • z) 6)
variable {T}
end APF.ResGeo
end
end

/- P.M85479 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open RMA ExpectConst
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
/-- 幺幂平均中有0≤R -/
theorem IsRat.rNonneg {y:A.M.F} {R D:ℝ} (h:IsRat d y R D):0 ≤ R :=
  (valNN y).trans (h.range.filterLeB A.mass).1
/-- 以平方根项估计距离 -/
theorem distBd56 (P:Nat.Primes) {m k:ℕ} (hk:8*k ≤ (P:ℕ)) (hm:4*(P:ℕ) ≤ m+1) {g:ℕ → MixRen}
    (hg: ∀ v v', g (v+v') = g v*g v') (z₀:A.M.F) (ξ:ℚ → A.M.F) (finIdx:AlgClosZMod P → (A.res P).M.F)
    (c:Fin k → AlgClosZMod P) {δ:ℝ} (h: ∀ x:ℕ, (∀ v, (x:AlgClosZMod P) ≠ c v) → dist (A.reduceFil P (ξ x)) (finIdx x) ≤ δ) :
    dist (g P • A.reduceFil P z₀) (A.reduceFil P z₀) ≤
      3 * √(𝔼 i:Fin (m+1), dist (g (i+1) • z₀) (ξ (boxMod2 ℚ i))^2)+2*δ := by
  obtain ⟨i, i', off, e, sum⟩ := addEqPow4 (K := AlgClosZMod P) P P.2.pos hk hm c
    fun i => dist (g (i+1) • z₀) (ξ (boxMod2 ℚ i))
  have statement_eq_proof_type:(((i':ℕ)+1:ℕ):AlgClosZMod P) = (((i:ℕ)+1:ℕ):AlgClosZMod P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P:ℕ), CharP.cast_eq_zero (AlgClosZMod P) P, add_zero]
  have h₁:dist (A.reduceFil P (ξ (boxMod2 ℚ i))) (finIdx _) ≤ δ := h _ off
  have h₂:dist (A.reduceFil P (ξ (boxMod2 ℚ i'))) (finIdx _) ≤ δ := h _ (statement_eq_proof_type ▸ off)
  have d₁ := distBd3 P (ξ (boxMod2 ℚ i)) (g (i+1) • z₀)
  have d₂ := distBd3 P (g (i'+1) • z₀) (ξ (boxMod2 ℚ i'))
  have shift:dist (g (i'+1) • A.reduceFil P z₀) (g (i+1) • A.reduceFil P z₀) = dist (g P • A.reduceFil P z₀) (A.reduceFil P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, dist_smul]
  rw [statement_eq_proof_type] at h₂
  rw [res7, dist_comm (ξ _)] at d₁
  rw [res7] at d₂
  have t₁ := dist_triangle4 (g (i'+1) • A.reduceFil P z₀) (A.reduceFil P (ξ (boxMod2 ℚ i'))) (finIdx ((i:ℕ)+1:ℕ))
    (g (i+1) • A.reduceFil P z₀)
  have t₂ := dist_triangle_left (finIdx ((i:ℕ)+1:ℕ)) (g (i+1) • A.reduceFil P z₀) (A.reduceFil P (ξ (boxMod2 ℚ i)))
  linarith
end APF.ResGeo.MatIsSymmCases
end
end

/- P.M08893 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ Δ:Type}
namespace ShareSmul
section PrNeZero
variable {m:ℕ} [NeZero m] {E₁ E₂:MSS → ZMod m}
omit [NeZero m] in
/-- 推出DetBy (isHomMap E₁ E₂ s) Z -/
theorem shiftMod2 {Z:MSS → Δ} (h₁:DetBy E₁ Z) (h₂:DetBy E₂ Z) (s:ℤ):DetBy (isHomMap E₁ E₂ s) Z :=
  fun ω ω' e => by rw [isHomMap, isHomMap, h₁ ω ω' e, h₂ ω ω' e]
/-- 用finLI推出LocU -/
theorem shiftMod (h:LocU (pairV E₁ E₂)) (s:ℤ):LocU (pairV (isHomMap E₁ E₂ s) E₂) := by
  obtain ⟨u₁, lamSm, i⟩ := indepIff.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s:ZMod m)*E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact finLI u lamSm i'
omit [NeZero m] in
/-- 验证pairV满足Indep -/
theorem indep11 {Z:MSS → Δ} (h:Indep (pairV E₁ E₂) Z) (s:ℤ):Indep (pairV (isHomMap E₁ E₂ s) E₂) Z :=
  indep3 h (zAux (shiftMod2 (smInj _ _) (smInj2 _ _) s) (smInj2 _ _))
omit [NeZero m] in
/-- 逐点证isHomMap与fun换序 -/
theorem add87 (V₁ V₂:MSS → ZMod m) (s:ℤ):isHomMap (fun ω => E₁ ω+V₁ ω) (fun ω => E₂ ω+V₂ ω) s =
    fun ω => isHomMap E₁ E₂ s ω+isHomMap V₁ V₂ s ω := funext fun ω => by simp only [isHomMap]; ring
omit [NeZero m] in
/-- 展开证moveVar与isHomMap换序 -/
theorem loc7 (g:MixRen) (s:ℤ):moveVar g (isHomMap E₁ E₂ s) = isHomMap (moveVar g E₁) (moveVar g E₂) s := rfl
end PrNeZero
/-- 由evRange构造isDnsSm -/
abbrev isDnsSm (θ:ℝ≥0) (y:Fin 3 → W.M.F):W.M.F := evRange W θ (hZImpl p (fun v => (toNNRealSubm v:ℤ)) y 6)
variable [W.IsDense] (hp:7 ≤ p)
include hp
/-- 推出StabFix Z (isDnsSm θ y) -/
theorem smLoc {Z:MSS → Γ} (hZImpl:Loc Z) {y:Fin 3 → W.M.F} (hy: ∀ v, StabFix Z (y v)) (θ:ℝ≥0) :
    StabFix Z (isDnsSm θ y) := smMat35 hZImpl (injCl (injGtCl hp) hy 6) θ
/-- 核对g•isDnsSm θ y与数乘相等 -/
theorem smLocGt {Z:MSS → Γ} (hZImpl:Loc Z) {y:Fin 3 → W.M.F} (hy: ∀ v, StabFix Z (y v)) (θ:ℝ≥0) (g:MixRen) :
    g • isDnsSm θ y = isDnsSm θ fun v => g • y v := by
  rw [monoRightEq g ((injCl (injGtCl hp) hy 6).impMono hZImpl), appActGt (injGtCl hp)]
/-- 逐项相加控制距离 -/
theorem distBd42 {Z:MSS → Γ} {Z':MSS → Δ} (hZImpl:Loc Z) (hZ':Loc Z') {y y':Fin 3 → W.M.F}
    (hy: ∀ v, StabFix Z (y v)) (hy': ∀ v, StabFix Z' (y' v)) (θ:ℝ≥0) :
    dist (isDnsSm θ y) (isDnsSm θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (distBd25 ((injCl (injGtCl hp) hy 6).impMono hZImpl) ((injCl (injGtCl hp) hy' 6).impMono hZ') θ).trans
    (distBd19 p (injGtCl hp) y y' 6)
/-- 逐项相加控制距离 -/
theorem distBd92 {Z:MSS → Γ} (hZImpl:Loc Z) {y:Fin 3 → W.M.F} (hy: ∀ v, StabFix Z (y v)) (θ:ℝ≥0) (g:MixRen) :
    dist (g • isDnsSm θ y) (isDnsSm θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [smLocGt hp hZImpl hy]
  exact distBd42 hp (hZImpl.locA g) hZImpl (fun v => (hy v).smul g) hy θ
end ShareSmul
open ShareSmul
variable [NeZero p] [W.IsDense] {n:ℕ} {lam η:ℝ} {T:TowerConstsAux W n lam η}
end APF.ResGeo
end
end

/- P.M11284 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ShareSmul
open RMA ENNIsDns
/-- 要求PairComm含two及vId2 -/
structure PairComm (s:Sc) (m q q':ℕ) [NeZero m] [NeZero q] [NeZero q']:Prop where
  two:2 ≤ q
  vId2:2 ≤ q'
  mulEqCard: ∀ X:MSS → ZMod q, LocU X → ∃ E:MSS → ZMod m, LocU E ∧ eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm X) ω) ≤ 2*s.J⁻¹^5
  subMemQ: ∀ Y:MSS → ZMod q', LocU Y → ∃ E:MSS → ZMod m, LocU E ∧ eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm Y) ω) ≤ 2*s.J⁻¹^5
  wrap:(6*q':ℝ)/q ≤ s.J⁻¹^5
  share:8*s.J⁻¹^5 ≤ s.J⁻¹^4
/-- 化简得DetBy (lieLeNorm X) X -/
theorem shareA {q:ℕ} (X:MSS → ZMod q):DetBy (lieLeNorm X) X := by (intro ω ω' heq; simp only [lieLeNorm] at heq ⊢; simp [heq])
section Box
variable {s:Sc} {m q q':ℕ} [NeZero m] [NeZero q] [NeZero q'] (B:Box q q')
/-- 取smZMod4为moveVar (B.g v) B.X -/
abbrev smZMod4 (v:ℕ):MSS → ZMod q := moveVar (B.g v) B.X
omit [NeZero q] [NeZero q'] in
/-- 化简得DetBy (smZMod4 B v) Z -/
theorem smZMod62 {Δ:Type} {Z:MSS → Δ} (hX:DetBy B.X Z) (hY:DetBy B.Y Z) (v:ℕ):DetBy (smZMod4 B v) Z :=
  fun ω ω' e => by simp only [smZMod4, B.mvPolynomialInl, mvPPoly2, lieLeNorm, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
/-- 构造DetBy所需见证 -/
theorem smZMod47 (v:ℕ):DetBy (pairV B.X B.Y) (pairV B.Y (smZMod4 B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [smZMod4, B.mvPolynomialInl, mvPPoly2, lieLeNorm, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
/-- 由单调性传递StabFix条件 -/
theorem smulMono {X:Type} [MulAction MixRen X] {z:X} (hz:StabFix (pairV B.X B.Y) z) (v:ℕ) :
    StabFix (pairV B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (zAux (smZMod62 B (smInj _ _) (smInj2 _ _) v)
    (zA2 (fun ω ω' e => (congrFun (B.mvPolynomialInl_2 v) ω).trans (e.trans (congrFun (B.mvPolynomialInl_2 v) ω').symm)) (smInj2 _ _)))
variable (h:PairComm s m q q')
include h
/-- 推出LocU (pairV (smZMod4 B v) B.Y) -/
theorem PairComm.smZMod18 (v:ℕ):LocU (pairV (smZMod4 B v) B.Y) := by
  have := (B.valE2 h.two h.vId2).locA (B.g v)
  rwa [show moveVar (B.g v) (pairV B.X B.Y) = pairV (smZMod4 B v) (moveVar (B.g v) B.Y) from rfl, B.mvPolynomialInl_2] at this
/-- 推出0≤s.J⁻¹^5 -/
theorem PairComm.powNonneg:0 ≤ s.J⁻¹^5 := le_trans (by positivity) h.wrap
/-- 用s.J⁻¹^5控制eventProb -/
theorem PairComm.smLePow {v:ℕ} (hvAux:v ≤ 6) :
    eventProb (fun ω => lieLeNorm (smZMod4 B v) ω ≠ lieLeNorm B.X ω+v*lieLeNorm B.Y ω) ≤ s.J⁻¹^5 := by
  obtain ⟨eqv51, -, i⟩ := indepIff.1 (B.valE2 h.two h.vId2)
  rw [smZMod4, B.mvPolynomialInl]
  refine (APF.ResGeo.smLePow eqv51 (indep2 i (by (intro ω ω' heq; simp only [lieLeNorm] at heq ⊢; simp [heq]))) (m := 6*q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hvAux) (qBd _ ω) (abs_nonneg _) (by norm_num)
/-- 按定义证明smZLoc -/
theorem PairComm.smZLoc {E:MSS → ZMod m} {v:ℕ} (hE:FilterPrimesPrimes s E (lieLeNorm (smZMod4 B v))):FilterPrimesPrimes s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.X) := by
  have := hE.locA ((indepIff.1 (h.smZMod18 B v)).1.1.rootConjecture (shareA _)) (B.g v)⁻¹
  rwa [show moveVar (B.g v)⁻¹ (lieLeNorm (smZMod4 B v)) = lieLeNorm (moveVar (B.g v)⁻¹ (smZMod4 B v)) from rfl, zId8] at this
/-- 化简得Loc (lieLeNorm B.Y) -/
theorem PairComm.locA22:Loc (lieLeNorm B.Y) := (B.valE2 h.two h.vId2).1.rootConjecture (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq, lieLeNorm] at heq ⊢; simp [heq]))
end Box
/-- 推出toNNRealSubm v≤6 -/
theorem revertNeZeroLe (v:Fin 3):toNNRealSubm v ≤ 6 := by revert v; decide
/-- 核验尺度中的moveVar -/
theorem locA7 {s:Sc} {m:ℕ} [NeZero m] {E:MSS → ZMod m} {V:MSS → ℤ} (h:FilterPrimesPrimes s E V) {Δ:Type}
    {Z:MSS → Δ} (hZImpl:Loc Z) (hV:DetBy V Z) {g:MixRen} (hg:moveVar g Z = Z):FilterPrimesPrimes s (moveVar g E) V :=
  vIdL hg hV ▸ h.locA (hZImpl.rootConjecture hV) g
end APF.ResGeo.ShareSmul
end
end

/- P.M90324 -/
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
variable {A:AGG} {d:ArakDeg A} {C:ℝ}
/-- 化简证最终满足积条件 -/
private theorem Arithmetic.Reg.addPos2 (k:ℝ) (c:ℕ)
    (hT:k ≤ Arithmetic.Reg.srA.T) :
    ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, 0 < s.tiA (c+1) ∧ k*s.tiA (c+1) ≤ s.tiA c ∧ s.tiA c ≤ 1 := by
  filter_upwards [Arithmetic.Reg.lamBd4 k 0 c hT,
    Arithmetic.Reg.antitoneBd] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiA] using anti (Nat.zero_le c)⟩
/-- 由单调性证最终满足积条件 -/
private theorem Arithmetic.Reg.primesGtLam {C₀:ℕ} (h₀:10 ≤ C₀) (b c:ℕ)
    (hAddLeAr:b+2*c+1 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ f:Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T:Finset Nat.Primes, ∑ P ∈ T, f P*Real.log (P:ℕ) ≤ s.J^6) →
    EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => s.lam^b*f p.1 ≤ s.tiA c^2 := by
  filter_upwards [Arithmetic.Reg.powBd30 h₀,
    Arithmetic.Reg.lamBd 1 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 (b+2*c) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s instProperSpaceMat hc hb hJA hl f h0 sum
  clear hAddLeAr
  rw [one_mul] at hc hb
  have hJ0Aux:0 < s.J := by linarith
  have tiA:s.tiA c = (s.lam^c)⁻¹ := inv_pow _ _
  refine (EvalGtNcard.ofFinSm f h0 (inv_pos.2 hJ0Aux) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2*s.J^6 ≤ s.J*s.J^6 := by gcongr
      _ = s.J⁻¹*s.J⁻¹*s.J^9 := by field
      _ ≤ s.tiA c*s.J⁻¹*ResGeo.instProperSpaceMat C₀ s.J := by rw [tiA]; gcongr
  · calc s.lam^b*f p.1 ≤ s.lam^b*(s.lam^(b+2*c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.tiA c^2 := by rw [tiA]; field
variable (hA:NumMap d C) {C₀:ℕ} (h₀:10 ≤ C₀)
include hA
/-- 由单调性证最终满足幂条件 -/
private theorem Arithmetic.Reg.powLeIsRat (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ x:PathP MAI, x.FSF → radius (A.F x)^2 ≤ (Arithmetic.Reg.sumEv s)^2 →
    ∃ w, IsRat d w ((Arithmetic.Reg.sumEv s)^2) (s.lam^1) ∧ dist w (A.F x) ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.distBd23 (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.addPos2 2 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalEqDep 121 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalE9 (2*C) 1 (Arithmetic.Reg.mulLeSr2 C) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hAddLeAr
  have hn:radius (A.F x) ≤ (Arithmetic.Reg.sumEv s) := (pow_le_pow_iff_left₀ (valNN _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩: ∃ a:ℝ≥0, (a:ℝ) = (Arithmetic.Reg.sumEv s)^2-1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have signE:10 * √(Arithmetic.Reg.sumEv s)*radius (A.F x) ≤ a := by
    have root:11 ≤ √(Arithmetic.Reg.sumEv s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq: √(Arithmetic.Reg.sumEv s) * √(Arithmetic.Reg.sumEv s) = (Arithmetic.Reg.sumEv s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(Arithmetic.Reg.sumEv s)*radius (A.F x) ≤ 10 * √(Arithmetic.Reg.sumEv s)*(Arithmetic.Reg.sumEv s) := by gcongr
      _ ≤ ((Arithmetic.Reg.sumEv s)-1)*(Arithmetic.Reg.sumEv s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (lawReal hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) signE
  obtain ⟨fin, height⟩ := hA.filterLoc x _ 0 δ₀ a hx
  have opTgt:dist (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ≤ s.tiA c := by
    have evalBd := (L2F.lipschitzGtLam a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := L2F.distLeMul (θ := 0) δ₀ (A.F x)
    rw [subEqOne A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at evalBd
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ((A.F x).truncate a)]
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (((A.F x).discretize _ 0 δ₀).truncate a) (A.toGsGeo.normE hx).1
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin (stepH2 a _)).mono (by linarith) (height.trans ?_), isMaxIffAlgMap.trans opTgt⟩
  have := mul_le_mul_of_nonneg_left (show radius (A.F x)+s.tiA (c+1) ≤ 2*(Arithmetic.Reg.sumEv s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
/-- 选取C满足Loc -/
theorem Arithmetic.Reg.isRatBd2 (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 1 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {Γ:Type} (Z:MSS → Γ), Loc Z → H Z ≤ (Arithmetic.Reg.sumEv s)^2 →
    ∃ w, IsRat d w ((Arithmetic.Reg.sumEv s)^2) (s.lam^C') ∧ dist w (entF A.toGsGeo Z) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.Reg.powLeIsRat hA c (Arithmetic.Reg.mvP3 (by intro _ _; omega))).mono fun _ h _ _ hZImpl hH => h _ (setoidKer hZImpl) ((radiusentropy hZImpl).trans_le hH)⟩
/-- 选取C满足H -/
theorem Arithmetic.Reg.subIffLeIsRat (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 1 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ I:Finset MAI, H (smSz I) ≤ (Arithmetic.Reg.sumEv s)^2 →
    ∃ w, IsRat d w ((Arithmetic.Reg.sumEv s)^2) (s.lam^C') ∧ dist w (negFil A.toGsGeo I) ≤ s.tiA c) :=
  ⟨1, rfl, (Arithmetic.Reg.powLeIsRat hA c (Arithmetic.Reg.mvP3 (by intro _ _; omega))).mono fun _ h I hH => h _ (smH I) ((powEqSz I).2.trans_le hH)⟩
include h₀
/-- 由单调性证最终满足和条件 -/
private theorem Arithmetic.Reg.distBd84 (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:3*c+4 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (y z:A.M.F) (R R' B B':ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam^c → R' ≤ s.lam^c → B ≤ s.J^3 → B' ≤ s.J^3 → ∃ y' z':A.M.F,
      dist y' y ≤ 2*s.tiA (c+1) ∧ dist z' z ≤ 2*s.tiA (c+1) ∧ A.IsFinGenerated (APF.RMA.box y' z') ∧
      StepH (APF.RMA.box y' z') (R+R'+4*s.tiA (c+1)) ∧ d.D (APF.RMA.box y' z') ≤ B+B'+s.lam^(3*c+2) ∧
      EvalGtNcard (s.tiA (c+1)) fun p:sm12 C₀ s.J =>
        dist (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z')) ≤ s.tiA (c+1) ∧
        dist y' z' ≤ dist (A.reduceFil p.1 y') (A.reduceFil p.1 z')+s.tiA (c+1) := by
  filter_upwards [Arithmetic.Reg.primesGtLam h₀ (c+1) (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.addPos2 2 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 16 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam (8*C) (Arithmetic.Reg.mulLeSr C),
    Arithmetic.Reg.lamBd 1 (3*c+2) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 3 (Arithmetic.Reg.xLeSr (by norm_num))] with s algMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJA y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  have one:1 ≤ s.lam^c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    distBd31 (S := 2*s.lam^c) hA hy hz δ₀ (by linarith) (by linarith)
  have powLeAdd:C*(2*s.lam^c)*(2*(2*s.lam^c)/s.tiA (c+1)) ≤ s.lam^(3*c+2) :=
    calc _ = 8*C*s.lam^(3*c+1) := by rw [Sc.tiA, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam*s.lam^(3*c+1) := by gcongr
      _ = _ := by ring
  have total:B+B'+s.lam^(3*c+2) ≤ s.J^6 :=
    calc B+B'+s.lam^(3*c+2) ≤ 3*s.J^3 := by linarith [le_self_pow₀ (by linarith:1 ≤ s.J) three_ne_zero]
      _ ≤ s.J^3*s.J^3 := by gcongr; exact hJA.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J^6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (algMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small:8*(2*s.lam^c)*f p.1 ≤ s.tiA (c+1)^2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFil p.1 y') (y := A.reduceFil p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
/-- 选取C满足IsRat -/
theorem Arithmetic.Reg.isRatBd (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:3*c+4 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 3*c+2 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (y z:A.M.F) (R R' B B':ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam^c → R' ≤ s.lam^c → B ≤ s.J^3 → B' ≤ s.J^3 →
    ∃ w, IsRat d w (R+R'+1) (B+B'+s.lam^C') ∧ dist w (APF.RMA.box y z) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => dist (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z)) ≤ s.tiA c) := by
  refine ⟨3*c+2, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.distBd84 hA h₀ c (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.addPos2 9 c (Arithmetic.Reg.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, fin, range, height, algMapGt⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have opTgt := distBd y' z' y z
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (APF.RMA.box y' z') (x := (APF.RMA.box y z))
    (by rw [L2F.addE, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin range).mono (by linarith) height, by linarith,
    algMapGt.mono (by linarith) fun p hp => ?_⟩
  have shift := distBd3 p.1 (APF.RMA.box y' z').negShift (APF.RMA.box y' z')
  rw [L2F.negShift, L2F.dist14 (subEqOne A), abs_neg, ← L2F.negShift] at shift
  linarith [hp.1, distBd3 p.1 y' y, distBd3 p.1 z' z,
    distBd (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z),
    dist_triangle4 (A.reduceFil p.1 (APF.RMA.box y' z').negShift) (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z'))
      (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z))]
/-- 对N归纳证使C'与6*c+5相等 -/
private theorem Arithmetic.Reg.bLeIsRat4 (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:6*c+7 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 6*c+5 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (u:ℕ → A.M.F) (N:ℕ) (R B:ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N:ℝ) ≤ s.lam^c → R ≤ s.lam^c → B ≤ 2*s.J^2 →
    ∃ w, IsRat d w (N*(R+1)) (N*(B+s.lam^C')) ∧ dist w (APF.ResGeo.succBoxMem u N) ≤ N*s.tiA (2*c+1) ∧
      EvalGtNcard (N*s.tiA (2*c+1)) fun p:sm12 C₀ s.J =>
        dist (A.reduceFil p.1 w) (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) ≤ N*s.tiA (2*c+1)) := by
  obtain ⟨C', hAr2, box⟩ := Arithmetic.Reg.isRatBd hA h₀ (2*c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    Arithmetic.Reg.cLeLam 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 3 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 C' (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s box hl hc hC hJA u N R B hu hN hR hB
  clear hAddLeAr hAr2
  have one:1 ≤ s.lam^c := one_le_pow₀ (by linarith)
  have range:s.lam^c*(s.lam^c+1) ≤ s.lam^(2*c+1) :=
    calc s.lam^c*(s.lam^c+1) ≤ s.lam^c*(s.lam^c*s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height:s.lam^c*(3*s.J^2) ≤ s.J^3 :=
    calc s.lam^c*(3*s.J^2) = 3*s.lam^c*s.J^2 := by ring
      _ ≤ s.J*s.J^2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aevalIff hA, by simp [APF.ResGeo.succBoxMem], .filterH (by simp) fun p => ?_⟩
    simpa [APF.ResGeo.succBoxMem] using iffEqZeroDist.1 ((resE2 (A := A) p.1 0).2.trans valEqZero8)
  | succ N ih =>
    have hN':(N:ℝ) ≤ s.lam^c := le_trans (by simp) hN
    obtain ⟨w, rat, opTgt, algMapGt⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw:N*(R+1) ≤ s.lam^(2*c+1) :=
      calc N*(R+1) ≤ N*(s.lam^c+1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw':N*(B+s.lam^C') ≤ s.J^3 :=
      calc N*(B+s.lam^C') ≤ N*(3*s.J^2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', matrixEqQ, valuationIff_2, hValIffBox⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [APF.ResGeo.succBoxMem, Nat.cast_succ]
    refine ⟨w', matrixEqQ.mono (by linarith) (by linarith), ?_, (algMapGt.depGt hValIffBox).mono (by linarith) fun p hp => ?_⟩
    · have := distBd w (u N) (APF.ResGeo.succBoxMem u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (APF.RMA.box w (u N)) (APF.RMA.box (APF.ResGeo.succBoxMem u N) (u N))]
    · have := distBd (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)) (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFil p.1 w') (APF.RMA.box (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)))
        (APF.RMA.box (APF.ResGeo.succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N)))]
/-- 由单调性证使C'与6*c+5相等 -/
theorem Arithmetic.Reg.bLeIsRat3 (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:6*c+7 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 6*c+5 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (u:ℕ → A.M.F) (N:ℕ) (R B:ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N:ℝ) ≤ s.lam^c → R ≤ s.lam^c → B ≤ 2*s.J^2 →
    ∃ w, IsRat d w (R+1) (B+s.lam^C') ∧ dist w (spanList u N) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => dist (A.reduceFil p.1 w) (spanList (fun i => A.reduceFil p.1 (u i)) N) ≤ s.tiA c) := by
  obtain ⟨C', hAr2, sumsA⟩ := Arithmetic.Reg.bLeIsRat4 hA h₀ c (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sumsA,
    Arithmetic.Reg.lamBd4 1 c c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd] with s sumsA small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hAddLeAr hAr2
  obtain ⟨w, rat, opTgt, algMapGt⟩ := sumsA u N R B hu hN hR hB
  have cancel: ∀ r:ℝ, (((N:ℝ≥0)⁻¹:ℝ≥0):ℝ)*(N*r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean: ∀ r:ℝ, r ≤ N*s.tiA (2*c+1) → (((N:ℝ≥0)⁻¹:ℝ≥0):ℝ)*r ≤ s.tiA c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N:ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N:ℝ≥0)⁻¹,
    (RMA.distE _ _ _).trans_le (mean _ opTgt), algMapGt.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [AGG.resE]
    exact (RMA.distE _ _ _).trans_le (mean _ hp)
/-- 由单调性证最终满足幂条件 -/
theorem Arithmetic.Reg.sumLeD (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:3*c+2 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {k:ℕ} (E:AGG.SuppDeg A k), (E.sumR:ℝ) ≤ s.lam^c →
    Real.log (2*E.H*E.sumR) ≤ s.lam^c → ∑ v, d.D (E.z v) ≤ s.J^4 →
    EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => ∀ E':BinFm.Data (A.res p.1).M k, E.ResH p.1 E' →
      ∀ x:ℤ × ℤ, E'.saMvP (x.1, x.2) →
      dist (A.reduceFil p.1 (E.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.primesGtLam h₀ (c+1) c (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 4 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 4 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd C (3*c) (Arithmetic.Reg.xLeSr2 C) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s algMapGt hl hc hC hJA ⟨_, _, pos, _⟩ k E hR diffExp hD
  clear hAddLeAr
  obtain ⟨evalA2, hEvalSum, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have powLeAdd:C*E.sumR^2*Real.log (2*E.H*E.sumR) ≤ s.J^4 :=
    calc C*E.sumR^2*Real.log (2*E.H*E.sumR) ≤ C*E.sumR^2*s.lam^c := by gcongr
      _ ≤ C*(s.lam^c)^2*s.lam^c := by gcongr
      _ = C*s.lam^(3*c) := by ring
      _ ≤ s.J^4 := hC.trans (le_self_pow₀ hJA four_ne_zero)
  refine (algMapGt evalA2 hEvalSum fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2*E.sumR*(∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR))
        ≤ 2*E.sumR*(2*s.J^4) := by gcongr; linarith
      _ = 4*E.sumR*s.J^4 := by ring
      _ ≤ s.J*s.J^4 := by gcongr; linarith
      _ = s.J^5 := by ring
      _ ≤ s.J^6 := pow_le_pow_right₀ hJA (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hEvalSum _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end
end
end
end

/- P.M01416 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.ShareSmul
end APF.ResGeo.ShareSmul
open APF
open APF.ResGeo
open APF.ResGeo.ShareSmul
variable [Arithmetic.Reg.srA]
open RMA ENNIsDns
/-- 由单调性证明kLtPow -/
theorem Arithmetic.Reg.kLtPow (n:ℕ) {C₀:ℕ} (h₀:10 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (p:sm12 C₀ s.J) (k k':ℕ), 1 ≤ k → k < k' →
    PairComm s ((p.1:ℕ)^n) (s.logLeRk2 n C₀ k') (s.logLeRk2 n C₀ k) := by
  filter_upwards [Arithmetic.Reg.arSubIff n (C₀ := C₀) (by omega),
    Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.cBd 18 (Arithmetic.Reg.xLeSr (by norm_num))] with
    s mulEqCard ⟨_, _, base⟩ hJA p k k' hk hk'
  have hJ1:1 ≤ s.J := by linarith
  have low:18*s.J^5 ≤ s.algMap n C₀ :=
    calc 18*s.J^5 ≤ s.J*s.J^5 := by gcongr
      _ = 1*s.J^6 := by ring
      _ ≤ (2*s.J^C₀)^(n+3)*s.J^20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one:(1:ℝ) ≤ s.algMap n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBd65: ∀ i, 1 ≤ i → s.algMap n C₀ ≤ s.logLeRk2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leLeftLamLe _ _ _, s.leLeftLamLe _ _ _, fun X hX => (mulEqCard _ X (powBd65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBd65 k hk) hY).2 p, ?_, ?_⟩
  · have pos:(0:ℝ) < s.logLeRk2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logLeRk2, Sc.logLeRk2]
    push_cast
    have pow:(1:ℝ) ≤ s.algMap n C₀^k := one_le_pow₀ one
    calc _ ≤ 6*(3*(s.algMap n C₀:ℝ)^k)   * s.J^5 := by gcongr; linarith
      _ = (s.algMap n C₀:ℝ)^k*(18*s.J ^  5) := by ring
      _ ≤ (s.algMap n C₀:ℝ)^k*s.algMap n C₀ := by gcongr
      _ ≤ (s.algMap n C₀:ℝ)^k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end
end
end
end

/- P.M28058 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.Lift
end APF.ResGeo.Lift
open APF
open APF.ResGeo
open APF.ResGeo.Lift
variable [Arithmetic.Reg.srA]
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
omit [Arithmetic.Reg.srA] in
/-- 用(l⁻¹^c)^2控制乘3的积 -/
private theorem APF.ResGeo.Lift.powBd183 {l R N:ℝ} {c:ℕ} (hl:3 ≤ l) (h0:0 ≤ R) (hR:R ≤ l^c)
    (hN:l^(5*c+1) ≤ N):3*(R^2/N)/l⁻¹^c ≤ (l⁻¹^c)^2 := by
  have hAlgNeZero:0 < l := by linarith
  have inlInr:0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3*(R^2/N)/l⁻¹^c ≤ l*((l^c)^2/l^(5*c+1))/l⁻¹^c := by gcongr
    _ = (l⁻¹^c)^2 := by
      simp only [inv_pow]
      field_simp
      ring
/-- 选取C满足IsRat -/
theorem Arithmetic.Reg.bLeIsRat2 (hA:NumMap d C) (h₀:10 ≤ C₀) (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:30*c+19 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 30*c+17 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (S:Subgroup MixRen) [Finite S]
    (v:A.M.F) (R B:ℝ), IsRat d v R B → R ≤ s.lam^c → B ≤ 2*s.J^2 →
    ∃ w, IsRat d w (R+1) (B+s.lam^C') ∧ dist w (projA S v) ≤ 2*s.tiA c ∧
      EvalGtNcard (2*s.tiA c) fun p:sm12 C₀ s.J => dist (A.reduceFil p.1 w) (projA S (A.reduceFil p.1 v)) ≤ 2*s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.Reg.bLeIsRat3 hA h₀ (5*c+2) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.Reg.cLeLam 3 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvAux hR hB
  clear hAddLeAr hAr2
  have := Fintype.ofFinite S
  have h1:1 ≤ s.lam := by linarith
  set N := ⌈s.lam^(5*c+1)⌉₊
  have low:s.lam^(5*c+1) ≤ N := Nat.le_ceil _
  have hN:0 < N := Nat.ceil_pos.2 (by positivity)
  have up:(N:ℝ) ≤ s.lam^(5*c+2) := by
    have:(N:ℝ) < s.lam^(5*c+1)+1 := Nat.ceil_lt_add_one (by positivity)
    have:1 ≤ s.lam^(5*c+1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5*c+1)]
    nlinarith
  have hv0Aux:radius v ≤ R := (hvAux.range.filterLeB A.mass).1
  have small := powBd183 hl ((valNN v).trans hv0Aux) hR low
  have hOneBd28:s.tiA c ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le c)
  have hAddEqAnti:s.tiA (5*c+2) ≤ s.tiA c := anti (by omega)
  obtain ⟨θ, hθ, hPMem2⟩ := EvalGtNcard.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ:Fin N → S => dist (spanList (lift7 θ v) N) (projA S v)^2)
    (fun θ p => dist (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))^2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Aux hN) (pos c)
    (EvalGtNcard.filterH le_rfl fun p => distLePow S ((resE2 p.1 v).2.trans_le hv0Aux) hN)
  have rat: ∀ i < N, IsRat d (lift7 θ v i) R B := fun i hi => by
    rw [lift7, dite_eq_left hi]
    exact hvAux.g hA _
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMem2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have:dist (spanList (lift7 θ v) N) (projA S v) ≤ s.tiA c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBd28).trans small))
    linarith [dist_triangle w (spanList (lift7 θ v) N) (projA S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFil p.1 w) (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))]
end
end
end
end

/- P.M37473 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ShareSmul
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ:Type} [W.IsDense]
/-- 以平方根项估计距离 -/
theorem distLeBinEnt [Fintype Γ] [AddCommGroup Γ] {δ τ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0}
    (h:DistSm δ x fun E => ϱ • entF W E) {E E':MSS → Γ} (hE:LocU E) (hEImpl:LocU E')
    (hτ:eventProb (fun ω => E ω ≠ E' ω) ≤ τ) (h2:τ ≤ 1/2) :
    dist (x E) (x E') ≤ 2*δ+4*ϱ * √(Real.binEntropy τ+τ*Real.log (Fintype.card Γ)) :=
  distLeBinEnt2 hx h hE hEImpl hτ h2
end APF.ResGeo
end
end

/- P.M59184 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ Θ:Type}
/-- 验证条件集满足CAT0.ClNonemp -/
theorem mulFixPoints2 (Z:MSS → Γ):CAT0.ClNonemp {y:W.M.F | StabFix Z y} := (smMatCl Z).1.projSmul (smMatCl Z).2
/-- 用radius u控制距离 -/
theorem distBd173 (Z:MSS → Γ) (u:W.M.F):dist u (stabProj Z u) ≤ radius u :=
  CAT0.distBd14 (mulFixPoints2 Z) u (smMatCl Z).1.zero
/-- 验证数乘满足DistSm -/
theorem oneSmulGe [Fintype Γ] [AddCommGroup Γ] {x:(MSS → Γ) → W.M.F} (h:Le x (entF W)) :
    DistSm 0 x fun E => (1:ℝ≥0) • entF W E := by simpa only [one_smul] using valIffComap.1 h
/-- 定义zilberHeights -/
def zilberHeights (s:Sc):ℝ := √(Real.binEntropy (s.J⁻¹^3)+s.J⁻¹^3*s.J)
/-- 推出0≤zilberHeights s -/
theorem valNonneg23 (s:Sc):0 ≤ zilberHeights s := Real.sqrt_nonneg _
/-- 由单调性得s.J⁻¹^3≤1/2 -/
theorem powBd430 {s:Sc} (hJA:2 ≤ s.J):s.J⁻¹^3 ≤ 1/2 :=
  calc s.J⁻¹^3 ≤ (2:ℝ)⁻¹^3 := by gcongr
    _ ≤ 1/2 := by norm_num
section Res
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s:Sc}
  (hJA:2 ≤ s.J) (hl:Real.log (Fintype.card Γ) ≤ s.J) {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0}
  (h:DistSm δ x fun E => ϱ • entF W E)
include hJA hl hx h
omit [NeZero p] in
/-- 用和控制距离 -/
theorem opTgt {E E':MSS → Γ} (hE:LocU E) (hEImpl:LocU E') (hpr:eventProb (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹^3) :
    dist (x E) (x E') ≤ 2*δ+4*ϱ*zilberHeights s := by
  refine (distLeBinEnt hx h hE hEImpl hpr (powBd430 hJA)).trans ?_
  have:0 < s.J := by linarith
  unfold zilberHeights
  gcongr
omit [NeZero p] in
/-- 用和控制距离 -/
theorem distLeAdd6 {E f:MSS → Γ} {V:MSS → Δ} (hE:LocU E) (hV:Loc V) (hf:DetBy f V) {τ:ℝ}
    (hpr:eventProb (fun ω => E ω ≠ f ω) ≤ τ) (hτ:τ+τ ≤ s.J⁻¹^3) :
    dist (x E) (stabProj V (x E)) ≤ 2*δ+4*ϱ*zilberHeights s := by
  refine distBd30 V (x E) fun g hg => ?_
  have exMatFull:eventProb (fun ω => moveVar g E ω ≠ f ω) ≤ τ := by
    have loc:Loc fun ω => E ω ≠ f ω := (hE.1.evalEqZero (hV.rootConjecture hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((locE2 g loc).trans_le hpr)
    exact propextSmEq fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine opTgt hJA hl hx h (hE.locA g) hE ((addBd5 exMatFull hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res
variable [W.IsDense]
/-- 以平方根项估计距离 -/
theorem distLeMul17 {Γ':Type} {Z₁:MSS → Γ'} {Z₂:MSS → Θ} (h:Indep Z₁ Z₂) {Z:MSS → Γ} {E:MSS → Δ} (hZImpl:DetBy Z Z₁)
    (hE:DetBy E Z₂) {x y:W.M.F} (hx:StabFix Z₁ x) (hy:StabFix Z₂ y) (hN:IsPolar x) (hN₀:IsPolar (stabProj Z x)) {D ν:ℝ}
    (hD:radius x ≤ D) (hν:radius (polyIff (stabProj E y)) ≤ ν) :
    dist (stabProj (pairV Z E) (APF.RMA.box x y)) (APF.RMA.box (stabProj Z x) (stabProj E y)) ≤ √(2*D*ν) := by
  refine Real.le_sqrt_of_sq_le ((distBd55 h hZImpl hE hx hy hN hN₀).trans ?_)
  have := (distBd173 Z x).trans hD
  have := (valNN x).trans hD
  have := valNN (polyIff (stabProj E y))
  gcongr
end APF.ResGeo.ENNIsDns
end
end

/- P.M88361 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.ENNIsDns
end APF.ResGeo.ENNIsDns
open APF
open APF.ResGeo
open APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
/-- 要求PowSqLe含powBd9及hLe_6 -/
structure Arithmetic.Reg.PowSqLe (s:Sc) (n C₀ p:ℕ):Prop where
  powBd9:10 ≤ s.J
  hLe_6:2 ≤ (Arithmetic.Reg.sumEv s)
  addBd6:(n:ℝ)+1 ≤ (Arithmetic.Reg.sumEv s)
  powBd15:(Arithmetic.Reg.sumEv s) ≤ s.lam
  sq_le:(Arithmetic.Reg.sumEv s)^2 ≤ s.J
  powLeRightLeTransLe:16*s.lam^2*zilberHeights s ≤ 1
  hLogBd14: ∀ k ≤ 2*n+51, Real.log (s.logLeRk2 n C₀ k) ≤ s.J
  hLogLePow:Real.log (p^n:ℕ) ≤ (Arithmetic.Reg.sumEv s)^2
  ratio: ∀ k, 2*(s.logLeRk2 n C₀ k:ℝ)*s.J^5 ≤ s.logLeRk2 n C₀ (k+1)
  toSubmoduleBound: ∀ k, 2*(p:ℝ)^(n+1)*s.J^5 ≤ s.logLeRk2 n C₀ (k+1)
  hOneLeP:1 ≤ p
/-- 整数运算证最终满足积条件 -/
theorem Arithmetic.Reg.lamBd11 (c:ℕ)
    (hAddLeAr:4*c+1 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, s.lam^c*zilberHeights s ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.nLeLam c (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s h h0
  clear hAddLeAr
  exact h _ _ (by positivity) le_rfl le_rfl
/-- 多项式估算证明subIff12 -/
theorem Arithmetic.Reg.subIff12 (n:ℕ) {C₀:ℕ} (h₀:10 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ p:sm12 C₀ s.J, Arithmetic.Reg.PowSqLe s n C₀ p.1 := by
  filter_upwards [Arithmetic.Reg.cBd 10 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.evalEqDep (n+1) (Arithmetic.Reg.addLeSr n),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd11 3 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 16 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.mulLePow2 n (by omega:1 ≤ C₀),
    Arithmetic.Reg.evalE9 ((2*n+52)*((n+4)*C₀+21)) 1 (Arithmetic.Reg.addLeSr4 n C₀) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep ((n+4)*C₀+21) (Arithmetic.Reg.addLeSr7 n C₀)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b:ℝ := (s.algMap n C₀:ℝ) with hb
  set A := 2*s.J^C₀ with hA
  have hp:((p.1:ℕ):ℝ) ≤ A := p.2.2
  have hp1:1 ≤ (p.1:ℕ) := p.1.2.one_le
  have hA2:2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith:1 ≤ s.J)]
  have isCM4:10*s.J^5 ≤ s.J^20 :=
    calc 10*s.J^5 ≤ s.J*s.J^5 := by gcongr
      _ = s.J^6 := by ring
      _ ≤ s.J^20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1:1 ≤ s.J^5 := one_le_pow₀ (by linarith)
  have hb1:10*s.J^5 ≤ b :=
    isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2:2*((p.1:ℕ):ℝ)^(n+1)*s.J^5 ≤ b :=
    calc 2*((p.1:ℕ):ℝ)^(n+1)*s.J^5 ≤ (A*A)*A^(n+1)*s.J^20 := by
          gcongr <;> nlinarith
      _ = A^(n+3)*s.J^20 := by ring
      _ ≤ b := hbase
  have htLeRk: ∀ k, (s.logLeRk2 n C₀ k:ℝ) = b^k+2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux: ∀ k:ℕ, 1 ≤ b^k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti:s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16*s.lam^2*zilberHeights s ≤ s.lam*s.lam^2*zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam^3*zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk':(k:ℝ)+1 ≤ 2*n+52 := by exact_mod_cast (by omega:k+1 ≤ 2*n+52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b^(k+1)) :=
          Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k+1)*s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2*n+52)*(((n+4)*C₀+21)*(Arithmetic.Reg.sumEv s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP:((p.1:ℕ):ℝ)^n ≤ b :=
      calc ((p.1:ℕ):ℝ)^n ≤ ((p.1:ℕ):ℝ)^(n+1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0:ℝ) < (p.1:ℕ) by exact_mod_cast hp1) (n+1)]
    calc Real.log ((p.1:ℕ)^n:ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (Arithmetic.Reg.sumEv s)^2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
section
namespace APF.ResGeo.ENNIsDns.PowSqLe
end APF.ResGeo.ENNIsDns.PowSqLe
open APF.ResGeo.ENNIsDns.PowSqLe
variable {s:Sc} {n C₀ p:ℕ} (h:Arithmetic.Reg.PowSqLe s n C₀ p)
include h
/-- 线性组合得2≤s.J -/
theorem Arithmetic.Reg.PowSqLe.powLamLe:2 ≤ s.J := by linarith [h.powBd9]
/-- 用s.J控制基数 -/
theorem Arithmetic.Reg.PowSqLe.logBd27 [NeZero p]:Real.log (Fintype.card (ZMod (p^n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
/-- 线性组合合并幂与积的条件 -/
theorem Arithmetic.Reg.PowSqLe.ncardCard (a:ℕ):0 ≤ s.J⁻¹^(a+1) ∧ 10*s.J⁻¹^(a+1) ≤ s.J⁻¹^a := by
  have hJA:0 < s.J := by linarith [h.powBd9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJA]; exact h.powBd9)
end
end
end
end
end

/- P.M49742 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.ENNIsDns
end APF.ResGeo.ENNIsDns
open APF
open APF.ResGeo
open APF.ResGeo.ENNIsDns
variable [Arithmetic.Reg.srA]
open RMA
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {s:Sc} {n C₀:ℕ} (h:Arithmetic.Reg.PowSqLe s n C₀ p)
include h
/-- 选取E₁控制距离 -/
theorem Arithmetic.Reg.smLeDist {x x':(MSS → ZMod (p^n)) → W.M.F} {X Y:MSS → ℤ} {Q:ℤ} {E' L₀:MSS → ZMod (p^n)} (hx:CtrEqv x)
    (hx':CtrEqv x') (le:Le x (entF W)) (eA2:LocU L₀)
    (hSmNe3:eventProb (fun ω => L₀ ω ≠ sm2 _ (fun ω => X ω+Q*Y ω) ω) ≤ 2*s.J⁻¹^5) (eAux:LocU E')
    (hi:Indep E' fun ω => X ω+Q*Y ω) (hSmNe2:eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹^5) :
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3*s.J⁻¹^5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω+Q*Y ω) →
        dist (stabProj (fun ω => X ω+Q*Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ 8*zilberHeights s := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  set V := fun ω => X ω+Q*Y ω with hV
  have fVA:DetBy (sm2 (p^n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod hi.symm fVA eA2
  replace idealA5 := idealA5.trans hSmNe3
  obtain ⟨u₁, i₁⟩ := indepGt6 (f := fun ω => (Q:ZMod (p^n))*E' ω) affA (indep3 iL (smInj _ _))
    (by (intro ω ω' heq; simp only [] at heq ⊢; simp [heq]))
  refine ⟨_, E', finLI u₁ eAux i₁, ?_, fun E hE => ?_⟩
  · refine (addBd5 idealA5 hSmNe2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, sm2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomMap (fun ω => L ω-(Q:ZMod (p^n))*E' ω) E' Q = L from funext fun ω => by simp [isHomMap], boxMidEqL,
    projMatEq iL.symm (smInj2 _ _) (hx'.isCentered _ eAux) (hx'.eqv.evalEqU eAux) ((hx.eqv.evalEqU affA).mono (smInj _ _))]
  have d₁ := distLeAdd6 h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hi.2.1 fVA idealA5 (by linarith)
  have d₂ := opTgt h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabProj V (x L)) (x E) (x L)]
end
end
end
end

/- P.M95535 -/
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
open RMA ENNIsDns
variable (n:ℕ) {C₀:ℕ} (h₀:10 ≤ C₀)
include h₀
/-- 线性组合证最终满足积条件 -/
theorem Arithmetic.Reg.smBd5 (c:ℕ)
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)] (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (p:sm12 C₀ s.J) (W:ResGG p.1) [W.IsDense]
    (x x':(MSS → ZMod ((p.1:ℕ)^n)) → W.M.F) (X Y:MSS → ℤ) (Q:ℤ) (E':MSS → ZMod ((p.1:ℕ)^n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω+Q*Y ω) →
    LocU E' → Indep E' (fun ω => X ω+Q*Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹^5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3*s.J⁻¹^5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω+Q*Y ω) →
        dist (stabProj (fun ω => X ω+Q*Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.subIff12 n h₀,
    Arithmetic.Reg.lamBd11 (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd4 8 0 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  clear hAddLeAr
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := Arithmetic.Reg.smLeDist (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c+1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end
end
end
end

/- P.M00348 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section MvPBall
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 化简证转换数域得StepH z R -/
theorem leBotIffLtCeil {z:M.F} {R:ℕ} (h:BinFm.IntStep z R):StepH z R := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have:((R:ℤ):ℝ)+1 ≤ (⌈a⌉ : ℤ) := by exact_mod_cast Int.lt_ceil.2 (show ((R:ℤ):ℝ) < a by simpa using ha)
  rw [h.1 a, ← h.2.2]
  exact z.anti (by simpa using this)
variable [Infinite K] {hM:M.mass = 1}
end MvPBall
end APF.ResGeo.InjNat
end
end

/- P.M98400 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Data
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由v和z构造suppMonomialD5 -/
def suppMonomialD5 (hc:Function.Injective fun i => ((toNNRealSubm i:ℤ):K)) (z:Fin 3 → M.F) (ρ:ℕ)
    (h: ∀ v, BinFm.IntStep (z v) ρ):BinFm.Data M 3 where
  g v := BinFm.toZeroMat (((toNNRealSubm v:ℤ):K):OnePoint K)
  det _ := onePtNeZero _
  pairwise_point_ne := pairwiseNeOnePt hc
  z := z
  R _ := ρ
  int := h
variable {hc:Function.Injective fun i => ((toNNRealSubm i:ℤ):K)} {z:Fin 3 → M.F} {ρ:ℕ} {h: ∀ v, BinFm.IntStep (z v) ρ}
/-- 把sumR化为积 -/
theorem mul505:(suppMonomialD5 hc z ρ h).sumR = 3*ρ := by simp [BinFm.Data.sumR, suppMonomialD5]
/-- 用矩阵定义mat228 -/
def mat228 (v:Fin 3):Matrix (Fin 2) (Fin 2) ℤ := !![1, -(toNNRealSubm v:ℤ); 0, 1]
/-- 用外延性，把g化为matZ -/
theorem mat403 (v:Fin 3):(suppMonomialD5 hc z ρ h).g v = matZ K (mat228 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suppMonomialD5, onePtE5, mat228]
/-- 分类得maxAbs (mat228 v)≤3 -/
theorem matLeOne (v:Fin 3):maxAbs (mat228 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228, toNNRealSubm]
/-- 由同余性证明valNeZero174 -/
theorem valNeZero174:((((6:ℤ):K), ((1:ℤ):K)):K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
/-- 由degNeEval推得suppMonomialD6 -/
theorem suppMonomialD6 (h6Aux: ∀ v, ((6-toNNRealSubm v:ℤ):K) ≠ 0):(suppMonomialD5 hc z ρ h).saMvP (((6:ℤ):K), ((1:ℤ):K)) :=
  ⟨valNeZero174, fun v => by simpa [BinFm.Data.degNeEval, suppMonomialD5, onePtE5, sub_eq_add_neg] using h6Aux v⟩
/-- 阶梯滤过中有StepH y ρ -/
theorem leBotIffLtCeil {y:M.F} (h:BinFm.IntStep y ρ):StepH y ρ := (suppMonomialIff.2 h).2
/-- 用和式控制半径 -/
theorem sumBd83 [Infinite K] (hM:M.mass = 1) {p:K × K} (hp:p ≠ 0) :
    radius ((suppMonomialD5 hc z ρ h).saturatedFil.fiber p) ≤ ∑ v, radius (z v) := by
  let D₀ := suppMonomialD5 hc (fun _ => (0:M.F)) 0 fun _ => BinFm.IntStep.aevalIff
  have zero:radius (D₀.saturatedFil.fiber p) ≤ 0 := by
    have := ((leBotIffLtCeil (D₀.oneInfty hp)).filterLeB hM).1
    rwa [mul505, mul_zero, Nat.cast_zero] at this
  have h4 := BinFm.distBd11 (suppMonomialD5 hc z ρ h) D₀ rfl p hp
  rwa [iffEqZeroDist.1 (zero.antisymm (valNN _))] at h4
end Data
/-- 化简得dist x.negShift x=|x.mom1| -/
theorem dist7 {L:Type*} [CRL L] (hL:totalRank L = 1) (x:L2F L):dist x.negShift x = |x.mom1| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), L2F.distE12 hL, L2F.midEq hL, L2F.valEqZero13 hL, sq_abs]
  simp
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
/-- 把A.reduceFil化为negShift -/
theorem res6 (P) (y:A.M.F):A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
  rw [L2F.negShift, L2F.negShift, AGG.res9, AGG.resE2]
/-- 分类证函数为单射 -/
theorem injGt12:Function.Injective fun i => ((toNNRealSubm i:ℤ):ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [toNNRealSubm]
/-- 分类证toNNRealSubm非零 -/
theorem subNeZero4 (v:Fin 3):((6-toNNRealSubm v:ℤ):ℚ) ≠ 0 := by fin_cases v <;> norm_num [toNNRealSubm]
/-- 反证证toNNRealSubm非零 -/
theorem subNeZero5 (P:Nat.Primes) (hP:7 ≤ P.1) (v:Fin 3):((6-toNNRealSubm v:ℤ):AlgClosZMod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [toNNRealSubm] <;> omega
/-- 组合SuppDeg数据得到injGtMat -/
def injGtMat (z:Fin 3 → A.M.F) (ρ:ℕ) (h: ∀ v, BinFm.IntStep (z v) ρ) (fin: ∀ v, A.IsFinGenerated (z v)):AGG.SuppDeg A 3 :=
  ⟨suppMonomialD5 injGt12 z ρ h, mat228, mat403, fun v => by simp [mat228], fin, 3, matLeOne⟩
section Exact
variable {z:Fin 3 → A.M.F} {ρ:ℕ} (h: ∀ v, BinFm.IntStep (z v) ρ) (fin: ∀ v, A.IsFinGenerated (z v))
/-- 推出(injGtMat z ρ h fin).sumR=3*ρ -/
theorem finEqMul:(injGtMat z ρ h fin).sumR = 3*ρ := mul505 (hc := injGt12)
/-- 核验阶梯滤过中的injGtMat -/
theorem fin12:(injGtMat z ρ h fin).saMvP (atTopElim (6, 1)) := suppMonomialD6 (hc := injGt12) subNeZero4
/-- 构造StepH所需见证 -/
theorem stepEqFin:StepH ((injGtMat z ρ h fin).rHBd (atTopElim (6, 1))) (3*ρ:ℕ) ∧
    ((injGtMat z ρ h fin).rHBd (atTopElim (6, 1))).mom1 = ∑ v, (z v).mom1 ∧
    radius ((injGtMat z ρ h fin).rHBd (atTopElim (6, 1))) ≤ ∑ v, radius (z v) := by
  have off := fin12 h fin
  rw [← BinFm.Data.stepVarEq _ off, ← finEqMul h fin]
  exact ⟨leBotIffLtCeil (BinFm.Data.oneInfty _ off.1), BinFm.Data.sum3 _ off.1,
    sumBd83 (hc := injGt12) A.mass off.1⟩
end Exact
/-- 用和式控制d.D -/
theorem finLeSum2 (hA:NumMap d C) {z:Fin 3 → A.M.F} {ρ:ℕ} (h: ∀ v, BinFm.IntStep (z v) ρ) (fin: ∀ v, A.IsFinGenerated (z v))
    {r:ℝ} (h1:1 ≤ r) (hr:(3*ρ:ℕ) ≤ r) :
    d.D ((injGtMat z ρ h fin).rHBd (atTopElim (6, 1))) ≤ ∑ v, d.D (z v)+(6+6*C)*r^3 := by
  have sf4 := hA.clsA (injGtMat z ρ h fin) (6, 1) isCoprime_one_right (fin12 h fin)
  have hC := hA.nonneg
  have hPowEqLeTrans_17:ht (6, 1) ≤ 6*r := by
    have:ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log:Real.log (2*((3:ℕ):ℝ)*(3*ρ:ℕ)) ≤ 6*r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [finEqMul] at sf4
  refine sf4.trans ?_
  have a₁:((3*ρ:ℕ):ℝ)^2*ht (6, 1) ≤ r^2*(6*r) :=
    (mul_le_mul_of_nonneg_left hPowEqLeTrans_17 (sq_nonneg _)).trans (by gcongr)
  have a₂:C*((3*ρ:ℕ):ℝ)^2*Real.log (2*((3:ℕ):ℝ)*(3*ρ:ℕ)) ≤ C*r^2*(6*r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v)+_+C*_*Real.log (2*((3:ℕ):ℝ)*_) ≤ _
  linarith
/-- 选取E满足E'.saMvP -/
theorem finE (P:Nat.Primes) (hP:7 ≤ P.1) {z:Fin 3 → A.M.F} {ρ:ℕ} (h: ∀ v, BinFm.IntStep (z v) ρ)
    (fin: ∀ v, A.IsFinGenerated (z v)): ∃ E':BinFm.Data (A.res P).M 3, (injGtMat z ρ h fin).ResH P E' ∧
      E'.saMvP ((6:ℤ), (1:ℤ)) ∧ E'.rHBd ((6:ℤ), (1:ℤ)) =
        hZImpl (K := AlgebraicClosure (ZMod P)) P (fun v => (toNNRealSubm v:ℤ)) (fun v => A.reduceFil P (z v)) 6 := by
  let E' := suppMonomialD5 (injGtCl hP) (fun v => A.reduceFil P (z v)) ρ fun v => AGG.suppRes P (h v)
  have off:E'.saMvP ((6:ℤ), (1:ℤ)) := suppMonomialD6 (subNeZero5 P hP)
  refine ⟨E', ⟨mat403, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.stepVarEq off, Int.cast_one]
  exact (rangeBdOnePtEq P (injGtCl hP) (A.res P).mass E' (fun _ => rfl) 6).symm
end APF.ResGeo.Lift
end
end

/- P.M34459 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.Lift
end APF.ResGeo.Lift
open APF
open APF.ResGeo
open APF.ResGeo.Lift
variable [Arithmetic.Reg.srA]
open RMA
section Data
variable {K:Type} [Field K] {M:FMS.{0} K}
variable {hc:Function.Injective fun i => ((toNNRealSubm i:ℤ):K)} {z:Fin 3 → M.F} {ρ:ℕ} {h: ∀ v, BinFm.IntStep (z v) ρ}
end Data
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
section Exact
variable {z:Fin 3 → A.M.F} {ρ:ℕ} (h: ∀ v, BinFm.IntStep (z v) ρ) (fin: ∀ v, A.IsFinGenerated (z v))
end Exact
/-- 线性组合证最终有7≤p.1.1 -/
theorem Arithmetic.Reg.smBd4 (h₀:10 ≤ C₀): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ p:sm12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic.Reg.cBd 7 (Arithmetic.Reg.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 由单调性证使C'与3*c+4相等 -/
theorem Arithmetic.Reg.exArSubIff (hA:NumMap d C) (h₀:10 ≤ C₀) (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:3*c+8 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 3*c+4 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (y:Fin 3 → A.M.F) (R D:ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam^c → D ≤ s.J →
    ∃ w, IsRat d w (3*R+15) (3*D+s.lam^C') ∧ radius w ≤ ∑ v, radius (y v)+6 ∧
      EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => ∀ yb:Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v:ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFil p.1 (y v)) (yb v)+13) := by
  refine ⟨3*(c+1)+1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.sumLeD hA h₀ (c+2) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.smBd4 h₀,
    Arithmetic.Reg.cLeLam 18 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam (6+6*C) (Arithmetic.Reg.addLeSr5 C),
    Arithmetic.Reg.cBd 3 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s fib idealLeOne hl hContAt hJA ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hAddLeAr
  have midFrame:0 ≤ R := (valNN _).trans ((hy 0).range.filterLeB A.mass).1
  have h1:1 ≤ s.lam^c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14:(ρ:ℝ) ≤ R+3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one midFrame]
  choose z fin cellA ht opTgt mean using fun v => (hy v).inlBd hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int: ∀ v, BinFm.IntStep (z v) ρ := fun v => suppMonomialIff.1 (cellA v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6:((3*ρ:ℕ):ℝ) ≤ s.lam^(c+1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up:18*s.lam^(c+1) ≤ s.lam^(c+2) := by
    rw [pow_succ _ (c+1), mul_comm]
    gcongr
  have hSumEqBy: ∑ v, d.D (z v) ≤ 3*D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMem3 := finLeSum2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injGtMat z ρ int fin
  have spanUniv_33: |(E.rHBd (atTopElim (6, 1))).mom1| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaxIffAlgMap hA (AGG.imSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMem3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c+1), pow_succ, mul_comm]
    gcongr
  · refine (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have: ∀ v, radius (z v) ≤ radius (y v)+2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, opTgt v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero:0 ≤ s.lam^(c+1) := by positivity
    have log:Real.log (2*E.H*E.sumR) ≤ s.lam^(c+2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ: ∑ v, d.D (E.z v) ≤ s.J^4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJA 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubset, e⟩ := finE p.1 (idealLeOne p) int fin
    have h₁:dist (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1))).negShift) (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1)))) ≤ 6 :=
      (distBd3 _ _ _).trans ((dist7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubset).trans (anti (Nat.zero_le _))
    have h₃ := distBd19 p.1 (injGtCl (idealLeOne p)) (fun v => A.reduceFil p.1 (z v)) yb 6
    have h₄: ∀ v, dist (A.reduceFil p.1 (z v)) (yb v) ≤ 2+dist (A.reduceFil p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFil p.1 (y v)) _).trans (by linarith [distBd3 p.1 (z v) (y v), opTgt v])
    rw [e, Sc.tiA, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end
end
end
end

/- P.M07574 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Shadow
variable {q q':ℕ} (B:Box q q') (h:2 ≤ q) (h':2 ≤ q')
include h h'
/-- 双向比较，将H化为和 -/
theorem logE7:H (smSz B.I) = Real.log q+Real.log q' := by
  have:NeZero q := ⟨by omega⟩
  have:NeZero q' := ⟨by omega⟩
  have valE2 := B.valE2 h h'
  rw [← le_antisymm (logBdLe (smSz4 _).1 (B.smSz2 h h').1) (logBdLe valE2.1 (B.smSz2 h h').2), valE2.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense]
omit [NeZero p] in
/-- 把ctbleAlgNums化为stabProj -/
theorem labelMonoGt (hp:7 ≤ p) (θ:ℝ≥0) {z:W.M.F} (hz:StabFix (pairV B.X B.Y) z):ctbleAlgNums θ B z =
    stabProj (smSz B.I) (APF.RMA.box (hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => B.g (toNNRealSubm v) • z) 6) (θ • negFil W B.I)) := by
  have label: ∀ v, StabFix (smSz B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.smSz2 h h').1).smul (B.g v)).mono fun ω ω' e => (B.suppAlg v).fderivE.2 ω ω' e
  have fix:StabFix (smSz B.I) (hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => B.g (toNNRealSubm v) • z) 6) := fun g hg => by
    rw [appActGt (injGtCl hp)]
    exact congrArg (hZImpl p _ · 6) (funext fun v => label _ g hg)
  rw [ctbleAlgNums, iocE (B := InrD.cardLeMul B.I) (T := smSz B.I) rfl fix, InrD.exAlgClos, InrD.cardLeMul, one_smul]
end Shadow
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
end APF.ResGeo.Lift
end
end

/- P.M88393 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
section Inc
variable {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {lam η:ℝ} (S:DenseD sm29 n lam η)
/-- 将dist值化为dist x y -/
theorem DenseD.dist8 (x y:S.W.M.F):dist (S.evalEqZero2 x) (S.evalEqZero2 y) = dist x y :=
  (FMS.isoCone S.φ S.logAbs).dist_eq x y
/-- evalEqZero2与box换序 -/
theorem DenseD.coneMatEq (x y:S.W.M.F):S.evalEqZero2 (APF.RMA.box x y) = (APF.RMA.box (S.evalEqZero2 x) (S.evalEqZero2 y)) := FMS.coneE S.φ S.logAbs x y
/-- 证明evalEqZero2与数乘相容 -/
theorem DenseD.isoEqEq (c:ℝ≥0) (x:S.W.M.F):S.evalEqZero2 (c • x) = c • S.evalEqZero2 x :=
  L2F.lipschitzOneEq _ S.logAbs (S.φ.app Unit).map_top' c x
/-- 证明evalEqZero2与数乘相容 -/
theorem DenseD.appTopEq (g:MixRen) (x:S.W.M.F):S.evalEqZero2 (g • x) = g • S.evalEqZero2 x := S.smLocEq g x
/-- 把S.evalEqZero2化为truncate -/
theorem DenseD.smLocEq3 (a:ℝ≥0) (x:S.W.M.F):S.evalEqZero2 (x.truncate a) = (S.evalEqZero2 x).truncate a :=
  L2F.stepIteEq2 _ S.logAbs (S.φ.app Unit).map_top' a x
/-- 合并mom1与半径的条件 -/
theorem DenseD.coneIdMatIdEq (x:S.W.M.F):(S.evalEqZero2 x).mom1 = x.mom1 ∧ radius (S.evalEqZero2 x) = radius x :=
  ⟨FMS.coneE5 S.φ S.logAbs x, (L2F.mat18 _ S.logAbs (S.φ.app Unit).map_top' x x).2⟩
/-- 推出S.evalEqZero2 0=0 -/
theorem DenseD.valEqZero31:S.evalEqZero2 0 = 0 := FMS.coneEqZero S.φ S.logAbs
/-- 将evalEqZero2值化为entF sm29 Z -/
theorem DenseD.rangeStepEq {Γ:Type} {Z:MSS → Γ} (h:Loc Z):S.evalEqZero2 (entF S.W Z) = entF sm29 Z := S.hConeEqSm _ (setoidKer h)
/-- 将evalEqZero2值化为negFil sm29 I -/
theorem DenseD.smId10 (I:Finset MAI):S.evalEqZero2 (negFil S.W I) = negFil sm29 I := S.hConeEqSm _ ⟨I, PathP.smCond2 le_top⟩
/-- 逐点证evalEqZero2与投影换序 -/
theorem DenseD.proj8 (Γ:Subgroup MixRen) [Finite Γ] (x:S.W.M.F) :
    S.evalEqZero2 (CAT0.proj {y | ∀ g ∈ Γ, g • y = y} x) = CAT0.proj {y | ∀ g ∈ Γ, g • y = y} (S.evalEqZero2 x) := by
  have := Fintype.ofFinite Γ
  have fixed: ∀ {X:Type} [MulAction MixRen X], {y:X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    Set.ext fun _ => ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩
  have:IsIsometricSMul Γ S.W.M.F := ⟨fun g => isometry_smul _ g.1⟩
  have:IsIsometricSMul Γ sm29.M.F := ⟨fun g => isometry_smul _ g.1⟩
  rw [fixed, fixed, ← CAT0.univEqProj, ← CAT0.univEqProj]
  refine (CAT0.kRangeGt _ _ _ (fun _ _ => by positivity) (by simp) (FMS.isoCone S.φ S.logAbs)).trans ?_
  congr 1
  exact funext fun g:Γ => S.smLocEq g.1 x
/-- evalEqZero2与hZImpl换序 -/
theorem DenseD.appIncGt {k:ℕ} {c:Fin k → ℤ} (hc:Function.Injective fun i => (c i:AlgebraicClosure (ZMod p)))
    (z:Fin k → S.W.M.F) (s:ℤ):S.evalEqZero2 (hZImpl p c z s) = hZImpl p c (fun v => S.evalEqZero2 (z v)) s :=
  (appA p hc S.φ S.logAbs z s).symm
end Inc
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
end APF.ResGeo
end
end

/- P.M40593 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.Lift
end APF.ResGeo.Lift
open APF
open APF.ResGeo
open APF.ResGeo.Lift
variable [Arithmetic.Reg.srA]
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {C₀:ℕ}
/-- 由单调性证使C'与6*c+27相等 -/
theorem Arithmetic.Reg.exSubIffIsRat (hA:NumMap d C) (h₀:10 ≤ C₀) (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:6*c+27 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 6*c+27 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2,
    ∀ (y:Fin 3 → A.M.F) (R D:ℝ) (I:Finset MAI) (θ:ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam^c →
    D ≤ s.J → H (smSz I) ≤ (Arithmetic.Reg.sumEv s)^2 → θ ≤ 2*s.lam →
    ∃ w, IsRat d w (3*R+2*s.lam*(Arithmetic.Reg.sumEv s)^2+16) (3*D+s.lam^C') ∧
      radius w ≤ ∑ v, radius (y v)+2*s.lam * √(H (smSz I))+8 ∧
      EvalGtNcard (s.tiA c) fun p:sm12 C₀ s.J => ∀ yb:Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (APF.RMA.box (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v:ℤ)) yb 6) (θ • negFil (A.res p.1) I)) ≤ ∑ v, dist (A.reduceFil p.1 (y v)) (yb v)+15) := by
  obtain ⟨C₁, hAr2, powEqDet⟩ := Arithmetic.Reg.exArSubIff hA h₀ (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, neg⟩ := Arithmetic.Reg.subIffLeIsRat hA (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₃, hArMvP, box⟩ := Arithmetic.Reg.isRatBd hA h₀ (c+3) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  set m := C₁+C₂+C₃+1
  refine ⟨m+1, by omega, ?_⟩
  filter_upwards [powEqDet,
    neg,
    box,
    Arithmetic.Reg.cLeLam 18 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 2 m (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd4 2 1 (c+1) (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd4 2 0 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd] with s powEqDet neg box hl tendstoGtCoeff hm hJA hMulLeNonnegRight4 hMulLeNonnegRight3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear hAddLeAr hAr2 hArBd hArMvP
  have h1:1 ≤ s.lam := by linarith
  have rkEqSm: ∀ {a b:ℕ}, a ≤ b → s.lam^a ≤ s.lam^b := pow_le_pow_right₀ h1
  have hOneBd28: ∀ a, s.tiA a ≤ 1 := fun a => by simpa [Sc.tiA] using anti (Nat.zero_le a)
  have step: ∀ a, 18*s.lam^a ≤ s.lam^(a+1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have ideal4:4*s.J ≤ s.J^3 := by nlinarith [mul_le_mul hJA hJA (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (rkEqSm (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul2⟩ := neg I hI
  have hIsRatEqBy:IsRat d (θ • n₀) (2*s.lam*(Arithmetic.Reg.sumEv s)^2) (2*s.lam^m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ*s.lam^C₂ ≤ 2*s.lam*s.lam^C₂ := by gcongr
      _ = 2*s.lam^(C₂+1) := by ring
      _ ≤ 2*s.lam^m := by gcongr; omega
  have hDistEqBy_7:dist (θ • n₀) (θ • negFil A.toGsGeo I) ≤ 1 := by
    rw [RMA.distE]
    rw [pow_one] at hMulLeNonnegRight4
    exact le_trans (by gcongr) (hMulLeNonnegRight4.trans (hOneBd28 _))
  have pm:s.lam^C₁ ≤ s.lam^m ∧ s.lam^C₃ ≤ s.lam^m ∧ 0 ≤ s.lam^m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, rkEqSm (show c+1 ≤ c+3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, rkEqSm (show 2+1 ≤ c+3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, sm67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq:radius (negFil A.toGsGeo I) = √(H (smSz I)) := by
      rw [← (powEqSz (W := A.toGsGeo) I).2, Real.sqrt_sq (valNN _)]
    have hMulLeNonnegLeft8:radius (θ • negFil A.toGsGeo I) ≤ 2*s.lam * √(H (smSz I)) := by
      rw [val3, negOneSmulValuationEq]
      gcongr
    have := distBd h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeNonnegLeft8 ⊢
    linarith [dist_triangle w (APF.RMA.box h (θ • n₀)) 0, dist_triangle (θ • n₀) (θ • negFil A.toGsGeo I) 0, hOneBd28 (c+3)]
  · rw [pow_zero, mul_one] at hMulLeNonnegRight3
    linarith [anti (show c+0+1 ≤ c+3 by omega)]
  · have h₃ := (distBd3 p.1 _ _).trans hDistEqBy_7
    rw [AGG.resE p.1 θ (negFil _ I), res14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBd28 (c+3)]
end
end
end
end

/- P.M50577 -/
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
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 定义FamA -/
abbrev Arithmetic.Reg.FamA (A:AGG) (n C₀:ℕ) (s:Sc) := ∀ p:sm12 C₀ s.J, DenseD (p := p.1) (A.res p.1) n s.lam (Arithmetic.Reg.srMem s)
/-- 验证剩余族的EvalGtNcard -/
def Arithmetic.Reg.RedFun {s:Sc} (𝒮:Arithmetic.Reg.FamA A n C₀ s) (ς e:ℝ) (y:A.M.F)
    (x: ∀ p:sm12 C₀ s.J, (MSS → ZMod ((p.1:ℕ)^n)) → (𝒮 p).W.M.F) (V:MSS → ℤ):Prop :=
  EvalGtNcard ς fun p => ∀ E, FilterPrimesPrimes s E V → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e
section
namespace APF.ResGeo.RedFun
end APF.ResGeo.RedFun
open APF.ResGeo.RedFun
variable {s:Sc} {𝒮:Arithmetic.Reg.FamA A n C₀ s} {ς e:ℝ} {y:A.M.F}
  {x: ∀ p:sm12 C₀ s.J, (MSS → ZMod ((p.1:ℕ)^n)) → (𝒮 p).W.M.F} {V:MSS → ℤ}
/-- 由单调性证明mono -/
theorem Arithmetic.Reg.RedFun.mono (h:Arithmetic.Reg.RedFun 𝒮 ς e y x V) {ratMono_2 e':ℝ} (renaming10:ς ≤ ratMono_2) (he:e ≤ e'):Arithmetic.Reg.RedFun 𝒮 ratMono_2 e' y x V :=
  EvalGtNcard.mono h renaming10 fun _ H E hE => (H E hE).trans he
/-- 由单调性证明g -/
theorem Arithmetic.Reg.RedFun.g (h:Arithmetic.Reg.RedFun 𝒮 ς e y x V) (hx: ∀ p, Eqv (x p)) (hV:Loc V) (g:MixRen) :
    Arithmetic.Reg.RedFun 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcard.mono h le_rfl fun p H E hE => by
  have back: ∀ {Γ:Type} (Z:MSS → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locA (hV.locA g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, DenseD.appTopEq, res7, dist_smul]
  exact H _ hat
end
/-- 最终满足对数条件 -/
private theorem Arithmetic.Reg.smBd14 (n C₀:ℕ)
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ p:sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1:ℕ)^n))) ≤ s.J := by
  filter_upwards [Arithmetic.Reg.logLeAr,
    Arithmetic.Reg.evalE9 (n*(C₀+1)) 1 (Arithmetic.Reg.addLeSr2 n C₀) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s hLog9 hl ⟨ht, _, hJA⟩ h2 p
  have hp:((p.1:ℕ):ℝ) ≤ s.J^(C₀+1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n*Real.log (p.1:ℕ) ≤ n*(((C₀+1:ℕ):ℝ)*(Arithmetic.Reg.sumEv s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left hLog9 (by positivity))
    _ = n*(C₀+1)*(Arithmetic.Reg.sumEv s)^1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
/-- 由单调性证最终满足积条件 -/
theorem Arithmetic.Reg.arSubIff8 (_h₀:10 ≤ C₀) (c:ℕ)
    [Arithmetic.Reg.Bd (n:ℝ)] [Arithmetic.Reg.Bd (C₀:ℝ)] (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) (ς e:ℝ) (y:A.M.F) x
    (V V':MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2*s.J⁻¹^5 → Arithmetic.Reg.RedFun 𝒮 ς e y x V → Arithmetic.Reg.RedFun 𝒮 ς (e+s.tiA c) y x V' := by
  filter_upwards [Arithmetic.Reg.nLeLam (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.smBd14 n C₀,
    Arithmetic.Reg.cBd 4 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 4 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  clear hAddLeAr
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A:0 ≤ s.J⁻¹ := by positivity
  have hPSGt:s.J⁻¹ ≤ 1/4 := by rw [one_div]; gcongr
  have hat:FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15:eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹^3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3),
        pow_nonneg j0A 3]
  have mulReal:s.J⁻¹^3 ≤ 1/2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le:DistSm 0 (x p) fun E => (1:ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four:4 ≤ s.lam^(c+1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
/-- 由单调性证最终满足商条件 -/
theorem Arithmetic.Reg.arSubIff3 (c:ℕ)
    (hAddLeAr:4*c+5 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) (ς e R B:ℝ) (y:A.M.F) x (V:MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1/2 →
    IsRat d y R B → Arithmetic.Reg.RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((Arithmetic.Reg.sumEv s)+1) B ∧ Arithmetic.Reg.RedFun 𝒮 ς (e+s.tiA c) y' x V := by
  filter_upwards [Arithmetic.Reg.distBd23 (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.arSubIff6,
    Arithmetic.Reg.valPos13 h₀,
    Arithmetic.Reg.evalEqDep 100 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd2,
    Arithmetic.Reg.lamBd4 2 0 0 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  clear hAddLeAr
  set a := (Arithmetic.Reg.sumEv s).toNNReal
  have ha:(a:ℝ) = (Arithmetic.Reg.sumEv s) := Real.coe_toNNReal _ (by linarith)
  have root:10 * √(Arithmetic.Reg.sumEv s) ≤ (Arithmetic.Reg.sumEv s) := by
    have:10 ≤ √(Arithmetic.Reg.sumEv s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (Arithmetic.Reg.sumEv s) by linarith)]
  have opTgt: ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e+s.tiA (c+1) ∧
        |(y.truncate a).mom1| ≤ e+s.tiA (c+1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2F.lipschitzGtLam a).dist_le_mul (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E))
    rw [← DenseD.dist8, DenseD.smLocEq3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← AGG.res10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBd2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFil p.1 (y.truncate a))
      (((𝒮 p).coneIdMatIdEq _).1.trans mean)
    rw [AGG.resE2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk h renaming10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (opTgt p E hE.1 (hp E hE)).2
  have mulReal:s.tiA (c+1) ≤ 1/2 := by
    have := anti (show 0+0+1 ≤ c+1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
/-- 选取C满足Loc -/
theorem Arithmetic.Reg.bLeIsRat (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:30*c+49 ≤ Arithmetic.Reg.srA.be): ∃ C':ℕ, C' = 30*c+47 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) {Γ:Type} (Z:MSS → Γ) (v:A.M.F)
    (R B:ℝ) (existsAnalyticAtMulPos: ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam^c → B ≤ 2*s.J^2 →
    ∃ w, IsRat d w (R+1) (B+s.lam^C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))+s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.Reg.bLeIsRat2 hA h₀ (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.Reg.lamBd4 3 0 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c+1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBd27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBd27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.sg26 Z I
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean (Lift.sg23 Z I) v R B hvAux (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
/-- 由单调性证最终满足和条件 -/
theorem Arithmetic.Reg.isRelBind (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)] (hAddLeAr:30*c+79 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) (v:A.M.F) (R B:ℝ) (existsAnalyticAtMulPos: ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam^c → B ≤ 2*s.J^2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))+s.tiA c := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.Reg.bLeIsRat (n := n) hA h₀ (c+1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic.Reg.lamBd4 2 0 c (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
end
end
end
end

/- P.M78171 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 用和控制eventProb A -/
theorem addBd5 {A B B':MSS → Prop} (h: ∀ ω, A ω → B ω ∨ B' ω):eventProb A ≤ eventProb B+eventProb B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)
/-- 推出moveVar g⁻¹ (moveVar g Z)=Z -/
theorem eIdL {Γ:Type} (g:MixRen) (Z:MSS → Γ):moveVar g⁻¹ (moveVar g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]
/-- 推出LocU (isHomMap E₁ E₂ c) -/
theorem shiftMod {m:ℕ} [NeZero m] {E₁ E₂:MSS → ZMod m} (h:LocU (pairV E₁ E₂)) (c:ℤ):LocU (isHomMap E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := indepIff.1 h
  exact (Indep.mvPDvdEval h₁ hi fun z => Equiv.addRight ((c:ZMod m)*z)).1
/-- 由eIdL推得loc18 -/
theorem loc18 {s:Sc} {m:ℕ} [NeZero m] {E:MSS → ZMod m} {V:MSS → ℤ} {g:MixRen} (h:FilterPrimesPrimes s E (moveVar g V))
    (hV:Loc V):FilterPrimesPrimes s (moveVar g⁻¹ E) V := by
  simpa only [eIdL] using h.locA (hV.locA g) g⁻¹
/-- 由not_or推得loc15 -/
theorem loc15 {s:Sc} (hJA:4 ≤ s.J) {m:ℕ} [NeZero m] {E₁ E₂:MSS → ZMod m} {X Y:MSS → ℤ} {g:MixRen} {v:ℤ}
    (hE:LocU (pairV E₁ E₂)) (h:eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3*s.J⁻¹^5)
    (hg:eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω+v*Y ω, Y ω)) ≤ s.J⁻¹^5) :
    FilterPrimesPrimes s (isHomMap E₁ E₂ v) (moveVar g X) ∧ FilterPrimesPrimes s E₂ (moveVar g Y) := by
  have hJ0Aux:0 < s.J := by linarith
  have four:3*s.J⁻¹^5+s.J⁻¹^5 ≤ s.J⁻¹^4 :=
    calc 3*s.J⁻¹^5+s.J⁻¹^5 = 4*s.J⁻¹*s.J⁻¹^4 := by ring
      _ ≤ s.J*s.J⁻¹*s.J⁻¹^4 := by gcongr
      _ = s.J⁻¹^4 := by rw [mul_inv_cancel₀ hJ0Aux.ne', one_mul]
  have key: ∀ B:MSS → Prop, (∀ ω, E₁ ω = sm2 m X ω → E₂ ω = sm2 m Y ω → moveVar g X ω = X ω+v*Y ω →
      moveVar g Y ω = Y ω → ¬ B ω) → eventProb B ≤ s.J⁻¹^4 := fun B hB => by
    refine (addBd5 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra hNeA
    simp only [not_or, not_not, Prod.ext_iff] at hNeA
    exact hB ω hNeA.1.1 hNeA.1.2 hNeA.2.1 hNeA.2.2 hω
  refine ⟨⟨shiftMod hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (indepIff.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [isHomMap, sm2, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [sm2, h₂, h₄, not_not]
/-- 转换数域得0≤ε -/
theorem powNonneg {C₀:ℕ} {J ε:ℝ} {Q:sm12 C₀ J → Prop} (h:EvalGtNcard ε Q) (hn:0 < instProperSpaceMat C₀ J):0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)
/-- 推出|radius x-radius y|≤dist x y -/
theorem subLeDist9 {X:Type*} [MetricSpace X] [RMA X] (x y:X): |radius x-radius y| ≤ dist x y :=
  abs_dist_sub_le x y 0
/-- 化简得dist y.negShift y=|y.mom1| -/
theorem dist7 {L:Type*} [CRL L] (hm:totalRank L = 1) (y:L2F L):dist y.negShift y = |y.mom1| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), L2F.distE12 hm, L2F.midEq hm, L2F.valEqZero13 hm]
  simp
/-- 要求AMAlg含pos及small -/
structure AMAlg (η l:ℝ):Prop where
  pos:0 < η
  small:η < 1/4
  hLe_7:η/2 ≤ winMass η
  expBd2:winMass η ≤ η
  expBd4:Real.exp (winMass η) ≤ 1+η
  mulBd2:l/2 ≤ lo η l
  lo_le:lo η l ≤ l
  len:hiEnd η l-lo η l ≤ (1+η)*lo η l*winMass η
/-- 由单调性得AMAlg η l -/
theorem subA {η l:ℝ} (h0:0 < η) (h4:η < 1/4) (hl:0 ≤ l):AMAlg η l := by
  have:Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := WinOK.expBd2 (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo:l/2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw:0 ≤ winMass η := by linarith
  have hhi:hiEnd η l = lo η l*Real.exp (winMass η) := by
    have:0 < 1-η/4 := by linarith
    have h₀ := h0.le
    rw [winMass, Real.exp_log (by positivity), hiEnd, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have hexpAux:Real.exp (winMass η)-1 ≤ Real.exp (winMass η)*winMass η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-winMass η)) (Real.exp_pos (winMass η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc hiEnd η l-lo η l = lo η l*(Real.exp (winMass η)-1) := by rw [hhi]; ring
    _ ≤ lo η l*((1+η)*winMass η) := by
        gcongr
        · linarith
        · exact hexpAux.trans (by gcongr)
    _ = _ := by ring
section ValMvPH
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n j:ℕ} {lam η α:ℝ} (T:TowerConstsAux W n lam η)
/-- 逐点得T.ValMvPH j 1=T.G (j+1) -/
theorem add35 (j:ℕ):T.ValMvPH j 1 = T.G (j+1) := by
  funext E
  simp [TowerConstsAux.ValMvPH, toNNRealAux10]
/-- 推出CtrEqv (T.ValMvPH j α) -/
theorem icc5 (hj:j < n) (hα:α ∈ Set.Icc (0:ℝ) 1):CtrEqv (T.ValMvPH j α) := T.zModGt2 j hj α hα
/-- 推出Le (T.ValMvPH j α) (entF W) -/
theorem loLe (hj:j < n) (hα:α ∈ Set.Icc (0:ℝ) 1):Le (T.ValMvPH j α) (entF W) := T.zModGt_5 j hj α hα
/-- 用√(n*winMass η)控制半径 -/
theorem mulBd12 (hj:j < n) (hα:α ∈ Set.Icc (0:ℝ) 1) (hw:0 ≤ winMass η) {E} (hE:LocU E) :
    radius (T.ValMvPH j α E) ≤ √(n*winMass η) := by
  have hj':(j:ℝ)+1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.toNNRealEqPow j hj α hα E hE).2.1.trans (by gcongr))
/-- 将dist化为积 -/
theorem distEqMul (hj:j < n) (hα:α ∈ Set.Icc (0:ℝ) 1) {E} (hE:LocU E) :
    dist (T.ValMvPH j α E) (T.G (j+1) E) = (1-α) * √(winMass η) := by
  have h := congrArg (√·) (T.toNNRealEqPow j hj α hα E hE).2.2
  have h₁:0 ≤ 1-α := sub_nonneg.2 hα.2
  simpa only [TowerConstsAux.ValMvPH, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end ValMvPH
end APF.ResGeo.TranscendentalEval
end
end

/- P.M74777 -/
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
/-- 多项式估算证明arSubIff2 -/
theorem Arithmetic.Reg.arSubIff2: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, AMAlg (Arithmetic.Reg.srMem s) s.lam := by
  filter_upwards [Arithmetic.Reg.evalEqDep 3 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s ht hl
  have h:(Arithmetic.Reg.sumEv s)⁻¹ ≤ 1/3 := by rw [one_div]; gcongr
  have h0:0 < (Arithmetic.Reg.sumEv s)⁻¹ := by positivity
  refine subA (by change 0 < (Arithmetic.Reg.sumEv s)⁻¹^2; positivity) ?_ hl
  change (Arithmetic.Reg.sumEv s)⁻¹^2 < _
  nlinarith
/-- 由单调性证最终满足积条件 -/
theorem Arithmetic.Reg.lamNonneg: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, 0 ≤ (1+3 / √(Arithmetic.Reg.sumEv s))*lo (Arithmetic.Reg.srMem s) s.lam*winMass (Arithmetic.Reg.srMem s) ∧
    (1+3 / √(Arithmetic.Reg.sumEv s))*lo (Arithmetic.Reg.srMem s) s.lam*winMass (Arithmetic.Reg.srMem s) ≤ s.lam := by
  filter_upwards [Arithmetic.Reg.arSubIff2,
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s h ht hl
  have h₁:1 ≤ √(Arithmetic.Reg.sumEv s) := Real.one_le_sqrt.2 ht
  have h₂:3 / √(Arithmetic.Reg.sumEv s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃:0 ≤ lo (Arithmetic.Reg.srMem s) s.lam := by linarith [h.mulBd2]
  have h₄:0 ≤ winMass (Arithmetic.Reg.srMem s) := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1+3 / √(Arithmetic.Reg.sumEv s))*lo (Arithmetic.Reg.srMem s) s.lam*winMass (Arithmetic.Reg.srMem s) ≤ (1+3)*s.lam*(1/4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBd2, h.small]
    _ = s.lam := by ring
end
end
end
end

/- P.M21861 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 取exMvIdeal为-((v:ℕ):ℤ) -/
def exMvIdeal (k:ℕ) (v:Fin k):ℤ := -((v:ℕ):ℤ)
/-- 用外延性证函数为单射 -/
theorem injGtOnePt (K:Type*) [Ring K] (p:ℕ) [CharP K p] {k:ℕ} (hk:k ≤ p) :
    Function.Injective fun v => (exMvIdeal k v:K) := fun v w h => by
  simp only [exMvIdeal, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)
/-- 用外延性求matZ的值 -/
theorem onePt8 (K:Type) [Field K] {k:ℕ} (v:Fin k) :
    matZ K !![1, ((v:ℕ):ℤ); 0, 1] = BinFm.toZeroMat (((exMvIdeal k v:ℤ):K):OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [BinFm.toZeroMat, matZ, exMvIdeal]
/-- 由v和v构造dAux -/
def dAux {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (hk:Function.Injective fun v => (exMvIdeal k v:K))
    (z:Fin k → M.F) (R:ℕ) (hz: ∀ v, BinFm.IntStep (z v) R):BinFm.Data M k where
  g v := matZ K !![1, ((v:ℕ):ℤ); 0, 1]
  det v := by simp [matZ, Matrix.det_fin_two]
  pairwise_point_ne v w h e := h (hk (by simpa [matZ, exMvIdeal, eq_comm] using e))
  z := z
  R _ := R
  int := hz
/-- 构造D.saMvP所需见证 -/
theorem dAux3 {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (D:BinFm.Data M k)
    (hg: ∀ v, D.g v = matZ K !![1, ((v:ℕ):ℤ); 0, 1]) {Q:ℤ} (hQ: ∀ v:Fin k, ((Q+(v:ℕ):ℤ):K) ≠ 0) :
    D.saMvP ((Q:K), ((1:ℤ):K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [BinFm.Data.degNeEval, hg, matZ] using hQ v⟩
variable {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n j k:ℕ} {lam η α:ℝ} (S:DenseD sm29 n lam η)
/-- 用数乘定义lab -/
def lab {W:ResGG p} (T:TowerConstsAux W n lam η) (j:ℕ) (α:ℝ) (E E':MSS → ZMod (p^n)):W.M.F :=
  toNNRealSubm2 η lam • (APF.RMA.box (T.ValMvPH j α E) (T.G j E'))
/-- 用δ控制距离 -/
theorem distBd48 {s:Sc} (hj:j < n) (hα:α ∈ Set.Icc (0:ℝ) 1) {X Y:MSS → ℤ} (hX:Loc X) (hY:Loc Y)
    {z:sm29.M.F} {δ:ℝ} (h: ∀ E E', FilterPrimesPrimes s E X → FilterPrimesPrimes s E' Y → dist z (S.evalEqZero2 (lab S.T j α E E')) ≤ δ) (g:MixRen)
    {E E':MSS → ZMod (p^n)} (hE:FilterPrimesPrimes s E (moveVar g X)) (hEImpl:FilterPrimesPrimes s E' (moveVar g Y)) :
    dist (g • z) (S.evalEqZero2 (lab S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (loc18 hE hX) (loc18 hEImpl hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.appTopEq, lab, lab, smul_comm, isoWithEq, (icc5 S.T hj hα).eqv _ _ hE.1,
    (S.T.eqvReflMat j hj.le).eqv _ _ hEImpl.1]
variable (hw:AMAlg η lam) (hl:2 ≤ lam) (hj:j < n) (hk:5 ≤ k) (hkp:k ≤ p) (hα:1/2 ≤ α) (hα':α ≤ 1)
  {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂)) (Q:ℤ)
include hw hj hk hkp hα hα' hE
include hl
end APF.ResGeo.TranscendentalEval
end
end

/- P.M74735 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 由单调性得log7 C k R k≤4*C*l^6 -/
theorem logLePow8 {C l:ℝ} (hC:0 ≤ C) (hl:1 ≤ l) {k R:ℕ} (hk:(k:ℝ) ≤ l) (hR:(R:ℝ) ≤ l) :
    log7 C k R k ≤ 4*C*l^6 := by
  have h₁:Real.log (2*k) ≤ 2*l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂:Real.log (2*k*R) ≤ 2*l*l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃:0 ≤ Real.log (2*k) := by exact_mod_cast Real.log_natCast_nonneg (2*k)
  have h₄:0 ≤ Real.log (2*k*R) := by exact_mod_cast Real.log_natCast_nonneg (2*k*R)
  calc log7 C k R k ≤ C*l^3*l^2*(2*l)+C*(l*l)^2*(2*l*l) := by unfold log7; gcongr
    _ = 4*C*l^6 := by ring
/-- 改写得E.saMvP (atTopElim (Q,1)) -/
theorem dCast {k:ℕ} (E:AGG.SuppDeg A k) (hg: ∀ v, E.exIsFac v = !![1, ((v:ℕ):ℤ); 0, 1]) {Q:ℕ} (hQ:1 ≤ Q) :
    E.saMvP (atTopElim (Q, 1)) :=
  dAux3 E.toData (fun v => by rw [E.cast, hg]) fun v => by
    have:(0:ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity
/-- 用对数和控制d.D -/
theorem logBd79 (hA:NumMap d C) {k:ℕ} (E:AGG.SuppDeg A k) {R Q:ℕ} (hQ:1 ≤ Q) (hR: ∀ v, E.R v = R)
    (hg: ∀ v, E.exIsFac v = !![1, ((v:ℕ):ℤ); 0, 1]):d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q*(radius (E.rHBd (atTopElim (Q, 1))).negShift*(∑ v, radius (E.z v).negShift-radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      (k+1)*log7 C k R E.H := by
  obtain ⟨main, expIdentityMemSubalgebra, -⟩ := hA.clsA3 E R (Q, 1) (.triv A) hR isCoprime_one_right (dCast E hg hQ)
    (by simp [AGG.CharZeroInj.triv])
  have hQ':(0:ℝ) < Q := by exact_mod_cast hQ
  have e:ht ((Q:ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have hMax3: ∑ v, max (ht ((Q:ℤ), 1)-Real.log |(E.u v (Q, 1):ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [AGG.SuppDeg.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_:v ∈ Finset.univ) => expIdentityMemSubalgebra v
  rw [hMax3] at main
  simp only [d.trivE, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith
/-- 由toData和v构造dExtIff -/
def dExtIff {k:ℕ} (z:Fin k → A.M.F) (R:ℕ) (hf: ∀ v, A.IsFinGenerated (z v)) (hz: ∀ v, BinFm.IntStep (z v) R) :
    AGG.SuppDeg A k where
  toData := dAux (fun v w h => by simpa [exMvIdeal, Fin.ext_iff] using h) z R hz
  exIsFac v := !![1, ((v:ℕ):ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include h₀
include hA
end APF.ResGeo.TranscendentalEval
end
end

/- P.M86183 -/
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
/-- 由单调性证使C'与7*c+1相等 -/
theorem Arithmetic.Reg.logBd40 (hA:NumMap d C) (c:ℕ)
    [Arithmetic.Reg.Bd (C:ℝ)]: ∃ C':ℕ, C' = 7*c+1 ∧ (∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {k:ℕ} (E:AGG.SuppDeg A k) (R Q:ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v:ℕ):ℤ); 0, 1]) → E.H = k → (k:ℝ) ≤ s.lam^c →
    (R:ℝ) ≤ s.lam^c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q*(radius (E.rHBd (atTopElim (Q, 1))).negShift*(∑ v, radius (E.z v).negShift-radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam^C') := by
  refine ⟨7*c+1, by omega, ?_⟩
  filter_upwards [Arithmetic.Reg.cLeLam (8*C) (Arithmetic.Reg.mulLeSr C),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBd79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl:1 ≤ s.lam^c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀:0 ≤ log7 C k R k := by
    have h₃:0 ≤ Real.log (2*k) := by exact_mod_cast Real.log_natCast_nonneg (2*k)
    have h₄:0 ≤ Real.log (2*k*R) := by exact_mod_cast Real.log_natCast_nonneg (2*k*R)
    unfold log7
    positivity
  calc (k+1)*log7 C k R E.H ≤ (s.lam^c+s.lam^c)*(4*C*(s.lam^c)^6) := by
        rw [hH]
        gcongr
        exact logLePow8 hA.nonneg hl hk hR'
    _ = 8*C*s.lam^(7*c) := by ring
    _ ≤ s.lam*s.lam^(7*c) := by gcongr
    _ = s.lam^(7*c+1) := by ring
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include h₀
/-- 清分母证最终满足和条件 -/
theorem Arithmetic.Reg.logLeSubm2 (C₁:ℝ)
    [Arithmetic.Reg.Bd (C₁:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ k Q:ℕ, 1 ≤ Q → (k:ℝ) ≤ s.lam → Real.log Q ≤ C₁*s.J →
    EvalGtNcard (s.tiA 1) fun p:sm12 C₀ s.J => ∀ v:Fin k, ¬ ((p.1.1:ℕ):ℤ) ∣ (Q:ℤ)+(v:ℕ) := by
  filter_upwards [Arithmetic.Reg.powBd30 h₀,
    Arithmetic.Reg.cBd (2*C₁+2) (Arithmetic.Reg.addLeSr6 C₁),
    Arithmetic.Reg.lamBd 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s hn hC h2 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ k Q hQ hk diffExp
  have hl:0 < s.lam := by linarith
  have hJA:1 ≤ s.J := by linarith
  have hQ':(1:ℝ) ≤ Q := by exact_mod_cast hQ
  have one: ∀ v:Fin k, EvalGtNcard (s.tiA 2) fun p:sm12 C₀ s.J => ¬ ((p.1.1:ℕ):ℤ) ∣ (Q:ℤ)+(v:ℕ) := fun v => by
    refine EvalGtNcard.coeffBd (by omega) ?_
    have hvAux:((v:ℕ):ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Aux:(0:ℝ) ≤ (v:ℕ) := Nat.cast_nonneg _
    have h₁:Real.log |(((Q:ℤ)+(v:ℕ):ℤ):ℝ)| ≤ Real.log Q+(v:ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q+(v:ℕ)) ≤ Real.log (Q*((v:ℕ)+1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q+Real.log ((v:ℕ)+1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < (v:ℕ)+1 by linarith)]
    have h₂:s.J^2 ≤ s.tiA 2*s.J^9 := by
      rw [Sc.tiA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J^2*s.lam^2 ≤ s.J^2*s.J := by gcongr; linarith
        _ = s.J^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJA (by norm_num)
    have h₃:0 ≤ s.tiA 2 := by unfold Sc.tiA; positivity
    calc _ ≤ (2*C₁+2)*s.J := by linarith
      _ ≤ s.J*s.J := by gcongr
      _ ≤ s.tiA 2*s.J^9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcard.mulGt4 one).mono ?_ fun _ h => h
  calc k*s.tiA 2 ≤ s.lam*s.lam⁻¹^2 := by unfold Sc.tiA; gcongr
    _ = s.tiA 1 := by unfold Sc.tiA; field_simp
include hA
end
end
end
end

/- P.M13863 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- 线性组合得l^a+l^b≤l^(a+b+1) -/
theorem powBd35 {l:ℝ} (hl:2 ≤ l) (a b:ℕ):l^a+l^b ≤ l^(a+b+1) := by
  have h₁:l^a ≤ l^(a+b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₂:l^b ≤ l^(a+b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₃:0 ≤ l^(a+b) := by positivity
  rw [pow_succ]
  nlinarith
/-- 化简得∑v,f v≤k*c -/
theorem sumLeMul5 {k:ℕ} {f:Fin k → ℝ} {c:ℝ} (h: ∀ v, f v ≤ c): ∑ v, f v ≤ k*c := by
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun v _ => h v
/-- 用y.mom1控制距离 -/
theorem distBd79 (P:Nat.Primes) (y:A.M.F) (a:(A.res P).M.F) :
    dist (A.reduceFil P y.negShift) a ≤ |y.mom1| + dist (A.reduceFil P y) a :=
  (dist_triangle _ _ _).trans (add_le_add_left ((distBd3 P _ _).trans_eq (dist7 (L := A.M.Sub Unit) A.mass y)) _)
/-- 由sumR推得isRatOff -/
theorem isRatOff (hA:NumMap d C) {k R Q:ℕ} {z:Fin k → A.M.F} (hf hz) (hQ:1 ≤ Q) (hm: ∀ v, |(z v).mom1| ≤ 2) :
    let h := (dExtIff z R hf hz).rHBd (atTopElim (Q, 1))
    |h.mom1| ≤ 2*k ∧ IsRat d h.negShift (k*R+2*k) (d.D h) := by
  intro h
  have off := dCast (dExtIff z R hf hz) (fun _ => rfl) hQ
  have e:(dExtIff z R hf hz).saturatedFil.fiber (atTopElim (Q, 1)) = h := BinFm.Data.stepVarEq _ off
  have mean: |h.mom1| ≤ 2*k := by
    rw [← e, BinFm.Data.sum3 _ off.1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sumLeMul5 hm).trans_eq (mul_comm _ _))
  have dEqAdd:(dExtIff z R hf hz).sumR = k*R := by simp [BinFm.Data.sumR, dExtIff, dAux]
  have range:StepH h (k*R) := by
    have := (suppMonomialIff.2 ((dExtIff z R hf hz).oneInfty off.1)).2
    rwa [e, dEqAdd, Nat.cast_mul] at this
  exact ⟨mean, (IsRat.isMaxIffAlgMap hA (AGG.imSubset _ hf _) range).mono (by linarith) le_rfl⟩
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
end APF.ResGeo.TranscendentalEval
end
end

/- P.M59837 -/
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
variable {A:AGG} (d:ArakDeg A) (n C₀:ℕ)
variable {n C₀}
variable (n C₀)
variable {n C₀}
/-- 要求存在y满足各项条件 -/
def Arithmetic.Reg.IsRatVal {s:Sc} (𝒮:Arithmetic.Reg.FamA A n C₀ s) (x: ∀ p:sm12 C₀ s.J, (MSS → ZMod ((p.1:ℕ)^n)) → (𝒮 p).W.M.F)
    (z ε D:ℝ):Prop :=
  ∀ L, MesUnif s.J z L → ∃ y, IsRat d y ((Arithmetic.Reg.sumEv s)+1) D ∧ Arithmetic.Reg.RedFun 𝒮 ε ε y x L
/-- 用积定义val5 -/
def Arithmetic.Reg.val5 (s:Sc):ℝ := (1+3 / √(Arithmetic.Reg.sumEv s))*lo (Arithmetic.Reg.srMem s) s.lam*winMass (Arithmetic.Reg.srMem s)
variable (n C₀)
/-- 要求最终满足积条件 -/
def Arithmetic.Reg.SubIffFam4 (C₁:ℝ) (j a c:ℕ):Prop := ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (𝒮:Arithmetic.Reg.FamA A n C₀ s) (z:ℝ), 10*s.logSubIff n C₀ ≤ z →
  z ≤ C₁*s.J → Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic.Reg.erA s) a) ((Arithmetic.Reg.val5 s)*j*z+s.lam^c)
end
end
end
end
