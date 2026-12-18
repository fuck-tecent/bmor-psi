import Conjectures.Goldbach.AlreadRationalRadical.WeightedWindowPairings
import Conjectures.Goldbach.AlreadRationalRadical.PrimeHeightErrors

/-! 用有限支撑向量的线性变换比较模素数坐标产生的子空间和滤过。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M17587 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
section Frames
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 由toFun和w构造matDep7 -/
def matDep7 {A:Type} [CommRing A] (y:ι → A):(mat2 dep → A) →+ (mat2 dep → A) where
  toFun := rkE dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [rkE]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [rkE, Pi.add_apply, smul_eq_mul]
      ring
    · rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点证matDep7为满射 -/
theorem surjDep {A:Type} [CommRing A] (y:ι → A) :
    Function.Surjective (matDep7 (dep := dep) y) := fun v =>
  ⟨rkE dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matDep7, rkE]⟩
end Frames
section Weights
variable {ι:Type} [DecidableEq ι] {dep:ι → ℕ} {n:ℕ}
omit [DecidableEq ι] in
/-- 推出InrD.matDep β<n -/
theorem nBd2 (hd: ∀ l, dep l ≤ n) (β:InrD dep):InrD.matDep β < n := lt_of_lt_of_le β.2 (hd _)
end Weights
end Arithmetic.G
end
end

/- P.M93734 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA APF.ResGeo.IndepIsDns
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ}
/-- 逐点，把isHomMap化为和 -/
private theorem add339 {m:ℕ} (E₁ E₂:MSS → ZMod m):isHomMap E₁ E₂ 1 = fun ω => E₁ ω+E₂ ω :=
  funext fun _ => by simp [isHomMap]
/-- 逐点得isHomMap E₁ E₂ 0=E₁ -/
private theorem arEq8 {m:ℕ} (E₁ E₂:MSS → ZMod m):isHomMap E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [isHomMap]
/-- 验证digitAt满足LocU -/
private theorem indepInProof_10P2228 {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    LocU (digitAt p 0 ∘ L) ∧ LocU (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (equivOfBijective hL (bijGtMod2 j))
/-- 化简得CtrEqv (pre c x) -/
private theorem preA3 {c:ℝ≥0} {x:PPF W j} (hx:CtrEqv x):CtrEqv (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := indepInProof_10P2228 hL
  · simp only [pre]
    rw [isoWithEq, smul_comm, locE g e.1, hx.eqv g _ L₁]
    rfl
  · exact (polyIffMat ind ((matH e.1).smul c) ((smMatCl _).1.smul c _ (smMat3 e.1)) (hx.eqv.evalEqU L₁)).2
      (hx.isCentered _ L₁)
omit [W.IsDense] in
/-- 构造CtrEqv所需见证 -/
private theorem zModGt29 (c:ℝ≥0):CtrEqv fun E:MSS → ZMod (p^j) => c • entF W E :=
  ⟨fun g E hE => by rw [smul_comm, locE g hE.1], fun _ hE => (matH hE.1).smul c⟩
omit [W.IsDense] in
/-- 将pre值化为c•entF W L -/
private theorem zMod98 (c:ℝ≥0) {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    pre c (fun E:MSS → ZMod (p^j) => c • entF W E) L = c • entF W L := by
  have split:entF W L = (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (entF W (down p j ∘ L))) :=
    (leBdEq (fun _ _ e => (bijGtMod2 j).1 e) (dependsGt (fun y => (digitAt p 0 y, down p j y)) L)).trans
      (entropyindep (indepInProof_10P2228 hL).2.2).1
  simp only [pre]
  rw [split, boxE]
/-- 改写得Le (pre c x) (pre c x') -/
private theorem pre2 (shift6:PrNeZero15) {c:ℝ≥0} {x x':PPF W j} (hx:CtrEqv x) (hF:Le x fun E => c • entF W E)
    (hx':CtrEqv x') (h:Le x x'):Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := shift6 hx hF hx' L L' hL 1
  have zero := shift6 hx hF hx' L L' hL 0
  rw [add339, add339, h _ _ (indHf hL (amMod j) (amMod j))] at one
  rw [arEq8, arEq8] at zero
  rw [one, zero]
/-- 改写得Le (pre c x) (pre c x') -/
theorem preHx (pre6:PrNeZero15):PrNeZero8 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨preA3 hx, fun L L' hL => ?_, fun x' hx' h => pre2 pre6 hx hF hx' h⟩
  have := pre2 pre6 hx hF (zModGt29 c) hF L L' hL
  rwa [zMod98 c (indepIff.1 hL).2.1] at this
end Arithmetic.E.DnsEstimates
end
end

/- P.M43316 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero37
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {j:ℕ}
omit [W.IsDense] in
/-- 由单调性验证StabFix -/
theorem smMat89 {y:PPF W (j+1)} {y':PPF W j} (hy:Eqv y) (hy':Eqv y')
    {E E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E E₂)) (v:Fin 3) :
    StabFix (pairV E E₂) (APF.RMA.box (y (isHomMap E E₂ ((toNNRealSubm v:ℤ)-6))) (y'.up (j+1) E₂)) :=
  smMatGt ((hy.evalEqU (indepIff.1 (shiftMod hE _)).1).mono (shiftMod2 (ExpDep.smInj _ _) (ExpDep.smInj2 _ _) _))
    (((hy'.comp (polyMod (Nat.le_succ j))).evalEqU (indepIff.1 hE).2.1).mono
      (ExpDep.smInj2 _ _))
/-- 逐点，将数乘写作eqv7值 -/
theorem eqv3 (hp:7 ≤ p) (θ:ℝ≥0) {y:PPF W (j+1)} {y':PPF W j} (hy:Eqv y) (hy':Eqv y')
    {E E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E E₂)) (g:MixRen) :
    g • eqv7 θ y y' E E₂ = eqv7 θ y y' (moveVar g E) (moveVar g E₂) := by
  unfold eqv7
  rw [smLocGt hp hE.1 (smMat89 hy hy' hE) θ g]
  congr 1
  funext v
  rw [isoWithEq, hy g _ (indepIff.1 (shiftMod hE _)).1, loc7,
    (hy'.comp (polyMod (Nat.le_succ j))) g _ (indepIff.1 hE).2.1]
end PrNeZero37
open PrNeZero37 in
/-- 选取y₄满足EqvEqvH -/
theorem hyZMod:PrNeZero37 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := isRatLeSqrt (ZMod (p^(j+1)) × ZMod (p^(j+1)))
    (Z := fun _:MSS => (0:ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁:MSS → ZMod (p^(j+1)) := fun ω => (A ω).1
  set A₂:MSS → ZMod (p^(j+1)) := fun ω => (A ω).2
  replace hA:LocU (pairV A₁ A₂) := hA
  have u₁ := (indepIff.1 hA).1
  obtain ⟨eqv, -⟩ := eqvEqY u₁ (smMat11 A₁ (eqv7 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁:moveVar g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂:moveVar g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, loc6 (smMat11 _ _), loc3, eqv3 hp θ hy hy' hA, g₂]
end Arithmetic.E.DnsEstimates
end
end

/- P.M50245 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero2
/-- 用和控制dist u v^2 -/
theorem oneLeCard {K:Type} [Field K] {W:GsGeo K} {u v:W.M.F} {d:ℝ}
    (h:radius v^2-d*radius v ≤ cPair v u):dist u v^2 ≤ radius u^2-radius v^2+2*d*radius v := by
  rw [cPair, dist_comm] at h
  linarith
end PrNeZero2
open PrNeZero2 in
/-- 用和控制幂 -/
theorem tEqSupp:PrNeZero2 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo hupAux hν E hE
  set a := radius (L.G j E)
  set b := radius (L'.G j E)
  have ha:a^2 = j*winMass η := (L.good j).powEqRk h hE
  have hb:b^2 = j*winMass η' := (L'.good j).powEqRk h' hE
  have ha0:0 ≤ a := dist_nonneg
  have hb0Aux:0 ≤ b := dist_nonneg
  have ha1Aux:a ≤ 1 := by nlinarith
  have hb1:b ≤ 1 := by nlinarith
  have hl:(0:ℝ) ≤ l := l.2
  have hn := polyIffBd hy (LevelLift.eqvSmulGt (L.good j).ctrEqv l) hupAux hE
  rw [val3] at hn
  have hp0:radius (polyIff (y E)) ≤ ν := hν E hE
  have hn0Aux:0 ≤ radius (y E) := dist_nonneg
  have hp1:0 ≤ radius (polyIff (y E)) := dist_nonneg
  have hip := powLeMat (LevelLift.eqvSmulGt (L'.good j).ctrEqv l) (((L'.good j).succHG h').smul l) hE.1
    (f := id) hE (hy.evalEqU hE) (iffIndepIff.1 hlo E hE)
  have hd:dist (y E) (l • L'.G j E)^2 ≤ radius (y E)^2-(l*b)^2+2*d*(l*b) := by
    simpa only [Function.id_comp, val3] using oneLeCard hip
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt (ZMod (p^j)) hE.1
  have hd0Aux:0 ≤ d := dist_nonneg.trans (hlo E' E (indepIff.2 ⟨hEImpl, hE, ind⟩))
  have hsq:radius (y E)^2 ≤ (l*a+ν+d)^2 := pow_le_pow_left₀ hn0Aux (by linarith) 2
  have k1A:0 ≤ l*(d+ν)*(1-a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have k2A:0 ≤ l*d*(1-b) := mul_nonneg (mul_nonneg hl hd0Aux) (by linarith)
  have k3:0 ≤ l*ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M42538 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero12
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Q:ℕ} {Δ:Type}
/-- 将数乘写作eqvIndep值 -/
theorem eqvIndepE {Z:MSS → Δ} {x:Δ → ZMod Q} {a:W.M.F} (l:ℝ≥0) (hZImpl:Loc Z) (ha:StabFix Z a)
    {V:MSS → ℤ} (hV:Loc V) {g:MixRen} (hg:moveVar g Z = Z) :
    g • eqvIndep Z x a l V = eqvIndep Z x a l (moveVar g V) := by
  have loc:Loc (mvPPoly2 (x ∘ Z) V) := (hZImpl.evalEqZero hV).rootConjecture fun ω ω' h => by
    simp only [pairV, mvPPoly2, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [eqvIndep, eqvIndep, loc3, isoWithEq, ha g hg, smul_comm, locE g loc]
  have move:moveVar g (mvPPoly2 (x ∘ Z) V) = mvPPoly2 (x ∘ moveVar g Z) (moveVar g V) := rfl
  rw [move, hg]
end PrNeZero12
open PrNeZero12 in
/-- 选取Y使EqvIndep Z x a l Y -/
theorem zModLoc:PrNeZero12 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := isRatLeSqrt (ZMod (p^j)) hs.loc
  have submoduleMatrixEvalIdentity:StabFix E₀ (eqvIndep Z x a l (lieLeNorm E₀)) :=
    (smMat11 (lieLeNorm E₀) _).mono fun ω ω' h => by simp only [lieLeNorm, h]
  obtain ⟨eqv, -⟩ := eqvEqY h₀ submoduleMatrixEvalIdentity
  refine ⟨locA3 E₀ (eqvIndep Z x a l (lieLeNorm E₀)), eqv, fun E hE hBddDeg2 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.evalEqZero i₀.2.1) (hBddDeg2.1.evalEqZero hBddDeg2.2.1)
    (ExpDep.extIffHE i₀ hBddDeg2 (ExpDep.bothA h₀ hE) fun _ => rfl)
  have inlA2:moveVar g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have dualNumberModel_2:moveVar g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← inlA2, loc6 submoduleMatrixEvalIdentity, eqvIndepE l hs.loc hs.fix (i₀.1.rootConjecture fun ω ω' h => by simp only [lieLeNorm, h]) dualNumberModel_2]
  rfl
end Arithmetic.E.DnsEstimates
end
end

/- P.M44186 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA CAT0
namespace PrNeZero25
variable {p:ℕ} [Fact p.Prime] [NeZero p] {sm29:ResGG p} {n:ℕ} {lam η:ℝ}
/-- 验证条件集满足ClNonemp -/
theorem distBd168 (S:DenseD sm29 n lam η) (r:sm29.M.F) {e:ℝ} {y:S.W.M.F}
    (hy:dist r (S.evalEqZero2 y) ≤ e):ClNonemp {v:S.W.M.F | dist r (S.evalEqZero2 v) ≤ e} := by
  have iso:Isometry S.evalEqZero2 := FMS.isoCone S.φ S.logAbs
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [lipschitzEqEq iso a b ht]
  have cn := distle (S.evalEqZero2 a) (S.evalEqZero2 b) r ht
  have e0:0 ≤ e := dist_nonneg.trans ha
  have sq:dist r (geodesicPt (S.evalEqZero2 a) (S.evalEqZero2 b) t)^2 ≤ e^2 := by
    have mulBd := pow_le_pow_left₀ dist_nonneg ha 2
    have constantCoeffEqAdd := pow_le_pow_left₀ dist_nonneg hb 2
    have cross:0 ≤ t*(1-t)*dist (S.evalEqZero2 a) (S.evalEqZero2 b)^2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq
end PrNeZero25
/-- 用e控制距离 -/
theorem smLam:PrNeZero25 := by
  intro p _ _ sm29 n lam η e Γ Δ S Z T y r hZImpl hT hy h
  obtain ⟨I, hI⟩ := hZImpl
  obtain ⟨J, hJA⟩ := hT
  have one:dist r (S.evalEqZero2 y) ≤ e := by simpa using h 1 rfl
  exact DependsA.aMem9 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.renamingZ hJA).mono Finset.subset_union_right)
    (PrNeZero25.distBd168 S r one) fun g _ hg _ _ => h g hg
end Arithmetic.E.DnsEstimates
end
end

/- P.M02440 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo RMA
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
/-- 验证digitAt满足LocU -/
private theorem indepInProof_10P2233 {j:ℕ} {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    LocU (digitAt p 0 ∘ L) ∧ LocU (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (IndepIsDns.equivOfBijective hL (bijGtMod2 j))
/-- 把entF W L化为APF.RMA.box -/
private theorem indepEq {j:ℕ} {L:MSS → ZMod (p^(j+1))} (hL:LocU L) :
    entF W L = (APF.RMA.box (entF W (digitAt p 0 ∘ L)) (entF W (down p j ∘ L))) := by
  rw [← (entropyindep (indepInProof_10P2233 hL).2.2).1]
  exact leBdEq (fun _ _ e => (bijGtMod2 j).1 e) fun _ _ e => by simp only [pairV, Function.comp, e]
/-- 改写得logLeRk3 L j j E=entF W E -/
private theorem smZMod93 {D:DigMod W} {η l:ℝ} (L:GoodTower D η l) :
    ∀ j (E:MSS → ZMod (p^j)), LocU E → logLeRk3 L j j E = entF W E
  | 0, E, _ => by
    have:Subsingleton (ZMod (p^0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show logLeRk3 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((leBdEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valEqZero20 ())).symm
  | j+1, E, hE => by
    rw [indepEq hE, ← smZMod93 L j _ (indepInProof_10P2233 hE).2.1]
    rfl
/-- 推出logLeRk3 L j j E=entF W E -/
theorem smZMod54:PrNeZero20 := by
  intro p _ _ W _ j l η D L E hE
  exact smZMod93 L j E hE
end Arithmetic.E.DnsEstimates
end
end

/- P.M71466 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 由单调性证hZImpl与box换序 -/
theorem hcInj:PrNeZero33 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc':Function.Injective fun i => ((c i:ℤ):AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hEImpl:LocU (lowDigits p j ∘ E) := hE.comp (polyMod hj)
  have hi':Indep (lowDigits p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (lowDigits p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hEImpl.rangeE hi'
  have hG := L.good j
  have eqvRefl:CtrEqv (offFil D η l j) := spanRange5 fun _ => (IsBddWt.const 1).midFldGt (indicatorBase2 (p := p) η l).1
  obtain ⟨topA, top2, on, -⟩ := evalE5 ⟨hG.ctrEqv.isCentered _ hEImpl, (hG.ctrEqv.eqv.evalEqU hEImpl).on hB.ge⟩
    ⟨eqvRefl.isCentered _ hEImpl, (eqvRefl.eqv.evalEqU hEImpl).on hB.ge⟩ ((hG.injNotRange h hEImpl).1.trans hB.top.symm)
  have keep := mul245 p hc' topA (fun v => (mat58 topA ⟨hG.ctrEqv.isCentered _ hEImpl, (hG.ctrEqv.eqv.evalEqU hEImpl).on hB.ge⟩
    ⟨top2, on⟩ ((hy v).exMvPEval hZ')).1) α s
  simp only [PPF.up, boxMidEqL (α • _), boxMidEqL (((k:ℝ≥0)*α) • _)]
  exact keep
end Arithmetic.E.DnsEstimates
end
end

/- P.M11478 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero49
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {D:DigMod W} {η l:ℝ}
omit [W.IsDense] in
/-- 分情形得Le (L.G j) (entF W) -/
theorem succHG (L:GoodTower D η l) (j:ℕ):Le (L.G j) (entF W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le
/-- 验证数乘满足CtrEqv -/
theorem liftLeCard (h:ResGeo.WinOK p η l) (L:GoodTower D η l) (j:ℕ) {ρ:ℝ≥0} (hρ:1 ≤ ρ) :
    CtrEqv (shiftProj W l.toNNReal fun E => ρ • L.q j E) ∧
      Le (shiftProj W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j+1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.liftGt h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := PrP3.measSetGtToNNReal h hG hG' (x := L.G (j+1)) (Or.inr rfl)
  refine ⟨hm.ctrEqv, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ:μ ∈ window η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have:windowTent η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.memLowLe μ).2.1 e))
    simp [this]
omit [NeZero p] [W.IsDense] in
/-- 逐点，把lab化为APF.RMA.box -/
private theorem lab2 {j:ℕ} (x y:PPF W (j+1)) (A₁ A₂:MSS → ZMod (p^(j+1))) {s:ℕ} (hs:s < p) :
    lab x y A₁ A₂ (SrcSrc.exMvIdeal p s) = (APF.RMA.box (x (isHomMap A₁ A₂ s)) (y A₂)) := by
  have e:((s:ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [lab, SrcSrc.exMvIdeal, Int.cast_natCast]
  have hl:isHomMap A₁ A₂ (s:ℤ) = fun ω => A₁ ω+(s:ZMod (p^(j+1)))*A₂ ω := funext fun ω => by simp [isHomMap]
  simp only [oneMod, oneMod2, e, hl]
omit [Fact p.Prime] [NeZero p] [W.IsDense] in
/-- 转换数域得(j+1)*Real.log p≤t^2 -/
private theorem logBd7 {j n:ℕ} (hp:1 ≤ p) (hj:j < n) {t:ℝ} (hn:n*Real.log p ≤ t^2) :
    (j+1)*Real.log p ≤ t^2 := by
  have:((j:ℝ)+1) ≤ n := by exact_mod_cast hj
  have lp:0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith
/-- 由APF.RMA.box构造oneInf -/
def oneInf (L:GoodTower D η l) (j:ℕ) (A₁ A₂:MSS → ZMod (p^(j+1))) (v:Fin 3):W.M.F :=
  (APF.RMA.box (l.toNNReal • lowExt (L.G j) (isHomMap A₁ A₂ (toNNRealSubm v))) (l.toNNReal • (L.G j).up (j+1) A₂))
/-- 以乘20的积约束幂 -/
theorem split (h:ResGeo.WinOK p η l) (L:GoodTower D η l) {j n:ℕ} (hp:7 ≤ p) (hj:j < n) {t:ℝ}
    (hn:n*Real.log p ≤ t^2) (ht:0 ≤ t) (hθ:(toNNRealSubm3 η l:ℝ) ≤ 2*l) {Δ:Type} (A₁ A₂:MSS → ZMod (p^(j+1)))
    (Z:MSS → Δ) (c:Fin 3 → W.M.F) (hE:LocU (pairV A₁ A₂)) (hi:Indep (pairV A₁ A₂) Z) (hc: ∀ v, StabFix Z (c v)) :
    dist (isDnsSm (toNNRealSubm3 η l) fun v => (APF.RMA.box (oneInf L j A₁ A₂ v) (c v)))
      (APF.RMA.box (APF.RMA.box (L.q j (isHomMap A₁ A₂ 6)) (hiN η l • (L.G j).up (j+1) A₂)) (isDnsSm (toNNRealSubm3 η l) c))^2 ≤
        20*l*t*radius (polyIff (isDnsSm (toNNRealSubm3 η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl:0 ≤ l := by linarith [h.two_le_l]
  obtain ⟨S, hS, hA, hx⟩ := PrP3.measSetGtToNNReal h hG hG' (x := lowExt (L.G j)) (Or.inl rfl)
  obtain ⟨top2, hTop52⟩ := PrP3.matEqLab h hG hq hS hA hx hE
  set x := oneInf L j A₁ A₂ with hxdef
  set X := lab (fun E => l.toNNReal • lowExt (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j+1) E) A₁ A₂
  have lt: ∀ v:Fin 3, toNNRealSubm v < p := fun v => by fin_cases v <;> simp [toNNRealSubm] <;> omega
  have hHGAux: ∀ v:Fin 3, X (SrcSrc.exMvIdeal p (toNNRealSubm v)) = x v := fun v => by
    exact lab2 (fun E => l.toNNReal • lowExt (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j+1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v:Fin 3 => SrcSrc.exMvIdeal p (toNNRealSubm v)) c fun _ => 0
  have ext: ∀ v, c' (SrcSrc.exMvIdeal p (toNNRealSubm v)) = c v :=
    (SrcSrc.injGtOnePt (SrcSrc.injGtMod3 hp)).extend_apply c _
  have powEqDet:SrcSrc.exMvIdeal p 6 = ((6:ZMod p):OnePoint (ZMod p)) := by simp [SrcSrc.exMvIdeal]
  have hx₁:hZImpl p (fun v => (toNNRealSubm v:ℤ)) x 6 = fibZMod p (oneMod5 p) X (6:ZMod p) := by
    rw [SrcSrc.univ3 hHGAux, SrcSrc.rangeBdE, powEqDet]
  have hc₁:hZImpl p (fun v => (toNNRealSubm v:ℤ)) c 6 = fibZMod p (oneMod5 p) c' (6:ZMod p) := by
    rw [SrcSrc.univ3 ext, SrcSrc.rangeBdE, powEqDet]
  have hy: ∀ v ∈ oneMod5 p, StabFix Z (c' v) := fun v hvAux => by
    rw [← SrcSrc.rangeBdE] at hvAux
    obtain ⟨i, rfl⟩: ∃ i, SrcSrc.exMvIdeal p (toNNRealSubm i) = v := by simpa [SrcSrc.rangeBd] using hvAux
    exact (ext i).symm ▸ hc i
  have box := hx.labE h hG hE (oneMod5 p) hi c' hy (6:ZMod p)
  have hsum:hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => (APF.RMA.box (x v) (c v))) 6 =
      (APF.RMA.box (hZImpl p (fun v => (toNNRealSubm v:ℤ)) x 6) (hZImpl p (fun v => (toNNRealSubm v:ℤ)) c 6)) := by
    rw [hx₁, hc₁, ← box, SrcSrc.univ3 (w := fun s => (APF.RMA.box (X s) (c' s))) (fun v => by simp only [hHGAux, ext]),
      SrcSrc.rangeBdE, powEqDet]
  set u₁ := hZImpl p (fun v => (toNNRealSubm v:ℤ)) x 6
  set lamSm := hZImpl p (fun v => (toNNRealSubm v:ℤ)) c 6
  have hIndepIff4 := (indepIff.1 hE).2.1
  have sg16:StabFix A₂ ((L.G j).up (j+1) A₂) := (O.lift2 h hG).ctrEqv.eqv.evalEqU hIndepIff4
  have fx: ∀ v, StabFix (pairV A₁ A₂) (x v) := fun v => ShareSmul.smMatGt
    (ShareSmul.smMat7 (((O.lift5 h hG).ctrEqv.eqv.evalEqU (indepIff.1 (shiftMod hE _)).1).mono
      (shiftMod2 (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (ShareSmul.smMat7 (sg16.mono fun _ _ e => congrArg Prod.snd e) _)
  have hAdd51:evRange W (toNNRealSubm3 η l) u₁ = (APF.RMA.box (L.q j (isHomMap A₁ A₂ 6)) (hiN η l • (L.G j).up (j+1) A₂)) := by
    rw [hx₁]
    refine hTop52.trans ?_
    have e := lab2 (L.q j) (fun E => hiEndNNReal η l • (L.G j).up (j+1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← powEqDet]
    exact e
  obtain ⟨affA, -, iL⟩ := indepIff.1 (shiftMod hE 6)
  have hTop20:IsPolar u₁ := by rw [hx₁]; exact top2
  have hMatEq3:IsPolar (evRange W (toNNRealSubm3 η l) u₁) := by
    rw [hAdd51]
    exact (polyIffMat iL (hq.ctrEqv.isCentered _ affA) (hq.ctrEqv.eqv.evalEqU affA) (ShareSmul.smMat7 sg16 _)).2
      (((O.lift2 h hG).ctrEqv.isCentered _ hIndepIff4).smul _)
  have key := distLeSm hE hi (injCl (injGtCl hp) fx 6) (injCl (injGtCl hp) hc 6) (toNNRealSubm3 η l) hTop20 hMatEq3
  rw [hAdd51] at key
  have diffExp := logBd7 (by omega) hj hn
  have hLamEqSm: ∀ {y:PPF W (j+1)}, CtrEqv y → Le y (entF W) → ∀ E, LocU E → radius (y E) ≤ t := fun hy hle E hEImpl =>
    (logBd37 hy hle hEImpl).trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt diffExp).trans (Real.sqrt_sq ht).le)
  have casesZero: ∀ v, radius (x v) ≤ 2*l*t := fun v => by
    refine (ShareSmul.spanLeCard _ _).trans ?_
    rw [val3, val3, Real.coe_toNNReal _ hl]
    have a := hLamEqSm (O.lift5 h hG).ctrEqv (by simpa using (O.lift5 h hG).le) _ (indepIff.1 (shiftMod hE (toNNRealSubm v))).1
    have b := hLamEqSm (O.lift2 h hG).ctrEqv (by simpa using (O.lift2 h hG).le) _ hIndepIff4
    nlinarith
  have hu₁:radius u₁ ≤ 6*l*t := (sumBd9 p (injGtCl hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [casesZero 0, casesZero 1, casesZero 2])
  have hH: √(H (pairV A₁ A₂)) ≤ 3/2*t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hEmbEqLeHouse2:(toNNRealSubm3 η l:ℝ) * √(H (pairV A₁ A₂)) ≤ 2*l*(3/2*t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (evRange W (toNNRealSubm3 η l) (hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => (APF.RMA.box (x v) (c v))) 6)) _^2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (valNN _))
  nlinarith [mul_nonneg hl ht]
end PrNeZero49
/-- 验证数乘满足NumHt -/
theorem toNNRealToNNRealCoe:PrNeZero49 := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl:((l:ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, hHG2⟩ := PrNeZero49.liftLeCard h L j hρ
  rw [hl] at nm hHG2
  refine ⟨⟨⟨(O.lift5 h hG).ctrEqv, hG.ctrEqv, hq.ctrEqv⟩, ⟨by simpa using (O.lift5 h hG).le, PrNeZero49.succHG L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, hHG2⟩
  have e := PrNeZero49.split h L hN.idealLeOne hj hN.existsNeZeroInjective.1 (by linarith [hN.existsNeZeroInjective.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [PrNeZero49.oneInf, hl] using e
end Arithmetic.E.DnsEstimates
end
end

/- P.M16024 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul APF.ResGeo.SrcSrc APF.ResGeo.PrP3 RMA
/-- 验证差满足hZImpl -/
theorem hGStep:PrNeZero34 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj':j+1 ≤ n := hj
  have hAddEqLeSucc_2:((L.G j).up (j+1)).up n = (L.G j).up n := add22 j.le_succ hj' _
  have shift:OnePt (PPF.mul (toNNRealSubm2 η l) ((L.G (j+1)).up n)) (PPF.mul (toNNRealSubm2 η l) ((L.G j).up n)) := by
    refine OnePt.smul (fun L₁ L₂ hL => ?_) _
    rw [← hAddEqLeSucc_2]
    exact add77 hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label: ∀ t:ℤ, lab (PPF.mul (toNNRealSubm2 η l) ((L.G (j+1)).up n)) (PPF.mul (toNNRealSubm2 η l) ((L.G j).up n)) E₁ E₂
      (exMvIdeal p t) = x t := fun t => (shift.lab2 hE t).trans (hx t).symm
  have subMemL:lab (PPF.mul (toNNRealSubm2 η l) ((L.G (j+1)).up n)) (PPF.mul (toNNRealSubm2 η l) ((L.G j).up n)) E₁ E₂ =
      lab (PPF.mul (toNNRealSubm2 η l) (L.G (j+1))) (PPF.mul (toNNRealSubm2 η l) ((L.G j).up (j+1)))
        (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂) := by
    rw [← lab4 hj', ← hAddEqLeSucc_2]
  have u := polyE8 hj' hj' hE
  have low:DetBy (pairV (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂)) (pairV E₁ E₂) := fun _ _ e =>
    congrArg (fun a:ZMod (p^n) × ZMod (p^n) => (lowDigits p (j+1) a.1, lowDigits p (j+1) a.2)) e
  have ext := (injGtOnePt hc).extend_apply y fun _ => 0
  have hq := hG'.smul (toNNRealSubm2 η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [univ3 (w := fun v => (APF.RMA.box _ _)) fun v => congrArg₂ APF.RMA.box (label (c v)) (ext v),
      univ3 fun v => label (c v), univ3 ext, subMemL]
    refine hq.labE h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hvAux => ?_) _
    obtain ⟨i, rfl⟩: ∃ i, exMvIdeal p (c i) = v := by simpa [rangeBd] using hvAux
    exact (ext i).symm ▸ hy i
  · have hk':2*Real.exp (winMass η) ≤ ((rangeBd p c).card:ℝ)*((1:ℝ≥0):ℝ) := by
      have e := h.expBd2.2.2
      have e4 := h.eta_lt
      have k3:(3:ℝ) ≤ k := by exact_mod_cast hk
      rw [onePtE hc, NNReal.coe_one, mul_one]
      linarith
    have normLeFn := (hG'.toNNRealLabGe h hG u (rangeBd p c) le_rfl hk' (exMvIdeal p s)).2.1
    have statement_eq_proof_type:(fun v => (lo η l).toNNReal • lab (fun E => (APF.RMA.box ((1-1:ℝ≥0) • (L.G j).up (j+1) E) ((1:ℝ≥0) • L.G (j+1) E))) ((L.G j).up (j+1)) (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂) v) =
        lab (PPF.mul (toNNRealSubm2 η l) (L.G (j+1))) (PPF.mul (toNNRealSubm2 η l) ((L.G j).up (j+1)))
          (lowDigits p (j+1) ∘ E₁) (lowDigits p (j+1) ∘ E₂) := funext fun v => by
      simp only [lab, tsub_self, RMA.valEqZero3, xIdL, one_smul, boxE, toNNRealSubm2]
    rw [univ3 fun v => label (c v), ← label s, subMemL, ← statement_eq_proof_type]
    rw [onePtE hc] at normLeFn
    exact normLeFn
end Arithmetic.E.DnsEstimates
end
end

/- P.M29131 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero31
/-- 以乘ρ的积约束l -/
theorem lLeMul {η η' l ρ μ:ℝ} (hl:0 ≤ l) (hρ:1 ≤ ρ) (hη:η = η'+2/ρ) (hμ:μ ∈ window η' l) :
    l ≤ ρ*(windowTent η l μ:ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀:0 < ρ := by linarith
  have key:l/ρ ≤ min (hiEnd η l-μ) (2*μ-2*lo η l) := by
    simp only [lo, hiEnd] at h₁ h₂ ⊢
    subst hη
    have e₁:l*(1+(η'+2/ρ)/2) = l*(1+η'/2)+l/ρ := by ring
    have e₂:l*(1-(η'+2/ρ)/4) = l*(1-η'/4)-l/ρ/2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [windowTent, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ*(l/ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense]
/-- 转换数域得radius (x E)≤t -/
theorem filterLeB {m n:ℕ} {x:PPF W m} (hx:CtrEqv x) (hle:Le x (entF W)) {E:MSS → ZMod (p^m)} (hE:LocU E)
    (hm:m ≤ n) {t:ℝ} (ht:0 ≤ t) (hn:n*Real.log p ≤ t^2):radius (x E) ≤ t := by
  refine (logBd37 hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_lt.le:(1:ℝ) ≤ p)
  have:(m:ℝ)*Real.log p ≤ t^2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)
end PrNeZero31
open PrNeZero31
/-- 逐点合并和与数乘的条件 -/
theorem hGStep2:PrNeZero31 := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη existsCongr hρ he hj
  have hp := hN.idealLeOne
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀:O.Lift (l:ℝ).toNNReal ((window η' l).indicator fun _ => (l:ℝ).toNNReal)
      fun E => (l:ℝ).toNNReal • L.G (j+1) E := by
    have := hG'.smul (l:ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ:μ ∈ window η' l <;> simp [winInd, hμ]
  obtain ⟨q, hq, hCutEqMin⟩ := liftEqLab3 (S := window η' l) O existsCongr hG hη (by exact measurableSet_Ioo) hx₀
  have hx:O.Lift l ((window η' l).indicator fun _ => l) fun E => l • L.G (j+1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at hCutEqMin
  have hLamBd4:(1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht:0 ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  have mono:Le (fun E => l • L.G (j+1) E) fun E => ρ • q E := by
    refine hx.mono existsCongr hG (hq.smul ρ) ?_ fun μ _ => ?_
    · have e0 := hη.eta_pos
      have hi₀:0 ≤ hiEnd η l := by rw [hiEnd]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hiEndNNReal, Real.coe_toNNReal _ hi₀]
      have a:(l:ℝ) ≤ hiEnd η l := by rw [hiEnd]; nlinarith [l.2]
      nlinarith
    · by_cases hμ:μ ∈ window η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact lLeMul l.2 hLamBd4 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.matGtBase existsCongr j.le_succ
  have hl := O.liftGtAdd existsCongr hG l
  have hy := O.liftGtAdd existsCongr hG (hiN η l)
  refine ⟨q, ⟨⟨hG'.ctrEqv, hG.ctrEqv, hq.ctrEqv⟩, ⟨by simpa using hG'.le, hG.succHG existsCongr, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, hIndepIff3, -⟩ := indepIff.1 hA
  have shift:SrcSrc.OnePt (fun E => l • L.G (j+1) E) (fun E => l • (L.G j).up (j+1) E) :=
    fun _ _ hL => hx.shift existsCongr hG le_rfl hL
  have hAdd115:SrcSrc.OnePt q (fun E => hiN η l • (L.G j).up (j+1) E) :=
    fun _ _ hL => hq.shift existsCongr hG le_rfl hL
  have label: ∀ v, lab (fun E => l • L.G (j+1) E) (fun E => l • (L.G j).up (j+1) E) A₁ A₂
      (SrcSrc.exMvIdeal p (toNNRealSubm v)) = (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂)) :=
    fun v => shift.lab2 hA _
  have powEqDet:SrcSrc.exMvIdeal p 6 = ((6:ZMod p):OnePoint (ZMod p)) := by simp [SrcSrc.exMvIdeal]
  have hu := SrcSrc.univ3 label 6
  have ext := (SrcSrc.injGtOnePt (SrcSrc.injGtMod3 hp)).extend_apply c fun _ => 0
  have add:hZImpl p (fun v => (toNNRealSubm v:ℤ))
      (fun v => (APF.RMA.box (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂)) (c v))) 6 =
      (APF.RMA.box (hZImpl p (fun v => (toNNRealSubm v:ℤ)) (fun v => (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂))) 6) (hZImpl p (fun v => (toNNRealSubm v:ℤ)) c 6)) := by
    rw [SrcSrc.univ3 (w := fun v => (APF.RMA.box _ _)) fun v => congrArg₂ APF.RMA.box (label v) (ext v), SrcSrc.univ3 ext]
    refine (hx.labE existsCongr hG hA _ hi _ (fun v hvAux => ?_) _).trans (congrArg (fun t => APF.RMA.box t _) hu.symm)
    obtain ⟨i, rfl⟩: ∃ i, SrcSrc.exMvIdeal p (toNNRealSubm i) = v := by simpa [SrcSrc.rangeBd] using hvAux
    exact (ext i).symm ▸ hc i
  set U := hZImpl p (fun v => (toNNRealSubm v:ℤ))
    (fun v => (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂))) 6
  have hAdd145:evRange W (toNNRealSubm3 η l) U = (APF.RMA.box (q (isHomMap A₁ A₂ 6)) (hiN η l • (L.G j).up (j+1) A₂)) := by
    have h6Aux:evRange W (toNNRealSubm3 η l) (fibZMod p (oneMod5 p) (lab (fun E => l • L.G (j+1) E)
        (fun E => l • (L.G j).up (j+1) E) A₁ A₂) ((6:ZMod p):OnePoint (ZMod p))) =
        lab q (fun E => hiN η l • (L.G j).up (j+1) E) A₁ A₂ ((6:ZMod p):OnePoint (ZMod p)) := hCutEqMin A₁ A₂ hA
    rw [← powEqDet, ← SrcSrc.rangeBdE, ← hu, hAdd115.lab2 hA] at h6Aux
    exact h6Aux
  obtain ⟨affA, -, iL⟩ := indepIff.1 (shiftMod hA 6)
  have instValSubrMax:IsPolar (evRange W (toNNRealSubm3 η l) U) := hAdd145 ▸
    (polyIffMat iL (hq.ctrEqv.isCentered _ affA) (hq.ctrEqv.eqv.evalEqU affA) (hy.ctrEqv.eqv.evalEqU hIndepIff3)).2 (hy.ctrEqv.isCentered _ hIndepIff3)
  have instIsUltrametricDistMat:IsPolar U := by
    have := (hx.spanGeMat existsCongr hG hA (oneMod5 p) (LevelLift.card4 existsCongr).ge (LevelLift.zNotMem existsCongr)).2 0
    rw [hu, SrcSrc.rangeBdE, powEqDet]
    simpa using this
  have xMembership_2: ∀ v:Fin 3, StabFix (pairV A₁ A₂) (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂)) :=
    fun v => smMatGt ((hx.ctrEqv.eqv.evalEqU (indepIff.1 (shiftMod hA _)).1).mono
      (shiftMod2 (ENNIsDns.smInj _ _) (ENNIsDns.smInj2 _ _) _))
      ((hl.ctrEqv.eqv.evalEqU hIndepIff3).mono (ENNIsDns.smInj2 _ _))
  have box := distLeSm hA hi (injCl (injGtCl hp) xMembership_2 6) (injCl (injGtCl hp) hc 6) (toNNRealSubm3 η l) instIsUltrametricDistMat instValSubrMax
  dsimp only [isDnsSm]
  rw [add, ← hAdd145]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (valNN _))
  have lt: ∀ v:Fin 3, radius (APF.RMA.box (l • L.G (j+1) (isHomMap A₁ A₂ (toNNRealSubm v))) (l • (L.G j).up (j+1) A₂)) ≤ 2*l*t := by
    intro v
    have a := filterLeB hG'.ctrEqv (by simpa using hG'.le) (indepIff.1 (shiftMod hA (toNNRealSubm v))).1 hj ht hN.existsNeZeroInjective.1
    have b := filterLeB up.1 up.2.2.1 hIndepIff3 hj ht hN.existsNeZeroInjective.1
    refine (spanLeCard _ _).trans ?_
    rw [val3, val3]
    nlinarith [l.2]
  have hMulEqBy_9:radius U ≤ 6*l*t := by
    refine (sumBd9 p (injGtCl hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out:p.Prime).one_lt.le:(1:ℝ) ≤ p)
  have hH: √(H (pairV A₁ A₂)) ≤ 3/2*t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj':((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
    have:((j+1:ℕ):ℝ)*Real.log p ≤ t^2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.existsNeZeroInjective.1
    refine (Real.sqrt_le_sqrt (by nlinarith:_ ≤ (3/2*t)^2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ:(toNNRealSubm3 η l:ℝ) ≤ 2*l := by exact_mod_cast hN.le.1
  have hMulLeMul6 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
end Arithmetic.E.DnsEstimates
end
end

/- P.M14186 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} [W.IsDense] {η l:ℝ}
/-- 由oneMod8构造onePtSF7 -/
def onePtSF7 {n:ℕ} (x y:PPF W n) (X Y:MSS → ZMod (p^n)):OnePoint (PFC p) → W.M.F :=
  oneMod8 (x X) (APF.RMA.box (x (fun ω => X ω+Y ω)) (y Y)) (x Y)
/-- 由oneMod8构造onePtSF6 -/
def onePtSF6 {n:ℕ} (x y:PPF W n) (X Y:MSS → ZMod (p^n)):OnePoint (PFC p) → W.M.F :=
  oneMod8 (APF.RMA.box (x X) (y Y)) (x fun ω => X ω+Y ω) (x Y)
/-- 由APF.RMA.box构造zMod38 -/
def zMod38 {n:ℕ} (x y:PPF W n) (X Y:MSS → ZMod (p^n)) (s:ZMod p):W.M.F :=
  (APF.RMA.box (APF.RMA.box (x X) (x Y)) (APF.RMA.box (x (fun ω => X ω+(s.val:ZMod (p^n))*Y ω)) (y Y)))
omit [W.IsDense] in
/-- 分类，将数乘写作oneMod8值 -/
private theorem unfoldEq9 (σ:MixRen) (a b c:W.M.F) (v:OnePoint (PFC p)) :
    σ • oneMod8 a b c v = oneMod8 (σ • a) (σ • b) (σ • c) v := by
  unfold oneMod8
  split_ifs <;> rfl
/-- 由smul推得toNNRealZMod -/
theorem toNNRealZMod (h:ResGeo.WinOK p η l) (L:GoodTower D η l) (j:ℕ) {X Y:MSS → ZMod (p^(j+1))}
    (hE:LocU (pairV X Y)) :
    let x := PPF.mul (lo η l).toNNReal (L.G (j+1))
    let y := PPF.mul (lo η l).toNNReal ((L.G j).up (j+1))
    sm34 p (oneMod3 p) (onePtSF7 x y X Y) = sm34 p (oneMod3 p) (onePtSF6 x y X Y) ∧
      ∀ s:ZMod p, dist (frobLim p (oneMod3 p) (onePtSF7 x y X Y) (ptEmb p s)) (zMod38 x y X Y s)^2 ≤
        2*(η*l)^2*winMass η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx:O.Lift (lo η l).toNNReal ((lo η l).toNNReal • winInd η l) x := by
    simpa using hG'.smul (lo η l).toNNReal
  have ex := hx.ctrEqv.eqv
  have eyA:Eqv y := (O.liftGtAdd h hG _).ctrEqv.eqv
  obtain ⟨σ, eXA, mvP12⟩ := OneIco.algNumsEqConj hE
  have sum: ∀ c:ZMod (p^(j+1)), σ • x (fun ω => X ω+c*Y ω) =
      x fun ω => InftyIsDns.eXA p j ω+c*InftyIsDns.mvP12 p j ω := fun c => by
    rw [ex σ _ (hE.addGt (c * ·)).computableGt, InftyIsDns.eXA, InftyIsDns.mvP12, ← eXA, ← mvP12]
    rfl
  have cells27 := sum 1
  simp only [one_mul] at cells27
  refine ⟨InftyIsDns.smId37 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨isAlgAux2, hSubtyRangeId⟩ := InftyIsDns.mvPMid h hG hx (.inl hs)
    obtain ⟨hBotE, hInl_4⟩ := InftyIsDns.mvPMod h hG hx (.inl hs)
    simp only [InftyIsDns.actGt5, onePtSF7, onePtSF6, unfoldEq9, isoWithEq, ex σ _ hE.computableGt, ex σ _ hE.snd, eyA σ _ hE.snd, cells27, eXA, mvP12]
    exact O.uId3 h hG isAlgAux2 hBotE (hSubtyRangeId.trans hInl_4.symm)
  · rw [← dist_smul σ]
    simp only [InftyIsDns.actGt5, onePtSF7, zMod38, unfoldEq9, isoWithEq, ex σ _ hE.computableGt, ex σ _ hE.snd, eyA σ _ hE.snd, cells27, sum, eXA, mvP12]
    exact InftyIsDns.toNNRealDist_2 h hG hx s
end APF.PPM
end
end

/- P.M39982 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
namespace SFModules
open Classical in
/-- 按条件分段定义gam -/
def gam (a:ℕ) (u:VecPow p m) (D:ℕ) (t:PFC p):sg17 (Ω.Sub Unit) :=
  if h:t = 0 then 1 else sgSub ((X.nlA a).tor p D (Units.mk0 t h))⁻¹*X.a (sm42 a u) *
    sgSub ((X.nlA a).tor p D (Units.mk0 t h))
/-- 按定义得X.gam a u D 0=1 -/
theorem gamEqOne (a:ℕ) (u:VecPow p m) (D:ℕ):X.gam a u D 0 = 1 := dite_eq_left rfl
/-- 将X.gam化为积 -/
private theorem gamEqTor2 (a:ℕ) (u:VecPow p m) (D:ℕ) (t:(PFC p)ˣ) :
    X.gam a u D t = sgSub ((X.nlA a).tor p D t)⁻¹*X.a (sm42 a u)*sgSub ((X.nlA a).tor p D t) := by
  rw [gam, dite_eq_right t.ne_zero, Units.mk0_val]
/-- 改写得X.gam a 0 D t=1 -/
theorem gamEqOne2 (a D:ℕ) (t:PFC p):X.gam a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.gamEqOne a 0 D
  · rw [gamEqTor2, smEqZ, map_one, mul_one, map_inv, inv_mul_cancel]
/-- 按定义，将X.gam化为积 -/
theorem gam7 (a:ℕ) (u u':VecPow p m) (D:ℕ) (t:PFC p) :
    X.gam a (u+u') D t = X.gam a u D t*X.gam a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [gamEqOne, mul_one]
  · simp only [gamEqTor2, sm21, map_mul, map_inv sgSub]
    group
/-- 将积写作X.gam值 -/
theorem torEqGam (a:ℕ) (u:VecPow p m) (D:ℕ) (r:(PFC p)ˣ) (t:PFC p) :
    sgSub ((X.nlA a).tor p D r)⁻¹*X.gam a u D t*sgSub ((X.nlA a).tor p D r) = X.gam a u D (r*t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, gamEqOne, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [gamEqTor2, map_mul, map_inv sgSub]
    group
/-- 由gamEqTor2推得gamEqTor -/
private theorem gamEqTor (a:ℕ) (u:VecPow p m) (D:ℕ) (t:(PFC p)ˣ) {N:sr5 p m} (h:ModulesH N)
    (hN:ConstStmt (Finsupp.single a 1) N) :
    X.gam a u D t • X.ζ N = sgSub ((X.nlA a).tor p D t)⁻¹ • X.ζ (valStrictBd (sm42 a u) N) := by
  rw [gamEqTor2, mul_smul, mul_smul, DisjointApply.torEqY (n := X.nlA a) (X.powBd24 h hN), X.zModSubfldEq _ h]
/-- 推出X.gam a u D t•X.ζ N=X.ζ N -/
theorem gam10 (a:ℕ) (u:VecPow p m) (D:ℕ) (t:PFC p) {N:sr5 p m} (h:ModulesH N) (hN:N ≤ hyp 1 a) :
    X.gam a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [gamEqOne, one_smul]
  · rw [X.gamEqTor a u D t h (DisjointApply.finsuppSingle15 hN), DisjointApply.smEqN u hN]
    exact DisjointApply.torEqY2 (X.powBd24 h (DisjointApply.finsuppSingle15 hN)) D t
variable {i a b:ℕ} (hi:i ≤ m) (h:a ≠ b)
include h in
/-- 验证数乘满足X.gam -/
private theorem gam35 (D:ℕ) (t:(PFC p)ˣ):X.gam a (bVec b) D t • X.ζ (primrecGtUnpair2 i a b 0) = X.arg4 i a b 1 D t ∧
    (X.gam a (bVec b) D t)⁻¹ • X.ζ (primrecGtUnpair2 i a b 0) = X.arg4 i a b (-1) D t := by
  have key: ∀ q, X.gam a (q • bVec b) D t • X.ζ (primrecGtUnpair2 i a b 0) = X.arg4 i a b q D t := fun q => by
    rw [X.gamEqTor _ _ _ _ (.inl (DisjointApply.evalSup _ _ _ _)) (DisjointApply.zMod93 _), DisjointApply.submEqAdd h, zero_add, arg4]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← gam7, add_neg_cancel, gamEqOne2]
/-- 将X.arg4化为数乘 -/
private theorem mulEqTor2 (s:ZMod (p^(m+1))) (D:ℕ) (r t:(PFC p)ˣ) :
    X.arg4 i a b s D (t*r) = sgSub ((X.nlA a).tor p D r)⁻¹ • X.arg4 i a b s D t := by
  simp only [arg4, map_mul, mul_inv_rev, mul_smul]
include hi h
omit hi in
/-- 验证群作用的X.Sr6 -/
theorem srFinsupp2 {s:ZMod (p^(m+1))} (hs:IsUnit s):X.Sr6 (Finsupp.single a 1) (primrecGtUnpair2 i a b s) := DisjointApply.srFinsupp2 X h hs
/-- 群作用中有X.SFSm i a b -/
theorem srBGtSm:X.SFSm i a b := DisjointApply.srBGtSm X hi h
/-- 构造AtTopH所需见证 -/
private theorem gamGt5 (s t r:ι → (PFC p)ˣ) (hr: ∀ x, (s x:PFC p)+t x = r x) :
    AtTopH p (fun D x => ((X.gam a (bVec b) D (t x))⁻¹*X.gam a (bVec b) D (r x)*(X.gam a (bVec b) D (s x))⁻¹) •
      X.ζ (primrecGtUnpair2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair2 i a b 0) := by
  have one: ∀ x, ((s x/r x:(PFC p)ˣ):PFC p)+(t x/r x:(PFC p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.srBGtSm hi h).comp fun _ x => ⟨(s x/r x, t x/r x), one x⟩).smul
    fun D x => sgSub ((X.nlA a).tor p D (r x))⁻¹).smul fun D x => (X.gam a (bVec b) D (t x))⁻¹
  refine (AtTopH.ofeqA fun D x => ?_).trans (base.trans (.ofeqA fun D x => ?_))
  · have e := X.mulEqTor2 (i := i) (a := a) (b := b) (-1) D (r x) (s x/r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.gam35 h D (s x)).2, e, X.gamEqTor2 a _ D (r x), mul_smul, mul_smul, map_inv sgSub,
      smul_inv_smul]
  · rw [← mulEqTor2, div_mul_cancel, ← (X.gam35 h D (t x)).1, inv_smul_smul]
/-- 用gamGt5推出AtTopH -/
theorem gamGt2 (s t:ι → PFC p) (hst: ∀ x, s x+t x ≠ 0) :
    AtTopH p (fun D x => ((X.gam a (bVec b) D (t x))⁻¹*X.gam a (bVec b) D (s x+t x)*(X.gam a (bVec b) D (s x))⁻¹) •
      X.ζ (primrecGtUnpair2 i a b 0)) fun _ _ => X.ζ (primrecGtUnpair2 i a b 0) := by
  refine AtTopH.finAbove (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases hJA:J
  · refine .ofeqA fun D x => ?_
    rcases x.2.mpr hJA with e | e <;> simp [e, gamEqOne]
  · have ne: ∀ x:{x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => hJA (x.2.mp e)
    exact X.gamGt5 hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end SFModules
end APF.PPM
end
end

/- P.M01067 -/
section
open Filter Finsupp
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ}
/-- 用并定义zMod123 -/
def zMod123 (G:sr5 p m):sr5 p m :=
  G.map (suppAlg p m (2 * · + 1)-suppAlg p m (2 * ·)) ⊔ G.map ((p:ZMod (p^(m+1))) • suppAlg p m (2 * ·))
/-- 化简证zMod123为底元 -/
theorem zEqBot:zMod123 (⊥ : sr5 p m) = ⊥ := by simp [zMod123]
/-- 证明zMod123保持并 -/
theorem zMod130 (G G':sr5 p m):zMod123 (G ⊔ G') = zMod123 G ⊔ zMod123 G' := by
  simp only [zMod123, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _
/-- 用和定义zMod33 -/
def zMod33 (y:VecPow p m):VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m :=
  (Finsupp.lapply 0).smulRight (suppAlg p m (2 * · + 1) y)+(Finsupp.lapply 1).smulRight (suppAlg p m (2 * ·) y)
/-- 按定义，将zMod33化为和 -/
theorem zEqAdd10 (y v:VecPow p m):zMod33 y v = v 0 • suppAlg p m (2 * · + 1) y+v 1 • suppAlg p m (2 * ·) y := rfl
/-- 把映射化为zMod123 -/
theorem zMod184 (y:VecPow p m):(primrecGtUnpair2 0 0 1 (-1)).map (zMod33 y) = zMod123 (eval2 y) := by
  simp only [primrecGtUnpair2, zMod123, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [zEqAdd10, sub_eq_add_neg]
  · simp [zEqAdd10, Nat.cast_smul_eq_nsmul]
/-- 构造SASupp所需见证 -/
theorem zModGt61 (y:VecPow p m):SASupp (zMod33 y) (Finsupp.single (0:ℕ) (1:ℤ)) fun l => (l % 2:ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [zEqAdd10] using
      smMonoLe (bLeUniv ⊤) (fun l _ => show ((2*l+1:ℕ):ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [zEqAdd10] using
      smMonoLe (bLeUniv ⊤) (fun l _ => show (2:ℤ) ∣ (2*l:ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [zEqAdd10]
variable [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} {X:SFModules m Ω κ}
namespace SFModules.sm72
/-- 构造X.sm72所需见证 -/
theorem zModGt49 {G:sr5 p m} (hG:G.FG):X.sm72 (fun l => (l % 2:ℕ)) (zMod123 G) := by
  have base:X.sm72 (Finsupp.single (0:ℕ) (1:ℤ)) (primrecGtUnpair2 0 0 1 (-1)) :=
    sm207 ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.srFinsupp2 zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [zEqBot] using numEqOne
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, zMod130]
    exact (zMod184 y ▸ base.map (zModGt61 y)).smEqTop ih
/-- 整数运算传递X.sm72条件 -/
theorem zModGt62 {w:ℕ → ℤ} {G:sr5 p m} (h:X.sm72 w G):X.sm72 (fun l => w (l/2)) (zMod123 G) := by
  have g₀:SASupp (suppAlg p m (2 * ·)) w fun l => w (l/2) := sm259 fun l => congrArg w (by omega)
  have g₁:SASupp (suppAlg p m (2 * · + 1)) w fun l => w (l/2) := sm259 fun l => congrArg w (by omega)
  exact (h.map (g₁.midFldGt g₀)).smEqTop (h.map (g₀.smul _))
/-- 整数运算证映射保持X.sm72 -/
theorem polyE2 {G:sr5 p m} (h:X.sm72 Nat.cast G) :
    X.sm72 Nat.cast (G.map (suppAlg p m (· + 1)-LinearMap.id) ⊔ G.map ((p:ZMod (p^(m+1))) • LinearMap.id)) := by
  have key := (h.zModGt62.add (zModGt49 h.1)).map (w' := Nat.cast)
    (sm259 (r := fun l => l/2+l % 2) fun l => by simp)
  have e₀:suppAlg p m (fun l => l/2+l % 2) ∘ₗ suppAlg p m (2 * ·) = LinearMap.id := linMap6 fun l => by omega
  have e₁:suppAlg p m (fun l => l/2+l % 2) ∘ₗ suppAlg p m (2 * · + 1) = suppAlg p m (· + 1) := by
    rw [finsuppCompEq]
    exact congrArg _ (funext fun l => show (2*l+1)/2+(2*l+1) % 2 = l+1 by omega)
  rwa [zMod123, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end SFModules.sm72
end APF.PPM
end
end

/- P.M28054 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
/-- 用坐标定义zSF2 -/
private def zSF2 (p m:ℕ):(ZMod (p^(m+1)))[X] ≃ₗ[ZMod (p^(m+1))] VecPow p m := (basisMonomials _).repr
omit [Fact p.Prime] in
/-- 将zSF2值化为bVec l -/
private theorem poly83 (l:ℕ):zSF2 p m (Polynomial.X^l) = bVec l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l
omit [Fact p.Prime] in
/-- 对f归纳，把zSF2化为suppAlg -/
private theorem polyEqAdd (f:(ZMod (p^(m+1)))[X]) :
    zSF2 p m (Polynomial.X*f) = suppAlg p m (· + 1) (zSF2 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', map_smul, poly83, finsuppMapSingleEq]
/-- 取生成理想 -/
private def colLeSpanP2292 (p m:ℕ):Ideal (ZMod (p^(m+1)))[X] :=
  Ideal.span {Polynomial.X-1, (p:(ZMod (p^(m+1)))[X])}
omit [Fact p.Prime] in
/-- Polynomial.X-1属于colLeSpanP2292 -/
private theorem polyMem4:Polynomial.X-1 ∈ colLeSpanP2292 p m := Ideal.subset_span (by simp)
omit [Fact p.Prime] in
/-- 化简证p属于colLeSpanP2292 -/
private theorem zModMem:(p:(ZMod (p^(m+1)))[X]) ∈ colLeSpanP2292 p m := Ideal.subset_span (by simp)
omit [Fact p.Prime] in
/-- 化简证Polynomial.X^p^m-1属于幂 -/
private theorem polyPow2:Polynomial.X^p^m-1 ∈ colLeSpanP2292 p m^(m+1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one zModMem (SModEq.sub_mem.2 polyMem4) m)
omit [Fact p.Prime] in
/-- 化简得f.eval 1=0 -/
private theorem evalEqZero81 {f:(ZMod (p^(m+1)))[X]} (h:f ∈ colLeSpanP2292 p m^(m+1)):f.eval 1 = 0 := by
  have le:(colLeSpanP2292 p m).map (evalRingHom 1) ≤ Ideal.span {(p:ZMod (p^(m+1)))} := by
    rw [colLeSpanP2292, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m+1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0
/-- 选取G满足X.sm72 -/
private theorem castPow (n:ℕ) {f:(ZMod (p^(m+1)))[X]} (hf:f ∈ colLeSpanP2292 p m^n) :
    ∃ G:sr5 p m, X.sm72 Nat.cast G ∧ zSF2 p m f ∈ G ∧ ∀ v ∈ G, (zSF2 p m).symm v ∈ colLeSpanP2292 p m^n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .sm241 (zSF2 p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX: ∀ g, (suppAlg p m (· + 1)-LinearMap.id:VecPow p m →ₗ[_] _) (zSF2 p m g) =
        zSF2 p m ((Polynomial.X-1)*g) := fun g => by
      rw [sub_mul, one_mul, map_sub, polyEqAdd]; rfl
    have hp: ∀ g, ((p:ZMod (p^(m+1))) • LinearMap.id (R := ZMod (p^(m+1)))) (zSF2 p m g) =
        zSF2 p m (p*g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (colLeSpanP2292 p m)] at hf
    conv at hf => enter [1, 1]; rw [colLeSpanP2292, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, hSModEq, subfieldOneMem⟩ := ih hy
    obtain ⟨G', hG', evalMap6, hHG3⟩ := ih hz
    have sub: ∀ v ∈ G ⊔ G', (zSF2 p m).symm v ∈ colLeSpanP2292 p m^n := fun v hvAux => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hvAux
      exact map_add (zSF2 p m).symm u u' ▸ add_mem (subfieldOneMem u hu) (hHG3 u' hu')
    refine ⟨_, (hG.smEqTop hG').polyE2, ?_, fun v hvAux => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left hSModEq, rfl⟩ ⟨_, Submodule.mem_sup_right evalMap6, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hvAux
      rw [← (zSF2 p m).apply_symm_apply u, ← (zSF2 p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (colLeSpanP2292 p m)]
      exact add_mem (Ideal.mul_mem_mul polyMem4 (sub u hu)) (Ideal.mul_mem_mul zModMem (sub u' hu'))
/-- 构造X.sm72所需见证 -/
private theorem castEval:X.sm72 Nat.cast (eval2 (bVec (p^m)-bVec 0)) := by
  have hq:p^m ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
  have h0:(zSF2 p m).symm (bVec 0) = 1 := by rw [← poly83, LinearEquiv.symm_apply_apply, pow_zero]
  have h1:(zSF2 p m).symm (bVec (p^m)) = Polynomial.X^p^m := by
    rw [← poly83, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := castPow X (m+1) polyPow2
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.evRange {p^m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (smSr (by simp)) (smSr (by simp))⟩) fun v hvAux => ?_
  obtain ⟨hvAux, hs⟩ := hvAux
  rw [sr85, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e:b+c = 0 := by
    have h := evalEqZero81 (sub _ hvAux)
    rw [map_add, map_smul, map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩
/-- 用smSr推出X.Sr6 -/
theorem SFModules.srFinsupp {a:ℕ} {v:VecPow p m} (h:v a = 1):X.Sr6 (Finsupp.single a 1) (eval2 v) := by
  have hq:p^m ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
  have h₁:X.Sr6 (Finsupp.single (p^m) 1) (eval2 (bVec (p^m)-bVec 0)) := by
    refine .squareAlt m ((castEval X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact smSr (by simp)
    · exact smSr (by simp [hq.symm])
  let f:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m :=
    (Finsupp.lapply (p^m)).smulRight (bVec a)-(Finsupp.lapply 0).smulRight (v.erase a)
  have hErase3: ∀ u, f u = u (p^m) • bVec a-u 0 • v.erase a := fun _ => rfl
  have hf:SASupp f (Finsupp.single (p^m) (1:ℤ)) (Finsupp.single a (1:ℤ)) := fun l => by
    rw [hErase3]
    by_cases hl:l = p^m
    · subst hl
      simpa [hq.symm] using smSr (show a ∈ {l' | Finsupp.single a (1:ℤ) l' = 1} by simp)
    · refine valEqZero135.2 fun l' hl' => ?_
      have:l' = a := by
        by_contra hNeA
        exact hl' (by simp [hl, hNeA])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e:f (bVec (p^m)-bVec 0) = v := by
    rw [hErase3]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((sm72.sm207 (Submodule.fg_span_singleton _) h₁).map hf).srH
  rwa [Submodule.map_span, Set.image_singleton, e] at key
end APF.PPM
end
end

/- P.M68072 -/
section
open Filter
noncomputable section
namespace APF.PPM.UnitsIffRight
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
omit [Fact p.Prime] in
/-- 用量化式刻画v∈sr44 p m k c -/
theorem valEqZero110 {k:ℕ →₀ ℤ} {c:ℤ} {v:VecPow p m}:v ∈ sr44 p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _
omit [Fact p.Prime] in
/-- 分类得smMod a u v∈sr44 p m k c -/
theorem finsuppApplyMem2 {k:ℕ →₀ ℤ} {a:ℕ} {u:VecPow p m} (hu: ∀ l, k l ≠ k a → u l = 0) {c:ℤ} {v:VecPow p m}
    (hvAux:v ∈ sr44 p m k c):smMod a u v ∈ sr44 p m k c := by
  rw [valEqZero110] at hvAux ⊢
  intro l hl
  rw [erase3, Finsupp.add_apply, Finsupp.smul_apply, hvAux l hl, zero_add]
  by_cases ha:k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, smul_zero]
  · rw [hvAux a ha, zero_smul]
omit [Fact p.Prime] in
/-- 双向比较得SrSF (sm42 a u) k k -/
theorem sm133 {k:ℕ →₀ ℤ} {a:ℕ} {u:VecPow p m} (hu: ∀ l, k l ≠ k a → u l = 0):SrSF (sm42 a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hvAux => finsuppApplyMem2 hu hvAux) fun v hvAux => ?_
  refine ⟨smMod a (-u) v, finsuppApplyMem2 (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) hvAux, ?_⟩
  have := vE21 a (-u) v
  rwa [neg_neg] at this
omit [Fact p.Prime] in
/-- 推出ModulesH (eval2 v) -/
theorem eval59 (v:VecPow p m):ModulesH (eval2 v) := Or.inl (Submodule.fg_span_singleton v)
omit [Fact p.Prime] in
/-- 将valStrictBd值化为eval2 (g.1 v) -/
theorem aevalId3L (g:stabPow p m) (v:VecPow p m):valStrictBd g (eval2 v) = eval2 (g.1 v) := by
  rw [valStrictBd, Submodule.map_span, Set.image_singleton]; rfl
omit [Fact p.Prime] in
/-- 用le_antisymm推出ConstStmt -/
theorem finsuppSingle20 {a:ℕ} {v:VecPow p m} (hvAux:v a = 0):ConstStmt (Finsupp.single a 1) (eval2 v) := by
  have h:eval2 v ≤ sr44 p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, valEqZero110]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)
/-- 分类得AtTopH q x y -/
theorem rhs3 {L:Type*} [CRL L] {q:ℕ} {x y:ℕ → ι → L2F L} (P:ι → Prop)
    (h:AtTopH q (fun D (i:{i // P i}) => x D i) fun D i => y D i)
    (h':AtTopH q (fun D (i:{i // ¬ P i}) => x D i) fun D i => y D i):AtTopH q x y := by
  refine AtTopH.finAbove P fun j => ?_
  by_cases hj:j
  · exact h.comp fun _ (i:{i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i:{i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩
/-- 改写证AtTopH对数乘的封闭性 -/
theorem mulGt68 {L:Type*} [CRL L] {q:ℕ} {x x':ℕ → ι → L2F L} {T S U:ℕ → ι → sg17 L} {E:sg17 L}
    (A:AtTopH q (fun D i => U D i • x D i) fun D i => (T D i*S D i) • x D i)
    (B:AtTopH q (fun D i => U D i • x' D i) fun D i => (T D i*S D i) • x' D i)
    (hS: ∀ D i, S D i • x D i = x D i) (hE: ∀ D i, E • x D i = x' D i) (hU: ∀ D i, Commute E (U D i)) :
    AtTopH q (fun D i => ((T D i)⁻¹*E*T D i) • x D i) fun D i => S D i • x' D i := by
  refine (AtTopH.ofeqA fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹*E).trans
    ((AtTopH.ofeqA fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (AtTopH.ofeqA fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]
/-- 构造AtTopForall所需见证 -/
theorem evalGt6 {a:ℕ} {v:ι → VecPow p m} (fin:(Set.range v).Finite) (h: ∀ i, v i a = 1) :
    AtTopForall (X.nlA a) p fun _ i => X.ζ (eval2 (v i)) := by
  have := fin.to_subtype
  refine AtTopForall.finAbove (fun i => (⟨v i, i, rfl⟩:Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e:(fun (_:ℕ) (i:{i // (⟨v i, i, rfl⟩:Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (eval2 (v i))) =
      fun _ _ => X.ζ (eval2 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.srFinsupp (h i₀)).evalEqZero_3 _
/-- 推出sgSub (N.tor p D t)•y=y -/
theorem torE {N:MatMod Ω} {y:Ω.F} (h:N.DifferentiableIcc y) (D:ℕ) (t:(PFC p)ˣ):sgSub (N.tor p D t) • y = y :=
  sgEqX fun a => MatMod.stabA (h a) _
/-- 改写验证Commute -/
theorem commuteBd {g:stabPow p m} {k:ℕ →₀ ℤ} (h:SrSF g k k) (D:ℕ) (t:(PFC p)ˣ) :
    Commute (X.a g) (sgSub ((X.powBd16 k).tor p D t)) := by
  rw [commute_iff_eq, X.torEqSF, X.sfEqBd h]
/-- 验证数乘满足AtTopH -/
theorem polyE2 {a:ℕ} (ha:a ≠ 0) (t:ι → (PFC p)ˣ) {s:ℕ → ι → (mvMat Ω)ˣ} {v:ι → VecPow p m}
    (fin:(Set.range v).Finite) (v0: ∀ i, v i 0 = 0) (va: ∀ i, v i a = 0)
    (s0: ∀ D i, (X.nlA 0).CommuteIsHom (s D i).1) (mulBd: ∀ D i, (X.nlA a).CommuteIsHom (s D i).1)
    (toNNRealAux: ∀ D i, Commute (X.a (sm42 0 (bVec a))) (sgSub (s D i))) :
    AtTopH p (fun D i => (sgSub ((X.nlA 0).tor p D (t i))⁻¹*X.a (sm42 0 (bVec a))*sgSub ((X.nlA 0).tor p D (t i))) •
            sgSub (s D i) • X.ζ (eval2 (bVec 0+v i)))
      fun D i => sgSub ((X.nlA a).tor p D (t i)*s D i) • X.ζ (eval2 (bVec 0+(bVec a+v i))) := by
  have sf4:AtTopForall (X.nlA 0) p fun D i => sgSub (s D i) • X.ζ (eval2 (bVec 0+v i)) :=
    (evalGt6 X (v := fun i => bVec 0+v i)
      ((fin.image (bVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).mvPE s0
  have adjugateMatrix: ∀ D i, (X.nlA a).DifferentiableIcc (sgSub (s D i) • X.ζ (eval2 (bVec 0+v i))) := fun D i =>
    (mulBd D i).comapBdL (X.powBd24 (eval59 _) (finsuppSingle20 (by simp [va, ha])))
  have powLeAck:(Set.range fun i => bVec 0+(bVec a+v i)).Finite :=
    (fin.image fun w => bVec 0+(bVec a+w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have EvalEvalCondition := (evalGt6 X (a := 0) powLeAck fun i => by simp [v0, ha]).mvPE s0
  have ValMvPH := (evalGt6 X (a := a) powLeAck fun i => by simp [va, ha]).mvPE mulBd
  have hE: ∀ D i, X.a (sm42 0 (bVec a)) • sgSub (s D i) • X.ζ (eval2 (bVec 0+v i)) =
      sgSub (s D i) • X.ζ (eval2 (bVec 0+(bVec a+v i))) := fun D i => by
    rw [← mul_smul, (toNNRealAux D i).eq, mul_smul, X.zModSubfldEq _ (eval59 _), aevalId3L, smEqErase]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT: ∀ D r, Commute (X.a (sm42 0 (bVec a)))
      (sgSub ((X.powBd16 (Finsupp.single 0 1+Finsupp.single a 1)).tor p D r)) := by
    refine commuteBd X (sm133 fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := SFModules.powBdGt sf4 (AtTopForall.zeroStab adjugateMatrix) t
  have B := SFModules.powBdGt EvalEvalCondition ValMvPH t
  simp only [map_mul, map_inv] at A B ⊢
  exact (mulGt68 A B (fun D i => torE (adjugateMatrix D i) D (t i)) hE fun D i => hT D (t i)).trans
    (AtTopH.ofeqA fun D i => (mul_smul _ _ _).symm)
section Right
open Classical in
/-- 用积定义mulEqIsOrder -/
def mulEqIsOrder (𝔞:List (ℕ × (ι → PFC p))) (D:ℕ) (i:ι):(mvMat Ω)ˣ :=
  (𝔞.map fun l => if h:l.2 i = 0 then 1 else (X.nlA l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
/-- 用和定义inlE -/
def inlE (m:ℕ) (𝔞:List (ℕ × (ι → PFC p))) (i:ι):VecPow p m := (𝔞.map fun l => if l.2 i = 0 then 0 else bVec l.1).sum
/-- 用数乘定义rhs -/
def rhs (𝔞:List (ℕ × (ι → PFC p))) (D:ℕ) (i:ι):Ω.F := sgSub (mulEqIsOrder X 𝔞 D i) • X.ζ (eval2 (bVec 0+inlE m 𝔞 i))
variable {𝔞 hHaSingle:List (ℕ × (ι → PFC p))} {l:ℕ × (ι → PFC p)} {i:ι}
/-- mulEqIsOrder下l::𝔞和𝔞同值 -/
theorem torUnitsEq (h:l.2 i = 0) (D:ℕ):mulEqIsOrder X (l :: 𝔞) D i = mulEqIsOrder X 𝔞 D i := by simp [mulEqIsOrder, h]
/-- 将mulEqIsOrder化为积 -/
theorem tor9 (h:l.2 i ≠ 0) (D:ℕ) :
    mulEqIsOrder X (l :: 𝔞) D i = (X.nlA l.1).tor p D (Units.mk0 _ h)*mulEqIsOrder X 𝔞 D i := by simp [mulEqIsOrder, h]
/-- l::𝔞换成𝔞不改变inlE -/
theorem inl8 (h:l.2 i = 0):inlE m (l :: 𝔞) i = inlE m 𝔞 i := by simp [inlE, h]
/-- 将inlE化为和 -/
theorem inlEqSF (h:l.2 i ≠ 0):inlE m (l :: 𝔞) i = bVec l.1+inlE m 𝔞 i := by simp [inlE, h]
/-- 由inl推得rangeInlE -/
theorem rangeInlE (𝔞:List (ℕ × (ι → PFC p))):(Set.range (inlE m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (bVec l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h:l.2 i = 0
    · exact Or.inl ⟨i, (inl8 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (inlEqSF h).symm⟩
/-- 对𝔞归纳得inlE m 𝔞 i a=0 -/
theorem inlEqMod {a:ℕ} (h: ∀ l ∈ 𝔞, l.1 ≠ a) (i:ι):inlE m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl:l.2 i = 0
    · rwa [inl8 hl]
    · rw [inlEqSF hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]
/-- 分类得P (mulEqIsOrder X 𝔞 D i) -/
theorem prodIndMap {P:(mvMat Ω)ˣ → Prop} (one:P 1) (mul: ∀ u u', P u → P u' → P (u*u')) {D:ℕ}
    (tor: ∀ l ∈ 𝔞, ∀ t, P ((X.nlA l.1).tor p D t)) (i:ι):P (mulEqIsOrder X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]
/-- 核验群作用中的CommuteIsHom -/
theorem commuteOneRight (a D:ℕ) (i:ι):(X.nlA a).CommuteIsHom (mulEqIsOrder X 𝔞 D i).1 :=
  prodIndMap X (P := fun u => (X.nlA a).CommuteIsHom u.1) (fun _ => Commute.one_right _) (fun _ _ => MatMod.CommuteIsHom.mul)
    (fun _ _ _ => X.powBd116 _ _ _) i
/-- 用mul_right推出Commute -/
theorem commuteSm {a:ℕ} (h0: ∀ l ∈ 𝔞, l.1 ≠ 0) (ha: ∀ l ∈ 𝔞, l.1 ≠ a) (D:ℕ) (i:ι) :
    Commute (X.a (sm42 0 (bVec a))) (sgSub (mulEqIsOrder X 𝔞 D i)) := by
  refine prodIndMap X (P := fun u => Commute (X.a (sm42 0 (bVec a))) (sgSub u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commuteBd X (sm133 fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])
/-- 构造AtTopForall所需见证 -/
theorem rhsA2 (h0: ∀ l ∈ 𝔞, l.1 ≠ 0):AtTopForall (X.nlA 0) p (rhs X 𝔞) :=
  (evalGt6 X (v := fun i => bVec 0+inlE m 𝔞 i)
    (((rangeInlE 𝔞).image (bVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [inlEqMod h0]).mvPE fun D i => commuteOneRight X 0 D i
/-- 分类，比较rhs第2个输入 -/
theorem rhsE (h:𝔞.Perm hHaSingle) (D:ℕ) (i:ι):rhs X 𝔞 D i = rhs X hHaSingle D i := by
  have hvAux:inlE m 𝔞 i = inlE m hHaSingle i := (h.map _).sum_eq
  have ht:mulEqIsOrder X 𝔞 D i = mulEqIsOrder X hHaSingle D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.powBd116 _ _ _ _)
  rw [rhs, rhs, hvAux, ht]
/-- 构造AtTopH所需见证 -/
theorem gamGt (h0: ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha: ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    AtTopH p (fun D i => X.gam 0 (bVec l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h0Aux: ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine rhs3 (fun i => l.2 i = 0) (AtTopH.ofeqA fun D i => ?_) ?_
  · rw [rhs, rhs, torUnitsEq X i.2, inl8 i.2, i.2, X.gamEqOne, one_smul]
  · have S := polyE2 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => mulEqIsOrder X 𝔞 D i) (v := fun i => inlE m 𝔞 i)
      ((rangeInlE 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => inlEqMod h0Aux _)
      (fun i => inlEqMod ha _) (fun D i => commuteOneRight X _ D _) (fun D i => commuteOneRight X _ D _)
      fun D i => commuteSm X h0Aux ha D _
    refine (AtTopH.ofeqA fun D i => ?_).trans (S.trans (AtTopH.ofeqA fun D i => ?_))
    · rw [SFModules.gam, dite_eq_right i.2, rhs]
    · rw [rhs, tor9 X i.2, inlEqSF i.2]
end Right
end APF.PPM.UnitsIffRight
end
end

/- P.M30984 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
section
namespace SFModules
end SFModules
open APF.PPM.SFModules
/-- 用积定义subA6 -/
def SFModules.subA6 (D:ℕ) (𝔴:List (VecPow p m × PFC p)):sg17 (Ω.Sub Unit) := (𝔴.map fun l => X.gam 0 l.1 D l.2).prod
/-- 用数乘定义rkEqSm -/
def SFModules.rkEqSm (D:ℕ) (𝔴:List (VecPow p m × PFC p)):Ω.F := X.subA6 D 𝔴 • X.ζ (eval2 (bVec 0))
/-- 取群作用中的列表 -/
abbrev submSubfldSubfld2 (p m:ℕ) [Fact p.Prime] (ι:Type) := List (VecPow p m × (ι → PFC p))
/-- 由映射构造列表 -/
def submSubfldSubfld2.at (𝔴:submSubfldSubfld2 p m ι) (i:ι):List (VecPow p m × PFC p) := 𝔴.map fun l => (l.1, l.2 i)
/-- 由X.subA6构造sub11 -/
def SFModules.sub11 (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι):sg17 (Ω.Sub Unit) := X.subA6 D (𝔴.at i)
/-- 由X.rkEqSm构造valBd13 -/
def SFModules.valBd13 (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι):Ω.F := X.rkEqSm D (𝔴.at i)
/-- 将X.sub11化为积 -/
theorem SFModules.mul337 (𝔴 mul1576:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι):X.sub11 (𝔴 ++ mul1576) D i = X.sub11 𝔴 D i*X.sub11 mul1576 D i := by
  simp [sub11, subA6, submSubfldSubfld2.at]
/-- 将X.valBd13化为数乘 -/
theorem SFModules.valBd23 (𝔴 mul1576:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι):X.valBd13 (𝔴 ++ mul1576) D i = X.sub11 𝔴 D i • X.valBd13 mul1576 D i := by
  rw [valBd13, valBd13, rkEqSm, rkEqSm, ← mul_smul, ← sub11, ← sub11, mul337]
/-- 把X.valBd13化为X.ζ -/
theorem SFModules.valEqEval (D:ℕ) (i:ι):X.valBd13 ([]:submSubfldSubfld2 p m ι) D i = X.ζ (eval2 (bVec 0)) := one_smul _ _
/-- 用映射定义sfNodup -/
def sfNodup (p m:ℕ) [Fact p.Prime] (𝔞:List (ℕ × (ι → PFC p))):submSubfldSubfld2 p m ι := 𝔞.map fun l => (bVec l.1, l.2)
section
variable {𝔞 hHaSingle:List (ℕ × (ι → PFC p))} (nd:(𝔞.map Prod.fst).Nodup) (h0: ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
/-- 验证数乘满足AtTopH -/
theorem SFModules.valGtTor:AtTopH p (X.valBd13 (sfNodup p m 𝔞)) fun D i =>
    sgSub (𝔞.map fun l => if h:l.2 i = 0 then 1 else (X.nlA l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (eval2 (bVec 0+(𝔞.map fun l => if l.2 i = 0 then 0 else bVec l.1).sum)) := by
  change AtTopH p _ (UnitsIffRight.rhs X 𝔞)
  induction 𝔞 with
  | nil => exact AtTopH.ofeqA fun D i => by simp [sfNodup, valEqEval, UnitsIffRight.rhs, UnitsIffRight.mulEqIsOrder, UnitsIffRight.inlE]
  | cons l 𝔞 ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul fun D i => X.gam 0 (bVec l.1) D (l.2 i)
    have ha: ∀ l' ∈ 𝔞, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (AtTopH.ofeqA fun D i => ?_).trans (ih.trans (UnitsIffRight.gamGt X h0 ha))
    simp [valBd13, rkEqSm, subA6, sfNodup, submSubfldSubfld2.at, mul_smul]
/-- 验证群作用的AtTopH -/
theorem SFModules.valNodup (h:𝔞.Perm hHaSingle):AtTopH p (X.valBd13 (sfNodup p m 𝔞)) (X.valBd13 (sfNodup p m hHaSingle)) :=
  (X.valGtTor nd h0).trans ((AtTopH.ofeqA (UnitsIffRight.rhsE X h)).trans
    (X.valGtTor ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
/-- 验证群作用的AtTopForall -/
theorem SFModules.valNodup2:AtTopForall (X.nlA 0) p (X.valBd13 (sfNodup p m 𝔞)) := (UnitsIffRight.rhsA2 X h0).hcAnd (X.valGtTor nd h0).symm
end
end
end APF.PPM
end
end

/- P.M80329 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
section CommuteIsHom
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 将e.1化为sub3 -/
def EraseNe (N:MatMod M) (e:sg17 (M.Sub Unit)):Prop :=
  ∀ f S, e.1 (S.sub3 (N.instMulIdCard f)) = (e.1 S).sub3 (N.instMulIdCard f)
namespace EraseNe
variable {N:MatMod M} {e e':sg17 (M.Sub Unit)}
/-- 按定义得EraseNe N 1 -/
theorem ackMem:EraseNe N 1 := fun _ _ => rfl
/-- 改写得EraseNe N (e*e') -/
theorem mul (h:EraseNe N e) (h':EraseNe N e'):EraseNe N (e*e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).sub3 _
  rw [h', h]
/-- 推出EraseNe N l.prod -/
theorem inlMemInr {l:List (sg17 (M.Sub Unit))} (h: ∀ e ∈ l, EraseNe N e):EraseNe N l.prod :=
  List.prod_induction _ (fun _ _ => mul) ackMem h
/-- 改写得EraseNe N (sgSub u) -/
theorem mvPE {u:(mvMat M)ˣ} (h:N.CommuteIsHom u.1):EraseNe N (sgSub u) := fun f S => by
  change (S.sub3 _).sub3 u.1 = (S.sub3 u.1).sub3 _
  rw [← SMS.Sub.mul15, ← SMS.Sub.mul15, (h f).eq]
/-- 用monotone推出LocSm2 -/
theorem mat95 (h:EraseNe N e) {f:ℝ → K} {x y:M.F} {c:ℝ} (s:LocSm2 (N.instMulIdCard f) x y c) :
    LocSm2 (N.instMulIdCard f) (e • x) (e • y) c := fun a => by
  rw [sg17.stepBd, sg17.stepBd, ← h]
  exact e.1.monotone (s a)
/-- 用外延性证明tor2 -/
theorem tor2 (h:EraseNe N e) (p D:ℕ) (t:Kˣ):e*sgSub (N.tor p D t) = sgSub (N.tor p D t)*e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end EraseNe
/-- AtTopForall对数乘的封闭性 -/
theorem AtTopForall.monoMatGt {N:MatMod M} {p:ℕ} {ι:Type} {y:ℕ → ι → M.F} (h:AtTopForall N p y) {e:ℕ → ι → sg17 (M.Sub Unit)}
    (he: ∀ D i, EraseNe N (e D i)):AtTopForall N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).mat95 (hD i f hf hp)⟩
end CommuteIsHom
section ValFilter
variable {p m:ℕ}
/-- 分类得SrSF (sm42 a u) k k -/
theorem sm473 {k:ℕ →₀ ℤ} {a:ℕ} {u:VecPow p m} (h: ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    SrSF (sm42 a u) k k := sm133 (valEqZero110.2 fun l hl => by
  by_cases hla:l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
set_option maxHeartbeats 800000 in
/-- 用外延性证sm42保持乘法 -/
theorem smId129 {a:ℕ} (ha:a ≠ 0) {w:VecPow p m} (hw:w 0 = 0) (u:VecPow p m) :
    sm42 a w*sm42 0 u = sm42 0 (u+u a • w.erase a)*sm42 a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (sm42 a w).1 ((sm42 0 u).1 v) = (sm42 0 _).1 ((sm42 a w).1 v)
  have h0:(w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1:(u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [smEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
/-- 推出ModulesH (eval2 v) -/
theorem eval59 (v:VecPow p m):ModulesH (eval2 v) := Or.inl (Submodule.fg_span_singleton v)
/-- 按定义验证ConstStmt -/
theorem evalSF2 (k:ℕ →₀ ℤ) (a:ℕ):ConstStmt k (eval2 (bVec a:VecPow p m)) :=
  leLeSupLe (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end ValFilter
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
namespace SFModules
/-- 由同余性得EraseNe N (X.a g) -/
theorem actApp4 {g:stabPow p m} {N:MatMod Ω} (h:X.sf8 g N = N):EraseNe N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).sub3 _
  rw [app20, N.msCellEq (X.act.coneStep g)]
  exact congrArg (fun N':MatMod Ω => SMS.Sub.sub3 (N'.instMulIdCard f) _) h
/-- 用ackMem推出EraseNe -/
theorem powGam {k:ℕ →₀ ℤ} {a:ℕ} {u:VecPow p m} (h: ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D:ℕ) (t:PFC p) :
    EraseNe (X.powBd16 k) (X.gam a u D t) := by
  unfold gam
  split_ifs with ht
  · exact EraseNe.ackMem
  · have hc:(X.powBd16 k).CommuteIsHom ((X.nlA a).tor p D (Units.mk0 t ht)).1 := X.powBd116 _ _ _
    exact ((EraseNe.mvPE hc.fderivE).mul (X.actApp4 (X.sfEqBd (sm473 h)))).mul (EraseNe.mvPE hc)
/-- 用powGam推出EraseNe -/
theorem powBd290 {k:ℕ →₀ ℤ} {𝔴:submSubfldSubfld2 p m ι} (h: ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D:ℕ) (i:ι) :
    EraseNe (X.powBd16 k) (X.sub11 𝔴 D i) := by
  refine EraseNe.inlMemInr fun e he => ?_
  simp only [submSubfldSubfld2.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.powGam (h x hx) D _
/-- 将数乘写作X.ζ值 -/
theorem powBdEqEval (k:ℕ →₀ ℤ) (a D:ℕ) (t:(PFC p)ˣ) :
    sgSub ((X.powBd16 k).tor p D t) • X.ζ (eval2 (bVec a)) = X.ζ (eval2 (bVec a)) :=
  sgEqX fun c => MatMod.stabA (X.powBd24 (eval59 _) (evalSF2 k a) c) _
/-- 将X.sub11化为积 -/
theorem gam22 (x:VecPow p m × (ι → PFC p)) (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι) :
    X.sub11 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i)*X.sub11 𝔴 D i := by simp [sub11, subA6, submSubfldSubfld2.at]
/-- 按定义证X.sub11为一 -/
theorem one294 (D:ℕ) (i:ι):X.sub11 ([]:submSubfldSubfld2 p m ι) D i = 1 := rfl
/-- 按定义，将X.valBd13化为数乘 -/
theorem valEqSupp (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι):X.valBd13 𝔴 D i = X.sub11 𝔴 D i • X.ζ (eval2 (bVec 0)) := rfl
/-- 将X.valBd13化为数乘 -/
theorem valEqGam (x:VecPow p m × (ι → PFC p)) (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι) :
    X.valBd13 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) • X.valBd13 𝔴 D i := by rw [valEqSupp, gam22, mul_smul, valEqSupp]
/-- 归纳，将积写作X.sub11值 -/
theorem torEqSF2 (𝔴:submSubfldSubfld2 p m ι) (r:ι → (PFC p)ˣ) (D:ℕ) (i:ι) :
    sgSub ((X.nlA 0).tor p D (r i))⁻¹*X.sub11 𝔴 D i*sgSub ((X.nlA 0).tor p D (r i)) =
      X.sub11 (𝔴.map fun x => (x.1, (fun i => (r i:PFC p))*x.2)) D i := by
  induction 𝔴 with
  | nil => simp [one294]
  | cons x 𝔴 ih =>
    rw [List.map_cons, gam22, gam22, ← ih]
    simp only [Pi.mul_apply]
    rw [← torEqGam, map_inv]
    group
/-- 由mul_one推得smEqGam -/
theorem smEqGam {a b:ℕ} (ha:a ≠ 0) (hb:b ≠ 0) (hab:a ≠ b) (u:VecPow p m) (D:ℕ) (t:PFC p) :
    X.a (sm42 a (bVec b))*X.gam 0 u D t = X.gam 0 (u+u a • bVec b) D t*X.a (sm42 a (bVec b)) := by
  unfold gam
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc:EraseNe (X.nlA 0) (X.a (sm42 a (bVec b))) := X.actApp4 (X.sfEqBd (sm473 fun l _ hl => by
    obtain rfl:l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁:Commute (X.a (sm42 a (bVec b))) (sgSub ((X.nlA 0).tor p D (Units.mk0 t ht))) := hc.tor2 p D _
  have h₂ := congrArg X.a (smId129 ha (w := bVec b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
/-- 归纳，将数乘写作X.valBd13值 -/
theorem smEqValBd {a b:ℕ} (ha:a ≠ 0) (hb:b ≠ 0) (hab:a ≠ b) (s:ι → PFC p) (𝔴:submSubfldSubfld2 p m ι) (D:ℕ) (i:ι) :
    (if s i = 0 then 1 else X.a (sm42 a (bVec b))) • X.valBd13 𝔴 D i =
      X.valBd13 (𝔴.flatMap fun x => [x, (x.1 a • bVec b, (fun i => if s i = 0 then 0 else 1)*x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, valEqEval]
    split_ifs
    · exact one_smul _ _
    · rw [X.zModSubfldEq _ (eval59 _), aevalId3L, smEqErase, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, valEqGam, valEqGam, valEqGam, ← ih]
    by_cases hs:s i = 0
    · simp [hs, gamEqOne]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.smEqGam ha hb hab, gam7, mul_assoc]
end SFModules
end APF.PPM
end
end

/- P.M22993 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ}
/-- 将valStrictBd值化为hyp 1 a -/
theorem sm31 [Fact p.Prime] (a:ℕ) (u:VecPow p m):valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a := by
  have fix: ∀ v ∈ hyp (1:stabPow p m) a, (sm42 a u).1 v = v := fun v hvAux => by
    rw [smEqErase, sgModIff.1 hvAux, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hvAux => ⟨v, hvAux, fix v hvAux⟩
  rintro _ ⟨v, hvAux, rfl⟩
  exact (fix v hvAux).symm ▸ hvAux
/-- 核对sm42与bVec a+u.erase a相等 -/
theorem smEqErase4 (a:ℕ) (u:VecPow p m):(sm42 a u).1 (bVec a) = bVec a+u.erase a := by
  rw [smEqErase, Finsupp.single_eq_same, one_smul]
/-- 改写得sm42 a (u.erase a)=sm42 a u -/
theorem sm193 (a:ℕ) (u:VecPow p m):sm42 a (u.erase a) = sm42 a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [smEqErase, smEqErase, Finsupp.erase_idem]
/-- 要求SmEqCons含idem及signE -/
structure SmEqCons (π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m):Prop where
  idem: ∀ v, π (π v) = π v
  signE: ∀ᶠ l in atTop, π (bVec l) = bVec l
  centre:π (bVec 0) = bVec 0
  coord: ∀ v, π v 0 = v 0
namespace SmEqCons
variable {π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} (h:SmEqCons π)
include h
/-- 改写得v-π v∈LinearMap.ker π -/
theorem subMap (v:VecPow p m):v-π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]
/-- 用hvAux推出IsCompl -/
theorem isComplMap:IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ hvAux ⟨w, rfl⟩
    rw [← h.idem w]; exact hvAux
  · exact Submodule.mem_sup.2 ⟨_, h.subMap v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩
/-- 推出AtTopH4 (LinearMap.range π) -/
theorem linRange2:AtTopH4 (LinearMap.range π) := h.signE.mono fun _ hl => ⟨_, hl⟩
/-- 对v归纳得(LinearMap.ker π).FG -/
theorem linKer5:(LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.signE
  refine Submodule.fg_def.2 ⟨(fun l => bVec l-π (bVec l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hvAux => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.subMap _
  have key: ∀ v, v-π v ∈ Submodule.span (ZMod (p^(m+1))) ((fun l => bVec l-π (bVec l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hvAux hw => rw [map_add, add_sub_add_comm]; exact add_mem hvAux hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 hvAux] using key v
/-- 改写得v 0=0 -/
theorem valEqZero730 {v:VecPow p m} (hvAux:v ∈ LinearMap.ker π):v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 hvAux, Finsupp.zero_apply]
/-- 将π化为和 -/
theorem erase6 (v:VecPow p m):π (bVec 0+v.erase 0) = bVec 0+(π v).erase 0 := by
  have e: ∀ w:VecPow p m, w.erase 0 = w-w 0 • bVec 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]
/-- 由le_antisymm推得eval65 -/
theorem eval65 (x:VecPow p m):eval2 x ⊔ LinearMap.ker π = eval2 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.subMap x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.subMap x), by abel⟩
/-- 由valEqZero730推得disjointEval -/
theorem disjointEval {x:VecPow p m} (hx:x 0 = 1):Disjoint (eval2 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v hvAux hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvAux
  have hc:c = 0 := by simpa [hx] using h.valEqZero730 hv'
  rw [hc, zero_smul]
end SmEqCons
/-- 选取函数π满足SmEqCons -/
theorem smEqNodup {β:Type} (𝔴:List (VecPow p m × β)) :
    ∃ π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m, SmEqCons π ∧ ∃ z:List ((VecPow p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (bVec q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩: ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id+1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra hNeA
    have:n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 hNeA⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f:ℕ → VecPow p m := fun n => if h:d ≤ n ∧ n-d < 𝔴.length then (𝔴[n-d]'h.2).1.erase 0 else bVec n
  let π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m := Finsupp.linearCombination _ f
  have algebraicNumbersOfBijective: ∀ n, π (bVec n) = f n := fun n => by simp [π]
  have low: ∀ v:VecPow p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v hvAux => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have: ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (hvAux n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (bVec n)) = π (bVec n)
    by_cases hn:d ≤ n ∧ n-d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [algebraicNumbersOfBijective]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have:π (bVec n) = bVec n := by rw [algebraicNumbersOfBijective]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d+𝔴.length)).mono fun n hn => ?_
    rw [algebraicNumbersOfBijective]; exact dite_eq_right (by omega)
  · rw [algebraicNumbersOfBijective]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (bVec n) 0 = bVec n 0
    rw [algebraicNumbersOfBijective]
    by_cases hn:d ≤ n ∧ n-d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [algebraicNumbersOfBijective, h₃]; exact dite_eq_left ⟨h₁, by omega⟩
/-- 选取z满足z.Perm -/
theorem permE {α β:Type*} (f:α → β) {l l':List β} (h:l.Perm l') :
    ∀ z:List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨kA2, hz', e''⟩ := ih' z' e'
    exact ⟨kA2, hz.trans hz', e''⟩
namespace MatMod
variable {K:Type} [Field K] {M:FMS.{0} K} {n:MatMod M} {u u₀ v v₀:(mvMat M)ˣ}
/-- 验证群作用的n.StabStep -/
def AckFderiv (n:MatMod M) (u u₀:(mvMat M)ˣ):Prop := n.StabStep u.1 u₀.1 ∧ n.StabStep u⁻¹.1 u₀⁻¹.1
/-- 群作用中有n.AckFderiv 1 1 -/
theorem AckFderiv.ackMem:n.AckFderiv 1 1 := ⟨StabStep.ackMem, StabStep.ackMem⟩
/-- 推出n.AckFderiv u⁻¹ u₀⁻¹ -/
theorem AckFderiv.fderivE (h:n.AckFderiv u u₀):n.AckFderiv u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
/-- 推出n.AckFderiv (u*v) (u₀*v₀) -/
theorem AckFderiv.mul (h:n.AckFderiv u u₀) (h':n.AckFderiv v v₀):n.AckFderiv (u*v) (u₀*v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end MatMod
namespace SFModules
variable [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ)
/-- 将sf8值化为X.mvP3 v -/
theorem sfEqMvP3 (v:VecPow p m):X.sf8 (sm42 0 v) (X.nlA 0) = X.mvP3 v := by
  rw [← X.mvP33, X.sfEqMvP2 (sm31 0 v) (smEqErase4 0 v), Finsupp.erase_zero, map_zero, add_zero]
/-- 按定义，把数乘化为up -/
theorem smEqMvP (v:VecPow p m):X.a (sm42 0 v) • X.ζ (eval2 (bVec 0)) = (X.mvP3 v).up := by
  rw [X.zModSubfldEq _ (.inl (Submodule.fg_span_singleton _)), span21, Set.image_singleton, smEqErase4]; rfl
/-- 改写证核对erase对gam的影响 -/
theorem gam40 (a:ℕ) (u:VecPow p m) (D:ℕ) (t:PFC p):X.gam a (u.erase a) D t = X.gam a u D t := by
  rw [gam, gam, sm193]
/-- 化简证映射保持X.rkEqSm -/
theorem eraseE (D:ℕ) (𝔴:List (VecPow p m × PFC p)):X.rkEqSm D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.rkEqSm D 𝔴 := by
  simp only [rkEqSm, subA6, List.map_map, Function.comp_def, gam40]
variable {π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m} (h:SmEqCons π)
/-- 由X.oneLtLog构造mapEqConsIff -/
def mapEqConsIff:MatMod Ω := X.oneLtLog h.linKer5 h.linRange2 h.isComplMap
/-- 由le_antisymm推得mvP360 -/
theorem mvP360 (v:VecPow p m):(X.mapEqConsIff h).TendstoStep (X.mvP3 v).up (X.mvP3 (π v)).up := by
  have one: ∀ w:VecPow p m, (bVec 0+w.erase 0:VecPow p m) 0 = 1 := fun w => by simp
  have fg: ∀ x:VecPow p m, ModulesH (eval2 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.mapEqConsIff h).TendstoStep (X.ζ (eval2 _)) (X.ζ (eval2 _))
  refine .limSubConst (X.hAA _ _ _ (fg _) ?_) ((X.eval27 (one _)).trans (X.eval27 (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.erase6 v⟩
  · change (APF.RMA.box _ (X.ζ (LinearMap.ker π))) = (APF.RMA.box _ (X.ζ (LinearMap.ker π)))
    rw [← X.eval11 (fg _) (.inl h.linKer5) (h.disjointEval (one _)),
      ← X.eval11 (fg _) (.inl h.linKer5) (h.disjointEval (one _)), h.eval65, h.erase6]
/-- 改写证明mvP670 -/
theorem mvP670 (v:VecPow p m):(X.mapEqConsIff h).TendstoStep (X.mvP3 v).degEv (X.mvP3 (π v)).degEv := by
  have le:LinearMap.ker π ≤ hyp 1 0 := fun w hw => sgModIff.2 (h.valEqZero730 hw)
  refine .zeroStab (x := X.ζ (hyp 1 0)) (X.hAA _ _ _ (.inr (filterNeTop 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isComplMap.sup_eq_top, top_inf_eq]
/-- 由instMulIdCard推得mvP304 -/
theorem mvP304 (v:VecPow p m) (f:ℝ → PFC p):(X.mapEqConsIff h).StabStep ((X.mvP3 v).instMulIdCard f) ((X.mvP3 (π v)).instMulIdCard f) := by
  have comapBdL:(X.mvP3 v).DifferentiableIcc (X.ζ (LinearMap.ker π)) :=
    X.mvP196 v (.inl h.linKer5) fun _ hw => sgModIff.2 (h.valEqZero730 hw)
  exact MatMod.StabStep.instMulIdCard (m := X.mapEqConsIff h) comapBdL (X.mvP360 h v) (X.mvP670 h v) f
/-- 由map_inv推得mvPTor -/
theorem mvPTor (v:VecPow p m) (D:ℕ) (t:(PFC p)ˣ) :
    (X.mapEqConsIff h).AckFderiv ((X.mvP3 v).tor p D t) ((X.mvP3 (π v)).tor p D t) :=
  ⟨X.mvP304 h v _, by rw [← map_inv, ← map_inv]; exact X.mvP304 h v _⟩
end SFModules
end APF.PPM
end
end

/- P.M99968 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
section
namespace SFModules
end SFModules
open APF.PPM.SFModules
open Classical in
/-- 逐分支定义maxLeRange -/
def SFModules.maxLeRange (D:ℕ):VecPow p m → List (VecPow p m × PFC p) → (mvMat Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h:l.2 = 0 then maxLeRange D v 𝔴 else
      ((X.mvP3 v).tor p D (Units.mk0 _ h))⁻¹*(X.mvP3 (v+l.1)).tor p D (Units.mk0 _ h)*maxLeRange D (v+l.1) 𝔴
open Classical in
/-- 用和定义suppLeUniv -/
def suppLeUniv (𝔴:List (VecPow p m × PFC p)):VecPow p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum
/-- l::𝔴换成𝔴不改变maxLeRange -/
private theorem SFModules.diteEqLeftSubmSubfldEq (D:ℕ) (v:VecPow p m) {l:VecPow p m × PFC p} (h:l.2 = 0) (𝔴:List (VecPow p m × PFC p)) :
    X.maxLeRange D v (l :: 𝔴) = X.maxLeRange D v 𝔴 := dite_eq_left h
/-- 将X.maxLeRange化为积 -/
private theorem SFModules.mvP234 (D:ℕ) (v:VecPow p m) {l:VecPow p m × PFC p} (h:l.2 ≠ 0) (𝔴:List (VecPow p m × PFC p)) :
    X.maxLeRange D v (l :: 𝔴) = ((X.mvP3 v).tor p D (Units.mk0 _ h))⁻¹*(X.mvP3 (v+l.1)).tor p D (Units.mk0 _ h) *
      X.maxLeRange D (v+l.1) 𝔴 := dite_eq_right h
/-- l::𝔴换成𝔴不改变suppLeUniv -/
private theorem SFModules.submSubfldSubfldEq2 {l:VecPow p m × PFC p} (h:l.2 = 0) (𝔴:List (VecPow p m × PFC p)) :
    suppLeUniv (l :: 𝔴) = suppLeUniv 𝔴 := by simp [suppLeUniv, h]
/-- 将suppLeUniv化为和 -/
private theorem SFModules.add429 {l:VecPow p m × PFC p} (h:l.2 ≠ 0) (𝔴:List (VecPow p m × PFC p)) :
    suppLeUniv (l :: 𝔴) = l.1+suppLeUniv 𝔴 := by simp [suppLeUniv, h]
/-- 将X.rkEqSm化为数乘 -/
private theorem SFModules.gam42 (D:ℕ) (l:VecPow p m × PFC p) (𝔴:List (VecPow p m × PFC p)) :
    X.rkEqSm D (l :: 𝔴) = X.gam 0 l.1 D l.2 • X.rkEqSm D 𝔴 := by
  rw [rkEqSm, rkEqSm, ← mul_smul, subA6, subA6, List.map_cons, List.prod_cons]
/-- 由gam推得smEqSgSub2 -/
private theorem SFModules.smEqSgSub2 (D:ℕ) (v w:VecPow p m) {t:PFC p} (h:t ≠ 0):X.a (sm42 0 v)*X.gam 0 w D t =
    sgSub (((X.mvP3 v).tor p D (Units.mk0 _ h))⁻¹*(X.mvP3 (v+w)).tor p D (Units.mk0 _ h))*X.a (sm42 0 (v+w)) := by
  rw [gam, dite_eq_right h, ← map_inv ((X.nlA 0).tor p D), ← mul_assoc, ← mul_assoc, X.torEqSF,
    mul_assoc _ (X.a (sm42 0 v)), ← map_mul X.a, ← sm21, mul_assoc, X.torEqSF, sfEqMvP3, sfEqMvP3, map_inv,
    map_mul sgSub, mul_assoc]
/-- 由one_smul推得smEqSgSub -/
theorem SFModules.smEqSgSub (D:ℕ) (v:VecPow p m) (𝔴:List (VecPow p m × PFC p)) :
    X.a (sm42 0 v) • X.rkEqSm D 𝔴 = sgSub (X.maxLeRange D v 𝔴) • (X.mvP3 (v+suppLeUniv 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (sm42 0 v) • (1:sg17 _) • X.ζ (eval2 (bVec 0)) = sgSub 1 • (X.mvP3 (v+0)).up
    rw [one_smul, map_one, one_smul, add_zero, smEqMvP]
  | cons l 𝔴 ih =>
    rw [gam42]
    by_cases h:l.2 = 0
    · rw [diteEqLeftSubmSubfldEq X D v h, submSubfldSubfldEq2 h, h, gamEqOne, one_smul, ih]
    · rw [mvP234 X D v h, add429 h, ← mul_smul, smEqSgSub2 X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]
/-- 将X.rkEqSm化为数乘 -/
private theorem SFModules.mvP48 (D:ℕ) (𝔴:List (VecPow p m × PFC p)) :
    X.rkEqSm D 𝔴 = sgSub (X.maxLeRange D 0 𝔴) • (X.mvP3 (suppLeUniv 𝔴)).up := by
  have h := X.smEqSgSub D 0 𝔴
  rwa [smEqZ, map_one, one_smul, zero_add] at h
/-- 分类得suppLeUniv 𝔴∈W -/
private theorem SFModules.pMem4 {W:sr5 p m} {𝔴:List (VecPow p m × PFC p)} (h: ∀ l ∈ 𝔴, l.1 ∈ W):suppLeUniv 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]
/-- 用ackMem推出X.SFIsHom -/
private theorem SFModules.torMvP {𝒩:Set (sr5 p m)} {W:sr5 p m} (hW: ∀ u ∈ W, eval2 (bVec 0+u.erase 0) ∈ 𝒩)
    (hH:hyp 1 0 ∈ 𝒩) (D:ℕ) {𝔴:List (VecPow p m × PFC p)} (h: ∀ l ∈ 𝔴, l.1 ∈ W) {v:VecPow p m} (hvAux:v ∈ W) :
    X.SFIsHom 𝒩 (X.maxLeRange D v 𝔴).1 := by
  have tor: ∀ u ∈ W, ∀ t, X.SFIsHom 𝒩 ((X.mvP3 u).tor p D t).1 := fun u hu t =>
    SFIsHom.instMulIdCard (N := X.mvP3 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact SFIsHom.ackMem
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvAux (h l List.mem_cons_self)
    by_cases h0:l.2 = 0
    · rw [diteEqLeftSubmSubfldEq X D v h0]; exact ih hvAux
    · rw [mvP234 X D v h0]; exact ((tor v hvAux _).fderivE.mul (tor _ hl _)).mul (ih hl)
/-- 推出X.Over 𝒩 (X.rkEqSm D 𝔴) -/
theorem SFModules.over9 {𝒩:Set (sr5 p m)} {W:sr5 p m} (hW: ∀ u ∈ W, eval2 (bVec 0+u.erase 0) ∈ 𝒩) (hH:hyp 1 0 ∈ 𝒩) (D:ℕ)
    {𝔴:List (VecPow p m × PFC p)} (h: ∀ l ∈ 𝔴, l.1 ∈ W):X.Over 𝒩 (X.rkEqSm D 𝔴) := by
  rw [mvP48]
  exact Over.mvPE (torMvP X hW hH D h (zero_mem _)) (Over.zeta (hW _ (pMem4 h)))
section ActsBelow
variable {π:VecPow p m →ₗ[ZMod (p^(m+1))] VecPow p m}
/-- 分类证suppLeUniv与π换序 -/
private theorem SFModules.mapMapGt2 (𝔴:List (VecPow p m × PFC p)):suppLeUniv (𝔴.map fun l => (π l.1, l.2)) = π (suppLeUniv 𝔴) := by
  rw [suppLeUniv, suppLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h:l.2 = 0 <;> simp [h]
/-- 由map_cons推得nilMemGt -/
private theorem SFModules.nilMemGt (hπ:SmEqCons π) (D:ℕ) (v:VecPow p m) (𝔴:List (VecPow p m × PFC p)) :
    (X.mapEqConsIff hπ).AckFderiv (X.maxLeRange D v 𝔴) (X.maxLeRange D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .ackMem
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h:l.2 = 0
    · rw [diteEqLeftSubmSubfldEq X D v h, diteEqLeftSubmSubfldEq X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [mvP234 X D v h, mvP234 X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.mvPTor hπ v D _).fderivE.mul (X.mvPTor hπ _ D _)).mul (ih _)
/-- 由map_zero推得mapZeroMvPGt -/
private theorem SFModules.mapZeroMvPGt (hπ:SmEqCons π) (D:ℕ) (𝔴:List (VecPow p m × PFC p)) :
    (X.mapEqConsIff hπ).TendstoStep (X.rkEqSm D 𝔴) (X.rkEqSm D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := nilMemGt X hπ D 0 𝔴
  rw [map_zero] at h
  rw [mvP48, mvP48, mapMapGt2]
  exact .mvPE h.1 h.2 (X.mvP360 hπ _)
/-- 用映射定义cardLeMul -/
private def SFModules.cardLeMul (z:List ((VecPow p m × (ι → PFC p)) × ℕ)):List (ℕ × (ι → PFC p)) := z.map fun q => (q.2, q.1.2)
/-- 用外延性证明valNodup3 -/
private theorem SFModules.valNodup3 (hπ:SmEqCons π) {z:List ((VecPow p m × (ι → PFC p)) × ℕ)}
    (hz: ∀ q ∈ z, π (bVec q.2) = q.1.1.erase 0) (D:ℕ) (i:ι) :
    (X.mapEqConsIff hπ).TendstoStep (X.valBd13 (sfNodup p m (cardLeMul z)) D i) (X.valBd13 (z.map Prod.fst) D i) := by
  have e:((sfNodup p m (cardLeMul z)).at i).map (fun l => (π l.1, l.2)) =
      (submSubfldSubfld2.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [submSubfldSubfld2.at, sfNodup, cardLeMul, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := mapZeroMvPGt X hπ D ((sfNodup p m (cardLeMul z)).at i)
  rwa [e, eraseE] at h
end ActsBelow
omit [Fact p.Prime] in
/-- 按定义，将映射写作z.map值 -/
private theorem SFModules.mapMapGt {β:Type} (z:List ((VecPow p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl
/-- 按定义证l.1非零 -/
private theorem SFModules.valNeZero313 {z:List ((VecPow p m × (ι → PFC p)) × ℕ)} (h: ∀ q ∈ z, q.2 ≠ 0): ∀ l ∈ cardLeMul z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq
/-- 构造AtTopH所需见证 -/
theorem SFModules.valBd47 {𝔴 mul1576:submSubfldSubfld2 p m ι} (h:𝔴.Perm mul1576):AtTopH p (X.valBd13 𝔴) (X.valBd13 mul1576) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := smEqNodup 𝔴
  obtain ⟨z', e, rfl⟩ := permE Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.valNodup (𝔞 := cardLeMul z) (hHaSingle := cardLeMul z') (mapMapGt z ▸ nd) (valNeZero313 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => MatMod.ofForall2 (valNodup3 X hπ (fun q hq => (hz q hq).2) D i)
    (valNodup3 X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩
/-- 构造AtTopForall所需见证 -/
theorem SFModules.valBd38 (𝔴:submSubfldSubfld2 p m ι):AtTopForall (X.nlA 0) p (X.valBd13 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := smEqNodup 𝔴
  obtain ⟨c, hc⟩ := X.valNodup2 (𝔞 := cardLeMul z) (mapMapGt z ▸ nd) (valNeZero313 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.mvP304 hπ 0 f
  rw [map_zero, X.mvP33] at hφ
  have hx := valNodup3 X hπ (fun q hq => (hz q hq).2) D i
  exact MatMod.tendstoGtForall hφ hx hx (hD i f hf hp)
end
end APF.PPM
end
end

/- P.M61821 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
/-- 定义toAffPt9 -/
abbrev toAffPt9 (p m:ℕ) [Fact p.Prime] (ι:Type) := (ι → PFC p) →₀ VecPow p m
/-- 用和定义finAdj -/
def finAdj (𝔴:submSubfldSubfld2 p m ι):toAffPt9 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
/-- 用映射定义derivW -/
def derivW (x:toAffPt9 p m ι):submSubfldSubfld2 p m ι := x.support.toList.map fun t => (x t, t)
/-- 通过mapRange构造smA -/
def smA (χ:monCol (ι → PFC p)) (w:VecPow p m):toAffPt9 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
/-- 改写得finAdj (derivW x)=x -/
theorem xE44 (x:toAffPt9 p m ι):finAdj (derivW x) = x := by
  rw [finAdj, derivW, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
/-- 证明finAdj保持加法 -/
theorem add112 (𝔴 mul1576:submSubfldSubfld2 p m ι):finAdj (𝔴 ++ mul1576) = finAdj 𝔴+finAdj mul1576 := by simp [finAdj]
/-- 逐点证smA保持加法 -/
theorem add37 (χ χ':monCol (ι → PFC p)) (w:VecPow p m):smA (χ+χ') w = smA χ w+smA χ' w := by
  ext1 t
  simp [smA, add_smul]
/-- 用外延性得smA (-χ) w=-smA χ w -/
theorem submSubfldSubfldEq (χ:monCol (ι → PFC p)) (w:VecPow p m):smA (-χ) w = -smA χ w := by
  ext1 t
  simp [smA]
/-- 化简证smA为零 -/
theorem srMvPS3 (w:VecPow p m):smA (0:monCol (ι → PFC p)) w = 0 := by simp [smA]
/-- 化简求smA的值 -/
theorem colEqFinsupp (z:ℤ) (t:ι → PFC p) (w:VecPow p m):smA (z • colId t) w = Finsupp.single t (z • w) := by
  simp [smA, colId]
/-- 将finAdj化为和 -/
theorem finsupp17 (l:VecPow p m × (ι → PFC p)) (𝔴:submSubfldSubfld2 p m ι):finAdj (l :: 𝔴) = Finsupp.single l.2 l.1+finAdj 𝔴 := by
  simp [finAdj]
/-- 按定义得smA χ w t=χ.coeff t•w -/
theorem coeff20 (χ:monCol (ι → PFC p)) (w:VecPow p m) (t:ι → PFC p):smA χ w t = χ.coeff t • w := rfl
/-- 归纳，把smA化为mapDomain -/
theorem colEqDom (s:ι → PFC p) (χ:monCol (ι → PFC p)) (w:VecPow p m) :
    smA (colId s*χ) w = (smA χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [srMvPS3]
  | add χ χ' h h' => rw [mul_add, add37, add37, Finsupp.mapDomain_add, h, h']
  | single t z => simp [smA, colId, MonoidAlgebra.single_mul_single]
/-- 按定义得l.1=x l.2 -/
theorem memMapSubfldEq {x:toAffPt9 p m ι} {l:VecPow p m × (ι → PFC p)} (h:l ∈ derivW x):l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
/-- 改写证smA为零 -/
theorem smEqZero2 {a b:ℕ} (hab:a ≠ b) (χ:monCol (ι → PFC p)) {y:toAffPt9 p m ι} (hy: ∀ t, y t a = 0)
    (t:ι → PFC p):(smA χ (bVec b)+y:toAffPt9 p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, coeff20, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    smul_zero, add_zero]
/-- 归纳，把finAdj化为mapDomain -/
private theorem mulEqDom (s:ι → PFC p) (𝔴:submSubfldSubfld2 p m ι) :
    finAdj (𝔴.map fun l => (l.1, s*l.2)) = (finAdj 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finAdj]
  | cons l 𝔴 ih => rw [List.map_cons, finsupp17, finsupp17, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
/-- 通过addMonoidHom构造evalIff3 -/
private def evalIff3 (a b:ℕ):toAffPt9 p m ι →+ toAffPt9 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p^(m+1))) a).smulRight (bVec b:VecPow p m)).toAddMonoidHom
/-- 推出evalIff3 a b x t=x t a•bVec b -/
private theorem evalIffEqSF (a b:ℕ) (x:toAffPt9 p m ι) (t:ι → PFC p):evalIff3 a b x t = x t a • bVec b := rfl
/-- 把联合finAdj分解为两项和 -/
private theorem flatEqEvalIff (a b:ℕ) (s:ι → PFC p) (𝔴:submSubfldSubfld2 p m ι) :
    finAdj (𝔴.flatMap fun l => [l, (l.1 a • bVec b, s*l.2)]) = finAdj 𝔴+(evalIff3 a b (finAdj 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [finAdj]
  | cons l 𝔴 ih =>
    have h:evalIff3 a b (Finsupp.single l.2 l.1:toAffPt9 p m ι) = Finsupp.single l.2 (l.1 a • bVec b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, add112, ih, finsupp17, finsupp17, finsupp17, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show finAdj ([]:submSubfldSubfld2 p m ι) = 0 from rfl]
    abel
namespace SFModules
/-- 分类验证AtTopH -/
private theorem valErase (x:toAffPt9 p m ι) (t:ι → PFC p) :
    AtTopH p (X.valBd13 (derivW x)) (X.valBd13 ((x t, t) :: derivW (x.erase t))) := by
  classical
  by_cases ht:x t = 0
  · refine AtTopH.ofeqA fun D i => ?_
    rw [valEqGam, ht, gamEqOne2, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h:derivW (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [derivW, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, derivW]
    refine X.valBd47 (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
/-- 用ofeqA推出AtTopH -/
private theorem valBd92 (𝔴:submSubfldSubfld2 p m ι):AtTopH p (X.valBd13 𝔴) (X.valBd13 (derivW (finAdj 𝔴))) := by
  induction 𝔴 with
  | nil => exact AtTopH.ofeqA fun D i => by simp [finAdj, derivW]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.valErase (finAdj 𝔴) l.2)).smul fun D i => X.gam 0 l.1 D (l.2 i)
    refine ((AtTopH.ofeqA fun D i => X.valEqGam l 𝔴 D i).trans h).trans
      ((AtTopH.ofeqA fun D i => ?_).trans (X.valErase (finAdj (l :: 𝔴)) l.2).symm)
    rw [finsupp17, valEqGam, valEqGam, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, gam7, mul_smul]
/-- 验证群作用的AtTopH -/
theorem valBd147 {𝔴 mul1576:submSubfldSubfld2 p m ι} (h:finAdj 𝔴 = finAdj mul1576):AtTopH p (X.valBd13 𝔴) (X.valBd13 mul1576) :=
  (X.valBd92 𝔴).trans (h ▸ (X.valBd92 mul1576).symm)
/-- 取mvP10为X.sub11 (derivW x) -/
def mvP10 (x:toAffPt9 p m ι):ℕ → ι → sg17 (Ω.Sub Unit) := X.sub11 (derivW x)
/-- 取值为X.valBd13 (derivW x) -/
def pxA (x:toAffPt9 p m ι):ℕ → ι → Ω.F := X.valBd13 (derivW x)
/-- 验证群作用的AtTopH -/
theorem valBd35 (𝔴:submSubfldSubfld2 p m ι):AtTopH p (X.valBd13 𝔴) (X.pxA (finAdj 𝔴)) := X.valBd147 (xE44 _).symm
/-- 把X.pxA化为X.ζ -/
theorem evalE18 (D:ℕ) (i:ι):X.pxA (0:toAffPt9 p m ι) D i = X.ζ (eval2 (bVec 0)) := by
  simp [pxA, derivW, valEqEval]
/-- 改写验证AtTopH -/
theorem addGt32 (𝔴:submSubfldSubfld2 p m ι) (x:toAffPt9 p m ι):AtTopH p (fun D i => X.sub11 𝔴 D i • X.pxA x D i) (X.pxA (finAdj 𝔴+x)) :=
  (AtTopH.ofeqA fun D i => (X.valBd23 𝔴 (derivW x) D i).symm).trans (X.valBd147 (by rw [add112, xE44, xE44]))
/-- 化简验证AtTopH -/
theorem mvPGt5 (x y:toAffPt9 p m ι):AtTopH p (fun D i => X.mvP10 x D i • X.pxA y D i) (X.pxA (x+y)) := by
  simpa only [xE44, mvP10] using X.addGt32 (derivW x) y
/-- 推出X.mvP10 x D i•X.ζ N=X.ζ N -/
theorem mvP116 (x:toAffPt9 p m ι) (D:ℕ) (i:ι) {N:sr5 p m} (h:ModulesH N) (hN:N ≤ hyp 1 0) :
    X.mvP10 x D i • X.ζ N = X.ζ N := by
  rw [mvP10]
  induction derivW x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [gam22, mul_smul, ih, X.gam10 0 _ D _ h hN]
/-- 用外延性验证AtTopH -/
theorem sfGtMvP (w:VecPow p m):AtTopH p (X.pxA (Finsupp.single (1:ι → PFC p) w)) fun _ _ => (X.mvP3 w).up := by
  have h:finAdj [(w, (1:ι → PFC p))] = Finsupp.single 1 w := by simp [finAdj]
  refine (h ▸ (X.valBd35 [(w, 1)]).symm).trans (AtTopH.ofeqA fun D i => ?_)
  have h1:Units.mk0 (1:PFC p) one_ne_zero = 1 := Units.ext rfl
  rw [valEqGam, valEqEval]
  change X.gam 0 w D 1 • _ = _
  rw [gam, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.zModSubfldEq _ (eval59 _), aevalId3L, smEqErase, Finsupp.single_eq_same, one_smul]
  rfl
/-- 按定义得X.Over 𝒩 (X.pxA x D i) -/
theorem over11 {𝒩:Set (sr5 p m)} {W:sr5 p m} (hW: ∀ u ∈ W, eval2 (bVec 0+u.erase 0) ∈ 𝒩) (hH:hyp 1 0 ∈ 𝒩)
    {x:toAffPt9 p m ι} (h: ∀ t, x t ∈ W) (D:ℕ) (i:ι):X.Over 𝒩 (X.pxA x D i) := by
  refine X.over9 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact memMapSubfldEq hl' ▸ h l'.2
variable {a b:ℕ} (ha:a ≠ 0) (χ:monCol (ι → PFC p)) {y:toAffPt9 p m ι} (hy: ∀ t, y t a = 0)
include ha hy
/-- 用hl推出AtTopH -/
theorem torGt (r:ι → (PFC p)ˣ):AtTopH p (fun D i => sgSub ((X.nlA a).tor p D (r i)) • X.pxA (smA χ (bVec a)+y) D i)
    (X.pxA (smA (colId (fun i => (r i:PFC p))*χ) (bVec a)+y)) := by
  have c₁: ∀ D i, EraseNe (X.powBd16 (Finsupp.single 0 1+Finsupp.single a 1)) (X.mvP10 (smA χ (bVec a)) D i) :=
    X.powBd290 fun x hx l _ hl => by
      obtain rfl:l = a := by
        by_contra h
        exact hl (by rw [memMapSubfldEq hx, coeff20, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, smul_zero])
      simp [ha, ha.symm]
  have c₂: ∀ D i, EraseNe (X.nlA a) (X.mvP10 y D i) := X.powBd290 fun x hx l _ hl => by
    have h:l ≠ a := fun h => hl (by rw [memMapSubfldEq hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀:AtTopForall (X.nlA 0) p (X.pxA y) := X.valBd38 _
  have hMonAlg:AtTopForall (X.nlA a) p (X.pxA y) :=
    (AtTopForall.zeroStab fun _ _ => X.powBd24 (eval59 (bVec 0)) (evalSF2 _ 0)).monoMatGt c₂
  have fix: ∀ D i, sgSub ((X.nlA a).tor p D (r i)) • X.pxA y D i = X.pxA y D i := fun D i => by
    rw [pxA, valEqSupp, ← mul_smul, ← mvP10, ← (c₂ D i).tor2, mul_smul, nlA, powBdEqEval]
  have q₀ := (X.valBd38 (derivW (smA χ (bVec a)+y))).hcAnd (X.mvPGt5 _ y).symm
  have hPowBd21 := powBd167 ((powBd167 y₀ hMonAlg).monoMatGt c₁) (powBd180 q₀)
  rw [add_neg_cancel_comm] at hPowBd21
  have s₁ := ((powBdGt q₀ hPowBd21 r).smul fun D i => sgSub ((X.nlA 0).tor p D (r i))⁻¹).symm
  have s₂ := (powBdGt y₀ hMonAlg r).smul fun D i => sgSub ((X.nlA 0).tor p D (r i))⁻¹*X.mvP10 (smA χ (bVec a)) D i
  have s₃ := X.addGt32 ((derivW (smA χ (bVec a))).map fun x => (x.1, (fun i => (r i:PFC p))*x.2)) y
  rw [mulEqDom, xE44, ← colEqDom] at s₃
  refine ((X.mvPGt5 _ y).symm.smul _).trans (((AtTopH.ofeqA fun D i => ?_).trans s₁).trans
    (((AtTopH.ofeqA fun D i => ?_).trans s₂).trans ((AtTopH.ofeqA fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.mvP10 _ D i), ← (c₁ D i).tor2, mul_smul]
  · rw [map_mul, mul_smul (sgSub _) (sgSub _), ← X.torEqSF2, mul_smul _ (sgSub _)]
    exact congrArg _ (congrArg _ (fix D i))
/-- 用外延性验证AtTopH -/
theorem gamGt3 (hb:b ≠ 0) (hab:a ≠ b) (s:ι → PFC p) :
    AtTopH p (fun D i => X.gam a (bVec b) D (s i) • X.pxA (smA χ (bVec a)+y) D i)
      (X.pxA (smA χ (bVec a)+(smA (colId s*χ) (bVec b)+y))) := by
  classical
  let r:ι → (PFC p)ˣ := fun i => if h:s i = 0 then 1 else Units.mk0 _ h
  let ε:ι → PFC p := fun i => if s i = 0 then 0 else 1
  let g:ι → sg17 (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (sm42 a (bVec b))
  have hs:colId ε*colId (fun i => (r i:PFC p)) = colId s := by
    rw [colId, colId, MonoidAlgebra.single_mul_single, one_mul, colId]
    congr 1
    funext i
    by_cases h:s i = 0 <;> simp [ε, r, h]
  have hγ: ∀ D i, X.gam a (bVec b) D (s i) =
      (sgSub ((X.nlA a).tor p D (r i)))⁻¹*g i*sgSub ((X.nlA a).tor p D (r i)) := fun D i => by
    by_cases h:s i = 0 <;> simp [gam, r, g, h]
  have hy' := smEqZero2 hab (colId s*χ) hy
  set χ' := colId (fun i => (r i:PFC p))*χ with hχ'
  have hc:evalIff3 a b (smA χ' (bVec a)+y) = smA χ' (bVec b) := by
    ext1 t
    rw [evalIffEqSF, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, coeff20, coeff20, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.torGt ha χ hy r).smul fun _ i => g i
  have s₂ := X.valBd35 ((derivW (smA χ' (bVec a)+y)).flatMap fun l => [l, (l.1 a • bVec b, ε*l.2)])
  rw [flatEqEvalIff, xE44, hc, ← colEqDom, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((AtTopH.ofeqA fun D i => X.smEqValBd ha hb hab s _ D i).trans s₂)).trans (X.torGt ha χ hy' r).symm
  refine (AtTopH.ofeqA fun D i => ?_).trans ((s₃.smul fun D i => (sgSub ((X.nlA a).tor p D (r i)))⁻¹).trans
    (AtTopH.ofeqA fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
/-- 改写验证AtTopH -/
theorem gamGt4 (hb:b ≠ 0) (hab:a ≠ b) (s:ι → PFC p) :
    AtTopH p (fun D i => (X.gam a (bVec b) D (s i))⁻¹ • X.pxA (smA χ (bVec a)+y) D i)
      (X.pxA (smA χ (bVec a)+(smA (-(colId s*χ)) (bVec b)+y))) := by
  have hy' := smEqZero2 hab (-(colId s*χ)) hy
  have h := X.gamGt3 ha χ hy' hb hab s
  rw [submSubfldSubfldEq, add_neg_cancel_left (smA (colId s*χ) (bVec b)) y, ← submSubfldSubfldEq] at h
  exact (h.smul fun D i => (X.gam a (bVec b) D (s i))⁻¹).symm.trans (AtTopH.ofeqA fun D i => inv_smul_smul _ _)
end SFModules
end APF.PPM
end
end

/- P.M62968 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
section NameKind
/-- 按条件分段定义dNotAdj -/
private def dNotAdj (m i:ℕ):ℕ := if i ≤ m then i+2 else 1
/-- 用上确界定义derGtGt2 -/
private def derGtGt2 (p m:ℕ) (s:Finset ℕ):sr5 p m := ⨆ l ∈ s, isHomMap (ResGeo.column 1 l) (m+3-l)
/-- 由derGtGt2构造sr57 -/
private def sr57 (p m:ℕ):sr5 p m := derGtGt2 p m (Finset.Ico 2 (m+3))
omit [Fact p.Prime] in
/-- 推出(derGtGt2 p m s).FG -/
private theorem smFgSup (s:Finset ℕ):(derGtGt2 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _
omit [Fact p.Prime] in
/-- 验证变量支撑限制 -/
private theorem smFinsupp {s:Set ℕ} {l:ℕ} (h:l ∈ s) (c:ZMod (p^(m+1))) :
    c • (bVec l:VecPow p m) ∈ Finsupp.supported (ZMod (p^(m+1))) (ZMod (p^(m+1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)
omit [Fact p.Prime] in
/-- 用supported控制derGtGt2 -/
private theorem finsuppBd19 (s:Finset ℕ):derGtGt2 p m s ≤ Finsupp.supported _ _ (s:Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (smFinsupp (Finset.mem_coe.2 hl) _)
omit [Fact p.Prime] in
/-- 推出derGtGt2 p m s≤hyp 1 a -/
private theorem finsuppMemSuppLe {s:Finset ℕ} {a:ℕ} (h:a ∉ s):derGtGt2 p m s ≤ hyp 1 a := fun _ hvAux =>
  sgModIff.2 ((Finsupp.mem_supported' _ _).1 (finsuppBd19 s hvAux) a h)
omit [Fact p.Prime] in
/-- 化简得sr57 p m≤hyp 1 0 -/
private theorem srBd26:sr57 p m ≤ hyp 1 0 := finsuppMemSuppLe (by simp)
omit [Fact p.Prime] in
/-- 将derGtGt2化为并 -/
private theorem smSF13 {s:Finset ℕ} {a:ℕ} (h:a ∈ s) :
    derGtGt2 p m s = isHomMap (bVec a) (m+3-a) ⊔ derGtGt2 p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _
omit [Fact p.Prime] in
/-- 整数运算，把isHomMap化为eval2 -/
private theorem smEqEval {i:ℕ} (hi:i ≤ m+1) (a:VecPow p m):isHomMap a (m+3-(i+2)) = eval2 (p^i • a) := by
  rw [isHomMap, show m+1-(m+3-(i+2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
omit [Fact p.Prime] in
/-- 将primrecGtUnpair2化为并 -/
private theorem srEqEval (i a b:ℕ):(primrecGtUnpair2 i a b 0:sr5 p m) = eval2 (p^i • bVec a) ⊔ eval2 (p^(i+1) • bVec b) := by
  rw [primrecGtUnpair2, zero_smul, add_zero]
omit [Fact p.Prime] in
/-- 用supported控制primrecGtUnpair2 -/
private theorem srLeFinsupp (i a b:ℕ):(primrecGtUnpair2 i a b 0:sr5 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [srEqEval, ← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))), ← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (smFinsupp (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (smFinsupp (by simp) _))
omit [Fact p.Prime] in
/-- 整数运算，将sr57化为并 -/
private theorem srEqIco {i:ℕ} (hi:i ≤ m):sr57 p m = primrecGtUnpair2 i (dNotAdj m i) (dNotAdj m (i+1)) 0 ⊔
    derGtGt2 p m (((Finset.Ico 2 (m+3)).erase (dNotAdj m i)).erase (dNotAdj m (i+1))) := by
  rw [sr57, smSF13 (a := i+2) (by simp; omega), smEqEval (by omega), srEqEval, dNotAdj, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [dNotAdj, ite_eq_left (by omega), smSF13 (a := i+1+2) (by simp; omega), smEqEval (by omega)]
  · rw [dNotAdj, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p^(i+1))), ZMod.natCast_self, zero_smul, eval2, Submodule.span_zero_singleton,
      bot_sup_eq]
omit [Fact p.Prime] in
/-- 化简证(eval2 v) N不交 -/
private theorem disjointEval {v:VecPow p m} (hvAux:v 0 = 1) {N:sr5 p m} (hN:N ≤ hyp 1 0):Disjoint (eval2 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have:c = 0 := by simpa [hvAux] using sgModIff.1 (hN hw')
  rw [this, zero_smul]
omit [Fact p.Prime] in
/-- 化简得eval2 (v+w)⊔N=eval2 v⊔N -/
private theorem eval39 {v w:VecPow p m} {N:sr5 p m} (hw:w ∈ N):eval2 (v+w) ⊔ N = eval2 v ⊔ N := by
  have key: ∀ {v w:VecPow p m}, w ∈ N → eval2 (v+w) ⊔ N ≤ eval2 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v+w) (N.neg_mem hw)
/-- 化简证smA为零 -/
private theorem smEqZero6 {a b:ℕ} (h:a ≠ b) (χ:monCol (ι → PFC p)) (t:ι → PFC p) :
    smA χ (bVec b:VecPow p m) t a = 0 := by
  simp [smA, Finsupp.single_eq_of_ne h]
end NameKind
namespace SFModules
/-- 验证维特扩张的AtTopH -/
def sgAut (N:sr5 p m) (x:toAffPt9 p m ι):Prop :=
  AtTopH p (fun D i => (APF.RMA.box (X.pxA x D i) (X.ζ N))) fun _ _ => (APF.RMA.box (X.ζ (eval2 (bVec 0))) (X.ζ N))
variable {X} {N:sr5 p m} {x y:toAffPt9 p m ι}
/-- 改写验证X.sgAut -/
theorem sgAut.aevalIff:X.sgAut N (0:toAffPt9 p m ι) := AtTopH.ofeqA fun D i => by rw [evalE18]
/-- 改写验证AtTopH -/
private theorem sgAut.shift (h:ModulesH N) (hN:N ≤ hyp 1 0) (hx:X.sgAut N x) (y:toAffPt9 p m ι) :
    AtTopH p (fun D i => (APF.RMA.box (X.pxA (y+x) D i) (X.ζ N))) fun D i => (APF.RMA.box (X.pxA y D i) (X.ζ N)) := by
  have e: ∀ z:toAffPt9 p m ι, AtTopH p (fun D i => X.mvP10 y D i • (APF.RMA.box (X.pxA z D i) (X.ζ N)))
      fun D i => (APF.RMA.box (X.pxA (y+z) D i) (X.ζ N)) := fun z =>
    (AtTopH.ofeqA fun D i => by rw [sg17.boxE, X.mvP116 y D i h hN]).trans ((X.mvPGt5 y z).box (.reflA _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((AtTopH.smul _ (AtTopH.trans hx sgAut.aevalIff.symm)).trans e₀)
/-- 维特扩张中有X.sgAut N (x+y) -/
theorem sgAut.add (h:ModulesH N) (hN:N ≤ hyp 1 0) (hx:X.sgAut N x) (hy:X.sgAut N y):X.sgAut N (x+y) :=
  (hy.shift h hN x).trans hx
/-- 改写得X.sgAut N (-x) -/
theorem sgAut.exAlgClos (h:ModulesH N) (hN:N ≤ hyp 1 0) (hx:X.sgAut N x):X.sgAut N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel x] at e
  exact e.symm.trans sgAut.aevalIff
set_option maxHeartbeats 700000 in
/-- 逐点得X.sgAut N y -/
private theorem sgAut.cancel (h:ModulesH N) (hN:N ≤ hyp 1 0) (hx:X.sgAut N x)
    (hxy:X.sgAut N (x + -y)):X.sgAut N y := by
  have eq : x + -(x + -y) = y := by
    apply Finsupp.ext
    intro t
    apply Finsupp.ext
    intro i
    simp only [Finsupp.add_apply, Finsupp.neg_apply]
    abel
  exact Eq.mp (congrArg (X.sgAut N) eq) (hx.add h hN (hxy.exAlgClos h hN))
variable (X)
/-- 用mem_sup_left推出X.sgAut -/
private theorem srSF2:X.sgAut (sr57 p m) (smA (1:monCol (ι → PFC p)) (bVec (dNotAdj m 0))) := by
  have one:smA (1:monCol (ι → PFC p)) (bVec (dNotAdj m 0):VecPow p m) = Finsupp.single 1 (bVec 2) := by
    simpa [colId, dNotAdj, MonoidAlgebra.one_def] using colEqFinsupp (p := p) (m := m) (ι := ι) 1 1 (bVec 2)
  have mem:(bVec 2:VecPow p m) ∈ sr57 p m := by
    rw [sr57, smSF13 (a := 0+2) (by simp), smEqEval (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum: ∀ v:VecPow p m, v 0 = 1 → (APF.RMA.box (X.ζ (eval2 v)) (X.ζ (sr57 p m))) = X.ζ (eval2 v ⊔ sr57 p m) := fun _ hvAux =>
    (X.eval11 (.inl (Submodule.fg_span_singleton _)) (.inl (smFgSup _)) (disjointEval hvAux srBd26)).symm
  rw [sgAut, one]
  refine ((X.sfGtMvP _).box (.reflA _)).trans (.ofeqA fun _ _ => ?_)
  change (APF.RMA.box (X.ζ (eval2 (bVec 0+(bVec 2).erase 0))) _) = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), eval39 mem]
section Step
variable {a b:ℕ} (s t:ι → PFC p)
variable (a b) in
/-- 用逆元定义castGtNe -/
private def castGtNe (D:ℕ) (x:ι):sg17 (Ω.Sub Unit) :=
  (X.gam a (bVec b) D (t x))⁻¹*X.gam a (bVec b) D (s x+t x)*(X.gam a (bVec b) D (s x))⁻¹
/-- 将数乘写作X.ζ值 -/
private theorem gamSubmSubfldEq (D:ℕ) (x:ι) (h:ModulesH N) (hN:N ≤ hyp 1 a):X.castGtNe a b s t D x • X.ζ N = X.ζ N := by
  have inv: ∀ r, (X.gam a (bVec b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.gam10 _ _ _ _ h hN).symm
  rw [castGtNe, mul_smul, mul_smul, inv, X.gam10 _ _ _ _ h hN, inv]
/-- 由同余性验证AtTopH -/
private theorem submSubfldGt2 (ha:a ≠ 0) (hb:b ≠ 0) (hab:a ≠ b) (χ:monCol (ι → PFC p)) :
    AtTopH p (fun D x => X.castGtNe a b s t D x • X.pxA (smA χ (bVec a)) D x)
      (X.pxA (smA χ (bVec a) + -smA (χ*mat73 s t) (bVec b))) := by
  have off: ∀ (χ':monCol (ι → PFC p)) {y:toAffPt9 p m ι}, (∀ r, y r a = 0) → ∀ r, (smA χ' (bVec b)+y:toAffPt9 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, smEqZero6 hab, hy, add_zero]
  have h₀: ∀ r, (0:toAffPt9 p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.gamGt4 ha χ h₀ hb hab s
  have h₂ := X.gamGt3 ha χ (off (-(colId s*χ)) h₀) hb hab (s+t)
  have h₃ := X.gamGt4 ha χ (off (colId (s+t)*χ) (off (-(colId s*χ)) h₀)) hb hab t
  have e:smA (-(colId t*χ)) (bVec b)+(smA (colId (s+t)*χ) (bVec b)+(smA (-(colId s*χ)) (bVec b)+0)) =
      -smA (χ*mat73 s t) (bVec b:VecPow p m) := by
    rw [add_zero, ← add37, ← add37, ← submSubfldSubfldEq, mat73]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (smA χ (bVec a))] at h₁
  exact (AtTopH.ofeqA fun D x => by rw [castGtNe, mul_smul, mul_smul]; rfl).trans
    ((AtTopH.smul _ ((AtTopH.smul _ h₁).trans h₂)).trans h₃)
set_option maxHeartbeats 800000 in
/-- 用cancel推出X.sgAut -/
private theorem matSmSF2 (ha:a ≠ 0) (hb:b ≠ 0) (hab:a ≠ b) (h:ModulesH N) (hN:N ≤ hyp 1 0)
    (rel:AtTopH p (fun D x => X.castGtNe a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ:monCol (ι → PFC p)}
    (hχ:X.sgAut N (smA χ (bVec a))):X.sgAut N (smA (χ*mat73 s t) (bVec b)) := by
  have hZImpl:eval2 (bVec 0:VecPow p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (Finsupp.single_eq_of_ne ha))
  have exMatFull:X.sgAut N (smA χ (bVec a) + -smA (χ*mat73 s t) (bVec b)) := by
    refine ((X.submSubfldGt2 s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (AtTopH.ofeqA fun D x => (sg17.boxE _ _ _).symm).trans ((AtTopH.smul _ hχ).trans ?_)
    refine (AtTopH.ofeqA fun D x => ?_).trans ((AtTopH.reflA _).box rel)
    rw [sg17.boxE, X.gamSubmSubfldEq s t D x (.inl (Submodule.fg_span_singleton _)) hZImpl]
  exact hχ.cancel h hN exMatFull
/-- 由单调性验证AtTopH -/
private theorem srGt17 {i:ℕ} (hi:i ≤ m) (hst: ∀ x, s x+t x ≠ 0) :
    AtTopH p (fun D x => X.castGtNe (dNotAdj m i) (dNotAdj m (i+1)) s t D x • X.ζ (sr57 p m)) fun _ _ => X.ζ (sr57 p m) := by
  have ne:dNotAdj m i ≠ dNotAdj m (i+1) := by unfold dNotAdj; split_ifs <;> omega
  have fg:(primrecGtUnpair2 i (dNotAdj m i) (dNotAdj m (i+1)) 0:sr5 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [srEqIco hi, X.eval11 (.inl fg) (.inl (smFgSup _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (srLeFinsupp _ _ _) (finsuppBd19 _))]
  refine (AtTopH.ofeqA fun D x => ?_).trans ((X.gamGt2 hi ne s t hst).box (.reflA _))
  rw [sg17.boxE, X.gamSubmSubfldEq s t D x (.inl (smFgSup _)) (finsuppMemSuppLe (by simp)), castGtNe]
end Step
/-- 用srSF2推出X.sgAut -/
private theorem srRange (s t:ℕ → ι → PFC p) (h: ∀ j x, s j x+t j x ≠ 0) {i:ℕ} (hi:i ≤ m+1) :
    X.sgAut (sr57 p m) (smA (∏ j ∈ Finset.range i, mat73 (s j) (t j)) (bVec (dNotAdj m i))) := by
  induction i with
  | zero => exact X.srSF2
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.matSmSF2 _ _ ?_ ?_ ?_ (.inl (smFgSup _)) srBd26 (X.srGt17 _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold dNotAdj; split_ifs <;> omega
/-- 化简得X.sgAut⊥(smA χ (bVec 1)) -/
private theorem smSF39 {χ:monCol (ι → PFC p)} (h:X.sgAut (sr57 p m) (smA χ (bVec 1))):X.sgAut ⊥ (smA χ (bVec 1)) := by
  have line: ∀ l, l ≠ 0 → ∀ u ∈ hyp (1:stabPow p m) l, RkH 1 l (eval2 (bVec 0+u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, sgModIff.1 hu]))⟩
  refine AtTopH.box ?_ (.reflA _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => indEmpty 1 (Finset.Ico 2 (m+3)) (j := fun l => m+3-l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂:2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.over11 (𝒩 := {N | RkH 1 l N}) (line l (by omega)) (.inr ⟨filterNeTop 1 0, sgModIff.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => sgModIff.2 (smEqZero6 (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))
/-- 用smSF39推出X.sgAut -/
theorem matSmSF (s t:Fin (m+1) → ι → PFC p) (h: ∀ j i, s j i+t j i ≠ 0) :
    X.sgAut ⊥ (smA (∏ j, mat73 (s j) (t j)) (bVec 1)) := by
  have e := X.srRange (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, dNotAdj, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.smSF39 e
/-- 用matSmSF推出AtTopH -/
theorem smSF15 {χ χ':monCol (ι → PFC p)} (h:χ-χ' ∈ colLeSpan (ι → PFC p)^(m+1)) :
    AtTopH p (X.pxA (smA χ (bVec 1))) (X.pxA (smA χ' (bVec 1))) := by
  have adm:ModulesH (⊥ : sr5 p m) := .inl Submodule.fg_bot
  have fx:X.sgAut ⊥ (smA (χ-χ') (bVec 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.sgAut ⊥ (smA ψ (bVec 1))) ?_ ?_ ?_ ?_ (addEqMat3 m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.matSmSF s t hst
    · rw [srMvPS3]; exact sgAut.aevalIff
    · intro ψ ψ' _ _ hψ hψ'
      rw [add37]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [submSubfldSubfldEq]; exact hψ.exAlgClos adm bot_le
  have e := fx.shift adm bot_le (smA χ' (bVec 1))
  rw [← add37, add_sub_cancel, X.bGt.bot] at e
  simpa only [boxEqTop] using e
end SFModules
end APF.PPM
end
end
