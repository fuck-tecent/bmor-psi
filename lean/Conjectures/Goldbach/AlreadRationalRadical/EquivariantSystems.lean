import Conjectures.Goldbach.AlreadRationalRadical.GradedRankComparisons
import Conjectures.Goldbach.AlreadRationalRadical.GeodesicRankLimits

/-! 在子模系统上构造保持秩的群作用，并考察其在生成系统中的延拓。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M64284 -/
section
open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace APF.ResGeo.Top
open RMA
variable {K:Type} [Field K] {M N:FMS.{0} K} {c:FMS.LaxHom M N} {V':N.F}
section Shift
variable {V:M.F} (h:FMS.TopSuccLe c V V')
include h
/-- 推出cPair (c.mapF x) V'=-cPair x V -/
theorem mat731 (x:M.F):cPair (c.mapF x) V' = -cPair x V := by
  linarith [(h.topA.sEqStep _).1 (h.comapBdL x), h.lowE x]
/-- 改写证配对将box分解为和 -/
theorem matEqMin2 (x y:M.F):cPair (c.mapF x) (APF.RMA.box (c.mapF y) V') = cPair (c.mapF x) (c.mapF y)-cPair x V := by
  rw [h.topA.symm.matBd (h.comapBdL y).symm (h.comapBdL x).symm, mat731 h, sub_eq_add_neg]
/-- V'换成V不改变半径 -/
theorem matIdTopEq:radius V' = radius V := (mat21 h.topA).1.trans (matWithEq c V)
/-- 拆配对并提取半径平方 -/
theorem matEqMin3 (x y:M.F) :
    cPair (APF.RMA.box (c.mapF x) V') (APF.RMA.box (c.mapF y) V') = cPair (c.mapF x) (c.mapF y)-cPair x V-cPair y V+radius V^2 := by
  have low := h.topA.symm.stepA (h.comapBdL x).symm h.topA.symm.constSmul
  rw [h.topA.symm.matBd (h.comapBdL y).symm low, matE, matEqMin2 h, matE _ V', boxMidEqL, pow79, matIdTopEq h,
    matE V', mat731 h, matE]
  ring
/-- 构造L2F.IsOpp所需见证 -/
theorem topStep2 {n n' x:M.F} (ho:L2F.IsOpp n n') (hV:L2F.stepCan n n' V) (hx:L2F.stepCan n n' x) :
    L2F.IsOpp (c.mapF n) (c.mapF n') ∧ L2F.stepCan (c.mapF n) (c.mapF n') (APF.RMA.box (c.mapF x) V') := by
  obtain ⟨topA, -, comapBd⟩ := topDist h ho hV
  exact ⟨topA, topA.stepA (mat36 c topA hx).1 comapBd⟩
end Shift
variable {p:ℕ} [Fact p.Prime] {a:Action (evGL p) M} {Q:SubFlag a} (hQ:Q.AtTopHQ) {E B B' C:smSMon p}
  [FiniteDimensional (ZMod p) E] (h:FMS.TopSuccLe c (suppLeUniv Q E) V') {u v:FpSpace p} {φ ψ:FpDual p}
include hQ h
/-- 用秩计算半径平方 -/
theorem powEqRk2 (le:B ≤ E) :
    radius (APF.RMA.box (c.mapF (suppLeUniv Q B)) V')^2 = sNeMass Q*(finrank (ZMod p) E-finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← matEqPow, matEqMin3 h, matEqPow, matWithEq, powEqRk3 hQ, powEqRk3 hQ, matEqRk2 hQ le]
  ring
/-- 用cPair控制积 -/
theorem rkLeMat2 (le:B ≤ E) (le':B' ≤ E) (hC:C ≤ B) (hC':C ≤ B') :
    sNeMass Q*(finrank (ZMod p) C-finrank (ZMod p) B-finrank (ZMod p) B'+finrank (ZMod p) E) ≤
      cPair (APF.RMA.box (c.mapF (suppLeUniv Q B)) V') (APF.RMA.box (c.mapF (suppLeUniv Q B')) V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [matEqMin3 h, powEqRk3 hQ, matEqRk2 hQ le, matEqRk2 hQ le']
  linarith [rkLeMat hQ hC hC', matBd10 c (suppLeUniv Q B) (suppLeUniv Q B')]
/-- 改写证cPair非负 -/
theorem matNonneg41 (le:B ≤ E) (hu:u ∈ B) (u0:u ≠ 0):0 ≤ cPair (c.mapF (Q.F u)) (APF.RMA.box (c.mapF (suppLeUniv Q B)) V') := by
  have := finiteDimensional_of_le le
  have sub:evNIdl u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [matEqMin2 h, ← finModEq2 hQ u0, matEqRk2 hQ (sub.trans le), ← matEqRk2 hQ sub]
  exact sub_nonneg.2 (matBd10 c _ _)
/-- 用topA推出L2F.IsOpp -/
theorem atTopLow2 (hu:u ∈ E) (hφ:φ u ≠ 0) :
    L2F.IsOpp (c.mapF (Q.F u)) (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker φ))) V') := by
  have out:u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum:(APF.RMA.box (Q.F u) (suppLeUniv Q (E ⊓ LinearMap.ker φ))) = suppLeUniv Q E := by rw [← epsilonIsomorphicEq hQ out, linEqB hu hφ]
  have zModIdentity:c.mapF (suppLeUniv Q E) = (APF.RMA.box (c.mapF (Q.F u)) (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker φ)))) := by
    have u0 := dNeZero out
    have sub:evNIdl u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine L2F.lipschitzMatEq _ _ _ (h.dist6 ?_)
    rw [sum, ← finModEq2 hQ u0, matEqPow, matE _ (suppLeUniv Q (evNIdl u)), matE (suppLeUniv Q E), powEqRk3 hQ,
      matEqRk2 hQ sub, matEqRk2 hQ inf_le_left, finrank_span_singleton u0, rk14 hu hφ]
    push_cast
    ring
  rw [L2F.IsOpp, ← h.topA.symm.elimShiftEq (h.comapBdL _).symm (h.comapBdL _).symm, ← zModIdentity]
  exact h.topA
/-- 构造cPair所需见证 -/
theorem mat283 (hu:u ∈ E) (hvAux:v ∈ E) (u0:u ≠ 0) (h₀:ψ u = 0) (h₁:ψ v ≠ 0) :
    cPair (c.mapF (Q.F u)) (c.mapF (Q.F v)) = 0 ∧
      cPair (c.mapF (Q.F u)) (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker ψ))) V') = 0 := by
  have h₂ := (atTopLow2 hQ h hvAux h₁).matNonpos (c.mapF (Q.F u))
  have h₃ := matNonneg41 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (valNonneg95 Q u0 fun e => h₁ (by rw [e, map_zero])).trans (matBd10 c _ (Q.F v))
  constructor <;> linarith
/-- 构造cPair所需见证 -/
theorem matEqMap3 (hu:u ∈ E) (hvAux:v ∈ E) (hφ:φ u ≠ 0) (h₀:ψ u = 0) (h₁:ψ v ≠ 0) :
    cPair (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker φ))) V') (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker ψ))) V') = 0 ∧
      (APF.RMA.box (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker φ))) V') (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker ψ))) V')) =
        (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ))) V') := by
  have d₁ := rk14 hu hφ
  have d₂ := rk14 hvAux h₁
  have d₃ := rk14 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁:E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂:E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃:E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := rkLeMat2 hQ h inf_le_left inf_le_left l₁ l₂
  have le := (atTopLow2 hQ h hu hφ).matNonpos (APF.RMA.box (c.mapF (suppLeUniv Q (E ⊓ LinearMap.ker ψ))) V')
  rw [matE, (mat283 hQ h hu hvAux (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, matE] at le
  have n₁ := powEqRk2 hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := powEqRk2 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := powEqRk2 hQ h l₃
  have p₁ := rkLeMat2 hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := rkLeMat2 hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E:ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ):ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ):ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ):ℝ) = m₃ at *
  obtain rfl:m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (wId (le_of_sq_le_sq ?_ (valNN _)) ?_).symm⟩ <;> rw [powEqMat (APF.RMA.box _ V'), zero] <;> linarith
end APF.ResGeo.Top
end
end

/- P.M45690 -/
section
open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace APF.ResGeo.Top
open RMA
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
/-- 使app与U.idlInc相等 -/
theorem filterEqInc {I:Type} {𝒰:Ultrafilter I} {P:I → FMS.{0} K} {N:FMS.{0} K} (U:FMS.UFProd 𝒰 P N)
    {Γ:Type} [Group Γ] (H:I → Subgroup Γ) (hH: ∀ g, ∀ᶠ i in (𝒰:Filter I), g ∈ H i)
    (b: ∀ i, Action (H i) (P i)): ∃ (B:FMS.AppD Γ N) (π:Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰:Filter I), (π g i:Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.idlInc S) = U.idlInc fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.subEqApp fun i => ⟨(b i).toAction, (b i).rank_hom_app⟩
  let π:Γ → ∀ i, H i := fun g i => if h:g ∈ H i then ⟨g, h⟩ else 1
  have hπ: ∀ g, ∀ᶠ i in (𝒰:Filter I), (π g i:Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ: ∀ {σ τ: ∀ i, H i}, (∀ᶠ i in (𝒰:Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surjComap S
    rw [hB, hB]
    exact U.clsE (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.logAbs (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g*g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])
/-- TowerConstsAux含N及c -/
structure TowerConstsAux (O:FamInter K (evGL p)) (Q:SubFlag O.a) where
  N:ℕ → FMS.{0} K
  c: ∀ n, FMS.LaxHom O.M (N n)
  V': ∀ n, (N n).F
  filter3: ∀ n, FMS.TopSuccLe (c n) (suppLeUniv Q (A p n)) (V' n)
  Ω:FamInter K (evGL p)
  U:FMS.UFProd (hyperfilter ℕ) N Ω.M
  zMod_5: ∀ g ι [Fintype ι] (S:O.M.Sub ι),
    (U.valPolyLe c).app ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.valPolyLe c).app ι S)
  hHyperfilterGt: ∀ g (x:ℕ → O.M.F), (L2F.FilterDist (hyperfilter ℕ) fun n => (APF.RMA.box ((c n).mapF (x n)) (V' n))) →
    Ω.a.smul g (U.mvPIffHyperfilter fun n => (APF.RMA.box ((c n).mapF (x n)) (V' n))) = U.mvPIffHyperfilter fun n => (APF.RMA.box ((c n).mapF (O.a.smul g (x n))) (V' n))
variable {O:FamInter K (evGL p)} {Q:SubFlag O.a}
/-- 最终有s n -/
private theorem signE {s:ℕ → Prop} (h: ∀ᶠ n in atTop, s n): ∀ᶠ n in (hyperfilter ℕ:Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h
/-- 逐点证TowerConstsAux非空 -/
theorem exWittTruncate (hQ:Q.AtTopHQ):Nonempty (TowerConstsAux O Q) := by
  choose O' c V' filter3 fix using fun n => exZFix (O.rkBd (adjLeSm (A p n)).subtype) (suppLeUniv Q (A p n))
    fun g => (toLinMap3 hQ g.1 _).trans (congrArg _ (toLinEqB g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := FMS.subGt (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := filterEqInc U _ (fun g => signE (gMem12 g)) fun n => (O' n).a
  have zMod_5: ∀ g, ∀ᶠ n in (hyperfilter ℕ:Filter ℕ), ∀ (ι:Type) [Fintype ι] (S:O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).app ι S) = (c n).app ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).zMod_5 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).app ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).toLaxHom
    V' := V'
    filter3 := filter3
    Ω := ⟨Ω, ⟨B.toAction, B.logAbs⟩, (U.valPolyLe fun n => (c n).toLaxHom).eNNRealLeMetric.trans O.one⟩
    U := U
    zMod_5 := fun g ι _ S => ((hB g ι _).trans (U.clsE ((zMod_5 g).mono fun n hn => hn ι S))).symm
    hHyperfilterGt := fun g x hx => ?_ }⟩
  refine (U.srcEqLim (b := B) (fun n => (O' n).a.rank_hom_app (π g n)) (hB g Unit) hx).trans ?_
  refine (U.sub35 Unit).limsupMonoEq ((zMod_5 g).mono fun n hn => ?_)
  rw [FMS.coneE]
  exact congrArg₂ _ (L2F.ext (funext fun t => hn Unit _)) (fix n (π g n))
namespace TowerConstsAux
variable (T:TowerConstsAux O Q)
/-- 组合ZCom数据得到d -/
def d:ZCom O.a T.Ω.a := ⟨T.U.valPolyLe T.c, T.zMod_5⟩
/-- 由APF.RMA.box构造low -/
def low (φ:FpDual p) (n:ℕ):(T.N n).F := (APF.RMA.box ((T.c n).mapF (suppLeUniv Q (A p n ⊓ LinearMap.ker φ))) (T.V' n))
/-- 定义H -/
def H (φ:FpDual p):T.Ω.M.F := T.U.mvPIffHyperfilter (T.low φ)
/-- 核验塔常数中的lmIff -/
theorem appGtHyperfilterGt (x:O.M.F):T.d.lmIff x = T.U.mvPIffHyperfilter fun n => (T.c n).mapF x := T.U.appGt T.c x
/-- 由单调性证cPair为零 -/
private theorem matEqZero123 {x y: ∀ n, (T.N n).F} (hx:L2F.FilterDist (hyperfilter ℕ) x) (hy:L2F.FilterDist (hyperfilter ℕ) y)
    (h: ∀ᶠ n in atTop, cPair (x n) (y n) = 0):cPair (T.U.mvPIffHyperfilter x) (T.U.mvPIffHyperfilter y) = 0 :=
  tendsto_nhds_unique ((T.U.sub35 Unit).tendstoGtLim hx hy) (tendsto_const_nhds.congr' (signE (h.mono fun _ => .symm)))
variable (hQ:Q.AtTopHQ) {u v:FpSpace p} {φ ψ:FpDual p}
include hQ
/-- 由单调性证明atTopLow2 -/
theorem atTopLow2 (h:φ u ≠ 0): ∀ᶠ n in atTop, L2F.IsOpp ((T.c n).mapF (Q.F u)) (T.low φ n) :=
  (vMem12 u).mono fun n hn => Top.atTopLow2 hQ (T.filter3 n) hn h
/-- 用boxLim推出L2F.FilterDist -/
theorem hyperfilterLow (h:φ ≠ 0):L2F.FilterDist (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .boxLim (signE ((T.atTopLow2 hQ hu).mono fun n hn => by rw [hn.castGtNeSec, matAntisymmEq2]))
/-- 改写验证L2F.IsOpp -/
theorem topA (h:φ u ≠ 0):L2F.IsOpp (T.d.lmIff (Q.F u)) (T.H φ) := by
  have lamGt := T.hyperfilterLow hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [L2F.IsOpp, appGtHyperfilterGt, H, ← ((T.U.sub35 Unit).limE (FMS.UFProd.ofForallGt T.c _) lamGt).2,
    (T.U.sub35 Unit).limsupMonoEq (y := fun _ => L2F.const 0) (signE (T.atTopLow2 hQ h)),
    ((T.U.sub35 Unit).const4 0).2, L2F.const2]
/-- 构造cPair所需见证 -/
theorem mat283 (u0:u ≠ 0) (h₀:ψ u = 0) (h₁:ψ v ≠ 0) :
    cPair (T.d.lmIff (Q.F u)) (T.d.lmIff (Q.F v)) = 0 ∧ cPair (T.d.lmIff (Q.F u)) (T.H ψ) = 0 := by
  have level := ((vMem12 u).and (vMem12 v)).mono fun n hn =>
    Top.mat283 hQ (T.filter3 n) hn.1 hn.2 u0 h₀ h₁
  rw [appGtHyperfilterGt, appGtHyperfilterGt]
  exact ⟨T.matEqZero123 (FMS.UFProd.ofForallGt T.c _) (FMS.UFProd.ofForallGt T.c _) (level.mono fun _ => And.left),
    T.matEqZero123 (FMS.UFProd.ofForallGt T.c _) (T.hyperfilterLow hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
/-- 构造cPair所需见证 -/
theorem matEqMap3 (hφ:φ u ≠ 0) (h₀:ψ u = 0) (h₁:ψ v ≠ 0):cPair (T.H φ) (T.H ψ) = 0 ∧ (APF.RMA.box (T.H φ) (T.H ψ)) =
    T.U.mvPIffHyperfilter fun n => (APF.RMA.box ((T.c n).mapF (suppLeUniv Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ))) (T.V' n)) := by
  have level := ((vMem12 u).and (vMem12 v)).mono fun n hn =>
    Top.matEqMap3 hQ (T.filter3 n) hn.1 hn.2 hφ h₀ h₁
  have lamGt := T.hyperfilterLow hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have hHyperfilterLow := T.hyperfilterLow hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.matEqZero123 lamGt hHyperfilterLow (level.mono fun _ => And.left), ((T.U.sub35 Unit).limE lamGt hHyperfilterLow).2.symm.trans
    ((T.U.sub35 Unit).limsupMonoEq (signE (level.mono fun _ => And.right)))⟩
/-- 把数乘化为T.H -/
theorem hyperfilterSignEq (g:evGL p) (h:φ ≠ 0):T.Ω.a.smul g (T.H φ) = T.H (toLinOnePt g φ) := by
  refine (T.hHyperfilterGt g _ (T.hyperfilterLow hQ h)).trans ((T.U.sub35 Unit).limsupMonoEq (signE ?_))
  filter_upwards [gMem12 g] with n hn
  rw [toLinMap3 hQ, linMap2 hn, low]
/-- 改写证lmIff与box换序 -/
theorem matLeEq (u0:u ≠ 0) (h₀:ψ u = 0) (h₁:ψ v ≠ 0) :
    T.d.lmIff (APF.RMA.box (Q.F u) (Q.F v)) = (APF.RMA.box (T.d.lmIff (Q.F u)) (T.d.lmIff (Q.F v))) :=
  antisymmBdEq _ ((T.mat283 hQ u0 h₀ h₁).1.trans_le (valNonneg95 Q u0 fun e => h₁ (by rw [e, map_zero])))
/-- 用外延性验证IsPtModel -/
theorem smulEqLowGt:IsPtModel T.Ω.a (fun v => T.d.lmIff (Q.F v)) T.H where
  smul_F g v hvAux := by rw [← T.d.zModEq, Q.subgroupZMod_4 g v hvAux]
  smul_H g φ hφ := T.hyperfilterSignEq hQ g hφ.1
  F_smul c v hc := by rw [Q.smulEq c v hc]
  H_smul c φ hc := congrArg T.U.mvPIffHyperfilter (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (matAntisymmEq _ _).trans Q.mean
  antipodal := T.topA hQ (by simp)
  pairFF0 := (T.mat283 hQ (ψ := coordFn p 1) (valNeZero3 0) (by simp) (by simp)).1
  conePairing_F_H_eq_zero := (T.mat283 hQ (v := e p 1) (valNeZero3 0) (by simp) (by simp)).2
  conePairing_H_H_eq_zero := (T.matEqMap3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  box_F_add_self_left := by
    have ne:e p 0+e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
    rw [← T.matLeEq hQ (ψ := coordFn p 1-coordFn p 0) ne (by simp) (by simp),
      ← T.matLeEq hQ (ψ := coordFn p 1) (valNeZero3 0) (by simp) (by simp), Q.add9]
  box_H_add_self_left := by
    rw [(T.matEqMap3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.matEqMap3 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.mvPIffHyperfilter (funext fun n => congrArg (fun B => (APF.RMA.box ((T.c n).mapF (suppLeUniv Q B)) (T.V' n))) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]
/-- 由同余性传递L2F.IsOpp条件 -/
theorem comapBdL {n n':O.M.F} (ho:L2F.IsOpp n n') (hk: ∀ i, L2F.stepCan n n' (Q.F (e p i))) :
    L2F.IsOpp (T.d.lmIff n) (T.d.lmIff n') ∧ ∀ i, L2F.stepCan (T.d.lmIff n) (T.d.lmIff n') (T.H (coordFn p i)) := by
  have level := fun i m => topStep2 (T.filter3 m) ho (coord8 hQ ho hk _)
    (coord7 (p := p) (Finset.range m) i ▸ coord8 hQ ho hk _)
  have topA:L2F.IsOpp (T.d.lmIff n) (T.d.lmIff n') := T.U.mat124 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨topA, fun i => (topA.sEqStep _).2 ?_⟩
  have lamGt := T.hyperfilterLow hQ (evMono i).1
  have lim := ((T.U.sub35 Unit).tendstoGtLim lamGt (FMS.UFProd.ofForallGt T.c n)).add
    ((T.U.sub35 Unit).tendstoGtLim lamGt (FMS.UFProd.ofForallGt T.c n'))
  rw [appGtHyperfilterGt, appGtHyperfilterGt]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.sEqStep _).1 (level i m).2).symm)
end TowerConstsAux
/-- 选取O满足d.NullH -/
theorem exNull3 (O:FamInter K (evGL p)) (Q:SubFlag O.a) (hQ:Q.AtTopHQ) :
    ∃ (O':FamInter K (evGL p)) (d:ZCom O.a O'.a) (P:PHM O'.a), (∀ v ≠ 0, P.F v = d.lmIff (Q.F v)) ∧
      ∀ G:PHM O.a, Q.AtTopH3 G → ∃ G':PHM O'.a, d.NullH G G' ∧ PHM.Compatible G' P := by
  obtain ⟨T⟩ := exWittTruncate hQ
  refine ⟨T.Ω, T.d, (T.smulEqLowGt hQ).toModel, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨topA, comapBd⟩ := T.comapBdL hQ G.antipodal (eqNeFix hG)
  have hTop27 := fun i => (mat36 T.d.toLaxHom topA (eqNeFix hG i)).1
  exact ⟨G.map T.d topA, PHM.null6 T.d topA, PHM.Compatible.symm ⟨hTop27 0, comapBd 0, hTop27 1, comapBd 1⟩⟩
end APF.ResGeo.Top
end
end

/- P.M30878 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
open PHM
/-- 选取O满足d.NullH -/
theorem SubFlag.exNull3 (O:FamInter K (evGL p)) (Q:SubFlag O.a) (hQ:Q.AtTopHQ) :
    ∃ (O':FamInter K (evGL p)) (d:ZCom O.a O'.a) (P:PHM O'.a), (∀ v ≠ 0, P.F v = d.lmIff (Q.F v)) ∧
      ∀ G:PHM O.a, Q.AtTopH3 G → ∃ G':PHM O'.a, d.NullH G G' ∧ Compatible G' P :=
  Top.exNull3 O Q hQ
end APF.ResGeo
end
end

/- P.M43612 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectSrc
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open PHM PerfectInf
/-- 化简得0≤cPair y x -/
theorem matNonneg11 {L:Type*} [CRL L] {x y:L2F L} (hx:x.mom1 = 0)
    (h: ∀ t, 0 ≤ cPair (L2F.ofLatEl (y.step t)) x):0 ≤ cPair y x := by
  rw [L2F.integrableEqStep]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t
/-- 选取Q实现Q'.F v等式 -/
theorem exSmulEqMean (Q:SubFlag a) (i:ZApp a b): ∃ Q':SubFlag b, ∀ v, Q'.F v = i.lmIff (Q.F v) :=
  ⟨{ F v := i.lmIff (Q.F v)
     subgroupZMod_4 g d hd := by rw [← i.zModEq, Q.subgroupZMod_4 g d hd]
     smulEq c d hc := by rw [Q.smulEq c d hc]
     mean := (coneE5 _ _ _).trans Q.mean
     hMatEqZero := (mat20 _ _ _ _).trans Q.hMatEqZero
     add9 := by simp only [ZApp.lmIff, ← coneE, Q.add9] }, fun _ => rfl⟩
/-- 选取g满足toLinOnePt -/
theorem exDerTwo2 {v:FpSpace p} {ψ:FpDual p} (hvAux:coordFn p 1 v = 0) (hψ:NZFS p ψ) (h:ψ v = 1) :
    ∃ g:evGL p, g.1 (e p 0) = v ∧ toLinOnePt g (coordFn p 0) = ψ ∧ toLinOnePt g (coordFn p 1) = coordFn p 1 := by
  obtain ⟨g, hg⟩ := evGL.derE ![v, e p 1-ψ (e p 1) • v] ![ψ, coordFn p 1]
    (by simp [Fin.forall_fin_two, hψ, evMono]) (by simp [Fin.forall_fin_two, h, hvAux])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
/-- 推出L2F.stepCan (X.F v) (X.H ψ) z -/
theorem actSmulEq (X:PHM a) {z:M.F} (hz: ∀ g, toLinOnePt g (coordFn p 1) = coordFn p 1 → a.smul g z = z)
    (h:X.IsBalancedAt 0 z) {v ψ} (hvAux:coordFn p 1 v = 0) (hψ:NZFS p ψ) (h':ψ v ≠ 0) :
    L2F.stepCan (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := exDerTwo2 (v := (ψ v)⁻¹ • v) (by simp [hvAux]) hψ (by simp [h'])
  have := act3 a g h
  rwa [hz g h₂, X.smul_F g _ (valNeZero3 0), X.smul_H g _ (evMono 0), h₀, X.F_smul _ _ (inv_ne_zero h'),
    show coordFn p 0 ∘ₗ _ = ψ from h₁] at this
/-- 把数乘化为Q.F (e p 1) -/
theorem sgModEq2 (Q:SubFlag a) (g:evGL p) (hg:toLinOnePt g (coordFn p 1) = coordFn p 1) :
    (a.comp (rankLeMinpoly p)).smul g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [Action.subAppEq, Q.subgroupZMod_4 _ _ (valNeZero3 1), ← injMono, injMonoId2 g (evMono 1), hg]
end APF.ResGeo.PerfectSrc
end
end

/- P.M52100 -/
section
open Filter Topology
open scoped ENNReal APF.EEqEqZero
noncomputable section
namespace APF.IsomInvZero
open CSys GenCases
variable {T:CSys} {A:Type} {ι κ:Type} [Fintype ι] [Fintype κ] {U V:A → T.Sub Unit}
  {S S' X X':T.Sub ι} {B B':T.Sub κ}
/-- 推出T.subA φ S∈T.L ι -/
theorem isomMem (φ:ℝ) (hS:S ∈ T.C ι):T.subA φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS
/-- 将subA值化为T.subA φ S -/
theorem supSupEqRightEq2 {φ φ':ℝ} (h:φ ≤ φ') (S:T.Sub ι):T.subA φ (T.subA φ' S) = T.subA φ S := by
  rw [subA, subA, subA, sup_assoc, sup_eq_right.2 (subNonnegLe h hSSIdMem)]
/-- 证明subA保持并 -/
theorem supSupRightEq (φ:ℝ) (S X:T.Sub ι):T.subA φ (S ⊔ X) = T.subA φ S ⊔ T.subA φ X := sup_sup_distrib_right _ _ _
/-- 将T.subA化为并 -/
theorem monotoneSubmSysEq (φ:ℝ) (t:Matrix κ ι ℤ) (S:T.Sub ι) :
    T.subA φ (S.map t) = (T.subA φ S).map t ⊔ T.scale φ (T.o.pow κ) := by
  have le:(T.scale φ (T.o.pow ι)).map t ≤ T.scale φ (T.o.pow κ) := by
    rw [← mapEqUnits φ t hSSIdMem]
    exact (monotoneA φ (T.map_mem_C t _ hSSIdMem) hSSIdMem).2 (SMS.Sub.arMemLe t _)
  rw [subA, subA, SMS.Sub.subSubmodules, sup_assoc, sup_eq_right.2 le]
/-- 把T.subA化为直和 -/
theorem dirSubmodules16 (φ:ℝ) (S:T.Sub ι) (B:T.Sub κ):T.subA φ (S.directSum B) = (T.subA φ S).directSum (T.subA φ B) := by
  rw [subA, subA, subA, SMS.Sub.dirSubmodules5, SMS.Sub.dirSubmodules2, dirSubmodules7 φ hSSIdMem hSSIdMem]
/-- subA与缩放换序 -/
theorem sub22 (φ t:ℝ) (hS:S ∈ T.C ι):T.subA φ (T.scale t S) = T.scale t (T.subA (φ-t) S) := T.scale_sup_scale t φ S hS
/-- 高斯模型中有S∈T.L ι -/
theorem sMem21 (hU: ∀ a, U a ∈ T.L Unit) {e:ℕ → GenCases ℤ A ι}
    (h:Tendsto (fun n => (e n).eval U) atTop (𝓝 S)):S ∈ T.L ι :=
  T.closed _ S (fun n => T.toLatSys.evalBd2 hU (e n)) (EEqEqZero.filterIff.1 h)
/-- S属于isAlgIsRing -/
theorem sMem25 (gen:T.toLatSys.GeneralPositionA U) (hS:S ∈ T.L ι):S ∈ isAlgIsRing (M := T.toCMS) U ι := by
  choose e he using fun n:ℕ => gen.2 ι S hS (n:ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine algIndepIffIsAlg2.2 ⟨e, EEqEqZero.filterIff.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le
/-- 对e归纳证求值与缩放换序 -/
theorem eval252 (hU: ∀ a, U a ∈ T.L Unit) (t:ℝ) (e:GenCases ℤ A ι) :
    (e.eval fun a => T.scale t (U a)) = T.scale t (e.eval U) := by
  have mem: ∀ {ι:Type} [Fintype ι] (e:GenCases ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.L_le_C _ (T.toLatSys.evalBd2 hU e)
  induction e with
  | gen a => rfl
  | dirSubmodules e e' ih ih' => rw [eval, eval, ih, ih', dirSubmodules7 t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, mapEqUnits t p (mem e)]
  | elimRows p e e' ih ih' => rw [eval, eval, ih, ih', comapSm8 t p (mem e) (mem e')]
/-- 由eval252推得tendstoGtEval4 -/
theorem tendstoGtEval4 (hU: ∀ a, U a ∈ T.L Unit) (t:ℝ) {e:ℕ → GenCases ℤ A ι}
    (h:Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale t (U a)) atTop (𝓝 (T.scale t S)) := by
  have hS := T.L_le_C _ (sMem21 hU h)
  refine EEqEqZero.filterIff.2 ((EEqEqZero.filterIff.1 h).congr fun n => ?_)
  have he := T.L_le_C _ (T.toLatSys.evalBd2 hU (e n))
  rw [eval252 hU, relEqReal t he hS, relEqReal t hS he]
variable (U V) in
/-- 要求SymMap含gen及mem -/
structure SymMap:Prop where
  gen:T.toLatSys.GeneralPositionA U
  mem: ∀ a, V a ∈ T.L Unit
  isom:RelEval (M := T.toCMS) U V
  base: ∃ a, U a = T.o ∧ V a = T.o
  shift: ∀ t a, ∃ a', U a' = T.scale t (U a) ∧ V a' = T.scale t (V a)
namespace SymMap
variable (c:SymMap U V)
include c
/-- 选取S满足归属条件 -/
theorem exIsomSMem (hS:S ∈ T.L ι): ∃ S' ∈ T.L ι, (S, S') ∈ evalNeEqSm (M := T.toCMS) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exIsomSMem (sMem25 c.gen hS)
  obtain ⟨e, -, he⟩ := tendstoGtEval3.1 h
  exact ⟨S', sMem21 c.mem he, h⟩
/-- 化简证T.o.pow属于evalNeEqSm -/
theorem baseMem2:(T.o.pow ι, T.o.pow ι) ∈ evalNeEqSm (M := T.toCMS) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using evalMemMem (M := T.toCMS) (ι := ι) (U := U) (V := V) a
/-- 化简证缩放属于evalNeEqSm -/
theorem shiftDef (t:ℝ) (h:(S, S') ∈ evalNeEqSm (M := T.toCMS) U V ι) :
    (T.scale t S, T.scale t S') ∈ evalNeEqSm (M := T.toCMS) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval3.1 h
  refine tendstoGtEval3.2 ⟨fun n => (e n).genSubmodules σ, ?_, ?_⟩
  · simpa only [eval73, Function.comp_def, hU] using tendstoGtEval4 c.gen.1 t h₁
  · simpa only [eval73, Function.comp_def, hV] using tendstoGtEval4 c.mem t h₂
/-- T.subA属于evalNeEqSm -/
theorem baseMem3 (φ:ℝ) (h:(S, S') ∈ evalNeEqSm (M := T.toCMS) U V ι) :
    (T.subA φ S, T.subA φ S') ∈ evalNeEqSm (M := T.toCMS) U V ι := subSubMemMem h (c.shiftDef φ c.baseMem2)
end SymMap
variable (U V) in
/-- SubInfCases含左分量及右分量 -/
structure SubInfCases (S S':T.Sub ι):Prop where
  left:S ∈ T.C ι
  right:S' ∈ T.C ι
  subA: ∀ φ, (T.subA φ S, T.subA φ S') ∈ evalNeEqSm (M := T.toCMS) U V ι
namespace SubInfCases
/-- 推出SubInfCases U U S S -/
theorem reflA (gen:T.toLatSys.GeneralPositionA U) (hS:S ∈ T.C ι):SubInfCases U U S S :=
  ⟨hS, hS, fun φ => sMem25 gen (isomMem φ hS)⟩
/-- 用subSubMemMem推出SubInfCases -/
theorem smEqTop (h:SubInfCases U V S S') (h':SubInfCases U V X X'):SubInfCases U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [supSupRightEq, supSupRightEq]
    exact subSubMemMem (h.subA φ) (h'.subA φ)⟩
/-- 取直和保持SubInfCases -/
theorem dirSubmodules (h:SubInfCases U V S S') (h':SubInfCases U V B B'):SubInfCases U V (S.directSum B) (S'.directSum B') :=
  ⟨T.directSum_mem_C _ h.left _ h'.left, T.directSum_mem_C _ h.right _ h'.right, fun φ => by
    rw [dirSubmodules16, dirSubmodules16]
    exact dirSubmodulesMem (h.subA φ) (h'.subA φ)⟩
end SubInfCases
namespace SymMap
variable (c:SymMap U V)
include c
/-- 推出SubInfCases U V S S' -/
theorem hSBaseMem (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι) (h:(S, S') ∈ evalNeEqSm (M := T.toCMS) U V ι) :
    SubInfCases U V S S' := ⟨hS, hS', fun φ => c.baseMem3 φ h⟩
/-- 推出SubInfCases U V (U a) (V a) -/
theorem genMem (a:A):SubInfCases U V (U a) (V a) :=
  c.hSBaseMem (T.L_le_C _ (c.gen.1 a)) (T.L_le_C _ (c.mem a)) (evalMem2 (.gen a))
/-- 验证高斯模型的SubInfCases -/
theorem subtyAux:SubInfCases U V (T.o.pow ι) (T.o.pow ι) := c.hSBaseMem hSSIdMem hSSIdMem c.baseMem2
/-- 改写得∃S',SubInfCases U V S S' -/
theorem exMemHS (hS:S ∈ T.C ι): ∃ S', SubInfCases U V S S' := by
  choose W mem hW using fun n:ℕ => c.exIsomSMem (isomMem n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.baseMem3 n (hW (n+1))
    rw [supSupEqRightEq2 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.isomorphicA (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.baseMem3 φ (hW ⌈φ⌉₊)
  rwa [← e, ← subA, supSupEqRightEq2 (Nat.le_ceil φ), supSupEqRightEq2 (Nat.le_ceil φ)] at h
/-- 由同余性得T.rel S' X'=T.rel S X -/
theorem ideal5 (h:SubInfCases U V S S') (h':SubInfCases U V X X'):T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendstoGtRel2 h.right h'.right)
    ((tendstoGtRel2 h.left h'.left).congr fun φ => (c.isom.ideal5 (h.subA φ) (h'.subA φ)).symm)
/-- 高斯模型中有S'≤X'↔S≤X -/
theorem valIffComap (h:SubInfCases U V S S') (h':SubInfCases U V X X'):S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.ideal5 h h' ▸ T.rel_eq_zero_of_le le), fun le => T.strict (c.ideal5 h h' ▸ T.rel_eq_zero_of_le le)⟩
/-- 双向比较得S'=X' -/
theorem isomorphicA (h:SubInfCases U V S S') (h':SubInfCases U V S X'):S' = X' :=
  le_antisymm ((c.valIffComap h h').2 le_rfl) ((c.valIffComap h' h).2 le_rfl)
/-- 改写证映射保持SubInfCases -/
theorem baseMem (t:Matrix κ ι ℤ) (h:SubInfCases U V S S'):SubInfCases U V (S.map t) (S'.map t) :=
  ⟨T.map_mem_C t _ h.left, T.map_mem_C t _ h.right, fun φ => by
    rw [monotoneSubmSysEq, monotoneSubmSysEq]
    exact subMem t (h.subA φ) (c.shiftDef φ c.baseMem2)⟩
/-- 用shiftDef推出SubInfCases -/
theorem sub83 (t:ℝ) (h:SubInfCases U V S S'):SubInfCases U V (T.scale t S) (T.scale t S') :=
  ⟨T.scaleC t _ h.left, T.scaleC t _ h.right, fun φ => by
    rw [sub22 φ t h.left, sub22 φ t h.right]
    exact c.shiftDef t (h.subA _)⟩
/-- 推出SubInfCases U (V∘f) S S'' -/
theorem sAux {f:A → A} {S'':T.Sub ι} (h:SubInfCases U (U ∘ f) S S') (h':SubInfCases U V S' S'') :
    SubInfCases U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.sMem6 (h.subA φ) (h'.subA φ)⟩
/-- 取逆像保持SubInfCases -/
theorem comapSubm9 (gEqInl: ∀ Y' ∈ T.C ι, ∃ Y, SubInfCases U V Y Y') (t:Matrix κ ι ℤ) (h:SubInfCases U V S S')
    (h':SubInfCases U V B B'):SubInfCases U V (S ⊓ B.comap t) (S' ⊓ B'.comap t) := by
  have key: ∀ {Y Y':T.Sub ι}, SubInfCases U V Y Y' → (Y' ≤ S' ⊓ B'.comap t ↔ Y ≤ S ⊓ B.comap t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← SMS.Sub.comapSmIff, ← SMS.Sub.comapSmIff, c.valIffComap hY h,
      c.valIffComap (c.baseMem t hY) h']
  obtain ⟨Y, hY⟩ := gEqInl _ (T.inf_comap_mem_C t _ h.right _ h'.right)
  obtain ⟨Z', hZImpl⟩ := c.exMemHS (T.inf_comap_mem_C t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.valIffComap hZImpl hY).1 ((key hZImpl).2 le_rfl))]
open Classical in
/-- 按条件分段定义eNNRealId -/
def eNNRealId (S:T.Sub ι):T.Sub ι := if h:S ∈ T.C ι then (c.exMemHS h).choose else S
/-- 改写验证SubInfCases -/
theorem diteEqLeft (hS:S ∈ T.C ι):SubInfCases U V S (c.eNNRealId S) := by
  rw [eNNRealId, dite_eq_left hS]
  exact (c.exMemHS hS).choose_spec
/-- 推出c.eNNRealId S=S' -/
theorem isomorphicEq (h:SubInfCases U V S S'):c.eNNRealId S = S' := c.isomorphicA (c.diteEqLeft h.left) h
end SymMap
end APF.IsomInvZero
end
end

/- P.M21712 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
/-- Action含app及mem -/
structure Action (T:CSys) (Γ:Type) [Group Γ] where
  app:Γ → ∀ {ι:Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem: ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one: ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul: ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g*h) S = app g (app h S)
  rel: ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o: ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup: ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map: ∀ g {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap: ∀ g {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  directSum: ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.directSum B) = (app g S).directSum (app g B)
  scale: ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale t S) = T.scale t (app g S)
namespace Action
variable {T:CSys} {Γ:Type} [Group Γ] (a:T.Action Γ) {ι κ:Type} [Fintype ι] [Fintype κ]
  {S S':T.Sub ι}
/-- 改写得a.app g⁻¹ (a.app g S)=S -/
theorem appEqS (g:Γ) (hS:S ∈ T.C ι):a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
/-- 改写得a.app g (a.app g⁻¹ S)=S -/
theorem appEqS2 (g:Γ) (hS:S ∈ T.C ι):a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
/-- 推出a.app g S≤a.app g S'↔S≤S' -/
theorem valIffComap (g:Γ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_eq_zero_of_le h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_eq_zero_of_le h))⟩
/-- 证明app保持交 -/
theorem degLeN (g:Γ) (hS:S ∈ T.C ι) (hS':S' ∈ T.C ι):a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SMS.Sub.comapIffVal4] using a.inf_comap g 1 S hS S' hS'
/-- 化简证a.app为底元 -/
theorem numEqOne (g:Γ):a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [SMS.Sub.matEqBot] using a.map g (0:Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
/-- 改写证核对app对rel的影响 -/
theorem rel68 (g:Γ) (hS:S ∈ T.C ι):T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ hSSIdMem S hS, a.o]
/-- 改写证核对app对rel的影响 -/
theorem rel86 (g:Γ) (hS:S ∈ T.C ι):T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ hSSIdMem, a.o]
/-- 改写得a.app g S∈T.L ι -/
theorem appMemL (g:Γ) (hS:S ∈ T.L ι):a.app g S ∈ T.L ι := by
  have hC := T.L_le_C ι hS
  rw [relIff (a.mem g S hC), a.rel68 g hC]
  exact (T.fin S hS).2
/-- 改写证核对app对logIdx的影响 -/
theorem intE (g:Γ) (hS:S ∈ T.L ι):T.toLatSys.logIdx (a.app g S) = T.toLatSys.logIdx S := by
  rw [LatSys.logIdx, LatSys.logIdx, a.rel68 g (T.L_le_C ι hS), a.rel86 g (T.L_le_C ι hS)]
/-- 把a.app化为缩放 -/
theorem app8 (g:Γ) (t:ℝ):a.app g (T.scale t (T.o.pow ι)) = T.scale t (T.o.pow ι) := by rw [a.scale g t _ hSSIdMem, a.o]
/-- 改写传递T.IsPure条件 -/
theorem appE4 (g:Γ) (h:T.IsPure S):T.IsPure (a.app g S) ∧ T.locRank (a.app g S) = T.locRank S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.valIffComap g h.1 hSSIdMem).2 h.2.1
  · rw [← a.app8 g t, ← a.degLeN g h.1 (T.scaleC t _ hSSIdMem), h.2.2 t ht, a.scale g t S h.1]
  · rw [locRank, locRank, ← a.rel g S h.1 _ (T.scaleC 1 _ hSSIdMem), a.app8]
/-- 用a.app控制T.inrBd -/
private theorem inrLeApp (g:Γ) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):T.inrBd (a.app g S) ≤ a.app g (T.inrBd S) :=
  let ⟨p, le, _⟩ := inrBdBd hS ho
  inrBdBd2 (a.mem g S hS) (a.appE4 g p).1 ((a.valIffComap g hS p.1).2 le)
/-- 双向比较证app与inrBd换序 -/
theorem inrBd (g:Γ) (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):a.app g (T.inrBd S) = T.inrBd (a.app g S) := by
  have ho':a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.valIffComap g hS hSSIdMem).2 ho
  have mem := (inrBdBd (a.mem g S hS) ho').1.1
  have back := a.inrLeApp g⁻¹ (a.mem g S hS) ho'
  rw [a.appEqS g hS, ← a.valIffComap g (inrBdBd hS ho).1.1 (a.mem _ _ mem), a.appEqS2 g mem] at back
  exact le_antisymm back (a.inrLeApp g hS ho)
/-- 用low推出T.Sub4 -/
theorem appA3 (g:Γ) {s:Set (T.Sub ι)} (hs: ∀ A ∈ s, A ∈ T.C ι) (h:T.Sub4 s S) :
    T.Sub4 (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.valIffComap g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.appEqS2 g hB, a.valIffComap g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.valIffComap g hB' (hs A hA)).1 ?_
  rw [a.appEqS2 g hB]
  exact low _ ⟨A, hA, rfl⟩
/-- 组合L数据得到hasGtAdd -/
def hasGtAdd (g:Γ) (A:T.L Unit):T.L Unit := ⟨a.app g A.1, a.appMemL g A.2⟩
/-- 逐点证hasGtAdd保持交 -/
theorem subtypeIntEq (g:Γ) (A B:T.L Unit):a.hasGtAdd g (A ⊓ B) = a.hasGtAdd g A ⊓ a.hasGtAdd g B :=
  Subtype.ext (a.degLeN g (T.L_le_C _ A.2) (T.L_le_C _ B.2))
/-- 推出val (a.hasGtAdd g A)=val A -/
theorem intShiftEq (g:Γ) (A:T.L Unit):val (a.hasGtAdd g A) = val A := a.intE g A.2
/-- hasGtAdd与平移换序 -/
theorem shift21 (g:Γ) (s:ℝ) (A:T.L Unit):a.hasGtAdd g (ShiftLat.shift s A) = ShiftLat.shift s (a.hasGtAdd g A) := by
  have e: ∀ B:T.L Unit, (ShiftLat.shift s B).1 = T.scale (-s) B.1 := fun B => by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.scale g _ _ (T.L_le_C _ A.2)).trans (e (a.hasGtAdd g A)).symm))
/-- 将hasGtAdd值化为ShiftLat.base -/
theorem base5 (g:Γ):a.hasGtAdd g ShiftLat.base = ShiftLat.base := Subtype.ext (a.o g Unit)
/-- 用平移控制a.hasGtAdd -/
theorem shiftBd4 (g:Γ) (n:T.X) (s:ℝ) (hs:0 ≤ s) :
    a.hasGtAdd g n.pt ≤ ShiftLat.shift s (a.hasGtAdd g n.pt) :=
  (L2Pt.chainInfEqLeft _ (a.subtypeIntEq g) (a.intShiftEq g) (a.shift21 g) (a.base5 g) n).chain s hs
/-- 高斯模型中RLat.rel可积 -/
theorem intOnGtRel8 (g:Γ) (n:T.X):IntegrableOn
    (fun r => RLat.rel (a.hasGtAdd g n.pt) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) :=
  (L2Pt.chainInfEqLeft _ (a.subtypeIntEq g) (a.intShiftEq g) (a.shift21 g) (a.base5 g) n).integrableOn_rel_pt_shift_base
/-- 高斯模型中RLat.rel可积 -/
theorem intOnGtRel5 (g:Γ) (n:T.X):IntegrableOn
    (fun r => RLat.rel ShiftLat.base (ShiftLat.shift r (a.hasGtAdd g n.pt))) (Set.Ioi 0) :=
  (L2Pt.chainInfEqLeft _ (a.subtypeIntEq g) (a.intShiftEq g) (a.shift21 g) (a.base5 g) n).integrableOn_rel_base_shift_pt
/-- 组合X数据得到shiftBdSubty -/
def shiftBdSubty (g:Γ) (n:T.X):T.X := ⟨a.hasGtAdd g n.pt, a.shiftBd4 g n, a.intOnGtRel8 g n, a.intOnGtRel5 g n⟩
/-- 用外延性得a.shiftBdSubty 1 n=n -/
theorem nE21 (n:T.X):a.shiftBdSubty 1 n = n := L2Pt.ext (Subtype.ext (a.one _ (T.L_le_C _ n.pt.2)))
/-- 用外延性求a.shiftBdSubty的值 -/
theorem mul475 (g h:Γ) (n:T.X):a.shiftBdSubty (g*h) n = a.shiftBdSubty g (a.shiftBdSubty h n) :=
  L2Pt.ext (Subtype.ext (a.mul g h _ (T.L_le_C _ n.pt.2)))
/-- 推出Isometry (a.shiftBdSubty g) -/
theorem iso3 (g:Γ):Isometry (a.shiftBdSubty g) :=
  L2Pt.iso7 _ (a.subtypeIntEq g) (a.intShiftEq g) (a.shift21 g) (a.base5 g)
/-- 推出a.shiftBdSubty g L2Pt.o=L2Pt.o -/
theorem baseActEq (g:Γ):a.shiftBdSubty g L2Pt.o = L2Pt.o := L2Pt.ext (a.base5 g)
/-- 由smul和one_smul构造mulAct -/
abbrev mulAct:MulAction Γ T.X where
  smul := a.shiftBdSubty
  one_smul := a.nE21
  mul_smul := a.mul475
end Action
/-- 选取a实现a.app等式 -/
theorem subEqApp (T:CSys) {A:Type} (U:A → T.Sub Unit) (gen:T.toLatSys.GeneralPositionA U)
    {Γ:Type} [Group Γ] (ψ:Γ → A → A) (one: ∀ α, U (ψ 1 α) = U α)
    (mul: ∀ g h α, U (ψ (g*h) α) = U (ψ g (ψ h α)))
    (intE: ∀ g {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (α:κ → A), ValFinty v →
      T.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => U (ψ g (α i))) = T.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => U (α i)))
    (base: ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift: ∀ t α, ∃ α', U α' = T.scale t (U α) ∧ ∀ g, U (ψ g α') = T.scale t (U (ψ g α))) :
    ∃ a:T.Action Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c: ∀ g, IsomInvZero.SymMap U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (GenCases.int7 T.toLatSys T.toLatSys U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α hvAux => by rw [NNReal.coe_one, one_mul]; exact intE g v α hvAux) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have hSub4: ∀ {ι:Type} [Fintype ι] {S:T.Sub ι}, S ∈ T.C ι → IsomInvZero.SubInfCases U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .reflA gen hS
  have hSSub: ∀ g h {ι:Type} [Fintype ι] {S S' S'':T.Sub ι}, IsomInvZero.SubInfCases U (U ∘ ψ h) S S' →
      IsomInvZero.SubInfCases U (U ∘ ψ g) S' S'' → IsomInvZero.SubInfCases U (U ∘ ψ (g*h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g*h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).sAux h₁ h₂
  have gEqInl: ∀ g {ι:Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, IsomInvZero.SubInfCases U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).diteEqLeft hS'
    have h₂ := (c g).diteEqLeft h₁.right
    have h := hSSub g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).isomorphicA h (hSub4 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).eNNRealId
    mem := fun g _ _ _ hS => ((c g).diteEqLeft hS).right
    one := fun _ hS => (c 1).isomorphicEq (hSub4 hS)
    mul := fun g h _ _ _ hS =>
      (c _).isomorphicEq (hSSub g h ((c h).diteEqLeft hS) ((c g).diteEqLeft ((c h).diteEqLeft hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).ideal5 ((c g).diteEqLeft hS) ((c g).diteEqLeft hS')
    o := fun g _ _ => (c g).isomorphicEq (c g).subtyAux
    sup := fun g _ _ _ hS _ hS' => (c g).isomorphicEq (((c g).diteEqLeft hS).smEqTop ((c g).diteEqLeft hS'))
    map := fun g _ _ _ _ t _ hS => (c g).isomorphicEq ((c g).baseMem t ((c g).diteEqLeft hS))
    inf_comap := fun g _ _ _ _ t _ hS _ hB =>
      (c g).isomorphicEq ((c g).comapSubm9 (gEqInl g) t ((c g).diteEqLeft hS) ((c g).diteEqLeft hB))
    directSum := fun g _ _ _ _ _ hS _ hB => (c g).isomorphicEq (((c g).diteEqLeft hS).dirSubmodules ((c g).diteEqLeft hB))
    scale := fun g t _ _ _ hS => (c g).isomorphicEq ((c g).sub83 t ((c g).diteEqLeft hS)) },
    fun g α => (c g).isomorphicEq ((c g).genMem α)⟩
end CSys
end APF
end
end

/- P.M09174 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CSys
variable {T:CSys}
/-- 改写证双向比较得n'=a.app g n -/
theorem Action.app16 {Γ:Type} [Group Γ] (a:T.Action Γ) (g:Γ) {I ι:Type} [Fintype ι] {f:I → T.Sub ι}
    {n n':T.Sub ι} (hf: ∀ i, f i ∈ T.C ι) (hn:n ∈ T.C ι) (hn':n' ∈ T.C ι) (h:IsLUB (Set.range f) n)
    (h':IsLUB (Set.range fun i => a.app g (f i)) n'):n' = a.app g n := by
  have back:a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.valIffComap g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.valIffComap g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.valIffComap g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)




end CSys
end APF
end
end

/- P.M54380 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ToOrderEmbOfMapLEIffThry
universe u
namespace CSys
/-- DepDegDep含M及质量 -/
structure DepDegDep (T:CSys) (K:Type) [Field K] where
  M:FMS.{0} K
  mass:M.mass = 1
  ρ: ∀ {ι:Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj: ∀ {ι} [Fintype ι] (B:M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  hMem_5: ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FMS.rank (M := M) (ρ S) = T.locRank S
  hMem_16: ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.subA 1 S) = ρ S
  hMem_7: ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  mat369: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (matZ K t)
  mat553: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.subA 1 S ⊓ (T.subA 1 B).comap t) = ρ S ⊓ (ρ B).comap (matZ K t)
  hBBd3: ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.directSum B) = ((ρ S).directSum (ρ B):M.Sub (ι ⊕ κ))
section hoA2
variable {T:CSys} {K:Type} [Field K] {ι:Type} [Fintype ι]
/-- 由S和h构造idlInc -/
private def idlInc (l:Lift T K):T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.subA 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)
/-- 推出l.above (idlInc l S)=T.subA 1 S -/
private theorem above4 (l:Lift T K) {S:T.Sub ι} (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) :
    l.above (idlInc l S) = T.subA 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.subA 1 S)).2 ⟨hSMem hS, le_sup_right, matGt10 ho⟩
  have e:idlInc l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]
/-- 由M和mass构造massInc -/
private def massInc (l:Lift T K):T.DepDegDep K where
  M := l.M
  mass := l.eNNRealLeMetric
  ρ := idlInc l
  surj B := ⟨l.above B, l.zModIff B, l.aboveBd B,
    l.above.injective ((above4 l (l.zModIff B) (l.aboveBd B)).trans (sE30 (l.lowBd B)))⟩
  hMem_5 S hS ho := by rw [l.logAbs, above4 l hS ho, locRank, subA, T.relE, locRank]
  hMem_16 S hS ho := l.above.injective <| by
    rw [above4 l (hSMem hS) (matGt10 ho), above4 l hS ho]
    exact sE30 le_sup_right
  hMem_7 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above4 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.aboveE, above4 l hS ho, above4 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  mat369 t S hS ho := l.above.injective <| by
    rw [above4 l (T.map_mem_C t S hS) (monoLe t ho), l.map, above4 l hS ho, subA, subA, SMS.Sub.subSubmodules,
      sup_assoc, sup_eq_right.2 (lowBd5 t)]
  mat553 t S hS ho B hB ho' := l.above.injective <| by
    rw [above4 l (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matGt10 ho)), l.above2,
      l.comap, above4 l hS ho, above4 l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (matGt10 ho))]
    exact sE30 (le_inf le_sup_right (SMS.Sub.comapSmIff.1 ((lowBd5 t).trans le_sup_right)))
  hBBd3 S hS ho B hB ho' := l.above.injective <| by
    rw [above4 l (T.directSum_mem_C S hS B hB) (dirBd2 ho ho'), l.above3, above4 l hS ho,
      above4 l hB ho', subA, subA, subA, SMS.Sub.dirSubmodules5, ← lowE3]
end hoA2
/-- 高斯模型中T.DepDegDep非空 -/
theorem clPr (T:CSys) (h:T.SMSSub2):Nonempty (T.DepDegDep ℚ) :=
  (liftA11 h).map massInc
/-- 高斯模型中T.DepDegDep非空 -/
theorem zMod_102 (T:CSys) (P:ℕ) [Fact P.Prime] (h:T.SMSSub P) :
    Nonempty (T.DepDegDep (ZMod P)) := (liftMod P h).map massInc
namespace DepDegDep
variable {T:CSys} {K:Type} [Field K] (r:T.DepDegDep K) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 推出r.ρ (T.o.pow ι)=⊤ -/
theorem top14:r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
/-- 改写求r.M.rel的值 -/
theorem rel46 {S S':T.Sub ι} (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι)
    (ho':S' ≤ T.o.pow ι):r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.subA 1 S') := by
  have add:T.rel (S ⊔ S') (low T ι) = T.rel S (T.subA 1 S')+T.rel S' (low T ι) := by
    rw [← T.relE, sup_assoc, T.rel_add (le_sup_right:low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.relE, T.relE, subA]
  have fin:T.rel S (T.subA 1 S') ≠ ∞ := ne_top_of_le_ne_top (relNe7 ho) (T.relBd S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FMS.relNe _ _) fin, ← r.M.relE,
    FMS.relEqSub le_sup_right, ← r.hMem_7 S hS ho S' hS' ho', r.hMem_5 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.hMem_5 _ hS' ho', locRank, locRank, add, ENNReal.toReal_add fin (relNe7 ho'), add_sub_cancel_right]
/-- 化简证r.ρ为底元 -/
private theorem subEqBot19:r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.mat369 (0:Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
/-- 对s归纳证ρ与isUnitGtElim换序 -/
theorem sms13 (v:Matrix ι κ ℤ) {V:κ → T.Sub Unit} (h: ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SMS.Sub.isUnitGtElim v V) = SMS.Sub.isUnitGtElim (matZ K v) fun i => r.ρ (V i) := by
  classical
  suffices part: ∀ s:Finset κ, ∀ S, S = (s.sup fun i => SMS.Sub.colImage (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => SMS.Sub.colImage (fun j => matZ K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.subEqBot19⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.map_mem_C (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := monoLe (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.hMem_7 _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.mat369 _ _ (h i).1 (h i).2))⟩
/-- 用S≤T.subA 1 S'刻画r.ρ -/
private theorem iffRel {S S':T.Sub ι} (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι)
    (ho':S' ≤ T.o.pow ι):r.ρ S ≤ r.ρ S' ↔ S ≤ T.subA 1 S' :=
  ⟨fun h => T.strict ((r.rel46 hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h)),
    fun h => (r.ρ.monotone h).trans (r.hMem_16 S' hS' ho').le⟩
section Action
variable {Γ:Type} [Group Γ] (a:T.Action Γ) (g:Γ) {S S':T.Sub ι}
/-- 推出a.app g S≤T.o.pow ι -/
private theorem appBd5 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):a.app g S ≤ T.o.pow ι :=
  ((a.valIffComap g hS hSSIdMem).2 ho).trans (a.o g ι).le
/-- 改写得a.app g (low T ι)=low T ι -/
private theorem appEqLow:a.app g (low T ι) = low T ι := by rw [a.scale g 1 _ hSSIdMem, a.o]
/-- 改写证app与subA换序 -/
private theorem app45 (hS:S ∈ T.C ι):a.app g (T.subA 1 S) = T.subA 1 (a.app g S) := by
  rw [subA, a.sup g S hS _ lowMem, appEqLow, subA]
/-- 核对app对局部秩的影响 -/
private theorem app58 (hS:S ∈ T.C ι):T.locRank (a.app g S) = T.locRank S := by
  rw [locRank, locRank, ← a.rel g S hS _ lowMem, appEqLow]
/-- 比较ρ第1参数的影响 -/
private theorem appBd3 (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι) (hS':S' ∈ T.C ι) (ho':S' ≤ T.o.pow ι)
    (h:r.ρ S ≤ r.ρ S'):r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.iffRel (a.mem g S hS) (appBd5 a g hS ho) (a.mem g S' hS') (appBd5 a g hS' ho'), ← app45 a g hS',
    a.valIffComap g hS (hSMem hS')]
  exact (r.iffRel hS ho hS' ho').1 h
/-- 由r.ρ构造transitionMapA -/
private def transitionMapA (B:r.M.Sub ι):r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)
/-- 双向比较求r.transitionMapA的值 -/
private theorem transitionEqApp (hS:S ∈ T.C ι) (ho:S ≤ T.o.pow ι):r.transitionMapA a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.appBd3 a g hS' ho' hS ho e.le) (r.appBd3 a g hS ho hS' ho' e.ge)
/-- 改写证r.transitionMapA为顶元 -/
private theorem adjEqTop7:r.transitionMapA a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.top14, r.transitionEqApp a g hSSIdMem le_rfl, a.o]
/-- 改写证r.transitionMapA为底元 -/
private theorem transitionEqBot:r.transitionMapA a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.subEqBot19, r.transitionEqApp a g (T.bot_mem' ι) bot_le, a.numEqOne]
/-- 将r.transitionMapA化为并 -/
private theorem transitionMap3 (X Y:r.M.Sub ι):r.transitionMapA a g (X ⊔ Y) = r.transitionMapA a g X ⊔ r.transitionMapA a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.hMem_7 S hS ho S' hS' ho', r.transitionEqApp a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.transitionEqApp a g hS ho,
    r.transitionEqApp a g hS' ho', a.sup g S hS S' hS',
    r.hMem_7 _ (a.mem g S hS) (appBd5 a g hS ho) _ (a.mem g S' hS') (appBd5 a g hS' ho')]
/-- 将r.transitionMapA化为映射 -/
private theorem transitionMapE (t:Matrix κ ι ℤ) (X:r.M.Sub ι) :
    r.transitionMapA a g (X.map (matZ K t)) = (r.transitionMapA a g X).map (matZ K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.mat369 t S hS ho, r.transitionEqApp a g (T.map_mem_C t S hS) (monoLe t ho), r.transitionEqApp a g hS ho, a.map g t S hS,
    r.mat369 t _ (a.mem g S hS) (appBd5 a g hS ho)]
/-- 将r.transitionMapA化为交 -/
private theorem transitionMap6 (t:Matrix κ ι ℤ) (X:r.M.Sub ι) (Y:r.M.Sub κ) :
    r.transitionMapA a g (X ⊓ Y.comap (matZ K t)) = r.transitionMapA a g X ⊓ (r.transitionMapA a g Y).comap (matZ K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.mat553 t S hS ho B hB ho',
    r.transitionEqApp a g (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matGt10 ho)), r.transitionEqApp a g hS ho,
    r.transitionEqApp a g hB ho', a.inf_comap g t _ (hSMem hS) _ (hSMem hB), app45 a g hS, app45 a g hB,
    r.mat553 t _ (a.mem g S hS) (appBd5 a g hS ho) _ (a.mem g B hB) (appBd5 a g hB ho')]
/-- 将r.transitionMapA化为交 -/
private theorem transitionMap2 (X Y:r.M.Sub ι):r.transitionMapA a g (X ⊓ Y) = r.transitionMapA a g X ⊓ r.transitionMapA a g Y := by
  classical
  simpa using r.transitionMap6 a g (1:Matrix ι ι ℤ) X Y
/-- 将r.transitionMapA化为逆像 -/
private theorem transitionMap4 (t:Matrix κ ι ℤ) (Y:r.M.Sub κ) :
    r.transitionMapA a g (Y.comap (matZ K t)) = (r.transitionMapA a g Y).comap (matZ K t) := by
  simpa only [top_inf_eq, adjEqTop7] using r.transitionMap6 a g t ⊤ Y
end Action
/-- 使秩与FMS.rank B相等 -/
theorem subEqApp (hK:Function.Surjective (Int.cast:ℤ → K)) {Γ:Type} [Group Γ] (a:T.Action Γ) :
    ∃ b:SMS.Action Γ r.M.toSMS,
      (∀ g ι [Fintype ι] (B:r.M.Sub ι), FMS.rank (M := r.M) ((b.hom g).app ι B) = FMS.rank B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift: ∀ {α β:Type} (t:Matrix α β K), ∃ t', matZ K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.transitionMapA a g, r.transitionMap3 a g⟩, r.transitionMap2 a g⟩, r.adjEqTop7 a g, r.transitionEqBot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.transitionEqApp a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transitionMapE a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transitionMap4 a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.transitionEqApp a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.transitionMapA a (g*h) _ = r.transitionMapA a g (r.transitionMapA a h _)
    rw [r.transitionEqApp a _ hS ho, r.transitionEqApp a h hS ho, r.transitionEqApp a g (a.mem h S hS) (appBd5 a h hS ho), a.mul g h S hS]
  · change FMS.rank (r.transitionMapA a g _) = _
    rw [r.transitionEqApp a g hS ho, r.hMem_5 _ (a.mem g S hS) (appBd5 a g hS ho), r.hMem_5 S hS ho, app58 a g hS]
end DepDegDep
end CSys
end APF
end
end

/- P.M12628 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
open SMS.Sub CSys InfRows
universe u
/-- ClPure含grpOver及pure -/
structure ClPure (M:FMS.{0} ℚ) (T:CSys) where
  grpOver: ∀ {ι:Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure: ∀ {ι} [Fintype ι] (S:M.Sub ι), T.IsPure (grpOver S) ∧ T.locRank (grpOver S) = FMS.rank S
  dirSubmodules: ∀ {ι κ} [Fintype ι] [Fintype κ] (S:M.Sub ι) (S':M.Sub κ),
    grpOver (S.directSum S':M.Sub (ι ⊕ κ)) = (grpOver S).directSum (grpOver S')
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι) (S':M.Sub κ),
    grpOver (S ⊓ S'.comap (matZ ℚ t)) = grpOver S ⊓ (grpOver S').comap t
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι),
    (grpOver S).map t ≤ grpOver (S.map (matZ ℚ t))
/-- 选取b实现b.grpOver等式 -/
theorem exAtomF (M:FMS.{0} ℚ) (hm:M.mass = 1) (T:CSys) {A:Type} (U:A → M.Sub Unit)
    (V:A → T.Sub Unit) (gen: ∀ (ι:Type) [Fintype ι], M.genCl (Set.range U) ι = Set.univ)
    (pure: ∀ a, T.IsPure (V a)) (top: ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → A),
      T.locRank (T.inrBd (SMS.Sub.isUnitGtElim v fun i => V (a i))) = FMS.rank (colSpan v fun i => U (a i))) :
    ∃ b:ClPure M T, ∀ a, b.grpOver (U a) = V a := by
  obtain ⟨f, atom, hAtomMapF, valEqInf, map_f⟩ := sub26 gen pure (top.imp fun _ h => h.1) rk
  have mono: ∀ (ι:Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (valEqInf ι) h
  have map_le: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (matZ ℚ t))).1 := fun t S => by
    rw [map_f]
    exact sLeCarrier (T.map_mem_C t _ (f _ S).2.1) (monoLe t (f _ S).2.2.1)
  have comap_f: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:M.Sub ι) (B:M.Sub κ),
      (f ι (S ⊓ B.comap (matZ ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.comap t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.sId3 (hS.comapSubm2 t hB) (le_inf (mono ι inf_le_left)
      (comapSmIff.1 ((map_le t _).trans (mono κ (comapSmIff.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := inrBd8 (hS.comapSubm2 t hB) t
    have h₂ := inrBd8 hS t
    have h₃ := FMS.rankMapKer (matZ ℚ t) (S ⊓ B.comap (matZ ℚ t))
    have h₄ := FMS.rankMapKer (matZ ℚ t) S
    have h₅:T.locRank (T.inrBd ((f ι S).1.map t)) = FMS.rank (S.map (matZ ℚ t):M.Sub κ) := by
      rw [← hAtomMapF, map_f]; rfl
    have h₆:T.locRank (T.inrBd ((f ι S).1.map t) ⊓ (f κ B).1) = FMS.rank (S.map (matZ ℚ t) ⊓ B:M.Sub κ) := by
      rw [← hAtomMapF, valEqInf, map_f]; rfl
    rw [comapSm2, inf_assoc, ← SMS.Sub.comapSmId3, inf_bot_eq] at h₁ h₃
    rw [inrBdE4 (T.map_mem_C t _ hS.1) (monoLe t hS.2.1) hB.1 hB.2.1, inrEqS hB] at h₁
    rw [hAtomMapF] at h₂ ⊢
    linarith
  have hTop29: ∀ (ι:Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.sId3 card5.1 (f ι ⊤).2.2.1 (by rw [card5.2, hAtomMapF, FMS.rankmass, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, hAtomMapF _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.directSum B)).1 = (f ι S).1.directSum (f κ B).1
  rw [dirEqComap, ← top_inf_eq (S.comap _), ← sel2 (R := ℚ), ← sel2 (R := ℚ), comap_f, comap_f, hTop29,
    inf_assoc, ← dirEqComap, dirSubmodules2, inf_eq_right.2 (dirBd (f ι S).2.2.1 (f κ B).2.2.1)]
namespace ClPure
variable {M:FMS.{0} ℚ} {T:CSys} (b:ClPure M T) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 将grpOver的顶元值化为pow -/
theorem subE2 (hm:M.mass = 1):b.grpOver (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.sId3 card5.1 (b.pure ⊤).1.2.1 (by rw [card5.2, (b.pure ⊤).2, FMS.rankmass, hm, mul_one])
/-- 改写证b.grpOver为底元 -/
theorem subEqBot:b.grpOver (⊥ : M.Sub ι) = ⊥ :=
  (subEqZero3.1.sId3 (b.pure ⊥).1 bot_le (by rw [subEqZero3.2, (b.pure ⊥).2, FMS.rank_bot])).symm
/-- 证明grpOver保持交 -/
theorem comapMatEq (S S':M.Sub ι):b.grpOver (S ⊓ S') = b.grpOver S ⊓ b.grpOver S' := by
  classical
  simpa only [matEqOne10, comapIffVal4] using b.comap 1 S S'
/-- 把b.grpOver化为T.inrBd -/
private theorem toLinMap (t:Matrix κ ι ℤ) (S:M.Sub ι) :
    b.grpOver (S.map (matZ ℚ t)) = T.inrBd ((b.grpOver S).map t) := by
  have hS := (b.pure S).1
  refine ((inrBdBd (T.map_mem_C t _ hS.1) (monoLe t hS.2.1)).1.sId3 (b.pure _).1
    (inrBdBd2 (T.map_mem_C t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := inrBd8 hS t
  rw [← b.subEqBot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FMS.rankMapKer (matZ ℚ t) S]
/-- 把b.grpOver化为T.inrBd -/
theorem inrBd11 (S S':M.Sub ι):b.grpOver (S ⊔ S') = T.inrBd (b.grpOver S ⊔ b.grpOver S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((inrBdBd mem (sup_le hS.2.1 hS'.2.1)).1.sId3 (b.pure _).1
    (inrBdBd2 mem (b.pure _).1 (b.grpOver.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := inrBd3 hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inrEqS hS, inrEqS hS', inrEqS (hS.degLeN hS'), ← b.comapMatEq, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FMS.rankinf S S']
/-- 用积控制T.rel -/
theorem relLeReal2 (S S':M.Sub ι) {φ:ℝ} (hφ:0 ≤ φ) :
    T.rel (b.grpOver S) (T.subA φ (b.grpOver S')) ≤ ENNReal.ofReal φ*M.rel S S' := by
  refine ((b.pure S).1.relLeReal2 (b.pure S').1 hφ).trans_eq ?_
  rw [← b.comapMatEq, (b.pure _).2, (b.pure _).2, ← FMS.relEqSub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FMS.relNe _ _), M.rel_inf]
section Action
variable {Γ:Type} [Group Γ] (a:SMS.Action Γ M.toSMS) (a':T.Action Γ) (g:Γ)
/-- 归纳，把a'.app化为b.grpOver -/
private theorem app54 (hm:M.mass = 1) {𝒰:Set (M.Sub Unit)}
    (h: ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) {S:M.Sub ι} (hS:SMS.GeneratedBy 𝒰 ι S) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [SMS.Hom.appEqBot, b.subEqBot, a'.numEqOne]
  | inf _ _ e e' => rw [SMS.Hom.appE, b.comapMatEq, b.comapMatEq, a'.degLeN g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [SMS.Hom.appE3, b.inrBd11, b.inrBd11,
      a'.inrBd g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := isUnit4 t
    rw [smulSmulEq hc, SMS.Hom.app_map, b.toLinMap, b.toLinMap,
      a'.inrBd g (T.map_mem_C t _ hA.1) (monoLe t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := isUnit4 t
    rw [comapSm6 hc, SMS.Hom.app_comap, ← top_inf_eq (B.comap _),
      ← top_inf_eq (((a.hom g).app _ B).comap _), b.comap, b.comap, b.subE2 hm,
      a'.inf_comap g t _ hSSIdMem _ (b.pure B).1.1, a'.o, e]
end Action
/-- 把a'.app化为b.grpOver -/
theorem act2 (hm:M.mass = 1) {Γ:Type} [Group Γ] (a:SMS.Action Γ M.toSMS)
    (ha: ∀ g ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := M) ((a.hom g).app ι S) = FMS.rank S) (a':T.Action Γ)
    {𝒰:Set (M.Sub Unit)} (gen: ∀ (ι:Type) [Fintype ι], M.genCl 𝒰 ι = Set.univ)
    (h: ∀ g, ∀ U ∈ 𝒰, a'.app g (b.grpOver U) = b.grpOver ((a.hom g).app Unit U)) (g:Γ) (S:M.Sub ι) :
    a'.app g (b.grpOver S) = b.grpOver ((a.hom g).app ι S) := by
  let f:M.Sub ι → SubCarrier T ι := fun S => ⟨a'.app g (b.grpOver S), (a'.appE4 g (b.pure S).1).1⟩
  let f':M.Sub ι → SubCarrier T ι := fun S => ⟨b.grpOver ((a.hom g).app ι S), (b.pure _).1⟩
  have hf:Monotone f := fun A B le => (a'.valIffComap g (b.pure A).1.1 (b.pure B).1.1).2 (b.grpOver.mono le)
  have hf':Monotone f' := fun A B le => b.grpOver.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (RLat.leLePosLeAddEq (s := {B | SMS.GeneratedBy 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (RLat.subBd4 hf fun A => (a'.appE4 g (b.pure A).1).2.trans (b.pure A).2)
    (RLat.subBd4 hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.app54 a a' g hm (h g) hB)) S)
end ClPure
end APF
end
end

/- P.M00191 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF
/-- 核对和与y.mom1+y'.mom1相等 -/
theorem L2F.add607 {L:Type*} [CRL L] (y y':L2F L) :
    (y ⊔ y').mom1+(y ⊓ y').mom1 = y.mom1+y'.mom1 := by
  simp only [L2F.stepE7]
  rw [← integral_add (L2F.intgGtStep5 _) (L2F.intgGtStep5 _),
    ← integral_add (L2F.intgGtStep5 _) (L2F.intgGtStep5 _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [L2F.step23, L2F.step11]
  linarith [RLat.val_sup_add_val_inf (y.step a) (y'.step a)]
/-- 逐点得(y⊔y')⊓0=y⊓0⊔y'⊓0 -/
theorem L2F.stepEq4 {L:Type*} [CRL L] (y y':L2F L):(y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  apply APF.L2F.ext; funext a
  simp only [L2F.step23, L2F.step11, L2F.stepEqBot]
  split_ifs <;> simp
namespace CSys
variable {T:CSys} {ι:Type} [Fintype ι] {S S':T.Sub ι}
/-- 双向比较得S=S' -/
private theorem SubSub.isomorphicA {s:Set (T.Sub ι)} (h:T.SubSub s S) (h':T.SubSub s S'):S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)
/-- 高斯模型中logIdx保持加法 -/
private theorem add78 (hS:S ∈ T.L ι) (hS':S' ∈ T.L ι) :
    T.toLatSys.logIdx (S ⊔ S')+T.toLatSys.logIdx (S ⊓ S') = T.toLatSys.logIdx S+T.toLatSys.logIdx S' :=
  LatSys.add78 ⟨S, hS⟩ ⟨S', hS'⟩
end CSys
namespace ClPure
variable {M:FMS.{0} ℚ} {T:CSys} (b:ClPure M T)
/-- 验证高斯模型的T.SubSub -/
def RangeStep3 (y:M.F) (n:T.Sub Unit):Prop := T.SubSub (Set.range fun β => T.scale (-β) (b.grpOver (y.step β))) n
variable {b} {y y':M.F} {n n':T.Sub Unit}
/-- 推出b.grpOver S∈T.C Unit -/
private theorem mvPNeIsHom (S:M.Sub Unit):b.grpOver S ∈ T.C Unit := (b.pure S).1.1
/-- 用n控制缩放 -/
theorem RangeStep3.le (h:b.RangeStep3 y n) (β:ℝ):T.scale (-β) (b.grpOver (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩
/-- 化简得b.grpOver (y.step 0)≤n -/
theorem RangeStep3.stepLeN (h:b.RangeStep3 y n):b.grpOver (y.step 0) ≤ n := by
  simpa only [neg_zero, CSys.sId (mvPNeIsHom _)] using h.le 0
/-- 由单调性得n≤n' -/
theorem RangeStep3.mono (h:b.RangeStep3 y n) (h':b.RangeStep3 y' n') (le:y ≤ y'):n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((CSys.monotoneA _ (mvPNeIsHom _) (mvPNeIsHom _)).2 (b.grpOver.mono (le β))).trans (h'.le β)
/-- 用up推出b.RangeStep3 -/
theorem RangeStep3.natAbsA (h:b.RangeStep3 y n) (c:ℝ):b.RangeStep3 (y.shift c) (T.scale (-c) n) := by
  have term: ∀ β, T.scale (-(β+c)) (b.grpOver ((y.shift c).step (β+c))) =
      T.scale (-c) (T.scale (-β) (b.grpOver (y.step β))) := fun β => by
    rw [L2F.natAbsEqStep, add_sub_cancel_right, ← CSys.singleEqMul _ _ (mvPNeIsHom _), neg_add, add_comm]
  refine ⟨T.scaleC _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (CSys.monotoneA _ (T.scaleC _ _ (mvPNeIsHom _)) h.1).2 (h.le β)
  · have back:B = T.scale (-c) (T.scale c B) := by rw [← CSys.singleEqMul _ _ hB, neg_add_cancel, CSys.sId hB]
    have hCBd2 := T.scaleC c B hB
    rw [back, CSys.monotoneA _ h.1 hCBd2]
    refine h.2.2 _ hCBd2 (Set.forall_mem_range.2 fun    β => ?_)
    rw [← CSys.monotoneA (-c) (T.scaleC _ _ (mvPNeIsHom    _)) hCBd2, ← back, ← term]
    exact up _ ⟨β+c, rfl⟩
variable (hm:M.mass = 1)
include hm
/-- 分类得b.RangeStep3 0 T.o -/
theorem stepA7:b.RangeStep3 0 T.o := by
  have ho:T.o ∈ T.C Unit := SMS.Sub.nId T.o ▸ CSys.hSSIdMem
  have top:b.grpOver (⊤ : M.Sub Unit) = T.o := (b.subE2 hm).trans (SMS.Sub.nId _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [L2F.stepEqBot]
    split_ifs with hβ
    · rw [top]
      exact T.scale_le _ (neg_nonneg.2 hβ) _ ho
    · rw [b.subEqBot, CSys.subEqBot4]
      exact bot_le
  · simpa only [L2F.stepEqBot, le_refl, ite_true, top, neg_zero, CSys.sId ho] using up _ ⟨0, rfl⟩
variable (b) in
/-- 选取n满足b.RangeStep3 -/
theorem exMassSub (y:M.F): ∃ n ∈ T.L Unit, b.RangeStep3 y n ∧ T.toLatSys.logIdx n = y.mom1 := by
  have mass:totalRank (M.Sub Unit) = 1 := hm
  have e:(fun β => T.locRank (b.grpOver (y.step β))-if β < 0 then (Fintype.card Unit:ℝ) else 0) =
      fun β => val (y.step β)-if β < 0 then APF.totalRank (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FMS.subCardEq]
  rw [L2F.stepE7, ← e]
  exact CSys.rangeEqCard (fun β => (b.pure _).1) (fun _ _ le => b.grpOver.mono (y.anti le))
    (e ▸ L2F.intgGtStep5 y)
/-- 高斯模型中有n∈T.L Unit -/
theorem RangeStep3.zModIff (h:b.RangeStep3 y n):n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.exMassSub hm y
  CSys.SubSub.isomorphicA h' h ▸ mem
/-- 推出T.toLatSys.logIdx n=y.mom1 -/
theorem RangeStep3.intE (h:b.RangeStep3 y n):T.toLatSys.logIdx n = y.mom1 :=
  let ⟨_, _, h', intE⟩ := b.exMassSub hm y
  CSys.SubSub.isomorphicA h' h ▸ intE
/-- 推出b.RangeStep3 (y⊔0) (n⊔T.o) -/
theorem RangeStep3.stepLeAntisymm (h:b.RangeStep3 y n):b.RangeStep3 (y ⊔ 0) (n ⊔ T.o) := by
  have zero := stepA7 (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.exMassSub hm (y ⊔ 0)
  suffices e:N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [L2F.stepEqBot] at term
  rw [L2F.step23, L2F.stepEqBot]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)
/-- 将logIdx值化为(y⊓0).mom1 -/
theorem RangeStep3.int30 (h:b.RangeStep3 y n):T.toLatSys.logIdx (n ⊓ T.o) = (y ⊓ 0).mom1 := by
  have zero := stepA7 (b := b) hm
  have e := CSys.add78 (h.zModIff hm) (zero.zModIff hm)
  rw [(h.stepLeAntisymm hm).intE hm, h.intE hm, zero.intE hm] at e
  linarith [L2F.add607 y 0]
/-- 推出b.RangeStep3 (y⊓y') (n⊓n') -/
theorem RangeStep3.degLeN (h:b.RangeStep3 y n) (h':b.RangeStep3 y' n') (e:(y ⊔ y').mom1 ≤ T.toLatSys.logIdx (n ⊔ n')) :
    b.RangeStep3 (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', intE⟩ := b.exMassSub hm (y ⊓ y')
  refine CSys.sE17 mem ((T.L _).inf_mem (h.zModIff hm) (h'.zModIff hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have cNePow := CSys.add78 (h.zModIff hm) (h'.zModIff hm)
  rw [h.intE hm, h'.intE hm] at cNePow
  linarith [L2F.add607 y y']
/-- 用并控制b.grpOver -/
theorem RangeStep3.stepBd15 (h:b.RangeStep3 y n) (h':b.RangeStep3 y' n')
    (e:(y ⊔ y').mom1 ≤ T.toLatSys.logIdx (n ⊔ n')):b.grpOver (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (stepA7 (b := b) hm).zModIff hm
  have hn := (T.L _).inf_mem (h.zModIff hm) ho
  have hn' := (T.L _).inf_mem (h'.zModIff hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.exMassSub hm (y ⊔ y')
  have eq:n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine CSys.sE17 ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have cNePow := CSys.add78 hn hn'
    have hAdd7 := L2F.add607 (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.int30 hm, h'.int30 hm, (h.degLeN hm h' e).int30 hm] at cNePow
    rw [← inf_inf_distrib_right, ← L2F.stepEq4] at hAdd7
    rw [hN.int30 hm]
    linarith
  rw [eq]
  exact le_inf hN.stepLeN ((b.pure _).1.2.1.trans (SMS.Sub.nId _).le)
end ClPure
end APF
end
end

/- P.M83551 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
namespace RepresentsFn
variable {Q:PathP N → Prop} {J:ColFunct N} {Δ:ℕ → ColFunct N} {M:FMS.{0} ℚ} {F:PathP N → M.F}
  (r:RepresentsFn Q J M F) (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ)
omit [DecidableEq N] in
/-- 分情形证明adm5 -/
private theorem adm5 {x x':PathP N} (hx:Q x) (hx':Q x') (ϑ:ℝ):(FCS.twoTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩
include r in
/-- 核对jd与J相等 -/
private theorem degGt {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v:Matrix ρ κ ℤ} (hvAux:GsReal v)
    {x:κ → PathP N} (hx: ∀ i, Q (x i)) (β:κ → ℝ):jd v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (diteEqLeftFintypeGt F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, hvAux⟩)
include r h in
/-- 化简得(F x).mom1=0 -/
private theorem valEqZero6 {x:PathP N} (hx:Q x):(F x).mom1 = 0 := by
  have deg := r.degGt (v := (1:Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.colFun.diag (fun _:Unit => x) 0 fun _ => hx
  rw [matEqSum3 r.mass] at deg
  simpa using deg.trans diag
include r hQ h
omit hQ in
/-- 环化简，将J化为和 -/
theorem withLpE {x x':PathP N} (hx:Q x) (hx':Q x') (ϑ:ℝ) :
    J (FCS.twoTest x x' ϑ) = ϑ + ∫ p, max (p.1-p.2-ϑ) 0 ∂ L2F.rankMeas (F x) (F x') := by
  have snd := L2F.intgGtMes2 (F x) (F x')
  have univSup_9:Integrable (fun p:ℝ × ℝ => p.2+ϑ) (L2F.rankMeas (F x) (F x')) := snd.add (integrable_const ϑ)
  have intCoeff:Integrable (fun p:ℝ × ℝ => max (p.1-p.2-ϑ) 0) (L2F.rankMeas (F x) (F x')) :=
    IntgIsMes.intgGtVolume ((L2F.integrableGt_2 (F x) (F x')).sub snd) ϑ
  have split: ∀ p:ℝ × ℝ, max p.1 (p.2+ϑ) = (p.2+ϑ)+max (p.1-p.2-ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg:J (FCS.twoTest x x' ϑ) = ∫ p, max p.1 (p.2+ϑ) ∂ L2F.rankMeas (F x) (F x') := by
    rw [← r.deg _ (adm5 hx hx' ϑ), diteEqLeftFintypeGt, ← max9 r.mass]
    simp only [FCS.twoTest, apply_ite F]
  simp only [deg, split]
  rw [integral_add univSup_9 intCoeff, integral_add snd (integrable_const ϑ), ← L2F.mes6, r.valEqZero6 h hx',
    integral_const, L2F.mesId5, FMS.matEqRange, r.mass, one_smul, zero_add]
/-- 把rankMes化为积 -/
private theorem gsReal7 {x:PathP N} (hx:Q x) :
    (F x).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm*z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine SmMod7.gsReal5 fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← SmMod7.maxE18, ← r.zero, ← r.withLpE h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.evalIff18,
    hI.valEqNorm]
/-- 把秩化为gsReal -/
theorem stepEqNorm {x:PathP N} (hx:Q x) (b:ℝ):FMS.rank ((F x).step b) = gsReal x.norm b := by
  rw [← FMS.subCardEq, ← L2F.rankstep, r.gsReal7 hQ h hx, SmMod7.gsReal3]
/-- 改写证rankMes为零 -/
theorem valEqZero257 {x:PathP N} (hx:Q x) (h0:x ≠ PathP.zero) (b:ℝ):(F x).rankMes {b} = 0 := by
  rw [r.gsReal7 hQ h hx, SmMod7.gsEqZero (mt (hQ.plus hx).normIff4.1 h0)]
omit hQ in
/-- 核对差与integratedRank相等 -/
private theorem ptEqSqrt {x x':PathP N} (hx:Q x) (hx':Q x') {ϑ:ℝ} (hValuePos_4:0 ≤ ϑ) :
    J (FCS.twoTest x x' ϑ)-ϑ = L2F.integratedRank (F x) (F x') ϑ := by
  rw [r.withLpE h hx hx', L2F.max2 _ _ _ hValuePos_4, add_sub_cancel_left]
omit hQ in
/-- 化简证积可积 -/
theorem intIoi {x x':PathP N} (hx:Q x) (hx':Q x') :
    IntegrableOn (fun ϑ => (J (FCS.twoTest x x' ϑ)-ϑ)+(J (FCS.twoTest x' x ϑ)-ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x')^2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (FCS.twoTest x x' ϑ)-ϑ)+(J (FCS.twoTest x' x ϑ)-ϑ)) := by
  have e:Set.EqOn (fun ϑ => L2F.integratedRank (F x) (F x') ϑ+L2F.integratedRank (F x') (F x) ϑ)
      (fun ϑ => (J (FCS.twoTest x x' ϑ)-ϑ)+(J (FCS.twoTest x' x ϑ)-ϑ)) (Set.Ioi 0) := fun ϑ hValuePos_4 => by
    simp only [r.ptEqSqrt h hx hx' (le_of_lt hValuePos_4), r.ptEqSqrt h hx' hx (le_of_lt hValuePos_4)]
  refine ⟨((L2F.intOnIoi _ _).add (L2F.intOnIoi _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos: ∀ (y y':M.F) ϑ, 0 ≤ L2F.integratedRank y y' ϑ := fun _ _ _ => integral_nonneg fun _ => RLat.relNonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, L2F.distEqIoi,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
omit hQ in
/-- 用dist (F x) (F x')控制J -/
theorem subLeNorm {x x':PathP N} (hx:Q x) (hx':Q x'):J (FCS.twoTest x x' 0) ≤ dist (F x) (F x') := by
  have e := r.ptEqSqrt h hx hx' le_rfl
  simp only [sub_zero, L2F.integratedRank] at e
  exact e.trans_le (L2F.relLeDist3 (L := M.Sub Unit) r.mass _ _)
omit hQ in
/-- 化简求dist的值 -/
theorem distEqBd {I:Finset N} {x x':PathP N} (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x') :
    dist (F x) (F x') = PathP.entropyDist I x x' := by
  have comm:PathP.entropyDist I x' x = PathP.entropyDist I x x' := by
    simp only [PathP.entropyDist, sub_sq_comm (x.entQuantile I _)]
  have sq := (r.intIoi h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    SmMod7.ioiEqPow3] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
/-- 改写合并mom1与半径的条件 -/
theorem addEqRange {x:PathP N} (hx:Q x):(F x).mom1 = 0 ∧ radius (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.valEqZero6 h hx, by rw [radius, ← r.zero, r.distEqBd h hx hQ.zero hI.evalIff18, hI.valEqNorm]⟩
/-- 改写得F (x.dilate ξ)=ξ•F x -/
theorem evalIffEqRoots {x:PathP N} (hx:Q x) {ξ:ℝ≥0} (hξ:ξ ≠ 0):F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos:(0:ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.evalIff_13 pos one_pos
  have mat15 := hI.valEqNorm2 pos one_pos
  rw [PathP.evalIffEqX] at chain mat15
  refine SmMod7.yE17 ?_ ?_
  · rw [(r.addEqRange hQ h (hQ.scale hx pos)).2, (r.addEqRange hQ h hx).2, (hQ.plus hx).evalIffEqNorm pos]
  · rw [r.distEqBd h (hQ.scale hx pos) hx chain, mat15, (r.addEqRange hQ h hx).2]
/-- 由tendstoGt9推得tendstoGt8 -/
theorem tendstoGt8 {I:Type*} (l:Filter I) (Q':PathP N → Prop) (le: ∀ x, Q' x → Q x) (z:Q' PathP.zero)
    (M':I → FMS.{0} ℚ) (hM': ∀ i, (M' i).mass = 1) (F': ∀ i, PathP N → (M' i).F)
    (h0: ∀ i, F' i PathP.zero = 0)
    (lim: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ), s.IsAdmissible Q' →
      Tendsto (fun i => integratedColRank (F' i) s) l (𝓝 (J s)))
    {ι:Type} [Fintype ι] (w:sm72 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FMS.rank (M := M' i) (w.eval (sub62 Q' (F' i)))) l
      (𝓝 (FMS.rank (M := M) (w.eval (sub62 Q' F)))) := by
  refine sm72.tendstoGt9 l M' _ M _ (fun v a => ?_) w
  refine SmMod7.tendstoGt22 l M' hM' (fun i (x:{x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = PathP.zero) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.valEqZero257 hQ h (le _ x.2) hx) (fun v c β hvAux => ?_) v a
  rw [r.degGt hvAux fun k => le _ (c k).2]
  simpa only [diteEqLeftFintypeGt] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, hvAux⟩
/-- 核对isUnitGtElim对秩的影响 -/
private theorem smsSub29 {infPlace:Type} (x x':infPlace → PathP N) (hx: ∀ a, Q (x a)) (hx': ∀ a, Q (x' a))
    {a₀:infPlace} (z:x a₀ = PathP.zero) (z': ∀ a, x a = PathP.zero → x' a = PathP.zero)
    (e: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → infPlace) (β:κ → ℝ),
      GsReal v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℚ) (a:κ → Option (infPlace × ℝ)) :
    FMS.rank (M := M) (SMS.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (sub78 fun c => F (x' c))) =
      FMS.rank (M := M) (SMS.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (sub78 fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (SmMod7.tendstoGt22 (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = PathP.zero) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.valEqZero257 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.degGt hw fun k => hx (c k), r.degGt hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
/-- 核对isUnitGtElim对秩的影响 -/
theorem smsSub14 {infPlace:Type} (x x':infPlace → PathP N) (hx: ∀ a, Q (x a)) (hx': ∀ a, Q (x' a))
    (z: ∃ a, x a = PathP.zero ∧ x' a = PathP.zero) (z': ∀ a, x a = PathP.zero ↔ x' a = PathP.zero)
    (e: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → infPlace) (β:κ → ℝ),
      GsReal v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℚ) (a:κ → infPlace) (b:κ → ℝ) :
    FMS.rank (M := M) (SMS.Sub.isUnitGtElim v fun i => (F (x' (a i))).step (b i)) =
      FMS.rank (M := M) (SMS.Sub.isUnitGtElim v fun i => (F (x (a i))).step (b i)) :=
  r.smsSub29 hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
omit h in
/-- 选取M满足RepresentsFn -/
theorem appE2: ∃ (M':FMS.{0} ℚ) (F':PathP N → M'.F), RepresentsFn Q J M' F' ∧
    ∀ (ι:Type) [Fintype ι], M'.genCl (sub65 Q F') ι = Set.univ := by
  have comapBdL := FMS.genA4 (M := M) (𝒰 := sub65 Q F)
  have lift: ∀ x, ∃ y, Q x → FMS.mapF (M.gen3 (sub65 Q F)) (comapBdL Unit) y = F x := fun x => by
    by_cases hx:Q x
    · obtain ⟨y, hy⟩ := FMS.rangeEqStep.ge fun a =>
        FMS.aMem7 (𝒰 := sub65 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step: ∀ x a, Q x → (M.gen3 (sub65 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FMS.coneEqApp]
  refine ⟨M.gen (sub65 Q F), F', ⟨r.mass, (FMS.isoCone _ (comapBdL Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FMS.coneEqZero]
  · rw [← r.deg s hs, diteEqLeftFintypeGt, diteEqLeftFintypeGt, ← SmMod7.intForallGt comapBdL]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FMS.genEqUniv2]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, comapBdL.injMap (e.trans (step x a hx).symm)⟩⟩
/-- 改写证使秩与FMS.rank S相等 -/
theorem subEqApp (gen: ∀ (ι:Type) [Fintype ι], M.genCl (sub65 Q F) ι = Set.univ) :
    ∃ a:SMS.Action (renamingGroup N) M.toSMS,
      (∀ g ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := M) ((a.hom g).app ι S) = FMS.rank S) ∧
      ∀ (g:renamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _:MulAction (renamingGroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range:Set.range (sub62 Q F) = sub65 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.subEqApp (G := renamingGroup N) (sub62 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FMS.sms7, ← FMS.sms7]
    exact (r.smsSub29 hQ h Subtype.val (fun x:{x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, PathP.evalIff2])
      (fun v c β hvAux => h.colFun.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, hvAux⟩ g.2) t c).symm
  exact ⟨a.toAction, a.logAbs, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end RepresentsFn
end APF
end
end

/- P.M44659 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open SMS SMS.Sub RMA
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι:Type} [Fintype ι]
namespace AntiD
variable (C:M.AntiD)
/-- 将rank展开为求和 -/
theorem frameLow2 (S:Fin C.n → M.Sub ι) :
    rank (M := C.grA) (C.framePre S) = ∑ j, (rank (S j ⊓ C.up ι j)-rank (S j ⊓ C.low ι j)) := by
  simp only [frameLow, cellEqFIff]
/-- 用和式控制差 -/
theorem frameDistrib {S S':Fin C.n → M.Sub ι} (h: ∀ j, S' j ≤ S j) :
    rank (M := C.grA) (C.framePre S)-rank (M := C.grA) (C.framePre S') ≤ ∑ j, (rank (S j)-rank (S' j)) := by
  rw [frameLow2, frameLow2, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := RLat.subLeAdd (C.up ι j) (h j)
  have h₂ := powSucc (inf_le_inf_right (C.low ι j) (h j))
  simp only [subCardEq, inf_comm (C.up ι j)] at h₁
  linarith
/-- 化简证线性组合验证IsL2Fil -/
theorem subPre (c:Fin C.n → ℝ) (y:M.F) :
    IsL2Fil (L := C.grA.Sub Unit) fun a => C.framePre fun j => y.step (a+c j) := by
  refine L2F.antitoneAnti2 (fun j => y.shift (-c j))
    (fun a b h => C.framePreBd fun j => C.cellBd j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [subCardEq] using C.frameDistrib fun j => y.anti (by linarith:a+c j ≤ b+c j)
  · simpa [subCardEq, C.frameEqBot, rank_bot] using
      C.frameDistrib (S := fun j => y.step (a+c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [subCardEq, C.frameEqTop, APF.totalRank] using
      C.frameDistrib (S' := fun j => y.step (a+c j)) (S := fun _ => ⊤) fun j => le_top
/-- 由L2F.ofIsFil构造mvPPoly2 -/
def mvPPoly2 (c:Fin C.n → ℝ) (y:M.F):C.grA.F := L2F.ofIsFil _ (C.subPre c y)
/-- 把阶梯值化为C.framePre -/
theorem stepEqPre (c:Fin C.n → ℝ) (y:M.F) (a:ℝ):(C.mvPPoly2 c y).step a = C.framePre fun j => y.step (a+c j) := rfl
/-- 按定义，把阶梯值化为C.sub32 -/
theorem stepEqStep (y:M.F) (a:ℝ):(C.stepH4 y).step a = C.sub32 Unit (y.step a) := rfl
/-- 逐点得C.mvPPoly2 0 y=C.stepH4 y -/
theorem lBd (y:M.F):C.mvPPoly2 0 y = C.stepH4 y := by
  apply APF.L2F.ext
  funext a
  simp [stepEqPre, stepEqStep, framePre2]
/-- 证明stepH4与数乘相容 -/
theorem stepCondId3 (t:ℝ≥0) (y:M.F):C.stepH4 (t • y) = t • C.stepH4 y := L2F.lipschitzOneEq _ _ _ t y
/-- 推出(C.stepH4 y).mom1=y.mom1 -/
theorem stepCondId5 (y:M.F):(C.stepH4 y).mom1 = y.mom1 := L2F.msSndEq _ _ _ y
/-- 推出(C.stepH4 y).rankMes=y.rankMes -/
theorem stepCondId2 (y:M.F):(C.stepH4 y).rankMes = y.rankMes := L2F.stepIdEq _ _ _ y
/-- 推出radius (C.stepH4 y)=radius y -/
theorem stepCondId (y:M.F):radius (C.stepH4 y) = radius y := (L2F.mat18 _ _ _ y y).2
/-- 用dist y y'控制距离 -/
theorem distBd238 (y y':M.F):dist (C.stepH4 y) (C.stepH4 y') ≤ dist y y' := by
  simpa [stepH4] using (L2F.lipschitzWithA _ _ _).dist_le_mul y y'
/-- 用求和定义exLogCard -/
def exLogCard (c:Fin C.n → ℝ):ℝ := ∑ j, c j*(rank (C.up Unit j)-rank (C.low Unit j))
/-- 逐项，将mom1展开为求和 -/
private theorem mat555 (c:Fin C.n → ℝ) (y:M.F):(C.mvPPoly2 c y).mom1 =
    ∑ j, (cPair (L2F.ofLatEl (C.up Unit j)) y-cPair (L2F.ofLatEl (C.low Unit j)) y)-C.exLogCard c := by
  have hm:APF.totalRank (C.grA.Sub Unit) = ∑ j, (rank (C.up Unit j)-rank (C.low Unit j)) := by
    rw [APF.totalRank, ← C.frameEqTop (S := fun _ => ⊤) fun _ => le_top, subCardEq, frameLow2]
    simp only [top_inf_eq]
  have int := fun (S:M.Sub Unit) j => L2F.intgGtStep S (y.shift (-c j))
  have e: ∀ a, val ((C.mvPPoly2 c y).step a)-(if a ≤ 0 then APF.totalRank (C.grA.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.shift (-c j)).step a)-if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.shift (-c j)).step a)-if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [stepEqPre, subCardEq, frameLow2, hm]
    simp only [subCardEq, L2F.natAbsEqStep, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [L2F.step16]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), exLogCard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← L2F.stepE3, ← L2F.stepE3, L2F.matE26,
    L2F.matE26, L2F.matIdEq, L2F.matIdEq, subCardEq, subCardEq]
  ring
/-- 把mom1化为差 -/
theorem sub54 (c:Fin C.n → ℝ) (y:M.F):(C.mvPPoly2 c y).mom1 = y.mom1-C.exLogCard c := by
  have h := C.mat555 0 y
  rw [lBd, stepCondId5] at h
  rw [mat555, h]
  simp [exLogCard]
/-- 环化简证box与mvPPoly2换序 -/
theorem add73 (c c':Fin C.n → ℝ) {y z:M.F}
    (h: ∀ j a b, C.oneLeVal j (y.step a) ⊓ C.oneLeVal j (z.step b) ≤ C.oneLeVal j (y.step a ⊓ z.step b)) :
    (APF.RMA.box (C.mvPPoly2 c y) (C.mvPPoly2 c' z)) = C.mvPPoly2 (c+c') (APF.RMA.box y z) := by
  refine L2F.zId6 (fun a b => ?_) (le_of_eq ?_)
  · rw [stepEqPre, stepEqPre, stepEqPre, framePreE, ← C.framePre7 fun j => (APF.RMA.box y z).step _]
    refine C.framePreBd fun j => C.cellBd j ((h j _ _).trans (C.cellBd j ?_))
    rw [show a+b+(c+c') j = a+c j+(b+c' j) by rw [Pi.add_apply]; ring]
    exact L2F.stepBd3 y z _ _
  · simp only [sub54, L2F.addE, exLogCard, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
/-- 把APF.RMA.box化为C.mvPPoly2 -/
theorem add248 (c c':Fin C.n → ℝ) (y:M.F):(APF.RMA.box (C.mvPPoly2 c 0) (C.mvPPoly2 c' y)) = C.mvPPoly2 (c+c') y := by
  rw [C.add73 c c', xIdL]
  intro j a b
  rw [L2F.stepEqBot]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left
/-- 用dist y y'控制距离 -/
theorem distBd243 (c:Fin C.n → ℝ) (y y':M.F):dist (C.mvPPoly2 c y) (C.mvPPoly2 c y') ≤ dist y y' := by
  have e: ∀ y, C.mvPPoly2 c y = (APF.RMA.box (C.mvPPoly2 c 0) (C.stepH4 y)) := fun y => by rw [← lBd, add248, add_zero]
  rw [e y, e y']
  exact (distBd _ _ _ _).trans (by simpa using C.distBd238 y y')
/-- 逐点得C.mvPPoly2 c z=0 -/
theorem valEqZero704 {c:Fin C.n → ℝ} {z:M.F} (h: ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h': ∀ j a, c j < a → z.step a ≤ C.c j.succ):C.mvPPoly2 c z = 0 := by
  apply APF.L2F.ext
  funext a
  rw [stepEqPre, L2F.stepEqBot]
  split_ifs with ha
  · exact C.frameEqTop fun j => (nId _).trans_le (h j _ (by linarith))
  · exact C.frameEqBot fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (nId _).symm
end AntiD
/-- 选取C控制半径 -/
theorem stepBd23 (V:M.F) {η:ℝ} (hη:0 < η): ∃ (C:M.AntiD) (c:Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ radius (C.mvPPoly2 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((L2F.tendstoGtDist2 V).eventually_lt_const (half_pos hη)).exists
  have hm:0 < √(APF.totalRank (M.Sub Unit))+1 := by positivity
  set δ := η/2/(√(APF.totalRank (M.Sub Unit))+1) with hLe_2
  have hδ:0 < δ := by positivity
  set Z := (V.truncate n).discretize δ 0 hδ with hZImpl
  have opTgt:dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.truncate n) Z
    have h₂ := L2F.distLeMul (θ := 0) hδ (V.truncate n)
    have h₃:δ * √(APF.totalRank (M.Sub Unit)) ≤ η/2 := by
      rw [hLe_2, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step: ∀ a, Z.step a = (V.truncate n).step (δ * ⌈a/δ⌉) := fun a => by simp [hZImpl]
  have normLePow: ∀ k:ℤ, Z.step (δ*k) = (V.truncate n).step (δ*k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n:ℝ)/δ)
  rw [div_le_iff₀ hδ] at hr
  let C:M.AntiD :=
    { n := 2*r+1
      c j := Z.step (δ*((j:ℤ)-r:ℤ))
      anti i j h := Z.anti (by have:(i:ℕ) ≤ j := h; gcongr)
      first := by
        rw [normLePow]
        exact (L2F.lowEqLeft V n).low _ (by simp; linarith)
      last := by
        rw [normLePow]
        exact (L2F.lowEqLeft V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ*((j:ℤ)-r:ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [normLePow, L2F.stepE]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [radius, ← C.valEqZero704 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.distBd243 _ _ _).trans opTgt
    · change Z.step a ≤ Z.step (δ*(((j:ℕ)+1:ℕ)-r:ℤ))
      rw [normLePow, step]
      refine (V.truncate n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have:((j:ℤ)-r:ℤ) < ⌈a/δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega
end FMS
end APF
end
end

/- P.M21534 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open SMS SMS.Sub RMA
namespace FMS
section Classes
variable {R:Type} [CommRing R] {M:FMS.{u} R} {𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
/-- 要求y.step a∈𝒲 Unit -/
def Step5 (𝒲: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)) (y:M.F):Prop := ∀ a, y.step a ∈ 𝒲 Unit
/-- 分类得Step5 𝒲 0 -/
theorem Step5.aevalIff (c:SMS.ClA 𝒲):Step5 𝒲 0 := fun a => by
  rw [L2F.stepEqBot]
  split_ifs
  exacts [c.cone10 Unit, c.bot Unit]
/-- 分情形得Step5 𝒲 (t•y) -/
theorem Step5.smul (c:SMS.ClA 𝒲) {y:M.F} (hy:Step5 𝒲 y) (t:ℝ≥0):Step5 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3]; exact Step5.aevalIff c
  · exact fun a => L2F.stepBd ht y a ▸ hy _
/-- 按定义传递Step5条件 -/
theorem Step5.mvPPoly2 (C:M.AntiD) (c:Fin C.n → ℝ) {y:M.F} (hy:Step5 𝒲 y) :
    Step5 (C.sub113 𝒲) (C.mvPPoly2 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
/-- 按定义传递Step5条件 -/
theorem Step5.stepH4 (C:M.AntiD) {y:M.F} (hy:Step5 𝒲 y):Step5 (C.sub118 𝒲) (C.stepH4 y) :=
  fun _ => ⟨_, hy _, rfl⟩
/-- 验证高斯模型的C.c -/
def AntiD.StepSubmSysCond (C:M.AntiD) (z:M.F):Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
/-- 分情形得C.c j∈𝒲 Unit -/
theorem AntiD.StepSubmSysCond.zModIff {C:M.AntiD} {z:M.F} (hC:C.StepSubmSysCond z) (c:SMS.ClA 𝒲) (hz:Step5 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.cone10 Unit, c.bot Unit, hz a]
/-- 选取C控制半径 -/
theorem exExactsInl (T:M.F) (ϱ:ℝ≥0) {η:ℝ} (hη:0 < η) :
    ∃ (C:M.AntiD) (c:Fin C.n → ℝ), C.StepSubmSysCond T ∧ radius (C.mvPPoly2 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := stepBd23 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, RMA.valEqZero3, L2F.stepEqBot]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (L2F.stepBd h T a)⟩)]
variable (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲) (c':SMS.ClA matrixSub_16)
include h c c'
/-- 归纳，把box嵌套改为右结合 -/
theorem Indep.elimShiftEq {x y z:M.F} (hx:Step5 𝒲 x) (hy:Step5 𝒲 y) (hz:Step5 matrixSub_16 z) :
    (APF.RMA.box (APF.RMA.box x y) z) = (APF.RMA.box x (APF.RMA.box y z)) := by
  refine L2F.zAddEq fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem:(s.sup fun b => x.step b ⊓ y.step (a-b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.supLeInfLeInfRightEq c c' (c.inf _ (hx b) _ (hy (a-b))) mem (hz t)
    rw [nId] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _
variable {C:M.AntiD} (hC: ∀ j, C.c j ∈ 𝒲 Unit)
include hC
/-- 改写证mvPPoly2与box换序 -/
theorem AntiD.stepCondId6 (l:Fin C.n → ℝ) {y z:M.F} (hy:Step5 𝒲 y) (hz:Step5 matrixSub_16 z) :
    C.mvPPoly2 l (APF.RMA.box y z) = (APF.RMA.box (C.mvPPoly2 l y) (C.stepH4 z)) := by
  rw [← C.lBd, C.add73 l 0 fun j a b => AntiD.lowInfLeInfLeftLe h c c' hC j (hy a) (hz b), add_zero]
/-- 化简证stepH4与box换序 -/
theorem AntiD.stepCondId9 {y z:M.F} (hy:Step5 matrixSub_16 y) (hz:Step5 matrixSub_16 z) :
    C.stepH4 (APF.RMA.box y z) = (APF.RMA.box (C.stepH4 y) (C.stepH4 z)) := by
  refine (L2F.zId6 (fun a b => ?_) (by simp only [C.stepCondId5, L2F.addE, le_refl])).symm
  rw [C.stepEqStep, C.stepEqStep, C.stepEqStep, ← AntiD.monotoneInfLeEq2 h c c' hC (hy a) (hz b)]
  exact (C.sub32 Unit).monotone (L2F.stepBd3 y z a b)
end Classes
section Degree
variable {K:Type} [Field K] {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v:Matrix ρ κ ℤ} (hm:M.mass = 1) (hvAux:GsReal v) (C:M.AntiD) (l:Fin C.n → ℝ)
include hm
/-- 用半径控制绝对值 -/
theorem AntiD.subZeroSubLe {V:M.F} (hV:V.mom1 = 0): |C.exLogCard l| ≤ radius (C.mvPPoly2 l V) := by
  have := L2F.sqEqNonnegLe (L := C.grA.Sub Unit) (C.topBotLeEq.trans hm) (C.mvPPoly2 l V)
  rwa [C.sub54, hV, zero_sub, abs_neg] at this
include hvAux
/-- 线性组合，将jd化为差 -/
theorem AntiD.stepE8 (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun i => C.mvPPoly2 l (y i)) β = jd v (fun i => C.stepH4 (y i)) β-Fintype.card ρ*C.exLogCard l := by
  have h₁ := cardBd27 (C.topBotLeEq.trans hm) hvAux (C.mvPPoly2 l 0) (fun i => C.mvPPoly2 0 (y i)) β
  have h₂ := cardBd27 (C.topBotLeEq.trans hm) hvAux (C.mvPPoly2 (-l) 0) (fun i => C.mvPPoly2 l (y i)) β
  have e:C.exLogCard (-l) = -C.exLogCard l := by simp [AntiD.exLogCard]
  simp only [C.add248, add_zero, neg_add_cancel, C.sub54, L2F.valEqZero6, e] at h₁ h₂
  simp only [C.lBd] at h₁ h₂
  linarith
variable {η:ℝ} (hη: |C.exLogCard l| ≤ η)
include hη
/-- 用基数控制jd -/
theorem AntiD.cardBd206 (y:κ → M.F) (β:κ → ℝ) :
    jd v (fun i => C.mvPPoly2 l (y i)) β ≤ jd v y β+Fintype.card ρ*η := by
  have h₁:jd v (fun i => C.stepH4 (y i)) β ≤ jd v y β := intIntgLe hm hvAux C.mapLeBd y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.stepE8 hm hvAux]
  linarith
/-- 用jd控制基数 -/
theorem AntiD.cardBd218 {T:M.F} (hT:T.mom1 = 0) (sumLeMul: ∀ a, T.rankMes {a} = 0) (hC:C.StepSubmSysCond T) (y:κ → M.F)
    (β:κ → ℝ) {L:ℝ} (hL: ∀ τ:ℝ≥0, L ≤ jd v (fun i => (APF.RMA.box (τ • T) (y i))) β) :
    L-Fintype.card ρ*η ≤ jd v (fun i => C.mvPPoly2 l (y i)) β := by
  have h₁:L ≤ jd v (fun i => C.stepH4 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (atTopGe hm hvAux hT sumLeMul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.stepE8 hm hvAux]
  linarith
end Degree
variable {K:Type} [Field K] {M:FMS.{u} K} {𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
/-- SubSteps含N及质量 -/
structure SubSteps (𝒲 matrixSub_16: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)) (T T':M.F) (ϱ:ℝ≥0) (η:ℝ) where
  N:FMS.{u} K
  mass:N.mass = 1
  𝒱: ∀ (ι:Type) [Fintype ι], Set (N.Sub ι)
  sub60: ∀ (ι:Type) [Fintype ι], Set (N.Sub ι)
  closed:SMS.ClA 𝒱
  closed':SMS.ClA sub60
  indep:N.Indep 𝒱 sub60
  G:M.F → N.F
  G':M.F → N.F
  steps: ∀ y, Step5 𝒲 y → Step5 𝒱 (G y)
  steps': ∀ y, Step5 matrixSub_16 y → Step5 sub60 (G' y)
  small:radius (G (ϱ • T)) ≤ η
  qNeAeval:radius (G' (ϱ • T')) ≤ η
  upper: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v:Matrix ρ κ ℤ}, GsReal v →
    ∀ (y y':κ → M.F) (β:κ → ℝ), (∀ i, Step5 𝒲 (y i)) → (∀ i, Step5 matrixSub_16 (y' i)) →
      jd v (fun i => (APF.RMA.box (G (y i)) (G' (y' i)))) β ≤ jd v (fun i => (APF.RMA.box (y i) (y' i))) β+2*(Fintype.card ρ*η)
  lower: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v:Matrix ρ κ ℤ}, GsReal v →
    ∀ (y y':κ → M.F) (β:κ → ℝ), (∀ i, Step5 𝒲 (y i)) → (∀ i, Step5 matrixSub_16 (y' i)) →
      (∀ (σ:ℝ≥0) i, Step5 matrixSub_16 (APF.RMA.box (σ • T') (y' i))) → ∀ L:ℝ,
      (∀ τ σ:ℝ≥0, L ≤ jd v (fun i => (APF.RMA.box (APF.RMA.box (τ • T) (y i)) (APF.RMA.box (σ • T') (y' i)))) β) →
      L-2*(Fintype.card ρ*η) ≤ jd v (fun i => (APF.RMA.box (G (y i)) (G' (y' i)))) β
/-- 线性组合证SubSteps非空 -/
theorem hCHl (hm:M.mass = 1) (h:M.Indep 𝒲 matrixSub_16) (c:SMS.ClA 𝒲) (c':SMS.ClA matrixSub_16) {T T':M.F}
    (hT:Step5 𝒲 T) (hT':Step5 matrixSub_16 T') (m₀:T.mom1 = 0) (m₀':T'.mom1 = 0) (sumLeMul: ∀ a, T.rankMes {a} = 0)
    (na': ∀ a, T'.rankMes {a} = 0) (ϱ:ℝ≥0) {η:ℝ} (hη:0 < η):Nonempty (SubSteps 𝒲 matrixSub_16 T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := exExactsInl T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exExactsInl (C.stepH4 T') ϱ hη
  have max6 := hC.zModIff c hT
  have hm₁ := C.topBotLeEq.trans hm
  have h₁:C.grA.Indep (C.sub118 matrixSub_16) (C.sub113 𝒲) := Indep.symm (AntiD.indep18 h c max6)
  have c₁ := AntiD.smsCl2 c max6
  have c₁' := AntiD.smsCl h c c' max6
  have hHC3 := hC'.zModIff c₁' (hT'.stepH4 C)
  have subMemL: |C.exLogCard l| ≤ η := (C.subZeroSubLe hm l (by rw [L2F.mul2, m₀, mul_zero])).trans hl
  have nBound_8: |C'.exLogCard l'| ≤ η :=
    (C'.subZeroSubLe hm₁ l' (by rw [L2F.mul2, C.stepCondId5, m₀', mul_zero])).trans hl'
  have split: ∀ {y y':M.F}, Step5 𝒲 y → Step5 matrixSub_16 y' →
      (APF.RMA.box (C'.stepH4 (C.mvPPoly2 l y)) (C'.mvPPoly2 l' (C.stepH4 y'))) = C'.mvPPoly2 l' (C.mvPPoly2 l (APF.RMA.box y y')) := fun hy hy' => by
    rw [AntiD.stepCondId6 h c c' max6 l hy hy', boxMidEqL (C.mvPPoly2 l _),
      AntiD.stepCondId6 h₁ c₁' c₁ hHC3 l' (hy'.stepH4 C) (hy.mvPPoly2 C l), boxMidEqL]
  refine ⟨{
    N := C'.grA
    mass := C'.topBotLeEq.trans hm₁
    𝒱 := C'.sub118 (C.sub113 𝒲)
    sub60 := C'.sub113 (C.sub118 matrixSub_16)
    closed := AntiD.smsCl h₁ c₁' c₁ hHC3
    closed' := AntiD.smsCl2 c₁' hHC3
    indep := Indep.symm (AntiD.indep18 h₁ c₁' hHC3)
    G y := C'.stepH4 (C.mvPPoly2 l y)
    G' y := C'.mvPPoly2 l' (C.stepH4 y)
    steps y hy := (hy.mvPPoly2 C l).stepH4 C'
    steps' y hy := (hy.stepH4 C).mvPPoly2 C' l'
    small := (C'.stepCondId _).trans_le hl
    qNeAeval := by rwa [C.stepCondId3]
    upper := fun hvAux y y' β hy hy' => ?_
    lower := fun hvAux y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.cardBd206 hm₁ hvAux l' nBound_8 (fun i => C.mvPPoly2 l (APF.RMA.box (y i) (y' i))) β,
      C.cardBd206 hm hvAux l subMemL (fun i => (APF.RMA.box (y i) (y' i))) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.cardBd218 hm₁ hvAux l' nBound_8 ((C.stepCondId5 T').trans m₀') (fun a => by rw [C.stepCondId2, na']) hC' _ β
      fun σ => ?_
    have e: ∀ i, (APF.RMA.box (σ • C.stepH4 T') (C.mvPPoly2 l (APF.RMA.box (y i) (y' i)))) = C.mvPPoly2 l (APF.RMA.box (y i) (APF.RMA.box (σ • T') (y' i))) := fun i => by
      rw [AntiD.stepCondId6 h c c' max6 l (hy i) (hy' i), AntiD.stepCondId6 h c c' max6 l (hy i) (hs σ i),
        AntiD.stepCondId9 h c c' max6 (hT'.smul c' σ) (hy' i), C.stepCondId3, boxMidEqL (C.mvPPoly2 l _),
        boxMidEqL (C.mvPPoly2 l _),
        h₁.elimShiftEq c₁' c₁ ((hT'.stepH4 C).smul c₁' σ) ((hy' i).stepH4 C) ((hy i).mvPPoly2 C l)]
    simp only [e]
    refine C.cardBd218 hm hvAux l subMemL m₀ sumLeMul hC _ β fun τ => ?_
    simp only [fun i => (h.elimShiftEq c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ
end FMS
end APF
end
end

/- P.M98070 -/
section
open Filter Topology
noncomputable section
namespace APF
universe u
open SMS SMS.Sub
variable {R:Type} [CommRing R] {A B ι κ:Type} [Fintype ι] [Fintype κ]
/-- 选取w实现w'.eval U等式 -/
private theorem sm72.subEqEval3 (f:A → B) (w:sm72 R A ι) :
    ∃ w':sm72 R B ι, ∀ (M:SMS.{u} R) (U:B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.comap t) (hw M U)⟩
/-- 选取w实现w'.eval U等式 -/
private theorem sm72.sub174 (w:sm72 R A ι) (κ:Type) [Fintype κ]: ∃ w':sm72 R A (ι × κ),
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), w'.eval U = Sub.pi fun _:κ => w.eval U := by
  have key: ∀ s:Finset κ, ∃ w':sm72 R A (ι × κ), ∀ (M:SMS.{u} R) (U:A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).comap (selA R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(sm72.bot Unit).comap 0, fun _ _ => comapEqTop _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (selA R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [subEqUniv] using key Finset.univ
/-- 选取p实现p.eval U等式 -/
private theorem sm72.subEqEval4 (w:sm72 R A ι) (w':sm72 R A κ): ∃ p:sm72 R A (ι × κ),
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), p.eval U = (w.eval U).rectProd (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := sm72.sub174.{u} w κ
  obtain ⟨b, hb⟩ := sm72.sub174.{u} w' ι
  refine ⟨a.inf (b.comap fun (p:κ × ι) (q:ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [rectProd, ← ha, ← hb]
  rfl
/-- 归纳证最终满足求值条件 -/
theorem sm72.evalMem9 {I:Type*} {l:Filter I} {M:I → SMS.{u} R}
    {𝒱: ∀ i (ι:Type) [Fintype ι], Set ((M i).Sub ι)} (c: ∀ i, SMS.ClA (𝒱 i)) {U: ∀ i, A → (M i).Sub Unit}
    (h: ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w:sm72 R A ι): ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi
/-- 将FMS.rank化为积 -/
theorem FMS.evalSubA {I:Type*} {l:Filter I} [l.NeBot] {M:I → FMS.{u} R} {N:FMS.{u} R}
    {U: ∀ i, A → (M i).Sub Unit} {V:A → N.Sub Unit}
    (lim: ∀ {ι:Type} [Fintype ι] (w:sm72 R A ι), Tendsto (fun i => FMS.rank (M := M i) (w.eval (U i))) l
      (𝓝 (FMS.rank (M := N) (w.eval V))))
    {𝒱 sub60: ∀ i (ι:Type) [Fintype ι], Set ((M i).Sub ι)} (c: ∀ i, SMS.ClA (𝒱 i)) (c': ∀ i, SMS.ClA (sub60 i))
    (h: ∀ i, (M i).Indep (𝒱 i) (sub60 i)) {p p':A → Prop} (hp: ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp': ∀ a, p' a → ∀ᶠ i in l, U i a ∈ sub60 i Unit) {S:N.Sub ι} {T:N.Sub κ}
    (hS:SMS.GeneratedBy (Set.range fun a:Subtype p => V a) ι S) (hT:SMS.GeneratedBy (Set.range fun a:Subtype p' => V a) κ T) :
    FMS.rank (M := N) (S.rectProd T) = FMS.rank S*FMS.rank T := by
  obtain ⟨w, rfl⟩ := (SMS.smsIffSm _ _).1 hS
  obtain ⟨w', rfl⟩ := (SMS.smsIffSm _ _).1 hT
  obtain ⟨s, hs⟩ := sm72.subEqEval3.{u} Subtype.val w
  obtain ⟨t, ht⟩ := sm72.subEqEval3.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := sm72.subEqEval4.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [sm72.evalMem9 c (U := fun i (a:Subtype p) => U i a) (fun a => hp a a.2) w,
    sm72.evalMem9 c' (U := fun i (a:Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']
end APF
end
end

/- P.M52896 -/
section
open Filter Topology Finset
noncomputable section
namespace APF
/-- 由Nat.pair构造pairIndicator -/
def MAI.pairIndicator (n:MAI) (j:ℕ):BinIdx := Nat.pair (Nat.pair n.1 n.2) j
/-- 用有限和定义indicator2 -/
def MAI.indicator2 (k:ℕ) (ω:SampSpace BinIdx) (n:MAI):ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.pairIndicator j):ℕ)*2^(k-1-j)
namespace ClassWarn
/-- 用有限函数等价编码 -/
def equivArrowCongr (k:ℕ):(Fin k → Fin 2) ≃ Fin (2^k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv
/-- 逐项求MAI.indicator2的值 -/
theorem indicator10 (k:ℕ) (ω:SampSpace BinIdx) (n:MAI) :
    MAI.indicator2 k ω n = equivArrowCongr k fun j => ω (n.pairIndicator j) := by
  rw [MAI.indicator2, equivArrowCongr, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁:k-1-(k-1-j) = j := by omega
  have e₂:k-1-j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl
/-- 改写得MAI.indicator2 k ω n<2^k -/
theorem indicatorLtPow (k:ℕ) (ω:SampSpace BinIdx) (n:MAI):MAI.indicator2 k ω n < 2^k := by
  rw [indicator10]; exact Fin.is_lt _
end ClassWarn
/-- 用大小控制积 -/
theorem MAI.szStrictBd (k:ℕ) (ω:SampSpace BinIdx) (n:MAI) :
    CoordAlph.size n*MAI.indicator2 k ω n/2^k < CoordAlph.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2^k)]
    exact Nat.mul_lt_mul_of_pos_left (ClassWarn.indicatorLtPow k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
/-- 组合SampSpace数据得到approx -/
def MAI.approx (k:ℕ) (ω:SampSpace BinIdx):SampSpace MAI := fun n => ⟨_, MAI.szStrictBd k ω n⟩
/-- 由I.biUnion构造smCard2 -/
def MAI.smCard2 (k:ℕ) (I:Finset MAI):Finset BinIdx := I.biUnion fun n => (Finset.range k).image n.pairIndicator
/-- 按条件分段定义pull -/
abbrev PathP.pull (k:ℕ) (x:PathP MAI):PathP BinIdx :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (MAI.approx k) (x t)
namespace ClassWarn
open ContDifferentiable
variable {I I':Finset MAI} {J:Finset BinIdx} {k k':ℕ}
/-- 用外延性得n=n'∧j=j' -/
theorem nE13 {n n':MAI} {j j':ℕ} (h:n.pairIndicator j = n'.pairIndicator j'):n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩
/-- 化简证属于smCard2的判据 -/
theorem smCardIff {b:BinIdx}:b ∈ MAI.smCard2 k I ↔ ∃ n ∈ I, ∃ j < k, n.pairIndicator j = b := by
  simp [MAI.smCard2]
/-- MAI.smCard2包含于MAI.smCard2 -/
theorem smInc (hk:k ≤ k') (hI:I ⊆ I'):MAI.smCard2 k I ⊆ MAI.smCard2 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := smCardIff.1 hb
  smCardIff.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩
/-- 逐项时用逆像控制coordPart J -/
theorem valLeSetoid (hJA:MAI.smCard2 k I ⊆ J):coordPart J ≤ Setoid.comap (MAI.approx k) (coordPart I) := by
  intro ω ω' e
  refine ElimH.valBdIff.2 fun n hn => Fin.ext ?_
  have:MAI.indicator2 k ω n = MAI.indicator2 k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [ElimH.valBdIff.1 e _ (hJA (smCardIff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [MAI.approx, this]
/-- 按各坐标字母数定义样本 -/
def sz3 {N:Type} [CoordAlph N] [DecidableEq N] (J:Finset N) (p:SampSpace N → Prop):ℝ :=
  degMinpoly fun a:(n:J) → Fin (CoordAlph.size (n:N)) => p (extendZero J a)
/-- 逐点，将sz3展开为连乘 -/
theorem szEqProd (hJA:MAI.smCard2 k I ⊆ J) (p:MAI → ℕ → Prop) :
    sz3 J (fun ω => ∀ n ∈ I, p n (MAI.indicator2 k ω n)) = ∏ n ∈ I, degMinpoly fun d:Fin (2^k) => p n d := by
  have mem: ∀ (n:I) (j:Fin k), (n:MAI).pairIndicator j ∈ J := fun n j => hJA (smCardIff.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e:I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj:Function.Injective e := fun q q' h =>
    have := nE13 (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f:(J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj:Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n:I => (inlCongrGt (equivArrowCongr k) fun d => p n d).symm]
  rw [← prod20, ← fibInlGt f surj]
  refine propextSmEq fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [indicator10]
  have:(fun j:Fin k => extendZero J a ((n:MAI).pairIndicator j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]
/-- 将degMinpoly化为上取整 -/
theorem mulEqAdd68 {q m c:ℕ} (hm:0 < m) (hc:c < q):degMinpoly (fun d:Fin m => q*d/m = c) =
    ⌈((c+1:ℕ)/q:ℝ)*m⌉₊ / m - ⌈(c/q:ℝ)*m⌉₊ / m := by
  have hq:(0:ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key: ∀ a d:ℕ, ⌈(a/q:ℝ)*m⌉₊ ≤ d ↔ a ≤ q*d/m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le: ⌈(c/q:ℝ)*m⌉₊ ≤ ⌈((c+1:ℕ)/q:ℝ)*m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top: ⌈((c+1:ℕ)/q:ℝ)*m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [inl3, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d:ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q*d/m = c
    omega
/-- 转换数域证明tendstoEqTop -/
theorem tendstoEqTop {q c:ℕ} (hc:c < q) :
    Tendsto (fun k:ℕ => degMinpoly fun d:Fin (2^k) => q*d/2^k = c) atTop (𝓝 (1/q)) := by
  have pow:Tendsto (fun k:ℕ => ((2^k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim: ∀ a:ℕ, Tendsto (fun k:ℕ => (⌈(a/q:ℝ)*(2^k:ℕ)⌉₊ : ℝ)/(2^k:ℕ)) atTop
      (𝓝 (a/q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => mulEqAdd68 (Nat.two_pow_pos k) hc]
  convert (lim (c+1)).sub (lim c) using 2
  push_cast
  ring
/-- 由propextSmEq推得tendstoSz -/
theorem tendstoSz (I:Finset MAI) (dim29:SampSpace MAI) :
    Tendsto (fun k => sz3 (MAI.smCard2 k I) fun ω => coordPart I (MAI.approx k ω) dim29) atTop
      (𝓝 (1/Fintype.card ((n:I) → Fin (CoordAlph.size (n:MAI))))) := by
  have: ∀ k, (sz3 (MAI.smCard2 k I) fun ω => coordPart I (MAI.approx k ω) dim29) =
      ∏ n ∈ I, degMinpoly fun d:Fin (2^k) => CoordAlph.size n*d/2^k = dim29 n := fun k => by
    rw [← szEqProd subset_rfl fun n d => CoordAlph.size n*d/2^k = dim29 n]
    exact propextSmEq fun a => ElimH.valBdIff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendstoEqTop (dim29 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp
/-- 逐项，将MAI.indicator2化为和 -/
theorem indicator13 (k:ℕ) (ω:SampSpace BinIdx) (n:MAI) :
    MAI.indicator2 (k+1) ω n = 2*MAI.indicator2 k ω n+ω (n.pairIndicator k) := by
  rw [MAI.indicator2, Finset.sum_range_succ, MAI.indicator2, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have:k+1-1-j = k-1-j+1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp
/-- 归纳证MAI.indicator2的上下界 -/
theorem indicatorBd4 (k i:ℕ) (ω:SampSpace BinIdx) (n:MAI):MAI.indicator2 k ω n*2^i ≤ MAI.indicator2 (k+i) ω n ∧
    MAI.indicator2 (k+i) ω n < (MAI.indicator2 k ω n+1)*2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have:(ω (n.pairIndicator (k+i)):ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, indicator13, pow_succ, ← mul_assoc, ← mul_assoc]
    omega
/-- 归纳时用f m控制基数 -/
theorem rangeBd35 {f:ℕ → ℕ} (hf:Monotone f) (m:ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d+1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this
/-- 用商控制sz3 -/
theorem szBd26 (hk:k ≤ k') {n:MAI} (hJA:MAI.smCard2 k {n} ⊆ J) :
    sz3 J (fun ω => MAI.approx k ω n ≠ MAI.approx k' ω n) ≤ CoordAlph.size n/2^k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f:ℕ → ℕ := fun d => CoordAlph.size n*d/2^k with hf
  have mono:Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale: ∀ d, f d = CoordAlph.size n*(d*2^i)/2^(k+i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc sz3 J (fun ω => MAI.approx k ω n ≠ MAI.approx (k+i) ω n)
      ≤ sz3 J fun ω => ∀ n' ∈ ({n}:Finset MAI), f (MAI.indicator2 k ω n') ≠ f (MAI.indicator2 k ω n'+1) := by
        refine mesSmLe fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := indicatorBd4 k i (extendZero J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = degMinpoly fun d:Fin (2^k) => f d ≠ f (d+1) := by
        rw [szEqProd hJA fun _ d => f d ≠ f (d+1), Finset.prod_singleton]
    _ ≤ CoordAlph.size n/2^k := by
        have := rangeBd35 mono (2^k)
        rw [show f (2^k) = CoordAlph.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [inl3, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr
/-- 反证时用和式控制sz3 -/
theorem szBd11 (hk:k ≤ k') (hJA:MAI.smCard2 k I ⊆ J) :
    sz3 J (fun ω => ¬ coordPart I (MAI.approx k ω) (MAI.approx k' ω)) ≤ (∑ n ∈ I, CoordAlph.size n:ℝ)/2^k := by
  rw [Finset.sum_div]
  refine le_trans (mesSmLe fun a h => ?_) ((sumBd4 I fun n a =>
    MAI.approx k (extendZero J a) n ≠ MAI.approx k' (extendZero J a) n).trans (Finset.sum_le_sum fun n hn =>
      szBd26 hk ((smInc le_rfl (Finset.singleton_subset_iff.2 hn)).trans hJA)))
  by_contra! he
  apply h
  rw [ElimH.valBdIff]
  exact he
end ClassWarn
end APF
end
end

/- P.M60369 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace sm72
variable {R:Type} [CommRing R] {A:Type} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 选取w实现w'.eval U等式 -/
theorem subEqInf {J:Type} (s:Finset J) (w:J → sm72 R A ι) :
    ∃ w':sm72 R A ι, ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨(sm72.bot ι).comap 0, fun M U => by simp [eval]⟩
  | cons j s _ ih =>
    obtain ⟨v, e⟩ := ih
    exact ⟨(w j).inf v, fun M U => by simp only [eval, e, Finset.inf_cons]⟩
/-- 选取w实现w'.eval U等式 -/
theorem subEqSubmSys2 (w:sm72 R A ι) (κ:Type) [Fintype κ]: ∃ w':sm72 R A (ι × κ),
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), w'.eval U = SMS.Sub.pi fun _:κ => w.eval U := by
  obtain ⟨v, e⟩ := subEqInf.{u} Finset.univ fun j:κ => w.comap (selA R fun i => (i, j))
  exact ⟨v, fun M U => by rw [e, SMS.Sub.subEqUniv]; rfl⟩
/-- 选取v实现v.eval U等式 -/
theorem subEqEval (w:sm72 R A ι) (w':sm72 R A κ): ∃ v:sm72 R A (ι × κ),
    ∀ (M:SMS.{u} R) (U:A → M.Sub Unit), v.eval U = (w.eval U).rectProd (w'.eval U) := by
  obtain ⟨p, e⟩ := w.subEqSubmSys2.{u} κ
  obtain ⟨p', e'⟩ := w'.subEqSubmSys2.{u} ι
  classical
  exact ⟨p.inf (p'.comap fun (a:κ × ι) (b:ι × κ) => if a = b.swap then 1 else 0), fun M U => by
    rw [SMS.Sub.rectProd, ← e, ← e']
    rfl⟩
end sm72
variable {N:Type} [CoordAlph N] {K:Type} [Field K] {Q:PathP N → Prop}
/-- 选取w满足SMS.GeneratedBy -/
theorem exSmEval {M:FMS.{u} K} {F:PathP N → M.F} {A:Finset N} {ι:Type} [Fintype ι] {S:M.Sub ι}
    (hS:SMS.GeneratedBy (stepSubspsOn Q F A) ι S): ∃ w:sm72 K ({x // Q x} × ℝ) ι, w.eval (sub62 Q F) = S ∧
      ∀ (M':FMS.{u} K) (F':PathP N → M'.F) (𝒰:Set (M'.Sub Unit)),
        (∀ x a, Q x → x.IsFilOn A → (F' x).step a ∈ 𝒰) → SMS.GeneratedBy 𝒰 ι (w.eval (sub62 Q F')) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, on, rfl⟩ := hU
    exact ⟨.gen (⟨x, hx⟩, a), rfl, fun _ _ _ h => .gen (h x a hx on)⟩
  | bot ι => exact ⟨.bot ι, rfl, fun _ _ _ _ => .bot ι⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.inf w', rfl, fun _ _ _ h => (e _ _ _ h).inf (e' _ _ _ h)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, rfl, e⟩, w', rfl, e'⟩ := And.intro h h'
    exact ⟨w.sup w', rfl, fun _ _ _ h => (e _ _ _ h).sup (e' _ _ _ h)⟩
  | map t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.map t, rfl, fun _ _ _ h => (e _ _ _ h).map t⟩
  | comap t _ h =>
    obtain ⟨w, rfl, e⟩ := h
    exact ⟨w.comap t, rfl, fun _ _ _ h => (e _ _ _ h).comap t⟩
end APF
end
end

/- P.M45230 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 要求最终有(W i).w c≤ε -/
def PosMoveAddD.AtTopMes (W:ℕ → PosMoveAddD):Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
/-- 用数乘定义castGtNeSec -/
def PosMoveAddD.castGtNeSec (W:PosMoveAddD) (μ:Measure (ℝ × ℝ)):Measure (ℝ × ℝ) :=
  (Measure.pi fun _:W.s => μ).map fun ω => ∑ c:W.s, W.w c • ω c
section NodeInterpolation
open ProbabilityTheory IsProbabilityLp
variable (W:PosMoveAddD) {μ:Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
/-- 中心极限中函数可测 -/
private theorem sumGt29:Measurable fun ω:W.s → ℝ × ℝ => ∑ c:W.s, W.w c • ω c := by
  fun_prop
/-- 验证总测度等于一 -/
private theorem isProbMeasAux3:IsProbabilityMeasure (W.castGtNeSec μ) := by
  unfold PosMoveAddD.castGtNeSec
  infer_instance
/-- 推出MemLp id 2 (W.castGtNeSec μ) -/
private theorem memLpA (h2:MemLp id 2 μ):MemLp id 2 (W.castGtNeSec μ) := by
  rw [PosMoveAddD.castGtNeSec, memLp_map_measure_iff aestronglyMeasurable_id (sumGt29 W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _:W.s => μ) c)).const_smul (W.w c)
/-- 将charFunDual展开为连乘 -/
private theorem charEqFun (L:StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.castGtNeSec μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, PosMoveAddD.castGtNeSec,
    integral_map (sumGt29 W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp
/-- 改写得∫ z,L z∂μ=0 -/
private theorem intEqZero6 (h2:MemLp id 2 μ) (h0: ∫ z, z ∂μ = 0) (L:StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint:Integrable (fun z:ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]
/-- 由sum_eq_zero推得intId29 -/
private theorem intId29 (h2:MemLp id 2 μ) (h0: ∫ z, z ∂μ = 0) (L:StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z^2 ∂W.castGtNeSec μ = ∫ z, L z^2 ∂μ := by
  have hL (c:W.s):MemLp (fun z => W.w c*L z) 2 μ := (memLp5 h2 L).const_mul _
  have spanUniv_33: ∫ ω, ∑ c:W.s, W.w c*L (ω c) ∂Measure.pi (fun _:W.s => μ) = 0 := by
    have hint (c:W.s):Integrable (fun ω:W.s → ℝ × ℝ => W.w c*L (ω c)) (Measure.pi fun _:W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _:W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _:W.s => μ) (f := L) (by fun_prop),
      intEqZero6 h2 h0, mul_zero]
  have hvar:Var[fun ω => ∑ c:W.s, W.w c*L (ω c); Measure.pi fun _:W.s => μ] =
      ∑ c:W.s, W.w c^2*Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) spanUniv_33, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c^2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (intEqZero6 h2 h0 L)] at hvar
  rw [PosMoveAddD.castGtNeSec, integral_map (sumGt29 W).aemeasurable (by fun_prop), ← hvar]
  simp
/-- 证明积分的收敛性 -/
private theorem tendstoGtDual {W:ℕ → PosMoveAddD} (hW:PosMoveAddD.AtTopMes W) (h2:MemLp id 2 μ)
    (h0: ∫ z, z ∂μ = 0) (L:StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).castGtNeSec μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z^2 ∂μ:ℝ)/2)))) := by
  have hL:AEMeasurable L μ := L.continuous.aemeasurable
  have hL2:MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (memLp5 h2 L)
  have hL0Aux: ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), intEqZero6 h2 h0]
  have ho := charEqPow (μ.map L) hL2 hL0Aux
  rw [integral_map hL (by fun_prop)] at ho
  have hw: ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [charEqFun] using tendstoGtTop45 (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho
end NodeInterpolation
/-- 选取p满足Tendsto -/
theorem PosMoveAddD.AtTopMes.tendstoBd15 {W:ℕ → PosMoveAddD} (hW:PosMoveAddD.AtTopMes W) (μ:Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2:MemLp id 2 μ) (h0: ∫ z, z ∂μ = 0) :
    ∃ p q r:ℝ, p^2 = ∫ z, z.1^2 ∂μ ∧ p*q = ∫ z, z.1*z.2 ∂μ ∧ q^2+r^2 = ∫ z, z.2^2 ∂μ ∧
      ∀ (f:ℝ × ℝ → ℝ) (C:ℝ), Continuous f → (∀ z, |f z| ≤ C*(1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).castGtNeSec μ) atTop (𝓝 (∫ z, f (p*z.1, q*z.1+r*z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := IsProbabilityLp.pow138 fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (IsProbabilityLp.intId17 h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i:ℕ):IsProbabilityMeasure ((W i).castGtNeSec μ) := isProbMeasAux3 (W i)
  have hchar (L:StrongDual ℝ (ℝ × ℝ)):Tendsto (fun i => charFunDual ((W i).castGtNeSec μ) L) atTop
      (𝓝 (charFunDual (IsProbabilityLp.mes5 p q r) L)) := by
    have hQ:(L (1, 0)*p+L (0, 1)*q)^2+(L (0, 1)*r)^2 = ∫ z, L z^2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (IsProbabilityLp.eval64 L z)),
        IsProbabilityLp.intId17 h2, ← hp, ← hq, ← hr]
      ring
    rw [IsProbabilityLp.charEqCexp, hQ]
    exact tendstoGtDual hW h2 h0 L
  have hbound (i:ℕ): ∫ z, f z^2 ∂(W i).castGtNeSec μ ≤ 2*C^2*(1+(∫ z, z.1^2 ∂μ + ∫ z, z.2^2 ∂μ)) := by
    have h₁: ∫ z, z.1^2 ∂(W i).castGtNeSec μ = ∫ z, z.1^2 ∂μ :=
      intId29 (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂: ∫ z, z.2^2 ∂(W i).castGtNeSec μ = ∫ z, z.2^2 ∂μ :=
      intId29 (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact IsProbabilityLp.intBd8 (memLpA (W i) h2) hf hC
  rw [← IsProbabilityLp.intEqReal p q r hf]
  exact IsProbabilityLp.tendstoGtTop35 (IsProbabilityLp.tendstoGtTop38 hchar) hf
    (fun i => IsProbabilityLp.memLp4 (memLpA (W i) h2) hf hC)
    (IsProbabilityLp.memLp4 (IsProbabilityLp.memMes p q r) hf hC) hbound
end APF
end
end
