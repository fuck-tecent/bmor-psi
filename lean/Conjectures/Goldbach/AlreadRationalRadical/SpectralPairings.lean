import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveExtremality
import Conjectures.Goldbach.AlreadRationalRadical.WittZeroLoci

/-! 研究相容模型的谱表示及其在重编号下的保持性，用测度比较控制配对。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M29647 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
variable {A B C W X Y Z:PHM a}
/-- pairing的对称性 -/
theorem matIdEq4 (A B:PHM a):pairing A B = pairing B A := matE _ _
/-- 推出pairing A A=radius (A.f 0)^2 -/
theorem tendstoGtTop9 (A:PHM a):pairing A A = radius (A.f 0)^2 := matEqPow _
/-- 改写得0≤pairing A A -/
theorem valNonneg76 (A:PHM a):0 ≤ pairing A A := by rw [tendstoGtTop9]; positivity
/-- 推出pairing (c•A) B=c*pairing A B -/
theorem mul49 (c:ℝ≥0) (A B:PHM a):pairing (c • A) B = c*pairing A B := mat4 c _ _
/-- 推出pairing A (c•B)=c*pairing A B -/
theorem mul86 (c:ℝ≥0) (A B:PHM a):pairing A (c • B) = c*pairing A B := matE2 c _ _
/-- 改写得pairing A B=pairing A' B' -/
theorem eqvEqvEq {A' B':PHM a} (h:PHM.Eqv A A') (h':PHM.Eqv B B'):pairing A B = pairing A' B' := by
  rw [pairing, h.1, h'.1]
/-- 按定义得PHM.Eqv A A -/
theorem eqvA2 (A:PHM a):PHM.Eqv A A := ⟨rfl, rfl⟩
/-- 点与超平面中有PHM.Eqv B A -/
theorem eqvA (h:PHM.Eqv A B):PHM.Eqv B A := ⟨h.1.symm, h.2.symm⟩
/-- 点与超平面中有PHM.Eqv A C -/
theorem eqvE (h:PHM.Eqv A B) (h':PHM.Eqv B C):PHM.Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
/-- 推出PHM.Eqv (c•A) (c•B) -/
theorem eqvSmul (h:PHM.Eqv A B) (c:ℝ≥0):PHM.Eqv (c • A) (c • B) := ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
/-- 点与超平面中有PHM.Eqv Z Z' -/
theorem eqv23 {Z':PHM a} (h:IsBoxSum X Y Z) (h':IsBoxSum X Y Z'):PHM.Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
/-- 化简得Compatible (c•A) B -/
theorem xSmul (h:Compatible A B) (c:ℝ≥0):Compatible (c • A) B := by
  simpa only [PHM.xId5] using h.smul c 1
/-- 推出Compatible A (c•B) -/
theorem boxCond (h:Compatible A B) (c:ℝ≥0):Compatible A (c • B) := (xSmul h.symm c).symm
/-- 将pairing化为和 -/
theorem add161 (h:IsBoxSum X Y Z) (hX:Compatible X W) (hY:Compatible Y W):pairing W Z = pairing W X+pairing W Y := by
  rw [matIdEq4 W, matIdEq4 W, matIdEq4 W, h.tendstoGtTop4 hX hY]
/-- 推出Compatible Z X -/
theorem box8 (h:IsBoxSum X Y Z):Compatible Z X := h.topBoxH (topSmul X) h.1.symm
/-- 推出Compatible Z Y -/
theorem eqv22 (h:IsBoxSum X Y Z):Compatible Z Y := h.topBoxH h.1 (topSmul Y)
/-- 用配对展开距离平方 -/
theorem distEqAdd (A B:PHM a):dist (A.f 0) (B.f 0)^2 = pairing A A+pairing B B-2*pairing A B := by
  rw [intIoi, tendstoGtTop9, tendstoGtTop9]
/-- 将dist化为距离 -/
theorem dist48 (h:Compatible A B):dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, A.matEqMatEq (evMono 0),
    B.matEqMatEq (evMono 0), h.matEqInt3 (evMono 0)]
/-- 改写证双向比较得PHM.Eqv A B -/
theorem eqv16 (h:Compatible A B) (h0:pairing A A+pairing B B-2*pairing A B ≤ 0):PHM.Eqv A B := by
  have hf:dist (A.f 0) (B.f 0) = 0 := by
    rw [← distEqAdd] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact ⟨dist_eq_zero.1 hf, dist_eq_zero.1 ((dist48 h).trans hf)⟩
/-- 由同余性得IsBoxSum X' Y' Z' -/
theorem box2 {X' Y' Z':PHM a} (h:IsBoxSum X Y Z) (hX:PHM.Eqv X X') (hY:PHM.Eqv Y Y') (hZImpl:PHM.Eqv Z Z') :
    IsBoxSum X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hX.1, ← hY.1, ← hZImpl.1, h.2.1], by rw [← hX.2, ← hY.2, ← hZImpl.2, h.2.2]⟩
/-- 线性组合得IsBoxSum A B C -/
theorem box9 (hAB:Compatible A B) (hAC:Compatible A C) (hBC:Compatible B C) (h₁:pairing C A = pairing A A+pairing B A)
    (h₂:pairing C B = pairing A B+pairing B B) (h₃:pairing C C = pairing A C+pairing B C):IsBoxSum A B C := by
  have hs := boxCondBox hAB
  refine box2 hs (eqvA2 _) (eqvA2 _) (eqv16 (hs.topBoxH hAC hBC) ?_)
  rw [hs.tendstoGtTop4 hAC hBC, hs.tendstoGtTop4 (box8 hs).symm (eqv22 hs).symm,
    add161 hs (topSmul A) hAB.symm, add161 hs hAB (topSmul B)]
  linarith [matIdEq4 A C, matIdEq4 B C]
/-- 构造IsBoxSum所需见证 -/
theorem boxGe (h:Compatible A B):IsBoxSum A ((0:ℝ≥0) • B) A :=
  ⟨boxCond h 0, by simp, by simp⟩
/-- 化简验证PHM.Eqv -/
theorem eqvGe (h:Compatible A B) (h0:pairing A A ≤ 0):PHM.Eqv A ((0:ℝ≥0) • B) :=
  eqv16 (boxCond h 0) (by simpa [mul49, mul86] using h0)
/-- 线性组合得IsBoxSum D V D' -/
theorem box7 {P D D' V R R':PHM a} (h:IsBoxSum P D R) (h':IsBoxSum P D' R') (hV:IsBoxSum R V R') :
    IsBoxSum D V D' := by
  have hCardLeR := (box8 hV).symm
  have hP: ∀ {W}, Compatible P W → Compatible R W → Compatible R' W → Compatible D W ∧ Compatible V W ∧ Compatible D' W ∧
      pairing D' W = pairing D W+pairing V W := fun {W} h₁ h₂ h₃ => by
    have hD := h.topBox2 h₁ h₂
    have hV' := hV.topBox2 h₂ h₃
    have hD' := h'.topBox2 h₁ h₃
    refine ⟨hD, hV', hD', ?_⟩
    linarith [h.tendstoGtTop4 h₁ hD, hV.tendstoGtTop4 h₂ hV', h'.tendstoGtTop4 h₁ hD']
  have a₁ := hP (topSmul P) (box8 h) (box8 h')
  have a₂ := hP (box8 h).symm (topSmul R) hCardLeR.symm
  have a₃ := hP (box8 h').symm hCardLeR (topSmul R')
  have b₁ := hP a₁.1.symm a₂.1.symm a₃.1.symm
  have b₂ := hP a₁.2.1.symm a₂.2.1.symm a₃.2.1.symm
  have b₃ := hP a₁.2.2.1.symm a₂.2.2.1.symm a₃.2.2.1.symm
  exact box9 b₂.1 b₃.1 b₃.2.1 b₁.2.2.2 b₂.2.2.2 b₃.2.2.2
/-- 由comp_def推得tendstoGtLim -/
private theorem tendstoGtLim {E:Type*} [MetricSpace E] [RMA E] {x y:ℕ → E} {x' y':E}
    (hx:Tendsto x atTop (𝓝 x')) (hy:Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => cPair (x n) (y n)) atTop (𝓝 (cPair x' y')) := by
  simpa only [Function.comp_def] using (contGtMat.tendsto (x', y')).comp (hx.prodMk_nhds hy)
/-- 由comp_def推得tendstoGeDist -/
private theorem tendstoGeDist {E:Type*} [MetricSpace E] [RMA E] [CAT0 E] {x y:ℕ → E} {x' y':E}
    (hx:Tendsto x atTop (𝓝 x')) (hy:Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => (APF.RMA.box (x n) (y n))) atTop (𝓝 (APF.RMA.box x' y')) := by
  simpa only [Function.comp_def] using (contGt.tendsto (x', y')).comp (hx.prodMk_nhds hy)
/-- 定义sf3 -/
def sf3 (A:ℕ → PHM a) (B:PHM a):Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
/-- 构造sf3所需见证 -/
theorem const4 (B:PHM a):sf3 (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
/-- 验证tendstoGtTop4 -/
theorem sf3.tendstoGtTop4 {A:ℕ → PHM a} (h:sf3 A B) (W:PHM a) :
    Tendsto (fun n => pairing (A n) W) atTop (𝓝 (pairing B W)) :=
  tendstoGtLim h.1 tendsto_const_nhds
/-- 验证tendstoGtTop9 -/
theorem sf3.tendstoGtTop9 {A:ℕ → PHM a} (h:sf3 A B) :
    Tendsto (fun n => PHM.pairing (A n) (A n)) atTop (𝓝 (PHM.pairing B B)) :=
  tendstoGtLim h.1 h.1
/-- 构造sf3所需见证 -/
theorem sf3.shift {A:ℕ → PHM a} (h:sf3 A B) (k:ℕ):sf3 (fun n => A (n+k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
/-- 构造sf3所需见证 -/
theorem limE2 {c:ℕ → ℝ≥0} {c':ℝ≥0} {A:ℕ → PHM a} (hc:Tendsto c atTop (𝓝 c')) (h:sf3 A B) :
    sf3 (fun n => c n • A n) (c' • B) :=
  ⟨(RMA.contGe.tendsto (c', B.f 0)).comp (hc.prodMk_nhds h.1),
    (RMA.contGe.tendsto (c', B.h 0)).comp (hc.prodMk_nhds h.2)⟩
/-- 化简得sf3 Z Z' -/
theorem sf61 {X Y Z:ℕ → PHM a} {X' Y' Z':PHM a} (h: ∀ n, IsBoxSum (X n) (Y n) (Z n))
    (h':IsBoxSum X' Y' Z') (hX:sf3 X X') (hY:sf3 Y Y'):sf3 Z Z' := by
  constructor
  · simp only [(h _).2.1, h'.2.1]
    exact tendstoGeDist hX.1 hY.1
  · simp only [(h _).2.2, h'.2.2]
    exact tendstoGeDist hX.2 hY.2
/-- 点与超平面中有Le X' Y' -/
theorem evTopLeLeft {X Y:ℕ → PHM a} {X' Y':PHM a} (h: ∀ᶠ n in atTop, Le (X n) (Y n))
    (ec2: ∀ m n, Compatible (X m) (X n)) (hXY: ∀ m n, Compatible (X m) (Y n)) (ec3: ∀ m n, Compatible (Y m) (Y n))
    (hX:sf3 X X') (hY:sf3 Y Y'):Le X' Y' := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  exact Le.ecA (fun n => hk (n+k) (Nat.le_add_left k n)) (fun _ _ => ec2 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => ec3 _ _) (hX.shift k) (hY.shift k)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 用和控制sMon7 -/
theorem addBd148 {R D π:PHM a} (hX:IsBoxSum R D X) (hA:IsBoxSum R C A) (eqv52:Compatible X A) (hR:Compatible R π)
    (eqv57:Compatible X π) (eqv59:Compatible A π):sMon7 X A π ≤ (pairing X π-pairing A π)/2+pairing C π := by
  have hD := hX.topBox2 hR eqv57
  have hC := hA.topBox2 hR eqv59
  have hXR := box8 hX
  have hXC := (hA.topBox2 hXR.symm eqv52.symm).symm
  have h := submonBd (boxGe (topSmul X)) hA hXR hXC (xSmul hXR 0) (xSmul hXC 0) π
  rw [sMon2 hX hD, sMonE _ C, sMon2 (boxGe hXC.symm).symm hC] at h
  linarith [hX.tendstoGtTop4 hR hD, hA.tendstoGtTop4 hR hC]
/-- 改写得A.S^2=(p-1)^2*pairing A A/2 -/
theorem pow368 (h:A.IsStarExtremal):A.S^2 = (p-1)^2*pairing A A/2 := by
  classical
  have h₁ := (topSmul A).mat87 OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, matEqPow] at h₁
  rw [S, h, mul_pow, h₁]
  ring
/-- 用和控制乘(p+1)的积 -/
theorem addBd180 [IsAlgClosed K] (hM:M.mass = 1) {P R:PHM a} (hP:P.IsStarExtremal) (hR:R.IsStarExtremal)
    (h:Compatible P R):(p+1)*pairing P R ≤ p*pairing P P+pairing R R := by
  have h₁ := completionBd hM P hR
  have h₂:P.S^2 ≤ completionE P R^2 := pow_le_pow_left₀ (valNN _) h₁ 2
  rw [pow368 hP, completionEqPow h, ← tendstoGtTop9, ← tendstoGtTop9] at h₂
  linarith
end APF.ResGeo.CompatRing
end
end

/- P.M86498 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- MesEquiv含E及Q -/
structure MesEquiv (X P₀:PHM a) (lo:ℝ) (D:Set ℝ) where
  E:ℝ → PHM a
  Q:ℝ → PHM a
  compatA:Compatible P₀ X
  base: ∀ t ∈ D, Compatible (E t) X
  hMem_14: ∀ t ∈ D, Compatible (E t) P₀
  compat: ∀ s ∈ D, ∀ t ∈ D, Compatible (E s) (E t)
  mono: ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  suppE: ∀ s ∈ D, ∀ t ∈ D, s ≤ t → pairing (E s) (E t) = pairing (E s) (E s)
  bot: ∀ t ∈ D, t < lo → pairing (E t) (E t) = 0
  top: ∀ t ∈ D, p*lo ≤ t → PHM.Eqv (E t) P₀
  sum: ∀ t ∈ D, IsBoxSum P₀ (((p:ℝ≥0)-1) • E t) (Q t)
  lower: ∀ t ∈ D, Le ((min t (p*lo)).toNNReal • X) (Q t)
  upper: ∀ t ∈ D, lo ≤ t → Le (Q t) ((p*t).toNNReal • X)
namespace MesEquiv
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀:PHM a} {lo:ℝ} {D:Set ℝ} (R:MesEquiv X P₀ lo D)
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 由单调性比较pairing的取值 -/
theorem monoCompatLe {s t} (hs:s ∈ D) (ht:t ∈ D) (h:s ≤ t):pairing (R.E s) (R.E s) ≤ pairing (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).leNonnegRightNonnegLe (R.compat s hs t ht) (topSmul _)
  rwa [R.suppE s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出Compatible (R.Q t) W -/
theorem sumA12 {t} (ht:t ∈ D) {W} (h₀:Compatible P₀ W) (h:Compatible (R.E t) W):Compatible (R.Q t) W :=
  (R.sum t ht).topBoxH h₀ (xSmul h _)
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 选取Y满足Compatible -/
theorem differentiableAtE {u:ℕ → ℝ} (hu:Antitone u) (hD: ∀ k, u k ∈ D) :
    ∃ Y, sf3 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compatible (R.E (u k)) W) → Compatible Y W := by
  let G:ℕ → ℝ := fun k => pairing (R.E (u k)) (R.E (u k))
  have hG:Antitone G := fun i j h => R.monoCompatLe (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact valNonneg76 _⟩
  have hCauchySeqEqBy:CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε^2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [distEqAdd, R.suppE _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := exLimSig _ (fun m k => R.compat _ (hD m) _ (hD k)) hCauchySeqEqBy
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩
include R in
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 在点与超平面中选取R -/
theorem wittVec32 (hD:Dense D): ∃ R':MesEquiv X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => pairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu hCoeffEqMulValInv hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE hEcAux using fun t => R.differentiableAtE (hu t).antitone fun k => (hCoeffEqMulValInv t k).2
  have uD: ∀ t k, u t k ∈ D := fun t k => (hCoeffEqMulValInv t k).2
  have unitsEqMul: ∀ t k, t < u t k := fun t k => (hCoeffEqMulValInv t k).1
  have ev: ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have continuousGtFderiv: ∀ t, ∀ d ∈ D, Compatible (E t) (R.E d) := fun t d hd => hEcAux t _ fun k => R.compat _ (uD t k) d hd
  have subalgebraMatrixOfReal: ∀ s t, Compatible (E s) (E t) := fun s t => hEcAux s _ fun k => (continuousGtFderiv t _ (uD s k)).symm
  have c₀: ∀ t, Compatible (E t) P₀ := fun t => hEcAux t _ fun k => R.hMem_14 _ (uD t k)
  have isUnitComap: ∀ t m k, Compatible (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁: ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    evTopLeLeft ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (isUnitComap t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => topSmul _) (hE t) (const4 _)
  have le₂: ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    evTopLeLeft (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (unitsEqMul t k).le)) (fun _ _ => topSmul _)
      (fun _ k => R.compat d hd _ (uD t k)) (isUnitComap t) (const4 _) (hE t)
  have hCompat_3: ∀ t, ∀ d ∈ D, t < d → pairing (E t) (R.E d) = pairing (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).tendstoGtTop4 _) ((hE t).tendstoGtTop9.congr'
      ((ev h).mono fun k hk => (R.suppE _ (uD t k) d hd hk.le).symm))
  have sq₁: ∀ t, ∀ d ∈ D, t < d → pairing (E t) (E t) ≤ pairing (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).tendstoGtTop9 ((ev h).mono fun k hk => R.monoCompatLe (uD t k) hd hk.le)
  have hs: ∀ t, Compatible P₀ (((p:ℝ≥0)-1) • E t) := fun t => boxCond (c₀ t).symm _
  have hQ: ∀ t, sf3 (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    sf61 (fun k => R.sum _ (uD t k)) (boxCondBox _) (const4 _) (limE2 tendsto_const_nhds (hE t))
  have hSum27: ∀ t k, Compatible (R.Q (u t k)) X := fun t k => R.sumA12 (uD t k) R.compatA (R.base _ (uD t k))
  have hCompat: ∀ t m k, Compatible (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.sumA12 (uD t m) (R.sumA12 (uD t k) (topSmul _) (R.hMem_14 _ (uD t k))).symm
      (R.sumA12 (uD t k) (R.hMem_14 _ (uD t m)).symm (isUnitComap t k m)).symm
  let R':MesEquiv X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      compatA := R.compatA
      base := fun t _ => hEcAux t _ fun k => R.base _ (uD t k)
      hMem_14 := fun t _ => c₀ t
      compat := fun s _ t _ => subalgebraMatrixOfReal s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.reflA _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (subalgebraMatrixOfReal s t)
      suppE := fun s _ t _ h => by
        have := (hE t).tendstoGtTop4 (E s)
        simp only [matIdEq4 _ (E s), hCompat_3 s _ (uD t _) (h.trans_lt (unitsEqMul t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (valNonneg76 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (unitsEqMul t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => boxCondBox _
      lower := fun t _ =>
        evTopLeLeft (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (topSmul X).smul _ _)
          (fun _ k => xSmul (hSum27 t k).symm _) (hCompat t)
          (limE2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (const4 X)) (hQ t)
      upper := fun t _ h =>
        evTopLeLeft (.of_forall fun k => R.upper _ (uD t k) (h.trans (unitsEqMul t k).le)) (hCompat t)
          (fun m _ => boxCond (hSum27 t m) _) (fun _ _ => (topSmul X).smul _ _) (hQ t)
          (limE2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (const4 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.monoCompatLe trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).tendstoGtTop9.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (unitsEqMul t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end MesEquiv
end APF.ResGeo.CompatRing
end
end

/- P.M78425 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 点与超平面中有PHM.Eqv Y Y' -/
theorem eqv32 {X Y Y' Z:PHM a} (h:IsBoxSum X Y Z) (h':IsBoxSum X Y' Z):PHM.Eqv Y Y' :=
  ⟨h.differentiableGtEval.1.trans h'.differentiableGtEval.1.symm, h.differentiableGtEval.2.trans h'.differentiableGtEval.2.symm⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM:M.mass = 1)
include hM
/-- 改写证V'换成V不改变pairing -/
theorem boxCondHVEq {P R R' V V':PHM a} (hP:P.IsStarExtremal) (hR:R.IsStarExtremal) (hV:IsBoxSum P V R)
    (hV':IsBoxSum P V' R') (h:Le R R') (h':Le R' ((p:ℝ≥0) • P)):pairing V V' = pairing V V := by
  have commuteMatrix := (box8 hV).symm
  have hEqv8 := eqv22 hV
  have hBox:Compatible R' V := (hV.topBox2 (box8 hV').symm h.topBoxH).symm
  have h₁ := h.leNonnegRightNonnegLe hEqv8 hBox
  have h₂ := h'.leNonnegRightNonnegLe hBox (xSmul hV.1 _)
  have h₃ := addBd180 hM hP hR commuteMatrix
  have h₄ := add161 hV (topSmul P) hV.1.symm
  have h₅ := hV.tendstoGtTop4 commuteMatrix hEqv8.symm
  have h₆ := hV.tendstoGtTop4 hV.1 (topSmul V)
  have h₇ := hV'.tendstoGtTop4 hV.1 (hV'.topBox2 hV.1 hBox)
  rw [mul49, NNReal.coe_natCast] at h₂
  rw [matIdEq4 V R] at h₅
  rw [matIdEq4 V V']
  rw [h₅, h₄] at h₃
  linarith
/-- 反证证MesEquiv非空 -/
theorem sgEqApp {X P₀:PHM a} {lo:ℝ} {D:Set ℝ} (Q:ℝ → PHM a) (hP:P₀.IsStarExtremal)
    (compatA:Compatible P₀ X) (base: ∀ t ∈ D, Compatible (Q t) X) (compat: ∀ s ∈ D, ∀ t ∈ D, Compatible (Q s) (Q t))
    (placeA: ∀ t ∈ D, (Q t).IsStarExtremal) (ge: ∀ t ∈ D, Le P₀ (Q t)) (le: ∀ t ∈ D, Le (Q t) ((p:ℝ≥0) • P₀))
    (mono: ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot: ∀ t ∈ D, t < lo → Q t = P₀)
    (top: ∀ t ∈ D, p*lo ≤ t → Q t = (p:ℝ≥0) • P₀)
    (lower: ∀ t ∈ D, Le ((min t (p*lo)).toNNReal • X) (Q t))
    (upper: ∀ t ∈ D, lo ≤ t → Le (Q t) ((p*t).toNNReal • X)):Nonempty (MesEquiv X P₀ lo D) := by
  have hex: ∀ t, ∃ V, t ∈ D → IsBoxSum P₀ V (Q t) := fun t => by
    by_cases h:t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp:(1:ℝ≥0) < p := by exact_mod_cast (Fact.out:p.Prime).one_lt
  have hc:(p:ℝ≥0)-1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hCompat_5: ∀ s ∈ D, ∀ t ∈ D, Compatible (V s) (Q t) := fun s hs t ht =>
    (hV s hs).topBox2 (ge t ht).topBoxH (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p:ℝ≥0)-1)⁻¹ • V t
    Q := Q
    compatA := compatA
    base := fun t ht => xSmul ((hV t ht).topBox2 compatA (base t ht)) _
    hMem_14 := fun t ht => xSmul (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).topBox2 (hV s hs).1 (hCompat_5 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, box7 (hV s hs) (hV t ht) hW⟩ _
    suppE := fun s hs t ht h => by
      simp only [mul49, mul86]
      rw [boxCondHVEq hM hP (placeA s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := eqv32 (bot t ht h ▸ hV t ht) (boxGe (topSmul P₀))
      simp [mul49, mul86, eqvEqvEq h₁ h₁]
    top := fun t ht h => by
      have h₀ := box3 P₀ 1 ((p:ℝ≥0)-1)
      rw [PHM.xId5, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := eqvSmul (eqv32 (top t ht h ▸ hV t ht) h₀) ((p:ℝ≥0)-1)⁻¹
      rwa [PHM.mul29, inv_mul_cancel₀ hc, PHM.xId5] at h₁
    sum := fun t ht => by
      rw [PHM.mul29, mul_inv_cancel₀ hc, PHM.xId5]
      exact hV t ht
    lower := lower
    upper := upper }⟩
end APF.ResGeo.CompatRing
end
end

/- P.M44995 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
/-- 按条件筛出BddWt -/
def BddWt {p:ℕ}:Type := {γ:ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace BddWt
variable {p:ℕ}
/-- 按定义证BddAbove可测 -/
theorem msGtAbove (c:ℝ≥0):Measurable (fun _:ℝ => c) ∧ BddAbove ((fun _:ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
/-- 组合BddWt数据得到const -/
def const (c:ℝ≥0):BddWt (p := p) := ⟨fun _ => c, msGtAbove c⟩
/-- 按定义证γ.1可测 -/
theorem msAbove2 (γ γ':BddWt (p := p)):Measurable (fun μ => γ.1 μ+γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ+γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C+C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
/-- 组合BddWt数据得到add -/
def add (γ γ':BddWt (p := p)):BddWt (p := p) := ⟨_, msAbove2 γ γ'⟩
/-- 按定义证γ.1可测 -/
theorem msAbove (c:ℝ≥0) (γ:BddWt (p := p)):Measurable (fun μ => c*γ.1 μ) ∧
    BddAbove ((fun μ => c*γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c*C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
/-- 组合BddWt数据得到smul -/
def smul (c:ℝ≥0) (γ:BddWt (p := p)):BddWt (p := p) := ⟨_, msAbove c γ⟩
/-- 按定义证γ.1可测 -/
theorem msAbove3 (γ γ':BddWt (p := p)):Measurable (fun μ => γ.1 μ-γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ-γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
/-- 组合BddWt数据得到logbPr -/
def logbPr (γ γ':BddWt (p := p)):BddWt (p := p) := ⟨_, msAbove3 γ γ'⟩
/-- 按条件分段定义logbPr2 -/
def logbPr2 (p:ℕ) (t μ:ℝ):ℝ := if t = 0 then 0 else μ*(p:ℝ) ^ ⌈Real.logb p (t/μ)⌉
/-- 分类证logbPr2可测 -/
theorem msPr [Fact p.Prime] (γ:BddWt (p := p)):Measurable (fun μ => (logbPr2 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (logbPr2 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ:Measurable fun μ => (γ.1 μ:ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p*C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n:ℤ => (p:ℝ)^n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle:(γ.1 μ:ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, logbPr2]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := RpowLtLtLogb.zModIff hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
/-- 组合BddWt数据得到prPr -/
def prPr [Fact p.Prime] (γ:BddWt (p := p)):BddWt (p := p) := ⟨_, msPr γ⟩
/-- 通过logbPr构造logbSmul -/
def logbSmul [Fact p.Prime] (γ:BddWt (p := p)):BddWt (p := p) := γ.prPr.logbPr (γ.smul ((p+1)/2))
/-- 用logbPr定义smulPr -/
def smulPr [Fact p.Prime] (γ:BddWt (p := p)):BddWt (p := p) := (γ.smul ((p+1)/2)).logbPr γ.prPr
/-- 用积分定义mesPr -/
def mesPr (γ:BddWt (p := p)) (m:Measure ℝ):ℝ := ∫ μ, 2*((p+1)*γ.1 μ/2-logbPr2 p (γ.1 μ) μ)^2 ∂m
end BddWt
/-- 定义LogbPr -/
def LogbPr (p:ℕ) (m:Measure ℝ) (l:ℝ≥0):Prop := 0 < l ∧ m {μ | BddWt.logbPr2 p l μ = l} = 0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- SpectralRep含m及fin -/
structure SpectralRep (X:PHM a) where
  m:Measure ℝ
  fin:IsFiniteMeasure m
  supp:m (Set.Ico 1 (p:ℝ))ᶜ = 0
  ofWt:BddWt (p := p) → PHM a
  add: ∀ γ γ' bs2:BddWt, (∀ μ, bs2.1 μ = γ.1 μ+γ'.1 μ) → (ofWt γ).IsBoxSum (ofWt γ') (ofWt bs2)
  smul: ∀ (c:ℝ≥0) (γ γ':BddWt), (∀ μ, γ'.1 μ = c*γ.1 μ) → (ofWt γ').Eqv (c • ofWt γ)
  pairing_ofWeight_eq_integral: ∀ γ γ', (ofWt γ).pairing (ofWt γ') = ∫ μ, (γ.1 μ*γ'.1 μ:ℝ) ∂m
  one:(ofWt (.const 1)).Eqv X
  isStarExtremal_indicator: ∀ (I:Set ℝ) (γ:BddWt), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (ofWt γ).IsStarExtremal
namespace SpectralRep
open PHM CompatRing
variable {X:PHM a} (B:SpectralRep X)
/-- 按定义验证Compatible -/
theorem topBoxH (γ γ'):Compatible (B.ofWt γ) (B.ofWt γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
/-- 推出(B.ofWt (.const l)).Eqv (l•X) -/
theorem constEqv (l:ℝ≥0):(B.ofWt (.const l)).Eqv (l • X) :=
  eqvE (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqvSmul B.one l)
/-- μ属于Set.Ico -/
theorem evalAdj2: ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1:ℝ) p := B.supp
/-- 由几乎处处相等替换积分 -/
theorem intId9 {f g:ℝ → ℝ} (h: ∀ μ ∈ Set.Ico (1:ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.evalAdj2.mono h)
/-- 用hC推出MemLp -/
theorem memLp2 (γ:BddWt (p := p)):MemLp (fun μ => (γ.1 μ:ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.evalAdj2.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
/-- 点与超平面中γ.1可积 -/
theorem intgGtReal (γ γ':BddWt (p := p)):Integrable (fun μ => (γ.1 μ*γ'.1 μ:ℝ)) B.m :=
  (B.memLp2 γ).integrable_mul (B.memLp2 γ')
/-- 环化简，把积分化为和 -/
theorem constMul (s t:ℝ) (γ γ':BddWt (p := p)): ∫ μ, (s*γ.1 μ-t*γ'.1 μ:ℝ)^2 ∂B.m =
    s^2*pairing (B.ofWt γ) (B.ofWt γ)+t^2*pairing (B.ofWt γ') (B.ofWt γ') -
      2*s*t*pairing (B.ofWt γ) (B.ofWt γ') := by
  have h₁ := (B.intgGtReal γ γ).const_mul (s^2)
  have h₂ := (B.intgGtReal γ' γ').const_mul (t^2)
  have h₃ := (B.intgGtReal γ γ').const_mul (2*s*t)
  simp only [B.pairing_ofWeight_eq_integral, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.intId9 fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
/-- 把积分化为和 -/
theorem sSupE (γ γ':BddWt (p := p)): ∫ μ, (γ.1 μ-γ'.1 μ:ℝ)^2 ∂B.m =
    pairing (B.ofWt γ) (B.ofWt γ)+pairing (B.ofWt γ') (B.ofWt γ')-2*pairing (B.ofWt γ) (B.ofWt γ') := by
  simpa using B.constMul 1 1 γ γ'
/-- 验证幂满足dist -/
theorem distEqSm (γ γ'):dist ((B.ofWt γ).f 0) ((B.ofWt γ').f 0)^2 = ∫ μ, (γ.1 μ-γ'.1 μ:ℝ)^2 ∂B.m ∧
    dist ((B.ofWt γ).h 0) ((B.ofWt γ').h 0)^2 = ∫ μ, (γ.1 μ-γ'.1 μ:ℝ)^2 ∂B.m := by
  rw [dist48 (B.topBoxH γ γ'), distEqAdd, sSupE, and_self]
/-- 由单调性验证PHM.Eqv -/
theorem eqv24 {γ γ':BddWt} (h:γ.1 =ᵐ[B.m] γ'.1):PHM.Eqv (B.ofWt γ) (B.ofWt γ') := by
  refine eqv16 (B.topBoxH γ γ') (le_of_eq ?_)
  rw [← sSupE]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
/-- 由单调性验证IsBoxSum -/
theorem box5 {γ γ' bs2:BddWt} (h: ∀ μ ∈ Set.Ico (1:ℝ) p, bs2.1 μ = γ.1 μ+γ'.1 μ) :
    IsBoxSum (B.ofWt γ) (B.ofWt γ') (B.ofWt bs2) :=
  box2 (B.add γ γ' (γ.add γ') fun _ => rfl) (eqvA2 _) (eqvA2 _)
    (B.eqv24 (B.evalAdj2.mono fun μ hμ => (h μ hμ).symm))
/-- 由单调性验证PHM.Eqv -/
theorem eqv26 {c:ℝ≥0} {γ γ':BddWt} (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ'.1 μ = c*γ.1 μ) :
    PHM.Eqv (B.ofWt γ') (c • B.ofWt γ) :=
  eqvE (B.eqv24 (γ' := γ.smul c) (B.evalAdj2.mono h)) (B.smul c γ _ fun _ => rfl)
/-- 推出Le (B.ofWt γ) (B.ofWt γ') -/
theorem logbBox {γ γ':BddWt} (h: ∀ μ ∈ Set.Ico (1:ℝ) p, γ.1 μ ≤ γ'.1 μ):Le (B.ofWt γ) (B.ofWt γ') :=
  ⟨B.ofWt (γ'.logbPr γ), B.box5 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
/-- 由APF.RMA.box构造subMemL -/
def subMemL (γ γ':BddWt (p := p)) (i:ℕ):M.F := (APF.RMA.box ((B.ofWt γ).f i) ((B.ofWt γ').h i))
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 将cPair值化为-pairing A C -/
private theorem matEqZero53 {A C:PHM a} (h:Compatible A C) (i:ℕ):cPair (A.f i) (C.h i) = -pairing A C := by
  rw [h.matEqInt2 (evMono i) (valNeZero3 i), ite_eq_right (by simp)]
/-- 化简验证L2F.IsOpp -/
theorem subMem7 (γ γ' i):L2F.IsOpp (B.subMemL γ γ' i) (B.subMemL γ' γ i) := by
  have hc := B.topBoxH γ γ'
  have topA: ∀ A:PHM a, L2F.IsOpp (A.f i) (A.h i) := fun A => A.valEqZero32 (evMono i) (by simp)
  rw [L2F.IsOpp, subMemL, subMemL, boxMidEqL ((B.ofWt γ').f i)]
  refine (matHnEq (topA _).symm (topA _) ?_ ?_).1
  · rw [BindD, matEqZero53 hc, hc.matEqInt (valNeZero3 i), neg_add_cancel]
  · rw [BindD, hc.matEqInt3 (evMono i), matE, matEqZero53 hc.symm, matIdEq4, add_neg_cancel]
/-- 以积分表示半径平方 -/
theorem subEqInt (γ γ' i):radius (B.subMemL γ γ' i)^2 = ∫ μ, (γ.1 μ-γ'.1 μ:ℝ)^2 ∂B.m := by
  rw [subMemL, powEqMat, pow12 _ (valNeZero3 i), matEqMatEq _ (evMono i), matEqZero53 (B.topBoxH γ γ'), sSupE,
    tendstoGtTop9, tendstoGtTop9]
  ring
variable [IsAlgClosed K] (hM:M.mass = 1)
/-- 由m和fin构造filter3 -/
private def filter3 {b:Action (evGL p) N} (Φ:PHM a → PHM b) (eqv: ∀ {A C}, PHM.Eqv A C → PHM.Eqv (Φ A) (Φ C))
    (sum: ∀ {A C D}, IsBoxSum A C D → IsBoxSum (Φ A) (Φ C) (Φ D)) (smul: ∀ (c:ℝ≥0) A, Φ (c • A) = c • Φ A)
    (genSumEq: ∀ {A C}, Compatible A C → pairing (Φ A) (Φ C) = pairing A C) (placeA: ∀ {A}, A.IsStarExtremal → (Φ A).IsStarExtremal) :
    SpectralRep (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  ofWt γ := Φ (B.ofWt γ)
  add γ γ' bs2 h := sum (B.add γ γ' bs2 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  pairing_ofWeight_eq_integral γ γ' := (genSumEq (B.topBoxH γ γ')).trans (B.pairing_ofWeight_eq_integral γ γ')
  one := eqv B.one
  isStarExtremal_indicator I γ h := placeA (B.isStarExtremal_indicator I γ h)
include hM in
omit [IsAlgClosed K] in
/-- 使B'.ofWt γ与topNull相等 -/
theorem injEqIsPushout (i:ZApp a b) :
    ∃ B':SpectralRep (X.topNull i), B'.m = B.m ∧ ∀ γ, B'.ofWt γ = (B.ofWt γ).topNull i :=
  ⟨B.filter3 (·.topNull i) (fun h => ⟨congrArg i.lmIff h.1, congrArg i.lmIff h.2⟩)
    (fun h => ⟨(iffMat i).2 h.1, (congrArg i.lmIff h.2.1).trans (coneE _ _ _ _),
      (congrArg i.lmIff h.2.2).trans (coneE _ _ _ _)⟩)
    (evalBdEq2 i) (fun _ => mat20 _ (i.logAbs Unit) _ _) (iffIffSetoid hM i).2, rfl, fun _ => rfl⟩
include hM in
omit [IsAlgClosed K] in
/-- 化简证使B'.ofWt γ与evalE3相等 -/
theorem isIntNe2: ∃ B':SpectralRep X.evalE3, B'.m = B.m ∧ ∀ γ, B'.ofWt γ = (B.ofWt γ).evalE3 :=
  ⟨B.filter3 PHM.evalE3 (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.evalE3, by simpa using h.2.2, by simpa using h.2.1⟩) evalE6
    (fun h => by rw [pairing, evalId, evalId, h.matEqInt3 (evMono 0)]) (IsStarExtremal.evalE3 hM), rfl, fun _ => rfl⟩
include hM in
omit [IsAlgClosed K] in
/-- 化简证使B'.ofWt γ与rkBd相等 -/
theorem sgEqApp (ι): ∃ B':SpectralRep (X.rkBd ι), B'.m = B.m ∧ ∀ γ, B'.ofWt γ = (B.ofWt γ).rkBd ι :=
  ⟨B.filter3 (·.rkBd ι) (fun h => ⟨by simpa using h.F (valNeZero3 _), by simpa using h.H (evMono _)⟩)
    (fun h => ⟨h.1.rkBd ι, by simpa using h.F (valNeZero3 _), by simpa using h.H (evMono _)⟩)
    (fun c A => rkBd4 c A ι) (fun h => by rw [pairing, coeff10, coeff10, h.matEqInt (valNeZero3 _)])
    (fun h => h.rkBd hM ι), rfl, fun _ => rfl⟩
/-- 选取满足条件的map -/
def map (i:ZApp a b):SpectralRep (X.topNull i) := (B.injEqIsPushout hM i).choose
/-- 取值为(B.isIntNe2 hM).choose -/
def evalE3:SpectralRep X.evalE3 := (B.isIntNe2 hM).choose
/-- 选取满足条件的rkBd -/
def rkBd (ι:ℕ ↪ ℕ):SpectralRep (X.rkBd ι) := (B.sgEqApp hM ι).choose
omit [IsAlgClosed K] in
/-- 推出(B.map hM i).m=B.m -/
@[simp] theorem evalIdEq (i:ZApp a b):(B.map hM i).m = B.m := (B.injEqIsPushout hM i).choose_spec.1
omit [IsAlgClosed K] in
/-- 把ofWt化为topNull -/
@[simp] theorem evalBdEq (i:ZApp a b) (γ):(B.map hM i).ofWt γ = (B.ofWt γ).topNull i :=
  (B.injEqIsPushout hM i).choose_spec.2 γ
omit [IsAlgClosed K] in
/-- 推出(B.evalE3 hM).m=B.m -/
@[simp] theorem evalE19:(B.evalE3 hM).m = B.m := (B.isIntNe2 hM).choose_spec.1
omit [IsAlgClosed K] in
/-- 把ofWt化为evalE3 -/
@[simp] theorem evalId9L (γ):(B.evalE3 hM).ofWt γ = (B.ofWt γ).evalE3 := (B.isIntNe2 hM).choose_spec.2 γ
omit [IsAlgClosed K] in
/-- 推出(B.rkBd hM ι).m=B.m -/
@[simp] theorem rkBd5 (ι):(B.rkBd hM ι).m = B.m := (B.sgEqApp hM ι).choose_spec.1
omit [IsAlgClosed K] in
/-- 把ofWt化为rkBd -/
@[simp] theorem rkBdId3 (ι γ):(B.rkBd hM ι).ofWt γ = (B.ofWt γ).rkBd ι := (B.sgEqApp hM ι).choose_spec.2 γ
end SpectralRep
end APF.ResGeo
end
end

/- P.M88222 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.ResGeo.IsFinLogb
open BddWt
variable {p:ℕ} [Fact p.Prime] {s t μ:ℝ}
/-- 用p控制1:ℝ -/
theorem pBd:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
omit [Fact p.Prime] in
/-- 按定义得logbPr2 p 0 μ=0 -/
theorem logbEqZero (μ:ℝ):logbPr2 p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
/-- 将logbPr2化为积 -/
theorem logbEqLogb (ht:0 < t) (μ:ℝ):logbPr2 p t μ = μ*(p:ℝ) ^ ⌈Real.logb p (t/μ)⌉ := ite_eq_right ht.ne'
/-- 推出t≤logbPr2 p t μ<p*t -/
theorem tLePr (ht:0 < t) (hμ:0 < μ):t ≤ logbPr2 p t μ ∧ logbPr2 p t μ < p*t :=
  logbEqLogb (p := p) ht μ ▸ RpowLtLtLogb.zModIff pBd ht hμ
/-- 将logbPr2值化为μ*(p:ℝ)^n -/
theorem logbEqPow (ht:0 < t) (hμ:0 < μ) {n:ℤ} (h₁:t ≤ μ*(p:ℝ)^n) (h₂:μ*(p:ℝ)^n < p*t) :
    logbPr2 p t μ = μ*(p:ℝ)^n := by
  rw [logbEqLogb ht, RpowLtLtLogb.isomorphicA pBd hμ (RpowLtLtLogb.zModIff pBd ht hμ) ⟨h₁, h₂⟩]
/-- 化简得logbPr2 p t μ=μ -/
theorem logbPrE (ht:0 < t) (h₁:t ≤ μ) (h₂:μ < p*t):logbPr2 p t μ = μ := by
  simpa using logbEqPow (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
/-- p*μ换成μ不改变logbPr2 -/
theorem logbPrId2 (hμ:0 < μ) (ht:0 ≤ t):logbPr2 p t (p*μ) = logbPr2 p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [logbEqZero, logbEqZero]
  have hp:(0:ℝ) < p := one_pos.trans pBd
  have e: ∀ n:ℤ, p*μ*(p:ℝ)^(n-1) = μ*(p:ℝ)^n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := RpowLtLtLogb.zModIff (pBd (p := p)) ht hμ
  rw [logbEqLogb ht μ, ← e]
  exact logbEqPow ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
/-- 改写证s换成t不改变logbPr2 -/
theorem logbPr7 (ht:0 < t) (hμ:0 < μ) (h:logbPr2 p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, logbPr2 p s μ = logbPr2 p t μ := by
  have hw := tLePr (p := p) ht hμ
  have h₂: ∀ᶠ s in 𝓝 t, logbPr2 p t μ < p*s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [logbEqLogb ht] at h₁ h₂ ⊢
  exact logbEqPow hs hμ h₁.le h₂
omit [Fact p.Prime] in
/-- 证明f μ可测 -/
theorem msGtPr {f:ℝ → ℝ} (hf:Measurable f):Measurable fun μ => logbPr2 p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n:ℤ => (p:ℝ)^n).comp (((hf.div measurable_id).log.div_const _).ceil)
/-- 用绝对值定义stepOnePt -/
def stepOnePt (p:ℕ) (t μ:ℝ):ℝ := |(p+1)*t/2-logbPr2 p t μ|
omit [Fact p.Prime] in
/-- 推出0≤stepOnePt p t μ -/
theorem valNonneg252:0 ≤ stepOnePt p t μ := abs_nonneg _
omit [Fact p.Prime] in
/-- 核对stepOnePt p t μ^2与幂相等 -/
theorem powEqPr:stepOnePt p t μ^2 = ((p+1)*t/2-logbPr2 p t μ)^2 := sq_abs _
/-- 化简得stepOnePt p t μ≤(p-1)*t/2 -/
theorem mulBd175 (ht:0 ≤ t) (hμ:0 < μ):stepOnePt p t μ ≤ (p-1)*t/2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [stepOnePt, logbEqZero]
  have hw := tLePr (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
/-- 推出stepOnePt p t μ≤(p+1)/2*t -/
theorem addBd411 (ht:0 ≤ t) (hμ:0 < μ):stepOnePt p t μ ≤ (p+1)/2*t :=
  (mulBd175 ht hμ).trans (by linarith)
/-- 用两项之差控制stepOnePt -/
theorem powBd731 (ht:0 ≤ t) (hμ:0 < μ) (n:ℤ):stepOnePt p t μ ≤ |(p+1)*t/2-μ*(p:ℝ)^n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((addBd411 le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := mulBd175 (p := p) ht hμ
  rcases lt_or_ge (μ*(p:ℝ)^n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ*(p:ℝ)^n) (p*t) with h₂ | h₂
  · rw [stepOnePt, logbEqPow ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
/-- 用和控制stepOnePt -/
theorem addBd355 (hs:0 ≤ s) (ht:0 ≤ t) (hμ:0 < μ) :
    stepOnePt p t μ ≤ stepOnePt p s μ+(p+1)/2 * |t-s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [addBd411 (p := p) ht hμ, valNonneg252 (p := p) (t := 0) (μ := μ)]
  refine (powBd731 ht hμ ⌈Real.logb p (s/μ)⌉).trans ?_
  rw [← logbEqLogb hs, stepOnePt, ← abs_of_pos (show (0:ℝ) < (p+1)/2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
/-- 用差控制两项之差 -/
theorem addAbsComm (hs:0 ≤ s) (ht:0 ≤ t) (hμ:0 < μ) :
    |stepOnePt p t μ-stepOnePt p s μ| ≤ (p+1)/2 * |t-s| := by
  have h₁ := addBd355 (p := p) hs ht hμ
  have h₂ := addBd355 (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- 用积控制两项之差 -/
theorem addSq (hs:0 ≤ s) (ht:0 ≤ t) (hμ:0 < μ) :
    |stepOnePt p t μ^2-stepOnePt p s μ^2| ≤ ((p+1)/2)^2*((t+s) * |t-s|) := by
  have h:stepOnePt p t μ+stepOnePt p s μ ≤ (p+1)/2*(t+s) := by
    linarith [addBd411 (p := p) ht hμ, addBd411 (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg valNonneg252 valNonneg252)]
  refine (mul_le_mul h (addAbsComm hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
/-- 分类，将stepOnePt化为积 -/
theorem mul557 (hμ:0 < μ):stepOnePt p t μ = μ*stepOnePt p (t/μ) 1 := by
  have h:logbPr2 p t μ = μ*logbPr2 p (t/μ) 1 := by
    simp only [logbPr2, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [stepOnePt, stepOnePt, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
/-- 由同余性证stepOnePt连续 -/
theorem contIoi (ht:0 ≤ t):ContinuousOn (stepOnePt p t) (Ioi 0) := by
  have h:ContinuousOn (fun s => stepOnePt p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p+1)/2) fun x hx y hy => by
      simpa [Real.dist_eq] using addAbsComm (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t/μ) ?_ ?_)) fun μ hμ => mul557 hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)
section Integral
variable {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Ico 1 (p:ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
/-- 将γ.mesPr m展开为积分 -/
theorem prMs (γ:BddWt (p := p)):γ.mesPr m = ∫ μ, 2*stepOnePt p (γ.1 μ) μ^2 ∂m := by
  simp only [mesPr, powEqPr]
include h
omit [Fact p.Prime] in
/-- 由单调性证f m可积 -/
theorem intg3 {f:ℝ → ℝ} (hf:Measurable f) (C:ℝ) (hC: ∀ μ ∈ Ico (1:ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1:ℝ) p from h).mono hC)
/-- 改写证stepOnePt可积 -/
theorem intgMs (γ:BddWt (p := p)):Integrable (fun μ => 2*stepOnePt p (γ.1 μ) μ^2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ:Measurable fun μ => (γ.1 μ:ℝ) := γ.2.1.coe_nnreal_real
  refine (intg3 h ?_ (((p+1)/2*C)^2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (msGtPr hγ)).abs.pow_const 2
  · have hle:(γ.1 μ:ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ valNonneg252 ((addBd411 (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral
end APF.ResGeo.IsFinLogb
end
end

/- P.M59634 -/
section
open scoped NNReal
noncomputable section
namespace APF.ResGeo.BddWt
variable {p:ℕ}
/-- 按定义证A.indicator可测 -/
theorem msSetMs (γ:BddWt (p := p)) {A:Set ℝ} (hA:MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
/-- 组合BddWt数据得到on -/
def on (γ:BddWt (p := p)) {A:Set ℝ} (hA:MeasurableSet A):BddWt (p := p) := ⟨_, msSetMs γ hA⟩
/-- 按定义证Real.toNNReal可测 -/
theorem measToNNReal4:Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p:ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
/-- 组合BddWt数据得到idA -/
protected def idA:BddWt (p := p) := ⟨_, measToNNReal4⟩
/-- 用条件集定义idlInc -/
def idlInc (γ:BddWt (p := p)) (n:ℤ):Set ℝ := {μ | γ.1 μ = μ*(p:ℝ)^n}
/-- 推出MeasurableSet (γ.idlInc n) -/
theorem msInc (γ:BddWt (p := p)) (n:ℤ):MeasurableSet (γ.idlInc n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)
variable [Fact p.Prime] {t μ:ℝ}
/-- 用p控制1:ℝ -/
theorem pBd:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
/-- 改写得t≤logbPr2 p t μ<p*t -/
theorem tLeMul (ht:0 < t) (hμ:0 < μ):t ≤ logbPr2 p t μ ∧ logbPr2 p t μ < p*t := by
  rw [logbPr2, ite_eq_right ht.ne']
  exact RpowLtLtLogb.zModIff pBd ht hμ
/-- 分情形得t≤logbPr2 p t μ≤p*t -/
theorem tLePr2 (ht:0 ≤ t) (hμ:0 < μ):t ≤ logbPr2 p t μ ∧ logbPr2 p t μ ≤ p*t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logbPr2]
  · exact ⟨(tLeMul ht hμ).1, (tLeMul ht hμ).2.le⟩
/-- 将logbPr2值化为μ*(p:ℝ)^n -/
theorem logbEqPow (ht:0 < t) (hμ:0 < μ) {n:ℤ} (h:t ≤ μ*(p:ℝ)^n ∧ μ*(p:ℝ)^n < p*t) :
    logbPr2 p t μ = μ*(p:ℝ)^n := by
  rw [logbPr2, ite_eq_right ht.ne', RpowLtLtLogb.isomorphicA pBd hμ (RpowLtLtLogb.zModIff pBd ht hμ) h]
/-- 改写证合并嵌套的logbPr2 -/
theorem logbPr4 (ht:0 < t) (hμ:0 < μ):logbPr2 p (logbPr2 p t μ) μ = logbPr2 p t μ := by
  have h := ht.trans_le (tLeMul (p := p) ht hμ).1
  rw [logbPr2, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [logbPr2]
  rw [ite_eq_right ht.ne']
  exact logbEqPow h hμ ⟨le_rfl, lt_mul_of_one_lt_left h pBd⟩
/-- 验证积满足logbPr2 -/
theorem logbPr5 {t':ℝ} (ht:0 < t) (hμ:0 < μ) (h:t < t') (h':t' < p*t) :
    logbPr2 p t' μ = logbPr2 p t μ ∨ logbPr2 p t' μ = p*logbPr2 p t μ := by
  have hp := pBd (p := p)
  obtain ⟨h₁, h₂⟩ := tLeMul (p := p) ht hμ
  obtain ⟨n, hn⟩: ∃ n:ℤ, logbPr2 p t μ = μ*(p:ℝ)^n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ*(p:ℝ)^n) with h₃ | h₃
  · exact .inl (logbEqPow (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e:p*(μ*(p:ℝ)^n) = μ*(p:ℝ)^(n+1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((logbEqPow (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)
variable (γ:BddWt (p := p)) (hμ:μ ∈ Set.Ico (1:ℝ) p)
include hμ
/-- 把γ.prPr.1化为logbPr2 -/
theorem logbPr3:(γ.prPr.1 μ:ℝ) = logbPr2 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (tLePr2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
/-- 改写得γ.1 μ≤γ.prPr.1 μ -/
theorem nLeCoeLe:γ.1 μ ≤ γ.prPr.1 μ := by
  rw [← NNReal.coe_le_coe, γ.logbPr3 hμ]
  exact (tLePr2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
/-- 改写得γ.prPr.1 μ≤p*γ.1 μ -/
theorem lamBd12:γ.prPr.1 μ ≤ p*γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.logbPr3 hμ]
  exact (tLePr2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
/-- 验证积满足γ.prPr.1 -/
theorem pow121:γ.prPr.1 μ = 0 ∨ ∃ n:ℤ, γ.prPr.1 μ = μ*(p:ℝ)^n := by
  rw [← NNReal.coe_eq_zero, γ.logbPr3 hμ, logbPr2]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
/-- 把γ.logbSmul.1化为最大值 -/
theorem max60:(γ.logbSmul.1 μ:ℝ) = max (logbPr2 p (γ.1 μ) μ-(p+1)*γ.1 μ/2) 0 := by
  rw [← γ.logbPr3 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_-((((p:ℝ≥0)+1)/2*γ.1 μ:ℝ≥0):ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
/-- 把数乘化为最大值 -/
theorem max38:(γ.smulPr.1 μ:ℝ) = max ((p+1)*γ.1 μ/2-logbPr2 p (γ.1 μ) μ) 0 := by
  rw [← γ.logbPr3 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p:ℝ≥0)+1)/2*γ.1 μ:ℝ≥0):ℝ)-_) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
/-- 由max38推得subEqPr -/
theorem subEqPr:(γ.smulPr.1 μ-γ.logbSmul.1 μ:ℝ) = (p+1)*γ.1 μ/2-logbPr2 p (γ.1 μ) μ := by
  rw [γ.max38 hμ, γ.max60 hμ, ← neg_sub ((p+1)*(γ.1 μ:ℝ)/2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
/-- 点与超平面中积为零 -/
theorem mulEqZero15 (μ:ℝ):γ.smulPr.1 μ*γ.logbSmul.1 μ = 0 := by
  rcases le_total ((γ.smul ((p+1)/2)).1 μ) (γ.prPr.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
/-- 由subEqPr推得powEqPr2 -/
theorem powEqPr2:(γ.logbSmul.1 μ+γ.smulPr.1 μ:ℝ)^2 = ((p+1)*γ.1 μ/2-logbPr2 p (γ.1 μ) μ)^2 := by
  have h:(γ.smulPr.1 μ*γ.logbSmul.1 μ:ℝ) = 0 := by exact_mod_cast γ.mulEqZero15 μ
  rw [← γ.subEqPr hμ]
  linarith
/-- 由coe_injective推得evalEqUniv2 -/
theorem evalEqUniv2:((p:ℝ≥0)+1)*γ.1 μ+2*γ.logbSmul.1 μ = 2*γ.prPr.1 μ+2*γ.smulPr.1 μ := by
  have h := γ.subEqPr hμ
  rw [← γ.logbPr3 hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
/-- 用积控制乘2的积 -/
theorem mulLeAdd20 (μ:ℝ):2*γ.logbSmul.1 μ ≤ ((p:ℝ≥0)+2)*γ.prPr.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
/-- 清分母时用积控制数乘 -/
theorem mulLeAdd12:2*γ.smulPr.1 μ ≤ ((p:ℝ≥0)+2)*γ.prPr.1 μ :=
  calc 2*γ.smulPr.1 μ ≤ 2*(((p:ℝ≥0)+1)/2*γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p:ℝ≥0)+1)*γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.nLeCoeLe hμ)
end APF.ResGeo.BddWt
end
end

/- P.M87349 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.ResGeo.IsFinLogb
open BddWt
section AnalyticFderiv5
variable {q:ℝ} {ν ν':Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
/-- 线性组合，把差化为相反数 -/
theorem realEqAdd (hν:Integrable (fun a => a) ν) (hν':Integrable (fun a => a) ν') {α β γ:ℝ}
    (e: ∀ l ∈ Icc 1 q, ∫ a, max (a-l) 0 ∂ν - ∫ a, max (a-l) 0 ∂ν' = α*l^2+β*l+γ) {b:ℝ}
    (hb:b ∈ Ioc 1 q):ν.real (Ici b)-ν'.real (Ici b) = -(2*α*b+β) := by
  have lim:Tendsto (fun ξ:ℝ => α*ξ⁻¹-(2*α*b+β)) atTop (𝓝 (α*0-(2*α*b+β))) :=
    (tendsto_inv_atTop_zero.const_mul α).sub_const _
  rw [mul_zero, zero_sub] at lim
  refine tendsto_nhds_unique ((IntgIsMes.tendstoGtMax hν b).sub (IntgIsMes.tendstoGtMax hν' b)) (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.2 hb.1))] with ξ hξ h
  have h₁ := e b ⟨hb.1.le, hb.2⟩
  have h₂ := e (b-ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hξ]⟩
  have h₃:ξ*ξ⁻¹ = 1 := mul_inv_cancel₀ hξ.ne'
  linear_combination ξ*h₁-ξ*h₂-(α*ξ⁻¹-(2*α*b+β))*h₃
omit [IsFiniteMeasure ν] in
/-- Ici b换成univ不改变real -/
theorem real10 (h:ν (Ico 1 q)ᶜ = 0) {b:ℝ} (hb:b ≤ 1):ν.real (Ici b) = ν.real univ :=
  measureReal_congr ((show ∀ᵐ a ∂ν, a ∈ Ico 1 q from h).mono fun _ ha => ⟨fun _ => trivial, fun _ => mem_Ici.2 (hb.trans ha.1)⟩)
omit [IsFiniteMeasure ν] in
/-- 改写得ν.real (Ici b)=0 -/
theorem realEqZero (h:ν (Ico 1 q)ᶜ = 0) {b:ℝ} (hb:q ≤ b):ν.real (Ici b) = 0 := by
  have sub:Ici b ⊆ (Ico 1 q)ᶜ := fun a ha ha' => (hb.trans ha).not_gt ha'.2
  rw [measureReal_def, measure_mono_null sub h, ENNReal.toReal_zero]
/-- 分情形，将ν化为和 -/
theorem volume9 (hq:1 ≤ q) (h:ν (Ico 1 q)ᶜ = 0) (h':ν' (Ico 1 q)ᶜ = 0) (c:ℝ≥0)
    (e: ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b)+c*(q-b)) :
    ν = ν'+c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply measurableSet_Ici, inter_comm,
    Ico_inter_Ici, Real.volume_real_Ico]
  rcases le_total b 1 with hb | hb
  · rw [real10 h hb, real10 h' hb, ← real10 h le_rfl, ← real10 h' le_rfl,
      e 1 ⟨le_rfl, hq⟩, max_eq_left hb, max_eq_left (sub_nonneg.2 hq)]
  rw [max_eq_right hb]
  rcases le_total b q with hb' | hb'
  · rw [e b ⟨hb, hb'⟩, max_eq_left (sub_nonneg.2 hb')]
  · rw [realEqZero h hb', realEqZero h' hb', max_eq_right (sub_nonpos.2 hb'), mul_zero, add_zero]
end AnalyticFderiv5
/-- 由m.withDensity构造wt -/
def wt (m:Measure ℝ):Measure ℝ := m.withDensity fun a => ENNReal.ofReal a
variable {p:ℕ} {m m':Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h:m (Ico 1 (p:ℝ))ᶜ = 0) (h':m' (Ico 1 (p:ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
/-- 点与超平面中补集为零 -/
theorem icoEqZero2:wt m (Ico 1 (p:ℝ))ᶜ = 0 := withDensity_absolutelyContinuous _ _ h
/-- 证明a可积 -/
theorem intgGt12:Integrable (fun a => a) m :=
  intg3 h measurable_id p fun _ ha => (abs_of_pos (one_pos.trans_le ha.1)).trans_le ha.2.le
/-- 推出IsFiniteMeasure (wt m) -/
theorem isFinMes3:IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (intgGt12 h).2
omit [IsFiniteMeasure m] in
/-- 由几乎处处相等替换积分 -/
theorem int25 (f:ℝ → ℝ): ∫ a, f a ∂wt m = ∫ a, a*f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1:ℝ) p from h).mono fun a ha => ?_)
  simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.1), smul_eq_mul]
omit [IsFiniteMeasure m] in
/-- 将积分化为m.real univ -/
theorem intgEqReal: ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [int25 h, ← mul_one (m.real univ), ← smul_eq_mul, ← integral_const]
  exact integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1:ℝ) p from h).mono fun a ha =>
    mul_inv_cancel₀ (one_pos.trans_le ha.1).ne')
omit [IsFiniteMeasure m] in
/-- 由单调性，把withDensity化为m -/
theorem withEqM:(wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same ENNReal.measurable_ofReal
    ((show ∀ᵐ a ∂m, a ∈ Ico (1:ℝ) p from h).mono fun _ ha => (ENNReal.ofReal_pos.2 (one_pos.trans_le ha.1)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)
/-- 证明a⁻¹可积 -/
theorem intgGt10:Integrable (fun a => a⁻¹) m :=
  intg3 h measurable_inv 1 fun _ ha =>
    (abs_of_pos (inv_pos.2 (one_pos.trans_le ha.1))).trans_le (inv_le_one_of_one_le₀ ha.1)
variable [Fact p.Prime]
omit h in
/-- 多项式估算，把幂化为差 -/
theorem powEqMax {l μ:ℝ} (hl:l ∈ Icc (1:ℝ) p) (hμ:μ ∈ Ico (1:ℝ) p) :
    stepOnePt p l μ^2 = ((p+1)*l/2-p*μ)^2-(p+1)*(p-1)*(μ*max (μ-l) 0) := by
  have hp:(1:ℝ) < p := pBd
  have hl₀:0 < l := one_pos.trans_le hl.1
  rw [powEqPr]
  rcases le_or_gt l μ with hle | hlt
  · rw [logbPrE hl₀ hle (by nlinarith [hμ.2, hl.1]), max_eq_left (sub_nonneg.2 hle)]
    ring
  · rw [← logbPrId2 (one_pos.trans_le hμ.1) hl₀.le,
      logbPrE hl₀ (by nlinarith [hμ.1, hl.2]) (by nlinarith), max_eq_right (sub_nonpos.2 hlt.le)]
    ring
/-- 清分母，把mesPr化为和 -/
theorem const14 {l:ℝ≥0} (hl:(l:ℝ) ∈ Icc (1:ℝ) p):(const (p := p) l).mesPr m =
    (p+1)^2/2*m.real univ*l^2-2*(p+1)*p*(wt m).real univ*l+2*p^2 * ∫ a, a ∂wt m -
      2*(p+1)*(p-1) * ∫ a, max (a-l) 0 ∂wt m := by
  have := isFinMes3 h
  have i₁ := intgGt10 (icoEqZero2 h)
  have i₂ := intgGt12 (icoEqZero2 h)
  have i₃:Integrable (fun a:ℝ => max (a-l) 0) (wt m) :=
    (i₂.sub (integrable_const _)).sup (integrable_const 0)
  have e: ∫ a, ((p+1)^2/2*l^2*a⁻¹-2*(p+1)*p*l+2*p^2*a -
      2*(p+1)*(p-1)*max (a-l) 0:ℝ) ∂wt m = (const (p := p) l).mesPr m := by
    rw [int25 h, prMs]
    refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1:ℝ) p from h).mono fun a ha => ?_)
    have ha₀:a ≠ 0 := (one_pos.trans_le ha.1).ne'
    change _ = 2*stepOnePt p l a^2
    rw [powEqMax hl ha]
    field_simp
    ring
  rw [← e, integral_sub, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, intgEqReal h, smul_eq_mul]
  · ring
  exacts [i₁.const_mul _, integrable_const _, (i₁.const_mul _).sub (integrable_const _), i₂.const_mul _,
    ((i₁.const_mul _).sub (integrable_const _)).add (i₂.const_mul _), i₃.const_mul _]
include h'
variable (e: ∀ l:ℝ≥0, 0 < l → (const (p := p) l).mesPr m = (const (p := p) l).mesPr m')
include e
/-- 清分母，把real化为和 -/
theorem real9 {b:ℝ} (hb:b ∈ Icc (1:ℝ) p):(wt m).real (Ici b) =
    (wt m').real (Ici b)+(p+1)*(m.real univ-m'.real univ)/(2*(p-1))*(p-b) := by
  have := isFinMes3 h
  have := isFinMes3 h'
  have hp:(0:ℝ) < p-1 := sub_pos.2 pBd
  have key := fun b hb => realEqAdd (q := p) (b := b) (intgGt12 (icoEqZero2 h)) (intgGt12 (icoEqZero2 h'))
    (α := (p+1)*(m.real univ-m'.real univ)/(4*(p-1)))
    (β := -(p*((wt m).real univ-(wt m').real univ)/(p-1)))
    (γ := p^2*(∫ a, a ∂wt m - ∫ a, a ∂wt m')/((p+1)*(p-1))) (fun l hl => by
      lift l to ℝ≥0 using zero_le_one.trans hl.1
      have h₁ := e l (NNReal.coe_pos.1 (one_pos.trans_le hl.1))
      rw [const14 h hl, const14 h' hl] at h₁
      field_simp
      linear_combination -2*h₁) hb
  have h₁ := key p ⟨pBd, le_rfl⟩
  rw [realEqZero (icoEqZero2 h) le_rfl, realEqZero (icoEqZero2 h') le_rfl] at h₁
  have h₂:(wt m).real univ-(wt m').real univ = (p+1)*(m.real univ-m'.real univ)/2 := by
    have hp₀:(p:ℝ) ≠ 0 := by linarith
    field_simp at h₁
    exact mul_left_cancel₀ hp₀ (by linear_combination -h₁/4)
  rcases hb.1.eq_or_lt with rfl | hb₁
  · rw [real10 (icoEqZero2 h) le_rfl, real10 (icoEqZero2 h') le_rfl, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hp.ne', ← h₂, add_sub_cancel]
  · have h₃ := key b ⟨hb₁, hb.2⟩
    rw [h₂] at h₃
    rw [← sub_eq_iff_eq_add', h₃]
    field_simp
    ring
/-- 反证得m=m' -/
theorem mE31 (hle:m'.real univ ≤ m.real univ):m = m' := by
  have := isFinMes3 h
  have := isFinMes3 h'
  have hp:(0:ℝ) < p-1 := sub_pos.2 pBd
  obtain ⟨c, hc⟩: ∃ c:ℝ≥0, (c:ℝ) = (p+1)*(m.real univ-m'.real univ)/(2*(p-1)) :=
    ⟨⟨_, div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by positivity)⟩, rfl⟩
  have hν := volume9 (pBd (p := p)).le (icoEqZero2 h) (icoEqZero2 h') c fun b hb => hc ▸ real9 h h' e hb
  have hL:volume.restrict (Ico (1:ℝ) p) (Ico 1 (p:ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have diffExp: ∫ a in Ico (1:ℝ) p, a⁻¹ = Real.log p := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le pBd.le, integral_inv, div_one]
    rw [uIcc_of_le pBd.le]
    exact fun h₀ => zero_lt_one.not_ge h₀.1
  have hΔ:m.real univ = m'.real univ+c*Real.log p := by
    rw [← intgEqReal h, hν,
      integral_add_measure (intgGt10 (icoEqZero2 h')) (intgGt10 hL).smul_measure_nnreal, intgEqReal h',
      integral_smul_nnreal_measure, diffExp, NNReal.smul_def, smul_eq_mul]
  have hlt := Real.lt_log_one_add_of_pos hp
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at hlt
  have hc₀:c = 0 := by
    by_contra hNeA
    have hpos:(0:ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hNeA)
    rw [eq_div_iff (by positivity), hΔ] at hc
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  rw [hc₀, zero_smul, add_zero] at hν
  rw [← withEqM h, hν, withEqM h']
/-- 点与超平面中有m=m' -/
theorem constCtbleGe:m = m' :=
  (le_total (m'.real univ) (m.real univ)).elim (mE31 h h' e)
    fun hle => (mE31 h' h (fun l hl => (e l hl).symm) hle).symm
end APF.ResGeo.IsFinLogb
end
end

/- P.M70671 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.ResGeo.IsFinLogb
open BddWt
section ArithmeticOrderCarrier
variable {T a:ℝ} [Fact (0 < T)]
/-- 选取θ控制幂的积分 -/
theorem intStrictBd (L:Set C(AddCircle T, ℝ)) (hL:closure L = ⊤) {m:Measure ℝ} [IsFiniteMeasure m]
    (h:m (Ico a (a+T))ᶜ = 0) {f:ℝ → ℝ} (hf:Measurable f) {C:ℝ} (hC: ∀ μ ∈ Ico a (a+T), |f μ| ≤ C)
    {ε:ℝ} (hε:0 < ε): ∃ θ ∈ L, ∫ μ, (f μ-θ μ)^2 ∂m < ε := by
  set F:AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF:Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n:Measure (AddCircle T) := m.map (↑)
  have hF₂:MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁: ∫ μ, (f μ-θ μ)^2 ∂m = ∫ z, (F z-θ z)^2 ∂n := by
    rw [integral_map (f := fun z => (F z-θ z)^2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a+T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂: ∫ z, (F z-θ z)^2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ)^2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end ArithmeticOrderCarrier
variable {p:ℕ} (R:BddWt (p := p) → BddWt (p := p) → Prop)
/-- 要求存在γ满足各项条件 -/
def InlH (θ:ℝ → ℝ):Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1:ℝ) p, θ μ = γ.1 μ-γ'.1 μ
/-- 要求ClA含和及smul -/
structure ClA [Fact p.Prime]:Prop where
  add: ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul: ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg: ∀ γ γ', R γ γ' → R γ' γ
  pos: ∀ γ γ', R γ γ' → R (γ.logbPr γ') (.const 0)
  one:R (.const 1) (.const 0)
  star: ∀ l, 0 < l → R ((const l).logbSmul.add (const l).smulPr) (.const 0)
variable {R} [Fact p.Prime] (H:ClA R) {θ θ':ℝ → ℝ}
omit [Fact p.Prime] in
/-- 点与超平面中有InlH R θ' -/
theorem InlH.congr (h:InlH R θ) (e: ∀ μ ∈ Ico (1:ℝ) p, θ' μ = θ μ):InlH R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace ClA
include H
/-- 环化简证InlH对和的封闭性 -/
theorem rep2 (h:InlH R θ) (h':InlH R θ'):InlH R fun μ => θ μ+θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ+θ' μ = (γ.1 μ+δ.1 μ:ℝ)-(γ'.1 μ+δ'.1 μ:ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
/-- 由同余性证InlH对差的封闭性 -/
theorem repGt (h:InlH R θ):InlH R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
/-- 改写证InlH对积的封闭性 -/
theorem inlGtMul (c:ℝ≥0) (h:InlH R θ):InlH R fun μ => c*θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c*θ μ = (c*γ.1 μ:ℝ)-(c*γ'.1 μ:ℝ)
  rw [h μ hμ, mul_sub]
/-- 由同余性证InlH对积的封闭性 -/
theorem repE (c:ℝ) (h:InlH R θ):InlH R fun μ => c*θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.inlGtMul ⟨c, hc⟩ h
  · exact (H.inlGtMul ⟨-c, neg_nonneg.2 hc⟩ (H.repGt h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
/-- 改写传递InlH条件 -/
theorem inlGtMax2 (h:InlH R θ):InlH R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ-γ'.1 μ:ℝ≥0):ℝ)-0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
/-- 由同余性传递InlH条件 -/
theorem inlGtMax (h:InlH R θ) (h':InlH R θ'):InlH R fun μ => max (θ μ) (θ' μ) :=
  (H.rep2 (H.inlGtMax2 (H.rep2 h (H.repGt h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
/-- 由同余性传递InlH条件 -/
theorem inlGtMin (h:InlH R θ) (h':InlH R θ'):InlH R fun μ => min (θ μ) (θ' μ) :=
  (H.repGt (H.inlGtMax (H.repGt h) (H.repGt h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
/-- 构造InlH所需见证 -/
theorem repEqC (c:ℝ):InlH R fun _ => c :=
  (H.repE c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
/-- 转换数域得InlH R (stepOnePt p l) -/
theorem inlH17 {l:ℝ} (hl:0 < l):InlH R (stepOnePt p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc:0 ≤ logbPr2 p l μ := hl.le.trans (tLePr hl (one_pos.trans_le hμ.1)).1
  change stepOnePt p l μ = (((logbPr2 p l μ).toNNReal-(p+1)/2*l:ℝ≥0):ℝ) +
    (((p+1)/2*l-(logbPr2 p l μ).toNNReal:ℝ≥0):ℝ)-0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, stepOnePt]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end ClA
/-- 为0<(p:ℝ)-1给出Fact -/
instance instFact:Fact (0 < (p:ℝ)-1) := ⟨sub_pos.2 pBd⟩
/-- 组合C数据得到addCircle -/
def addCircle {l:ℝ} (hl:0 ≤ l):C(AddCircle ((p:ℝ)-1), ℝ) :=
  ⟨AddCircle.liftIco ((p:ℝ)-1) 1 (stepOnePt p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, stepOnePt, stepOnePt, ← logbPrId2 one_pos hl, mul_one])
    ((contIoi hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
/-- 把addCircle化为stepOnePt -/
theorem addCircle3 {l μ:ℝ} (hl:0 ≤ l) (hμ:μ ∈ Ico (1:ℝ) p):addCircle (p := p) hl μ = stepOnePt p l μ :=
  AddCircle.liftIco_coe_apply (a := (1:ℝ)) (p := (p:ℝ)-1) (f := stepOnePt p l) (by rwa [add_sub_cancel])
/-- 清分母证stepOnePt为零的判据 -/
theorem addIff32 {μ ν:ℝ} (hμ:μ ∈ Ico (1:ℝ) p) (hν:ν ∈ Ico (1:ℝ) p) :
    stepOnePt p (2*μ/(p+1)) ν = 0 ↔ ν = μ := by
  have hp:(1:ℝ) < p := pBd
  have hμ₀:0 < μ := one_pos.trans_le hμ.1
  have hl:0 < 2*μ/(p+1) := by positivity
  rw [stepOnePt, abs_eq_zero, sub_eq_zero, show (p+1)*(2*μ/(p+1))/2 = μ by field_simp]
  constructor
  · intro e
    rw [logbEqLogb hl] at e
    have h₀ := RpowLtLtLogb.isomorphicA hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2*μ/(p+1)/ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (logbPrE hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith
/-- 线性组合证闭包为顶元 -/
theorem ClA.clEqTop (H:ClA R) :
    closure {θ:C(AddCircle ((p:ℝ)-1), ℝ) | InlH R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.repEqC 0⟩ (fun f hf g hg => H.inlGtMin hf hg)
    (fun f hf g hg => H.inlGtMax hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.repEqC _, rfl, rfl⟩
  have lift: ∀ z:AddCircle ((p:ℝ)-1), ∃ μ ∈ Ico (1:ℝ) p, (μ:AddCircle ((p:ℝ)-1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl:0 < 2*μ/(p+1) := div_pos (by linarith [hμ.1]) (by positivity)
  have hDivPos3:stepOnePt p (2*μ/(p+1)) ν ≠ 0 := fun e => hxy (by rw [(addIff32 hμ hν).1 e])
  refine ⟨.const _ (v μ)+((v ν-v μ)/stepOnePt p (2*μ/(p+1)) ν) • addCircle hl.le,
    H.rep2 (H.repEqC _) (H.repE _ ((H.inlH17 hl).congr fun _ h => addCircle3 _ h)), ?_, ?_⟩
  · change v μ+_*addCircle hl.le μ = _
    rw [addCircle3 _ hμ, (addIff32 hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ+_*addCircle hl.le ν = _
    rw [addCircle3 _ hν, div_mul_cancel₀ _ hDivPos3, add_sub_cancel]
/-- 选取δ控制幂的积分 -/
theorem ClA.genEqEval (H:ClA R) {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Ico 1 (p:ℝ))ᶜ = 0)
    (γ γ':BddWt (p := p)) {ε:ℝ} (hε:0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ-γ'.1 μ:ℝ)-(δ.1 μ-δ'.1 μ:ℝ))^2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := intStrictBd (a := 1) _ H.clEqTop (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C+C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁:(γ.1 μ:ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂:(γ'.1 μ:ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (γ.1 μ).2, abs_of_nonneg (γ'.1 μ).2]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1:ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]
end APF.ResGeo.IsFinLogb
end
end

/- P.M28602 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace APF.ResGeo.IsFinLogb
open BddWt
variable {p:ℕ} [Fact p.Prime]
/-- 改写证条件集包含于并集 -/
theorem powInc2 {l:ℝ} (hl:0 < l):{μ | logbPr2 p l μ = l} ⊆ ⋃ n:ℤ, {l*(p:ℝ)^n} := fun μ hμ => by
  have hp:(p:ℝ) ≠ 0 := (one_pos.trans pBd).ne'
  rw [mem_ofPred, logbEqLogb hl] at hμ
  refine mem_iUnion.2 ⟨-⌈Real.logb p (l/μ)⌉, ?_⟩
  rw [mem_singleton_iff, zpow_neg, eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hp), hμ]
/-- 由mem_union推得ctbleGe -/
theorem ctbleGe (m:Measure ℝ) [IsFiniteMeasure m]:{l:ℝ≥0 | ¬LogbPr p m l}.Countable := by
  have hp:(p:ℝ) ≠ 0 := (one_pos.trans pBd).ne'
  have hA:{x:ℝ | 0 < m {y | id y = x}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have hn: ∀ n:ℤ, ((fun l:ℝ≥0 => (l:ℝ)*(p:ℝ)^n) ⁻¹' {x:ℝ | 0 < m {y | id y = x}}).Countable :=
    fun n => hA.preimage fun l l' e => NNReal.eq (mul_right_cancel₀ (zpow_ne_zero n hp) e)
  refine ((countable_singleton 0).union (countable_iUnion hn)).mono fun l hl => ?_
  by_contra hc
  simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_preimage, mem_ofPred, not_or, not_exists, not_lt,
    nonpos_iff_eq_zero] at hc
  have hl₀:0 < l := pos_iff_ne_zero.2 hc.1
  exact hl ⟨hl₀, measure_mono_null (powInc2 hl₀) (measure_iUnion_null hc.2)⟩
/-- 用商定义memPred -/
def memPred (p:ℕ) (l g ε:ℝ≥0) (μ:ℝ):ℝ :=
  (2*stepOnePt p (l+ε*g:ℝ≥0) μ^2+2*stepOnePt p (l-ε*g:ℝ≥0) μ^2-2*(2*stepOnePt p l μ^2))/ε
/-- 环化简证清分母证极限为零 -/
theorem tendstoGt35 {l:ℝ≥0} (hl:0 < l) (g:ℝ≥0) {μ:ℝ} (hμ:0 < μ) (h:logbPr2 p l μ ≠ l) :
    Tendsto (fun ε => memPred p l g ε μ) (𝓝[>] 0) (𝓝 0) := by
  have hc := logbPr7 (p := p) (NNReal.coe_pos.2 hl) hμ h
  have t₀:Tendsto (fun ε:ℝ≥0 => ε*g) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (zero_mul g)
  have t₁:Tendsto (fun ε:ℝ≥0 => ((l+ε*g:ℝ≥0):ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂:Tendsto (fun ε:ℝ≥0 => ((l-ε*g:ℝ≥0):ℝ)) (𝓝 0) (𝓝 l) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₃:Tendsto (fun ε:ℝ≥0 => ((p+1)*g:ℝ)^2*ε) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine (t₃.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (t₁.eventually hc), nhdsWithin_le_nhds (t₂.eventually hc),
    nhdsWithin_le_nhds (t₀.eventually (gt_mem_nhds hl))] with ε hε h₁ h₂ h₃
  have hε':(ε:ℝ) ≠ 0 := (NNReal.coe_pos.2 hε).ne'
  rw [memPred, powEqPr, powEqPr, powEqPr, h₁, h₂, NNReal.coe_sub h₃.le]
  push_cast
  field_simp
  ring
/-- 以乘4的积约束绝对值 -/
theorem mulLeRightLeLeOneLeft (l:ℝ≥0) {g C ε:ℝ≥0} (hg:g ≤ C) (hε:0 < ε) (hε₁:ε ≤ 1) {μ:ℝ} (hμ:0 < μ) :
    |memPred p l g ε μ| ≤ 4*(((p+1)/2)^2*((2*l+C)*C)) := by
  have poly120:ε*g ≤ ε*C := mul_le_mul_right hg ε
  have hC:ε*g ≤ C := (mul_le_of_le_one_left zero_le hε₁).trans hg
  have key: ∀ t:ℝ≥0, t ≤ l+ε*g → l ≤ t+ε*g →
      |stepOnePt p t μ^2-stepOnePt p l μ^2| ≤ ((p+1)/2)^2*((2*l+C)*C)*ε := fun t h₁ h₂ => by
    have h₁':(t:ℝ) ≤ l+ε*g := by exact_mod_cast h₁
    have h₂':(l:ℝ) ≤ t+ε*g := by exact_mod_cast h₂
    have h₃:(ε:ℝ)*g ≤ ε*C := by exact_mod_cast poly120
    have h₄:(ε:ℝ)*g ≤ C := by exact_mod_cast hC
    refine (addSq l.coe_nonneg t.coe_nonneg hμ).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      (by positivity)) (by positivity)
  have h₁ := abs_le.1 (key (l+ε*g) le_rfl (le_self_add.trans le_self_add))
  have h₂ := abs_le.1 (key (l-ε*g) (tsub_le_self.trans le_self_add) le_tsub_add)
  rw [memPred, abs_div, NNReal.abs_eq, div_le_iff₀ (NNReal.coe_pos.2 hε)]
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
/-- 由单调性证极限为零 -/
theorem tendstoConst (m:Measure ℝ) [IsFiniteMeasure m] (h:m (Ico 1 (p:ℝ))ᶜ = 0) {l:ℝ≥0}
    (hl:LogbPr p m l) (γ:BddWt (p := p)) :
    Tendsto (fun ε:ℝ≥0 => (((const l).add (γ.smul ε)).mesPr m+((const l).logbPr (γ.smul ε)).mesPr m -
      2*(const (p := p) l).mesPr m)/ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hae: ∀ᵐ μ ∂m, μ ∈ Ico (1:ℝ) p := h
  have revA: ∀ ε:ℝ≥0, Integrable (fun μ => 2*stepOnePt p (l+ε*γ.1 μ:ℝ≥0) μ^2) m :=
    fun ε => intgMs h ((const l).add (γ.smul ε))
  have hIntegrableEqInt: ∀ ε:ℝ≥0, Integrable (fun μ => 2*stepOnePt p (l-ε*γ.1 μ:ℝ≥0) μ^2) m :=
    fun ε => intgMs h ((const l).logbPr (γ.smul ε))
  have int: ∀ ε:ℝ≥0, Integrable (fun μ => 2*stepOnePt p (l+ε*γ.1 μ:ℝ≥0) μ^2 +
      2*stepOnePt p (l-ε*γ.1 μ:ℝ≥0) μ^2) m := fun ε => (revA ε).add (hIntegrableEqInt ε)
  have rev3:Integrable (fun μ => 2*(2*stepOnePt p l μ^2)) m := (intgMs h (const l)).const_mul 2
  have e: ∀ ε:ℝ≥0, (((const l).add (γ.smul ε)).mesPr m+((const l).logbPr (γ.smul ε)).mesPr m -
      2*(const (p := p) l).mesPr m)/ε = ∫ μ, memPred p l (γ.1 μ) ε μ ∂m := fun ε => by
    simp only [memPred]
    rw [integral_div, integral_sub (int ε) rev3, integral_add (revA ε) (hIntegrableEqInt ε), integral_const_mul 2 fun μ =>
      2*stepOnePt p l μ^2, prMs, prMs, prMs]
    rfl
  simp only [e]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝[>] (0:ℝ≥0))
    (F := fun ε μ => memPred p l (γ.1 μ) ε μ) (f := fun _ => 0) (fun _ => 4*(((p+1)/2)^2*((2*l+C)*C)))
    (.of_forall fun ε => (((int ε).sub rev3).div_const (ε:ℝ)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · simpa only [integral_zero] using lim
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact hae.mono fun μ hμ => mulLeRightLeLeOneLeft l (hC ⟨μ, hμ, rfl⟩) hε.1 hε.2 (one_pos.trans_le hμ.1)
  · filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNeA
    exact tendstoGt35 hl.1 _ (one_pos.trans_le hμ.1) hNeA
end APF.ResGeo.IsFinLogb
end
end

/- P.M42182 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime]
/-- 点与超平面中有m=m' -/
theorem constCtbleGe {m m':Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) (h':m' (Set.Ico 1 (p:ℝ))ᶜ = 0)
    (e: ∀ l:ℝ≥0, 0 < l → (BddWt.const (p := p) l).mesPr m = (BddWt.const (p := p) l).mesPr m'):m = m' :=
  IsFinLogb.constCtbleGe h h' e
/-- 核验点与超平面中的l -/
theorem ctbleGe (m:Measure ℝ) [IsFiniteMeasure m]:{l:ℝ≥0 | ¬LogbPr p m l}.Countable :=
  IsFinLogb.ctbleGe m
/-- 点与超平面中极限为零 -/
theorem tendstoConst (m:Measure ℝ) [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {l:ℝ≥0}
    (hl:LogbPr p m l) (γ:BddWt (p := p)) :
    Tendsto (fun ε:ℝ≥0 => (((BddWt.const l).add (γ.smul ε)).mesPr m+((BddWt.const l).logbPr (γ.smul ε)).mesPr m -
      2*(BddWt.const (p := p) l).mesPr m)/ε) (𝓝[>] 0) (𝓝 0) :=
  IsFinLogb.tendstoConst m h hl γ
/-- 点与超平面中有R γ γ' -/
theorem smulNeg (m:Measure ℝ) [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0)
    (R:BddWt (p := p) → BddWt (p := p) → Prop)
    (_congr: ∀ γ γ' δ δ', (∀ μ, γ.1 μ+δ'.1 μ = δ.1 μ+γ'.1 μ) → R γ γ' → R δ δ')
    (add: ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul: ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg: ∀ γ γ', R γ γ' → R γ' γ)
    (pos: ∀ γ γ', R γ γ' → R (γ.logbPr γ') (.const 0))
    (lim: ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ-γ'.1 μ:ℝ)-(δ.1 μ-δ'.1 μ:ℝ))^2 ∂m < ε) → R γ γ')
    (one:R (.const 1) (.const 0))
    (star: ∀ l, 0 < l → R ((BddWt.const l).logbSmul.add (BddWt.const l).smulPr) (.const 0)) (γ γ'):R γ γ' :=
  lim γ γ' fun _ hε => IsFinLogb.ClA.genEqEval ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end APF.ResGeo
end
end

/- P.M55175 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 PHM ZeroNeOneOnePt
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
/-- 构造MemLp所需见证 -/
theorem BddWt.memLp2 (γ:BddWt (p := p)) {m:Measure ℝ} [IsFiniteMeasure m] (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ:ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
variable {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 环化简，把幂化为商 -/
theorem PHM.Compatible.dist57 {X Y:PHM a} (h:Compatible X Y) (s) :
    dist (X.ptFil s) (Y.ptFil s)^2 = dist (X.f 0) (Y.f 0)^2/2 := by
  rw [intIoi, intIoi, setoidEqPow, setoidEqPow, h.mat115]
  ring
namespace SpectralRep
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X:PHM a} (B:SpectralRep X)
/-- 由APF.RMA.box构造oneMod31 -/
def oneMod31 (γ γ':BddWt (p := p)) (s t:OnePoint (ZMod p)):M.F := (APF.RMA.box ((B.ofWt γ).ptFil s) ((B.ofWt γ').ptFil t))
variable {s t u:OnePoint (ZMod p)}
/-- 按定义，把ptFil化为APF.RMA.box -/
theorem setoid25 (γ δ:BddWt) (s):(B.ofWt (γ.add δ)).ptFil s = (APF.RMA.box ((B.ofWt γ).ptFil s) ((B.ofWt δ).ptFil s)) :=
  (B.add γ δ _ fun _ => rfl).setoidA s
/-- 按定义，把ptFil化为数乘 -/
theorem smulEqSetoid (c:ℝ≥0) (γ:BddWt) (s):(B.ofWt (γ.smul c)).ptFil s = c • (B.ofWt γ).ptFil s := by
  rw [(B.smul c γ _ fun _ => rfl).setoidA, PHM.smulEqSetoid]
/-- 把B.oneMod31化为ptFil -/
theorem constEqSetoid (γ:BddWt) (s t):B.oneMod31 γ (.const 0) s t = (B.ofWt γ).ptFil s := by
  rw [oneMod31, (B.constEqv 0).setoidA, PHM.smulEqSetoid, RMA.valEqZero3, boxEqTop]
/-- 核对B.oneMod31的等式 -/
theorem smulBoxEq (γ γ':BddWt) (s t):B.oneMod31 γ' γ s t = B.oneMod31 γ γ' t s := boxMidEqL _ _
/-- 将B.oneMod31化为数乘 -/
theorem smul4 (c:ℝ≥0) (γ γ':BddWt) (s t):B.oneMod31 (γ.smul c) (γ'.smul c) s t = c • B.oneMod31 γ γ' s t := by
  rw [oneMod31, smulEqSetoid, smulEqSetoid, ← boxE, oneMod31]
/-- 把B.oneMod31化为APF.RMA.box -/
theorem setoidIdSetoidEq (h:s ≠ t) (γ γ' δ δ':BddWt) :
    B.oneMod31 (γ.add δ) (γ'.add δ') s t = (APF.RMA.box (B.oneMod31 γ γ' s t) (B.oneMod31 δ δ' s t)) := by
  rw [oneMod31, setoid25, setoid25, BindD.elimBoxEq2 ((B.ofWt δ).setoid4 h) ((B.ofWt δ').setoid4 h.symm)
    (setoid6 (B.topBoxH _ _) h) (setoid10 (B.topBoxH _ _) h) (setoid10 (B.topBoxH _ _) h.symm)
    (setoid6 (B.topBoxH _ _) h.symm) (setoid10 (B.topBoxH _ _) h.symm), oneMod31, oneMod31]
/-- 把APF.RMA.box化为ptFil -/
private theorem setoid23 (h:s ≠ t) (γ γ' δ':BddWt) :
    (APF.RMA.box (B.oneMod31 γ γ' s t) (APF.RMA.box ((B.ofWt δ').ptFil s) ((B.ofWt γ').ptFil s))) = (B.ofWt (γ.add δ')).ptFil s := by
  rw [oneMod31, setoid25, BindD.hnEq ((B.ofWt γ').setoid4 h.symm) (setoid10 (B.topBoxH _ _) h.symm)
    (setoid10 (B.topBoxH _ _) h.symm)]
/-- 以积分表示距离平方 -/
theorem distEqInt4 (h:s ≠ t) (γ γ' δ δ':BddWt):dist (B.oneMod31 γ γ' s t) (B.oneMod31 δ δ' s t)^2 =
    (∫ μ, ((γ.1 μ-γ'.1 μ:ℝ)-(δ.1 μ-δ'.1 μ:ℝ))^2 ∂B.m)/2 := by
  have topA := (B.ofWt (δ'.add γ')).setoid4 h
  have par: ∀ η η', BindD ((B.ofWt (δ'.add γ')).ptFil s) ((B.ofWt (δ'.add γ')).ptFil t) (B.oneMod31 η η' s t) :=
    fun η η' => BindD.box topA (setoid6 (B.topBoxH _ _) h) (setoid10 (B.topBoxH _ _) h)
  rw [← BindD.distBd topA (par γ γ') (par δ δ'), setoid25, B.setoid23 h, boxMidEqL ((B.ofWt δ').ptFil s),
    B.setoid23 h, (B.topBoxH _ _).dist57, (B.distEqSm _ _).1]
  congr 2 with μ
  simp only [BddWt.add, NNReal.coe_add]
  ring
/-- 用ε控制距离 -/
theorem distStrictBd2 (h:s ≠ t) {m:Measure ℝ} [IsFiniteMeasure m] (hm:m (Set.Ico 1 (p:ℝ))ᶜ = 0) (le:B.m ≤ m)
    {γ γ' δ δ':BddWt} {ε:ℝ} (hε:0 < ε)
    (opTgt: ∫ μ, ((γ.1 μ-γ'.1 μ:ℝ)-(δ.1 μ-δ'.1 μ:ℝ))^2 ∂m < ε^2) :
    dist (B.oneMod31 γ γ' s t) (B.oneMod31 δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.memLp2 hm).sub (γ'.memLp2 hm)).sub ((δ.memLp2 hm).sub (δ'.memLp2 hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.distEqInt4 h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt opTgt).trans (by nlinarith [sq_pos_of_pos hε]))
/-- 线性组合核对B.oneMod31的等式 -/
theorem powEqZeroIffNeZeroEq (h:s ≠ t) {γ γ' δ δ':BddWt} (e: ∀ μ, γ.1 μ+δ'.1 μ = δ.1 μ+γ'.1 μ) :
    B.oneMod31 γ γ' s t = B.oneMod31 δ δ' s t := by
  have zero: ∀ μ, ((γ.1 μ-γ'.1 μ:ℝ)-(δ.1 μ-δ'.1 μ:ℝ))^2 = 0 := fun μ => by
    have:(γ.1 μ+δ'.1 μ:ℝ) = δ.1 μ+γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.distEqInt4 h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
/-- 将APF.RMA.box化为数乘 -/
theorem logbPr6 (hst:s ≠ t) (hsuAux:s ≠ u) (htu:t ≠ u) (γ γ':BddWt) :
    (APF.RMA.box (B.oneMod31 γ γ' s t) (B.oneMod31 γ γ' s u)) = (2:ℝ≥0) • (B.ofWt (γ.logbPr γ')).ptFil s := by
  have diff: ∀ μ, γ.1 μ+(γ'.logbPr γ).1 μ = (γ.logbPr γ').1 μ+γ'.1 μ := fun μ => by
    change γ.1 μ+(γ'.1 μ-γ.1 μ) = γ.1 μ-γ'.1 μ+γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have suppE:pairing (B.ofWt (γ.logbPr γ')) (B.ofWt (γ'.logbPr γ)) = 0 := by
    rw [B.pairing_ofWeight_eq_integral]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ-γ'.1 μ:ℝ≥0):ℝ)*(γ'.1 μ-γ.1 μ:ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par:BindD ((B.ofWt (γ'.logbPr γ)).ptFil t) ((B.ofWt (γ'.logbPr γ)).ptFil u) ((B.ofWt (γ.logbPr γ')).ptFil s) := by
    rw [BindD, (B.topBoxH _ _).matEqZero12 suppE, (B.topBoxH _ _).matEqZero12 suppE, add_zero]
  rw [B.powEqZeroIffNeZeroEq hst diff, B.powEqZeroIffNeZeroEq hsuAux diff, oneMod31, oneMod31,
    BindD.hnEq ((B.ofWt _).setoid4 htu) par par, ← one_add_one_eq_two, ← add5, one_smul]
end SpectralRep
end APF.ResGeo
end
end

/- P.M43126 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM AeEqIcc
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
section Rep
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E:ι → PHM a) (e:ι → H)
/-- 规定InlH的归纳类型 -/
inductive InlH:PHM a → H → Prop
  | gen (i):InlH (E i) (e i)
  | sum {A B C f g}:IsBoxSum A B C → InlH A f → InlH B g → InlH C (f+g)
  | diff {A B C f g}:IsBoxSum A B C → InlH A f → InlH C g → InlH B (g-f)
  | smul {A f} (c:ℝ≥0):InlH A f → InlH (c • A) ((c:ℝ) • f)
  | lim {A:ℕ → PHM a} {f:ℕ → H} {B g}:(∀ k, InlH (A k) (f k)) → sf3 A B →
      (∀ W, (∀ k, Compatible (A k) W) → Compatible B W) → Tendsto f atTop (𝓝 g) → InlH B g
variable {E e} {A B W:PHM a} {f g w:H}
/-- 对h归纳得Compatible A W -/
theorem InlH.topBoxH (h:InlH E e A f) (hW: ∀ i, Compatible (E i) W):Compatible A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.topBoxH h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.topBox2 h₁ h₂
  | smul c _ h₁ => exact xSmul h₁ c
  | lim _ _ hc _ h₁ => exact hc W h₁
/-- 归纳，把pairing A W化为内积 -/
theorem InlH.genSumEq (h:InlH E e A f) (hW: ∀ i, Compatible (E i) W) (hw: ∀ i, pairing (E i) W = ⟪e i, w⟫_ℝ) :
    pairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.tendstoGtTop4 (r₁.topBoxH hW) (r₂.topBoxH hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.tendstoGtTop4 (r₁.topBoxH hW) (hs.topBox2 (r₁.topBoxH hW) (r₂.topBoxH hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [mul49, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.tendstoGtTop4 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc: ∀ i j, Compatible (E i) (E j)) (he: ∀ i j, pairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
/-- 构造Compatible所需见证 -/
theorem InlH.evalEqZero (h:InlH E e A f) (h':InlH E e B g):Compatible A B ∧ pairing A B = ⟪f, g⟫_ℝ := by
  have h₁: ∀ i, Compatible (E i) B := fun i => (h'.topBoxH fun j => hc j i).symm
  refine ⟨h.topBoxH h₁, h.genSumEq h₁ fun i => ?_⟩
  rw [matIdEq4, h'.genSumEq (fun j => hc j i) fun j => he j i, real_inner_comm]
/-- 推出dist (A.f 0) (B.f 0)=dist f g -/
theorem InlH.dist11 (h:InlH E e A f) (h':InlH E e B g):dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqAdd, (h.evalEqZero hc he h).2, (h'.evalEqZero hc he h').2,
    (h.evalEqZero hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
/-- 化简证条件集闭 -/
theorem clInl:IsClosed {f | ∃ A, InlH E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have hCauchySeqEqBy:CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).dist11 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := exLimSig A (fun m k => ((hA m).evalEqZero hc he (hA k)).1) hCauchySeqEqBy
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
end Rep
variable {n:Measure ℝ}
/-- Integral含I及compat -/
structure Integral (a:Action (evGL p) M) (n:Measure ℝ) where
  I:(ℝ → ℝ) → PHM a
  compat: ∀ {φ ψ}, IntLog n φ → IntLog n ψ → Compatible (I φ) (I ψ)
  matA: ∀ {φ ψ}, IntLog n φ → IntLog n ψ → pairing (I φ) (I ψ) = ∫ x, φ x*ψ x ∂n
/-- 将内积化成积分 -/
theorem toLpEqInt {φ ψ:ℝ → ℝ} (hφ:MemLp φ 2 n) (hψ:MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x*ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂, mul_comm]
/-- 选取J满足Compatible -/
theorem coeffEqMvP [IsFiniteMeasure n] (E:ℝ → PHM a) (hc: ∀ s t, Compatible (E s) (E t))
    (hle: ∀ s t, s ≤ t → Le (E s) (E t)) (hip: ∀ s t, s ≤ t → pairing (E s) (E t) = n.real (Iic s)) :
    ∃ J:Integral a n, (∀ t, PHM.Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compatible (E t) W) → ∀ φ, IntLog n φ → Compatible (J.I φ) W := by
  let e:ℝ → Lp ℝ 2 n := fun t => adjTop n (measurableSet_Iic (a := t))
  have heAux: ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, adjTop]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he: ∀ s t, pairing (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, heAux s t h]
    · rw [matIdEq4, hip t s h, real_inner_comm, heAux t s h]
  have hex: ∀ f:Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, InlH E e A f := fun f hf => by
    refine properCarrier (clInl hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (boxCondBox (hA.evalEqZero hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert InlH.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, adjTop]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex': ∀ φ, ∃ A, ∀ h:IntLog n φ, InlH E e A (h.1.toLp φ) := fun φ => by
    by_cases h:IntLog n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).evalEqZero hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).evalEqZero hc he (hI _ hψ)).2.trans (toLpEqInt _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).topBoxH hW⟩
  have hφ:IntLog n ((Iic t).indicator 1) := (IntLog.const zero_le_one).indicatorA measurableSet_Iic
  have r₁:InlH E e (I _) (e t) := hI _ hφ
  have r₂:InlH E e (E t) (e t) := .gen t
  refine eqv16 (r₁.evalEqZero hc he r₂).1 ?_
  rw [(r₁.evalEqZero hc he r₁).2, (r₂.evalEqZero hc he r₂).2, (r₁.evalEqZero hc he r₂).2]
  linarith
namespace Integral
variable (J:Integral a n) {φ ψ χ:ℝ → ℝ}
/-- 用box9推出IsBoxSum -/
theorem box4 (hφ:IntLog n φ) (hψ:IntLog n ψ) (hχ:IntLog n χ) (h: ∀ᵐ x ∂n, χ x = φ x+ψ x) :
    IsBoxSum (J.I φ) (J.I ψ) (J.I χ) := by
  have key: ∀ {ω}, IntLog n ω → pairing (J.I χ) (J.I ω) = pairing (J.I φ) (J.I ω)+pairing (J.I ψ) (J.I ω) := fun hω => by
    rw [J.matA hχ hω, J.matA hφ hω, J.matA hψ hω, ← integral_add (hφ.intgGtReal hω) (hψ.intgGtReal hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact box9 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
/-- 推出PHM.Eqv (J.I ψ) (c•J.I φ) -/
theorem eqvSmul (c:ℝ≥0) (hφ:IntLog n φ) (hψ:IntLog n ψ) (h: ∀ᵐ x ∂n, ψ x = c*φ x) :
    PHM.Eqv (J.I ψ) (c • J.I φ) := by
  have key: ∀ {ω}, IntLog n ω → pairing (J.I ψ) (J.I ω) = c*pairing (J.I φ) (J.I ω) := fun hω => by
    rw [J.matA hψ hω, J.matA hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine eqv16 (boxCond (J.compat hψ hφ) c) ?_
  rw [mul49, mul86, mul86, key hψ, matIdEq4 (J.I φ) (J.I ψ), key hφ]
  linarith
/-- 化简得PHM.Eqv (J.I ψ) (J.I φ) -/
theorem comapMap2 (hφ:IntLog n φ) (hψ:IntLog n ψ) (h:ψ =ᵐ[n] φ):PHM.Eqv (J.I ψ) (J.I φ) := by
  simpa only [PHM.xId5] using J.eqvSmul 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral
end APF.ResGeo.CompatRing
end
end

/- P.M70919 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM AeEqIcc
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 按条件分段定义polyE2 -/
def polyE2 (p:ℕ) (t x:ℝ):ℝ := if x ≤ t then p else 1
/-- 分类得IntLog n (polyE2 p t) -/
theorem poly35 {n:Measure ℝ} [IsFiniteMeasure n] (t:ℝ):IntLog n (polyE2 p t) := by
  have hp:(1:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).one_le
  refine .memBd (Measurable.ite measurableSet_Iic measurable_const measurable_const) p (.of_forall fun x => ?_)
  unfold polyE2
  split_ifs <;> constructor <;> linarith
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
/-- Spec含n及fin -/
structure Spec (X:PHM a) (lo:ℝ) where
  n:Measure ℝ
  [fin:IsFiniteMeasure n]
  supp: ∀ᵐ x ∂n, x ∈ Icc lo (p*lo)
  J:Integral a n
  base: ∀ {φ}, IntLog n φ → Compatible (J.I φ) X
  placeA:(J.I fun _ => 1).IsStarExtremal
  lower: ∀ t ≤ p*lo, Le (t.toNNReal • X) (J.I (polyE2 p t))
  upper: ∀ t, lo ≤ t → Le (J.I (polyE2 p t)) ((p*t).toNNReal • X)
/-- 分类证Spec X lo非空 -/
theorem MesEquiv.polyEqEval8 [IsAlgClosed K] (hM:M.mass = 1) {X P₀:PHM a} {lo:ℝ} {D:Set ℝ}
    (R₀:MesEquiv X P₀ lo D) (hD:Dense D) (hP:P₀.IsStarExtremal):Nonempty (Spec X lo) := by
  obtain ⟨R, hR⟩ := R₀.wittVec32 hD
  let G:StieltjesFunction ℝ :=
    ⟨fun t => pairing (R.E t) (R.E t), fun s t h => R.monoCompatLe trivial trivial h, hR⟩
  have hG: ∀ t, G t = pairing (R.E t) (R.E t) := fun _ => rfl
  have htop: ∀ t, p*lo ≤ t → G t = pairing P₀ P₀ := fun t h => eqvEqvEq (R.top t trivial h) (R.top t trivial h)
  have hb:Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot lo).mono fun t h => (R.bot t trivial h).symm)
  have ht:Tendsto G atTop (𝓝 (pairing P₀ P₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (p*lo)).mono fun t h => (htop t h).symm)
  have := G.isFiniteMeasure hb ht
  have hsupp: ∀ᵐ x ∂G.measure, x ∈ Icc lo (p*lo) := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto lo
    have h₁: ∀ᵐ x ∂G.measure, ∀ k, x ∉ Iic (u k) := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Iic hb, hG, R.bot _ trivial (hu k)]; simp)
    have h₂: ∀ᵐ x ∂G.measure, x ∉ Ioi (p*lo) := measure_eq_zero_iff_ae_notMem.1 (by
      rw [G.measure_Ioi ht, htop _ le_rfl]; simp)
    filter_upwards [h₁, h₂] with x h₁ h₂
    exact ⟨le_of_tendsto' hlim fun k => (not_le.1 (h₁ k)).le, not_lt.1 h₂⟩
  obtain ⟨J, hJA, hJcAux⟩ := coeffEqMvP (n := G.measure) R.E (fun s t => R.compat s trivial t trivial)
    (fun s t => R.mono s trivial t trivial) fun s t h => by
      rw [R.suppE s trivial t trivial h, Measure.real, G.measure_Iic hb, sub_zero, hG,
        ENNReal.toReal_ofReal (valNonneg76 _)]
  have a₁:IntLog G.measure fun _ => 1 := .const zero_le_one
  have aI: ∀ t, IntLog G.measure ((Iic t).indicator 1) := fun t => a₁.indicatorA measurableSet_Iic
  have h₁:PHM.Eqv (J.I fun _ => 1) P₀ := by
    refine eqvE (J.comapMap2 (aI (p*lo)) a₁ ?_) (eqvE (hJA _) (R.top _ trivial le_rfl))
    filter_upwards [hsupp] with x hx
    simp [hx.2]
  have hp:(1:ℝ≥0) ≤ p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have hQ: ∀ t, PHM.Eqv (R.Q t) (J.I (polyE2 p t)) := fun t => by
    have h₂ := J.box4 a₁ ((aI t).smul ((p:ℝ≥0)-1)) (poly35 (p := p) t) (.of_forall fun x => by
      by_cases hx:x ≤ t <;> simp [polyE2, hx, NNReal.coe_sub hp])
    have h₃ := J.eqvSmul ((p:ℝ≥0)-1) (aI t) ((aI t).smul _) (.of_forall fun _ => rfl)
    exact eqv23 (R.sum t trivial) (box2 h₂ h₁ (eqvE h₃ (eqvSmul (hJA t) _)) (eqvA2 _))
  exact ⟨{ n := G.measure
           supp := hsupp
           J := J
           base := fun hφ => hJcAux X (fun t => R.base t trivial) _ hφ
           placeA := hP.congr hM (eqvA h₁)
           lower := fun t h => by simpa only [min_eq_left h] using (R.lower t trivial).congr (eqvA2 _) (hQ t)
           upper := fun t h => (R.upper t trivial h).congr (hQ t) (eqvA2 _) }⟩
end APF.ResGeo.CompatRing
end
end

/- P.M87664 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing.Spec
open RMA CAT0 PHM AeEqIcc
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X:PHM a} {lo:ℝ} (S:Spec X lo) (hlo:0 < lo)
/-- 验证S.n测度有限 -/
instance:IsFiniteMeasure S.n := S.fin
include hlo
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
/-- 转换数域得lo≤p*lo -/
theorem castDiv:lo ≤ p*lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out:p.Prime).one_le)
/-- 验证逆元满足IntLog -/
theorem msInvSuppGt:IntLog S.n fun x => x⁻¹ :=
  .memBd measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)
/-- 分类时用积分控制差 -/
theorem sMonLeInt {δ t:ℝ} (ht:t ∈ Icc lo (p*lo)) {ψ} (hψ:IntLog S.n ψ)
    (hs: ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t-δ) t) :
    sMon7 X (S.J.I fun x => x⁻¹) (S.J.I ψ)-(pairing X (S.J.I ψ)-pairing (S.J.I fun x => x⁻¹) (S.J.I ψ))/2 ≤
      (lo^2)⁻¹*δ * ∫ x, ψ x ∂S.n := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  have ht0Aux:0 < t := hlo.trans_le ht.1
  have hz := S.msInvSuppGt hlo
  let c:ℝ≥0 := (p*t).toNNReal⁻¹
  have hc:(c:ℝ) = (p*t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp ht0Aux).le]
  have hr := (poly35 (n := S.n) (p := p) t).smul c
  have hDistLeE:(fun x => c*polyE2 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [polyE2, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [PHM.mul29, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp ht0Aux)).ne', PHM.xId5] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqvA (S.J.eqvSmul c (poly35 t) hr (.of_forall fun _ => rfl))) (eqvA2 X)
  have hC := S.J.box4 hr (hz.midFldGt hr hDistLeE) hz (.of_forall fun x => by ring)
  have h := addBd148 hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.matA (hz.midFldGt hr hDistLeE) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.midFldGt hr hDistLeE).intgGtReal hψ) (hψ.intgA.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0:ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [polyE2, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' ht0Aux.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le
/-- 线性组合验证Le -/
theorem detEqOne_2:Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.msInvSuppGt hlo
  refine setoidEqOrNe (S.base hz) (sub_nonpos.1 (valNonpos8 (castDiv hlo) one_pos S.supp
    (fun ψ => sMon7 X (S.J.I fun x => x⁻¹) (S.J.I ψ)-(pairing X (S.J.I ψ)-pairing (S.J.I fun x => x⁻¹) (S.J.I ψ))/2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.sMonLeInt hlo ht hψ hs) hz))
  have hs := S.J.box4 hφ hψ hχ (.of_forall h)
  have h₁ := sMonBd3 hs X (S.J.I fun x => x⁻¹)
  have h₂ := add161 hs (S.base hφ) (S.base hψ)
  have h₃ := add161 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith
omit hlo in
/-- 用pairing控制乘s的积 -/
theorem mulLePoly {s:ℝ} (h0:0 ≤ s) (hs:s ≤ p*lo) {W} (hX:Compatible X W) (h:Compatible (S.J.I (polyE2 p s)) W) :
    s*pairing X W ≤ pairing (S.J.I (polyE2 p s)) W := by
  have := (S.lower s hs).leNonnegRightNonnegLe (xSmul hX _) h
  rwa [mul49, Real.coe_toNNReal _ h0] at this
/-- 分类时用积分控制差 -/
theorem subLeInt2 {δ t:ℝ} (hδ:δ ∈ Ioo 0 (lo/2)) (ht:t ∈ Icc lo (p*lo)) {ψ} (hψ:IntLog S.n ψ)
    (hs: ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t-δ) t) :
    pairing X (S.J.I ψ)-pairing (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo/2*lo)⁻¹*δ * ∫ x, ψ x ∂S.n := by
  have hz := S.msInvSuppGt hlo
  have hs0:lo/2 < t-δ := by linarith [hδ.2, ht.1]
  have hs1:0 < t-δ := by linarith
  have h₁ := S.mulLePoly hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (poly35 _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.matA (poly35 _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((poly35 (n := S.n) (p := p) (t-δ)).intgGtReal hψ).const_mul (t-δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.matA hz hψ, ← integral_sub i₁ (hz.intgGtReal hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.intgGtReal hψ)) (hψ.intgA.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0:ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [polyE2, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)
/-- 用eqv23推出PHM.Eqv -/
theorem eqvGt:PHM.Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.msInvSuppGt hlo
  have a₁:IntLog S.n fun _ => 1 := .const zero_le_one
  have h₁ := valNonpos8 (castDiv hlo) (half_pos hlo) S.supp
    (fun ψ => pairing X (S.J.I ψ)-pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.box4 hφ hψ hχ (.of_forall h)
      have h₂ := add161 hs (S.base hφ) (S.base hψ)
      have h₃ := add161 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.subLeInt2 hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.detEqOne_2 hlo
  have hAlgIffVal2: ∀ {ψ}, IntLog S.n ψ → Compatible O (S.J.I ψ) := fun hψ => hO.topBox2 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.tendstoGtTop4 (S.J.compat hz a₁) (hAlgIffVal2 a₁)
  have h₃ := S.mulLePoly (half_pos hlo).le ((half_le_self hlo.le).trans (castDiv hlo)) (eqv22 hO)
    (hAlgIffVal2 (poly35 _)).symm
  have h₄:PHM.Eqv (S.J.I (polyE2 p (lo/2))) (S.J.I fun _ => 1) := S.J.comapMap2 a₁ (poly35 _) (S.supp.mono fun x hx => by
    rw [polyE2, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [eqvEqvEq h₄ (eqvA2 O), matIdEq4 (S.J.I _) O] at h₃
  have h₅:pairing X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.tendstoGtTop4 hO.1 (topSmul O)
  have h₇ := eqvGe (hAlgIffVal2 hz) (by linarith [hO.1.valNonneg57])
  exact eqv23 (boxGe (topSmul _)) (box2 hO (eqvA2 _) h₇ (eqvA2 _))
end APF.ResGeo.CompatRing.Spec
end
end

/- P.M66385 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CompatRing
open RMA CAT0 PHM AeEqIcc
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 按条件分段定义aMemT -/
def aMemT (p:ℕ) (x:ℝ):ℝ := if x < p then x else x/p
omit [Fact p.Prime] in
/-- 点与超平面中aMemT p可测 -/
theorem ms22:Measurable (aMemT p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
/-- 线性组合证aMemT p x属于Ico -/
theorem icoMem5 {lo x:ℝ} (h₁:1 < lo) (h₂:lo < p) (hx:x ∈ Icc lo (p*lo)):aMemT p x ∈ Ico (1:ℝ) p := by
  have hp:(0:ℝ) < p := by linarith
  unfold aMemT
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
/-- 用逆元定义pull -/
def pull (γ:BddWt (p := p)) (x:ℝ):ℝ := γ.1 (aMemT p x)*x⁻¹
namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X:PHM a} {lo:ℝ} (S:Spec X lo)
/-- 用映射定义m -/
def m:Measure ℝ := (S.n.withDensity fun x => (x⁻¹*x⁻¹).toNNReal).map (aMemT p)
/-- 由几乎处处相等替换积分 -/
theorem pullMs (γ γ':BddWt (p := p)) :
    ∫ x, pull γ x*pull γ' x ∂S.n = ∫ μ, (γ.1 μ*γ'.1 μ:ℝ) ∂S.m := by
  have hm:Measurable fun μ => (γ.1 μ*γ'.1 μ:ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map ms22.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
/-- 由zRange推得indicatorGt3 -/
theorem indicatorGt3 [IsAlgClosed K] (hM:M.mass = 1) {A:Set ℝ} (hA:MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsStarExtremal := by
  have a₁:IntLog S.n fun _ => 1 := .const zero_le_one
  refine IsStarExtremal.zRange hM (S.J.box4 (a₁.indicatorA hA) (a₁.indicatorA hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.placeA
  rw [S.J.matA (a₁.indicatorA hA) (a₁.indicatorA hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx:x ∈ A <;> simp [hx]
variable (h₁:1 < lo) (h₂:lo < p)
include h₁ h₂
/-- 由单调性得IntLog S.n (pull γ) -/
theorem pullMs2 (γ:BddWt (p := p)):IntLog S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .memBd ((γ.2.1.comp ms22).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1:1 ≤ x := h₁.le.trans hx.1
  have hx0:0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ:(γ.1 (aMemT p x):ℝ) ≤ C := hC ⟨_, icoMem5 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩
/-- 分类证清分母核对pull条件 -/
theorem indicatorToNNReal_5 [IsAlgClosed K] (hM:M.mass = 1) (I:Set ℝ) (γ:BddWt (p := p))
    (h: ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ):(S.J.I (pull γ)).IsStarExtremal := by
  have hp:(0:ℝ) < p := by linarith
  have a₁:IntLog S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (aMemT p x) ≠ 0}
  have hT:MeasurableSet T := (γ.2.1.comp ms22) (measurableSet_singleton 0).compl
  have hA:MeasurableSet (T ∩ Iio (p:ℝ)) := hT.inter measurableSet_Iio
  have hB:MeasurableSet (T ∩ Ici (p:ℝ)) := hT.inter measurableSet_Ici
  have botGt := (a₁.indicatorA hB).smul ((p:ℝ≥0)^(-1:ℤ))
  refine IsStarExtremal.mprA hM (S.J.box4 (a₁.indicatorA hA) botGt (S.pullMs2 h₁ h₂ γ) ?_) ?_ (S.indicatorGt3 hM hA)
    (((S.indicatorGt3 hM hB).powGe2 hM (-1)).congr hM
      (eqvA (S.J.eqvSmul _ (a₁.indicatorA hB) botGt (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0:x ≠ 0 := by linarith [hx.1]
    by_cases hxTAux:x ∈ T
    · have hw:(γ.1 (aMemT p x):ℝ) = aMemT p x := by
        have hI:aMemT p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (aMemT p x) ≠ 0 from hxTAux)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (icoMem5 h₁ h₂ hx).1)]
      rw [pull, hw, aMemT]
      by_cases hxp:x < p
      · simp [hxTAux, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, hxTAux, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0:γ.1 (aMemT p x) = 0 := not_not.1 hxTAux
      simp [pull, hxTAux, h0]
  · rw [S.J.matA (a₁.indicatorA hA) botGt]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx:x < p <;> simp [hx]
include S in
/-- 由单调性证SpectralRep非空 -/
theorem outPr [IsAlgClosed K] (hM:M.mass = 1):Nonempty (SpectralRep X) := by
  have hlo:0 < lo := zero_lt_one.trans h₁
  have hz := S.msInvSuppGt hlo
  have hγ := S.pullMs2 h₁ h₂
  have hfin:IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹*x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.intgGtReal hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            ofWt := fun γ => S.J.I (pull γ)
            add := fun γ γ' bs2 h => S.J.box4 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.eqvSmul c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            pairing_ofWeight_eq_integral := fun γ γ' => (S.J.matA (hγ _) (hγ _)).trans (S.pullMs γ γ')
            one := eqvE (S.J.comapMap2 hz (hγ _) (.of_forall fun x => by simp [pull, BddWt.const])) (S.eqvGt hlo)
            isStarExtremal_indicator := S.indicatorToNNReal_5 h₁ h₂ hM }⟩
  rw [m, Measure.map_apply ms22 measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => icoMem5 h₁ h₂ hx)
end Spec
end APF.ResGeo.CompatRing
end
end

/- P.M86689 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
section Periodic
variable {w c:ℝ → ℝ} (hw:Continuous w) (hper:Function.Periodic w 1) (hc:Measurable c)
  (m m':Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m']
include hw hper
/-- 按定义得∃C,∀x,‖w x‖≤C -/
private theorem ptsLeEval: ∃ C, ∀ x, ‖w x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous one_ne_zero hw)
  exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩
include hc
/-- 证明c μ-u连续 -/
private theorem contGtShift2:Continuous fun u => ∫ μ, w (c μ-u) ∂m := by
  obtain ⟨C, hC⟩ := ptsLeEval hw hper
  refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_) (fun u => ae_of_all _ fun μ => hC _)
    (integrable_const C) (ae_of_all _ fun μ => by fun_prop)
  exact (hw.measurable.comp (hc.sub_const u)).aestronglyMeasurable
/-- 环化简，把二重积分化为和 -/
private theorem intEqReal2 (a:ℝ) :
    ∫ u in a..a+1, ∫ μ, w (c μ-u) ∂m = m.real Set.univ * ∫ t in (0:ℝ)..0+1, w t := by
  obtain ⟨C, hC⟩ := ptsLeEval hw hper
  have inner: ∀ μ, ∫ u in a..a+1, w (c μ-u) = ∫ t in (0:ℝ)..0+1, w t := fun μ => by
    rw [intervalIntegral.integral_comp_sub_left, ← hper.intervalIntegral_add_eq (c μ-(a+1))]
    congr 1
    ring
  have:IsFiniteMeasure (volume.restrict (Set.uIoc a (a+1))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [intervalIntegral_integral_swap]
  · simp only [inner, integral_const, smul_eq_mul]
  · refine Integrable.of_bound ?_ C (ae_of_all _ fun q => hC _)
    exact (hw.measurable.comp ((hc.comp measurable_snd).sub measurable_fst)).aestronglyMeasurable
/-- 由intEqReal2推得int45 -/
private theorem int45 (hm:m Set.univ = m' Set.univ)
    (h: ∀ u, ∫ μ, w (c μ-u) ∂m ≤ ∫ μ, w (c μ-u) ∂m') (u:ℝ) :
    ∫ μ, w (c μ-u) ∂m = ∫ μ, w (c μ-u) ∂m' := by
  by_contra hNeA
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (lt_add_one u)
    (contGtShift2 hw hper hc m).continuousOn (contGtShift2 hw hper hc m').continuousOn (fun x _ => h x)
    ⟨u, ⟨le_rfl, (lt_add_one u).le⟩, (h u).lt_of_ne hNeA⟩
  rw [intEqReal2 hw hper hc, intEqReal2 hw hper hc, Measure.real, Measure.real, hm] at lt
  exact lt_irrefl _ lt
end Periodic
variable {p:ℕ} [Fact p.Prime]
/-- 用积定义sumEqMul -/
private def sumEqMul (p:ℕ) (t:ℝ):ℝ := 2*((p+1)/2-(p:ℝ)^Int.fract t)^2
/-- 化简证环化简证sumEqMul p连续 -/
private theorem cont78:Continuous (sumEqMul p) := by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  refine ContinuousOn.comp_fract'' (f := fun t:ℝ => 2*((p+1)/2-(p:ℝ)^t)^2)
    (Continuous.continuousOn ?_) ?_
  · have := Real.continuous_const_rpow hp.ne'
    fun_prop
  · simp only [Real.rpow_zero, Real.rpow_one]
    ring
omit [Fact p.Prime] in
/-- 改写验证Function.Periodic -/
private theorem periodic4:Function.Periodic (sumEqMul p) 1 := fun t => by
  rw [sumEqMul, sumEqMul, Int.fract_add_one]
/-- 由sumEqMul推得kernelEqSub -/
private theorem kernelEqSub {l μ:ℝ} (hl:0 < l) (hμ:0 < μ) :
    2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 =
      l^2*sumEqMul p (Real.logb p μ-Real.logb p l) := by
  have hp:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
  have hp₀:(0:ℝ) < p := zero_lt_one.trans hp
  have fr:Int.fract (Real.logb p μ-Real.logb p l) =
      Real.logb p μ-Real.logb p l+(⌈Real.logb p (l/μ)⌉ : ℤ) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ.ne', ← neg_sub (Real.logb p l), Int.floor_neg]
    push_cast
    ring
  rw [sumEqMul, fr, Real.rpow_add hp₀, Real.rpow_sub hp₀, Real.rpow_logb hp₀ hp.ne' hμ, Real.rpow_logb hp₀ hp.ne' hl,
    Real.rpow_intCast]
  field_simp
/-- 把积分化为积 -/
private theorem logb3 {m:Measure ℝ} (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) {l:ℝ} (hl:0 < l) :
    ∫ μ, 2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 ∂m =
      l^2 * ∫ μ, sumEqMul p (Real.logb p μ-Real.logb p l) ∂m := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 h] with μ hμ using kernelEqSub hl (zero_lt_one.trans_le hμ.1)
/-- 化简得m=m' -/
theorem mId3 {m m':Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h:m (Set.Ico 1 (p:ℝ))ᶜ = 0) (h':m' (Set.Ico 1 (p:ℝ))ᶜ = 0) (hm:m Set.univ = m' Set.univ)
    (le: ∀ l:ℝ≥0, 0 < l → ∫ μ, 2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 ∂m ≤
      ∫ μ, 2*((p+1)*l/2-μ*(p:ℝ) ^ ⌈Real.logb p (l/μ)⌉)^2 ∂m'):m = m' := by
  have hp:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
  have hp₀:(0:ℝ) < p := zero_lt_one.trans hp
  have diffExp:Measurable (Real.logb p) := Real.measurable_log.div_const _
  have key := int45 (cont78 (p := p)) periodic4 diffExp m m' hm fun u => by
    have pos:0 < (p:ℝ)^u := Real.rpow_pos_of_pos hp₀ u
    have := le (NNReal.mk _ pos.le) pos
    rw [NNReal.coe_mk, logb3 h pos, logb3 h' pos, Real.logb_rpow hp₀ hp.ne'] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine constCtbleGe h h' fun l hl => ?_
  have hl':(0:ℝ) < l := hl
  simp only [BddWt.mesPr, BddWt.const, BddWt.logbPr2, hl'.ne', ite_false]
  rw [logb3 h hl', logb3 h' hl', key]
end APF.ResGeo
end
end

/- P.M86121 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {A B C A' B' G L Y:PHM a}
/-- 化简得Compatible (s•A) B -/
theorem xSmul (h:Compatible A B) (s:ℝ≥0):Compatible (s • A) B := by
  simpa only [PHM.xId5] using h.smul s 1
/-- 化简得Compatible A (s•B) -/
theorem boxCond (h:Compatible A B) (s:ℝ≥0):Compatible A (s • B) := by
  simpa only [PHM.xId5] using h.smul 1 s
/-- 改写得s⁻¹•s•A=A -/
theorem aE27 {s:ℝ≥0} (hs:s ≠ 0) (A:PHM a):s⁻¹ • s • A = A := by
  rw [PHM.mul29, inv_mul_cancel₀ hs, PHM.xId5]
/-- 改写得s•s⁻¹•A=A -/
theorem aE36 {s:ℝ≥0} (hs:s ≠ 0) (A:PHM a):s • s⁻¹ • A = A := by
  rw [PHM.mul29, mul_inv_cancel₀ hs, PHM.xId5]
/-- 化简得Compatible A B -/
theorem aE41 {s:ℝ≥0} (hs:s ≠ 0) (h:Compatible (s • A) B):Compatible A B := by
  simpa only [aE27 hs] using xSmul h s⁻¹
/-- 推出Compatible C A -/
theorem hC4 (h:IsBoxSum A B C):Compatible C A := h.topBoxH A.topSmul h.1.symm
/-- 推出Compatible C B -/
theorem hCAux (h:IsBoxSum A B C):Compatible C B := h.topBoxH h.1 B.topSmul
/-- 点与超平面中有Le A C -/
theorem hCA2 (h:IsBoxSum A B C):Le A C := ⟨B, h⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 分类得Compatible G L -/
theorem mulEqZeroIff {c:ℝ≥0} (h:Le G (c • L)):Compatible G L := by
  by_cases hc:c = 0
  · subst hc
    have h₁:pairing G G ≤ 0 := by
      simpa [mul49] using h.leNonnegRightNonnegLe G.topSmul h.topBoxH.symm
    have h₂:radius (G.f 0) = 0 := by
      rw [tendstoGtTop9] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃:radius (G.h 0) = 0 := by rw [G.matEqMatEq (evMono 0), h₂]
    refine (L.topSmul.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [iffEqZeroDist.1 h₂]; simp
    · rw [iffEqZeroDist.1 h₃]; simp
  · exact (aE41 hc h.topBoxH.symm).symm
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 环化简，将sMon7化为商 -/
theorem sMonEqSub (h:Le A B) (hA:Compatible A Y) (hB:Compatible B Y):sMon7 B A Y = (pairing B Y-pairing A Y)/2 := by
  obtain ⟨D, hD⟩ := h
  have hPowEqLtTwoPowSelf_2:Compatible D Y := hD.topBox2 hA hB
  rw [sMon2 hD hPowEqLtTwoPowSelf_2, hD.tendstoGtTop4 hA hPowEqLtTwoPowSelf_2]
  ring
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写证环化简求sMon7的值 -/
theorem sMonEqMul2 (h:Compatible L Y) (s t:ℝ≥0):sMon7 (s • L) (t • L) Y = |(s:ℝ)-t| * pairing L Y/2 := by
  wlog hst:t ≤ s generalizing s t
  · rw [sMonE, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [sMonEqSub (actSmul L hst) (xSmul h t) (xSmul h s), mul49, mul49,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 将sMon7值化为s*sMon7 A B Y -/
theorem sMon4 (s:ℝ≥0) (A B Y:PHM a):sMon7 (s • A) (s • B) Y = s*sMon7 A B Y := by
  simpa only [PHM.xId5, NNReal.coe_one, mul_one] using sMon6 s 1 A B Y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出sMon7 A B (t•Y)=t*sMon7 A B Y -/
theorem sMonId5 (t:ℝ≥0) (A B Y:PHM a):sMon7 A B (t • Y) = t*sMon7 A B Y := by
  simpa only [PHM.xId5, NNReal.coe_one, one_mul] using sMon6 1 t A B Y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 用和控制sMon7 A C Y -/
theorem submonBd2 (hAB:Compatible A B) (hBC:Compatible B C) (hAC:Compatible A C) (Y:PHM a) :
    sMon7 A C Y ≤ sMon7 A B Y+sMon7 B C Y := by
  rw [← sMon3 (boxCondBox hAB) (boxCondBox hBC.symm) hAC]
  exact submonBd (boxCondBox hAB) (boxCondBox hBC.symm).symm hAB hAC B.topSmul hBC Y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写证线性组合得Le A' B' -/
theorem eNNRealBd (hA:IsBoxSum A C A') (hB:IsBoxSum B C B') (h:Le A B):Le A' B' := by
  have hAB := h.topBoxH
  have hA':Compatible A A' := (hC4 hA).symm
  have hB':Compatible B A' := (hA.topBoxH hAB hB.1.symm).symm
  have hC':Compatible C A' := (hCAux hA).symm
  refine setoidEqOrNe (hB.topBoxH hB' hC').symm ?_
  rw [sMon3 hB hA hAB.symm, sMonEqSub h hA' hB', hB.tendstoGtTop4 hB' hC', hA.tendstoGtTop4 hA' hC']
  linarith
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写证线性组合得Le A B -/
theorem hcMapLe (hA:IsBoxSum A C A') (hB:IsBoxSum B C B') (hAB:Compatible A B) (h:Le A' B'):Le A B := by
  have hC:Compatible C A := hA.1.symm
  refine setoidEqOrNe hAB ?_
  rw [← sMon3 hB hA hAB.symm, sMonEqSub h (hC4 hA) (hB.topBoxH hAB.symm hC), hB.tendstoGtTop4 hAB.symm hC,
    hA.tendstoGtTop4 A.topSmul hC]
  linarith
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写证线性组合得Le A B -/
theorem linar (hCoeffMemL:Le A L) (hAB:Compatible A B) (hB:Compatible B L)
    (h:sMon7 B A L ≤ (pairing B L-pairing A L)/2):Le A B := by
  have hA := hCoeffMemL.topBoxH
  obtain ⟨D, hD⟩ := hCoeffMemL
  have hBD:Compatible B D := (hD.topBox2 hAB hB.symm).symm
  have hDL:Compatible D L := (hCAux hD).symm
  refine hcMapLe hD (boxCondBox hBD) hAB (setoidEqOrNe ((boxCondBox hBD).topBoxH hB hDL).symm ?_)
  rw [sMon3 (boxCondBox hBD) hD hAB.symm, (boxCondBox hBD).tendstoGtTop4 hB hDL]
  linarith [hD.tendstoGtTop4 hA hDL]
end APF.ResGeo.CosDist
end
end

/- P.M54965 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X G L P R T T' W:PHM a} {η:MonotoneZero p M}
/-- 要求sm80含fin及powEqRk -/
structure sm80 (L G:PHM a) (η:MonotoneZero p M):Prop where
  fin:η.MatEnd
  powEqRk:radius η^2 = pairing G G/2
  fib: ∀ s, η.rHBd (ptEmb p s) = G.ptFil s
  deg: ∀ Z, Compatible Z L → idlEqP Z η = (p-1)*pairing L G/2-(p+1)*sMon7 Z L G
/-- 点与超平面中有sm80 L G η -/
theorem ArFm28.sm307 (h:ArFm28 L G η):sm80 L G η := ⟨h.fin, h.powEqRk, h.rHBd, fun _ => h.finsupp4⟩
/-- 环化简得sm80 L (t•G) (t•η) -/
theorem sm80.smul (h:sm80 L G η) (t:ℝ≥0):sm80 L (t • G) (t • η) where
  fin := h.fin.smul t
  powEqRk := by rw [val3, mul_pow, h.powEqRk, mul323]; ring
  fib s := by rw [monEnd.matMatIdEq, h.fib, smulEqSetoid]
  deg Z hZImpl := by
    have h₁:CosDist.idlEqP Z (t • η) = t*CosDist.idlEqP Z η := monEnd.mul38 _ _ _ _
    rw [h₁, h.deg Z hZImpl, mul86, sMonId5]
    ring
/-- 选取η使sm80 L G η -/
theorem smGtSetoid (hL:L.IsStarExtremal) {c:ℝ≥0} (hG:Le G (c • L)): ∃ η:MonotoneZero p M, sm80 L G η := by
  have hc:c+1 ≠ 0 := by positivity
  have h₁:Le G ((c+1) • L) :=
    hG.trans (actSmul L le_self_add) (boxCond (mulEqZeroIff hG) _)
  have h₂ := h₁.smul (c+1)⁻¹
  rw [aE27 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := polyEqZero2 hL
  exact ⟨_, by simpa only [aE36 hc] using (finBox hw hB OnePoint.infty).sm307.smul (c+1)⟩
variable [IsAlgClosed K] (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] in
/-- 用sMon7控制乘(p-1)的积 -/
theorem mulLeSMon (hR:R.IsStarExtremal) (hP:P.IsStarExtremal) (hPR:Compatible P R) {c:ℝ≥0} (hG:Le G (c • R)) :
    (p-1)*pairing R G/2 ≤ sMon7 ((2:ℝ≥0) • P) (((p:ℝ≥0)+1) • R) G := by
  obtain ⟨η, hη⟩ := smGtSetoid hR hG
  have hk:(p:ℝ≥0)+1 ≠ 0 := by positivity
  have h₁ := rkPos ((2/((p:ℝ≥0)+1)) • P) hη.fin
  rw [iffEqZeroDist.1 ((powEqCard _).trans (hP.addEqZero2 hM)), matEqZero, hη.deg _ (xSmul hPR _)] at h₁
  have h₂ := sMon4 ((p:ℝ≥0)+1) ((2/((p:ℝ≥0)+1)) • P) R G
  rw [PHM.mul29, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith
omit [IsAlgClosed K] hM in
/-- 用和控制X.S平方 -/
theorem powLeSMon (hR:R.IsStarExtremal) (h:Compatible X R):X.S^2 ≤ R.S^2-2*(p+1)*(p-1)*sMon7 X R R +
    2*((p+1)*dist (X.ptFil OnePoint.infty) (R.ptFil OnePoint.infty))^2 := by
  obtain ⟨w, hw, hw'⟩ := polyEqZero2 hR
  have hp:(1:ℝ≥0) ≤ p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have hdegAux: ∀ Z:PHM a, idlEqP Z (evalEqMap R) = (p-1)*idlEqP Z w := fun Z => by
    have h₁:idlEqP Z (((p:ℝ≥0)-1) • w) = ((p:ℝ≥0)-1:ℝ≥0)*idlEqP Z w := monEnd.mul38 _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := powLeDist2 h
  rw [hdegAux, hdegAux, hw.finsupp4 h, hw.finsupp4 R.topSmul, sMonEqSub (Le.reflA R) R.topSmul R.topSmul] at h₁
  linarith
section ClsPrimesCondition
variable (hc:Compatible T T') (hW:IsBoxSum (((p:ℝ≥0)+1) • G) T' W) (hW':IsBoxSum ((2:ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM
/-- 构造Compatible所需见证 -/
theorem hW3:Compatible G T ∧ Compatible G T' := by
  have hk:(p:ℝ≥0)+1 ≠ 0 := by positivity
  exact ⟨aE41 hk (hW.symm.topBox2 hc.symm (hCAux hW')), aE41 hk hW.1⟩
omit hc in
/-- 由mul49推得add523 -/
theorem add523 {Z:PHM a} (hG:Compatible G Z) (hL:Compatible L Z) (hT:Compatible T Z) (hT':Compatible T' Z) :
    (p+1)*pairing G Z+pairing T' Z = 2*pairing L Z+pairing T Z := by
  have h₁ := hW.tendstoGtTop4 (xSmul hG _) hT'
  have h₂ := hW'.tendstoGtTop4 (xSmul hL _) hT
  rw [mul49] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end ClsPrimesCondition
set_option maxHeartbeats 900000 in
omit [IsAlgClosed K] in
/-- 把G.star化为APF.RMA.box -/
theorem starEqSetoid (hL:L.IsStarExtremal) (h₁:Le G L) (h₂:Le L ((p:ℝ≥0) • G)) {c:ℝ≥0} (hT:Le T (c • L))
    (hT':Le T' (c • L)) (hc:Compatible T T') (h0:pairing T T' = 0) (hW:IsBoxSum (((p:ℝ≥0)+1) • G) T' W)
    (hW':IsBoxSum ((2:ℝ≥0) • L) T W) (s):G.star 1 (ptEmb p s) = (APF.RMA.box (T.ptFil s) (T'.ptFil s)) := by
  have hp:(p:ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have hp':(p:ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨hGT, hHW_8⟩ := hW3 hc hW hW'
  have logMax_19 := h₁.topBoxH
  have hLogBd47 := (mulEqZeroIff hT).symm
  have hHT3 := (mulEqZeroIff hT').symm
  have hDLeG := add523 hW hW' G.topSmul logMax_19.symm hGT.symm hHW_8.symm
  have eL := add523 hW hW' logMax_19 L.topSmul hLogBd47.symm hHT3.symm
  have eT := add523 hW hW' hGT hLogBd47 T.topSmul hc.symm
  have hAlgMap101 := add523 hW hW' hHW_8 hHT3 hc T'.topSmul
  rw [matIdEq4 T' T, h0] at eT
  rw [h0] at hAlgMap101
  obtain ⟨ξ, hξ⟩ := smGtSetoid hL hT
  have finIdx24:idlEqP G ξ = pairing T T/2 := by
    rw [hξ.deg G logMax_19, sMonE, sMonEqSub h₁ hGT hLogBd47]
    linarith
  have hL':((p:ℝ≥0)⁻¹ • L).IsStarExtremal := by simpa only [zpow_neg_one] using hL.powGe2 hM (-1)
  have h₂':Le ((p:ℝ≥0)⁻¹ • L) G := by simpa only [aE27 hp] using h₂.smul (p:ℝ≥0)⁻¹
  obtain ⟨finIdx, hAevalIffEval⟩ := smGtSetoid (G := T') (c := c*p) hL' (by rwa [← PHM.mul29, aE36 hp])
  have hFinIdx4:idlEqP G finIdx = pairing T' T'/2 := by
    rw [hAevalIffEval.deg G h₂'.topBoxH.symm, sMonEqSub h₂' (xSmul hHT3 _) hHW_8, mul49]
    have:pairing T' T' = 2*pairing L T'-(p+1)*pairing G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have hdegAux:idlEqP G ξ+idlEqP G finIdx ≤ idlEqP G (APF.RMA.box ξ finIdx) := monEnd.addBd18 _ _ hξ.fin hAevalIffEval.fin
  have hip:cPair ξ finIdx ≤ 0 := by
    simpa only [hξ.fib, hAevalIffEval.fib, mat193 hc, h0, zero_div] using monEnd.matBd5 ξ finIdx (ptEmb p s)
  have sqrtLog_7 := powEqMat ξ finIdx
  rw [hξ.powEqRk, hAevalIffEval.powEqRk] at sqrtLog_7
  have hS:G.S^2 ≤ pairing T T/2+pairing T' T'/2 := by
    have h₃:G.S^2 ≤ completionE G L^2 := pow_le_pow_left₀ (valNN _) (completionBd hM G hL) 2
    rw [completionEqPow logMax_19, ← tendstoGtTop9, ← tendstoGtTop9] at h₃
    rw [matIdEq4 T' G, matIdEq4 L G, matIdEq4 T G] at hDLeG
    rw [matIdEq4 T' L, matIdEq4 T L] at eL
    nlinarith
  have hh:(APF.RMA.box ξ finIdx) = evalEqMap G := (univLab G).sId3 (hξ.fin.box hAevalIffEval.fin) (by
    change _ ≤ 2*idlEqP G (APF.RMA.box ξ finIdx)-_
    rw [powEqCard]
    linarith)
  have hCoeffEqBy_4:0 ≤ cPair ξ finIdx := by
    rw [hh, pow55] at hdegAux
    rw [hh, powEqCard] at sqrtLog_7
    linarith
  rw [← star7, ← hh, monEnd.antisymmBdEq2, hξ.fib, hAevalIffEval.fib]
  rwa [hξ.fib, hAevalIffEval.fib, mat193 hc, h0, zero_div]
end APF.ResGeo.CosDist
end
end

/- P.M42680 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsoRing
open RMA CAT0
variable {K:Type} [Field K] {M N:FMS.{0} K}
section Hom
variable {Γ:Type} [Group Γ] {a:Action Γ M} {b:Action Γ N} (i:ZApp a b)
/-- 推出Isometry i.lmIff -/
theorem iso5:Isometry i.lmIff := isoCone2 _ _
/-- 将dist值化为dist x y -/
theorem dist136 (x y:M.F):dist (i.lmIff x) (i.lmIff y) = dist x y := (iso5 i).dist_eq x y
/-- 将cPair值化为cPair x y -/
theorem mat146 (x y:M.F):cPair (i.lmIff x) (i.lmIff y) = cPair x y := mat20 _ _ x y
/-- 推出radius (i.lmIff x)=radius x -/
theorem coneEqEq2 (x:M.F):radius (i.lmIff x) = radius x := coneE4 _ _ x
/-- lmIff与box换序 -/
theorem coneEqEq (x y:M.F):i.lmIff (APF.RMA.box x y) = (APF.RMA.box (i.lmIff x) (i.lmIff y)) := coneE _ _ x y
/-- 证明lmIff与数乘相容 -/
theorem mvPId2 (t:ℝ≥0) (x:M.F):i.lmIff (t • x) = t • i.lmIff x := cone2 _ _ t x
/-- 推出(i.lmIff x).mom1=x.mom1 -/
theorem distEq2 (x:M.F):(i.lmIff x).mom1 = x.mom1 := coneE5 _ _ x
/-- 把i.lmIff化为truncate -/
theorem distDistEq (A:ℝ≥0) (x:M.F):i.lmIff (x.truncate A) = (i.lmIff x).truncate A := cone6 _ _ A x
/-- 用L2F.stepCan x y z刻画stepCan -/
theorem iffDist {x y z:M.F}:L2F.stepCan (i.lmIff x) (i.lmIff y) (i.lmIff z) ↔ L2F.stepCan x y z := cone4 _ _
/-- 将dist化为距离 -/
theorem dist56 (A:ℝ≥0) (x:M.F):dist (i.lmIff x) ((i.lmIff x).truncate A) = dist x (x.truncate A) := by
  rw [← distDistEq, dist136]
end Hom
variable {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {a:Action (evGL p) M} {b:Action (evGL p) N}
/-- 将mat54值化为mat54 z -/
theorem appMat (i:ZApp a b) (z:OnePoint (ZMod p) → M.F):mat54 (fun s => i.lmIff (z s)) = mat54 z := appOnePt _ _ z
/-- 把oneInfty3化为i.lmIff -/
theorem evalInfEq (i:ZApp a b) (X:PHM a):(X.topNull i).oneInfty3 = i.lmIff X.oneInfty3 :=
  appRange p _ _ _ i.hom (i.logAbs Unit)
/-- 改写得(X.topNull i).eval4=X.eval4 -/
theorem eval25 (i:ZApp a b) (X:PHM a):(X.topNull i).eval4 = X.eval4 := by
  rw [PHM.eval4, evalInfEq, coneEqEq2, PHM.eval4]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 推出(X.topNull i).V'=i.lmIff X.V' -/
theorem perfectRingEq (i:ZApp a b) (X:PHM a):(X.topNull i).V' = i.lmIff X.V' := (coneEqEq i _ _).symm
end APF.ResGeo.IsoRing
end
end

/- P.M19143 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
omit [DecidableEq ι] in
/-- 将WCP.finsuppWt展开为求和 -/
theorem sum100 (p:ℕ) (a:WCP.ProjH dep):WCP.finsuppWt p 1 a = ∑ β, (a β:ℝ)/(p:ℝ)^β.1.2 := by
  rw [WCP.finsuppWt, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]
end APF.PPM.WittGeo.ProbabilityMin
end
end
