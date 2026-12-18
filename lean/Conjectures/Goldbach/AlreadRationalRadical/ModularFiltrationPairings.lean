import Conjectures.Goldbach.AlreadRationalRadical.DigitFiltrationExtensions
import Conjectures.Goldbach.AlreadRationalRadical.GlobalScalingDefects
import Conjectures.Goldbach.AlreadRationalRadical.CoordinateMasks

/-! 比较模线性组合及其对应滤过，用半径乘积控制配对误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M60142 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
/-- 用配对展开距离平方 -/
private theorem dist100 {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {n n' a b:X} (h:(APF.RMA.box n n') = 0)
    (ha:RMA.BindD n n' a) (hb:RMA.BindD n n' b) :
    dist (APF.RMA.box a n) b^2 = dist a b^2+radius n^2+2*(cPair n a-cPair n b) := by
  rw [intIoi, intIoi, powEqMat, matE _ b, RMA.BindD.matBd h ha hb, matE b a, matE n, matE n]
  ring
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] {D:DigMod W} {η l:ℝ}
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (winInd η l) -/
private theorem const10 (η l:ℝ) (_:ℕ):IsBddWt p (winInd η l) := indicatorBase2 η l
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (1-winInd η l) -/
private theorem const9 (η l:ℝ) (_:ℕ):IsBddWt p (1-winInd η l) := (IsBddWt.const 1).midFldGt (indicatorBase2 (p := p) η l).1
/-- 由spanRange2推得saEqMat2 -/
private theorem saEqMat2 {j:ℕ} {L:MSS → ZMod (p^j)} (hL:LocU L) :
    (APF.RMA.box (offFil D η l j L) (windowFil D η l j L)) = entF W L ∧ cPair (offFil D η l j L) (windowFil D η l j L) = 0 := by
  have cases: ∀ μ, winInd η l μ = 0 ∨ winInd η l μ = 1 := fun μ => by by_cases h:μ ∈ window η l <;> simp [winInd, h]
  obtain ⟨add, -, prod⟩ := spanRange (D := D) (const9 η l) (const10 η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← spanRange2 (D := D) hL]
    refine congrArg (digitFil D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]
variable {n:ℕ} {E E':MSS → ZMod (p^(n+1))} (hE:LocU (pairV E E'))
/-- 由smZMod52构造smZMod55 -/
private def smZMod55 (E E':MSS → ZMod (p^(n+1))):MSS → ZMod (p^(n+1)) := smZMod52 E E' (1:ZMod p)
omit [W.IsDense] in
/-- 逐点证smZMod55的对称性 -/
private theorem smMod15 (E E':MSS → ZMod (p^(n+1))):smZMod55 E E' = smZMod55 E' E := by
  refine funext fun ω => (bijGtMod _).1 (funext fun i => ?_)
  refine (congrFun (zMod35 E E' _ i.2) ω).trans (.trans ?_ (congrFun (zMod35 E' E _ i.2) ω).symm)
  simp [oneMod, add_comm]
include hE
omit [W.IsDense] in
/-- 构造LocU所需见证 -/
private theorem smZMod92:LocU (pairV (smZMod55 E E') E') ∧ LocU (pairV (smZMod55 E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  exact ⟨smZMod50 _ hE, smMod15 E E' ▸ smZMod50 _ (indepIff.2 ⟨h₂, h₁, ind.symm⟩)⟩
/-- 比较spanUniv4第3个输入 -/
private theorem spanUniv6:spanUniv4 W _ ![E, E'] = spanUniv4 W _ ![smZMod55 E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  rw [smMod15]
  refine .trans ?_ ((smZMod51 E' E (1:ZMod p)).sg22 (coordGt2.2 (indepIff.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [spanUniv4, spanUniv4, span23, span23, boxMidEqL]
  rfl
/-- 逐点证使APF.RMA.box与0相等 -/
private theorem saMem10 {𝒦:Set W.M.F} (span19:SmFlat D ![E, E'] 𝒦): ∃ Y', (APF.RMA.box (windowFil D η l _ E') Y') = 0 ∧
    (∀ x, StabFix E x → RMA.BindD (windowFil D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, RMA.BindD (windowFil D η l _ E') Y' x) ∧
    RMA.BindD (windowFil D η l _ E') Y' (offFil D η l _ (smZMod55 E E')) := by
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indepIff.1 (smZMod92 hE).1
  have h₃₁ := (indepIff.1 (smZMod92 hE).2).2.2
  have prodGe1:CtrEqv (windowFil D η l (n+1)) := spanRange5 (const10 η l)
  have mulIdentityNatAbs_2:CtrEqv (offFil D η l (n+1)) := spanRange5 (const9 η l)
  have ker: ∀ ω ω', pairV E E' ω = pairV E E' ω' ↔ pairV (smZMod55 E E') E' ω = pairV (smZMod55 E E') E' ω' := fun ω ω' => by
    have := (smZMod51 E E' (1:ZMod p)).cardEqLinMap ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on: ∀ z ∈ 𝒦, IsPolar z ∧ B.sr3 z := fun z hz => ⟨span19.top2 z hz, ((span19.fix z hz).mono (Z' := pairV E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have divisorsImageInr:windowFil D η l _ E ∈ 𝒦 ∧ windowFil D η l _ E' ∈ 𝒦 := ⟨span19.spanRange_2 (const10 η l) 0, span19.spanRange_2 (const10 η l) 1⟩
  have max6:offFil D η l _ E ∈ 𝒦 ∧ offFil D η l _ E' ∈ 𝒦 := ⟨span19.spanRange_2 (const9 η l) 0, span19.spanRange_2 (const9 η l) 1⟩
  have mF:entF W E ∈ 𝒦 := (saEqMat2 (D := D) (η := η) (l := l) h₁).1 ▸ span19.flat.box _ max6.1 _ divisorsImageInr.1
  have mat8 := span19.flat.box _ mF _ max6.2
  have sum:(APF.RMA.box (windowFil D η l _ E') (APF.RMA.box (entF W E) (offFil D η l _ E'))) = B.top W := by
    rw [boxMidEqL, span19.flat.elimA mF max6.2 divisorsImageInr.2, (saEqMat2 h₂).1, hB.top, (entropyindep h₁₂).1]
  obtain ⟨topA, -, -, comapBdL⟩ := evalE5 (on _ divisorsImageInr.2) (on _ mat8) sum
  simp only [topA.sEqStep] at comapBdL
  refine ⟨_, topA, fun x hx => (comapBdL x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (comapBdL x (on x hx).2).2 ?_, (comapBdL _ (((mulIdentityNatAbs_2.eqv.evalEqU h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := matBd x (entF W E) (offFil D η l _ E')
    rw [matE x (offFil ..), matEqZero3 h₁₂.symm (mulIdentityNatAbs_2.isCentered _ h₂) (mulIdentityNatAbs_2.eqv.evalEqU h₂) hx] at this
    rw [hB.top, (matE19 h₁₂ hx).1, matE x (windowFil ..), matEqZero3 h₁₂.symm (prodGe1.isCentered _ h₂) (prodGe1.eqv.evalEqU h₂) hx]
    linarith
  · rw [← sum, span19.flat.add _ divisorsImageInr.2 _ mat8 _ hx]
  ·
    obtain ⟨set5, h'⟩ := exFlatIndicator D (coordGt2.2 (smZMod92 hE).1)
    have suppE: ∀ {Z:MSS → ZMod (p^(n+1))} {y:W.M.F}, Indep (smZMod55 E E') Z → StabFix Z y →
        cPair (offFil D η l _ (smZMod55 E E')) y = 0 := fun h => matEqZero3 h (mulIdentityNatAbs_2.isCentered _ h₃) (mulIdentityNatAbs_2.eqv.evalEqU h₃)
    have finsuppEqAdd:(APF.RMA.box (offFil D η l _ (smZMod55 E E')) (offFil D η l _ E')) = (APF.RMA.box (offFil D η l _ E) (offFil D η l _ E')) := by
      rw [offFil, smZMod55]
      exact smZMod3 _ hE (const9 η l)
    have e₁:cPair (offFil D η l _ (smZMod55 E E')) (B.top W) = radius (offFil D η l _ (smZMod55 E E'))^2 := by
      have hHC3:offFil D η l _ (smZMod55 E E') ∈ set5 := h'.spanRange_2 (const9 η l) 0
      have mY':windowFil D η l _ (smZMod55 E E') ∈ set5 := h'.spanRange_2 (const10 η l) 0
      have top:B.top W = entF W (pairV (smZMod55 E E') E') :=
        hB.top.trans (leBdEq (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (matE19 h₃₂ (mulIdentityNatAbs_2.eqv.evalEqU h₃)).1,
        ← (saEqMat2 (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ hHC3 _ mY' _ hHC3, matEqPow,
        (saEqMat2 h₃).2, add_zero]
    have e₂ := matBd (offFil D η l _ (smZMod55 E E')) (windowFil D η l _ E) (APF.RMA.box (offFil D η l _ (smZMod55 E E')) (offFil D η l _ E'))
    have e₃ := matBd (offFil D η l _ (smZMod55 E E')) (offFil D η l _ (smZMod55 E E')) (offFil D η l _ E')
    rw [matEqPow, suppE h₃₂ (mulIdentityNatAbs_2.eqv.evalEqU h₂)] at e₃
    rw [suppE h₃₁ (prodGe1.eqv.evalEqU h₁)] at e₂
    rw [e₁, suppE h₃₂ (prodGe1.eqv.evalEqU h₂), ← (saEqMat2 (D := D) (η := η) (l := l) h₁).1, boxMidEqL (offFil D η l _ E),
      span19.flat.elimA divisorsImageInr.1 max6.1 max6.2, ← finsuppEqAdd]
    linarith
/-- 用幂控制和 -/
private theorem saLeDist (c ϱ t:ℝ≥0) {x:W.M.F} (hx:StabFix E x) :
    (radius (c • windowFil D η l _ E)-radius x)^2+radius (c • offFil D η l _ (smZMod55 E E'))^2+radius (ϱ • windowFil D η l _ E')^2 ≤
      dist (APF.RMA.box (APF.RMA.box (c • offFil D η l _ (smZMod55 E E')) (APF.RMA.box (c • windowFil D η l _ E) (ϱ • windowFil D η l _ E'))) (t • spanUniv4 W _ ![E, E']))
        (APF.RMA.box x (t • spanUniv4 W _ ![E, E']))^2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := indepIff.1 (smZMod92 hE).1
  have h₃₁ := (indepIff.1 (smZMod92 hE).2).2.2
  have prodGe1:CtrEqv (windowFil D η l (n+1)) := spanRange5 (const10 η l)
  have mulIdentityNatAbs_2:CtrEqv (offFil D η l (n+1)) := spanRange5 (const9 η l)
  obtain ⟨𝒦, span19⟩ := exFlatIndicator D (coordGt2.2 hE)
  obtain ⟨Y', topA, cardMulNonneg, hTop44, hTop46⟩ := saMem10 (η := η) (l := l) hE span19
  have topA := valEqZero12 topA ϱ
  have toKA := (hTop46.smul c).stepH ϱ
  have pYA := ((cardMulNonneg _ (prodGe1.eqv.evalEqU h₁)).smul c).stepH ϱ
  have hSg6 := ((hTop44 _ span19.sg22).smul t).stepH ϱ
  have pxA := (cardMulNonneg x hx).stepH ϱ
  have primrecGtEncode := toKA.box topA pYA
  have suppE: ∀ {Z:MSS → ZMod (p^(n+1))} {y:W.M.F}, Indep Z E' → StabFix Z y → cPair (ϱ • windowFil D η l _ E') y = 0 :=
    fun h hy => by rw [mat4, matEqZero3 h.symm (prodGe1.isCentered _ h₂) (prodGe1.eqv.evalEqU h₂) hy, mul_zero]
  have subalgebraMatrixGt := (smMatCl _).1.smul c _ (mulIdentityNatAbs_2.eqv.evalEqU h₃)
  have submoduleZMod_11 := (smMatCl _).1.smul c _ (prodGe1.eqv.evalEqU h₁)
  rw [← RMA.BindD.elimA topA toKA pYA, boxMidEqL _ (t • _), ← RMA.BindD.elimA topA hSg6 primrecGtEncode, boxMidEqL (t • _),
    dist100 topA (primrecGtEncode.box topA hSg6) (pxA.box topA hSg6), primrecGtEncode.matE15 topA hSg6, pxA.matE15 topA hSg6,
    toKA.matE15 topA pYA, suppE h₃₂ subalgebraMatrixGt, suppE h₁₂ submoduleZMod_11, suppE h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    (add_le_add_iff_right)]
  obtain ⟨set5, h'⟩ := exFlatIndicator D (coordGt2.2 (smZMod92 hE).2)
  have max6:c • offFil D η l _ (smZMod55 E E') ∈ set5 := h'.flat.smul c _ (h'.spanRange_2 (const9 η l) 0)
  have divisorsImageInr:c • windowFil D η l _ E ∈ set5 := h'.flat.smul c _ (h'.spanRange_2 (const10 η l) 1)
  have mQ:t • truncSum W _ (smZMod55 E E') ∈ set5 := h'.flat.smul t _ (h'.xiA 0)
  have end4:t • truncSum W _ E ∈ set5 := h'.flat.smul t _ (h'.xiA 1)
  have mvPolynomialEval_2 := (smMatCl _).1.smul t _ (matMat2 (W := W) h₃).2
  have mvPolynomialPowerSeries := (smMatCl _).1.smul t _ (matMat2 (W := W) h₁).2
  have split:t • spanUniv4 W _ ![E, E'] = (APF.RMA.box (t • truncSum W _ (smZMod55 E E')) (t • truncSum W _ E)) := by
    rw [spanUniv6 hE, spanUniv4, span23, boxE]
    rfl
  have hFlatE := h'.flat.box _ max6 _ mQ
  rw [split, h'.flat.elimBoxEq2 max6 divisorsImageInr mQ end4, boxMidEqL x, ← (dist3 h₃₁ (h'.top2 _ mQ) mvPolynomialEval_2 mvPolynomialPowerSeries hx).2,
    (dist2 h₃₁ (h'.top2 _ hFlatE) (h'.top2 _ mQ) (h'.top2 _ (h'.flat.box _ hFlatE _ mQ)) ((smMatCl _).1.box _ subalgebraMatrixGt _ mvPolynomialEval_2) mvPolynomialEval_2
      ((smMatCl _).1.box _ submoduleZMod_11 _ mvPolynomialPowerSeries) ((smMatCl _).1.box _ mvPolynomialPowerSeries _ hx)).1, boxMidEqL (c • offFil ..), dist_comm,
    dist4, add_comm, add_le_add_iff_left, boxMidEqL, ← dist4 (t • truncSum W _ E) x,
    ← dist4 (t • truncSum W _ E) (c • windowFil ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
variable (h:WinOK p η l) {G:PPF W (n+1)} (hG:IsGoodRule D η l (n+1) G) {c ϱ:ℝ≥0} (hLamBd3:c ≤ ϱ)
include h hG hLamBd3
/-- 用smZMod3推出IsAsymptotic -/
private theorem spanGtSA:IsAsymptotic (spanUniv4 W _ ![E, E']) (APF.RMA.box (c • entF W (fun ω => E ω+E' ω)) (ϱ • G E'))
    (APF.RMA.box (c • offFil D η l _ (smZMod55 E E')) (APF.RMA.box (c • windowFil D η l _ E) (ϱ • windowFil D η l _ E'))) := by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 (smZMod92 hE).1).1
  have line:oneMod (p := p) E E' (1:ZMod p) = fun ω => E ω+E' ω := by
    have:Fact (1 < p) := ⟨(Fact.out:p.Prime).one_lt⟩
    simp [oneMod, ZMod.val_one]
  have hL:LocU fun ω => E ω+E' ω := line ▸ (indepIff.1 (zInfty (p := p) hE (1:ZMod p)).1).1
  have one: ∀ _:ℕ, IsBddWt p 1 := fun _ => IsBddWt.const 1
  have iooCarrier: ∀ L, LocU L → digitFil D (n+1) (c • fun _ => 1) L = c • entF W L := fun L hL => by
    rw [(spanRange one one c hL).2.1, spanRange2 hL]
  have mvP12:digitFil D (n+1) (ϱ • fun _ => winInd η l) E' = ϱ • windowFil D η l _ E' :=
    (spanRange (const10 η l) (const10 η l) ϱ h₂).2.1
  have smul: ∀ (a:ℝ≥0) {γ}, IsBddWt p γ → ∀ i, IsBddWt p ((a • fun _:ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp:3 ≤ p := le_trans (by norm_num) h.seven_le
  have chartA := fun x y => transcendentalEqAdj (D := D) (1:ZMod p) hE hp (smul c (one 0)) (smul ϱ (const10 η l 0))
    (x := x) (y := y)
  specialize chartA (c • entF W fun ω => E ω+E' ω) (ϱ • G E')
  rw [line, show oneMod2 (p := p) E E' (1:ZMod p) = E' from rfl, iooCarrier _ hL, mvP12, ← smZMod55, iooCarrier _ h₃] at chartA
  have opTgt := chartA ((smMatCl _).1.smul c _ (smMat3 hL.1)) ((smMatCl _).1.smul ϱ _ (hG.ctrEqv.eqv.evalEqU h₂))
    (IsAsymptotic.reflA _ _) ((hG.isAsymptoticFil E' h₂).smul ϱ)
  obtain ⟨𝒦, span19⟩ := exFlatIndicator D (coordGt2.2 (smZMod92 hE).1)
  have divisorsImageInr:windowFil D η l _ (smZMod55 E E') ∈ 𝒦 ∧ windowFil D η l _ E' ∈ 𝒦 := span19.oneModMem (const10 η l)
  have max6:offFil D η l _ (smZMod55 E E') ∈ 𝒦 := (span19.oneModMem (const9 η l)).1
  have finsuppEqAdd:(APF.RMA.box (windowFil D η l _ (smZMod55 E E')) (windowFil D η l _ E')) = (APF.RMA.box (windowFil D η l _ E) (windowFil D η l _ E')) := by
    rw [windowFil, smZMod55]
    exact smZMod3 _ hE (const10 η l)
  have flat:(APF.RMA.box (c • windowFil D η l _ E) (ϱ • windowFil D η l _ E')) = (APF.RMA.box (c • windowFil D η l _ (smZMod55 E E')) (ϱ • windowFil D η l _ E')) := by
    rw [← add_tsub_cancel_of_le hLamBd3, ← add28, ← add28, ← boxE, ← boxE, finsuppEqAdd]
  rw [flat, ← span19.flat.elimA (span19.flat.smul c _ max6) (span19.flat.smul c _ divisorsImageInr.1) (span19.flat.smul ϱ _ divisorsImageInr.2), ← boxE,
    (saEqMat2 h₃).1]
  exact opTgt
/-- 用积控制cPair -/
theorem IsGoodRule.matLeMul3 {x:W.M.F} (hx:StabFix E x) :
    cPair (APF.RMA.box (c • entF W (fun ω => E ω+E' ω)) (ϱ • G E')) x ≤ radius (c • G E)*radius x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 (smZMod92 hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.mvPDvdEval h₁ fun a => Equiv.addRight a
  have signE := ge_of_tendsto' ((tendstoGeDist2 _ _ _).pow 2) fun t => saLeDist (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (spanGtSA hE h hG hLamBd3).dist28] at signE
  replace signE := signE.trans (pow_le_pow_left₀ (distMesNonneg _ _ _) (distLeDist _ _ _) 2)
  have prodGe1: ∀ L, LocU L → radius (windowFil D η l _ L) = radius (G E) := fun L hL => by
    rw [← (hG.isAsymptoticFil L hL).castGtNeSec.2.1, ← sq_eq_sq₀ (valNN _) (valNN _), hG.powEqRk h hL, hG.powEqRk h h₁]
  have hLamEqSm:radius (entF W fun ω => E ω+E' ω)^2 = radius (offFil D η l _ (smZMod55 E E'))^2+radius (G E)^2 := by
    have := powEqMat (offFil D η l _ (smZMod55 E E')) (windowFil D η l _ (smZMod55 E E'))
    rw [(saEqMat2 h₃).1, (saEqMat2 h₃).2, prodGe1 _ h₃, radiusentropy h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (radiusentropy hL.1).trans (hL.H.trans this)
  have suppE:cPair (entF W fun ω => E ω+E' ω) (G E') = 0 :=
    matEqZero3 ind (matH hL.1) (smMat3 hL.1) (hG.ctrEqv.eqv.evalEqU h₂)
  rw [intIoi, powEqMat, mat9, suppE] at signE
  simp only [val3, mul_pow, hLamEqSm, prodGe1 _ h₁, prodGe1 _ h₂, (hG.isAsymptoticFil E' h₂).castGtNeSec.2.1] at signE ⊢
  nlinarith
end APF.ResGeo
end
end

/- P.M72847 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {D:DigMod W} {η l:ℝ}
/-- 分类验证winInd -/
theorem indicatorBaseE2 (η l μ:ℝ):winInd η l μ = 0 ∨ winInd η l μ = 1 := by
  by_cases h:μ ∈ window η l <;> simp [winInd, h]
omit [Fact (Nat.Prime p)] in
/-- 推出IsBddWt p (1-winInd η l) -/
theorem indicatorBase6 (η l:ℝ):IsBddWt p (1-winInd η l) := (IsBddWt.const 1).midFldGt (indicatorBase2 (p := p) η l).1
omit [Fact p.Prime] in
/-- 分类传递IsBddWt条件 -/
theorem IsBddWt.computableGt2 {γ:ℝ → ℝ≥0} [Fact p.Prime] (h:IsBddWt p γ) (c:Prop) [Decidable c] :
    IsBddWt p (if c then γ else 0) := by
  split_ifs
  exacts [h, IsBddWt.const 0]
/-- 按条件分段定义indicatorLow -/
private def indicatorLow (η l:ℝ) (j i:ℕ):ℝ → ℝ≥0 := if i < j then winInd η l else 0
/-- 用和定义indicatorLow2 -/
private def indicatorLow2 (η l:ℝ) (j:ℕ) (γ:ℝ → ℝ≥0):ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ*(1-winInd η l) else 0)+fun i => if i = j then γ*winInd η l else 0
/-- 验证素幂滤过的IsBddWt -/
private theorem low2 (j i:ℕ):IsBddWt p (indicatorLow η l j i) := (indicatorBase2 η l).computableGt2 _
/-- 素幂滤过中传递IsBddWt条件 -/
private theorem indicatorComputableGt {γ} (hγ:IsBddWt p γ) (j i:ℕ):IsBddWt p (indicatorLow2 η l j γ i) :=
  ((hγ.mul (indicatorBase6 η l)).computableGt2 _).add ((hγ.mul (indicatorBase2 η l)).computableGt2 _)
/-- 逐点，将liftWt化为和 -/
private theorem add1092 (j:ℕ) (ϱ:ℝ≥0) (γ:ℝ → ℝ≥0) :
    liftWt η l j ϱ γ = indicatorLow2 η l j γ+ϱ • indicatorLow η l j := by
  funext i
  simp only [liftWt, indicatorLow2, indicatorLow, Pi.add_apply, Pi.smul_apply, smul_ite, smul_zero]
  abel
/-- 逐点，将liftWt化为数乘 -/
private theorem addLtGeEq (j:ℕ) (ϱ:ℝ≥0):liftWt η l j ϱ 0 = ϱ • indicatorLow η l j := by
  funext i
  simp [add1092, indicatorLow2]
/-- 分类证积为零 -/
private theorem mulEqZero73 (j:ℕ) (γ:ℝ → ℝ≥0) (i:ℕ) (μ:ℝ):indicatorLow η l j i μ*indicatorLow2 η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [indicatorLow, indicatorLow2, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases indicatorBaseE2 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [indicatorLow, h.not_gt]
/-- 逐点证核对和与函数相等 -/
private theorem add1015 (j:ℕ):(indicatorLow η l j+fun i => 1-indicatorLow η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [indicatorLow]
  split_ifs
  · rcases indicatorBaseE2 η l μ with e | e <;> simp [e]
  · exact zero_le_one
variable [W.IsDense]
omit [GsGeo.IsDense W] in
/-- 把digitFil化为D.wtFilt -/
theorem indicatorE2 {n k:ℕ} (hk:k < n) {L:MSS → ZMod (p^n)} (hL:LocU L) (γ:ℝ → ℝ≥0) :
    digitFil D n (fun i => if i = k then γ else 0) L = D.wtFilt γ (digitAt p k ∘ L) := by
  have := (smulBoxGe (D.wtFilt γ (digitAt p k ∘ L)) 0).span9
    (u := fun i => D.wtFilt (if i = k then γ else 0) (digitAt p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.aevalIff (hL.comp (zZMod (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this
variable {j:ℕ} {E₁ E₂:MSS → ZMod (p^(j+1))} (hE:LocU (pairV E₁ E₂))
/-- 由digitFil构造smZMod112 -/
private def smZMod112 (D:DigMod W) (η l:ℝ) (γ:ℝ → ℝ≥0) (E₁ E₂:MSS → ZMod (p^(j+1))) (v:OnePoint (ZMod p)) :
    W.M.F := digitFil D _ (indicatorLow2 η l j γ) (smZMod52 E₁ E₂ v)
include hE
/-- 把smZMod112化为APF.RMA.box -/
private theorem smEqIndicator {γ} (hγ:IsBddWt p γ) (v):smZMod112 D η l γ E₁ E₂ v =
    (APF.RMA.box (D.wtFilt (γ*(1-winInd η l)) (oneMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v)) (D.wtFilt (γ*winInd η l) (oneMod (digitAt p j ∘ E₁) (digitAt p j ∘ E₂) v))) := by
  have valE2 := (indepIff.1 (smZMod50 v hE)).1
  rw [smZMod112, indicatorLow2, (spanRange (fun _ => (hγ.mul (indicatorBase6 η l)).computableGt2 _)
    (fun _ => (hγ.mul (indicatorBase2 η l)).computableGt2 _) 0 valE2).1, indicatorE2 j.succ_pos valE2,
    indicatorE2 j.lt_succ_self valE2, zMod35 _ _ _ j.succ_pos, zMod35 _ _ _ j.lt_succ_self]
/-- 把oneMod13化为APF.RMA.box -/
private theorem smMod31 (v):oneMod13 D η l j E₁ E₂ =
    (APF.RMA.box (digitFil D _ (indicatorLow η l j) (smZMod52 E₁ E₂ v)) (digitFil D _ (indicatorLow η l j) (oneMod2 E₁ E₂ v))) := by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  rw [smZMod3 v hE (low2 j), oneMod13, windowFil, spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) h₁,
    spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) h₂]
  rfl
/-- 选取V满足L2F.IsOpp -/
private theorem matCondEqZero {γ} (hγ:IsBddWt p γ): ∃ V', L2F.IsOpp (oneMod13 D η l j E₁ E₂) V' ∧
    (IsPolar (oneMod13 D η l j E₁ E₂) ∧ SmSz2 (oneMod13 D η l j E₁ E₂)) ∧ (IsPolar V' ∧ SmSz2 V') ∧
    ∀ v, L2F.stepCan (oneMod13 D η l j E₁ E₂) V' (smZMod112 D η l γ E₁ E₂ v) ∧
      cPair (oneMod13 D η l j E₁ E₂) (smZMod112 D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have low := low2 (p := p) (η := η) (l := l) j
  have compl: ∀ i, IsBddWt p (1-indicatorLow η l j i) := fun i => (IsBddWt.const 1).midFldGt (low i).1
  choose 𝒦 span19 using fun v => exFlatIndicator D (coordGt2.2 (smZMod50 v hE))
  have on: ∀ v, ∀ z ∈ 𝒦 v, IsPolar z ∧ B.sr3 z := fun v z hz => ⟨(span19 v).top2 z hz, (((span19 v).fix z hz).mono
    (Z' := pairV E₁ E₂) fun ω ω' e => ((smZMod51 E₁ E₂ v).cardEqLinMap ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have finsuppEqAdd: ∀ {δ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (δ i)) → ∀ v, (APF.RMA.box (digitFil D _ δ E₁) (digitFil D _ δ E₂)) ∈ 𝒦 v :=
    fun hδ v => by
      rw [← smZMod3 v hE hδ]
      exact (span19 v).flat.box _ ((span19 v).oneModMem hδ).1 _ ((span19 v).oneModMem hδ).2
  have eVA:oneMod13 D η l j E₁ E₂ = _ := (smMod31 hE OnePoint.infty).trans (smZMod3 _ hE low)
  have rangeIff_2: ∀ v, oneMod13 D η l j E₁ E₂ ∈ 𝒦 v := fun v => eVA ▸ finsuppEqAdd low v
  have sum:(APF.RMA.box (oneMod13 D η l j E₁ E₂) (APF.RMA.box (digitFil D _ (fun i => 1-indicatorLow η l j i) E₁) (digitFil D _ (fun i => 1-indicatorLow η l j i) E₂))) = B.top W := by
    obtain ⟨starIdentityIsClosed_2, h₀⟩ := exFlatIndicator D (coordGt2.2 hE)
    rw [eVA, h₀.flat.elimBoxEq2 (h₀.oneModMem low).1 (h₀.oneModMem low).2 (h₀.oneModMem compl).1
      (h₀.oneModMem compl).2,
      hB.top, (entropyindep h₁₂).1, ← spanRange2 (D := D) h₁, ← spanRange2 (D := D) h₂, ← add1015 (η := η) (l := l),
      (spanRange low compl 0 h₁).1, (spanRange low compl 0 h₂).1]
  obtain ⟨topA, top2, hcovA, comapBdL⟩ := evalE5 (on _ _ (rangeIff_2 OnePoint.infty)) (on _ _ (finsuppEqAdd compl OnePoint.infty)) sum
  refine ⟨_, topA, (on _ _ (rangeIff_2 OnePoint.infty)).imp_right InrD.sr3.monoLeft, ⟨top2, hcovA.monoLeft⟩, fun v => ⟨?_, ?_⟩⟩
  · have idealMvPolynomial:smZMod112 D η l γ E₁ E₂ v ∈ 𝒦 v := (span19 v).spanRange_2 (indicatorComputableGt hγ j) 0
    rw [comapBdL _ (on v _ idealMvPolynomial).2, ← sum, (span19 v).flat.add _ (rangeIff_2 v) _ (finsuppEqAdd compl v) _ idealMvPolynomial]
  · obtain ⟨u₁, lamSm, u₁₂⟩ := indepIff.1 (smZMod50 v hE)
    have zero: ∀ i μ, (indicatorLow η l j i μ*indicatorLow2 η l j γ i μ:ℝ) = 0 := fun i μ => by
      exact_mod_cast mulEqZero73 j γ i μ
    rw [smMod31 hE v, matE, smZMod112, (span19 v).flat.add _ ((span19 v).oneModMem low).1 _ ((span19 v).oneModMem low).2 _
      ((span19 v).oneModMem (indicatorComputableGt hγ j)).1, matE]
    refine (congrArg₂ (· + ·) (spanRange low (indicatorComputableGt hγ j) 0 u₁).2.2 (matEqZero3 u₁₂
      ((spanRange5 (indicatorComputableGt hγ j)).isCentered _ u₁) ((spanRange5 (indicatorComputableGt hγ j)).eqv.evalEqU u₁)
      ((spanRange5 low).eqv.evalEqU lamSm))).trans ?_
    simp [zero]
/-- 环化简，把幂化为积 -/
private theorem powEqMul82 (h:WinOK p η l):radius (oneMod13 D η l j E₁ E₂)^2 = 2*(j*winMass η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have low := low2 (p := p) (η := η) (l := l) j
  have sq: ∀ L, LocU L → radius (digitFil D (j+1) (indicatorLow η l j) L)^2 = j*winMass η := fun L hL => by
    simpa [liftFil, addLtGeEq, matEqPow] using
      matEqMes (D := D) h (ϱ := 1) (real38 := 1) (γ := 0) (γ' := 0) (IsBddWt.const 0) (IsBddWt.const 0) hL
  rw [smMod31 hE OnePoint.infty, smZMod3 _ hE low, powEqMat, sq _ h₁, sq _ h₂,
    matEqZero3 h₁₂ ((spanRange5 low).isCentered _ h₁) ((spanRange5 low).eqv.evalEqU h₁) ((spanRange5 low).eqv.evalEqU h₂)]
  ring
/-- 验证幂满足fibZMod -/
private theorem smZEqMat {γ} (hγ:IsBddWt p γ) (C:Finset (OnePoint (ZMod p))) (s) :
    fibZMod p C (smZMod112 D η l γ E₁ E₂) s = indicatorMod D η l j γ C E₁ E₂ s ∧ IsPolar (indicatorMod D η l j γ C E₁ E₂ s) ∧
      radius (indicatorMod D η l j γ C E₁ E₂ s)^2 = ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (indicatorBase2 η l)
  have hC := hγ.mul (indicatorBase6 η l)
  have first := zMod31 hE j.succ_pos
  have last := zMod31 hE j.lt_succ_self
  rw [memInvFunEq (fun v _ => smEqIndicator hE hγ v), indicatorMod]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum:γ*(1-winInd η l)+γ*winInd η l = γ := funext fun μ => by
      rcases indicatorBaseE2 η l μ with e | e <;> simp [e]
    rw [← indicatorE5 D first hC C s hA fun μ => by rcases indicatorBaseE2 η l μ with e | e <;> simp [e],
      memInvFunEq fun v _ => (D.add hC hA (indepIff.1 (zInfty first v).1).1).symm, sum]
    exact ⟨rfl, matGtIndicator D first hγ C s, indicatorEqInt D first hγ C s⟩
  · have ind:Indep (pairV (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂)) (pairV (digitAt p j ∘ E₁) (digitAt p j ∘ E₂)) :=
      indepGt3 (zModGt (coordGt2.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have top2 := matGtIndicator D first hC C s
    have fix := smGtIndicator2 D first hC C s
    have fix' := smGtIndicator2 D last hA C s
    obtain ⟨LatticeSubmoduleCondition, int, -⟩ := (powEqInt2 C).choose_spec
    refine ⟨D.indicatorIdL first ind hC C _ (fun v _ => smIndicator D last hA v) s,
      (polyIffMat ind top2 fix fix').2 (matGtIndicator D last hA C s), ?_⟩
    rw [powEqMat, matEqZero3 ind top2 fix fix', indicatorEqInt D first hC, indicatorEqInt D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.isFinEqReal.1 D.isFinEqReal.2.1) (int _ hA _ D.isFinEqReal.1 D.isFinEqReal.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases indicatorBaseE2 η l μ with e | e <;> simp [e, LatticeSubmoduleCondition]
/-- 验证和满足radius -/
theorem spanGeMat3 (h:WinOK p η l) {ϱ:ℝ≥0} {γ} (hγ:IsBddWt p γ) {q y:PPF W (j+1)} (hq:Eqv q)
    (hy:Eqv y) (instValSubrMax: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (q L) (liftFil D η l j ϱ γ L))
    (ny: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (y L) (liftFil D η l j ϱ 0 L)) (C:Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s)^2 ≤
      2*(C.card*ϱ)^2*(j*winMass η) + ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂logMes p ∧
    (2*(C.card*ϱ)^2*(j*winMass η) + ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂logMes p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s)^2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv4 W (j+1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (APF.RMA.box (((C.card:ℝ≥0)*ϱ) • oneMod13 D η l j E₁ E₂) (indicatorMod D η l j γ C E₁ E₂ s)) ∧
      ∀ t:ℝ≥0, IsPolar (APF.RMA.box (fibZMod p C (lab q y E₁ E₂) s) (t • spanUniv4 W (j+1) ![E₁, E₂]))) := by
  have hp:3 ≤ p := le_trans (by norm_num) h.seven_le
  have low := low2 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit (coordGt2.2 hE).1
  obtain ⟨B, hB, -⟩ := (coordGt2.2 hE).rangeE ind.symm
  obtain ⟨hyA2, topA, hMat5, hTopKeep, -, keep⟩ := exSpanMat (W := W) (coordGt2.2 hE) hB
  obtain ⟨V', hDistLeMulOfLe, nV, hMat8, single26⟩ := matCondEqZero (D := D) (η := η) (l := l) hE hγ
  obtain ⟨evalEqMap, top2, hTop57⟩ := smZEqMat (D := D) (η := η) (l := l) hE hγ C s
  have opTgt: ∀ v ∈ C, IsAsymptotic (spanUniv4 W (j+1) ![E₁, E₂]) (lab q y E₁ E₂ v)
      (APF.RMA.box (smZMod112 D η l γ E₁ E₂ v) (ϱ • oneMod13 D η l j E₁ E₂)) := fun v _ => by
    obtain ⟨u₁, lamSm, -⟩ := indepIff.1 (zInfty hE v).1
    obtain ⟨w₁, w₂, -⟩ := indepIff.1 (smZMod50 v hE)
    obtain ⟨𝒦, span19⟩ := exFlatIndicator D (coordGt2.2 (smZMod50 v hE))
    have := transcendentalEqAdj v hE hp (exactsConst hγ) (exactsConst (γ := 0) (IsBddWt.const 0)) (hq.evalEqU u₁) (hy.evalEqU lamSm)
      (instValSubrMax _ u₁) (ny _ lamSm)
    rw [add1092, addLtGeEq,
      (spanRange (γ' := ϱ • indicatorLow η l j) (indicatorComputableGt hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (spanRange low low ϱ w₁).2.1, (spanRange low low ϱ w₂).2.1] at this
    rwa [smMod31 hE v, boxE, ← span19.flat.elimA (x := smZMod112 D η l γ E₁ E₂ v) (span19.oneModMem (indicatorComputableGt hγ j)).1
      (span19.flat.smul ϱ _ (span19.oneModMem low).1) (span19.flat.smul ϱ _ (span19.oneModMem low).2)]
  have cone := (coneSmul W.mass topA).cone
  have comapBd: ∀ v ∈ C, L2F.stepCan (spanUniv4 W (j+1) ![E₁, E₂]) hyA2 (APF.RMA.box (smZMod112 D η l γ E₁ E₂ v) (ϱ • oneMod13 D η l j E₁ E₂)) := by
    intro v _
    have pr: ∀ i, DetBy (pairV (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) fun ω α => digitAt p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line: ∀ {δ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (δ i)) → ∀ v, digitFil D _ δ (smZMod52 E₁ E₂ v) ∈
        {x | L2F.stepCan (spanUniv4 W (j+1) ![E₁, E₂]) hyA2 x} := fun hδ v => cone.spanA fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [zMod35 _ _ _ hi]
      exact keep i hi _ ((smIndicator D (zMod31 hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (indicatorComputableGt hγ j) v) _ (cone.smul _ _ ?_)
    rw [smMod31 hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.spanA fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).evalEqU ((indepIff.1 hE).1.comp (zZMod (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq:fibZMod p C (fun v => (APF.RMA.box (smZMod112 D η l γ E₁ E₂ v) (ϱ • oneMod13 D η l j E₁ E₂))) s =
      (APF.RMA.box (indicatorMod D η l j γ C E₁ E₂ s) (((C.card:ℝ≥0)*ϱ) • oneMod13 D η l j E₁ E₂)) := by
    rw [card13 hDistLeMulOfLe fun v _ => (single26 v).1, evalEqMap]
  have sq:radius (APF.RMA.box (indicatorMod D η l j γ C E₁ E₂ s) (((C.card:ℝ≥0)*ϱ) • oneMod13 D η l j E₁ E₂))^2 =
      2*(C.card*ϱ)^2*(j*winMass η) + ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂logMes p := by
    have suppE:cPair (indicatorMod D η l j γ C E₁ E₂ s) (oneMod13 D η l j E₁ E₂) = 0 := by
      rw [← evalEqMap, matE, mat174 hDistLeMulOfLe fun v _ => (single26 v).1]
      exact Finset.sum_eq_zero fun v _ => (single26 v).2
    rw [powEqMat, matE2, suppE, hTop57, val3, mul_pow, powEqMul82 hE h, D.mes2 hp]
    push_cast
    ring
  obtain ⟨le, valuationIff_2⟩ := cardA25 topA C comapBd opTgt s
  have hTop54 := cardCard topA comapBd s
  rw [eq] at le valuationIff_2 hTop54
  rw [← sq, boxMidEqL (_ • _)]
  refine ⟨pow_le_pow_left₀ (valNN _) le 2, fun ge h3 hs => ?_⟩
  have hDistEqBy_20 := valuationIff_2 ((sq_le_sq₀ (valNN _) (valNN _)).1 ge) h3 hs
  refine ⟨hDistEqBy_20, hDistEqBy_20.top2 topA hTop54 (mat5 hDistLeMulOfLe nV hMat8 top2 (evalEqMap ▸ cardCard hDistLeMulOfLe (fun v _ => (single26 v).1) s) _).1
    fun u hu => ?_⟩
  exact (mat97 topA (hMat5.imp_right InrD.sr3.monoLeft) (hTopKeep.imp_right InrD.sr3.monoLeft) hu).imp_right And.left
end APF.ResGeo
end
end

/- P.M82390 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p}
variable [W.IsDense] {D:DigMod W} {η l:ℝ} {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 构造spanUniv4所需见证 -/
theorem spanUniv {n:ℕ} {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω)
    (g:Matrix σ σ (ZMod (p^n))) (hg:IsUnit g):spanUniv4 W n (fun α => degNeEval (g α) E) = spanUniv4 W n E ∧
      spanUniv4 W n E = boxSum (Finset.range n) fun i => entF W fun ω α => lowDigits p i (E α ω) :=
  ⟨(mapMulGt E hg).sg22 hE, spanEqSpan hE⟩
/-- 选取hyA2满足L2F.stepCan -/
theorem exSpanMat2 {n:ℕ} {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) {B:InrD}
    (hB:B.Is fun ω α => E α ω): ∃ hyA2, L2F.IsOpp (spanUniv4 W n E) hyA2 ∧ (IsPolar (spanUniv4 W n E) ∧ B.sr3 (spanUniv4 W n E)) ∧
      (IsPolar hyA2 ∧ B.sr3 hyA2) ∧ (∀ y, B.saMvP W y → L2F.stepCan (spanUniv4 W n E) hyA2 y) ∧
      ∀ i < n, ∀ y, StabFix (fun ω α => digitAt p i (E α ω)) y → L2F.stepCan (spanUniv4 W n E) hyA2 y :=
  exSpanMat hE hB
/-- 化简传递IsAsymptotic条件 -/
theorem chartA {n:ℕ} {E:σ → MSS → ZMod (p^(n+1))} (hE:LocU fun ω α => E α ω)
    (g:Matrix σ σ (ZMod (p^(n+1)))) (hg:IsUnit g) (γ:σ → ℕ → ℝ → ℝ≥0) (hγ: ∀ α i, IsBddWt p (γ α i))
    (x:σ → W.M.F) (hx: ∀ α, StabFix (degNeEval (g α) E) (x α))
    (h: ∀ α, IsAsymptotic (truncSum W (n+1) (degNeEval (g α) E)) (x α) (digitFil D (n+1) (γ α) (degNeEval (g α) E))) (hp:3 ≤ p) :
    IsAsymptotic (spanUniv4 W (n+1) E) (boxSum Finset.univ x) (boxSum Finset.univ fun α =>
      boxSum (Finset.range (n+1)) fun i => D.wtFilt (γ α i) (smZMod14 i (g α) E)) := by
  have e: ∀ α, (boxSum (Finset.range (n+1)) fun i => D.wtFilt (γ α i) (smZMod14 i (g α) E)) =
      digitFil D (n+1) (γ α) (smZMod33 (g α) E) :=
    fun α => spanE fun i hi => by rw [zEqMod _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using spanUnivGtAdd hE hg hγ hx h hp
/-- 改写证IsAsymptotic的等价判据 -/
theorem spanUnivIff {n:ℕ} {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω) {τ:Type} [Fintype τ] (i:τ ↪ σ)
    {x y:W.M.F} (hx:StabFix (fun ω β => E (i β) ω) x) (hy:StabFix (fun ω β => E (i β) ω) y) :
    IsAsymptotic (spanUniv4 W n E) x y ↔ IsAsymptotic (spanUniv4 W n (E ∘ i)) x y := by
  rw [IsAsymptotic, IsAsymptotic, spanUniv3 hE i hx hy]
/-- 验证和满足radius -/
theorem spanGeMat2 (h:WinOK p η l) {j:ℕ} {ϱ:ℝ≥0} {γ} (hγ:IsBddWt p γ) {q y:PPF W (j+1)} (hq:Eqv q)
    (hy:Eqv y) (instValSubrMax: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (q L) (liftFil D η l j ϱ γ L))
    (ny: ∀ L, LocU L → IsAsymptotic (truncSum W (j+1) L) (y L) (liftFil D η l j ϱ 0 L)) {E₁ E₂:MSS → ZMod (p^(j+1))}
    (hE:LocU (pairV E₁ E₂)) (C:Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s)^2 ≤
      2*(C.card*ϱ)^2*(j*winMass η) + ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂logMes p ∧
    (2*(C.card*ϱ)^2*(j*winMass η) + ∫ μ, (powEqInt2 C).choose μ (γ μ) ∂logMes p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s)^2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv4 W (j+1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (APF.RMA.box (((C.card:ℝ≥0)*ϱ) • oneMod13 D η l j E₁ E₂) (indicatorMod D η l j γ C E₁ E₂ s)) ∧
      ∀ t:ℝ≥0, IsPolar (APF.RMA.box (fibZMod p C (lab q y E₁ E₂) s) (t • spanUniv4 W (j+1) ![E₁, E₂]))) :=
  spanGeMat3 hE h hγ hq hy instValSubrMax ny C s
/-- 将shiftProj值化为c•G E -/
theorem IsGoodRule.indModGt (h:WinOK p η l) {j:ℕ} {G:PPF W j} (hG:IsGoodRule D η l j G) {c ϱ:ℝ≥0} (hLamBd3:c ≤ ϱ)
    {E:MSS → ZMod (p^j)} (hE:LocU E):shiftProj W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := isRatLeSqrt (ZMod (p^j)) hE.1
  have hEImpl:LocU (pairV E E') := indepIff.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, hIndepEqInd⟩ := ind.symm.mvPDvdEval hE fun a => Equiv.addRight a
  change LocU fun ω => E ω+E' ω at hL
  change Indep (fun ω => E ω+E' ω) E' at hIndepEqInd
  have eqv:Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.ctrEqv.eqv g E hE]
  have fix := fun L hL => hG.ctrEqv.eqv.evalEqU (E := L) hL
  rw [add17 eqv c hEImpl]
  obtain ⟨mem, sq, -, -, close⟩ := projE (smMatCl E).1 (smMatCl E).2 (APF.RMA.box (ϱ • G E') (c • entF W fun ω => E ω+E' ω))
  have upper:radius (stabProj E (APF.RMA.box (ϱ • G E') (c • entF W fun ω => E ω+E' ω)))^2 ≤
      radius (c • G E)*radius (stabProj E (APF.RMA.box (ϱ • G E') (c • entF W fun ω => E ω+E' ω))) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.matLeMul3 hEImpl h hLamBd3 mem
      rwa [boxMidEqL (c • _)] at this
    | zero =>
      have zero: ∀ L, LocU L → G L = 0 := fun L hL => iffEqZeroDist.1 (by simpa using hG.powEqRk h hL)
      have zero':entF W (fun ω => E ω+E' ω) = 0 := by rw [← spanRange2 (D := D) hL]; exact spanEqZero _
      rw [zero E' h₂, zero E hE, zero', RMA.valEqZero10, RMA.valEqZero10, boxEqTop, matEqZero2, valEqZero8, zero_mul]
  have lower:radius (c • G E)^2 ≤ cPair (APF.RMA.box (ϱ • G E') (c • entF W fun ω => E ω+E' ω)) (c • G E) := by
    have mulIdentityNatAbs_2:CtrEqv (offFil D η l j) := spanRange5 fun _ => (IsBddWt.const 1).midFldGt (indicatorBase2 (p := p) η l).1
    have subalgebraMatrixGt := (smMatCl _).1.smul c _ (mulIdentityNatAbs_2.eqv.evalEqU hL)
    have flat:(APF.RMA.box (c • G (fun ω => E ω+E' ω)) (ϱ • G E')) = (APF.RMA.box (c • G E) (ϱ • G E')) := by
      rw [← add_tsub_cancel_of_le hLamBd3, ← add28, ← add28, ← boxE, ← boxE, hG.flat E E' hEImpl]
    rw [← (hG.injNotRange h hL).1, boxE, (dist3 hIndepEqInd.symm ((hG.ctrEqv.isCentered _ h₂).smul ϱ)
      ((smMatCl _).1.smul ϱ _ (fix _ h₂)) ((smMatCl _).1.smul c _ (fix _ hL)) subalgebraMatrixGt).2, boxMidEqL (ϱ • _), flat, matE]
    have pos: ∀ u, SmSz u → 0 ≤ cPair (c • G E) u := fun u hu => by
      rw [mat4]
      exact mul_nonneg c.2 (matNonneg hG.ctrEqv hG.flat hE hu)
    have e₁ := matBd (c • G E) (APF.RMA.box (c • G E) (ϱ • G E')) (c • offFil D η l j fun ω => E ω+E' ω)
    have e₂ := matBd (c • G E) (c • G E) (ϱ • G E')
    rw [matEqPow] at e₂
    linarith [pos _ (subalgebraMatrixGt.impMono hL.1), pos _ (((smMatCl _).1.smul ϱ _ (fix _ h₂)).impMono h₂.1)]
  have := close _ ((smMatCl E).1.smul c _ (fix E hE))
  rw [stabProj] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (radius (c • G E)-radius (proj {y | StabFix E y} (APF.RMA.box (ϱ • G E') (c • entF W fun ω => E ω+E' ω))))]
/-- 将stabProj值化为c•lowExt G E -/
theorem IsGoodRule.add122 (h:WinOK p η l) {j:ℕ} {G:PPF W j} (hG:IsGoodRule D η l j G) {c ϱ:ℝ≥0} (hLamBd3:c ≤ ϱ)
    {E:MSS → ZMod (p^(j+1))} {E':MSS → ZMod (p^j)} (hE:LocU (pairV E E')) :
    stabProj E (APF.RMA.box (c • entF W (fun ω => E ω+up p j (E' ω))) (ϱ • G E')) = c • lowExt G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have split:LocU (pairV (digitAt p 0 ∘ E) (down p j ∘ E)) :=
    h₁.comp (uniqueSymmApply (Equiv.ofBijective _ (bijGtMod2 j)))
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 split
  have back:DetBy E (pairV (digitAt p 0 ∘ E) (down p j ∘ E)) := fun _ _ e => (bijGtMod2 j).1 e
  have univ6:DetBy (pairV (digitAt p 0 ∘ E) (down p j ∘ E)) E := fun _ _ e => by simp [e]
  have hAlgIndepId3:Indep (digitAt p 0 ∘ E) (pairV E' (down p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) univ6).elimA ind).2
  have hIndepEqMono_15:Indep (down p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (hIndepEqMono_15.mvPDvdEval u₁ fun a => Equiv.addRight a).1
  change LocU fun ω => (down p j ∘ E) ω+E' ω at hL
  have low:DetBy (fun ω => (down p j ∘ E) ω+E' ω) (pairV E' (down p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2+a.1) e
  have iooCarrier:entF W (fun ω => E ω+up p j (E' ω)) = (APF.RMA.box (entF W (digitAt p 0 ∘ E)) (entF W fun ω => (down p j ∘ E) ω+E' ω)) := by
    rw [← (entropyindep (hAlgIndepId3.mono (fun _ _ e => e) low)).1]
    refine leBdEq (fun ω ω' e => (bijGtMod2 j).1 ?_) fun ω ω' e => ?_
    · simp only [addEqZMod]
      exact e
    · have := congrArg (fun a => (digitAt p 0 a, down p j a)) e
      simp only [addEqZMod] at this
      exact this
  have n₀ := (matH (W := W) u₀.1).smul c
  have f₀ := (smMatCl _).1.smul c _ (smMat3 (W := W) u₀.1)
  have fL := (smMatCl _).1.smul c _ ((smMat3 (W := W) hL.1).mono low)
  have sg16 := (smMatCl (pairV E' (down p j ∘ E))).1.smul ϱ _ ((hG.ctrEqv.eqv.evalEqU h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv:Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.ctrEqv.eqv g E hE]
  rw [iooCarrier, boxE, ← (dist3 hAlgIndepId3 n₀ f₀ fL sg16).2, projMonoEq back univ6,
    distUEq hAlgIndepId3 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((smMatCl _).1.box _ fL _ sg16), boxMidEqL _ (ϱ • _),
    ← add17 eqv c (indepIff.2 ⟨u₁, h₂, hIndepEqMono_15⟩), hG.indModGt h hLamBd3 u₁, lowExt, boxE]
end APF.ResGeo
end
end

/- P.M60767 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 组合ℕ数据得到evenEmb -/
def evenEmb:ℕ ↪ ℕ := ⟨fun l => 2*l, fun _ _ h => by simpa using h⟩
/-- 组合ℕ数据得到smMod4 -/
def smMod4:ℕ ↪ ℕ := ⟨fun l => 2*l+1, fun _ _ h => by simpa using h⟩
/-- 通过ℕ构造VecPow -/
abbrev VecPow (p j:ℕ):Type := ℕ →₀ ZMod (p^(j+1))
/-- 由stabGL构造stabPow -/
abbrev stabPow (p j:ℕ) := stabGL (ZMod (p^(j+1)))
/-- 由linearForm构造evenFm -/
abbrev evenFm (a:VecPow p j):MSS → ZMod (p^(j+1)) := linearForm _ evenEmb a
/-- 取bVec为Finsupp.single l 1 -/
abbrev bVec (l:ℕ):VecPow p j := Finsupp.single l 1
/-- 取column为g.1 (bVec l) -/
abbrev column (g:stabPow p j) (l:ℕ):VecPow p j := g.1 (bVec l)
/-- 组合InrD数据得到matMod -/
def matMod (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):InrD := ⟨stabRenaming _ ι g, {coordIdx (p^(j+1)) (ι l)}⟩
/-- 由boxSum构造AddIsFm -/
def AddIsFm (W:ResGG p) (ι:ℕ ↪ ℕ) (g:stabPow p j) (β:ℕ →₀ ℝ):W.M.F :=
  boxSum β.support fun l => subMemL ((matMod ι g l).top W) ((matMod ι g l).exAlgClos W) (β l)
/-- 由boxSum构造colBoxSum -/
def colBoxSum (G:PPF W j) (g:stabPow p j) (s:Finset ℕ):W.M.F := boxSum s fun l => G.up (j+1) (evenFm (column g l))
/-- 由colBoxSum构造coordSum -/
def coordSum (G:PPF W j) (d:ℕ):W.M.F := colBoxSum G 1 (Finset.range d)
/-- 验证素幂滤过的Renaming -/
def RenamingIm (p j d:ℕ) (σ:MixRen):Prop :=
  Renaming σ.1 (coordIndices (p^(j+1)) evenEmb d ∪ coordIndices (p^(j+1)) smMod4 d) ∧ ∀ l < d,
    moveVar σ (coordVar (p^(j+1)) (evenEmb l)) = (fun ω => coordVar (p^(j+1)) (evenEmb l) ω+coordVar (p^(j+1)) (smMod4 l) ω) ∧
    moveVar σ (coordVar (p^(j+1)) (smMod4 l)) = coordVar (p^(j+1)) (smMod4 l)
/-- 要求存在I满足各项条件 -/
def SmDepends3 (p j:ℕ) (u:W.M.F):Prop := ∃ I, RenamingDisjoint I u ∧ ∀ l, coordIdx (p^(j+1)) (smMod4 l) ∉ I
/-- 要求存在I满足各项条件 -/
def SmDepends (p j:ℕ) (u:W.M.F):Prop := ∃ I, RenamingDisjoint I u ∧ ∀ l, coordIdx (p^(j+1)) l ∉ I
/-- 要求DependsMod要求存在见证 -/
def DependsMod (p j:ℕ) {Δ:Type} (Z:MSS → Δ):Prop :=
  ∃ I:Finset MAI, DependsOn Z (I:Set MAI) ∧ ∀ l, coordIdx (p^(j+1)) l ∉ I
/-- 将数乘写作APF.RMA.box值 -/
def RangeTop (d:ℕ) (g:stabPow p j) (β:ℕ →₀ ℝ) (u:W.M.F):Prop :=
  SmDepends3 p j u ∧ L2F.stepCan ((InrD.cardLeMul (coordIndices (p^(j+1)) evenEmb d)).top W) (negFil W (coordIndices (p^(j+1)) evenEmb d)) u ∧
    ∀ σ, RenamingIm p j d σ → σ • (APF.RMA.box u (AddIsFm W smMod4 g β)) = (APF.RMA.box u (AddIsFm W smMod4 g β))
/-- 定义AtTopMat -/
def AtTopMat (G:PPF W j) (g:stabPow p j) (β:ℕ →₀ ℝ) (u:W.M.F):Prop :=
  ∀ᶠ d in atTop, RangeTop d g β u ∧ cPair (coordSum G d) u = cPair (coordSum G d) (AddIsFm W evenEmb g β)
/-- 用闭包定义sub15 -/
def sub15 (G:PPF W j) (g:stabPow p j):Set W.M.F := closure {u | ∃ β, AtTopMat G g β u}
/-- 选取a实现a.smul g y等式 -/
theorem matMod23 (W:ResGG p) (j:ℕ): ∃ a:Action (stabPow p j) W.M, ∀ g y, a.smul g y = stabRenaming _ evenEmb g • y :=
  ⟨Action.comp ⟨W.act, W.rank_act⟩ (stabRenaming _ evenEmb), fun _ _ => rfl⟩
/-- 取值为(matMod23 W j).choose -/
def stabAct (W:ResGG p) (j:ℕ):Action (stabPow p j) W.M := (matMod23 W j).choose
/-- 把smul化为数乘 -/
theorem sgEqMod (g:stabPow p j) (y:W.M.F):(stabAct W j).smul g y = stabRenaming _ evenEmb g • y := (matMod23 W j).choose_spec g y
end APF.ResGeo
end
end

/- P.M03472 -/
section
open Filter
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.RenamingSubset
variable {q:ℕ} {Γ Δ:Type}
/-- 按定义核对moveVar的等式 -/
theorem loc4 (g g':MixRen) (Z:MSS → Γ):moveVar (g*g') Z = moveVar g (moveVar g' Z) := rfl
/-- 推出coordIdx q a=coordIdx q b↔a=b -/
theorem iffBoth {a b:ℕ}:coordIdx q a = coordIdx q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
/-- 整数运算得evenEmb a≠smMod4 b -/
theorem bothNe (a b:ℕ):evenEmb a ≠ smMod4 b := by
  change 2*a ≠ 2*b+1
  omega
/-- 化简证属于coordIndices的判据 -/
theorem iffRight {ι:ℕ ↪ ℕ} {d:ℕ} {n:MAI}:n ∈ coordIndices q ι d ↔ ∃ l < d, coordIdx q (ι l) = n := by
  simp [coordIndices]
/-- coordIdx不属于coordIndices -/
theorem disjointRightNotMem (d l:ℕ):coordIdx q (smMod4 l) ∉ coordIndices q evenEmb d := fun h =>
  let ⟨m, _, e⟩ := iffRight.1 h
  bothNe m l (iffBoth.1 e)
/-- 构造disjointA的见证 -/
theorem disjointA {ι:ℕ ↪ ℕ} {I:Finset MAI} (h: ∀ l, coordIdx q (ι l) ∉ I) (d:ℕ):Disjoint I (coordIndices q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := iffRight.1 hn; e ▸ h l
/-- 核验素幂滤过中的Disjoint -/
theorem disjoint7 (d d':ℕ):Disjoint (coordIndices q evenEmb d) (coordIndices q smMod4 d') := disjointA (disjointRightNotMem d) d'
/-- 改写验证DependsOn -/
theorem dependsCoord2 {I:Finset MAI} {l:ℕ} (h:coordIdx q l ∈ I):DependsOn (coordVar q l) (I:Set MAI) :=
  fun _ _ e => by rw [coordVar, coordVar, e _ h]
/-- 逐点得g=g' -/
theorem gE18 (hq:2 ≤ q) {g g':MixRen} {I:Finset MAI} (hg:Renaming g.1 I) (hg':Renaming g'.1 I)
    (h: ∀ n ∈ I, ∃ l, coordIdx q l = n ∧ moveVar g (coordVar q l) = moveVar g' (coordVar q l)):g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn:n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have statement_eq_proof_type:Setoid.ker (coordVar q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [coordAuxL hq l] at statement_eq_proof_type
    exact ElimH.valBdIff.1 statement_eq_proof_type _ (Finset.mem_singleton_self _)
  · exact (ElimH.iffElim.1 (hg.fderivE.1 ω) n hn).trans (ElimH.iffElim.1 (hg'.fderivE.1 ω) n hn).symm
/-- 逐项，把moveVar化为积 -/
theorem sum217 {ι:ℕ ↪ ℕ} {g:MixRen} {a:ℕ →₀ ZMod q} {f:ℕ → MSS → ZMod q}
    (h: ∀ l ∈ a.support, moveVar g (coordVar q (ι l)) = f l) :
    moveVar g (linearForm q ι a) = fun ω => a.sum fun l c => c*f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)
/-- 推出LocU (pairV B A) -/
theorem smHA [Fintype Γ] [Fintype Δ] {A:MSS → Γ} {B:MSS → Δ} (h:LocU (pairV A B)):LocU (pairV B A) :=
  let ⟨hA, hB, hi⟩ := indepIff.1 h
  indepIff.2 ⟨hB, hA, hi.symm⟩
/-- 构造LocU所需见证 -/
theorem updateGt [Fintype Γ] [AddCommGroup Γ] {A B:MSS → Γ} (h:LocU (pairV A B)) :
    LocU (pairV (fun ω => A ω+B ω) B) :=
  let ⟨hA, hB, hi⟩ := indepIff.1 h
  let ⟨hA', hi'⟩ := hi.mvPDvdEval hA Equiv.addRight
  indepIff.2 ⟨hA', hB, hi'⟩
/-- 素幂滤过中有SameLaw A B -/
theorem bothA [Fintype Γ] {A B:MSS → Γ} (hA:LocU A) (hB:LocU B):SameLaw A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm
/-- 用并定义both -/
def both (q:ℕ) (s:Finset ℕ):Finset MAI := (s.image fun l => coordIdx q (evenEmb l)) ∪ s.image fun l => coordIdx q (smMod4 l)
/-- 化简证属于both q s的判据 -/
theorem bothIff {s:Finset ℕ} {n:MAI}:n ∈ both q s ↔ ∃ l ∈ s, coordIdx q (evenEmb l) = n ∨ coordIdx q (smMod4 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
/-- 将moveVar值化为coordVar q l -/
theorem coordE3 {g:MixRen} {I:Finset MAI} (hg:Renaming g.1 I) {l:ℕ} (h:coordIdx q l ∉ I) :
    moveVar g (coordVar q l) = coordVar q l :=
  Renaming.zId2 hg (Finset.disjoint_singleton_right.2 h) (dependsCoord2 (Finset.mem_singleton_self _))
/-- 验证素幂滤过的Renaming -/
def RenamingBoth (q:ℕ) (s:Finset ℕ) (σ:MixRen):Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  moveVar σ (coordVar q (evenEmb l)) = (fun ω => coordVar q (evenEmb l) ω+coordVar q (smMod4 l) ω) ∧ moveVar σ (coordVar q (smMod4 l)) = coordVar q (smMod4 l)
/-- 用RenamingBoth刻画RenamingIm -/
theorem rangeIff7 {p j d:ℕ} {σ:MixRen}:RenamingIm p j d σ ↔ RenamingBoth (p^(j+1)) (Finset.range d) σ := by
  simp only [RenamingIm, RenamingBoth, Finset.mem_range]
  rfl
/-- 用bothNe推出LocU -/
theorem coordGt4 [NeZero q] (hq:2 ≤ q) (s:Finset ℕ) :
    LocU (pairV (fun ω (l:s) => coordVar q (evenEmb l) ω) fun ω (l:s) => coordVar q (smMod4 l) ω) := by
  have dep: ∀ ι:ℕ ↪ ℕ, DependsOn (fun ω (l:s) => coordVar q (ι l) ω)
      ((s.image fun l => coordIdx q (ι l):Finset MAI):Set MAI) := fun ι _ _ e =>
    funext fun l => dependsCoord2 (Finset.mem_image_of_mem (fun l => coordIdx q (ι l)) l.2) e
  refine indepIff.2 ⟨coordGt hq ((Function.Embedding.subtype _).trans evenEmb),
    coordGt hq ((Function.Embedding.subtype _).trans smMod4), indepA (dep evenEmb) (dep smMod4) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact bothNe a b (iffBoth.1 e).symm
/-- 逐点得∃σ,RenamingBoth q s σ -/
theorem exDependsCoord [NeZero q] (hq:2 ≤ q) (s:Finset ℕ): ∃ σ, RenamingBoth q s σ := by
  have E: ∀ l:s, DependsOn (coordVar q (evenEmb l)) (both q s:Set MAI) := fun l =>
    dependsCoord2 (bothIff.2 ⟨l, l.2, .inl rfl⟩)
  have O: ∀ l:s, DependsOn (coordVar q (smMod4 l)) (both q s:Set MAI) := fun l =>
    dependsCoord2 (bothIff.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (bothA (coordGt4 hq s) (updateGt (coordGt4 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩
namespace RenamingBoth
variable {s t:Finset ℕ} {σ σ':MixRen}
/-- 把moveVar化为和 -/
theorem add127 (h:RenamingBoth q s σ) {a:ℕ →₀ ZMod q} (ha:a.support ⊆ s) :
    moveVar σ (linearForm q evenEmb a) = fun ω => linearForm q evenEmb a ω+linearForm q smMod4 a ω := by
  rw [sum217 fun l hl => (h.2 l (ha hl)).1]
  simp only [linearForm, Finsupp.sum, mul_add, Finset.sum_add_distrib]
/-- 把moveVar化为linearForm -/
theorem sumEq (h:RenamingBoth q s σ) {a:ℕ →₀ ZMod q} (ha:a.support ⊆ s):moveVar σ (linearForm q smMod4 a) = linearForm q smMod4 a :=
  sum217 fun l hl => (h.2 l (ha hl)).2
end RenamingBoth
/-- 把moveVar化为linearForm -/
theorem matEqFinsupp (hq:2 ≤ q) (ι:ℕ ↪ ℕ) (g:stabGL (ZMod q)) (l:ℕ) :
    moveVar (stabRenaming q ι g) (coordVar q (ι l)) = linearForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← finsuppEqCoord, matZModE2 ι hq]
/-- 由loc4推得spec2 -/
theorem RenamingBoth.spec2 (hq:2 ≤ q) {d:ℕ} {σ:MixRen} (h:RenamingBoth q (Finset.range d) σ) {g:stabGL (ZMod q)}
    (hg:stabGL.ActsBelow g d):σ*(stabRenaming q evenEmb g*stabRenaming q smMod4 g) = stabRenaming q evenEmb g*stabRenaming q smMod4 g*σ := by
  have matrixZModEqEval := renamingMod evenEmb hq hg
  have hSubMem2 := renamingMod smMod4 hq hg
  have r:Renaming (stabRenaming q evenEmb g*stabRenaming q smMod4 g).1 (both q (Finset.range d)) :=
    (matrixZModEqEval.mono Finset.subset_union_left).mul (hSubMem2.mono Finset.subset_union_right)
  have hMatEqFinsupp2: ∀ l < d, moveVar (stabRenaming q evenEmb g*stabRenaming q smMod4 g) (coordVar q (evenEmb l)) = linearForm q evenEmb (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [loc4, Renaming.zId2 hSubMem2 (disjoint7 d d).symm (dependsCoord2 (iffRight.2 ⟨l, hl, rfl⟩)),
        matEqFinsupp hq]
  have hMatEqFinsupp: ∀ l < d, moveVar (stabRenaming q evenEmb g*stabRenaming q smMod4 g) (coordVar q (smMod4 l)) = linearForm q smMod4 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [loc4, matEqFinsupp hq, Renaming.zId2 matrixZModEqEval (disjoint7 d d) (dependsIm smMod4 (hg.2 l hl))]
  refine gE18 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := bothIff.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [loc4, hMatEqFinsupp2 l hl', h.add127 (hg.2 l hl'), loc4 _ σ, (h.2 l hl).1, ← hMatEqFinsupp2 l hl', ← hMatEqFinsupp l hl']
    rfl
  · rw [loc4, hMatEqFinsupp l hl', h.sumEq (hg.2 l hl'), loc4 _ σ, (h.2 l hl).2, hMatEqFinsupp l hl']
/-- 按条件分段定义matGroup -/
def matGroup (q d:ℕ) (n:MAI):MAI :=
  if n.1 = q-2 ∧ n.2 < 2*d then (n.1, if n.2 % 2 = 0 then n.2+1 else n.2-1) else n
/-- 把matGroup化为coordIdx -/
theorem iteEqLeftRightEq {d l:ℕ} (h:l < d):matGroup q d (coordIdx q (evenEmb l)) = coordIdx q (smMod4 l) := by
  refine (ite_eq_left ⟨rfl, show 2*l < 2*d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
/-- 把matGroup化为coordIdx -/
theorem iteEqLeftEqRightEq3 {d l:ℕ} (h:l < d):matGroup q d (coordIdx q (smMod4 l)) = coordIdx q (evenEmb l) := by
  refine (ite_eq_left ⟨rfl, show 2*l+1 < 2*d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2*l+1) % 2 = 0
  omega
/-- 分类得(matGroup q d n).1=n.1 -/
theorem iteEqLeftEqRightEq2 (d:ℕ) (n:MAI):(matGroup q d n).1 = n.1 := by
  by_cases h:n.1 = q-2 ∧ n.2 < 2*d
  · rw [show matGroup q d n = _ from ite_eq_left h]
  · rw [show matGroup q d n = _ from ite_eq_right h]
/-- 用外延性得matGroup q d n=n -/
theorem nE18 {d:ℕ} {n:MAI} (h:n ∉ both q (Finset.range d)):matGroup q d n = n := by
  refine ite_eq_right fun hn => h (bothIff.2 ⟨n.2/2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2*(n.2/2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2*(n.2/2)+1 = n.2; omega))
/-- 分类证matGroup q d为对合 -/
theorem involutive3 (q d:ℕ):Function.Involutive (matGroup q d) := fun n => by
  by_cases hn:n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := bothIff.1 hn <;> rw [Finset.mem_range] at hl
    · rw [iteEqLeftRightEq hl, iteEqLeftEqRightEq3 hl]
    · rw [iteEqLeftEqRightEq3 hl, iteEqLeftRightEq hl]
  · rw [nE18 hn, nE18 hn]
/-- 逐点证使乘τ的积与积相等 -/
theorem matMod10 (hq:2 ≤ q) (d:ℕ): ∃ τ:MixRen,
    (∀ g:stabGL (ZMod q), stabGL.ActsBelow g d → τ*stabRenaming q evenEmb g = stabRenaming q smMod4 g*τ) ∧ ∀ l < d,
      (coordPart {coordIdx q (evenEmb l)}).move τ.1 = coordPart {coordIdx q (smMod4 l)} ∧ (outsidePartL {coordIdx q (evenEmb l)}).move τ.1 = outsidePartL {coordIdx q (smMod4 l)} := by
  obtain ⟨t, ht, szZMod, move⟩ := renamingEqBd (involutive3 q d).toPerm
    (fun n => congrArg (· + 2) (iteEqLeftEqRightEq2 d n)) _ fun _ => nE18
  let τ:MixRen := ⟨t, _, ht⟩
  have co: ∀ {a b}, matGroup q d (coordIdx q a) = coordIdx q b → moveVar τ (coordVar q a) = coordVar q b := fun {a b} e => funext fun ω => by
    have := szZMod (t.symm ω) (coordIdx q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n:ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have matrixZModEqEval := renamingMod evenEmb hq hg
    have hSubMem2 := renamingMod smMod4 hq hg
    refine gE18 hq (ht.mul (matrixZModEqEval.mono Finset.subset_union_left)) ((hSubMem2.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := bothIff.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [loc4, loc4, co (iteEqLeftRightEq hl), matEqFinsupp hq, matEqFinsupp hq]
      exact sum217 fun m hm => co (iteEqLeftRightEq (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [loc4, loc4, coordE3 matrixZModEqEval (disjointRightNotMem d l), co (iteEqLeftEqRightEq3 hl),
        Renaming.zId2 hSubMem2 (disjoint7 d d).symm (dependsCoord2 (iffRight.2 ⟨l, hl, rfl⟩))]
  · have := move {coordIdx q (evenEmb l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, iteEqLeftRightEq hl] at this
end APF.ResGeo.RenamingSubset
end
end

/- P.M96762 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.RenamingSubset
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {ι:ℕ ↪ ℕ} {g:stabPow p j} {d:ℕ} {β β':ℕ →₀ ℝ}
/-- 素幂滤过中有2≤p^(j+1) -/
theorem logLeLog (p j:ℕ) [Fact p.Prime]:2 ≤ p^(j+1) :=
  (Fact.out:p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
/-- 由linearForm构造vEqZero -/
abbrev vEqZero (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):MSS → ZMod (p^(j+1)) := linearForm _ ι (column g l)
/-- 化简验证LocU -/
theorem coordGtLocGt (ι:ℕ ↪ ℕ) (g:stabPow p j) {σ:Type} [Fintype σ] [DecidableEq σ] (i:σ ↪ ℕ) :
    LocU fun ω α => vEqZero ι g (i α) ω := by
  have := (coordGt (logLeLog p j) (i.trans ι)).locA (stabRenaming _ ι g)
  simp only [← matEqFinsupp (logLeLog p j)]
  exact this
/-- 验证素幂滤过的LocU -/
theorem embSubtyGt (ι:ℕ ↪ ℕ) (g:stabPow p j) (s:Finset ℕ):LocU fun ω (l:s) => vEqZero ι g l ω :=
  coordGtLocGt ι g (Function.Embedding.subtype _)
/-- 推出LocU (vEqZero ι g l) -/
theorem memMod (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):LocU (vEqZero ι g l) :=
  (iffIndep.1 (embSubtyGt ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
/-- 由Is推得coordMod -/
theorem coordMod (ι:ℕ ↪ ℕ) (g:stabPow p j) (l:ℕ):(matMod ι g l).Is (vEqZero ι g l) := by
  rw [InrD.Is, vEqZero, ← matEqFinsupp (logLeLog p j), setoidEqInr, coordAuxL (logLeLog p j)]
  rfl
/-- 把moveVar化为vEqZero -/
theorem locEqMul (g':stabPow p j) (l:ℕ):moveVar (stabRenaming _ ι g') (vEqZero ι g l) = vEqZero ι (g'*g) l :=
  matZModE2 ι (logLeLog p j) g' _
/-- 逐点验证Indep -/
theorem indepGt10 (ι:ℕ ↪ ℕ) (g:stabPow p j) {s t:Finset ℕ} (h:Disjoint s t) :
    Indep (fun ω (l:s) => vEqZero ι g l ω) fun ω (l:t) => vEqZero ι g l ω := by
  have dep: ∀ s:Finset ℕ, DependsOn (fun ω (l:s) => coordVar (p^(j+1)) (ι l) ω)
      ((s.image fun l => coordIdx (p^(j+1)) (ι l):Finset MAI):Set MAI) := fun s _ _ e =>
    funext fun l => dependsCoord2 (Finset.mem_image_of_mem (fun l => coordIdx _ (ι l)) l.2) e
  have := (indepA (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (iffBoth.1 e)).2 h)).locA (stabRenaming _ ι g)
  simp only [← matEqFinsupp (logLeLog p j)]
  exact this
/-- 将数乘写作z值 -/
theorem matEqZ {I:Finset MAI} {z:W.M.F} (h:RenamingDisjoint I z) (hI: ∀ l, coordIdx (p^(j+1)) (ι l) ∉ I)
    (g:stabPow p j):stabRenaming _ ι g • z = z :=
  let ⟨d, hd⟩ := (stabGL.atTopSg g).exists
  h _ _ (renamingMod ι (logLeLog p j) hd) (disjointA hI d)
/-- 构造RenamingDisjoint所需见证 -/
theorem rangeIm3 (hg:stabGL.ActsBelow g d) {l:ℕ} (hl:l < d) {z:W.M.F} (h:(matMod ι g l).sr3 z) :
    RenamingDisjoint (coordIndices (p^(j+1)) ι d) z := by
  have := (RenamingDisjoint.mono h (Finset.singleton_subset_iff.2 (iffRight.2 ⟨l, hl, rfl⟩))).renaming
    (renamingMod ι (logLeLog p j) hg)
  exact smul_inv_smul (stabRenaming _ ι g) z ▸ this
/-- 用条件集定义rkRange -/
def rkRange (W:ResGG p) (ι:ℕ ↪ ℕ) (g:stabPow p j):Set W.M.F :=
  {z | ∀ l, RMA.BindD ((matMod ι g l).top W) ((matMod ι g l).exAlgClos W) z}
/-- 推出BoxSum (rkRange W ι g) -/
theorem evalIffSmul3:BoxSum (rkRange W ι g) :=
  ⟨fun _ => evalIff_2 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (InrD.topA _) (hy l)⟩
/-- 由同余性证a对数乘的封闭性 -/
theorem smSzId4 {a:MixRen} {I:Finset MAI} (h:Renaming a.1 I) :
    a • entF W (smSz I) = entF W (smSz I) ∧ a • negFil W I = negFil W I :=
  ⟨(InrD.topEqSz ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (PathP.F Y)) h.valBdE.1),
    (InrD.subBackEq (B := ⟨a, I⟩) (B' := InrD.cardLeMul I) h.valBdE.2).trans (one_smul _ _)⟩
/-- 将数乘写作subMemL值 -/
theorem subMem17 (a:MixRen) (n n':W.M.F) (b:ℝ):a • subMemL n n' b = subMemL (a • n) (a • n') b := by
  rw [subMemL, isoWithEq, smul_comm, smul_comm a, subMemL]
/-- 按定义，将数乘写作AddIsFm值 -/
theorem matZEqMul (g':stabPow p j):stabRenaming _ ι g' • AddIsFm W ι g β = AddIsFm W ι (g'*g) β := by
  rw [AddIsFm, span2]
  refine spanE fun l _ => ?_
  rw [subMem17, ← (InrD.moveEqTop _ _).1, ← (InrD.moveEqTop _ _).2, matMod, matMod, map_mul]
  rfl
/-- 验证素幂滤过的RenamingDisjoint -/
theorem rangeIm4 (hg:stabGL.ActsBelow g d) (hβ:β.support ⊆ Finset.range d) :
    RenamingDisjoint (coordIndices (p^(j+1)) ι d) (AddIsFm W ι g β) :=
  have cone := (clA (X := W.M.F) (coordIndices (p^(j+1)) ι d)).1
  cone.spanA fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (rangeIm3 hg hl' (InrD.srTop _).1)) _
      (cone.smul _ _ (rangeIm3 hg hl' (InrD.srTop _).2))
/-- 改写证使数乘与AddIsFm相等 -/
theorem exSgSg (W:ResGG p) (j d:ℕ): ∃ τ:MixRen, ∀ (g:stabPow p j) (β:ℕ →₀ ℝ), stabGL.ActsBelow g d →
    β.support ⊆ Finset.range d → τ • AddIsFm W evenEmb g β = AddIsFm W smMod4 g β := by
  obtain ⟨τ, comm, move⟩ := matMod10 (logLeLog p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [AddIsFm, span2]
  refine spanE fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var:((matMod evenEmb g l).move τ).exHt = (matMod smMod4 g l).exHt := by
    rw [InrD.exHt, InrD.move, matMod, comm g hg, Subgroup.coe_mul, SampPart.move_mul, e]; rfl
  have evalEqFderiv:((matMod evenEmb g l).move τ).evalEqFderiv = (matMod smMod4 g l).evalEqFderiv := by
    rw [InrD.evalEqFderiv, InrD.move, matMod, comm g hg, Subgroup.coe_mul, SampPart.move_mul, e']; rfl
  rw [subMem17, ← (InrD.moveEqTop _ _).1, ← (InrD.moveEqTop _ _).2, InrD.subBackEq evalEqFderiv, InrD.top, var, ← InrD.top]
variable [W.IsDense]
/-- 由单调性得z∈rkRange W ι g -/
theorem zMem11 {I:Finset MAI} {z:W.M.F} (h:RenamingDisjoint I ((stabRenaming _ ι g)⁻¹ • z))
    (hI: ∀ l, coordIdx (p^(j+1)) (ι l) ∉ I ∨ I ⊆ {coordIdx (p^(j+1)) (ι l)}):z ∈ rkRange W ι g := fun l =>
  ((InrD.topA _).sEqStep z).1 ((hI l).elim
    (fun hl => InrD.lam4 (h.exMvPEval (Finset.disjoint_singleton_left.2 hl))) fun hl => InrD.topA3 (h.mono hl))
/-- 推出z∈rkRange W ι g -/
theorem zMem10 {m:ℕ} {z:W.M.F} (h:(matMod ι g m).sr3 z):z ∈ rkRange W ι g :=
  zMem11 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (iffBoth.1 (Finset.mem_singleton.1 e)))
/-- 推出z∈rkRange W ι g -/
theorem zMem6 {m:ℕ} {z:W.M.F} (h:StabFix (vEqZero ι g m) z):z ∈ rkRange W ι g :=
  zMem10 (h.on (coordMod ι g m).ge)
/-- 改写得z∈rkRange W ι g -/
theorem zMem5 {I:Finset MAI} {z:W.M.F} (h:RenamingDisjoint I z) (hI: ∀ l, coordIdx (p^(j+1)) (ι l) ∉ I)
    (g:stabPow p j):z ∈ rkRange W ι g :=
  zMem11 (I := I) (by rwa [← map_inv, matEqZ h hI]) fun l => .inl (hI l)
/-- 验证积满足CharZero2 -/
theorem subGtMat (l:ℕ) (b:ℝ):CharZero2 (rkRange W ι g) (subMemL ((matMod ι g l).top W) ((matMod ι g l).exAlgClos W) b)
    fun z => b*cPair z ((matMod ι g l).top W) :=
  CharZero2.subMemL evalIffSmul3 (zMem10 (InrD.srTop _).1) (zMem10 (InrD.srTop _).2) (fun _ hz => hz l) b
/-- 验证积满足CharZero2 -/
theorem sumGt (ι:ℕ ↪ ℕ) (g:stabPow p j) (β:ℕ →₀ ℝ):CharZero2 (rkRange W ι g) (AddIsFm W ι g β)
    fun z => β.sum fun l b => b*cPair z ((matMod ι g l).top W) :=
  CharZero2.spanA evalIffSmul3 fun l _ => subGtMat l (β l)
omit [W.IsDense] in
/-- 推出AddIsFm W ι g 0=0 -/
theorem valEqZero109:AddIsFm W ι g 0 = 0 := spanEqZero _
/-- 把AddIsFm化为APF.RMA.box -/
theorem add125:AddIsFm W ι g (β+β') = (APF.RMA.box (AddIsFm W ι g β) (AddIsFm W ι g β')) :=
  (sumGt ι g _).isomorphicA ((sumGt ι g β).box evalIffSmul3 (sumGt ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
/-- 证明AddIsFm与数乘相容 -/
theorem sumGtIsomorphicEq (c:ℝ≥0):AddIsFm W ι g ((c:ℝ) • β) = c • AddIsFm W ι g β :=
  (sumGt ι g _).isomorphicA ((sumGt ι g β).smul evalIffSmul3 c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
/-- 把AddIsFm化为subMemL -/
theorem finsuppEqSubMem (l:ℕ) (b:ℝ) :
    AddIsFm W ι g (Finsupp.single l b) = subMemL ((matMod ι g l).top W) ((matMod ι g l).exAlgClos W) b :=
  (sumGt ι g _).isomorphicA (subGtMat l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
/-- 将AddIsFm化为数乘 -/
theorem finsupp15 (l:ℕ) (c:ℝ≥0):AddIsFm W ι g (Finsupp.single l c) = c • entF W (vEqZero ι g l) := by
  rw [finsuppEqSubMem, subMemL, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), RMA.valEqZero3,
    boxEqTop, (coordMod ι g l).top]
/-- 验证数乘满足AddIsFm -/
theorem finsuppEqMatZMod (s:Finset ℕ) :
    AddIsFm W ι g (∑ l ∈ s, Finsupp.single l 1) = stabRenaming _ ι g • entF W (smSz (s.image fun l => coordIdx (p^(j+1)) (ι l))) ∧
    AddIsFm W ι g (∑ l ∈ s, Finsupp.single l (-1)) = stabRenaming _ ι g • negFil W (s.image fun l => coordIdx (p^(j+1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top:entF W (smSz ∅) = 0 :=
      (leBdEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valEqZero20 ())
    have neg:negFil W ∅ = 0 := by simpa [L2F.IsOpp, top] using smSz3 (W := W) ∅
    simp [valEqZero109, top, neg, valEqZero4]
  | insert a s ha ih =>
    have hd:Disjoint {coordIdx (p^(j+1)) (ι a)} (s.image fun l => coordIdx (p^(j+1)) (ι l)) := by
      simpa [iffBoth] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add125, add125, ih.1, ih.2, finsuppEqSubMem, finsuppEqSubMem,
      Finset.image_insert, Finset.insert_eq, smSzId2 hd, union2 hd, isoWithEq, isoWithEq, InrD.topEqSz]
    simp [subMemL, matMod, InrD.exAlgClos, Real.toNNReal_of_nonpos]
/-- 构造AddIsFm所需见证 -/
theorem rangeEqSz (hg:stabGL.ActsBelow g d) :
    AddIsFm W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = entF W (smSz (coordIndices (p^(j+1)) ι d)) ∧
    AddIsFm W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = negFil W (coordIndices (p^(j+1)) ι d) :=
  have fixed := smSzId4 (W := W) (renamingMod ι (logLeLog p j) hg)
  ⟨(finsuppEqMatZMod _).1.trans fixed.1, (finsuppEqMatZMod _).2.trans fixed.2⟩
/-- 逐点，把和式化为entF -/
theorem finsupp22 (s:Finset ℕ) :
    AddIsFm W ι g (∑ l ∈ s, Finsupp.single l 1) = entF W fun ω (l:s) => vEqZero ι g l ω := by
  have names:entF W (smSz (s.image fun l => coordIdx (p^(j+1)) (ι l))) =
      entF W fun ω (l:s) => coordVar (p^(j+1)) (ι l) ω := by
    refine leBdEq (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      dependsCoord2 (Finset.mem_image_of_mem (fun l => coordIdx _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have statement_eq_proof_type:Setoid.ker (coordVar (p^(j+1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [coordAuxL (logLeLog p j)] at statement_eq_proof_type
    exact congrFun statement_eq_proof_type ⟨_, Finset.mem_singleton_self _⟩
  rw [(finsuppEqMatZMod s).1, names]
  simp only [← matEqFinsupp (logLeLog p j)]
  exact locE _ (coordGt (logLeLog p j) ((Function.Embedding.subtype _).trans ι)).1
end APF.ResGeo.RenamingSubset
end
end

/- P.M38963 -/
section
open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace APF.ResGeo.RenamingSubset
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {ι:ℕ ↪ ℕ} {g g':stabPow p j} {d:ℕ} {s s':Finset ℕ}
  {σ:Type} [Fintype σ] [DecidableEq σ]
/-- 按定义求linearForm的值 -/
theorem evalE11 {q:ℕ} (a:ℕ →₀ ZMod q) (ω:MSS) :
    linearForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coordVar q (ι l) ω) a := rfl
/-- 素幂滤过中R线性无关 -/
theorem liGtFinsupp {R:Type} [CommRing R] (g:stabGL R) (s:Finset ℕ) :
    LinearIndependent R fun l:s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l:s => l.1) Subtype.val_injective
/-- 选取i满足IsUnit -/
theorem isUnitEqFinsupp {R:Type} [CommRing R] [Nontrivial R] {g g':stabGL R}
    (e:Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')): ∃ (i:s ≃ s') (M:Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (liGtFinsupp g s)
  let b' := (Module.Basis.span (liGtFinsupp g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · let : Invertible (b.toMatrix c) := ⟨c.toMatrix b, Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm
/-- 核对column对张成空间的影响 -/
theorem smId89 (hg:stabGL.ActsBelow g d):Submodule.span (ZMod (p^(j+1))) (column g '' Finset.range d) =
    Submodule.span (ZMod (p^(j+1))) (column (1:stabPow p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p^(j+1))) (ZMod (p^(j+1))) (Finset.range d:Set ℕ)
  have one:Submodule.span _ (column (1:stabPow p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map:Submodule.span _ (column g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le:N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin:(N:Set (VecPow p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps:Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn
omit [Fact p.Prime] in
/-- 用congrFun推出DetBy -/
theorem evalMapGt {a:VecPow p j} (ha:a ∈ Submodule.span (ZMod (p^(j+1))) (column g '' s)) :
    DetBy (linearForm _ ι a) fun ω (l:s) => vEqZero ι g l ω := fun ω ω' e => by
  rw [evalE11, evalE11]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩
/-- 素幂滤过中传递LocU条件 -/
theorem zModGt6 {R:Type} [CommRing R] [Fintype R] {E:σ → MSS → R} (hE:LocU fun ω α => E α ω)
    {M:Matrix σ σ R} (hM:IsUnit M):LocU fun ω α => degNeEval (M α) E ω :=
  hE.comp (cardEqSubtype M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
/-- 化简得LocU (pairV (E a) (E b)) -/
theorem coordGt2 {R:Type} [AddCommGroup R] [Fintype R] {E:σ → MSS → R} (hE:LocU fun ω α => E α ω) {a b:σ}
    (hab:a ≠ b):LocU (pairV (E a) (E b)) :=
  hE.comp (cardEqSubtype ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)
/-- 要求SmoothDiff含eqvRefl及flat -/
structure SmoothDiff (x:PPF W (j+1)) (m:ℝ):Prop where
  eqvRefl:CtrEqv x
  flat:Le x x
  succHG:Le x (entF W)
  unit: ∀ (β:(ZMod (p^(j+1)))ˣ) E, LocU E → x (fun ω => β*E ω) = x E
  mass: ∀ E, LocU E → cPair (entF W E) (x E) = m
/-- 由boxSum构造V -/
def V (ι:ℕ ↪ ℕ) (x:PPF W (j+1)) (g:stabPow p j) (s:Finset ℕ):W.M.F := boxSum s fun l => x (vEqZero ι g l)
variable {x y:PPF W (j+1)} {m:ℝ}
/-- 将数乘写作V值 -/
theorem matZEqMul2 (hx:Eqv x) (g':stabPow p j):stabRenaming _ ι g' • V ι x g s = V ι x (g'*g) s := by
  rw [V, span2]
  exact spanE fun l _ => by rw [hx _ _ (memMod ι g l), locEqMul]
/-- 验证素幂滤过的RenamingDisjoint -/
theorem rangeRange (hx:Eqv x) (hg:stabGL.ActsBelow g d):RenamingDisjoint (coordIndices (p^(j+1)) ι d) (V ι x g (Finset.range d)) :=
  (clA _).1.spanA fun l hl =>
    (hx.evalEqU (memMod ι g l)).renamingZ (dependsIm ι (hg.2 l (Finset.mem_range.1 hl)))
variable [W.IsDense]
/-- 构造SmoothDiff所需见证 -/
theorem leSucc {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G) :
    SmoothDiff (G.up (j+1)) (j*winMass η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.matGtBase h j.le_succ
  ⟨a, b, c, d, e⟩
/-- 选取𝒦满足SmulInfixl -/
theorem isFinGtIndicator (hx:CtrEqv x) {E:σ → MSS → ZMod (p^(j+1))} (hE:LocU fun ω α => E α ω) :
    ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolar y :=
  let ⟨one, ind⟩ := iffIndep.1 hE
  matCondMem ind fun α => ⟨hx.isCentered _ (one α), hx.eqv.evalEqU (one α)⟩
/-- 核对degNeEval对boxSum的影响 -/
theorem span76 (hx:SmoothDiff x m) {E:σ → MSS → ZMod (p^(j+1))} (hE:LocU fun ω α => E α ω)
    {M:Matrix σ σ (ZMod (p^(j+1)))} (hM:IsUnit M) :
    (boxSum Finset.univ fun α => x (degNeEval (M α) E)) = boxSum Finset.univ fun α => x (E α) := by
  let P:Matrix σ σ (ZMod (p^(j+1))) → Prop := fun M =>
    IsUnit M ∧ (boxSum Finset.univ fun α => x (degNeEval (M α) E)) = boxSum Finset.univ fun α => x (E α)
  have add: ∀ (n:ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a+(n:ZMod (p^(j+1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit':IsUnit (M.updateRow a (M a+(n:ZMod (p^(j+1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := isFinGtIndicator hx.eqvRefl (zModGt6 hE unit)
    obtain ⟨set5, hMemEqvRefl, mem', -⟩ := isFinGtIndicator hx.eqvRefl (zModGt6 hE unit')
    have row:degNeEval (M a+(n:ZMod (p^(j+1))) • M b) E = fun ω => degNeEval (M a) E ω+n • degNeEval (M b) E ω := by
      funext ω
      simp [degNeEval, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.span6 hab mem, hMemEqvRefl.span6 hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.valLeSz hx.eqvRefl.eqv hx.eqvRefl.eqv n (coordGt2 (zModGt6 hE unit) hab)]
    refine congrArg _ (spanE fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (zIsUnit ∅ P ⟨isUnit_one, spanE fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [degNeEval, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (spanE fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((iffIndep.1 (zModGt6 hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [degNeEval, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]
/-- 选取𝒦满足SmulInfixl -/
theorem matMem3 (hx:CtrEqv x) (ι:ℕ ↪ ℕ) (g:stabPow p j) (s:Finset ℕ) :
    ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ (∀ l ∈ s, x (vEqZero ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolar y :=
  (isFinGtIndicator hx (embSubtyGt ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩
/-- 逐点得V ι x g s=V ι x g' s' -/
theorem rowFlatEq (hx:SmoothDiff x m)
    (e:Submodule.span (ZMod (p^(j+1))) (column g '' s) = Submodule.span (ZMod (p^(j+1))) (column g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have:Fact (1 < p^(j+1)) := ⟨logLeLog p j⟩
  obtain ⟨i, M, hM, row⟩ := isUnitEqFinsupp e
  obtain ⟨𝒦, flat, mem, -⟩ := matMem3 hx.eqvRefl ι g s
  obtain ⟨set5, hMemEqvRefl, mem', -⟩ := matMem3 hx.eqvRefl ι g' s'
  have left:V ι x g s = boxSum Finset.univ fun α:s => x (vEqZero ι g α) :=
    flat.span28 mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => cPair z (x (vEqZero ι g l))).symm
  have right:V ι x g' s' = boxSum Finset.univ fun α:s => x (vEqZero ι g' (i α)) :=
    hMemEqvRefl.span28 mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => cPair z (x (vEqZero ι g' l))).symm.trans
        (i.sum_comp fun α => cPair z (x (vEqZero ι g' α))).symm
  rw [left, right, ← span76 hx (embSubtyGt ι g s) hM]
  refine spanE fun α _ => congrArg x (funext fun ω => ?_)
  rw [vEqZero, column, row, evalE11, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl
/-- 1换成g不改变V -/
theorem rangeE22 (hx:SmoothDiff x m) (hg:stabGL.ActsBelow g d):V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  rowFlatEq hx (smId89 hg).symm
/-- 推出IsPolar (V ι x g s) -/
theorem matH16 (hx:CtrEqv x):IsPolar (V ι x g s) :=
  let ⟨_, flat, mem, top2⟩ := matMem3 hx ι g s
  top2 _ (flat.spanMemL mem)
/-- 推出V ι x g s∈rkRange W ι g -/
theorem spanMem (hx:Eqv x):V ι x g s ∈ rkRange W ι g :=
  evalIffSmul3.spanA fun l _ => zMem6 (hx.evalEqU (memMod ι g l))
/-- 比较cPair第1个输入 -/
theorem mat223 (hx:CtrEqv x) {i:ℕ} (hi:i ∈ s) {u:W.M.F} (hu:StabFix (vEqZero ι g i) u) :
    cPair (V ι x g s) u = cPair (x (vEqZero ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := matMem3 hx ι g s
  have split:V ι x g s = (APF.RMA.box (V ι x g (s.erase i)) (x (vEqZero ι g i))) := by
    rw [boxMidEqL, V, V, ← span4 (u := fun l => x (vEqZero ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind:Indep (fun ω (l:s.erase i) => vEqZero ι g l ω) (vEqZero ι g i) :=
    (indepGt10 ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix:StabFix (fun ω (l:s.erase i) => vEqZero ι g l ω) (V ι x g (s.erase i)) :=
    (smMatCl _).1.spanA fun l hl => (hx.eqv.evalEqU (memMod ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (dist2 ind (x' := 0) (matH16 hx) (fun _ _ => (matEqZero2 _).le) (by simpa using matH16 hx) fix
    (smMatCl _).1.zero (hx.eqv.evalEqU (memMod ι g i)) hu).2.1
  rw [split, ← xIdL u, this, matEqZero, zero_add, xIdL]
/-- 逐项，将cPair化为积 -/
theorem matEqSum2 (hx:SmoothDiff x m) {β:ℕ →₀ ℝ} (hβ:β.support ⊆ s) :
    cPair (V ι x g s) (AddIsFm W ι g β) = (β.sum fun _ b => b)*m := by
  rw [(sumGt ι g β).lowE _ (spanMem hx.eqvRefl.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(coordMod ι g l).top, mat223 hx.eqvRefl (hβ hl) (smMat3 (memMod ι g l).1), matE,
    hx.mass _ (memMod ι g l)]
/-- 改写求AddIsFm的值 -/
theorem finsupp46:AddIsFm W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (entF W) g s := by
  refine (sumGt ι g _).isomorphicA (CharZero2.spanA evalIffSmul3 fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := sumGt (W := W) ι g (Finsupp.single l (1:ℝ≥0))
  rwa [finsupp15, one_smul] at this
/-- 分情形证box与boxSum换序 -/
theorem span45 (hx:CtrEqv x) (hy:CtrEqv y) {A B:ℕ → MSS → ZMod (p^(j+1))}
    (h:LocU (pairV (fun ω (l:s) => A l ω) fun ω (l:s) => B l ω)) :
    (APF.RMA.box (boxSum s fun l => x (A l)) (boxSum s fun l => y (B l))) = boxSum s fun l => (APF.RMA.box (x (A l)) (y (B l))) := by
  have sum:LocU fun ω (α:s ⊕ s) => Sum.elim (fun l:s => A l) (fun l:s => B l) α ω := by
    convert h.comp (uniqueSymmApply (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := iffIndep.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := matCondMem ind (x := Sum.elim (fun l:s => x (A l)) fun l:s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.isCentered _ (one (.inl l)), hx.eqv.evalEqU (one (.inl l))⟩, ⟨hy.isCentered _ (one (.inr l)), hy.eqv.evalEqU (one (.inr l))⟩])
  exact (flat.span5 (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm
/-- 化简证整理box中的数乘项 -/
theorem range37 (hx:SmoothDiff x m) {τ:MixRen} (hτ:RenamingBoth (p^(j+1)) (Finset.range d) τ) :
    (APF.RMA.box (τ • V evenEmb x 1 (Finset.range d)) (entF W (smSz (coordIndices (p^(j+1)) evenEmb d)))) =
      (APF.RMA.box (V smMod4 x 1 (Finset.range d)) (entF W (smSz (coordIndices (p^(j+1)) evenEmb d)))) := by
  have one:stabGL.ActsBelow (1:stabPow p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co: ∀ ι l, vEqZero ι (1:stabPow p j) l = coordVar _ (ι l) := finsuppEqCoord
  have valSr122 := smHA (coordGt4 (logLeLog p j) (Finset.range d))
  have exMatFull:τ • V evenEmb x 1 (Finset.range d) =
      boxSum (Finset.range d) fun l => x fun ω => coordVar _ (smMod4 l) ω+coordVar _ (evenEmb l) ω := by
    rw [V, span2]
    refine spanE fun l hl => ?_
    rw [hx.eqvRefl.eqv _ _ (memMod evenEmb 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [exMatFull, ← (rangeEqSz one).1, finsupp46, V, V]
  simp only [co]
  rw [span45 (A := fun l => coordVar _ (smMod4 l)) hx.eqvRefl sm64 valSr122,
    span45 (A := fun l ω => coordVar _ (smMod4 l) ω+coordVar _ (evenEmb l) ω) hx.eqvRefl sm64 (updateGt valSr122)]
  refine spanE fun l _ => hx.succHG _ _ ?_
  exact coordGt2 (coordGt (logLeLog p j) ⟨![smMod4 l, evenEmb l], by simp [Function.Injective, Fin.forall_fin_two,
    bothNe, (bothNe l l).symm]⟩) (zero_ne_one' (Fin 2))
end APF.ResGeo.RenamingSubset
end
end

/- P.M57842 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.RenamingSubset
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {g g':stabPow p j} {d:ℕ} {β β':ℕ →₀ ℝ} {u u':W.M.F}
/-- 用数乘刻画RangeTop d g β u -/
theorem iffIm:RangeTop d g β u ↔ SmDepends3 p j u ∧
    RMA.BindD (entF W (smSz (coordIndices (p^(j+1)) evenEmb d))) (negFil W (coordIndices (p^(j+1)) evenEmb d)) u ∧
    ∀ σ, RenamingBoth (p^(j+1)) (Finset.range d) σ → σ • (APF.RMA.box u (AddIsFm W smMod4 g β)) = (APF.RMA.box u (AddIsFm W smMod4 g β)) := by
  simp only [RangeTop, rangeIff7]
  exact and_congr_right fun _ => and_congr_left' ((smSz3 _).sEqStep u)
/-- 选取I满足RenamingDisjoint -/
theorem powNotI {τ:Type} {s:Finset τ} {z:τ → W.M.F} (h: ∀ i ∈ s, SmDepends3 p j (z i)) :
    ∃ I, (∀ i ∈ s, RenamingDisjoint I (z i)) ∧ ∀ l, coordIdx (p^(j+1)) (smMod4 l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩
omit [Fact p.Prime] in
/-- 由单调性证明sgRange -/
theorem sgRange (g:stabPow p j) (β:ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, stabGL.ActsBelow g d ∧ β.support ⊆ Finset.range d :=
  (stabGL.atTopSg g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))
/-- 由单调性传递RangeTop条件 -/
theorem matZMod17 (hg:stabGL.ActsBelow g d) (hβ:β.support ⊆ Finset.range d) (hg':stabGL.ActsBelow g' d) (hu:RangeTop d g β u) :
    RangeTop d (g'*g) β (stabRenaming _ evenEmb g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffIm.1 hu
  have suppAlg := renamingMod evenEmb (logLeLog p j) hg'
  refine iffIm.2 ⟨⟨I ∪ coordIndices _ evenEmb d, (on.mono Finset.subset_union_left).renaming
    (suppAlg.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (disjointRightNotMem d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [RMA.BindD, ← mat11 (stabRenaming _ evenEmb g'), ← mat11 (stabRenaming _ evenEmb g') u, (smSzId4 suppAlg).1, (smSzId4 suppAlg).2] at par
  · have both:(APF.RMA.box (stabRenaming _ evenEmb g' • u) (AddIsFm W smMod4 (g'*g) β)) =
        (stabRenaming _ evenEmb g'*stabRenaming _ smMod4 g') • (APF.RMA.box u (AddIsFm W smMod4 g β)) := by
      have supp:RenamingDisjoint (coordIndices (p^(j+1)) smMod4 d) (AddIsFm W smMod4 (g'*g) β) := matZEqMul (W := W) g' ▸
        (rangeIm4 hg hβ).renaming (renamingMod smMod4 (logLeLog p j) hg')
      rw [isoWithEq, mul_smul, mul_smul, matEqZ on off, matZEqMul, supp _ _ suppAlg (disjoint7 d d).symm]
    rw [both, ← mul_smul, hσ.spec2 (logLeLog p j) hg', mul_smul, fix σ hσ]
variable [W.IsDense]
/-- 推出u∈rkRange W smMod4 g -/
theorem uMem9 (h:SmDepends3 p j u) (g:stabPow p j):u ∈ rkRange W smMod4 g :=
  let ⟨_, on, off⟩ := h
  zMem5 on off g
/-- 验证素幂滤过的RMA.BindD -/
theorem submSize14 {I J:Finset MAI} (h:RenamingDisjoint I u) (hd:Disjoint J I) :
    RMA.BindD (entF W (smSz J)) (negFil W J) u :=
  ((smSz3 J).sEqStep u).1 fun t => smSz5 (h.exMvPEval hd t)
/-- 推出RangeTop d g β u -/
theorem comapSg (h:RenamingDisjoint (coordIndices (p^(j+1)) evenEmb d) u)
    (fix: ∀ σ, RenamingBoth (p^(j+1)) (Finset.range d) σ → σ • (APF.RMA.box u (AddIsFm W smMod4 g β)) = (APF.RMA.box u (AddIsFm W smMod4 g β))) :
    RangeTop d g β u :=
  iffIm.2 ⟨⟨_, h, disjointRightNotMem d⟩, ((smSz3 _).sEqStep u).1 h.comapBdL, fix⟩
/-- 用积控制cPair -/
theorem matLeSum {x:PPF W (j+1)} {m:ℝ} (hx:SmoothDiff x m) (hg:stabGL.ActsBelow g d) (hβ:β.support ⊆ Finset.range d)
    (hu:RangeTop d g β u):cPair (V evenEmb x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b)*m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffIm.1 hu
  obtain ⟨σ, hσ⟩ := exDependsCoord (logLeLog p j) (Finset.range d)
  have level := sumGt (W := W) smMod4 g β
  have comapBd := zMem5 on off g
  have hSmEqSmul:RenamingDisjoint (coordIndices _ evenEmb d) (V evenEmb x 1 (Finset.range d)) := rangeE22 hx hg ▸ rangeRange hx.eqvRefl.eqv hg
  have hRangeImageEqEqvRefl:RenamingDisjoint (coordIndices _ smMod4 d) (V smMod4 x g (Finset.range d)) := rangeRange hx.eqvRefl.eqv hg
  have hRangeIm2 := rangeIm4 (W := W) (ι := smMod4) hg hβ
  have h₁:cPair (V evenEmb x 1 (Finset.range d)) u = cPair (σ • V evenEmb x 1 (Finset.range d)) (APF.RMA.box u (AddIsFm W smMod4 g β)) := by
    rw [← fix σ hσ, mat11, level.matBd comapBd (zMem5 hSmEqSmul (disjointRightNotMem d) g),
      matEqZero6 (disjoint7 d d) (matH16 hx.eqvRefl) hSmEqSmul hRangeIm2, add_zero]
  have h₂ := matBd (APF.RMA.box u (AddIsFm W smMod4 g β)) (σ • V evenEmb x 1 (Finset.range d)) (entF W (smSz (coordIndices (p^(j+1)) evenEmb d)))
  rw [range37 hx hσ, rangeE22 (ι := smMod4) hx hg, RMA.BindD.matBd (smSz3 _) (submSize14 hRangeImageEqEqvRefl (disjoint7 d d))
    (par.box (smSz3 _) (submSize14 hRangeIm2 (disjoint7 d d)))] at h₂
  have h₃:cPair (V smMod4 x g (Finset.range d)) (APF.RMA.box u (AddIsFm W smMod4 g β)) = (β.sum fun _ b => b)*m := by
    rw [level.matBd comapBd (spanMem hx.eqvRefl.eqv), matEqZero6 (disjointA off d).symm (matH16 hx.eqvRefl) hRangeImageEqEqvRefl on, zero_add,
      matEqSum2 hx hβ]
  rw [h₁, ← h₃, matE, matE (V smMod4 x g _)]
  linarith
/-- 由单调性传递RangeTop条件 -/
theorem offPar (hu:RangeTop d g β u) (hu':RangeTop d g β' u'):RangeTop d g (β+β') (APF.RMA.box u u') := by
  obtain ⟨off, par, fix⟩ := iffIm.1 hu
  obtain ⟨hSdiffSubset, par', fix'⟩ := iffIm.1 hu'
  refine iffIm.2 ⟨?_, par.box (smSz3 _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', hcovA, hI'⟩ := hSdiffSubset
    exact ⟨I ∪ I', (clA _).1.box _ (on.mono Finset.subset_union_left) _ (hcovA.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [add125, ← (sumGt smMod4 g β).shiftElimEq evalIffSmul3 (sumGt smMod4 g β') (uMem9 off g)
      (uMem9 hSdiffSubset g), isoWithEq, fix σ hσ, fix' σ hσ]
/-- 改写传递RangeTop条件 -/
theorem offPar3 (hu:RangeTop d g β u) (c:ℝ≥0):RangeTop d g ((c:ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffIm.1 hu
  refine iffIm.2 ⟨⟨I, (clA I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [sumGtIsomorphicEq, ← boxE, smul_comm, fix σ hσ]
/-- 推出RangeTop d g β (grpOver z N) -/
theorem grpOver_5 {z:ℕ → W.M.F} {N:ℕ} (off: ∀ i, SmDepends3 p j (z i)) (hz: ∀ i ≤ N, RangeTop d g β (z i)) :
    RangeTop d g β (grpOver z N) := by
  have mem := fun (z:ℕ → W.M.F) {𝒦} (h:BoxSum 𝒦 ∧ IsClosed 𝒦) => (grpOverMem z N).2.2.2 𝒦 (h.1.projSmul h.2)
  obtain ⟨I, on, hI⟩ := powNotI (s := Finset.Iic N) fun i _ => off i
  refine iffIm.2 ⟨⟨I, mem z (clA I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (grpOverMem z N).2.2.2 _ (clProj (smSz3 _)) fun i hi => (iffIm.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(sumGt smMod4 g β).grpOver13 fun i => uMem9 (off i) g]
  exact mem _ (cl2 {σ}) (fun i hi _ e => e ▸ (iffIm.1 (hz i hi)).2.2 σ hσ) σ rfl
/-- 验证积满足CharZero2 -/
theorem sumGt3 {τ:Type} (ι:ℕ ↪ ℕ) (g:stabPow p j) (C:Finset τ) (β:τ → ℕ →₀ ℝ) :
    CharZero2 (rkRange W ι g) (AddIsFm W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b*cPair z ((matMod ι g l).top W) :=
  (sumGt ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
set_option maxHeartbeats 800000 in
/-- 改写证求和保持RangeTop -/
theorem sumMem8 {C:Finset (OnePoint (ZMod p))} {β:OnePoint (ZMod p) → ℕ →₀ ℝ} {z:OnePoint (ZMod p) → W.M.F}
    (hz: ∀ v ∈ C, RangeTop d g (β v) (z v)) (s):RangeTop d g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  obtain ⟨I, on, hI⟩ := powNotI fun v hvAux => (hz v hvAux).1
  refine iffIm.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (card13 (M := W.M) (p := p) (C := C) (z := z) (s := s) (smSz3 (W := W) _) fun v hvAux => (iffIm.1 (hz v hvAux)).2.1).1, fun σ hσ => ?_⟩
  · rw [actSmGt]
    exact memInvFunEq fun v hvAux => on v hvAux a I' ha hd
  · rw [← card18 evalIffSmul3 (fun v hvAux => zMem5 (on v hvAux) hI g) (fun v => sumGt smMod4 g (β v))
      (sumGt3 smMod4 g C β), actSmGt]
    exact memInvFunEq fun v hvAux => (iffIm.1 (hz v hvAux)).2.2 σ hσ
/-- 改写得RangeTop d g 0 u -/
theorem offSmSz (h:SmDepends p j u):RangeTop d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine iffIm.2 ⟨⟨I, on, fun l => off _⟩, submSize14 on (disjointA (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [valEqZero109, boxEqTop]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := bothIff.1 hn <;> exact off _
/-- 用hle推出RangeTop -/
theorem finsuppEqMat (hg:stabGL.ActsBelow g d) {i:ℕ} (hi:i < d) {x:PPF W (j+1)} (hx:Eqv x) {ϱ:ℝ≥0}
    (hle:Le x fun E => ϱ • entF W E):RangeTop d g (Finsupp.single i ϱ) (x (vEqZero evenEmb g i)) := by
  have hOff_2 := dependsIm evenEmb (hg.2 i hi)
  have valE2:LocU (pairV (vEqZero evenEmb g i) (vEqZero smMod4 g i)) := indepIff.2 ⟨memMod evenEmb g i, memMod smMod4 g i,
    indepA hOff_2 (dependsIm smMod4 (hg.2 i hi)) (disjoint7 d d)⟩
  refine comapSg ((hx.evalEqU (memMod evenEmb g i)).renamingZ hOff_2) fun σ hσ => ?_
  rw [finsupp15, isoWithEq, hx _ _ (memMod evenEmb g i), smul_comm, locE _ (memMod smMod4 g i).1,
    hσ.add127 (hg.2 i hi), hσ.sumEq (hg.2 i hi)]
  exact hle _ _ valE2
/-- 用finsuppEqMat推出RangeTop -/
theorem offPar2 (hg:stabGL.ActsBelow g d) (hβ:β.support ⊆ Finset.range d):RangeTop d g β (AddIsFm W evenEmb g β) := by
  have add: ∀ a b, RangeTop d g a (AddIsFm W evenEmb g a) → RangeTop d g b (AddIsFm W evenEmb g b) →
      RangeTop d g (a+b) (AddIsFm W evenEmb g (a+b)) := fun a b ha hb => add125 (W := W) ▸ offPar ha hb
  have zero:RangeTop d g 0 (AddIsFm W evenEmb g 0) :=
    offSmSz ⟨∅, fun a _ _ _ => by rw [valEqZero109, valEqZero4], fun _ => Finset.notMem_empty _⟩
  have pos: ∀ l < d, ∀ c:ℝ≥0, RangeTop d g (Finsupp.single l c) (AddIsFm W evenEmb g (Finsupp.single l c)) := fun l hl c => by
    rw [finsupp15]
    exact finsuppEqMat hg hl (x := fun E => c • entF W E) (fun a E hE => by rw [smul_comm, locE a hE.1]) (sm68.smul c)
  have neg:RangeTop d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (AddIsFm W evenEmb g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(rangeEqSz hg).2]
    refine comapSg (by simpa [InrD.sr3, InrD.exAlgClos, InrD.cardLeMul] using (InrD.cardLeMul _).srTop.2) fun σ hσ => ?_
    rw [(rangeEqSz hg).2, ← union2 (disjoint7 d d)]
    exact (smSzId4 hσ.1).2
  obtain ⟨c, hc⟩: ∃ c:ℝ≥0, ∀ l, 0 ≤ β l+c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split:β = ∑ l ∈ Finset.range d, Finsupp.single l (β l+c) +
      (c:ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => RangeTop d g a (AddIsFm W evenEmb g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (sumGtIsomorphicEq (W := W) c ▸ offPar3 neg c)
end APF.ResGeo.RenamingSubset
end
end

/- P.M81284 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
/-- 推出dist (f x) (f y)=dist x y -/
private theorem distOnClosure {X Y : Type} [MetricSpace X] [MetricSpace Y] {D : Set X} {f : X → Y}
    (hf : Continuous f) {x y : X} (hx : x ∈ closure D) (hy : y ∈ closure D)
    (h : ∀ a ∈ D, ∀ b ∈ D, dist (f a) (f b) = dist a b) : dist (f x) (f y) = dist x y := by
  have hc : IsClosed {q : X × X | dist (f q.1) (f q.2) = dist q.1 q.2} :=
    isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd)) continuous_dist
  exact closure_minimal (s := D ×ˢ D) (fun q hq => h _ hq.1 _ hq.2) hc (closure_prod_eq.ge (Set.mk_mem_prod hx hy))
open RMA CAT0 RenamingSubset
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 验证素幂滤过的LocU -/
theorem smModGt (g:stabPow p j) {σ:Type} [Fintype σ] [DecidableEq σ] (i:σ ↪ ℕ) :
    LocU fun ω α => evenFm (column g (i α)) ω := coordGtLocGt evenEmb g i
/-- 核验素幂滤过中的matMod -/
theorem smRk2 (g:stabPow p j) (l:ℕ):(matMod evenEmb g l).Is (evenFm (column g l)) := coordMod evenEmb g l
/-- 素幂滤过中有LocU (evenFm a) -/
theorem smZMod15 {a:VecPow p j} (h:reduceP a ≠ 0):LocU (evenFm a) :=
  (iffIndep.1 (finsuppFinGt evenEmb (fun _:Unit => a) (linearIndependent_unique_iff.2 h))).1 ()
variable [W.IsDense] {D:DigMod W} {η l:ℝ} (h:WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
include h hG
/-- 核对colBoxSum的等式 -/
theorem leModEq (g g':stabPow p j) (s s':Finset ℕ)
    (e:Submodule.span (ZMod (p^(j+1))) (column g '' s) = Submodule.span (ZMod (p^(j+1))) (column g' '' s')) :
    colBoxSum G g s = colBoxSum G g' s' := rowFlatEq (leSucc h hG) e
/-- 改写证最终满足smul条件 -/
theorem sgEqRenaming (g:stabPow p j): ∀ᶠ d in atTop, (stabAct W j).smul g (coordSum G d) = coordSum G d ∧ coordSum G d = colBoxSum G g (Finset.range d) :=
  (stabGL.atTopSg g).mono fun d hd => have range := rangeE22 (ι := evenEmb) (leSucc h hG) hd
    ⟨(sgEqMod g _).trans ((matZEqMul2 (leSucc h hG).eqvRefl.eqv g).trans (by rw [mul_one]; exact range.symm)), range⟩
/-- 将cPair化为积 -/
private theorem matEqSum13 {d:ℕ} {g:stabPow p j} (hg:stabGL.ActsBelow g d) {β:ℕ →₀ ℝ} (hβ:β.support ⊆ Finset.range d) :
    cPair (coordSum G d) (AddIsFm W evenEmb g β) = (β.sum fun _ b => b)*(j*winMass η) :=
  (congrArg (cPair · _) (rangeE22 (leSucc h hG) hg)).trans (matEqSum2 (leSucc h hG) hβ)
/-- 由单调性证最终满足积条件 -/
theorem matEqSum5 (g:stabPow p j) (β:ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, cPair (coordSum G d) (AddIsFm W evenEmb g β) = (β.sum fun _ b => b)*(j*winMass η) :=
  (sgRange g β).mono fun _ hd => matEqSum13 h hG hd.1 hd.2
/-- 比较cPair第2参数的影响 -/
theorem matBd32 {d:ℕ} {g:stabPow p j} (hg:stabGL.ActsBelow g d) {β:ℕ →₀ ℝ} (hβ:β.support ⊆ Finset.range d) {u:W.M.F}
    (hu:RangeTop d g β u):cPair (coordSum G d) u ≤ cPair (coordSum G d) (AddIsFm W evenEmb g β) :=
  (matLeSum (leSucc h hG) hg hβ hu).trans_eq (matEqSum13 h hG hg hβ).symm
/-- 逐项，把配对展开为求和 -/
private theorem mat204 {d:ℕ} {g:stabPow p j} (hg:stabGL.ActsBelow g d) {τ:Type} (C:Finset τ) (β:τ → ℕ →₀ ℝ) :
    cPair (coordSum G d) (AddIsFm W evenEmb g (∑ v ∈ C, β v)) = ∑ v ∈ C, cPair (coordSum G d) (AddIsFm W evenEmb g (β v)) := by
  have comapBd:coordSum G d ∈ rkRange W evenEmb g :=
    Set.mem_of_eq_of_mem (rangeE22 (leSucc h hG) hg) (spanMem (leSucc h hG).eqvRefl.eqv)
  rw [(sumGt3 evenEmb g C β).lowE _ comapBd]
  exact Finset.sum_congr rfl fun v _ => ((sumGt evenEmb g (β v)).lowE _ comapBd).symm
/-- 改写证RangeTop对和的封闭性 -/
theorem offPar {d:ℕ} {g:stabPow p j} (hg:stabGL.ActsBelow g d) {β β':ℕ →₀ ℝ} (hβ:β.support ⊆ Finset.range d)
    (hβ':β'.support ⊆ Finset.range d) {u u':W.M.F} (hu:RangeTop d g β u) (hu':RangeTop d g β' u')
    (e:cPair (coordSum G d) u = cPair (coordSum G d) (AddIsFm W evenEmb g β)) (e':cPair (coordSum G d) u' = cPair (coordSum G d) (AddIsFm W evenEmb g β')) :
    RangeTop d g (β+β') (APF.RMA.box u u') ∧ cPair (coordSum G d) (APF.RMA.box u u') = cPair (coordSum G d) (AddIsFm W evenEmb g (β+β')) ∧
      cPair (coordSum G d) (APF.RMA.box u u') = cPair (coordSum G d) u+cPair (coordSum G d) u' := by
  have supp:(β+β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have upper := matBd32 h hG hg supp (RenamingSubset.offPar hu hu')
  have lower := matBd (coordSum G d) u u'
  have add:cPair (coordSum G d) (AddIsFm W evenEmb g (β+β')) = cPair (coordSum G d) u+cPair (coordSum G d) u' := by
    rw [e, e', matEqSum13 h hG hg supp, matEqSum13 h hG hg hβ, matEqSum13 h hG hg hβ',
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  exact ⟨RenamingSubset.offPar hu hu', by linarith, by linarith⟩
omit h hG in
/-- 构造AtTopMat所需见证 -/
theorem monoPar (g:stabPow p j) (β:ℕ →₀ ℝ):AtTopMat G g β (AddIsFm W evenEmb g β) :=
  (sgRange g β).mono fun _ hd => ⟨offPar2 hd.1 hd.2, rfl⟩
/-- 由单调性得AtTopMat G g 0 y -/
theorem sgMono (g:stabPow p j) {y:W.M.F} (hy:SmDepends p j y):AtTopMat G g 0 y :=
  (stabGL.atTopSg g).mono fun d hd => ⟨offSmSz hy, by
    obtain ⟨I, on, off⟩ := hy
    have nice := leSucc h hG
    rw [valEqZero109, matEqZero]
    exact matEqZero6 (disjointA (fun l => off _) d).symm (matH16 nice.eqvRefl)
      ((rangeE22 nice hd).symm ▸ rangeRange nice.eqvRefl.eqv hd) on⟩
/-- 构造AtTopMat所需见证 -/
theorem finsuppSingle4 (g:stabPow p j) (i:ℕ) {x:PPF W (j+1)} (hx:Eqv x) {ϱ:ℝ≥0} (hle:Le x fun E => ϱ • entF W E)
    (hip: ∀ L, LocU L → cPair (x L) (G.up (j+1) L) = ϱ*(j*winMass η)) :
    AtTopMat G g (Finsupp.single i ϱ) (x (evenFm (column g i))) := by
  filter_upwards [sgRange g (Finsupp.single i ϱ), eventually_gt_atTop i] with d hd hi
  refine ⟨finsuppEqMat hd.1 hi hx hle, ?_⟩
  have nice := leSucc h hG
  rw [matEqSum13 h hG hd.1 hd.2, Finsupp.sum_single_index rfl, ← hip _ (memMod evenEmb g i), matE (x _),
    ← mat223 nice.eqvRefl (Finset.mem_range.2 hi) (hx.evalEqU (memMod evenEmb g i)), ← rangeE22 nice hd.1]
  rfl
/-- 验证β满足AtTopMat -/
theorem AtTopMat.box {g:stabPow p j} {β β'} {u u':W.M.F} (hu:AtTopMat G g β u) (hu':AtTopMat G g β' u') :
    AtTopMat G g (β+β') (APF.RMA.box u u') := by
  filter_upwards [hu, hu', sgRange g β, sgRange g β'] with d a a' b b'
  exact (offPar h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).imp_right And.left
omit h hG in
/-- 由单调性传递AtTopMat条件 -/
theorem AtTopMat.smul {g:stabPow p j} {β} {u:W.M.F} (hu:AtTopMat G g β u) (c:ℝ≥0):AtTopMat G g ((c:ℝ) • β) (c • u) :=
  hu.mono fun _ hd => ⟨offPar3 hd.1 c, by rw [sumGtIsomorphicEq, matE2, matE2, hd.2]⟩
/-- 推出AtTopMat G g β (grpOver u N) -/
theorem AtTopMat.mvPNeIsHom {g:stabPow p j} {β} {u:ℕ → W.M.F} (hu: ∀ i, AtTopMat G g β (u i)) (N:ℕ):AtTopMat G g β (grpOver u N) := by
  filter_upwards [(eventually_all_finset (Finset.range (N+1))).2 fun i _ => hu i, sgRange g β] with d a b
  have prec := grpOver_5 (fun i => (hu i).exists.choose_spec.1.1)
    fun i hi => (a i (Finset.mem_range_succ_iff.2 hi)).1
  refine ⟨prec, le_antisymm (matBd32 h hG b.1 b.2 prec) ?_⟩
  have lower := (grpOverMem u N).1 (coordSum G d)
  rw [Finset.sum_congr rfl fun i hi => (matE _ _).trans (a i hi).2, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_succ, mul_div_cancel_left₀ _ (by positivity)] at lower
  exact lower.trans_eq (matE _ _)
set_option maxHeartbeats 900000 in
/-- 逐项证求和保持AtTopMat -/
theorem AtTopMat.rHBd {g:stabPow p j} (C:Finset (OnePoint (ZMod p))) {β:OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z:OnePoint (ZMod p) → W.M.F} (hz: ∀ v ∈ C, AtTopMat G g (β v) (z v)) (s) :
    AtTopMat G g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  filter_upwards [(eventually_all_finset C).2 hz, sgRange g (∑ v ∈ C, β v)] with d a b
  have prec := sumMem8 (fun v hvAux => (a v hvAux).1) s
  refine ⟨prec, le_antisymm (matBd32 h hG b.1 b.2 prec) ?_⟩
  rw [mat204 h hG b.1, ← Finset.sum_congr rfl fun v hvAux => (a v hvAux).2]
  exact RenamingSubset.sumBd10 (M := W.M) (p := p) (C := C) (z := z) (s := s) (coordSum G d)
/-- 改写传递AtTopMat条件 -/
theorem AtTopMat.move {g:stabPow p j} {β} {u:W.M.F} (hu:AtTopMat G g β u) (g':stabPow p j) :
    AtTopMat G (g'*g) β (stabRenaming _ evenEmb g' • u) := by
  filter_upwards [hu, sgRange g β, stabGL.atTopSg g', sgEqRenaming h hG g'] with d a b hg' fix
  refine ⟨matZMod17 b.1 b.2 hg' a.1, ?_⟩
  rw [← matZEqMul, ← fix.1, sgEqMod, mat11, mat11, a.2]
omit [GsGeo.IsDense W] h hG in
/-- 化简得AtTopMat G g' β' u -/
theorem AtTopMat.congr {g g':stabPow p j} {β β'} {u:W.M.F} (hu:AtTopMat G g β u) (e:AddIsFm W evenEmb g β = AddIsFm W evenEmb g' β') :
    AtTopMat G g' β' u := by
  obtain ⟨d, b, b'⟩ := ((sgRange g β).and (sgRange g' β')).exists
  obtain ⟨τ, flip⟩ := exSgSg W j d
  have e':AddIsFm W smMod4 g β = AddIsFm W smMod4 g' β' := by rw [← flip g β b.1 b.2, e, flip g' β' b'.1 b'.2]
  simpa only [AtTopMat, RangeTop, e, e'] using hu
omit h hG in
/-- 逐点核对AddIsFm的等式 -/
theorem onesFinsuppEq (g g':stabPow p j) (s s':Finset ℕ)
    (e:Submodule.span (ZMod (p^(j+1))) (column g '' s) = Submodule.span (ZMod (p^(j+1))) (column g' '' s'))
    (ϱ:ℝ≥0) (β:ℕ →₀ ℝ) (β':ℕ →₀ ℝ) (hβ: ∀ i, β i = if i ∈ s then (ϱ:ℝ) else 0)
    (hβ': ∀ i, β' i = if i ∈ s' then (ϱ:ℝ) else 0):AddIsFm W evenEmb g β = AddIsFm W evenEmb g' β' := by
  have ones: ∀ {s:Finset ℕ} {β:ℕ →₀ ℝ}, (∀ i, β i = if i ∈ s then (ϱ:ℝ) else 0) →
      β = (ϱ:ℝ) • ∑ l ∈ s, Finsupp.single l 1 := fun hβ => Finsupp.ext fun i => by
    simp [hβ, Finsupp.single_apply]
  rw [ones hβ, ones hβ', sumGtIsomorphicEq, sumGtIsomorphicEq, finsupp22, finsupp22]
  refine congrArg _ (leBdEq (fun _ _ statement_eq_proof_type => funext fun i => evalMapGt ?_ _ _ statement_eq_proof_type)
    fun _ _ statement_eq_proof_type => funext fun i => evalMapGt ?_ _ _ statement_eq_proof_type)
  exacts [e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩, e ▸ Submodule.subset_span ⟨i, i.2, rfl⟩]
/-- 构造BoxSum所需见证 -/
theorem cl3 (g:stabPow p j):BoxSum (sub15 G g) ∧ IsClosed (sub15 G g) :=
  ⟨BoxSum.exCharZeroIsCl2 ⟨⟨0, valEqZero109 (W := W) ▸ monoPar g 0⟩, fun c _ ⟨_, hu⟩ => ⟨_, hu.smul c⟩,
    fun _ ⟨_, hu⟩ _ ⟨_, hu'⟩ => ⟨_, hu.box h hG hu'⟩⟩, isClosed_closure⟩
variable (T:DirectionalUL (stabAct W j) (coordSum G))
set_option maxHeartbeats 800000 in
/-- 构造dist所需见证 -/
theorem dist9 {g:stabPow p j} {u u':W.M.F} (hu:u ∈ sub15 G g) (hu':u' ∈ sub15 G g) :
    dist (T.embed.mapF u) (T.embed.mapF u') = dist u u' ∧ T.embed.mapF (APF.RMA.box u u') = (APF.RMA.box (T.embed.mapF u) (T.embed.mapF u')) ∧
      cPair (T.embed.mapF u) (T.embed.mapF u') = cPair u u' := by
  have norm: ∀ x, radius (T.embed.mapF x) = radius x := fun x => (L2F.mat18 _ _ _ x x).2
  have evalBd:LipschitzWith 1 T.embed.mapF := LipschitzWith.mk_one fun x y =>
    (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by
      have:cPair x y ≤ cPair (T.embed.mapF x) (T.embed.mapF y) := (L2F.mat18 _ _ _ x y).1
      rw [intIoi, intIoi, norm, norm]
      linarith)
  have cont := evalBd.continuous
  have iso:dist (T.embed.mapF u) (T.embed.mapF u') = dist u u' := by
    refine distOnClosure (D := {x | ∃ β, AtTopMat G g β x}) (f := T.embed.mapF) (by fun_prop) hu hu' ?_
    rintro x ⟨β, hx⟩ x' ⟨β', hx'⟩
    refine (T.dist27 ?_).1
    filter_upwards [hx, hx', sgRange g β, sgRange g β'] with d a a' b b'
    exact (offPar h hG b.1 b.2 b'.2 a.1 a'.1 a.2 a'.2).2.2
  exact ⟨iso, boxMidEq evalBd T.huMatEq iso, by rw [cPair, cPair, norm, norm, iso]⟩
/-- mapF与grpOver换序 -/
theorem grpOver4 {g:stabPow p j} {u:ℕ → W.M.F} (hu: ∀ i, u i ∈ sub15 G g) (N:ℕ) :
    T.embed.mapF (grpOver u N) = grpOver (fun i => T.embed.mapF (u i)) N :=
  grpOver6 ((cl3 h hG g).1.projSmul isClosed_closure) (fun _ hx _ hy => (dist9 h hG T hx hy).1) hu N
/-- 逐项证mapF与fibZMod换序 -/
theorem labEqCard {g:stabPow p j} (C:Finset (OnePoint (ZMod p))) {β:OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z:OnePoint (ZMod p) → W.M.F} (hz: ∀ v ∈ C, AtTopMat G g (β v) (z v)) (s) :
    T.embed.mapF (fibZMod p C z s) = fibZMod p C (fun v => T.embed.mapF (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [AtTopMat.rHBd h hG C hz s, (eventually_all_finset C).2 hz, stabGL.atTopSg g] with d a b hg
  rw [a.2, mat204 h hG hg, Finset.sum_congr rfl fun v hvAux => (b v hvAux).2]
end APF.ResGeo
end
end

/- P.M53186 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ}
/-- 由boxSum构造adaptedSum -/
def adaptedSum (G:PPF W j) (g:stabPow p j) (s:Finset ℕ) (d:ℕ):W.M.F :=
  boxSum (Finset.range d) fun l => if l ∈ s then lowExt G (evenFm (column g l)) else G.up (j+1) (evenFm (column g l))
/-- 验证素幂滤过的stabGL.ActsBelow -/
def IsAdaptedBasis (g:stabPow p j) (s:Finset ℕ) (d:ℕ) (BsA:Submodule (ZMod p) (FpSpace p)):Prop :=
  stabGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧ BsA = Submodule.span (ZMod p) ((fun l => reduceP (column g l)) '' s)
open Classical in
/-- 按条件分段定义spFil -/
def spFil (G:PPF W j) (BsA:Submodule (ZMod p) (FpSpace p)) (d:ℕ):W.M.F :=
  if h: ∃ valLtIsAlg:stabPow p j × Finset ℕ, IsAdaptedBasis valLtIsAlg.1 valLtIsAlg.2 d BsA then adaptedSum G h.choose.1 h.choose.2 d else 0
/-- 通过supported构造coordSp -/
def coordSp (p d:ℕ) [Fact p.Prime]:Submodule (ZMod p) (FpSpace p) := Finsupp.supported _ _ (Finset.range d:Set ℕ)
/-- 由spFil构造Vf -/
def Vf (G:PPF W j) (d:ℕ):W.M.F := spFil G (coordSp p d) d
/-- 由APF.RMA.box构造hypCorrection -/
def hypCorrection (D:DigMod W) (η l:ℝ) (g:stabPow p j) (d:ℕ):W.M.F :=
  (APF.RMA.box (boxSum (Finset.range d) (fun i => offDigits D η l j (evenFm (column g i)))) (negFil W (coordIndices (p^(j+1)) evenEmb d)))
/-- 由APF.RMA.box构造hypFiltAt -/
def hypFiltAt (D:DigMod W) (η l:ℝ) (G:PPF W j) (g:stabPow p j) (φ:FpDual p) (d:ℕ):W.M.F :=
  (APF.RMA.box (spFil G (LinearMap.ker φ ⊓ coordSp p d) d) (hypCorrection D η l g d))
open Classical in
/-- 按条件分段定义hypFilt -/
def hypFilt (D:DigMod W) (η l:ℝ) (G:PPF W j) (φ:FpDual p):W.M.F :=
  if h: ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then hypFiltAt D η l G 1 φ h.choose else 0
end APF.ResGeo
end
end

/- P.M13429 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ:Type}
/-- 化简得boxSum ∅ u=0 -/
theorem spanEqZero (u:σ → X):boxSum ∅ u = 0 := by simp [boxSum]
/-- 改写得boxSum s u=boxSum s v -/
theorem spanE {s:Finset σ} {u v:σ → X} (h: ∀ i ∈ s, u i = v i):boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
/-- 素幂滤过中有BoxSum 𝒦 -/
theorem smulBox {𝒦:Set X} (h:SmulInfixl 𝒦):BoxSum 𝒦 := ⟨h.zero, h.smul, h.box⟩
/-- 把box嵌套改为右结合 -/
theorem elimBoxEq2 {𝒦:Set X} (h:SmulInfixl 𝒦) {a b c d:X} (ha:a ∈ 𝒦) (hb:b ∈ 𝒦) (hc:c ∈ 𝒦)
    (hd:d ∈ 𝒦):(APF.RMA.box (APF.RMA.box a b) (APF.RMA.box c d)) = (APF.RMA.box (APF.RMA.box a c) (APF.RMA.box b d)) := by
  rw [h.elimA ha hb (h.box _ hc _ hd), h.elimA ha hc (h.box _ hb _ hd), ← h.elimA hb hc hd, ← h.elimA hc hb hd,
    boxMidEqL b c]
/-- 对s归纳证box与boxSum换序 -/
theorem span5 {𝒦:Set X} (h:SmulInfixl 𝒦) {s:Finset σ} {u v:σ → X} (hu: ∀ i ∈ s, u i ∈ 𝒦)
    (hvAux: ∀ i ∈ s, v i ∈ 𝒦):(APF.RMA.box (boxSum s u) (boxSum s v)) = boxSum s fun i => (APF.RMA.box (u i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp []
  | insert a s ha ih =>
    have hu': ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv': ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => hvAux i (Finset.mem_insert_of_mem hi)
    rw [span4 h ha hu, span4 h ha hvAux, span4 h ha fun i hi => h.box _ (hu i hi) _ (hvAux i hi),
      ← ih hu' hv']
    exact elimBoxEq2 h (hu a (Finset.mem_insert_self a s)) ((smulBox h).spanA hu')
      (hvAux a (Finset.mem_insert_self a s)) ((smulBox h).spanA hv')
/-- 改写得grpOver u N=grpOver v N -/
theorem unfoldEqEq {u v:ℕ → X} {N:ℕ} (h: ∀ i ≤ N, u i = v i):grpOver u N = grpOver v N := by
  refine dist_le_zero.1 (((grpOverMem u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
/-- 化简得x=y -/
theorem xEqY {x y:X} (h:radius x ≤ radius y) (h':radius y^2 ≤ cPair x y):x = y := by
  simpa using wId (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone
section filterCl
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 把boxSum化为APF.RMA.box -/
theorem span14 {σ:Type} [DecidableEq σ] {a b:σ} (h:a ≠ b) (u:σ → M.F) :
    boxSum {a, b} u = (APF.RMA.box (u a) (u b)) := by
  have flat := smulBoxGe (u a) (u b)
  have ha:u a ∈ {y | ∃ s t:ℝ≥0, y = (APF.RMA.box (s • u a) (t • u b))} := ⟨1, 0, by simp⟩
  have hb:u b ∈ {y | ∃ s t:ℝ≥0, y = (APF.RMA.box (s • u a) (t • u b))} := ⟨0, 1, by simp⟩
  rw [span4 flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [boxSum]
/-- 把boxSum化为APF.RMA.box -/
theorem span6 (u:Fin 2 → M.F):boxSum Finset.univ u = (APF.RMA.box (u 0) (u 1)) :=
  span14 (a := 0) (b := 1) (by decide) u
/-- 拆配对并提取半径平方 -/
theorem mat121 (x y:M.F) (c:ℝ≥0):cPair x (APF.RMA.box (c • x) y) = c*radius x^2+cPair x y := by
  rw [(smulBoxGe x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, matE2, matEqPow]
/-- 用radius y₀^2控制和 -/
theorem powBd89 {Ξ:M.F} {x y:ℕ → M.F} {x₀ y₀:M.F} (hx:Tendsto (grpOver x) atTop (𝓝 x₀))
    (hy:Tendsto (grpOver y) atTop (𝓝 y₀))
    (h: ∀ N, ∃ fix5 finiteSet_5, L2F.IsOpp fix5 finiteSet_5 ∧ (∀ i ≤ N, L2F.stepCan fix5 finiteSet_5 (y i) ∧ IsAsymptotic fix5 (x i) (y i)) ∧
      asymptoticDist Ξ x₀ y₀ ≤ asymptoticDist fix5 x₀ y₀):radius x₀^2+asymptoticDist Ξ x₀ y₀^2 ≤ radius y₀^2 := by
  have disjointBiUnionLeftEq:Continuous (radius:M.F → ℝ) := by unfold radius; fun_prop
  have step: ∀ N, radius (grpOver x N)^2+(max (asymptoticDist Ξ x₀ y₀-dist x₀ (grpOver x N)-dist (grpOver y N) y₀) 0)^2 ≤
      radius (grpOver y N)^2 := fun N => by
    obtain ⟨fix5, finiteSet_5, topA, opTgt, le⟩ := h N
    have d3 := grpBd2 topA (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (opTgt _ (min_le_right i N)).1) (fun i => (opTgt _ (min_le_right i N)).2) N
    have cut: ∀ z:ℕ → M.F, grpOver (fun i => z (min i N)) N = grpOver z N := fun z =>
      unfoldEqEq fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := distMesBd fix5 x₀ (grpOver x N) y₀
    have t₂ := distMesBd fix5 (grpOver x N) (grpOver y N) y₀
    have l₁ := distLeDist fix5 x₀ (grpOver x N)
    have l₂ := distLeDist fix5 (grpOver y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact distMesNonneg _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((disjointBiUnionLeftEq.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((disjointBiUnionLeftEq.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (distMesNonneg _ _ _)] at lim
end filterCl
section Vars
variable {Γ Δ:Type} [Fintype Γ] [Fintype Δ]
/-- 选取g使moveVar g E=E' -/
theorem algNumsEqConj {E E':MSS → Γ} (h:LocU E) (h':LocU E'): ∃ g:MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
/-- 素幂滤过中有LocU (e∘E) -/
theorem smIndep {E:MSS → Γ} (h:LocU E) (e:Γ ≃ Δ):LocU (e ∘ E) := h.comp (uniqueSymmApply e)
/-- 素幂滤过中有Indep E E' -/
theorem indep6 {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):Indep E E' := (indepIff.1 h).2.2
/-- 素幂滤过中有LocU E -/
theorem smSmHA {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):LocU E := (indepIff.1 h).1
/-- 素幂滤过中有LocU E' -/
theorem submHASubm {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):LocU E' := (indepIff.1 h).2.1
/-- 推出LocU (pairV E' E) -/
theorem smHA {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):LocU (pairV E' E) :=
  smIndep h (Equiv.prodComm _ _)
/-- LocU对和的封闭性 -/
theorem addGt2 [AddCommGroup Γ] {E E':MSS → Γ} (h:LocU (pairV E E')) :
    LocU (pairV E fun ω => E ω+E' ω) := smIndep h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
/-- 化简证LocU对和的封闭性 -/
theorem addGt12 [AddCommGroup Γ] {E E':MSS → Γ} (h:LocU (pairV E E')) :
    LocU (pairV E' fun ω => E ω+E' ω) := by
  simpa only [add_comm] using addGt2 (smHA h)
/-- 验证素幂滤过的Indep -/
theorem indepGt2 {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → Γ} (h:LocU fun ω α => E α ω) (a:σ) :
    Indep (E a) fun ω (β:{β // β ≠ a}) => E β ω :=
  indep6 (smIndep h (Equiv.funSplitAt a Γ))
end Vars
section Model
variable {K:Type} [Field K] {W:GsGeo K}
/-- 化简核对asymptoticDist的等式 -/
theorem smulRootEq (g:MixRen) (Ξ x y:W.M.F):asymptoticDist (g • Ξ) (g • x) (g • y) = asymptoticDist Ξ x y := by
  simp only [asymptoticDist, ← smul_comm g, ← isoWithEq, dist_smul]
variable [W.IsDense] {Γ Δ:Type}
/-- 化简证核对box对cPair的影响 -/
theorem mat167 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y u:W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y) (hu:StabFix Z' u):cPair (APF.RMA.box x y) u = cPair y u := by
  simpa using (dist2 h hN (x' := 0) (fun p _ => (matEqZero2 p).le) (by simpa using hN) hx
    (smMatCl Z).1.zero hy hu).2.1
/-- 核对box对asymptoticDist的影响 -/
theorem iInfConeEq {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z' Z) {Ξ hyA2 x y:W.M.F} (hN:IsPolar hyA2) (submoduleMatrix_218:StabFix Z' hyA2)
    (powerSeriesCoeff_13:StabFix Z Ξ) (hx:StabFix Z x) (hy:StabFix Z y):asymptoticDist (APF.RMA.box Ξ hyA2) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (smMatCl (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (smMatCl (X := W.M.F) Z').1.smul t _ submoduleMatrix_218
  have assoc: ∀ z, StabFix Z z → (APF.RMA.box z (t • (APF.RMA.box Ξ hyA2))) = (APF.RMA.box (t • hyA2) (APF.RMA.box z (t • Ξ))) := fun z hz => by
    rw [boxE, boxMidEqL z (t • Ξ), (dist3 h hN' fix' (cone.smul t _ powerSeriesCoeff_13) hz).2, boxMidEqL z,
      boxMidEqL (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (dist3 h hN' fix' (cone.box _ hx _ (cone.smul t _ powerSeriesCoeff_13)) (cone.box _ hy _ (cone.smul t _ powerSeriesCoeff_13))).1
end Model
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M29664 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {Γ:Type} [Fintype Γ] [AddCommGroup Γ]
set_option maxHeartbeats 800000 in
/-- 选取a满足RMA.BindD -/
theorem lamEqRk {a c:(MSS → Γ) → W.M.F} (ha:CtrEqv a) (hc:CtrEqv c) (flat:Le c c)
    (compl: ∀ E, LocU E → (APF.RMA.box (a E) (c E)) = entF W E) {E E':MSS → Γ} (hE:LocU (pairV E E')) :
    ∃ a', (APF.RMA.box (a E') a') = 0 ∧ (∀ v, StabFix E v → RMA.BindD (a E') a' v) ∧
      (∀ x, StabFix E' x → IsPolar x → cPair x (entF W E') ≤ cPair x (a E')+cPair x (c E') → RMA.BindD (a E') a' x) ∧
      ∀ b, StabFix (fun ω => E ω+E' ω) b → IsPolar b →
        cPair b (entF W fun ω => E ω+E' ω) ≤ cPair b (c fun ω => E ω+E' ω) → RMA.BindD (a E') a' b := by
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeE hZImpl.symm
  have u₁ := smSmHA hE
  have lamSm := submHASubm hE
  have ind := indep6 hE
  have hIndepEqMono_15 := indep6 (addGt2 hE)
  have ind₂ := indep6 (addGt12 hE)
  have u₃ := submHASubm (addGt2 hE)
  have hBoxE: ∀ v:W.M.F, StabFix E v → B.sr3 v := fun v hvAux =>
    (hvAux.mono (Z' := pairV E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have hLam9: ∀ v:W.M.F, StabFix E' v → B.sr3 v := fun v hvAux =>
    (hvAux.mono (Z' := pairV E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have hBox2: ∀ v:W.M.F, StabFix (fun ω => E ω+E' ω) v → B.sr3 v := fun v hvAux =>
    (hvAux.mono (Z' := pairV E E') fun _ _ e => congrArg (fun z:Γ × Γ => z.1+z.2) e).on hB.ge
  have F₁ := smMat3 (W := W) u₁.1
  have F₂ := smMat3 (W := W) lamSm.1
  have top:B.top W = (APF.RMA.box (entF W E) (entF W E')) := hB.top.trans (entropyindep ind).1
  have sum:(APF.RMA.box (a E') (APF.RMA.box (entF W E) (c E'))) = B.top W := by
    rw [boxMidEqL (a E'), ← (dist3 ind (matH u₁.1) F₁ (hc.eqv.evalEqU lamSm) (ha.eqv.evalEqU lamSm)).2,
      boxMidEqL (c E'), compl E' lamSm, top]
  obtain ⟨topA, -, -, comapBdL⟩ := evalE5 ⟨ha.isCentered _ lamSm, hLam9 _ (ha.eqv.evalEqU lamSm)⟩
    ⟨(polyIffMat ind (matH u₁.1) F₁ (hc.eqv.evalEqU lamSm)).2 (hc.isCentered _ lamSm),
      (subrIsCl B).1.box _ (hBoxE _ F₁) _ (hLam9 _ (hc.eqv.evalEqU lamSm))⟩ sum
  have par: ∀ u, B.sr3 u → cPair u (APF.RMA.box (entF W E) (entF W E')) ≤ cPair u (a E')+cPair u (APF.RMA.box (entF W E) (c E')) →
      RMA.BindD (a E') (APF.RMA.box (APF.RMA.box (entF W E) (c E')) (B.exAlgClos W)) u := fun u hu h =>
    (topA.sEqStep u).1 ((comapBdL u hu).2 (top ▸ h))
  refine ⟨_, topA, fun v hvAux => par v (hBoxE v hvAux) ?_, fun x hx hN h => par x (hLam9 x hx) ?_,
    fun b hb hN h => par b (hBox2 b hb) ?_⟩
  · rw [boxMidEqL (entF W E), boxMidEqL (entF W E), matE v, matE v, matE v,
      mat167 ind.symm (matH lamSm.1) F₂ F₁ hvAux, mat167 ind.symm (hc.isCentered _ lamSm) (hc.eqv.evalEqU lamSm) F₁ hvAux,
      matEqZero3 ind.symm (ha.isCentered _ lamSm) (ha.eqv.evalEqU lamSm) hvAux, zero_add]
  · rwa [matE x (APF.RMA.box _ _), matE x (APF.RMA.box _ _), mat167 ind (matH u₁.1) F₁ F₂ hx,
      mat167 ind (matH u₁.1) F₁ (hc.eqv.evalEqU lamSm) hx, matE _ x, matE _ x]
  · have zMod8:(APF.RMA.box (entF W E) (c E')) = (APF.RMA.box (APF.RMA.box (c fun ω => E ω+E' ω) (c E')) (a E)) := by
      rw [flat E E' hE, ← compl E u₁, boxMidEqL (a E), boxMidEqL _ (c E'), boxMidEqL _ (c E'),
        (dist3 ind.symm (hc.isCentered _ lamSm) (hc.eqv.evalEqU lamSm) (hc.eqv.evalEqU u₁) (ha.eqv.evalEqU u₁)).2]
    have h₁ := matBd b (APF.RMA.box (c fun ω => E ω+E' ω) (c E')) (a E)
    have h₂ := matBd b (c fun ω => E ω+E' ω) (c E')
    rw [matEqZero3 hIndepEqMono_15.symm hN hb (ha.eqv.evalEqU u₁)] at h₁
    rw [matEqZero3 ind₂.symm hN hb (hc.eqv.evalEqU lamSm)] at h₂
    rw [← sm68 E E' hE, boxMidEqL, matE, mat167 ind₂ (matH lamSm.1) F₂ (smMat3 u₃.1) hb, matE, zMod8,
      matEqZero3 ind₂.symm hN hb (ha.eqv.evalEqU lamSm)]
    linarith
/-- 将stabProj值化为x E -/
theorem add56 {a c x b:(MSS → Γ) → W.M.F} (ha:CtrEqv a) (hc:CtrEqv c) (hx:CtrEqv x) (hb:CtrEqv b)
    (hxb:CtrEqv fun E => (APF.RMA.box (x E) (b E))) (flat:Le c c) (eqv58:Le x x) (le:Le x fun E => (APF.RMA.box (x E) (b E)))
    (neg: ∀ E, LocU E → x (fun ω => -E ω) = x E) (compl: ∀ E, LocU E → (APF.RMA.box (a E) (c E)) = entF W E)
    (add: ∀ E, LocU E → cPair (x E) (entF W E) ≤ cPair (x E) (a E)+cPair (x E) (c E))
    (disjointSpan: ∀ E, LocU E → cPair (b E) (entF W E) ≤ cPair (b E) (c E)) (ϱ:ℝ≥0) {E E':MSS → Γ} (hE:LocU (pairV E E')) :
    stabProj E (APF.RMA.box (APF.RMA.box (x E') (ϱ • a E')) (APF.RMA.box (x fun ω => E ω+E' ω) (b fun ω => E ω+E' ω))) = x E := by
  obtain ⟨a', topA, hTopFlat_3, hTopFlat, hTopFlat_2⟩ := lamEqRk ha hc flat compl hE
  have u₁ := smSmHA hE
  have lamSm := submHASubm hE
  have hIndepEqMono_15 := indep6 (addGt2 hE)
  have ind₂ := indep6 (addGt12 hE)
  have u₃ := submHASubm (addGt2 hE)
  set S:MSS → Γ := fun ω => E ω+E' ω with hS
  have aE69 := (smMatCl (X := W.M.F) E').1.smul ϱ _ (ha.eqv.evalEqU lamSm)
  have split:(APF.RMA.box (APF.RMA.box (x E') (ϱ • a E')) (APF.RMA.box (x S) (b S))) = (APF.RMA.box (APF.RMA.box (x E') (APF.RMA.box (x S) (b S))) (ϱ • a E')) := by
    rw [boxMidEqL, (dist3 ind₂.symm (hxb.isCentered _ u₃) (hxb.eqv.evalEqU u₃) (hx.eqv.evalEqU lamSm) aE69).2, boxMidEqL _ (x E')]
  have comapBd:RMA.BindD (a E') a' (APF.RMA.box (x E') (APF.RMA.box (x S) (b S))) := by
    rw [(dist3 ind₂ (hx.isCentered _ lamSm) (hx.eqv.evalEqU lamSm) (hx.eqv.evalEqU u₃) (hb.eqv.evalEqU u₃)).2, boxMidEqL (x E'),
      eqv58 E E' hE]
    exact RMA.BindD.box topA
      (RMA.BindD.box topA (hTopFlat_3 _ (hx.eqv.evalEqU u₁)) (hTopFlat _ (hx.eqv.evalEqU lamSm) (hx.isCentered _ lamSm) (add _ lamSm)))
      (hTopFlat_2 _ (hb.eqv.evalEqU u₃) (hb.isCentered _ u₃) (disjointSpan _ u₃))
  have shift:(APF.RMA.box (x E') (APF.RMA.box (x S) (b S))) = (APF.RMA.box (x E) (APF.RMA.box (x S) (b S))) := by
    have := le (fun ω => -E ω) S (smIndep (addGt2 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := smMatCl (X := W.M.F) E
  rw [stabProj, projcongr cone.1 cone.2 (z' := x E) fun v hvAux => ?_]
  · exact projEqX (cone.1.projSmul cone.2) (hx.eqv.evalEqU u₁)
  · rw [split, matE, RMA.BindD.matBd (valEqZero12 topA ϱ) (comapBd.stepH ϱ) ((hTopFlat_3 v hvAux).stepH ϱ), shift,
      matE v, matE v, matEqZero3 (indep6 hE).symm ((ha.isCentered _ lamSm).smul ϱ) aE69 hvAux, add_zero, boxMidEqL,
      mat167 hIndepEqMono_15.symm (hxb.isCentered _ u₃) (hxb.eqv.evalEqU u₃) (hx.eqv.evalEqU u₁) hvAux]
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M21882 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X I G:Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F:Flat) {T:(V → X) → ℚ} {u:V} {c:X → I} {y:V → EuPl} {a p b:EuPl}
/-- 用差控制基数 -/
theorem logLePoly3 (hG:MatAlg G T u c) (h0:T ≠ 0) (ha:a ∈ segment ℝ (y u) p) (hp:p ∈ segment ℝ (y u) b)
    (mid:p = (1/2:ℝ) • a+(1/2:ℝ) • b) {R:ℕ} (hR:Fintype.card I < 2^R) :
    (F.g (elim20 p y)-F.g (elim20 a y))*Real.log (Fintype.card I) -
        (F.g (elim20 p y)*Real.log 2+2*F.g (elim20 p y)*Real.log R) ≤
      F.val (labT (sMul T u c) (elim20 b y))-F.val (labT (sMul T u c) (elim20 p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := jId4 G I
  have hN:0 < Fintype.card I := Fintype.card_pos
  have m0:0 < m := by omega
  have:Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (polyBd7 F.toTensVal w T u c y a p).trans (add_le_add_left (logLeLog T u c F ha) _)
  have stop := (polyBd19 F.toTensVal w T u c y b p hG).trans
    (add_le_add_left ((starIdL T u c F.toTensVal y b p).trans (logLeLog T u c F hp)) _)
  have middle := elimLePoly F.toTensVal w u c y p A hinj fun j => polyNe4 F.toTensVal u c hG h0 (hA j) hR (elim20 p y)
  have conv := (convexGtPoly F (residualPow w T u c) (elim20 p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0':(0:ℝ) < m := by exact_mod_cast m0
  have up:Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down:Real.log (Fintype.card I) ≤ Real.log 2+Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.valNonneg17 (elim20 a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.valNonneg17 (elim20 p y))
  simp only [elim27] at start stop middle
  linarith
omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- 逐点核对k条件 -/
theorem mulIsPretransitive (k:ℕ):MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩
omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
/-- 用prod_congr推出MatAlg -/
theorem MatAlg.rkEqSm (hG:MatAlg G T u c) (k:ℕ):MatAlg (Fin k → G) (tensPow k T) u fun (x:Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n
omit [Nonempty I] in
/-- 将F.val化为积 -/
theorem poly60 (T:(V → X) → ℚ) (u:V) (c:X → I) (y':Option V → EuPl) (k:ℕ) :
    F.val (labT (sMul (tensPow k T) u fun (x:Fin k → X) n => c (x n)) y') =
      k*F.val (labT (sMul T u c) y') := by
  rw [← F.pow]
  refine F.congr (ProtectedH.ofisomorphic (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [sMul, APF.tensPow, prod_ite_zero, funext_iff]
/-- 用差控制基数 -/
theorem polyE2 (hG:MatAlg G T u c) (h0:T ≠ 0) (ha:a ∈ segment ℝ (y u) p) (hp:p ∈ segment ℝ (y u) b)
    (mid:p = (1/2:ℝ) • a+(1/2:ℝ) • b) :
    (F.g (elim20 p y)-F.g (elim20 a y))*Real.log (Fintype.card I) ≤
      F.val (labT (sMul T u c) (elim20 b y))-F.val (labT (sMul T u c) (elim20 p y)) := by
  have hN:(0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine aNonpos3 (C := F.g (elim20 p y)*Real.log 2+2*F.g (elim20 p y)*Real.log (Fintype.card I))
    (D := 2*F.g (elim20 p y)) fun k hk => ?_
  have hR:Fintype.card (Fin k → I) < 2^(Fintype.card I*k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := mulIsPretransitive (G := G) (I := I) k
  have h := logLePoly3 F (hG.rkEqSm k) (valNeZero8 h0 k) ha hp mid hR
  have hk':(k:ℝ) ≠ 0 := by positivity
  rw [poly60, poly60, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith
end APF.FlatR.IsPretransitiveSegment
end
end
