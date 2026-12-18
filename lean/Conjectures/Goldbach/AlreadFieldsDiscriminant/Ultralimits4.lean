import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M77111 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeft
open RMA APF.ResGeo
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 改写后证明triA恒等式。 -/
theorem triEqEvalEq (x y z : M.F) : triA p x y z = evalE7 p (onePt2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePt2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePt2]
  rw [triA, evalE7, nodes]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvAux)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePt2]
/-- 改写后证明RMA.radius恒等式。 -/
theorem evalEqEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RMA.radius (evalE7 p (onePt2 K) ![x, y, z] s) = RMA.radius (triA p x y z) := by
  rw [triEqEvalEq, evalEqEq_10 hM p injectiveOnePoint _ s]
/-- 逐点验证triA恒等式。 -/
theorem triEq_2 (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (x y z : W.M.F) : g • triA p x y z = triA p (g • x) (g • y) (g • z) := by
  rw [triEqEvalEq, triEqEvalEq, evalEqEq_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl
/-- 化简后证明triA为零。 -/
theorem triEqZero : triA p (0 : M.F) 0 0 = 0 := by
  simp only [triA, ite_self, valEqZero45]
set_option maxHeartbeats 1200000 in
/-- 改写后证明triA恒等式。 -/
theorem triEq_4 {n n' x y z : M.F} (hn : L2F.IsOpp n n') (hx : L2F.stepCan n n' x) (hy : L2F.stepCan n n' y)
    (hz : L2F.stepCan n n' z) (a b c : ℝ≥0) :
    triA p ((APF.RMA.box (x) (a • n))) ((APF.RMA.box (y) (b • n))) ((APF.RMA.box (z) (c • n))) = (APF.RMA.box (triA p x y z) ((a + b + c) • n)) := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs; exacts [hx, hy, hz]) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triA, triA]
  refine Eq.trans (rangeOnePtEq p _ _ _ _ fun v _ => ?_) keep
  split_ifs <;> rfl
/-- 改写后证明triA恒等式。 -/
theorem triEq_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curAux : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂) :
    triA p ((APF.RMA.box (x₁) (x₃))) ((APF.RMA.box (x₂) (x₃))) ((APF.RMA.box (x₁) (x₂))) = (APF.RMA.box ((APF.RMA.box ((2 : ℝ≥0) • x₁) ((2 : ℝ≥0) • x₂))) ((2 : ℝ≥0) • x₃)) := by
  have zero : ∀ {n n' : M.F}, L2F.IsOpp n n' → L2F.stepCan n n' 0 := fun h => h.iffStepComm.2 (evalIff_2 _ _)
  have e₁ := triEq_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triEq_4 p o₂ keepAux (zero o₂) keepAux 0 1 1
  have e₃ := triEq_4 p curAux keepAux_2 keepAux_3 (curAux.stepA keepAux_2 keepAux_3) 1 1 0
  simp only [one_smul, RMA.valEqZero3, boxEqTop, xIdL, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]
/-- 整理多项式得幂恒等式。 -/
theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curAux : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂)
    (i₁₂ : RMA.cPair x₁ x₂ = 0) (hMatrixEqZero_8 : RMA.cPair x₃ x₁ = 0) (hMatrixEqZero_9 : RMA.cPair x₃ x₂ = 0) :
    RMA.radius (triA p ((APF.RMA.box (x₁) (x₃))) ((APF.RMA.box (x₂) (x₃))) ((APF.RMA.box (x₁) (x₂)))) ^ 2 =
      4 * (RMA.radius x₁ ^ 2 + RMA.radius x₂ ^ 2 + RMA.radius x₃ ^ 2) := by
  rw [triEq_6 p o₁ o₂ curAux keepAux keepAux_2 keepAux_3, ← boxE, ← boxE, val3, mul_pow, powEqMat, powEqMat,
    RMA.matE _ x₃, curAux.matE15 keepAux_2 keepAux_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring
end APF.Ultralimits.PerfectRingCoprimeTwoLeft
end
end

/- P.M71135 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeft
open RMA APF.ResGeo
variable {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q : ℕ} [NeZero q]
/-- 由定义得lab恒等式。 -/
theorem oneInfty4 {Γ : Type} (Z : MSS → Γ) : lab W l Z = l • entF W Z := rfl
omit [Field K] in
/-- 由h.comp推出LocU。 -/
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MSS → Γ} (h : LocU E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : LocU fun ω => f (E ω) :=
  h.comp (cardEqSubtype (AddMonoidHom.mk' f add) gEqInl)
section IsCMCond
variable {U V : MSS → ZMod q}
/-- 改写后证明幂恒等式。 -/
theorem labEqLog (h : LocU U) : RMA.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]
omit [Field K] in
/-- 由a.1推出LocU。 -/
theorem addGt2 (h : LocU (pairV U V)) : LocU (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem labEq_10 (h : LocU (pairV U V)) : (APF.RMA.box (lab W l U) (lab W l V)) = lab W l (pairV U V) := by
  rw [oneInfty4, oneInfty4, oneInfty4, (entropyindep (indepIff.1 h).2.2).1, boxE]
/-- 用外延性验证和式恒等式。 -/
theorem labEq_12 (ho : Odd q) (h : LocU (pairV U V)) :
    (APF.RMA.box (lab W l (U - V)) (lab W l (U + V))) = (APF.RMA.box (lab W l U) (lab W l V)) := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have valE2 : LocU (pairV (U - V) (U + V)) := addMonoidHomMkGt h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [labEq_10 W l valE2, labEq_10 W l h, oneInfty4, oneInfty4]
  exact congrArg _ (leBdEq (fun _ _ e => congrArg f e) fun _ _ e => inj e)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 逐点验证和式恒等式。 -/
theorem triEq_7 {U' V' : MSS → ZMod q} (h : LocU (pairV U V)) (h' : LocU (pairV U' V')) :
    RMA.radius (triA p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      RMA.radius (triA p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : moveVar g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indepIff.1 h
  rw [← labEqZ W g l hU.1, ← labEqZ W g l hV.1, show moveVar g U + moveVar g V = moveVar g (U + V) from rfl,
    ← labEqZ W g l (addGt2 h).1, ← triEq_2, RMA.radius, RMA.radius, ← dist_smul g (triA p _ _ _), valEqZero4]
end IsCMCond
section NameKind
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
/-- 由congrArg推出entF恒等式。 -/
theorem coordEqValuationBound (a : ℕ) : entF W (coordVar q a) = W.F (PathP.F (coordPart {coordIdx q a})) :=
  congrArg (fun Y => W.F (PathP.F Y)) (coordAuxL hq a)
/-- 改写后证明L2F.IsOpp。 -/
theorem labCoord (a : ℕ) : L2F.IsOpp (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) := by
  rw [oneInfty4, coordEqValuationBound hq]
  exact (W.valBd30 _).smul l
/-- 改写后证明L2F.stepCan。 -/
theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2F.stepCan (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset MAI) {coordIdx q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBdL := W.valBd40 PathP.evalIff6 (PathP.zeroLeOneMove (Y := coordPart {coordIdx q b}) le_rfl) hd
  rw [PathP.add_comm', PathP.aevalIffEqX] at comapBdL
  rw [oneInfty4, oneInfty4, coordEqValuationBound hq, coordEqValuationBound hq]
  exact (W.valBd30 _).smulStepH ((W.valBd30 _).smulStep comapBdL l) l
end NameKind
/-- 定义natDeg的取值规则。 -/
def natDeg (X Y Z : MSS → ZMod q) : Fin 4 → Fin 4 → MSS → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]
omit [NeZero q] in
/-- 由定义得natDeg恒等式。 -/
theorem finCasesEq_7 (X Y Z : MSS → ZMod q) (i j : Fin 4) : natDeg X Y Z i j = natDeg X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
/-- 用外延性验证幂的上界。 -/
theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MSS → ZMod q} (h : LocU (pairV U V)) :
    RMA.radius (triA 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have valE2 : LocU fun ω (α : Fin 3) => coordVar q α ω := coordGt hq Fin.valEmbedding
  set X := coordVar q 0
  set Y := coordVar q 1
  set Z := coordVar q 2
  have p₀ : LocU (pairV (X - Z) (Y - X)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : LocU (pairV (X - Z) (Y + Z)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : LocU (pairV (Y - Z) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : LocU (pairV (Y - X) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hPowEqLeMulOfOneLeLeft_3 : LocU (pairV X Z) := addMonoidHomMkGt valE2 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hFinrankEqEq : LocU (pairV Y Z) := addMonoidHomMkGt valE2 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hValuationEqEq_4 : LocU (pairV Y X) := addMonoidHomMkGt valE2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triEq_7 W l 2 h p₀
  have t₁ := triEq_7 W l 2 h p₁
  have t₂ := triEq_7 W l 2 h p₂
  have t₃ := triEq_7 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).1
  have snd : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => labEqLog W l (indepIff.1 h).2.1
  have suppE : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.cPair (lab W l A) (lab W l B) = 0 := fun h => by
    rw [oneInfty4, oneInfty4, mat9, (entropyindep (indepIff.1 h).2.2).2, mul_zero]
  have h₀ := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide))
    ((RMA.matE _ _).trans (suppE hValuationEqEq_4)) ((RMA.matE _ _).trans (suppE hPowEqLeMulOfOneLeLeft_3))
    ((RMA.matE _ _).trans (suppE hFinrankEqEq))
  have count := triBound W.mass (fun i j => lab W l (natDeg X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDeg, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labEq_12 W l ho hPowEqLeMulOfOneLeLeft_3, labEq_12 W l ho hFinrankEqEq, labEq_12 W l ho hValuationEqEq_4,
    boxMidEqL (lab W l Y) (lab W l X), h₀, powEqMat, powEqMat, powEqMat, suppE hPowEqLeMulOfOneLeLeft_3, suppE hFinrankEqEq,
    RMA.matE, suppE hValuationEqEq_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankEqEq, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt2 hValuationEqEq_4)] at count
  linarith
end APF.Ultralimits.PerfectRingCoprimeTwoLeft
end
end

/- P.M02445 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 改写后证明suppMonomialD3恒等式。 -/
theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinFm.toZeroMat (N v)) {s : K × K} (hs : s ≠ 0) :
    suppMonomialD3 hM N D.z s = (D.h hM).fiber s :=
  suppMonomialEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
/-- 定义mat228的取值规则。 -/
def mat228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
/-- 用外延性验证BinFm.toZeroMat恒等式。 -/
theorem matrixEq_237 (K : Type) [Field K] (v : Fin 3) : BinFm.toZeroMat (onePt2 K v) = matZ K (mat228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePt2, BinFm.toZeroMat, mat228, matZ]
/-- 化简后证明mat228为一。 -/
theorem matrixEqOne_34 (v : Fin 3) : (mat228 v).det = 1 := by
  fin_cases v <;> simp [mat228]
/-- 化简后证明maxAbs至多为一。 -/
theorem matLeOne (v : Fin 3) : maxAbs (mat228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228]
/-- 由one_ne_zero推出两项非零。 -/
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
variable {A : AGG} {Γ : Type} {Z : MSS → Γ} {I : Finset MAI} {l : ℝ≥0} {ρ : ℕ}
/-- 改写后证明A.reduceFil恒等式。 -/
theorem labEq_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFil P (lab A.toGsGeo l Z) = lab (A.res P) l Z := by
  rw [lab, AGG.resE, AGG.resEq_18 P (ResGeo.setoidKer h), lab]
/-- 改写后证明A.reduceFil恒等式。 -/
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFil P (mat12 ρ y) = mat12 ρ (A.reduceFil P y) := by
  rw [mat12, mat12, AGG.res10, AGG.resEq_24]
/-- 改写后证明A.IsFinGenerated等条件同时成立。 -/
theorem labBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MAI)) :
    A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) ∧
    d.D (mat12 ρ (lab A.toGsGeo l Z)) ≤ C * (RMA.radius (lab A.toGsGeo l Z) + 1) ∧
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((mat12 ρ (lab A.toGsGeo l Z)).step a) := by
  have on := PathP.zeroLeOneMove (ResGeo.dependsIffInr.1 h)
  have hcovA := on.evalIff (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.filterLoc _ 1 0 one_pos ρ ⟨I, hcovA⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [mat12, L2F.stepE]
  split_ifs
  exacts [SMS.GeneratedBy.top _, .gen ⟨_, _, ⟨I, hcovA⟩, hcovA, rfl⟩, .bot _]
/-- 改写后证明A.IsFinGenerated。 -/
theorem lab_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (h : Loc Z) : A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RMA.valEqZero3]
    exact (AGG.IsFinGenerated.aevalIff.inlBd 0 one_pos).inlLeDist ρ
  · exact (labBound hA hl h.choose_spec).1
/-- 由线性关系推出RMA.radius的上界。 -/
theorem massBound {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) (P : Nat.Primes) : RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)) ≤
      RMA.radius (evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) (fun v => A.reduceFil P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
    fun v => AGG.suppRes P (hρ v)
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  obtain ⟨evalA2, h0, -, hP⟩ := hA.goodReduction E
  have completionE := (hP P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (valueNeZero_108 ℚ) (valueNeZero_108 _)
  rw [← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), ← oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), hz'] at completionE
  rw [evalEqMonomial (A.res P).mass P injectiveOnePoint fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩]
  exact le_of_sq_le_sq (completionE.ge.trans' (by linarith [h0 P])) (valNN _)
end APF.Ultralimits
end
end

/- P.M54745 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 逐点定义sigmaAux。 -/
def sigmaAux (q l : ℕ) : MSS → ℕ := fun ω => ω (ResGeo.coordIdx q l)
/-- 逐点定义filterAux_4。 -/
def filterAux_4 {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaAux q l₁), lab W l fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, lab W l (sigmaAux q l₂)]
/-- 由比值定义labSigma。 -/
def labSigma {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂))
/-- 逐点定义submAux_226。 -/
def submAux_226 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, sigmaAux q l₂]
/-- 由ResGeo.coordIdx构造filterLab。 -/
def filterLab (q l₁ l₂ : ℕ) : Finset MAI := {ResGeo.coordIdx q l₁, ResGeo.coordIdx q l₂}
section NameKind
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
/-- 由定义得filterAux_4恒等式。 -/
theorem filterEqLab {K : Type} [Field K] (W : GsGeo K) (v : Fin 3) : filterAux_4 W l q l₁ l₂ v = lab W l (submAux_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
/-- 化简后证明DependsOn。 -/
theorem dependsOnA : DependsOn (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  simp only [ResGeo.pairV, sigmaAux, h (ResGeo.coordIdx q l₁) (by simp [filterLab]), h (ResGeo.coordIdx q l₂) (by simp [filterLab])]
/-- 化简后证明DependsOn。 -/
theorem dependsOnSubm_3 (v : Fin 3) : DependsOn (submAux_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnA h)
  fin_cases v <;> simp [submAux_226, h₁, h₂]
/-- 改写后证明A.reduceFil恒等式。 -/
theorem resEqFilter {A : AGG} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFil P (filterAux_4 A.toGsGeo l q l₁ l₂ v) = filterAux_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labEq_8 P ⟨_, dependsOnSubm_3 v⟩]
/-- 由labEq_8推出A.reduceFil恒等式。 -/
theorem resEqLabSigma {A : AGG} (P : Nat.Primes) :
    A.reduceFil P (labSigma A.toGsGeo l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labEq_8 P ⟨_, dependsOnA⟩
/-- 逐点验证sigmaAux恒等式。 -/
private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaAux q a = fun ω => (ResGeo.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResGeo.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ResGeo.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
/-- 化简后证明LocU。 -/
private theorem coordAux_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : LocU (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeft.addMonoidHomMkGt (ResGeo.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
variable {K : Type} [Field K] (W : GsGeo K)
/-- 由congrArg推出lab恒等式。 -/
private theorem labEq_11 {Γ Δ : Type} (Z : MSS → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (ResGeo.leBdEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
/-- 化简后证明filterAux_4恒等式。 -/
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterAux_4 W l q l₁ l₂ =
    ![lab W l (ResGeo.coordVar q l₁), lab W l (ResGeo.coordVar q l₁ + ResGeo.coordVar q l₂), lab W l (ResGeo.coordVar q l₂)] := by
  simp only [filterAux_4, sigmaEqCoord hq, ← ZMod.val_add, labEq_11 W _ (ZMod.val_injective q)]
  rfl
/-- 改写后证明labSigma恒等式。 -/
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labEq_11 W (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameKind
/-- 由整数约束推出幂恒等式。 -/
theorem labSigmaEqLog {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    RMA.radius (labSigma W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, RMA.radius (filterAux_4 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      RMA.cPair (filterAux_4 W l q l₁ l₂ v) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have valE2 := coordAux_6 hq h
  have nested : ∀ {Z : MSS → ZMod q}, LocU Z → ResGeo.DetBy Z (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) →
      RMA.radius (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        RMA.cPair (lab W l Z) (labSigma W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZImpl fn => by
    rw [labSigmaEqLab W hq, RMA.matE, matrixEqMul_26 W _ _ valE2.1 fn, hZImpl.H, ZMod.card]
    exact ⟨PerfectRingCoprimeTwoLeft.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valE2.1, valE2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResGeo.indepIff.1 valE2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeft.addGt2 valE2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResGeo.indepIff.1 valE2).2.1 fun _ _ e => congrArg Prod.snd e
/-- 改写后证明距离的上界。 -/
theorem distLeLog_3 {K : Type} [Field K] (W : GsGeo K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (mat12 ρ (filterAux_4 W l q l₁ l₂ v)) (filterAux_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submAux_226 q l₁ l₂ v) := ⟨_, dependsOnSubm_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
/-- 由整数约束推出幂的上界。 -/
theorem evalEqLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GsGeo K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RMA.radius (evalE7 2 (onePt2 K) (filterAux_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeft.evalEqEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeft.triLeLog W l (by omega) ho (coordAux_6 (by omega) h)
/-- 由整数约束推出RMA.radius的上界。 -/
theorem massLeLog {A : AGG} {d : ArakDeg A} {C} (hA : d.NumMap C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) (fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v))
    (fun v => filterEqLab A.toGsGeo v ▸ lab_5 hA ⟨_, dependsOnSubm_3 v⟩) (fun v => supportMonomialMatrix ρ _) P
  simp only [resEqMatrix_2, resEqFilter] at red
  have opTgt := (distBd22 P injectiveOnePoint (fun v => mat12 ρ (filterAux_4 (A.res P) l q l₁ l₂ v))
    (filterAux_4 (A.res P) l q l₁ l₂) (0 : AlgClosZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => distLeLog_3 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at opTgt
  have hLeSqrtOfSqLeEq_3 := Real.le_sqrt_of_sq_le (evalEqLeLog (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : AlgClosZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add opTgt hLeSqrtOfSqLeEq_3).trans_eq (add_comm _ _)))
end APF.Ultralimits
end
end

/- P.M84723 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG}
/-- 由suppMonomialD3构造massOnePoint。 -/
abbrev massOnePoint (A : AGG) (y : Fin 3 → A.M.F) : A.M.F := suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)
/-- 由evalE7构造resAux_9。 -/
abbrev resAux_9 (A : AGG) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) w (0 : AlgebraicClosure (ZMod P))
/-- 以求和定义logAux_66。 -/
def logAux_66 (d : ArakDeg A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))
/-- 整理多项式得A.IsFinGenerated等条件同时成立。 -/
theorem errBound_3 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFinGenerated (y v))
    (hρ : ∀ v, BinFm.IntStep (y v) ρ) :
    A.IsFinGenerated (massOnePoint A y) ∧ BinFm.IntStep (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logAux_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logAux_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  let E : AGG.SuppDeg A 3 := ⟨D, mat228, fun v => (hg v).trans (matrixEq_237 ℚ v), matrixEqOne_34, hf, 1, matLeOne⟩
  have dEqAdd : D.sumR = 3 * ρ := by simp [BinFm.Data.sumR, hR]
  have e : massOnePoint A D.z = (D.h A.mass).fiber (atTopElim (0, 1)) := by
    rw [show atTopElim (0, 1) = (0, 1) by simp [atTopElim]]
    exact oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)
  have eβ : d.log14 C E (0, 1) = logAux_66 d C D.z ρ := by
    simp [ArakDeg.log14, logAux_66, E, dEqAdd, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), ← dEqAdd]
    exact D.oneInfty (valueNeZero_108 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := equivFinE (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
      fun v => AGG.suppRes P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (matrixEq_237 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (resAux_9 A P fun v => A.reduceFil P (D.z v)) =
        (D'.h (A.res P).mass).fiber (((0 : ℤ) : AlgClosZMod P), ((1 : ℤ) : AlgClosZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), hz']
      exact evalEqMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, AGG.suppRes P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.sumR : ℝ) * _ = _
    rw [dEqAdd]
    push_cast
    ring
/-- 逐点验证massOnePoint恒等式。 -/
theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinFm.IntStep (y v) ρ) (hf : ∀ v, BinFm.IntStep (f v) ρ)
    {I I' : Finset MAI} (hI' : Disjoint I I')
    (wyA : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f)) := by
  obtain ⟨D'', hAlgebraicIndependentEqBy, complexAux_12, -⟩ := equivFinE (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexAux_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgebraicIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyA wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgebraicIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexAux_12) _ (valueNeZero_108 ℚ)
/-- 改写后证明和式的上界。 -/
theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinFm.IntStep (f v) ρ) (u : A.M.F) :
    ∑ v, RMA.cPair (f v) u ≤ RMA.cPair (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinFm.aId D _ (valueNeZero_108 ℚ) u
end APF.Ultralimits
end
end

/- P.M27851 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
/-- 由mat12构造finiteTypeEqSpec。 -/
abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)
/-- 由distLeLog_3推出距离的上界。 -/
theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterAux_4 A.toGsGeo l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  distLeLog_3 _ hq h hρ v
/-- 由多项式不等式推出距离的上界。 -/
theorem distLeLog_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) (labSigma A.toGsGeo l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, hvAux⟩ := labSigmaEqLog A.toGsGeo l (by omega : 2 ≤ q) h
  set u := labSigma A.toGsGeo l q l₁ l₂
  have up : RMA.radius (massOnePoint A (finiteTypeEqSpec A l q l₁ l₂ ρ)) ≤ RMA.radius u + 3 * δ := by
    have := massLeLog hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (valNN u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - RMA.radius u * δ ≤ RMA.cPair (finiteTypeEqSpec A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := matLeDist u (filterAux_4 A.toGsGeo l q l₁ l₂ v) (finiteTypeEqSpec A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((distLeLog_4 (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (valNN u)
    rw [RMA.matE u, RMA.matE u, (hvAux v).2, dist_comm] at h₁
    linarith
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomialMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valNN u), intIoi]
  have := pow_le_pow_left₀ (valNN _) up 2
  nlinarith [one 0, one 1, one 2]
/-- 由线性关系推出距离的上界。 -/
theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v)))) ≤ 1)
    (h₂ : dist (A.reduceFil P (massOnePoint A fun v => (APF.RMA.box (y v) (f v)))) (resAux_9 A P fun v => A.reduceFil P ((APF.RMA.box (y v) (f v)))) ≤ 1)
    (h₃ : dist (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f)))) ((APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)))) ≤ 1)
    (h₄ : dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ≤ 1) :
    dist (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) ((APF.RMA.box (resAux_9 A P w) (A.reduceFil P u))) ≤
      2 * ∑ v, dist (A.reduceFil P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFil P x) (A.reduceFil P x') ≤ dist x x' := fun x x' => by
    simpa using (AGG.distBd3 P).dist_le_mul x x'
  have evalBd : ∀ z z', dist (resAux_9 A P z) (resAux_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBd22 P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (w v) (A.reduceFil P (f' v)))) ≤
      dist (A.reduceFil P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFil P ((APF.RMA.box (y v) (f v)))) ((APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v)))) ((APF.RMA.box (w v) (A.reduceFil P (f' v))))
    linarith [distBd (A.reduceFil P (y v)) (A.reduceFil P (f v)) (w v) (A.reduceFil P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBd (fun v => A.reduceFil P ((APF.RMA.box (y v) (f v)))) fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))
  have s₂ := evalBd (fun v => A.reduceFil P (y v)) w
  have s₃ := distBd (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)) (resAux_9 A P w) (A.reduceFil P u)
  have s₄ := dist_triangle (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) (resAux_9 A P w)
  have s₅ := dist_triangle4 (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f))))
    ((APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)))) ((APF.RMA.box (resAux_9 A P w) (A.reduceFil P u)))
  have s₆ := dist_triangle_left (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P ((APF.RMA.box (massOnePoint A y) (massOnePoint A f))))
    (resAux_9 A P fun v => A.reduceFil P ((APF.RMA.box (y v) (f v))))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]
end APF.Ultralimits
end
end

/- P.M73236 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 用幂运算定义sumEv。 -/
def sumEv (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
/-- 取matZMod为⌈R.sumEv i ^ 3⌉₊。 -/
def matZMod (i : ℕ) : ℕ := ⌈R.sumEv i ^ 3⌉₊
/-- 由norm_num推出R.sumEv的上界。 -/
theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumEv i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
/-- 沿滤子验证R.J恒等式。 -/
theorem powEq_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumEv i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumEv i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumEv, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
/-- 由线性关系推出幂至少为一。 -/
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matZMod i ∧ R.sumEv i ^ 3 ≤ R.matZMod i ∧ (R.matZMod i : ℝ) ≤ 2 * R.sumEv i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumEv i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UFTopUnif
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab
/-- 由线性关系推出logAux_66的上界。 -/
theorem powBoundAux_603 {A : AGG} {d : ArakDeg A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logAux_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundAux_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have wEq_5 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logAux_66 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := powBoundAux_25 hCt t1 (by norm_num)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由S.powBd15.and推出对数的上界。 -/
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumEv i :=
  (S.powBd15.and S.lamLeExp).filter_mono R.hU
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 要求S.A.IsFinGenerated等条件同时成立。 -/
def SubmCond_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (k * R.matZMod i) ∧ S.d.D (y i) ≤ R.sumEv i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}
/-- 借助单调性证明S.SubmCond_8。 -/
theorem submCond_7 (h : S.IntLog y) : S.SubmCond_8 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.cBound_7 c, R.cBound_7 (max c' 0), R.cBound_7 1, R.powEq_142, R.oneLeMatrixZMod, S.logLeLam_2] with
    i hc hc' algMap3 hcAux_4 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((powBoundAux_25 algMap3 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.sumEv i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.sumEv i ^ 2 * R.sumEv i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.sumEv i ^ 22 := by ring
      _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
/-- 由线性关系推出S.SubmCond_8。 -/
theorem SubmCond_8.box (h : S.SubmCond_8 1 y) (h' : S.SubmCond_8 1 z) : S.SubmCond_8 2 fun i => (APF.RMA.box (y i) (z i)) := by
  filter_upwards [h, h', R.cBound_7 (2 + 8 * S.c₀), R.cBound_7 1, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ algMap3 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.matZMod i) ▸ r.box r', ?_⟩
  have box := S.d.logBd30 (AGG.CharZeroInj.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (suppMonomialIff.2 r) (suppMonomialIff.2 r')
  simp only [ArakDeg.trivE, div_one] at box
  have c0 := S.hA.nonneg
  have logAbs : Real.log (2 * R.matZMod i) ≤ 4 * R.sumEv i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D ((APF.RMA.box (y i) (z i))) ≤ R.sumEv i ^ 23 + R.sumEv i ^ 23 + S.c₀ * (2 * R.sumEv i ^ 3) * (4 * R.sumEv i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left logAbs (by positivity)).trans ?_
        gcongr
    _ = 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 6 := by ring
    _ ≤ 2 * R.sumEv i ^ 23 + 8 * S.c₀ * R.sumEv i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.sumEv i ^ 23 := by ring
    _ ≤ _ := powBoundAux_25 algMap3 t1 (by norm_num)
set_option maxRecDepth 4000 in
/-- 由线性关系推出距离至多为一。 -/
theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
      S.d.D (y i) ≤ R.sumEv i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (z i) ∧ BinFm.IntStep (z i) (3 * R.matZMod i) ∧ S.d.D (z i) ≤ R.sumEv i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 ((APF.RMA.box (y p.1) (z p.1)))) ((APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (z p.1)))) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matZMod i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.cBound_7 6, R.powEq_142, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ powBd10 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.sumEv i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := powBoundAux_25 powBd10 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith
/-- 由整数约束推出S.A.IsFinGenerated等条件同时成立。 -/
theorem SubmCond_8.tendstoGtCompletion_2 (h : S.SubmCond_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (3 * R.matZMod i) ∧
    S.d.D (y i) ≤ R.sumEv i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩
/-- 由线性关系推出in等条件同时成立。 -/
theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmCond_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (massOnePoint S.A (y · i)) ∧ BinFm.IntStep (massOnePoint S.A (y · i)) (3 * (k * R.matZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumEv i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFil p.2 (massOnePoint S.A (y · p.1))) (resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.matZMod i : ℕ) : ℝ) ≤ 4 * R.sumEv i ^ 3 := by
    filter_upwards [R.oneLeMatrixZMod] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.matZMod i ≤ 2 * R.matZMod i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logAux_66 S.d S.c₀ (y · i) (k * R.matZMod i) ≤ R.sumEv i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.cBound_7 13, R.cBound_7 (5 * S.c₀)] with i h r t₁ t₂
    exact powBoundAux_603 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => errBound_3 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hErrBd⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.powBoundAux_58 err (hErrBd.mono fun i h => h.1) (by
    filter_upwards [hErrBd, β, R.cBound_7 1, R.powEq_142] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendstoFilterPrimes.eventually (hErrBd.and (range.and ((R.cBound_7 48).and R.powEq_142)))] with
    p hp ⟨h, r, t, e, _⟩
  have evalEqAbove : 0 < R.sumEv p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.matZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.sumEv p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.sumEv p.1 ^ 3 / R.sumEv p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (powBoundAux_25 t (by linarith) (by norm_num))
variable (S) in
/-- 由2推出R.filterPrimes恒等式。 -/
theorem filterPrimesEq (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
/-- 化简后证明S.SuccH。 -/
theorem isBigOOfBound {w w' : S.TorH} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.SuccH w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesEq 1)
/-- 逐点验证S.triA恒等式。 -/
theorem triE (y : Fin 3 → S.A.M.F) : S.triA (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triA]
  congr
  funext v
  fin_cases v <;> rfl
end IndepH
end APF.Ultralimits
end
end

/- P.M51086 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
open TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {k : ℕ}
/-- 汇集exIsFac、adm等数据。 -/
structure OneMod (E : ℕ → AGG.SuppDeg S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exIsFac : ∀ i v, (E i).exIsFac v = exMvIdeal (N v)
  adm : ∀ v, S.IntLog fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H
/-- 由线性关系推出乘积的上界。 -/
theorem lamBd12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]
/-- 沿滤子验证S.lam恒等式。 -/
theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJA (by norm_num)).trans (le_abs_self _))
/-- 由线性关系推出幂恒等式。 -/
theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJA (by norm_num)
  have expE := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UFTopUnif.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expE.congr_left fun i => by simp only [Function.comp]; ring)
/-- 由线性关系推出ht恒等式。 -/
theorem filterEq_36 {s₁ s₂ : unifOnA} (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJA
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))
variable {S} {E : ℕ → AGG.SuppDeg S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : unifOnA}
namespace OneMod
/-- 由of_bound推出sumR恒等式。 -/
theorem filterEq_22 (h : OneMod S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])
/-- 改写后证明对数恒等式。 -/
theorem logEqFilter (h : OneMod S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterEq_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterEq_22.pow 2).const_mul_left C).mul log)
/-- 由2推出saMvP。 -/
theorem outsidePartL (h : OneMod S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).saMvP (atTopElim (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mul160 _ (h.exIsFac i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩
/-- 沿滤子验证所需的x存在。 -/
theorem filterE2 (h : OneMod S E N H c) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.RepresentsFn y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).saMvP (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.outsidePartL hi.1 hi.2.2
  have fin := fun i => AGG.imSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).rHBd (atTopElim (s₁ i, s₂ i))).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepVarEq hi, (E i).sum3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).rHBd (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterEq_22.pow 2).mul (filterEq_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valNonneg4 (fin i))]
    exact ((S.hA.clsA (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepH.supportMonomialEq _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepVarEq hi ▸ (E i).oneInfty hi.1⟩)
    (h.filterEq_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBd2
    ⟨c, h.range.mono fun i hi => ((lab i).exComputableCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lam5 c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepH.lam5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OneMod
/-- 由比值定义val5。 -/
abbrev val5 (s₁ s₂ : unifOnA) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)
/-- 逐点定义powLeDist。 -/
abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorH) (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => oneCl (N v : ZMod p.2)) (fun v => u v p) (oneCl (val5 s₁ s₂ p))
/-- 由filterPrimes_2推出p.1非零。 -/
theorem zNeZero3 {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
/-- 用反证法证明Function.Injective。 -/
theorem injectiveGtZMod_2 (R : UFTopUnif) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have mat15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zNeZero3 (UFTopUnif.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (mat15 v)] with p hp v w e
  by_contra hNeA
  exact hp v w hNeA (by rw [Int.cast_sub, sub_eq_zero]; exact e)
/-- 沿滤子验证S.KillingSm。 -/
theorem OneMod.lowDigits (h : OneMod S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.RepresentsFn y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i))) :
    S.KillingSm x (powLeDist N (fun v p => S.A.reduceFil p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalA2 nonneg sum completionE using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterEq_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundAux_58 evalA2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zNeZero3 (h₁.add ((UFTopUnif.cGt (N v)).mul h₂).exAlgClos)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filterEq_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepH.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zNeZero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJA
  have opTgt := distRes (E p.1) (h.exIsFac p.1) p.2 (fun E' red => (completionE p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalA2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJA))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact opTgt.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))
end APF.Ultralimits.PrimesMass
end
end

/- P.M05683 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} (S : IndepH R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)
/-- 逐点定义updateZMod_2。 -/
abbrev updateZMod_2 (u : ℤ) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
/-- 逐点定义updateZMod。 -/
abbrev updateZMod (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w
variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : unifOnA}
/-- 化简后证明R.FilterPrimesPrimes。 -/
theorem updateGt_5 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimes (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPDvdEval hNeA (β := 1) (χ := fun _ => u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
/-- 由hN推出距离的上界。 -/
theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorH) (s₁ s₂ : unifOnA) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      RMA.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RMA.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBd22 p.2 (injGtMod.comp hp) (fun v => u v p) (fun v => u' v p) (oneCl (val5 s₁ s₂ p))
/-- 沿滤子验证RMA.radius的上界。 -/
theorem univBd2 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RMA.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lam3,
    eventually_all.2 fun v => (updateGt_5 hE hNeA (N v)).1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1] with p evalBd zeta node point
  refine evalBd.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
/-- 沿滤子验证幂的上界。 -/
theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
    k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
        (eNNRealLeMetric R.n (S.mvPolynomialIff p.1) (fun j => w (α, j)) - eNNRealLeMetric R.n (S.mvPolynomialIff p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      RMA.cPair (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.rangeAux_3 α γ w k ε hNeA hw hε, S.lam3, hE.1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1,
    injectiveGtZMod_2 R hN, zNeZero3 h₂ unit, R.filterPrimes_2 s₂ h₂ unit] with p c2 zeta valE2 point inj ne oneDivisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 oneDivisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (val5 s₁ s₂ p) valE2
    (by simpa only [zMod37 hn] using inj) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ ne])
  simp only [zMod37 hn] at bound
  rwa [sqEqNonnegEq2 zeta point valE2 w]
end APF.Ultralimits.PrimesMass
end
end

/- P.M87443 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} {S : IndepH R} {k : ℕ} {x z : S.X} {u h w : S.TorH} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}
/-- 清分母后证明幂的上界。 -/
private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w)
    (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * radius z ^ 2 - (m + ε) - k * tendstoGtCoeff * radius z ≤ cPair x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RMA.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RMA.radius (w p) ≤ RMA.cPair (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [opTgt, norm, c2, R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)] with p opTgt norm c2 one
    exact ⟨by linarith, powLeMat10 hk norm rfl (by rwa [← sub_sub]) opTgt⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionE⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionE pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]
/-- 由线性关系推出幂的上界。 -/
theorem comapSmId7 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w) (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * radius z ^ 2 - m - k * tendstoGtCoeff * radius z ≤ cPair x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz opTgt hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam4 (S : IndepH R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _
end APF.Ultralimits.PrimesMass
end
end

/- P.M37323 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open ResGeo
section LocU
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
/-- 由h.comp推出LocU。 -/
theorem smIndep {E : MSS → Γ} (h : LocU E) (e : Γ ≃ Δ) : LocU fun ω => e (E ω) := h.comp (uniqueSymmApply e)
/-- 由smIndep推出LocU。 -/
theorem singleSumEqSingleGt {E : MSS → Γ} (h : LocU E) : LocU fun ω (_ : Unit) => E ω :=
  smIndep h (Equiv.funUnique Unit Γ).symm
/-- 逐点验证LocU的等价刻画。 -/
theorem coordGt2 {E : Fin 2 → MSS → Γ} : (LocU fun ω α => E α ω) ↔ LocU (pairV (E 0) (E 1)) := by
  refine ⟨fun h => smIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert smIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
/-- 由hA推出LocU。 -/
theorem addGt2 [AddCommGroup Γ] {A B : MSS → Γ} (h : LocU (pairV A B)) : LocU (pairV (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPDvdEval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
/-- 用外延性验证eventProb的上界。 -/
theorem cardBound_28 {E : MSS → Γ} (h : LocU E) (A : Finset Γ) :
    eventProb (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, prodMes.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProb, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
end LocU
/-- 验证eventProb非负。 -/
theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
/-- 验证eventProb的上界。 -/
theorem mesSmLe {A A' : MSS → Prop} (h : ∀ ω, A ω → A' ω) : eventProb A ≤ eventProb A' := measureReal_mono h
/-- 由线性关系推出差的上界。 -/
theorem subLeLog_3 {S : MSS → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocEq_63 : Loc fun ω => S ω % q := h.comp (· % q)
  have locGt : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pairV (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    logBdLe (hLocEq_63.evalEqZero locGt) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := addBd24 hLocEq_63 locGt
  have h₃ := logBd28 locGt
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  (add_le_add) (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))
/-- 由coordIdx推出sigmaAux的上界。 -/
theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : sigmaAux q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
/-- 组合各分量定义zMod_115。 -/
def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
/-- 组合各分量定义wfDvdComap。 -/
def wfDvdComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : Fin q := ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩
/-- 用外延性验证LocU。 -/
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : LocU (pairV (wfDvdComap hq l₁) (wfDvdComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := smIndep (coordGt2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this
/-- 按条件分段定义zModInr。 -/
def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]
/-- 用反证法证明所需的Y存在。 -/
theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MSS → Γ} {X : MSS → Fin q}
    {Z : MSS → Δ} (hu : LocU (pairV X Z)) (hi : Indep E (pairV X Z)) :
    ∃ Y : MSS → Fin M, LocU (pairV Y Z) ∧ Indep E (pairV Y Z) ∧ eventProb (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgebraicIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : LocU (pairV U (pairV X Z)) :=
    indepIff.2 ⟨hU, hu, hIndepEqAlgebraicIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (smIndep h₁ e)).1
  · refine (hIndepEqAlgebraicIndependent.elimA hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (indepIff.1 hu).1
    refine (mesSmLe fun ω hω => ?_).trans ((cardBound_28 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [zModInr, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn
/-- 由整数约束推出所需的Y存在。 -/
theorem flatLeCard {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : MSS → Γ}
    (hi : Indep E (pairV (sigmaAux q l₁) (sigmaAux q l₂))) : ∃ Y : MSS → ℕ, (∀ ω, Y ω < q) ∧ LocU (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pairV (fun ω => Y ω / N) (sigmaAux q l₂)) ∧ Indep E (pairV Y (sigmaAux q l₂)) ∧
      eventProb (fun ω => sigmaAux q l₁ ω ≠ Y ω) ≤ N / q := by
  have inlInr := NeZero.pos N
  obtain ⟨Y, hu, hY, opTgt⟩ := pderivEqAeval (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN inlInr) inlInr)
    (Nat.div_mul_le_self q N) (neZeroInj hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pairV, Prod.mk.injEq, wfDvdComap, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zMod_115 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zMod_115 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (indepIff (E := fun ω => (zMod_115 N).symm (Y ω).modNat)
    (E' := pairV (fun ω => (Y ω).divNat) (wfDvdComap hq l₂))).1 (smIndep hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, opTgt.trans ?_⟩
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pairV, Prod.mk.injEq, wfDvdComap, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) inlInr
    omega
end APF.Ultralimits.NatLtLtMul
end
end

/- P.M35848 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open RMA ResGeo
section Weights
variable {n : ℕ} {σ : Type}
/-- 逐点定义szpiroCount。 -/
def szpiroCount (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2
/-- 化简后证明和式恒等式。 -/
theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
/-- 逐点验证和式恒等式。 -/
theorem szpiroCountEq (s t : σ → ℝ≥0) : szpiroCount n (s + t) = szpiroCount n s + szpiroCount n t := by
  funext q
  simp only [szpiroCount, top, Pi.add_apply]
  split_ifs <;> simp
/-- 化简后证明和式至多为一。 -/
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
/-- 整理多项式得和式恒等式。 -/
theorem szpiroCountEqSum [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (szpiroCount n s x : ℝ) * cardEqT σ n κ x y * szpiroCount n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, szpiroCount, topEqLast, apply_ite NNReal.toReal, cardEqT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点定义zeta。 -/
def zeta (ζ : BotCases W n) (E : MSS → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2
omit [NeZero p] in
/-- 改写后证明SmComb。 -/
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MSS → Δ} (h : Loc Z) : SmComb W Z (lab W c Z) :=
  ⟨(topBot7 _).stepBd c fun t => FMS.sMem3 (.gen ⟨_, t, setoidKer h, rfl⟩),
    fun g hg => by rw [labEqZ W g c h, hg]⟩
omit [NeZero p] in
/-- 由topBot7推出SmComb。 -/
theorem topBot_9 {Δ : Type} (Z : MSS → Δ) : SmComb W Z 0 := ⟨(topBot7 _).stepEqBot, fun g _ => valEqZero4 g⟩
variable (h : SmOnePt ζ κ κ₁ l)
include h
section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
include hE
/-- 改写后证明两项为零。 -/
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← RMA.valEqZero3 (ζ E 0), ← h.smul E 0 0 hE, smul_zero]
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RMA.cPair (ζ E (szpiroCount n s)) (ζ E (szpiroCount n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
/-- 化简后证明和式恒等式。 -/
theorem mat173 (a b c : σ × Fin n → ℝ≥0) :
    RMA.cPair (ζ E a) (ζ E (b + c)) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 逐点验证szpiroCount恒等式。 -/
theorem szpiroCountEqZeta (α : σ) : ζ E (szpiroCount n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [szpiroCount, top, this]
variable {Δ : Type} {Z : MSS → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
/-- 整理多项式得RMA.cPair恒等式。 -/
theorem matrixEq_287 (hy : SmComb W Z y) (hy' : SmComb W Z y') (a b : σ × Fin n → ℝ≥0) :
    RMA.cPair ((APF.RMA.box (ζ E a) (y))) ((APF.RMA.box (ζ E b) (y'))) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y' := by
  have norm : ∀ a {y}, SmComb W Z y → RMA.radius ((APF.RMA.box (ζ E a) (y))) ^ 2 = RMA.radius (ζ E a) ^ 2 + RMA.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valEqZero87 h hE, boxEqTop] at this
  rw [RMA.cPair, RMA.cPair, RMA.cPair, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
/-- 整理多项式得APF.RMA.box恒等式。 -/
theorem addEq_278 (hy : SmComb W Z y) (a b : σ × Fin n → ℝ≥0) : (APF.RMA.box ((APF.RMA.box (ζ E a) (y))) (ζ E b)) = (APF.RMA.box (ζ E (a + b)) (y)) := by
  have left := fun a => matrixEq_287 h hE hi hy hy a
  have right := fun a b => matrixEq_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matEqZero, add_zero] at right
  have add := mat173 h hE (a + b) a b
  have sq : RMA.radius ((APF.RMA.box ((APF.RMA.box (ζ E a) (y))) (ζ E b))) ^ 2 = RMA.radius ((APF.RMA.box (ζ E (a + b)) (y))) ^ 2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow ((APF.RMA.box (_) (y))), left, left, right, matEqPow (ζ E (a + b)), h.add E a b hE,
      powEqMat, matEqPow]
    ring
  refine (wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matEqPow, left, left, right, add]
  ring
end Family
section One
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E)
include hE
/-- 化简后证明幂恒等式。 -/
theorem zetaEqMul : RMA.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
/-- 改写后证明RMA.radius恒等式。 -/
theorem zetaEqMul_2 : RMA.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valNN _)]
/-- 由h.zMod_5推出zeta恒等式。 -/
theorem zetaEq (g : sgEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
/-- 改写后证明SmComb。 -/
theorem zetaAux_3 {Δ : Type} {Z : MSS → Δ} (hZImpl : DetBy E Z) : SmComb W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), StabFix.mono (fun g hg => by rw [zetaEq h hE, hg]) hZImpl⟩
/-- 由hE推出和式恒等式。 -/
theorem zetaEq_3 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    (APF.RMA.box (zeta ζ (fun ω => E ω + f (Z ω))) (lab W l Z)) = (APF.RMA.box (zeta ζ E) (lab W l Z)) := h.submoduleZMod_22 E Z f _ hE hi topLeOne
/-- 借助单调性证明距离的上界。 -/
theorem distLeMul_36 {E' : MSS → ZMod (p ^ n)} (hEImpl : LocU E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqMul_31 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matE2, ← this]
  rfl
end One
section Two
/-- 逐点验证APF.RMA.box恒等式。 -/
theorem zetaEqSzpiroCount {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))) = ζ E (szpiroCount n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq]
  congr 2
  funext α
  fin_cases α <;> simp
/-- 逐点验证和式恒等式。 -/
theorem zetaEq_2 {A B : MSS → ZMod (p ^ n)} (hu : LocU (pairV A B)) :
    (APF.RMA.box (zeta ζ (fun ω => A ω + B ω)) (zeta ζ B)) = (APF.RMA.box (zeta ζ A) (zeta ζ B)) := by
  have h₁ : LocU fun ω α => ![A, B] α ω := coordGt2.2 hu
  have h₂ : LocU fun ω α => ![fun ω => A ω + B ω, B] α ω := coordGt2.2 (addGt2 hu)
  refine (zetaEqSzpiroCount h h₂).trans (Eq.trans ?_ (zetaEqSzpiroCount h h₁).symm)
  rw [← h.mvPDvdEval ![A, B] (szpiroCount n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two
end APF.Ultralimits.NatLtLtMul
end
end

/- P.M74502 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA NatLtLtMul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点定义该量。 -/
def isHomogeneousDvdCastRingHom (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
/-- 逐点定义valuationBound_7。 -/
def valuationBound_7 (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2
omit [NeZero p] in
/-- 逐点验证和式恒等式。 -/
private theorem zetaEq_4 (E : Fin 2 → MSS → ZMod (p ^ n)) :
    isHomogeneousDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
/-- 由定义得赋值恒等式。 -/
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MSS → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (szpiroCount n ![2, 1]) := rfl
/-- 改写后证明赋值恒等式。 -/
private theorem valuationBoundEqMul_3 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    RMA.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num
/-- 逐点验证hP。 -/
theorem evalEqOnePoint_2 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    let hP := evalE7 p (onePt2 _) (isHomogeneousDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RMA.radius hP ^ 2 := by
  intro hP
  have three := evalEqOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = (APF.RMA.box (zeta ζ (E 0)) (((APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))))) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaEq_2 h (coordGt2.1 hE), ← zetaEq_4] at three
  have hcoordEach := matBd hP (zeta ζ (E 0)) ((APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))))
  rw [← split, matE hP (zeta ζ _), matE hP ((APF.RMA.box (_) (_)))] at hcoordEach
  rw [intIoi, valuationBoundEqMul_3 h hE]
  linarith
section zetaAux_14
variable (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
/-- 逐点定义submAux_480。 -/
private def submAux_480 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω, sigmaAux q l₂]
/-- 化简后证明ResGeo.DetBy。 -/
private theorem submSigma (v : Fin 3) : ResGeo.DetBy (submAux_480 q l₁ l₂ v) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submAux_480, e₁, e₂]
/-- 用幂运算定义shift。 -/
private def shift (E : Fin 2 → MSS → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MSS) : ZMod (p ^ n) :=
  E α ω + ![(sigmaAux q l₁ ω : ZMod (p ^ n)), sigmaAux q l₂ ω] α
omit [NeZero p] in
include hq hi in
/-- 由线性关系推出和式的上界。 -/
private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist ((APF.RMA.box (z v) (lab W l (submAux_480 q l₁ l₂ v)))) ((APF.RMA.box (z v) (filterAux_4 W l q l₁ l₂ v))) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω := hi.2.1.rootConjecture (submSigma 1)
  have carry : dist (ResGeo.entF W fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω) (ResGeo.entF W fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResGeo.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBd (z 1) (lab W l (submAux_480 q l₁ l₂ 1)) (z 1) (filterAux_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterAux_4 W l q l₁ l₂ 0 = lab W l (submAux_480 q l₁ l₂ 0) from rfl,
    show filterAux_4 W l q l₁ l₂ 2 = lab W l (submAux_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))
include h hE hi in
/-- 逐点验证APF.RMA.box恒等式。 -/
private theorem labEq_21 {g : APF.Ultralimits.sgEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) = ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (v : Fin 3) :
    g • ((APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v)))) = (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v))) := by
  obtain ⟨u₀, u₁, -⟩ := ResGeo.indepIff.1 (coordGt2.1 hE)
  have u : ∀ v, LocU (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResGeo.indepIff.1 (addGt2 (coordGt2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submAux_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submAux_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submAux_480, h₀, h₁, add_add_add_comm]
  rw [ResGeo.isoWithEq, (lab_7 l ind.2.1).2.mono (submSigma v) g hW]
  exact (congrArg (fun x => APF.RMA.box x (lab W l (submAux_480 q l₁ l₂ v))) ((zetaEq h (u v) g).trans (congrArg _ move))).trans (zetaEq_3 h (u v) ind Nat.cast)
omit [Fact p.Prime] in
include hE hi in
/-- 由hi.mvPDvdEval推出LocU等条件同时成立。 -/
private theorem shiftGt : (LocU fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) :=
  hi.mvPDvdEval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
include h hE hq hi in
/-- 逐点验证赋值的上界。 -/
private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ δ) :
    dist ((APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂))) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResGeo.locE5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (lab W l (submAux_480 q l₁ l₂ v)))) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalEqEq_7 p W g injectiveOnePoint]
    simp only [labEq_21 h hE hi hg' hW]
  have move : g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) := by
    rw [ResGeo.isoWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have opTgt : dist h₀ ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBd22 p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))) = dist h₀ ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) := by
    rw [← dist_smul g h₀ ((APF.RMA.box (_) (_))), fix]
  rw [← move]
  linarith [dist_triangle_left (g • ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) h₀]
include h hE hi in
/-- 改写后证明赋值恒等式。 -/
private theorem matrixEqMul_44 : RMA.cPair (zeta ζ (E 0)) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = 2 * (n * κ) := by
  have := matrixEq_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (szpiroCount n (Pi.single 0 1)) (szpiroCount n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this
include h hE in
/-- 由线性关系推出赋值的上界。 -/
private theorem matrixLeMul_8 {Δ : Type} {A : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hA : LocU A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResGeo.pairV A Z)) (c : ℝ≥0) :
    RMA.cPair (zeta ζ fun ω => A ω + E 0 ω) ((APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z)))) ≤ c * (n * κ₁) := by
  have u₀ : LocU (E 0) := (ResGeo.indepIff.1 (coordGt2.1 hE)).1
  have u : LocU (ResGeo.pairV A (E 0)) := ResGeo.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specA : ResGeo.SmComb W (ResGeo.pairV A Z) (zeta ζ A) := zetaAux_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResGeo.SmComb W (ResGeo.pairV A Z) (lab W c (ResGeo.pairV A Z)) := lab_7 c hi.2.1
  have evalBd := distBd (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) ((APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z)))) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaEq_2 h u, boxMidEqL (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addEq_278 h hE hi fL] at evalBd
  have sq := pow_le_pow_left₀ dist_nonneg evalBd 2
  rw [h.prod E _ _ _ _ _ hE hi specA fL, h.add E _ _ hE, boxMidEqL (ζ E _), dist4, intIoi, intIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResGeo.indepIff.1 (addGt2 u)).1,
    ← matEqPow ((APF.RMA.box (_) (_))), matrixEq_287 h hE hi fL fL, matEqPow, matEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith
include h hE hq hi in
/-- 用外延性验证赋值的上界。 -/
private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RMA.cPair (zeta ζ (shift E q l₁ l₂ 0)) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have padicNormPLtOne : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYDvdQ, hA, hAZ, hY, opTgt⟩ := flatLeCard (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace opTgt := opTgt.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have binBd : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((powLeBinEntropy h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : ResGeo.DetBy (ResGeo.pairV Y (sigmaAux q l₂))
      (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂))) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have univ6 : ResGeo.DetBy (ResGeo.pairV (fun ω => (Y ω : ZMod (p ^ n))) (ResGeo.pairV (fun ω => Y ω / p ^ n) (sigmaAux q l₂)))
      (ResGeo.pairV Y (sigmaAux q l₂)) := fun ω ω' e => by
    simp only [ResGeo.pairV, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := matrixLeMul_8 h hE hA hAZ (hY.mono (fun _ _ e => e) univ6) (3 / 2 * l)
  rw [show lab W _ _ = lab W _ (ResGeo.pairV Y (sigmaAux q l₂)) from congrArg (_ • ·) (ResGeo.leBdEq univ6 back)] at exact
  have impMulDivCan : LocU (shift E q l₁ l₂ 0) := (ResGeo.indepIff.1 (coordGt2.1 (shiftGt hE hi).1)).1
  have hZModEqIndepIff : LocU fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (ResGeo.indepIff.1 (addGt2 (ResGeo.indepIff.2
    ⟨hA, (ResGeo.indepIff.1 (coordGt2.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (univ6 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have derivationRatFunc_2 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (distLeMul_36 h impMulDivCan hZModEqIndepIff).trans (mul_le_mul_of_nonneg_left (binBd
      (ResGeo.binBd2 ((impMulDivCan.1.evalEqZero hZModEqIndepIff.1).comp fun x => x.1 - x.2) 0) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω ?_).trans opTgt) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have mvPLeRk : ∀ {Z : MSS → ℕ}, (∀ ω, Z ω < q) → (Set.range (ResGeo.pairV Z (sigmaAux q l₂))).ncard ≤ q ^ 2 := fun hZImpl => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hZImpl ω, sigmaLtQ hq]
  have logLePow_31 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have differentiableOnGtEval : dist (labSigma W l q l₁ l₂) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))) ≤ 3 * l * η := by
    have h₁ := binBd (ResGeo.subLeBinEntropy hi.2.1 hY.2.1 (mvPLeRk (sigmaLtQ hq l₁))) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have h₂ := binBd (ResGeo.subLeBinEntropy hY.2.1 hi.2.1 (mvPLeRk hYDvdQ)) (valNonneg6 _)
      ((mesSmLe fun ω hω e => hω (Prod.ext e.symm rfl)).trans opTgt) (Real.log_natCast_nonneg _) logLePow_31
    have swap := ResGeo.logBdLe (hY.2.1.evalEqZero hi.2.1) (Z' := ResGeo.pairV (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (ResGeo.pairV Y (sigmaAux q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (distBd73 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have val7 : RMA.radius ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RMA.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RMA.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matLeDist ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))
    ((APF.RMA.box (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))))
  have dp := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matE ((APF.RMA.box (_) (_))), matE ((APF.RMA.box (_) (_)))] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul val7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith
end zetaAux_14
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeLog_6 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBd := matLeDist (zeta ζ (shift E q l₁ l₂ 0)) ((APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)))
    ((APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)))
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResGeo.indepIff.1 (coordGt2.1 hEImpl)).1] at evalBd
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]
end APF.Ultralimits
end
end
