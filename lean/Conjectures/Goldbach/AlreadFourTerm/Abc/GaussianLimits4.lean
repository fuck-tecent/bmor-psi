import Conjectures.Goldbach.AlreadFourTerm.Abc.SuccessiveDistances
import Conjectures.Goldbach.AlreadFourTerm.Abc.GeneralPosition
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M77111 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triEqEvalEq (x y z : M.F) : triA p x y z = evalE7 p (onePt2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePt2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePt2]
  rw [triA, evalE7, nodes]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvAux)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePt2]
theorem evalEqEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RMA.radius (evalE7 p (onePt2 K) ![x, y, z] s) = RMA.radius (triA p x y z) := by
  rw [triEqEvalEq, evalEqEq_10 hM p injectiveOnePoint _ s]
theorem triEq_2 (W : GsGeo K) (g : sgEquiv) (x y z : W.M.F) : g • triA p x y z = triA p (g • x) (g • y) (g • z) := by
  rw [triEqEvalEq, triEqEvalEq, evalEqEq_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl
theorem triEqZero : triA p (0 : M.F) 0 0 = 0 := by
  simp only [triA, ite_self, valEqZero45]
theorem triEq_4 {n n' x y z : M.F} (hn : L2F.IsOpp n n') (hx : L2F.stepCan n n' x) (hy : L2F.stepCan n n' y)
    (hz : L2F.stepCan n n' z) (a b c : ℝ≥0) :
    triA p (APF.RMA.box x (a • n)) (APF.RMA.box y (b • n)) (APF.RMA.box z (c • n)) = (APF.RMA.box (triA p x y z) ((a + b + c) • n)) := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs; exact hx; exact hy; exact hz) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triA, triA]
  convert keep using 3 with v
  split_ifs <;> rfl
theorem triEq_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂) :
    triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂) = (APF.RMA.box (APF.RMA.box ((2 : ℝ≥0) • x₁) ((2 : ℝ≥0) • x₂)) ((2 : ℝ≥0) • x₃)) := by
  have zero : ∀ {n n' : M.F}, L2F.IsOpp n n' → L2F.stepCan n n' 0 := fun h => h.iffStepComm.2 (evalIff_2 _ _)
  have e₁ := triEq_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triEq_4 p o₂ keepAux (zero o₂) keepAux 0 1 1
  have e₃ := triEq_4 p curA keepAux_2 keepAux_3 (curA.stepA keepAux_2 keepAux_3) 1 1 0
  simp only [one_smul, RMA.valEqZero3, boxEqTop, xIdL, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]
theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂)
    (i₁₂ : RMA.cPair x₁ x₂ = 0) (hMatrixEqZero_8 : RMA.cPair x₃ x₁ = 0) (hMatrixEqZero_9 : RMA.cPair x₃ x₂ = 0) :
    RMA.radius (triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂)) ^ 2 =
      4 * (RMA.radius x₁ ^ 2 + RMA.radius x₂ ^ 2 + RMA.radius x₃ ^ 2) := by
  rw [triEq_6 p o₁ o₂ curA keepAux keepAux_2 keepAux_3, ← boxE, ← boxE, val3, mul_pow, powEqMat, powEqMat,
    RMA.matE _ x₃, curA.matE15 keepAux_2 keepAux_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring
end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end
/- P.M71135 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q : ℕ} [NeZero q]
theorem oneInfty4 {Γ : Type} (Z : MSS → Γ) : lab W l Z = l • entF W Z := rfl
omit [Field K] in
theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MSS → Γ} (h : LocU E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : LocU fun ω => f (E ω) :=
  h.comp (cardEqSubtype (AddMonoidHom.mk' f add) gEqInl)
section IsCMCond
variable {U V : MSS → ZMod q}
theorem labEqLog (h : LocU U) : RMA.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]
omit [Field K] in
theorem addGt2 (h : LocU (pairV U V)) : LocU (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩
theorem labEq_10 (h : LocU (pairV U V)) : (APF.RMA.box (lab W l U) (lab W l V)) = lab W l (pairV U V) := by
  rw [oneInfty4, oneInfty4, oneInfty4, (entropyindep (indepIff.1 h).2.2).1, boxE]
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
theorem coordEqValBound (a : ℕ) : entF W (coordVar q a) = W.F (PathP.F (coordPart {coordIdx q a})) :=
  congrArg (fun Y => W.F (PathP.F Y)) (coordAuxL hq a)
theorem labCoord (a : ℕ) : L2F.IsOpp (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) := by
  rw [oneInfty4, coordEqValBound hq]
  exact (W.valBd30 _).smul l
theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2F.stepCan (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset MAI) {coordIdx q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBdL := W.valBd40 PathP.evalIff6 (PathP.zeroLeOneMove (Y := coordPart {coordIdx q b}) le_rfl) hd
  rw [PathP.add_comm', PathP.aevalIffEqX] at comapBdL
  rw [oneInfty4, oneInfty4, coordEqValBound hq, coordEqValBound hq]
  exact (W.valBd30 _).smulStepH ((W.valBd30 _).smulStep comapBdL l) l
end NameKind
def natDeg (X Y Z : MSS → ZMod q) : Fin 4 → Fin 4 → MSS → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]
omit [NeZero q] in
theorem finCasesEq_7 (X Y Z : MSS → ZMod q) (i j : Fin 4) : natDeg X Y Z i j = natDeg X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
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
  have hValEqEq_4 : LocU (pairV Y X) := addMonoidHomMkGt valE2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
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
    ((RMA.matE _ _).trans (suppE hValEqEq_4)) ((RMA.matE _ _).trans (suppE hPowEqLeMulOfOneLeLeft_3))
    ((RMA.matE _ _).trans (suppE hFinrankEqEq))
  have count := triBound W.mass (fun i j => lab W l (natDeg X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDeg, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labEq_12 W l ho hPowEqLeMulOfOneLeLeft_3, labEq_12 W l ho hFinrankEqEq, labEq_12 W l ho hValEqEq_4,
    boxMidEqL (lab W l Y) (lab W l X), h₀, powEqMat, powEqMat, powEqMat, suppE hPowEqLeMulOfOneLeLeft_3, suppE hFinrankEqEq,
    RMA.matE, suppE hValEqEq_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankEqEq, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt2 hValEqEq_4)] at count
  linarith
end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end
/- P.M02445 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinFm.toZeroMat (N v)) {s : K × K} (hs : s ≠ 0) :
    suppMonomialD3 hM N D.z s = (D.h hM).fiber s :=
  suppMonomialEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
def mat228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem matrixEq_237 (K : Type) [Field K] (v : Fin 3) : BinFm.toZeroMat (onePt2 K v) = matZ K (mat228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePt2, BinFm.toZeroMat, mat228, matZ]
theorem matrixEqOne_34 (v : Fin 3) : (mat228 v).det = 1 := by
  fin_cases v <;> simp [mat228]
theorem matLeOne (v : Fin 3) : maxAbs (mat228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [mat228]
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
variable {A : AGG} {Γ : Type} {Z : MSS → Γ} {I : Finset MAI} {l : ℝ≥0} {ρ : ℕ}
theorem labEq_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFil P (lab A.toGsGeo l Z) = lab (A.res P) l Z := by
  rw [lab, AGG.resE, AGG.resEq_18 P (ResGeo.setoidKer h), lab]
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFil P (mat12 ρ y) = mat12 ρ (A.reduceFil P y) := by
  rw [mat12, mat12, AGG.res10, AGG.resEq_24]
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
theorem lab_5 {d : ArakDeg A} {C : ℝ} (hA : d.NumMap C) (h : Loc Z) : A.IsFinGenerated (mat12 ρ (lab A.toGsGeo l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RMA.valEqZero3]
    exact (AGG.IsFinGenerated.aevalIff.inlBd 0 one_pos).inlLeDist ρ
  · exact (labBound hA hl h.choose_spec).1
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
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
def sigmaAux (q l : ℕ) : MSS → ℕ := fun ω => ω (ResGeo.coordIdx q l)
def filterAux_4 {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (sigmaAux q l₁), lab W l fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, lab W l (sigmaAux q l₂)]
def labSigma {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂))
def submodAux_226 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q, sigmaAux q l₂]
def filterLab (q l₁ l₂ : ℕ) : Finset MAI := {ResGeo.coordIdx q l₁, ResGeo.coordIdx q l₂}
section NameKind
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem filterEqLab {K : Type} [Field K] (W : GsGeo K) (v : Fin 3) : filterAux_4 W l q l₁ l₂ v = lab W l (submodAux_226 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOnA : DependsOn (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  simp only [ResGeo.pairV, sigmaAux, h (ResGeo.coordIdx q l₁) (by simp [filterLab]), h (ResGeo.coordIdx q l₂) (by simp [filterLab])]
theorem dependsOnSubmod_3 (v : Fin 3) : DependsOn (submodAux_226 q l₁ l₂ v) (filterLab q l₁ l₂ : Set MAI) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOnA h)
  fin_cases v <;> simp [submodAux_226, h₁, h₂]
theorem resEqFilter {A : AGG} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFil P (filterAux_4 A.toGsGeo l q l₁ l₂ v) = filterAux_4 (A.res P) l q l₁ l₂ v := by
  rw [filterEqLab, filterEqLab, labEq_8 P ⟨_, dependsOnSubmod_3 v⟩]
theorem resEqLabSigma {A : AGG} (P : Nat.Primes) :
    A.reduceFil P (labSigma A.toGsGeo l q l₁ l₂) = labSigma (A.res P) l q l₁ l₂ :=
  labEq_8 P ⟨_, dependsOnA⟩
private theorem sigmaEqCoord (hq : 2 ≤ q) (a : ℕ) : sigmaAux q a = fun ω => (ResGeo.coordVar q a ω).val := funext fun ω => by
  have lt : (ω (ResGeo.coordIdx q a) : ℕ) < q - 2 + 2 := (ω (ResGeo.coordIdx q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem coordAux_6 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : LocU (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) :=
  PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt (ResGeo.coordGt hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
variable {K : Type} [Field K] (W : GsGeo K)
private theorem labEq_11 {Γ Δ : Type} (Z : MSS → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (ResGeo.leBdEq (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem filterEqLab_2 [NeZero q] (hq : 2 ≤ q) : filterAux_4 W l q l₁ l₂ =
    ![lab W l (ResGeo.coordVar q l₁), lab W l (ResGeo.coordVar q l₁ + ResGeo.coordVar q l₂), lab W l (ResGeo.coordVar q l₂)] := by
  simp only [filterAux_4, sigmaEqCoord hq, ← ZMod.val_add, labEq_11 W _ (ZMod.val_injective q)]
  rfl
private theorem labSigmaEqLab [NeZero q] (hq : 2 ≤ q) :
    labSigma W l q l₁ l₂ = lab W (3 / 2 * l) (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) := by
  rw [labSigma, sigmaEqCoord hq, sigmaEqCoord hq]
  exact labEq_11 W (ResGeo.pairV (ResGeo.coordVar q l₁) (ResGeo.coordVar q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end NameKind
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
    exact ⟨PerfectRingCoprimeTwoLeftTheory.labEqLog W l hZImpl, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [labSigmaEqLab W hq, labEqPow W _ valE2.1, valE2.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [filterEqLab_2 W hq]
    fin_cases v
    · exact nested (ResGeo.indepIff.1 valE2).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (PerfectRingCoprimeTwoLeftTheory.addGt2 valE2) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (ResGeo.indepIff.1 valE2).2.1 fun _ _ e => congrArg Prod.snd e
theorem distLeLog_3 {K : Type} [Field K] (W : GsGeo K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (mat12 ρ (filterAux_4 W l q l₁ l₂ v)) (filterAux_4 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (submodAux_226 q l₁ l₂ v) := ⟨_, dependsOnSubmod_3 v⟩
  rw [← ((labSigmaEqLog W l hq h).2 v).1, filterEqLab, labEqPow _ _ loc, dist_comm]
  exact distLePow_11 _ l loc hρ
theorem evalEqLeLog {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : GsGeo K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    RMA.radius (evalE7 2 (onePt2 K) (filterAux_4 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [filterEqLab_2 W (by omega), PerfectRingCoprimeTwoLeftTheory.evalEqEqTri 2 W.mass]
  exact PerfectRingCoprimeTwoLeftTheory.triLeLog W l (by omega) ho (coordAux_6 (by omega) h)
theorem massLeLog {A : AGG} {d : ArakDeg A} {C} (hA : d.NumMap C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) (fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := massBound hA (y := fun v => mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v))
    (fun v => filterEqLab A.toGsGeo v ▸ lab_5 hA ⟨_, dependsOnSubmod_3 v⟩) (fun v => supportMonomMatrix ρ _) P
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
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG}
abbrev massOnePoint (A : AGG) (y : Fin 3 → A.M.F) : A.M.F := suppMonomialD3 A.mass (onePt2 ℚ) y (0, 1)
abbrev resAux_9 (A : AGG) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalE7 (K := AlgebraicClosure (ZMod P)) P (onePt2 _) w (0 : AlgebraicClosure (ZMod P))
def logAux_66 (d : ArakDeg A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))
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
theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinFm.IntStep (y v) ρ) (hf : ∀ v, BinFm.IntStep (f v) ρ)
    {I I' : Finset MAI} (hI' : Disjoint I I')
    (wyA : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f)) := by
  obtain ⟨D'', hAlgIndependentEqBy, complexAux_12, -⟩ := equivFinE (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexAux_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyA wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexAux_12) _ (valueNeZero_108 ℚ)
theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinFm.IntStep (f v) ρ) (u : A.M.F) :
    ∑ v, RMA.cPair (f v) u ≤ RMA.cPair (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinE (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinFm.aId D _ (valueNeZero_108 ℚ) u
end APF.Ultralimits
end
end
/- P.M27851 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {A : AGG} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev finiteTypeEqSpec (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := mat12 ρ (filterAux_4 A.toGsGeo l q l₁ l₂ v)
theorem distLeLog_4 (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (finiteTypeEqSpec A l q l₁ l₂ ρ v) (filterAux_4 A.toGsGeo l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  distLeLog_3 _ hq h hρ v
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
  have low := matrixBound_76 (f := finiteTypeEqSpec A l q l₁ l₂ ρ) (fun v => supportMonomMatrix ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (valNN u), intIoi]
  have := pow_le_pow_left₀ (valNN _) up 2
  nlinarith [one 0, one 1, one 2]
theorem distBound_139 (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : massOnePoint A (fun v => (APF.RMA.box (y v) (f v))) = (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) ≤ 1)
    (h₂ : dist (A.reduceFil P (massOnePoint A fun v => (APF.RMA.box (y v) (f v)))) (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) ≤ 1)
    (h₃ : dist (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f))) (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) ≤ 1)
    (h₄ : dist (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) ≤ 1) :
    dist (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u)) ≤
      2 * ∑ v, dist (A.reduceFil P (y v)) (w v) + (6 + 3 * δ + dist (massOnePoint A f) u) := by
  have red : ∀ x x', dist (A.reduceFil P x) (A.reduceFil P x') ≤ dist x x' := fun x x' => by
    simpa using (AGG.distBd3 P).dist_le_mul x x'
  have evalBd : ∀ z z', dist (resAux_9 A P z) (resAux_9 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (distBd22 P injectiveOnePoint z z' _).1
  have lab : ∀ v, dist (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v))) ≤
      dist (A.reduceFil P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.reduceFil P (APF.RMA.box (y v) (f v))) (APF.RMA.box (A.reduceFil P (y v)) (A.reduceFil P (f v))) (APF.RMA.box (w v) (A.reduceFil P (f' v)))
    linarith [distBd (A.reduceFil P (y v)) (A.reduceFil P (f v)) (w v) (A.reduceFil P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := evalBd (fun v => A.reduceFil P (APF.RMA.box (y v) (f v))) fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))
  have s₂ := evalBd (fun v => A.reduceFil P (y v)) w
  have s₃ := distBd (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f)) (resAux_9 A P w) (A.reduceFil P u)
  have s₄ := dist_triangle (A.reduceFil P (massOnePoint A y)) (resAux_9 A P fun v => A.reduceFil P (y v)) (resAux_9 A P w)
  have s₅ := dist_triangle4 (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (APF.RMA.box (A.reduceFil P (massOnePoint A y)) (A.reduceFil P (massOnePoint A f))) (APF.RMA.box (resAux_9 A P w) (A.reduceFil P u))
  have s₆ := dist_triangle_left (resAux_9 A P fun v => (APF.RMA.box (w v) (A.reduceFil P (f' v)))) (A.reduceFil P (APF.RMA.box (massOnePoint A y) (massOnePoint A f)))
    (resAux_9 A P fun v => A.reduceFil P (APF.RMA.box (y v) (f v)))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [lab 0, lab 1, lab 2, red (massOnePoint A f) u]
end APF.Ultralimits
end
end
/- P.M37323 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open ResGeo
section LocU
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem smIndep {E : MSS → Γ} (h : LocU E) (e : Γ ≃ Δ) : LocU fun ω => e (E ω) := h.comp (uniqueSymmApply e)
theorem singleSumEqSingleGt {E : MSS → Γ} (h : LocU E) : LocU fun ω (_ : Unit) => E ω :=
  smIndep h (Equiv.funUnique Unit Γ).symm
theorem coordGt2 {E : Fin 2 → MSS → Γ} : (LocU fun ω α => E α ω) ↔ LocU (pairV (E 0) (E 1)) := by
  refine ⟨fun h => smIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert smIndep h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem addGt2 [AddCommGroup Γ] {A B : MSS → Γ} (h : LocU (pairV A B)) : LocU (pairV (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := indepIff.1 h
  obtain ⟨h₁, h₂⟩ := hi.mvPDvdEval hA fun b => Equiv.addRight b
  exact indepIff.2 ⟨h₁, hB, h₂⟩
theorem cardBound_28 {E : MSS → Γ} (h : LocU E) (A : Finset Γ) :
    eventProb (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, prodMes.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [eventProb, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
end LocU
theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
theorem mesSmLe {A A' : MSS → Prop} (h : ∀ ω, A ω → A' ω) : eventProb A ≤ eventProb A' := measureReal_mono h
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
theorem powLeBinEntropy {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  (add_le_add) (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))
theorem sigmaLtQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : sigmaAux q l ω < q :=
  (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zMod_115 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def wfDvdComap {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : MSS) : Fin q := ⟨sigmaAux q l ω, sigmaLtQ hq l ω⟩
theorem neZeroInj {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : LocU (pairV (wfDvdComap hq l₁) (wfDvdComap hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zMod_115 q (coordVar q l ω) = wfDvdComap hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (sigmaLtQ hq l ω))
  have := smIndep (coordGt2.1 (coordGt hq ⟨_, inj⟩)) ((zMod_115 q).prodCongr (zMod_115 q))
  simpa [he] using this
def zModInr {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]
theorem pderivEqAeval {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : MSS → Γ} {X : MSS → Fin q}
    {Z : MSS → Δ} (hu : LocU (pairV X Z)) (hi : Indep E (pairV X Z)) :
    ∃ Y : MSS → Fin M, LocU (pairV Y Z) ∧ Indep E (pairV Y Z) ∧ eventProb (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hIndepEqAlgIndependent⟩ := isRatLeSqrt (Fin M) (hi.1.evalEqZero hu.1)
  have h₁ : LocU (pairV U (pairV X Z)) :=
    indepIff.2 ⟨hU, hu, hIndepEqAlgIndependent.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (zModInr h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (zModInr h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (indepIff (E' := fun ω => (zModInr h (X ω, U ω)).2).1 (smIndep h₁ e)).1
  · refine (hIndepEqAlgIndependent.elimA hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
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
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.NatLtLtMul
open RMA ResGeo
section Weights
variable {n : ℕ} {σ : Type}
def szpiroCount (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2
theorem topEqLast (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem szpiroCountEq (s t : σ → ℝ≥0) : szpiroCount n (s + t) = szpiroCount n s + szpiroCount n t := by
  funext q
  simp only [szpiroCount, top, Pi.add_apply]
  split_ifs <;> simp
theorem topLeOne : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [topEqLast]
theorem topEqMul (κ : ℝ) : eNNRealLeMetric n κ (top n 1) = n * κ := by
  cases n <;> simp [eNNRealLeMetric, topEqLast, apply_ite NNReal.toReal]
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
def zeta (ζ : BotCases W n) (E : MSS → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2
omit [NeZero p] in
theorem lab_7 (c : ℝ≥0) {Δ : Type} {Z : MSS → Δ} (h : Loc Z) : SmComb W Z (lab W c Z) :=
  ⟨(topBot7 _).stepBd c fun t => FMS.sMem3 (.gen ⟨_, t, setoidKer h, rfl⟩),
    fun g hg => by rw [labEqZ W g c h, hg]⟩
omit [NeZero p] in
theorem topBot_9 {Δ : Type} (Z : MSS → Δ) : SmComb W Z 0 := ⟨(topBot7 _).stepEqBot, fun g _ => valEqZero4 g⟩
variable (h : SmOnePt ζ κ κ₁ l)
include h
section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
include hE
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← RMA.valEqZero3 (ζ E 0), ← h.smul E 0 0 hE, smul_zero]
theorem matrixEqSum_12 (s t : σ → ℝ≥0) :
    RMA.cPair (ζ E (szpiroCount n s)) (ζ E (szpiroCount n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, szpiroCountEqSum]
theorem mat173 (a b c : σ × Fin n → ℝ≥0) :
    RMA.cPair (ζ E a) (ζ E (b + c)) = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem szpiroCountEqZeta (α : σ) : ζ E (szpiroCount n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [szpiroCount, top, this]
variable {Δ : Type} {Z : MSS → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem matrixEq_287 (hy : SmComb W Z y) (hy' : SmComb W Z y') (a b : σ × Fin n → ℝ≥0) :
    RMA.cPair (APF.RMA.box (ζ E a) y) (APF.RMA.box (ζ E b) y') = RMA.cPair (ζ E a) (ζ E b) + RMA.cPair y y' := by
  have norm : ∀ a {y}, SmComb W Z y → RMA.radius (APF.RMA.box (ζ E a) y) ^ 2 = RMA.radius (ζ E a) ^ 2 + RMA.radius y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (topBot_9 Z)
    rwa [valEqZero87 h hE, boxEqTop] at this
  rw [RMA.cPair, RMA.cPair, RMA.cPair, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem addEq_278 (hy : SmComb W Z y) (a b : σ × Fin n → ℝ≥0) : (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) = (APF.RMA.box (ζ E (a + b)) y) := by
  have left := fun a => matrixEq_287 h hE hi hy hy a
  have right := fun a b => matrixEq_287 h hE hi hy (topBot_9 Z) a b
  simp only [boxEqTop, matEqZero, add_zero] at right
  have add := mat173 h hE (a + b) a b
  have sq : RMA.radius (APF.RMA.box (APF.RMA.box (ζ E a) y) (ζ E b)) ^ 2 = RMA.radius (APF.RMA.box (ζ E (a + b)) y) ^ 2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow (APF.RMA.box _ y), left, left, right, matEqPow (ζ E (a + b)), h.add E a b hE,
      powEqMat, matEqPow]
    ring
  refine (wId ((sq_le_sq₀ (valNN _) (valNN _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← matEqPow, left, left, right, add]
  ring
end Family
section One
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E)
include hE
theorem zetaEqMul : RMA.radius (zeta ζ E) ^ 2 = n * κ := by
  simpa [matEqPow] using! matrixEqSum_12 h (E := fun _ : Unit => E) (singleSumEqSingleGt hE) 1 1
theorem zetaEqMul_2 : RMA.radius (zeta ζ E) = √(n * κ) := by
  rw [← zetaEqMul h hE, Real.sqrt_sq (valNN _)]
theorem zetaEq (g : sgEquiv) : g • zeta ζ E = zeta ζ (moveVar g E) := h.zMod_5 _ _ g (singleSumEqSingleGt hE)
theorem zetaAux_3 {Δ : Type} {Z : MSS → Δ} (hZImpl : DetBy E Z) : SmComb W Z (zeta ζ E) :=
  ⟨h.yMembership _ _ (singleSumEqSingleGt hE), StabFix.mono (fun g hg => by rw [zetaEq h hE, hg]) hZImpl⟩
theorem zetaEq_3 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    (APF.RMA.box (zeta ζ (fun ω => E ω + f (Z ω))) (lab W l Z)) = (APF.RMA.box (zeta ζ E) (lab W l Z)) := h.submoduleZMod_22 E Z f _ hE hi topLeOne
theorem distLeMul_36 {E' : MSS → ZMod (p ^ n)} (hEImpl : LocU E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE hEImpl).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast topLeOne
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem matrixEqMul_31 {Δ : Type} {Z : MSS → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    RMA.cPair (zeta ζ E) (lab W c (pairV E Z)) = c * (n * κ₁) := by
  have := h.submoduleZMod_45 E Z (fun q => top n 1 q.2) hE hi
  rw [lab, one_smul, topEqMul] at this
  rw [lab, matE2, ← this]
  rfl
end One
section Two
theorem zetaEqSzpiroCount {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1))) = ζ E (szpiroCount n 1) := by
  rw [← szpiroCountEqZeta h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq]
  congr 2
  funext α
  fin_cases α <;> simp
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
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA NatLtLtMul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def isHomogDvdCastRingHom (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def valuationBound_7 (ζ : BotCases W n) (E : Fin 2 → MSS → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2
omit [NeZero p] in
private theorem zetaEq_4 (E : Fin 2 → MSS → ZMod (p ^ n)) :
    isHomogDvdCastRingHom ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem valuationBoundEqSzpiroCount (E : Fin 2 → MSS → ZMod (p ^ n)) : valuationBound_7 ζ E = ζ E (szpiroCount n ![2, 1]) := rfl
private theorem valuationBoundEqMul_3 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    RMA.radius (valuationBound_7 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← matEqPow, valuationBoundEqSzpiroCount, matrixEqSum_12 h hE]
  norm_num
theorem evalEqOnePoint_2 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω) :
    let hP := evalE7 p (onePt2 _) (isHomogDvdCastRingHom ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (valuationBound_7 ζ E) ^ 2 ≤ 5 * (n * κ) - RMA.radius hP ^ 2 := by
  intro hP
  have three := evalEqOnePoint W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : valuationBound_7 ζ E = (APF.RMA.box (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))) := by
    rw [zetaEqSzpiroCount h hE, ← szpiroCountEqZeta h hE, ← h.add E _ _ hE, ← szpiroCountEq, valuationBoundEqSzpiroCount]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zetaEq_2 h (coordGt2.1 hE), ← zetaEq_4] at three
  have hcoordEach := matBd hP (zeta ζ (E 0)) (APF.RMA.box (zeta ζ (E 0)) (zeta ζ (E 1)))
  rw [← split, matE hP (zeta ζ _), matE hP (APF.RMA.box _ _)] at hcoordEach
  rw [intIoi, valuationBoundEqMul_3 h hE]
  linarith
section zetaAux_14
variable (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
private def submodAux_480 (q l₁ l₂ : ℕ) : Fin 3 → MSS → ℕ := ![sigmaAux q l₁, fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω, sigmaAux q l₂]
private theorem submodSigma (v : Fin 3) : ResGeo.DetBy (submodAux_480 q l₁ l₂ v) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [submodAux_480, e₁, e₂]
private def shift (E : Fin 2 → MSS → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : MSS) : ZMod (p ^ n) :=
  E α ω + ![(sigmaAux q l₁ ω : ZMod (p ^ n)), sigmaAux q l₂ ω] α
omit [NeZero p] in
include hq hi in
private theorem distLeLog_16 (z : Fin 3 → W.M.F) :
    ∑ v, dist (APF.RMA.box (z v) (lab W l (submodAux_480 q l₁ l₂ v))) (APF.RMA.box (z v) (filterAux_4 W l q l₁ l₂ v)) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω := hi.2.1.rootConjecture (submodSigma 1)
  have carry : dist (ResGeo.entF W fun ω => sigmaAux q l₁ ω + sigmaAux q l₂ ω) (ResGeo.entF W fun ω => (sigmaAux q l₁ ω + sigmaAux q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((ResGeo.distEqSub_2 loc fun _ _ e => congrArg (· % q) e).trans_le (subLeLog_3 loc ?_))
    intro ω
    linarith [sigmaLtQ hq l₁ ω, sigmaLtQ hq l₂ ω]
  have one := distBd (z 1) (lab W l (submodAux_480 q l₁ l₂ 1)) (z 1) (filterAux_4 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show filterAux_4 W l q l₁ l₂ 0 = lab W l (submodAux_480 q l₁ l₂ 0) from rfl,
    show filterAux_4 W l q l₁ l₂ 2 = lab W l (submodAux_480 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))
include h hE hi in
private theorem labEq_21 {g : sgEquiv} (hg : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α)
    (hW : moveVar g (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) = ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) (v : Fin 3) :
    g • (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) = (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v))) := by
  obtain ⟨u₀, u₁, -⟩ := ResGeo.indepIff.1 (coordGt2.1 hE)
  have u : ∀ v, LocU (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (ResGeo.indepIff.1 (addGt2 (coordGt2.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (submodAux_480 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (submodSigma v)
  have move : moveVar g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + submodAux_480 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [submodAux_480, h₀, h₁, add_add_add_comm]
  rw [ResGeo.isoWithEq, (lab_7 l ind.2.1).2.mono (submodSigma v) g hW]
  exact (congrArg (APF.RMA.box · _) ((zetaEq h (u v) g).trans (congrArg _ move))).trans (zetaEq_3 h (u v) ind Nat.cast)
omit [Fact p.Prime] in
include hE hi in
private theorem shiftGt : (LocU fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)) :=
  hi.mvPDvdEval hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
include h hE hq hi in
private theorem distLeLog_9 {δ : ℝ}
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) :
    dist (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := ResGeo.locE5 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, moveVar g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (lab W l (submodAux_480 q l₁ l₂ v)))) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, evalEqEq_7 p W g injectiveOnePoint]
    simp only [labEq_21 h hE hi hg' hW]
  have move : g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂)) := by
    rw [ResGeo.isoWithEq, labSigma, (lab_7 _ hi.2.1).2 g hW, valuationBoundEqSzpiroCount, h.zMod_5 E _ g hE, funext hg', valuationBoundEqSzpiroCount]
  have opTgt : dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((distBd22 p injectiveOnePoint _ _ _).1.trans (distLeLog_16 hq hi _)) hδ)
  have valuationIff_2 : dist h₀ (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) = dist h₀ (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) := by
    rw [← dist_smul g h₀ (APF.RMA.box _ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) h₀]
include h hE hi in
private theorem matrixEqMul_44 : RMA.cPair (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) = 2 * (n * κ) := by
  have := matrixEq_287 h hE hi (topBot_9 _) (lab_7 (3 / 2 * l) hi.2.1) (szpiroCount n (Pi.single 0 1)) (szpiroCount n ![2, 1])
  rw [boxEqTop, matrixEqSum_12 h hE, szpiroCountEqZeta h hE] at this
  simpa using! this
include h hE in
private theorem matrixLeMul_8 {Δ : Type} {A : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hA : LocU A) (hAZ : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (ResGeo.pairV A Z)) (c : ℝ≥0) :
    RMA.cPair (zeta ζ fun ω => A ω + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) ≤ c * (n * κ₁) := by
  have u₀ : LocU (E 0) := (ResGeo.indepIff.1 (coordGt2.1 hE)).1
  have u : LocU (ResGeo.pairV A (E 0)) := ResGeo.indepIff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have specA : ResGeo.SmComb W (ResGeo.pairV A Z) (zeta ζ A) := zetaAux_3 h hA fun _ _ e => congrArg Prod.fst e
  have fL : ResGeo.SmComb W (ResGeo.pairV A Z) (lab W c (ResGeo.pairV A Z)) := lab_7 c hi.2.1
  have evalBd := distBd (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (APF.RMA.box (valuationBound_7 ζ E) (lab W c (ResGeo.pairV A Z))) (zeta ζ (E 0))
  rw [dist_self, add_zero, zetaEq_2 h u, boxMidEqL (zeta ζ A), ← szpiroCountEqZeta h hE, valuationBoundEqSzpiroCount, addEq_278 h hE hi fL] at evalBd
  have sq := pow_le_pow_left₀ dist_nonneg evalBd 2
  rw [h.prod E _ _ _ _ _ hE hi specA fL, h.add E _ _ hE, boxMidEqL (ζ E _), dist4, intIoi, intIoi,
    matrixEqMul_31 h hA hAZ, zetaEqMul h hA, zetaEqMul h (ResGeo.indepIff.1 (addGt2 u)).1,
    ← matEqPow (APF.RMA.box _ _), matrixEq_287 h hE hi fL fL, matEqPow, matEqPow] at sq
  rw [valuationBoundEqSzpiroCount]
  linarith
include h hE hq hi in
private theorem matrixLeBinEntropy (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    RMA.cPair (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 / 2 * l * (n * κ₁) +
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
  have val7 : RMA.radius (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hOnePointDistinct_2 : 0 ≤ n * κ := zetaEqMul h impMulDivCan ▸ sq_nonneg _
    have h₁ : RMA.radius (valuationBound_7 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [valuationBoundEqMul_3 h hE, mul_pow, Real.sq_sqrt hOnePointDistinct_2]; linarith) (by positivity) |>.2
    have h₂ : RMA.radius (labSigma W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(labSigmaEqLog W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt padicNormPLtOne]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) padicNormPLtOne]) (by positivity) |>.2
    have h₃ := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) 0 0
    rw [boxEqTop] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := matLeDist (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := matLeDist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂))))
  have dp := distBd (valuationBound_7 ζ E) (labSigma W l q l₁ l₂) (valuationBound_7 ζ E) (lab W (3 / 2 * l) (ResGeo.pairV Y (sigmaAux q l₂)))
  rw [dist_self, zero_add] at dp
  rw [matE (APF.RMA.box _ _), matE (APF.RMA.box _ _)] at c₁
  rw [zetaEqMul_2 h hZModEqIndepIff] at c₂
  replace c₁ := c₁.trans (mul_le_mul val7 derivationRatFunc_2 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans differentiableOnGtEval) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith
end zetaAux_14
theorem mulLeLog_6 (h : SmOnePt ζ κ κ₁ l) {E : Fin 2 → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (ResGeo.pairV (sigmaAux q l₁) (sigmaAux q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (evalE7 p (onePt2 _) (fun v => (APF.RMA.box (isHomogDvdCastRingHom ζ E v) (filterAux_4 W l q l₁ l₂ v))) (0 : AlgebraicClosure (ZMod p)))
      (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂)) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEImpl, hi'⟩ := shiftGt hE hi
  have evalBd := matLeDist (zeta ζ (shift E q l₁ l₂ 0)) (APF.RMA.box (valuationBound_7 ζ (shift E q l₁ l₂)) (labSigma W l q l₁ l₂))
    (APF.RMA.box (valuationBound_7 ζ E) (labSigma W l q l₁ l₂))
  rw [matrixEqMul_44 h hEImpl hi', zetaEqMul_2 h (ResGeo.indepIff.1 (coordGt2.1 hEImpl)).1] at evalBd
  linarith [matrixLeBinEntropy h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (distLeLog_9 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]
end APF.Ultralimits
end
end
/- P.M18668 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UFTopUnif} (S : IndepH R)
theorem lamStrictBd : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU).eventually_gt_atTop 0
theorem tendstoGtLam_31 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, S.lamLeExp.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr
variable {S} {ρ : ℕ → ℕ} {c : ℝ}
theorem tendstoGtLam_28 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendstoTendstoGt R.U (C := c) ?_⟩
  filter_upwards [h, lamStrictBd S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]
theorem tendstoGtLog_22 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendstoGtLam_31 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le
theorem tendstoGtLam_16 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => log7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendstoGtLam_28 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtLog_22 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop UFTopUnif.tendstoFilter
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [log7]
  push_cast
  ring
theorem lamBd12 (S : IndepH R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamStrictBd S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end
/- P.M87873 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {M : FMS.{0} ℚ} {a c : ℕ}
private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinFm.IntStep z ρ) : RMA.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := suppMonomialIff.2 h
  have sq := L2F.powBd60 low high
  rw [show APF.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valNN z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq
def castEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinFm.IntStep (z v) (ρ v)) :
    BinFm.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h
variable (ha : 0 < a) (hac : a < c)
theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl
theorem finCasesSupportMonom (z : Fin 4 → M.F) (ρ h) : (castEqV ha hac z ρ h).saMvP (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinFm.Data.degNeEval, castEqV, this.ne']
theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RMA.radius ((castEqV ha hac _ ρ h).rHBd (1, -1)) ≤
      RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have rev3 : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinFm.IntStep.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinE (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castEqV ha hac _ ρ rev3).saturatedFil.fiber (1, -1) = D.saturatedFil.fiber (1, -1) := by
    have e := BinFm.natAbs4 D (castEqV ha hac _ ρ rev3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castEqV, onePt2, BinFm.toZeroMat]
    · rw [hz]
      fin_cases v <;> simp [castEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RMA.radius (D.saturatedFil.fiber (1, -1)) = RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : suppMonomialD3 hM (onePt2 ℚ) D.z (1, -1) = D.saturatedFil.fiber (1, -1) := suppMonomialEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataEqHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBd := BinFm.distBd11 (castEqV ha hac _ ρ h) (castEqV ha hac _ ρ rev3) rfl (1, -1) p0
  rw [drop, BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac _ ρ h)] at evalBd
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RMA.radius y := by
    simp [Fin.sum_univ_four, RMA.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBd _)
theorem supportMonom_32 (z : Fin 4 → M.F) (ρ h) :
    BinFm.IntStep ((castEqV ha hac z ρ h).rHBd (1, -1)) (∑ v, ρ v) :=
  BinFm.Data.stepVarEq _ (finCasesSupportMonom ha hac z ρ h) ▸ (castEqV ha hac z ρ h).oneInfty (by simp)
theorem supportMonomLeSupp {A : AGG} {d : ArakDeg A} {C : ℝ} (hubAux : d.SuppMonomialH C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFinGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : AGG.CharZeroInj A) : ∃ h' : A.M.F, A.IsFinGenerated h' ∧ BinFm.IntStep h' (3 * ρ₀ + ρ₁) ∧
      RMA.radius h'.negShift ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvP4 a y z₀ + A.mvP4 b y z₁ + A.mvP4 c y existsEqNegOfNatSmul + d.logBd16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RMA.radius y.negShift * (RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonom_32 ha hac _ _ int
  have isMaxIffAlgMap := L2F.rBd2 (L := A.M.Sub Unit) A.mass ((castEqV ha hac _ _ int).rHBd (1, -1))
  refine ⟨_, AGG.imSubset _ fin _, lab, isMaxIffAlgMap.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubAux a b c (castEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (isMaxIffAlgMap.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valNN y.negShift))
  refine ub.trans ?_
  change _ * RMA.radius y.negShift * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith
end APF.Ultralimits
end
end
/- P.M27192 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
theorem distBound_69 (L : SubHom W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (g : MixRen) {z z' : ι → W.M.F} {ξ finIdx : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCond ν ϑ z' finIdx) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, UnivFilterH ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepH (z i) R) (c : K) :
    dist (g • L.evalEq_14 c ξ) (L.evalEq_14 c finIdx) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν pos hR hπ (fun i => g • z i) fun i => (stepH3 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hValuePos_4 h hζ]
  exact (L.distBound_40 c ζ finIdx).trans ((hζ.evalBd h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem submodMatrix_47 (L : SubHom W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    {Z : MSS → Γ} {z : ι → W.M.F} (hz : ∀ i, StabFix Z (z i)) {ξ : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (c : K) :
    StabFix Z (L.evalEq_14 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  rw [← ev, ← push ν ϑ z ξ ξ hValuePos_4 h (by simpa only [hz _ g hg] using h)]
private theorem lamBound_30 (c : ℕ) : ∀ᶠ s : Sc in subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [cLeLam 20, cBd 1, lamBd 64 (14 * c + 6)] with s hl hJ₁ hJA
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiA, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiA (c + 1) ^ 2 := by rw [Sc.tiA, inv_pow]; field_simp; ring
theorem split (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) →
    StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [lamBound_30 c] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiA; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiA, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiA (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiA, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjNat.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    opTgt distLeMul2 h₀ r₀ (submodMatrix_47 L hLeTransEq_21 (fun i => (hz i).1) h₀) h r
end APF.ResGeo
end
end
/- P.M75852 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
theorem distBound_51 {X : Type} [MetricSpace X] [MulAction MixRen X] [IsIsometricSMul MixRen X] (g : MixRen) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]
section
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} {ι Δ : Type} [Fintype ι]
def LowAct (L : SubHom W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : MSS → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : MSS → Γ) (x ptSm : ι → W.M.F) (x₀ : W.M.F) (χ : L2F L.S) (g : MixRen) (δ : ℝ),
    LocU E → Indep E Z → (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) → IsPolar x₀ →
    StabFix E x₀ → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 → (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) →
    dist (L.evalEq_14 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (APF.RMA.box (ptSm i) (z i))) (APF.RMA.box (ptSm i) (z i)) ≤ δ) →
    dist (g • (APF.RMA.box x₀ u)) (APF.RMA.box x₀ u) ≤ δ + D
end
theorem lamPos_2 : ∀ᶠ s : Sc in subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [cLeLam 1, lamBd 4 21] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
theorem arithmeticSubIff_11 : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [split 16, lamPos_2, cLeLam 1] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
    Γ _ E x ptSm x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg opTgt distLeMul2 hg
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepH (APF.RMA.box (ptSm i) (z i)) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exMatIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x ptSm z x₀ 0 χ mvPolyAux_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg opTgt distLeMul2 h₀ r₀ h r
  have close' : dist (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) (L.evalEq_14 0 ξ), dist_comm (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018))]
end APF.ResGeo.InjNat
end
end
/- P.M54683 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
theorem indepGt_7 (hX : LocU X) (hi : Indep X Z) (f : Θ → ℤ) :
    LocU (mvPPoly2 X fun ω => f (Z ω)) ∧ Indep (mvPPoly2 X fun ω => f (Z ω)) Z :=
  hi.mvPDvdEval hX fun c => Equiv.addRight (f c : ZMod q)
omit [NeZero q] in
theorem injGt (f : Θ → ℤ) : DetBy (mvPPoly2 X fun ω => f (Z ω)) (pairV X Z) := fun _ _ e => by
  simp only [mvPPoly2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
theorem smInj {A : MSS → Γ} : DetBy A (pairV A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem smInj2 {A : MSS → Γ} : DetBy Z (pairV A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem smInjSm : DetBy Z Z := fun _ _ e => e
end Vars
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {Θ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
theorem distBound_176 (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {X' : MSS → ZMod q} (hX' : LocU X')
    (hi' : Indep X' (pairV X Z)) {g : MixRen} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω) (hLocEq_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : StabFix Z y) :
    dist (g • (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)))
      (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)) ≤ δ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have zMemF : StabFix X' (hiN η lam • entF W X') := smMat7 (smMat3 hX'.1) _
  have exMatFull : moveVar g (mvPPoly2 X fun ω => f (Z ω)) = fun ω => (mvPPoly2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvPolynomialInl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun dualNumberModel_2 ω
    simp only [mvPPoly2, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist3 hi' ((matH hX'.1).smul _) zMemF ((h.eqv.evalEqU hV).mono (injGt f)) (hy.mono smInj2)).2,
    isoWithEq, isoWithEq, zMemF g hLocEq_13, hy g dualNumberModel_2, h.eqv g _ hV, exMatFull]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidEqL, boxMidEqL _ (yo (mvPPoly2 _ _))]
  exact h.up _ _ (indepIff.2 ⟨hV, hX', (hi'.mono smInjSm (injGt f)).symm⟩)
theorem locGtLam (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : StabFix Z y) {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : StabFix (pairV X Z) u) (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MSS → ZMod q, LocU X' → hiN η lam * dist (entF W X') ((entF W X').truncate a) ≤ τ) :
    DistSm (δ + 2 * τ + D) (locA3 X (stabProj X u)) fun X => hiN η lam • entF W X := by
  obtain ⟨X', hX', hi'⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := locE5 hX (hi'.elimA hi).2 fun c => Equiv.addRight c.1
  have hLocEq_13 : moveVar g X' = X' := congrArg (Prod.fst ∘ ·) dualNumberModel_2
  set x := hiN η lam • entF W X'
  set ptSm := hiN η lam • (entF W X').truncate a
  have top2 : IsPolar x := (matH hX'.1).smul _
  have fix : StabFix X' x := smMat7 (smMat3 hX'.1) _
  have range : StepH ptSm R := ((stepH2 a _).smul _).mono ha
  have opTgt : dist ptSm x ≤ τ := by rw [RMA.distE, dist_comm]; exact clip X' hX'
  have exMatFull := hs X' (fun _ => x) (fun _ => ptSm) x (L.constantCoeffEq_2 ptSm) g (δ + 2 * τ) hX' hi' (fun _ => ⟨top2, fix, range, opTgt⟩)
    top2 fix ((L.stepCondIff 0).1 (by rwa [L.evalEqEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalEqEqX]; linarith) (by rw [L.evalEqEqX]; linarith) fun i => by
      have hDistBoundEq := distBd ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y) x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)
      rw [dist_self] at hDistBoundEq
      linarith [distBound_51 g (APF.RMA.box ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) (APF.RMA.box x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)),
        distBound_176 h hX hi hX' hi' mvPolynomialInl hLocEq_13 (congrArg (Prod.snd ∘ ·) dualNumberModel_2) (f i) hy]
  have hLocEqAdd_4 : moveVar g (pairV X' X) = pairV X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun hLocEq_13 ω) (congrFun mvPolynomialInl ω)
  have proj := (distBound_70 (g := g) (Z := pairV X' X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (APF.RMA.box x u)).trans exMatFull
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  rw [distUEq hi' smInj top2 fix hu, isoWithEq, fix g hLocEq_13, ← self, eqv g X hX, mvPolynomialInl, boxMidEqL, boxMidEqL x] at proj
  exact sumA3 eqv (fun g E hE => by rw [smul_comm, locE g hE.1])
    (indepIff.2 ⟨hX, hX', (hi'.mono smInjSm smInj).symm⟩) proj
end APF.ResGeo.InjNat
end
end
/- P.M78143 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ Θ : Type}
theorem zAux {Γ' : Type} {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Γ'} (hA : DetBy A Z) (hB : DetBy B Z) :
    DetBy (pairV A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)
theorem submodMatrixMonoEq {K : Type} [Field K] {W : GsGeo K} [W.IsDense] {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Θ}
    (hA : Indep A (pairV B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sumLeMul : IsPolar a) (fa : StabFix A a) (nb : IsPolar b)
    (fb : StabFix B b) (xEqZero : StabFix Z y) (fd : StabFix Z d) : (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box y d)) = (APF.RMA.box (APF.RMA.box a y) (APF.RMA.box b d)) := by
  have modelAux_50 : StabFix (pairV B Z) b := fb.mono smInj
  have closeA : StabFix (pairV B Z) y := xEqZero.mono smInj2
  have hFiniteDimensionalEq_3 : StabFix (pairV B Z) d := fd.mono smInj2
  rw [← (dist3 hA sumLeMul fa modelAux_50 (smMatGt closeA hFiniteDimensionalEq_3)).2, ← (dist3 hA sumLeMul fa closeA (smMatGt modelAux_50 hFiniteDimensionalEq_3)).2,
    boxMidEqL y (APF.RMA.box b d), ← (dist3 hB nb fb fd xEqZero).2, boxMidEqL d]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} {E₁ E₂ : MSS → ZMod (p ^ n)}
abbrev poly2 (T : TowerConstsAux W n lam η) (j : ℕ) (E₁ E₂ : MSS → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (hiN η lam • T.G j E₂))
omit [Fact p.Prime] in
theorem indepAux_22 {Z : MSS → Θ} (h₁ : LocU E₁) (hi : Indep E₁ (pairV E₂ Z)) (s : ℤ) :
    LocU (isHomMap E₁ E₂ s) ∧ Indep (isHomMap E₁ E₂ s) (pairV E₂ Z) :=
  hi.mvPDvdEval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)
theorem shiftMod (h : LocU (pairV E₁ E₂)) (s : ℤ) : LocU (pairV (isHomMap E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indepIff.1 h
  obtain ⟨u, i⟩ := indepAux_22 h₁ (hi.mono smInjSm (zAux smInjSm smInjSm)) s
  exact indepIff.2 ⟨u, h₂, i.mono smInjSm smInj⟩
theorem matrixCondPoly (hj : j < n) (h : LocU (pairV E₁ E₂)) (s : ℤ) :
    IsPolar (poly2 T j E₁ E₂ s) ∧ StabFix (pairV E₁ E₂) (poly2 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indepIff.1 (shiftMod h s)
  have algMap5 := (T.hLt2 j hj).eqv.evalEqU u
  have sg16 := smMat7 ((T.eqvReflMat j hj.le).eqv.evalEqU h₂) (hiN η lam)
  refine ⟨(polyIffMat i ((T.hLt2 j hj).isCentered _ u) algMap5 sg16).2 (((T.eqvReflMat j hj.le).isCentered _ h₂).smul _),
    smMatGt (algMap5.mono fun _ _ e => ?_) (sg16.mono smInj2)⟩
  simp only [isHomMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {Z : MSS → Θ}
abbrev rkBd (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))
theorem distLeAdd_30 (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {E : MSS → ZMod (p ^ n)} (hE : LocU E)
    (evenFm : DetBy E Z) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z))) (i₂ : Indep E₂ (pairV X Z))
    {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω)
    (dualNumberModel_2 : moveVar g (pairV X Z) = pairV X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : eventProb (fun ω => rkBd p n (X ω) + s * E ω ≠ rkBd p n (mvPPoly2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))))
      (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  obtain ⟨hL, iL⟩ := indepAux_22 h₁ i₁ s
  set V := mvPPoly2 X fun ω => f (Z ω)
  have fVA : DetBy V (pairV X Z) := injGt f
  have hAdjoinEq : DetBy E (pairV X Z) := fun _ _ e => evenFm _ _ (Prod.mk.inj e).2
  have iVImpl : Indep (isHomMap E₁ E₂ s) V := iL.mono smInjSm fun _ _ e => fVA _ _ (Prod.mk.inj e).2
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have xEqZero : StabFix (pairV X Z) (yo V) := (h.eqv.evalEqU hV).mono fVA
  have fd : StabFix (pairV X Z) (hiN η lam • T.G j E) := smMat7 ((G.eqv.evalEqU hE).mono hAdjoinEq) _
  have flat := (T.hLe_15 j hj.le).smul (hiN η lam) E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono smInjSm hAdjoinEq⟩)
  rw [submodMatrixMonoEq iL i₂ (q.isCentered _ hL) (q.eqv.evalEqU hL) ((G.isCentered _ h₂).smul _) (smMat7 (G.eqv.evalEqU h₂) _) xEqZero fd,
    isoWithEq, isoWithEq, isoWithEq, xEqZero g dualNumberModel_2, fd g dualNumberModel_2, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (distBd _ _ _ _).trans ?_
  have shift := h.degEv V hV _ hL iVImpl
  have hL' : LocU fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω) := (iVImpl.mvPDvdEval hL fun c => Equiv.addRight (rkBd p n c)).1
  have opTgt := mod _ _ (hL.locA g) hL' (le_of_eq_of_le (congrArg eventProb (funext fun ω => ?_)) wrap)
  · have triA := distBd (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V) (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)
    rw [dist_self] at triA ⊢
    linarith [dist_triangle (APF.RMA.box (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V))
      (APF.RMA.box (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)) (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (yo V))]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + rkBd p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : moveVar g (isHomMap E₁ E₂ s) ω = isHomMap E₁ E₂ s ω + (rkBd p n (X ω) + s * E ω) := by
      simp only [isHomMap, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]
omit [NeZero q] in
theorem distBound_181 (hj : j < n) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z)))
    (i₂ : Indep E₂ (pairV X Z)) {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (mvPolynomialInl : moveVar g X = X)
    {u : W.M.F} (hu : StabFix (pairV X Z) u) :
    dist (APF.RMA.box (T.q j (fun ω => E₁ ω + rkBd p n (X ω))) (stabProj X u)) (APF.RMA.box (T.q j E₁) (stabProj X u)) ≤
      dist (g • (APF.RMA.box (poly2 T j E₁ E₂ 0) u)) (APF.RMA.box (poly2 T j E₁ E₂ 0) u) := by
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have sg16 : StabFix E₂ (hiN η lam • T.G j E₂) := smMat7 (G.eqv.evalEqU h₂) _
  have zero : isHomMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomMap]
  have hLocEqAdd_4 : moveVar g (pairV E₁ X) = pairV (fun ω => E₁ ω + rkBd p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have proj := distBound_70 (g := g) (Z := pairV E₁ X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (APF.RMA.box (poly2 T j E₁ E₂ 0) u)
  refine le_of_eq_of_le ?_ proj
  rw [poly2, zero, ← (dist3 i₁ (q.isCentered _ h₁) (q.eqv.evalEqU h₁) (sg16.mono smInj) (hu.mono smInj2)).2,
    boxMonoEq i₁ i₂ smInj (q.isCentered _ h₁) (q.eqv.evalEqU h₁) ((G.isCentered _ h₂).smul _) sg16 hu, isoWithEq, q.eqv g _ h₁, g₁,
    smMat11 X u g mvPolynomialInl]
theorem finrankBoundLoc (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : LocU fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : StabFix (pairV X Z) u)
    (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, LocU (pairV E₁ E₂) → dist (poly2 T j E₁ E₂ s) ((poly2 T j E₁ E₂ s).truncate a) ≤ τ)
    (evalEqMap : ∀ E₁ E₂, LocU (pairV E₁ E₂) → ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : AlgebraicClosure (ZMod p)) χ) (poly2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProb (fun ω => rkBd p n (X ω) + c i * ε (Z ω) ≠ rkBd p n (mvPPoly2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : MSS → ZMod q) (hX' : LocU X') :
    IndepDist (δ + κ + 4 * τ + D) (T.q j) X' (rkBd p n) (locA3 X (stabProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isRatLeSqrt (ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isRatLeSqrt (ZMod (p ^ n)) (h₂.1.evalEqZero i₂.2.1)
  have h₁₂ : LocU (pairV E₁ E₂) := indepIff.2 ⟨h₁, h₂, i₁.mono smInjSm smInj⟩
  have i₁₂ := (i₁.elimA i₂).1
  obtain ⟨g, inlA2, dualNumberModel_2⟩ := locE5 h₁₂ i₁₂ fun z => Equiv.addRight (rkBd p n z.1, ε z.2)
  have g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω) := congrArg (Prod.fst ∘ ·) inlA2
  have g₂ : moveVar g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) inlA2
  obtain ⟨χ, range, fin, dg, opTgt⟩ := evalEqMap E₁ E₂ h₁₂
  have exMatFull := hs (pairV E₁ E₂) (fun i => poly2 T j E₁ E₂ (c i)) (fun i => (poly2 T j E₁ E₂ (c i)).truncate a)
    (poly2 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(matrixCondPoly hj h₁₂ _).1, (matrixCondPoly hj h₁₂ _).2,
      (stepH2 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (matrixCondPoly hj h₁₂ 0).1
    (matrixCondPoly hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ opTgt (c i)) (by simpa using opTgt 0) fun i => by
      set v := yo (mvPPoly2 X fun ω => f i (Z ω))
      have inner := distBd v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have dualNum2 := distBd ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y) (poly2 T j E₁ E₂ (c i))
        (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))
      rw [dist_self] at inner
      rw [dist_comm (L2F.truncate _ _)] at dualNum2
      linarith [distBound_51 g (APF.RMA.box ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y))
        (APF.RMA.box (poly2 T j E₁ E₂ (c i)) (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))), clip E₁ E₂ (c i) h₁₂,
        distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  refine hiHX (T.hLt2 j hj).eqv eqv (E := E₁) (X := X) (indepIff.2 ⟨h₁, hX, i₁.mono smInjSm
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (distBound_181 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu).trans exMatFull
end APF.ResGeo.InjNat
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
variable {K : Type} [Field K] {M : FMS.{0} K}
theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (BinFm.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, BinFm.roundedTruncation] using L2F.distLeMul (θ := 0) one_pos (z.truncate R)
def dAux5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := BinFm.roundedTruncation R (z v)
  R _ := R
  int v := BinFm.rangeStep R (z v)
variable [Infinite K] {hM : M.mass = 1}
theorem powBoundAux_101 (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k) : D.saturatedFil.rHEqSupp ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := radius (D.saturatedFil.fiber (0, 1))
  have fib : ∀ p ≠ 0, radius (D.saturatedFil.fiber p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (valNN _) (valNN _), ← D.saturatedFil.pow8 hp, ← D.saturatedFil.pow8 pt]
  have con : ∀ v, D.saturatedFil.matUnder (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (BinFm.limLeMat (D.det v) D.saturatedFil _ _ (D.int v)).2.trans ((le_abs_self _).trans ((matLeMul _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((leBotIffLtCeil (D.int v)).filterLeB hM).1 (valNN _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.oneInftyEq
  rw [BinFm.Data.TotalTop, D.saturatedFil.pow8 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← BinFm.Data.sumR] at sum
  nlinarith [sq_nonneg (D.sumR - 2 * N)]
theorem toRealDistinct_2 (L : SubHom M hM) {k : ℕ} (D : BinFm.Data M k) : ∃ h : L2F L.S,
    (∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1)) ∧ StepH h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧ (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1) := fun s => L2F.ext (funext (ev s))
  refine ⟨h, fib, (L.stepCondIff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact leBotIffLtCeil (D.oneInfty (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (powBoundAux_101 hM D)))
end MvPBall
theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate R) ≤ τ)
    (hβ : ∀ s, dist (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := dAux5 _ hc R fun v : Fin k => Φ (v : ℕ)
  have dEqAdd : (D.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, D, dAux5]
  obtain ⟨h, fib, range, fin, dg⟩ := toRealDistinct_2 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [dEqAdd, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.mulEq_109]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.mulEq_109, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [dEqAdd]; ring)
  · have evalBd : dist (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s) (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (distBd19 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (distBound_169 hM R _).trans (add_le_add_left (clip _) 1)
    have aMemU_2 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalEqEq_8, fib, ← rangeBdOnePtEq p hc hM D (fun _ => rfl) s, aMemU_2, RMA.distE, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]
end APF.ResGeo.InjNat
end
end
/- P.M88393 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
abbrev FamA (A : AGG) (n C₀ : ℕ) (s : Sc) := ∀ p : sm12 C₀ s.J, DenseD (p := p.1) (A.res p.1) n s.lam s.srMem
def RedFun {s : Sc} (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MSS → ℤ) : Prop :=
  EvalGtNcard ς fun p => ∀ E, FilterPrimesPrimes s E V → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
namespace RedFun
variable {s : Sc} {𝒮 : FamA A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MSS → ℤ}
theorem mono (h : RedFun 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renaming10 : ς ≤ ratMono_2) (he : e ≤ e') : RedFun 𝒮 ratMono_2 e' y x V :=
  EvalGtNcard.mono h renaming10 fun _ H E hE => (H E hE).trans he
theorem g (h : RedFun 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : MixRen) :
    RedFun 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcard.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MSS → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locA (hV.locA g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, DenseD.appTopEq, res7, dist_smul]
  exact H _ hat
end RedFun
private theorem smBd14 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [evalE9 (n * (C₀ + 1)) 1, lamBd2, cBd 2] with s hl ⟨ht, _, hJA⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
theorem arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedFun 𝒮 ς e y x V → RedFun 𝒮 ς (e + s.tiA c) y x V' := by
  filter_upwards [nLeLam (c + 1), smBd14 n C₀, cBd 4, cLeLam 4, antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A : 0 ≤ s.J⁻¹ := by positivity
  have hPSGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15 : eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3),
        pow_nonneg j0A 3]
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le : DistSm 0 (x p) fun E => (1 : ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem arSubIff3 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedFun 𝒮 ς (e + s.tiA c) y' x V := by
  filter_upwards [distBd23 (c + 1), MatPosBits.hat, valPos13 h₀, evalEqDep 100, lamBd2, lamBd4 2 0 0, antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have opTgt : ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e + s.tiA (c + 1) ∧
        |(y.truncate a).mom1| ≤ e + s.tiA (c + 1) := fun p E hE H => by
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
  have mulReal : s.tiA (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem bLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := Lift.bLeIsRat2 hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', lamBd4 3 0 c, cLeLam 1, antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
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
theorem isRelBind (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := bLeIsRat (n := n) hA h₀ (c + 1)
  filter_upwards [hC', lamBd4 2 0 c, cLeLam 1, antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
theorem submodMatrixLeLam (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, pre⟩ := Lift.exSubIffIsRat hA h₀ (c + 3)
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ (c + 3)
  set m := C₁ + C₂
  refine ⟨m + 1, ?_⟩
  filter_upwards [pre, proj, isRelBind (n := n) hA h₀ (c + 3), Lift.smBd4 h₀, cLeLam 18, evalE9 1 2, evalEqDep 1,
    lamBd 3 m, cBd 2, lamBd4 5 0 c, antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10,
      DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end APF.ResGeo
end
end
/- P.M13212 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
theorem conjHEEq_2 {K : Type} [Field K] {W : GsGeo K} {Γ : Type} [Fintype Γ] {x : (MSS → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') : polyIff (x E) = polyIff (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 (bothA hE hEImpl)
  rw [← hx g E hE, (polyIffE g _).1]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem lamEqLeLam {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (s.lamE • entF W E) ≤ s.lam * s.t := by
  rw [val3, h.lamEqEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 h.lamStrictBd.le
  rw [radiusentropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow
include hj
omit [W.IsDense] in
theorem lamBound_19 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (hiN s.srMem s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [val3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 (valNN _)
    (by linarith [h.lamStrictBd])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBd2, h.addBd6, h.hPowBd14]
omit [W.IsDense] in
theorem lamBd20 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBd j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBd]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hPowBd14], by nlinarith [h.addBd6, h.hPowBd14]⟩
theorem eval8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {X' : MSS → ZMod q'}
    (hS : sm7 T j δ yo) (hP : SubmodZModIndepLamData T j δ (2 * q') yo) (hu : LocU (pairV X X')) {E₀ : MSS → ZMod (p ^ n)}
    (eqvAux_53 : LocU E₀) (hSubmodDistinct_4 : eventProb (fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvAux : radius (polyIff (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))) ≤ δ) :
    ∃ yh, SubmodSubmodCondCond T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqv51, -, iX⟩ := indepIff.1 hu
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  have hLamBd4 : (1 : ℝ) ≤ ρ := hρ
  have hMulEqLeMulOfOneLeLeft : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hLamBd4
  have algMap148 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0Aux : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBd.le (by linarith [h.hPowBd14])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt hLamBd4
  have eqv : Eqv (submodZMod_17 s.lamE ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) := eqvSubmodZMod s.lamE ρ hS.eqv
  have up := submodZModSubmod_3 hj hS.eqv hP (by linarith) s.lamE ρ
  obtain ⟨E₁, hSubmod_9, hIndepEq_15, hSubmod_16⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iX.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eqvAux_53
  replace hSubmod_16 := hSubmod_16.trans hSubmodDistinct_4
  have d₁ := distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundAux_87]) (by linarith) eqv51 hSubmod_9 hIndepEq_15.symm
    (hSubmod_16.trans (by linarith))
  have hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubmod_9]
    refine (distBd16 _ _).trans ((add_le_add hvAux ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS realAux_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    linarith [lamEqLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (lamBd20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN s.srMem s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBd4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamE ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, val3 ρ]
      linarith [show radius (s.lam.toNNReal • entF W E) ≤ _ from lamEqLeLam h hE,
        mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submodZMod_17 s.lamE ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := opTgt h.powLamLe h.logBd27 eqv up hSubmod_9 hE.1
    ((addBd5 hSubmod_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamE) (by rw [h.lamEqEqLam]; linarith [h.lamStrictBd])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end APF.ResGeo.ENNIsDns
end
end
