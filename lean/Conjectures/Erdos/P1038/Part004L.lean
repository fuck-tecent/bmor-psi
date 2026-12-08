import Conjectures.Erdos.P1038.Part003

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
namespace Erdos1038.HighKPlatformIntervalSmoke
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def kBox : RatInterval := ⟨5 / 2, 250001 / 100000⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def xmBox : RatInterval :=
  ⟨-683501275752737 / 1000000000000000,
    -683500337311906 / 1000000000000000⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def xpBox : RatInterval :=
  ⟨1081574488993373 / 1000000000000000,
    1081575237859631 / 1000000000000000⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def ellBox : RatInterval :=
  ⟨1834430475762661711090753 / 1000000000000000000000000,
    1834430475762661711090754 / 1000000000000000000000000⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def piBox : RatInterval :=
  ⟨314159265358979323846 / 100000000000000000000,
    314159265358979323847 / 100000000000000000000⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def boxes : Fin 5 → RatInterval :=
  ![kBox, xmBox, xpBox, ellBox, piBox]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def logTerms : ℕ := 80
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def sqrtSteps : ℕ := 64
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def trigDoubles : ℕ := 12
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def fourierTerms : ℕ := 80
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def qCap : Rat := 557 / 200
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
def rCap : Rat := 1663 / 1000
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem boxes_ordered : ∀ i, (boxes i).Ordered := by
  intro i
  fin_cases i <;>
    norm_num [boxes, kBox, xmBox, xpBox, ellBox, piBox,
      RatInterval.Ordered]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem pi_mem_piBox : piBox.Contains Real.pi := by
  constructor
  · have h := Real.pi_gt_d20.le
    norm_num [piBox] at h ⊢
    exact h
  · have h := Real.pi_lt_d20.le
    norm_num [piBox] at h ⊢
    exact h
end Erdos1038.HighKPlatformIntervalSmoke
end
section
namespace Erdos1038.HighKPlatformCrossingCertificates
open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def logTerms : ℕ := 80
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def sqrtSteps : ℕ := 64
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def kLo : Rat := 5 / 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def kHi : Rat := 250001 / 100000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def kBox : RatInterval := ⟨kLo, kHi⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def xmBox : RatInterval :=
  ⟨-683501275752737 / 1000000000000000,
    -683500337311906 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def xpBox : RatInterval :=
  ⟨1081574488993373 / 1000000000000000,
    1081575237859631 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def zeroBox : RatInterval := point 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusEnvelope : Fin 5 → RatInterval :=
  ![kBox, xmBox, zeroBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusEnvelope : Fin 5 → RatInterval :=
  ![kBox, zeroBox, xpBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusAtLoLeft : Fin 5 → RatInterval :=
  ![point kLo, point xmBox.lo, zeroBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusAtLoRight : Fin 5 → RatInterval :=
  ![point kLo, point xmBox.hi, zeroBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusAtHiLeft : Fin 5 → RatInterval :=
  ![point kHi, point xmBox.lo, zeroBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusAtHiRight : Fin 5 → RatInterval :=
  ![point kHi, point xmBox.hi, zeroBox, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusAtLoLeft : Fin 5 → RatInterval :=
  ![point kLo, zeroBox, point xpBox.lo, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusAtLoRight : Fin 5 → RatInterval :=
  ![point kLo, zeroBox, point xpBox.hi, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusAtHiLeft : Fin 5 → RatInterval :=
  ![point kHi, zeroBox, point xpBox.lo, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusAtHiRight : Fin 5 → RatInterval :=
  ![point kHi, zeroBox, point xpBox.hi, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def minusSlopeBox : RatInterval :=
  (evalInterval minusEnvelope
    (crossingSlopeE logTerms sqrtSteps .constant .minus)).getD zeroBox
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def plusSlopeBox : RatInterval :=
  (evalInterval plusEnvelope
    (crossingSlopeE logTerms sqrtSteps .constant .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def evalNonzeroCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Bool :=
  match evalInterval X e with
  | some I => decide (I.hi < 0 ∨ 0 < I.lo)
  | none => false
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem evalReal_ne_zero_of_check {n : ℕ}
    {X : Fin n → RatInterval} {v : Fin n → ℝ}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i))
    {e : HighKIntervalExpr n} (hcheck : evalNonzeroCheck X e = true) :
    evalReal v e ≠ 0 := by
  cases heval : evalInterval X e with
  | none => simp [evalNonzeroCheck, heval] at hcheck
  | some I =>
      have hsound := (evalInterval_sound hordered hcontains e I heval).2
      have haway : I.hi < 0 ∨ 0 < I.lo := by
        simpa [evalNonzeroCheck, heval] using! hcheck
      rcases haway with hneg | hpos
      · have hnegReal : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
        exact ne_of_lt (hsound.2.trans_lt hnegReal)
      · have hposReal : 0 < (I.lo : ℝ) := by exact_mod_cast hpos
        exact ne_of_gt (hposReal.trans_le hsound.1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def diffDomainCheck {n : ℕ} (X : Fin n → RatInterval) :
    HighKIntervalExpr n → Bool
  | .rat _ => true
  | .var _ => true
  | .add p q => diffDomainCheck X p && diffDomainCheck X q
  | .neg p => diffDomainCheck X p
  | .mul p q => diffDomainCheck X p && diffDomainCheck X q
  | .inv p => diffDomainCheck X p && evalNonzeroCheck X p
  | .log _ p => diffDomainCheck X p && evalNonzeroCheck X p
  | .sqrt _ p => diffDomainCheck X p && evalNonzeroCheck X p
  | .sin _ p => diffDomainCheck X p
  | .cos _ p => diffDomainCheck X p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem diffDomain_of_check {n : ℕ}
    {X : Fin n → RatInterval} {v : Fin n → ℝ}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i)) :
    ∀ e : HighKIntervalExpr n,
      diffDomainCheck X e = true → DiffDomain v e := by
  intro e
  induction e with
  | rat r => simp [diffDomainCheck, DiffDomain]
  | var i => simp [diffDomainCheck, DiffDomain]
  | add p q ihp ihq =>
      intro h
      have hpq : diffDomainCheck X p = true ∧
          diffDomainCheck X q = true := by
        simpa [diffDomainCheck] using! h
      exact ⟨ihp hpq.1, ihq hpq.2⟩
  | neg p ih =>
      intro h
      exact ih h
  | mul p q ihp ihq =>
      intro h
      have hpq : diffDomainCheck X p = true ∧
          diffDomainCheck X q = true := by
        simpa [diffDomainCheck] using! h
      exact ⟨ihp hpq.1, ihq hpq.2⟩
  | inv p ih =>
      intro h
      have hp : diffDomainCheck X p = true ∧
          evalNonzeroCheck X p = true := by
        simpa [diffDomainCheck] using! h
      exact ⟨ih hp.1,
        evalReal_ne_zero_of_check hordered hcontains hp.2⟩
  | log terms p ih =>
      intro h
      have hp : diffDomainCheck X p = true ∧
          evalNonzeroCheck X p = true := by
        simpa [diffDomainCheck] using! h
      exact ⟨ih hp.1,
        evalReal_ne_zero_of_check hordered hcontains hp.2⟩
  | sqrt steps p ih =>
      intro h
      have hp : diffDomainCheck X p = true ∧
          evalNonzeroCheck X p = true := by
        simpa [diffDomainCheck] using! h
      exact ⟨ih hp.1,
        evalReal_ne_zero_of_check hordered hcontains hp.2⟩
  | sin doubles p ih =>
      intro h
      exact ih h
  | cos doubles p ih =>
      intro h
      exact ih h
end Erdos1038.HighKPlatformCrossingCertificates
end
section
namespace Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
noncomputable section
abbrev E := HighKIntervalExpr 5
def penaltyQuotientE (logTerms sqrtSteps : ℕ)
    (edge : HighKPlatformEdge) : E :=
  .div (penaltyE logTerms sqrtSteps edge) (qmaxE sqrtSteps edge)
def sincGapSquareE (sqrtSteps trigDoubles : ℕ)
    (edge : HighKPlatformEdge) : E :=
  .sq (.sub (sincE trigDoubles (qmaxE sqrtSteps edge))
    (sincE trigDoubles (rmaxE sqrtSteps edge)))
def EvalLower {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (lower : Rat) : Prop :=
  ∃ I, evalInterval X e = some I ∧ lower < I.lo
def evalLowerCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (lower : Rat) : Bool :=
  match evalInterval X e with
  | some I => decide (lower < I.lo)
  | none => false
theorem evalLower_of_check {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} {lower : Rat}
    (h : evalLowerCheck X e lower = true) : EvalLower X e lower := by
  cases heval : evalInterval X e with
  | none => simp [evalLowerCheck, heval] at h
  | some I =>
      simp [evalLowerCheck, heval] at h
      exact ⟨I, heval, h⟩
theorem evalLower_sound {n : ℕ} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : HighKIntervalExpr n} {lower : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (h : EvalLower X e lower) : (lower : ℝ) < evalReal x e := by
  obtain ⟨I, heval, hlower⟩ := h
  have hcontainsEval :=
    (evalInterval_sound hordered hcontains e I heval).2.1
  have hlowerCast : (lower : ℝ) < (I.lo : ℝ) := by
    exact_mod_cast hlower
  exact hlowerCast.trans_le hcontainsEval
def AgreeOn {n : ℕ} (X Y : Fin n → RatInterval) :
    HighKIntervalExpr n → Prop
  | .rat _ => True
  | .var i => X i = Y i
  | .add p q => AgreeOn X Y p ∧ AgreeOn X Y q
  | .neg p => AgreeOn X Y p
  | .mul p q => AgreeOn X Y p ∧ AgreeOn X Y q
  | .inv p => AgreeOn X Y p
  | .log _ p => AgreeOn X Y p
  | .sqrt _ p => AgreeOn X Y p
  | .sin _ p => AgreeOn X Y p
  | .cos _ p => AgreeOn X Y p
theorem evalInterval_eq_of_agreeOn {n : ℕ}
    {X Y : Fin n → RatInterval} {e : HighKIntervalExpr n}
    (h : AgreeOn X Y e) : evalInterval X e = evalInterval Y e := by
  induction e with
  | rat r => rfl
  | var i =>
      simp only [AgreeOn] at h
      exact congrArg some h
  | add p q ihp ihq =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ihp h.1, ihq h.2]
  | neg p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
  | mul p q ihp ihq =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ihp h.1, ihq h.2]
  | inv p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
  | log terms p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
  | sqrt steps p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
  | sin doubles p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
  | cos doubles p ih =>
      simp only [AgreeOn] at h
      simp only [HighKIntervalExpr.evalInterval]
      rw [ih h]
theorem evalInterval_affineCorner_of_five_components
    {X : Fin 5 → RatInterval}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    {prefactorBox qCorrectionBox rCorrectionBox penaltyBox sincGapBox :
      RatInterval}
    (hprefactor : evalInterval X (prefactorE logTerms sqrtSteps edge) =
      some prefactorBox)
    (hqCorrection : evalInterval X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE) =
      some qCorrectionBox)
    (hrCorrection : evalInterval X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE) =
      some rCorrectionBox)
    (hpenalty : evalInterval X
      (penaltyQuotientE logTerms sqrtSteps edge) = some penaltyBox)
    (hsincGap : evalInterval X
      (sincGapSquareE sqrtSteps trigDoubles edge) = some sincGapBox) :
    evalInterval X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N
        edge qCap rCap) =
      some (((((prefactorBox.add qCorrectionBox).add rCorrectionBox).add
        penaltyBox).add sincGapBox)) := by
  change evalInterval X
      (.add (.add
        (.add
          (.add (prefactorE logTerms sqrtSteps edge)
            (circleCorrectionLowerE logTerms trigDoubles N
              (.rat qCap) piE))
          (circleCorrectionLowerE logTerms trigDoubles N
            (.rat rCap) piE))
        (penaltyQuotientE logTerms sqrtSteps edge))
        (sincGapSquareE sqrtSteps trigDoubles edge)) = _
  simp only [HighKIntervalExpr.evalInterval]
  rw [hprefactor, hqCorrection, hrCorrection, hpenalty, hsincGap]
  rfl
theorem evalPositiveCheck_affineCorner_of_lower_components
    {X : Fin 5 → RatInterval}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    {prefactorLower qCorrectionLower rCorrectionLower penaltyLower
      sincGapLower : Rat}
    (hprefactor : EvalLower X (prefactorE logTerms sqrtSteps edge)
      prefactorLower)
    (hqCorrection : EvalLower X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE)
      qCorrectionLower)
    (hrCorrection : EvalLower X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE)
      rCorrectionLower)
    (hpenalty : EvalLower X (penaltyQuotientE logTerms sqrtSteps edge)
      penaltyLower)
    (hsincGap : EvalLower X (sincGapSquareE sqrtSteps trigDoubles edge)
      sincGapLower)
    (hpositive : 0 < prefactorLower + qCorrectionLower +
      rCorrectionLower + penaltyLower + sincGapLower) :
    evalPositiveCheck X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N
        edge qCap rCap) = true := by
  obtain ⟨prefactorBox, hprefactorEval, hprefactorLower⟩ := hprefactor
  obtain ⟨qCorrectionBox, hqCorrectionEval, hqCorrectionLower⟩ :=
    hqCorrection
  obtain ⟨rCorrectionBox, hrCorrectionEval, hrCorrectionLower⟩ :=
    hrCorrection
  obtain ⟨penaltyBox, hpenaltyEval, hpenaltyLower⟩ := hpenalty
  obtain ⟨sincGapBox, hsincGapEval, hsincGapLower⟩ := hsincGap
  have heval := evalInterval_affineCorner_of_five_components
    hprefactorEval hqCorrectionEval hrCorrectionEval hpenaltyEval hsincGapEval
  unfold evalPositiveCheck
  rw [heval]
  have hintervalPositive :
      0 < (((((prefactorBox.add qCorrectionBox).add rCorrectionBox).add
        penaltyBox).add sincGapBox)).lo := by
    dsimp only [RatInterval.add]
    linarith
  simpa using! hintervalPositive
end
end Erdos1038.HighKPlatformAffineCornerComponents
end
section
namespace Erdos1038.HighKPlatformAffineSemanticCorner
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
noncomputable section
def UniformLower {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (lower : Rat) : Prop :=
  ∀ x, (∀ i, (X i).Ordered) → (∀ i, (X i).Contains (x i)) →
    (lower : ℝ) < evalReal x e
def UniformPositive {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Prop :=
  ∀ x, (∀ i, (X i).Ordered) → (∀ i, (X i).Contains (x i)) →
    0 < evalReal x e
theorem uniformLower_of_evalLower {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} {lower : Rat}
    (h : EvalLower X e lower) : UniformLower X e lower := by
  intro x hordered hcontains
  exact evalLower_sound hordered hcontains h
def EvalEnclosed {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (J : RatInterval) : Prop :=
  ∃ I, evalInterval X e = some I ∧ J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def evalEnclosedCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (J : RatInterval) : Bool :=
  match evalInterval X e with
  | some I => decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)
  | none => false
theorem evalEnclosed_of_check {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} {J : RatInterval}
    (h : evalEnclosedCheck X e J = true) : EvalEnclosed X e J := by
  cases heval : evalInterval X e with
  | none => simp [evalEnclosedCheck, heval] at h
  | some I =>
      simp [evalEnclosedCheck, heval] at h
      exact ⟨I, heval, h.1, h.2⟩
theorem evalEnclosed_sound {n : ℕ} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : HighKIntervalExpr n} {J : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (h : EvalEnclosed X e J) : J.Contains (evalReal x e) := by
  obtain ⟨I, heval, hlo, hhi⟩ := h
  have hsound := evalInterval_sound hordered hcontains e I heval
  constructor
  · have hlo' : (J.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
    exact hlo'.trans hsound.2.1
  · have hhi' : (I.hi : ℝ) ≤ (J.hi : ℝ) := by exact_mod_cast hhi
    exact hsound.2.2.trans hhi'
def EvalUpper {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (upper : Rat) : Prop :=
  ∃ I, evalInterval X e = some I ∧ I.hi < upper
def evalUpperCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) (upper : Rat) : Bool :=
  match evalInterval X e with
  | some I => decide (I.hi < upper)
  | none => false
theorem evalUpper_of_check {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} {upper : Rat}
    (h : evalUpperCheck X e upper = true) : EvalUpper X e upper := by
  cases heval : evalInterval X e with
  | none => simp [evalUpperCheck, heval] at h
  | some I =>
      simp [evalUpperCheck, heval] at h
      exact ⟨I, heval, h⟩
theorem evalUpper_sound {n : ℕ} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : HighKIntervalExpr n} {upper : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (h : EvalUpper X e upper) : evalReal x e < (upper : ℝ) := by
  obtain ⟨I, heval, hupper⟩ := h
  have hsound := evalInterval_sound hordered hcontains e I heval
  have hupper' : (I.hi : ℝ) < (upper : ℝ) := by
    exact_mod_cast hupper
  exact hsound.2.2.trans_lt hupper'
abbrev E2 := HighKIntervalExpr 2
def qE2 : E2 := .var 0
def rE2 : E2 := .var 1
def sincE2 (trigDoubles : ℕ) (q : E2) : E2 :=
  .div (.sin trigDoubles q) q
def sincGapE2 (trigDoubles : ℕ) : E2 :=
  .sub (sincE2 trigDoubles qE2) (sincE2 trigDoubles rE2)
@[simp] theorem sincGapE2_eval (trigDoubles : ℕ) (q r : ℝ) :
    evalReal ![q, r] (sincGapE2 trigDoubles) =
      Real.sin q / q - Real.sin r / r := by
  simp [sincGapE2, sincE2, qE2, rE2, HighKIntervalExpr.div,
    HighKIntervalExpr.sub, div_eq_mul_inv, sub_eq_add_neg]
theorem uniformLower_sincGapSquare_of_enclosures
    {X : Fin 5 → RatInterval} {sqrtSteps trigDoubles : ℕ}
    {edge : HighKPlatformEdge} {qOuter rOuter : RatInterval}
    {gapUpper lower : Rat}
    (hqOuter : qOuter.Ordered) (hrOuter : rOuter.Ordered)
    (hq : EvalEnclosed X (qmaxE sqrtSteps edge) qOuter)
    (hr : EvalEnclosed X (rmaxE sqrtSteps edge) rOuter)
    (hgap : EvalUpper ![qOuter, rOuter] (sincGapE2 trigDoubles) gapUpper)
    (hgapNegative : gapUpper < 0)
    (hlower : lower < gapUpper * gapUpper) :
    UniformLower X (sincGapSquareE sqrtSteps trigDoubles edge) lower := by
  intro x hordered hcontains
  let q : ℝ := evalReal x (qmaxE sqrtSteps edge)
  let r : ℝ := evalReal x (rmaxE sqrtSteps edge)
  have hqContains : qOuter.Contains q :=
    evalEnclosed_sound hordered hcontains hq
  have hrContains : rOuter.Contains r :=
    evalEnclosed_sound hordered hcontains hr
  have hpairOrdered : ∀ i : Fin 2, ((![qOuter, rOuter] :
      Fin 2 → RatInterval) i).Ordered := by
    intro i
    fin_cases i <;> assumption
  have hpairContains : ∀ i : Fin 2, ((![qOuter, rOuter] :
      Fin 2 → RatInterval) i).Contains ((![q, r] : Fin 2 → ℝ) i) := by
    intro i
    fin_cases i <;> assumption
  have hgapReal : Real.sin q / q - Real.sin r / r < (gapUpper : ℝ) := by
    simpa using! evalUpper_sound hpairOrdered hpairContains hgap
  have hgapNegative' : (gapUpper : ℝ) < 0 := by
    exact_mod_cast hgapNegative
  have hlower' : (lower : ℝ) < (gapUpper : ℝ) * (gapUpper : ℝ) := by
    exact_mod_cast hlower
  have htarget :
      evalReal x (sincGapSquareE sqrtSteps trigDoubles edge) =
        (Real.sin q / q - Real.sin r / r) ^ 2 := by
    simp [sincGapSquareE, sincE, HighKIntervalExpr.sq,
      HighKIntervalExpr.sub, HighKIntervalExpr.div, q, r,
      div_eq_mul_inv, sub_eq_add_neg, pow_two]
  rw [htarget]
  nlinarith
theorem penaltyQuotientE_eval_eq_neg_ceff
    {x : Fin 5 → ℝ}
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (hpi : 0 < evalReal x piE)
    (hapi : 0 < evalReal x (apiE sqrtSteps edge)) :
    evalReal x (penaltyQuotientE logTerms sqrtSteps edge) =
      -evalReal x (ceffE logTerms sqrtSteps edge) := by
  simp only [penaltyQuotientE, penaltyE, qmaxE,
    HighKIntervalExpr.evalReal, HighKIntervalExpr.div]
  field_simp [hpi.ne', hapi.ne']
theorem uniformLower_penaltyQuotient_of_negCeff
    {X : Fin 5 → RatInterval} {logTerms sqrtSteps : ℕ}
    {edge : HighKPlatformEdge} {lower : Rat}
    (hpi : EvalPositive X piE)
    (hapi : EvalPositive X (apiE sqrtSteps edge))
    (hnegCeff : EvalLower X (.neg (ceffE logTerms sqrtSteps edge)) lower) :
    UniformLower X (penaltyQuotientE logTerms sqrtSteps edge) lower := by
  intro x hordered hcontains
  have hpiReal := evalPositive_sound hordered hcontains hpi
  have hapiReal := evalPositive_sound hordered hcontains hapi
  have hlower := evalLower_sound hordered hcontains hnegCeff
  rw [penaltyQuotientE_eval_eq_neg_ceff hpiReal hapiReal]
  simpa using! hlower
theorem uniformPositive_affineCorner_of_lower_components
    {X : Fin 5 → RatInterval}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    {prefactorLower qCorrectionLower rCorrectionLower penaltyLower
      sincGapLower : Rat}
    (hprefactor : UniformLower X (prefactorE logTerms sqrtSteps edge)
      prefactorLower)
    (hqCorrection : UniformLower X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE)
      qCorrectionLower)
    (hrCorrection : UniformLower X
      (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE)
      rCorrectionLower)
    (hpenalty : UniformLower X
      (penaltyQuotientE logTerms sqrtSteps edge) penaltyLower)
    (hsincGap : UniformLower X
      (sincGapSquareE sqrtSteps trigDoubles edge) sincGapLower)
    (hpositive : 0 < prefactorLower + qCorrectionLower +
      rCorrectionLower + penaltyLower + sincGapLower) :
    UniformPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N
        edge qCap rCap) := by
  intro x hordered hcontains
  have hp := hprefactor x hordered hcontains
  have hq := hqCorrection x hordered hcontains
  have hr := hrCorrection x hordered hcontains
  have hpen := hpenalty x hordered hcontains
  have hsinc := hsincGap x hordered hcontains
  have hpositive' : (0 : ℝ) <
      (prefactorLower : ℝ) + (qCorrectionLower : ℝ) +
        (rCorrectionLower : ℝ) + (penaltyLower : ℝ) +
        (sincGapLower : ℝ) := by
    exact_mod_cast hpositive
  change 0 <
    evalReal x (prefactorE logTerms sqrtSteps edge) +
      evalReal x
        (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE) +
      evalReal x
        (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE) +
      evalReal x (penaltyQuotientE logTerms sqrtSteps edge) +
      evalReal x (sincGapSquareE sqrtSteps trigDoubles edge)
  linarith
end
end Erdos1038.HighKPlatformAffineSemanticCorner
end
section
/-!
Private FILLED BUT UNCOMPILED inlining draft for the pinned public p1038 proof.
Public source: plby/lean-proofs, revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Original sources are MIT licensed; this additive review draft does not replace
the bundle's existing attribution or original proof branches.

Insert the body after AffineSemanticCorner in actual Part004. No AffineCell,
AffineTableData or generated numerical affine certificate is imported here.
The ten exact rational lower values below are filled from the bound JSON.
Their source checks have separately passed in ConstantCachedPilot; the
ten proofs below and this full semantic assembly have NOT been compiled.
-/

namespace Erdos1038.ConstantCached

open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner

noncomputable section

/-- The original Constant precision, independent of AffinePrecision. -/
def correctionLogTerms : ℕ := 24
def correctionTrigDoubles : ℕ := 8
def correctionFourierTerms : ℕ := 16

def correctionBoxes : Fin 5 → RatInterval :=
  ![point 0, point 0, point 0, point 0,
    Erdos1038.HighKPlatformIntervalSmoke.piBox]

def correctionE (logTerms trigDoubles N : ℕ) (q : Rat) :
    HighKIntervalExpr 5 :=
  circleCorrectionLowerE logTerms trigDoubles N (.rat q) piE

theorem agreeOn_circleSelfTerm_rat
    (X Y : Fin 5 → RatInterval) (trigDoubles n : ℕ) (q : Rat) :
    AgreeOn X Y
      (circleSelfTermE trigDoubles (.rat q : HighKIntervalExpr 5) n) := by
  simp [circleSelfTermE, HighKIntervalExpr.div, HighKIntervalExpr.sq,
    AgreeOn]

theorem agreeOn_circleSelfSum_rat
    (X Y : Fin 5 → RatInterval) (trigDoubles N : ℕ) (q : Rat) :
    AgreeOn X Y
      (circleSelfSumE trigDoubles (.rat q : HighKIntervalExpr 5) N) := by
  induction N with
  | zero => simp [circleSelfSumE, AgreeOn]
  | succ N ih =>
      simp [circleSelfSumE, AgreeOn, ih,
        agreeOn_circleSelfTerm_rat X Y trigDoubles N q]

/-- Only the fifth interval is read, so no cell-specific data is imported. -/
theorem agreeOn_correctionE_of_piBox
    (X : Fin 5 → RatInterval)
    (logTerms trigDoubles N : ℕ) (q : Rat)
    (hpi : X 4 = correctionBoxes 4) :
    AgreeOn X correctionBoxes (correctionE logTerms trigDoubles N q) := by
  simp [correctionE, circleCorrectionLowerE, HighKIntervalExpr.sub,
    HighKIntervalExpr.div, HighKIntervalExpr.sq, AgreeOn,
    agreeOn_circleSelfSum_rat, hpi]

theorem evalLower_correctionE_of_global
    {X : Fin 5 → RatInterval} {logTerms trigDoubles N : ℕ}
    {q lower : Rat}
    (hpi : X 4 = correctionBoxes 4)
    (hglobal : EvalLower correctionBoxes
      (correctionE logTerms trigDoubles N q) lower) :
    EvalLower X (correctionE logTerms trigDoubles N q) lower := by
  obtain ⟨I, heval, hlower⟩ := hglobal
  refine ⟨I, ?_, hlower⟩
  exact (evalInterval_eq_of_agreeOn
    (agreeOn_correctionE_of_piBox X logTerms trigDoubles N q hpi)).trans heval

/-- These two finite domains were independently counted in all 840 cells. -/
def qCaps : Fin 6 → Rat :=
  ![53 / 20, 27 / 10, 11 / 4, 14 / 5, 57 / 20, 29 / 10]

def rCaps : Fin 4 → Rat :=
  ![167 / 100, 42 / 25, 169 / 100, 17 / 10]

/-- Fallback indices are safe only together with the membership checks below. -/
def qIndex (q : Rat) : Fin 6 :=
  if q = 53 / 20 then 0 else
  if q = 27 / 10 then 1 else
  if q = 11 / 4 then 2 else
  if q = 14 / 5 then 3 else
  if q = 57 / 20 then 4 else 5

def rIndex (r : Rat) : Fin 4 :=
  if r = 167 / 100 then 0 else
  if r = 42 / 25 then 1 else
  if r = 169 / 100 then 2 else 3

/-- A closed Constant 24/8/16 correction check. No Affine N=56 certificate is used. -/
def correctionCheck (cap lower : Rat) : Bool :=
  evalLowerCheck correctionBoxes
    (correctionE correctionLogTerms correctionTrigDoubles
      correctionFourierTerms cap) lower

theorem correctionLower_of_check {cap lower : Rat}
    (h : correctionCheck cap lower = true) :
    EvalLower correctionBoxes
      (correctionE correctionLogTerms correctionTrigDoubles
        correctionFourierTerms cap) lower :=
  evalLower_of_check h

/-- The root supplies exactly ten independently proved closed checks. -/
structure CheckedCorrections (qLower : Fin 6 → Rat) (rLower : Fin 4 → Rat) : Prop where
  q : ∀ i, correctionCheck (qCaps i) (qLower i) = true
  r : ∀ i, correctionCheck (rCaps i) (rLower i) = true

def cheapConstantEndpointE
    (logTerms sqrtSteps : ℕ)
    (edge : HighKPlatformEdge) (qLower rLower : Rat) :
    HighKIntervalExpr 5 :=
  .add
    (.add
      (.add (prefactorE logTerms sqrtSteps edge) (.rat qLower))
      (.rat rLower))
    (.div (penaltyE logTerms sqrtSteps edge) (qmaxE sqrtSteps edge))

/-- The common quotient is unchanged; only additive corrections are bounded. -/
theorem constantEndpoint_uniform_of_sharedLower
    {X : Fin 5 → RatInterval}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge}
    {qCap rCap qLower rLower : Rat}
    (hq : EvalLower X
      (circleCorrectionLowerE logTerms trigDoubles N
        (.rat qCap) piE) qLower)
    (hr : EvalLower X
      (circleCorrectionLowerE logTerms trigDoubles N
        (.rat rCap) piE) rLower)
    (hcheap : EvalPositive X
      (cheapConstantEndpointE logTerms sqrtSteps edge qLower rLower)) :
    UniformPositive X
      (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
        edge qCap rCap) := by
  intro v hordered hcontains
  have hq' := evalLower_sound hordered hcontains hq
  have hr' := evalLower_sound hordered hcontains hr
  have hc := evalPositive_sound hordered hcontains hcheap
  change 0 <
    evalReal v (prefactorE logTerms sqrtSteps edge) +
      (qLower : ℝ) + (rLower : ℝ) +
      evalReal v
        (.div (penaltyE logTerms sqrtSteps edge)
          (qmaxE sqrtSteps edge)) at hc
  change 0 <
    evalReal v (prefactorE logTerms sqrtSteps edge) +
      evalReal v
        (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE) +
      evalReal v
        (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE) +
      evalReal v
        (.div (penaltyE logTerms sqrtSteps edge) (qmaxE sqrtSteps edge))
  linarith

theorem uniformPositive_of_evalPositive
    {n : ℕ} {X : Fin n → RatInterval} {e : HighKIntervalExpr n}
    (h : EvalPositive X e) : UniformPositive X e := by
  intro v hordered hcontains
  exact evalPositive_sound hordered hcontains h

/- Original consumer with only its endpoint interface generalized. -/
theorem constantEdgeCertificate_of_uniformEndpoint
    {X : Fin 5 → RatInterval} {v : Fin 5 → ℝ}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i))
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hendpoint : ∀ w : Fin 5 → ℝ,
      (∀ i, (X i).Ordered) →
      (∀ i, (X i).Contains (w i)) →
      0 < evalReal w
        (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
          edge qCap rCap)) :
    ConstantEdgeCircleCertificate
      (evalReal v (capacityE edge))
      (evalReal v (apiE sqrtSteps edge))
      (evalReal v (bpiE sqrtSteps edge))
      (evalReal v (ceffE logTerms sqrtSteps edge))
      (evalReal v (qmaxE sqrtSteps edge))
      (evalReal v (rmaxE sqrtSteps edge)) := by
  have haPi' := evalPositive_sound hordered hcontains haPi
  have hQmax' := evalPositive_sound hordered hcontains hQmax
  have hRmax' := evalPositive_sound hordered hcontains hRmax
  have hQcap' := evalNegative_sound hordered hcontains hQcap
  have hRcap' := evalNegative_sound hordered hcontains hRcap
  have hCeff' := evalNegative_sound hordered hcontains hCeff
  have hendpoint' := hendpoint v hordered hcontains
  have hQle : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hQcap'.le
  have hRle : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hRcap'.le
  have hlower := constantEndpointLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hQmax' hRmax' hQle hRle
  refine ⟨haPi', hQmax', hQle.trans hqCapPi, hRmax',
    hRle.trans hrCapPi, hCeff'.le, ?_⟩
  exact hendpoint'.trans_le hlower

/- Original consumer with only its endpoint interface generalized. -/
theorem platformConstantEdgeCalibration_of_uniformEndpoint
    {X : Fin 5 → RatInterval} {k xm xp ell : ℝ}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i,
      (X i).Contains (![k, xm, xp, ell, Real.pi] i))
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2)
    (hN : 0 < N)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hendpoint : ∀ w : Fin 5 → ℝ,
      (∀ i, (X i).Ordered) →
      (∀ i, (X i).Contains (w i)) →
      0 < evalReal w
        (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
          edge qCap rCap)) :
    PlatformConstantEdgeCalibration k (highKPlatformEdge edge k) xm xp
      (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
      (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)
      (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  have hcert := constantEdgeCertificate_of_uniformEndpoint hordered hcontains hN
    (by simp) hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax
      hQcap hRcap hCeff hendpoint
  simpa only [PlatformConstantEdgeCalibration, capacityE_eval, apiE_eval,
    bpiE_eval sqrtSteps edge hxm hxp ha2,
    ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
    qmaxE_eval, rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hcert

/- Original consumer with only its endpoint interface generalized. -/
theorem platformConstantEdgeCalibration_along_crossingPair_of_uniformEndpoint
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi ell : ℝ}
    {X : Fin 5 → RatInterval}
    {logTerms sqrtSteps trigDoubles N : ℕ} {qCap rCap : Rat}
    (branches : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (hordered : ∀ i, (X i).Ordered)
    (hkContains : ∀ k : Icc kLo kHi, (X 0).Contains k)
    (hxmContains : ∀ x ∈ Icc xmLo xmHi, (X 1).Contains x)
    (hxpContains : ∀ x ∈ Icc xpLo xpHi, (X 2).Contains x)
    (hellContains : (X 3).Contains ell)
    (hpiContains : (X 4).Contains Real.pi)
    (hxmEdge : ∀ k, branches.xMinus k < highKPlatformEdge edge k)
    (hxpEdge : ∀ k, branches.xPlus k < highKPlatformEdge edge k)
    (ha2 : ∀ k : Icc kLo kHi, highKPlatformEdge edge k < 2)
    (hN : 0 < N)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hendpoint : ∀ w : Fin 5 → ℝ,
      (∀ i, (X i).Ordered) →
      (∀ i, (X i).Contains (w i)) →
      0 < evalReal w
        (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
          edge qCap rCap)) :
    ∀ k : Icc kLo kHi,
      PlatformConstantEdgeCalibration k (highKPlatformEdge edge k)
        (branches.xMinus k) (branches.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge edge k)
          (branches.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge edge k)
          (branches.xPlus k))
        (platformEffectiveConstant ell k (highKPlatformEdge edge k)
          (branches.xMinus k) (branches.xPlus k)
          (-1 / platformExteriorWx k (highKPlatformEdge edge k)
            (branches.xMinus k))
          (1 / platformExteriorWx k (highKPlatformEdge edge k)
            (branches.xPlus k))) := by
  intro k
  have hcontains : ∀ i,
      (X i).Contains
        (![(k : ℝ), branches.xMinus k, branches.xPlus k, ell, Real.pi] i) := by
    intro i
    fin_cases i
    · exact hkContains k
    · exact hxmContains _ (branches.xMinus_mem k)
    · exact hxpContains _ (branches.xPlus_mem k)
    · exact hellContains
    · exact hpiContains
  exact platformConstantEdgeCalibration_of_uniformEndpoint hordered hcontains
    (hxmEdge k) (hxpEdge k) (ha2 k) hN
    hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax
    hQcap hRcap hCeff hendpoint


/- Exact values copied as integer strings; no float conversion. -/
def qLower : Fin 6 → Rat :=
  ![
    117529285248832610 / 1000000000000000000,
    107708807826363171 / 1000000000000000000,
    97479754419974099 / 1000000000000000000,
    86851410487405265 / 1000000000000000000,
    75857355981848511 / 1000000000000000000,
    64398483065412020 / 1000000000000000000
  ]

def rLower : Fin 4 → Rat :=
  ![
    256788642061803269 / 1000000000000000000,
    255783235768386916 / 1000000000000000000,
    254772266371934862 / 1000000000000000000,
    253754967059700889 / 1000000000000000000
  ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_0 :
    correctionCheck (qCaps 0) (qLower 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_1 :
    correctionCheck (qCaps 1) (qLower 1) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_2 :
    correctionCheck (qCaps 2) (qLower 2) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_3 :
    correctionCheck (qCaps 3) (qLower 3) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_4 :
    correctionCheck (qCaps 4) (qLower 4) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem qCorrectionCheck_5 :
    correctionCheck (qCaps 5) (qLower 5) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem rCorrectionCheck_0 :
    correctionCheck (rCaps 0) (rLower 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem rCorrectionCheck_1 :
    correctionCheck (rCaps 1) (rLower 1) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem rCorrectionCheck_2 :
    correctionCheck (rCaps 2) (rLower 2) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem rCorrectionCheck_3 :
    correctionCheck (rCaps 3) (rLower 3) = true := by
  decide +kernel

theorem checkedCorrections : CheckedCorrections qLower rLower := by
  constructor
  · intro i
    fin_cases i
    · exact qCorrectionCheck_0
    · exact qCorrectionCheck_1
    · exact qCorrectionCheck_2
    · exact qCorrectionCheck_3
    · exact qCorrectionCheck_4
    · exact qCorrectionCheck_5
  · intro i
    fin_cases i
    · exact rCorrectionCheck_0
    · exact rCorrectionCheck_1
    · exact rCorrectionCheck_2
    · exact rCorrectionCheck_3

end

end Erdos1038.ConstantCached

end
section
namespace Erdos1038.HighKPlatformAffineSemanticCalibration
open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformCrossingCertificates
open Erdos1038.HighKPlatformAffineCornerComponents
open Erdos1038.HighKPlatformAffineSemanticCorner
noncomputable section
theorem affineEdgeCertificate_of_uniformCorner_of_derivative
    {X : Fin 5 → RatInterval} {v : Fin 5 → ℝ}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i))
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hRltQ : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hcorner : UniformPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hderivativeNeg : ∀ Q ∈
      Ioo (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)),
      affineCircleScalarDerivative
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) Q < 0) :
    AffineCircleCertificate
      (evalReal v (capacityE edge))
      (evalReal v (apiE sqrtSteps edge))
      (evalReal v (bpiE sqrtSteps edge))
      (evalReal v (ceffE logTerms sqrtSteps edge))
      (evalReal v (qmaxE sqrtSteps edge))
      (evalReal v (rmaxE sqrtSteps edge)) := by
  have haPi' := evalPositive_sound hordered hcontains haPi
  have hQmax' := evalPositive_sound hordered hcontains hQmax
  have hRmax' := evalPositive_sound hordered hcontains hRmax
  have hRltQ' := evalNegative_sound hordered hcontains hRltQ
  have hQcap' := evalNegative_sound hordered hcontains hQcap
  have hRcap' := evalNegative_sound hordered hcontains hRcap
  have hCeff' := evalNegative_sound hordered hcontains hCeff
  have hcorner' := hcorner v hordered hcontains
  have hRQ : evalReal v (rmaxE sqrtSteps edge) <
      evalReal v (qmaxE sqrtSteps edge) := by
    simpa [HighKIntervalExpr.sub] using! hRltQ'
  have hQle : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hQcap'.le
  have hRle : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hRcap'.le
  have hcornerLower := affineCornerLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hQmax' hRmax' hQle hRle
  have hcornerPos : 0 < affineCircleScalar
      (evalReal v (capacityE edge))
      (evalReal v (apiE sqrtSteps edge))
      (evalReal v (bpiE sqrtSteps edge))
      (evalReal v (ceffE logTerms sqrtSteps edge))
      (evalReal v (rmaxE sqrtSteps edge))
      (evalReal v (qmaxE sqrtSteps edge))
      (evalReal v (qmaxE sqrtSteps edge)) :=
    hcorner'.trans_le hcornerLower
  have hanti : AntitoneOn
      (affineCircleScalar
        (evalReal v (capacityE edge))
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (bpiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)))
      (Icc (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge))) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    · intro Q hQ
      exact (hasDerivAt_affineCircleScalar
        (hRmax'.trans_le hQ.1)).continuousAt.continuousWithinAt
    · intro Q hQ
      rw [interior_Icc] at hQ
      exact (hasDerivAt_affineCircleScalar
        (hRmax'.trans hQ.1)).hasDerivWithinAt
    · intro Q hQ
      rw [interior_Icc] at hQ
      exact (hderivativeNeg Q hQ).le
  have hleftScalar : 0 < affineCircleScalar
      (evalReal v (capacityE edge))
      (evalReal v (apiE sqrtSteps edge))
      (evalReal v (bpiE sqrtSteps edge))
      (evalReal v (ceffE logTerms sqrtSteps edge))
      (evalReal v (rmaxE sqrtSteps edge))
      (evalReal v (qmaxE sqrtSteps edge))
      (evalReal v (rmaxE sqrtSteps edge)) :=
    hcornerPos.trans_le
      (hanti ⟨le_rfl, hRQ.le⟩ ⟨hRQ.le, le_rfl⟩ hRQ.le)
  refine ⟨haPi', hRmax', hRQ, hQle.trans hqCapPi, hCeff', ?_,
    hcornerPos, hderivativeNeg⟩
  simpa [affineCircleScalar] using! hleftScalar
theorem platformAffineCalibration_of_uniformCorner_mixedDerivative
    {X : Fin 5 → RatInterval} {k xm xp ell : ℝ}
    {logTerms sqrtSteps trigDoubles N : ℕ}
    {derivativeLogTerms derivativeSqrtSteps derivativeTrigDoubles : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i,
      (X i).Contains (![k, xm, xp, ell, Real.pi] i))
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2)
    (hN : 0 < N)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (haPi : EvalPositive X (apiE sqrtSteps edge))
    (hQmax : EvalPositive X (qmaxE sqrtSteps edge))
    (hRmax : EvalPositive X (rmaxE sqrtSteps edge))
    (hRltQ : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hcorner : UniformPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hderivative : AffineDerivativeBoxCertificate X
      derivativeLogTerms derivativeSqrtSteps derivativeTrigDoubles edge) :
    PlatformAffineCalibration k (highKPlatformEdge edge k) xm xp
      (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
      (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)
      (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  let v : Fin 5 → ℝ := ![k, xm, xp, ell, Real.pi]
  have hcontains' : ∀ i, (X i).Contains (v i) := by
    simpa only [v] using! hcontains
  have hRmaxMain : 0 < evalReal v (rmaxE sqrtSteps edge) :=
    evalPositive_sound hordered hcontains' hRmax
  have hRmaxDerivative :
      0 < evalReal v (rmaxE derivativeSqrtSteps edge) := by
    rw [rmaxE_eval derivativeSqrtSteps edge hxm hxp ha2]
    rw [rmaxE_eval sqrtSteps edge hxm hxp ha2] at hRmaxMain
    exact hRmaxMain
  have hderivativeNeg : ∀ Q ∈
      Ioo (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)),
      affineCircleScalarDerivative
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) Q < 0 := by
    intro Q hQ
    have hQ' : Q ∈ Ioo
        (evalReal v (rmaxE derivativeSqrtSteps edge))
        (evalReal v (qmaxE derivativeSqrtSteps edge)) := by
      simpa only [apiE_eval, qmaxE_eval,
        rmaxE_eval derivativeSqrtSteps edge hxm hxp ha2,
        rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hQ
    have hd := affineDerivative_neg_of_boxCertificate hderivative
      hordered hcontains' (by simp [v]) hRmaxDerivative Q hQ'
    simpa only [apiE_eval,
      ceffE_eval derivativeLogTerms derivativeSqrtSteps edge hxm hxp ha2,
      ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
      rmaxE_eval derivativeSqrtSteps edge hxm hxp ha2,
      rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hd
  have hcert := affineEdgeCertificate_of_uniformCorner_of_derivative
    hordered hcontains' hN (by simp [v]) hqCapPos hqCapPi
    hrCapPos hrCapPi haPi hQmax hRmax hRltQ hQcap hRcap hCeff hcorner
    hderivativeNeg
  simpa only [v, PlatformAffineCalibration, capacityE_eval, apiE_eval,
    bpiE_eval sqrtSteps edge hxm hxp ha2,
    ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
    qmaxE_eval, rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hcert
end
end Erdos1038.HighKPlatformAffineSemanticCalibration
end
section
namespace Erdos1038.HighKPlatformGlobalCrossingProbes
open Erdos1038 RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformCrossingCertificates
set_option maxHeartbeats 4000000 in
def logTerms : ℕ := 80
set_option maxHeartbeats 4000000 in
def sqrtSteps : ℕ := 64
set_option maxHeartbeats 4000000 in
def zeroBox : RatInterval := point 0
set_option maxHeartbeats 4000000 in
def affineKBox : RatInterval := ⟨36 / 25, 21 / 10⟩
set_option maxHeartbeats 4000000 in
def affineXmBox : RatInterval :=
  ⟨-641802910676097 / 1000000000000000,
    -528928450561710 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def affineXpBox : RatInterval :=
  ⟨1091428751156203 / 1000000000000000,
    1157344632210514 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def constantKBox : RatInterval := ⟨21 / 10, 21 / 5⟩
set_option maxHeartbeats 4000000 in
def constantXmBox : RatInterval :=
  ⟨-789424179955935 / 1000000000000000,
    -640884496499893 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def constantXpBox : RatInterval :=
  ⟨1031934839326393 / 1000000000000000,
    1133133846533857 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def endpointBoxes (side : PlatformCrossingSide)
    (k x : Rat) : Fin 5 → RatInterval :=
  match side with
  | .minus => ![point k, point x, zeroBox, zeroBox, zeroBox]
  | .plus => ![point k, zeroBox, point x, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
def envelopeBoxes (side : PlatformCrossingSide)
    (K X : RatInterval) : Fin 5 → RatInterval :=
  match side with
  | .minus => ![K, X, zeroBox, zeroBox, zeroBox]
  | .plus => ![K, zeroBox, X, zeroBox, zeroBox]
set_option maxHeartbeats 4000000 in
def affineMinusEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .minus affineKBox affineXmBox
set_option maxHeartbeats 4000000 in
def affinePlusEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .plus affineKBox affineXpBox
set_option maxHeartbeats 4000000 in
def constantMinusEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .minus constantKBox constantXmBox
set_option maxHeartbeats 4000000 in
def constantPlusEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .plus constantKBox constantXpBox
set_option maxHeartbeats 4000000 in
def affineMinusSlopeBox : RatInterval :=
  (evalInterval affineMinusEnvelope
    (crossingSlopeE logTerms sqrtSteps .affine .minus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affinePlusSlopeBox : RatInterval :=
  (evalInterval affinePlusEnvelope
    (crossingSlopeE logTerms sqrtSteps .affine .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def constantMinusSlopeBox : RatInterval :=
  (evalInterval constantMinusEnvelope
    (crossingSlopeE logTerms sqrtSteps .constant .minus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def constantPlusSlopeBox : RatInterval :=
  (evalInterval constantPlusEnvelope
    (crossingSlopeE logTerms sqrtSteps .constant .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affineMinusCorrectionE : HighKIntervalExpr 5 :=
  .sub e1 (.mul (rhoZeroE sqrtSteps .affine)
    (rhoE sqrtSteps .affine xmE))
set_option maxHeartbeats 4000000 in
def affinePlusCorrectionE : HighKIntervalExpr 5 :=
  .sub e1 (.mul (rhoZeroE sqrtSteps .affine)
    (rhoE sqrtSteps .affine xpE))
set_option maxHeartbeats 4000000 in
def constantMinusCorrectionE : HighKIntervalExpr 5 :=
  .sub e1 (.mul (rhoZeroE sqrtSteps .constant)
    (rhoE sqrtSteps .constant xmE))
set_option maxHeartbeats 4000000 in
def constantPlusCorrectionE : HighKIntervalExpr 5 :=
  .sub e1 (.mul (rhoZeroE sqrtSteps .constant)
    (rhoE sqrtSteps .constant xpE))
set_option maxHeartbeats 4000000 in
def affineMidK : Rat := 177 / 100
set_option maxHeartbeats 4000000 in
def affinePlusLeftX : RatInterval :=
  ⟨1091428751156203 / 1000000000000000,
    1142637917473820 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def affinePlusRightX : RatInterval :=
  ⟨1142637917473817 / 1000000000000000,
    1157344632210514 / 1000000000000000⟩
set_option maxHeartbeats 4000000 in
def affinePlusLeftK : RatInterval := ⟨affineKBox.lo, affineMidK⟩
set_option maxHeartbeats 4000000 in
def affinePlusRightK : RatInterval := ⟨affineMidK, affineKBox.hi⟩
set_option maxHeartbeats 4000000 in
def affinePlusLeftEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .plus affinePlusLeftK affinePlusLeftX
set_option maxHeartbeats 4000000 in
def affinePlusRightEnvelope : Fin 5 → RatInterval :=
  envelopeBoxes .plus affinePlusRightK affinePlusRightX
set_option maxHeartbeats 4000000 in
def affinePlusLeftSlopeBox : RatInterval :=
  (evalInterval affinePlusLeftEnvelope
    (crossingSlopeE logTerms sqrtSteps .affine .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affinePlusRightSlopeBox : RatInterval :=
  (evalInterval affinePlusRightEnvelope
    (crossingSlopeE logTerms sqrtSteps .affine .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affinePlusNodeK (i : Fin 9) : Rat :=
  36 / 25 + i * (33 / 400)
set_option maxHeartbeats 4000000 in
def affinePlusNodeXLo : Fin 9 → Rat :=
  ![1091428751156203 / 1000000000000000,
    1111626531329036 / 1000000000000000,
    1125724259865208 / 1000000000000000,
    1135578209993644 / 1000000000000000,
    1142637917473817 / 1000000000000000,
    1147858860197858 / 1000000000000000,
    1151831927612330 / 1000000000000000,
    1154919032079676 / 1000000000000000,
    1157344632210511 / 1000000000000000]
set_option maxHeartbeats 4000000 in
def affinePlusNodeXHi : Fin 9 → Rat :=
  ![1091428751156206 / 1000000000000000,
    1111626531329039 / 1000000000000000,
    1125724259865210 / 1000000000000000,
    1135578209993647 / 1000000000000000,
    1142637917473820 / 1000000000000000,
    1147858860197861 / 1000000000000000,
    1151831927612333 / 1000000000000000,
    1154919032079679 / 1000000000000000,
    1157344632210514 / 1000000000000000]
set_option maxHeartbeats 4000000 in
def affinePlusOctantK (i : Fin 8) : RatInterval :=
  ⟨affinePlusNodeK i.castSucc, affinePlusNodeK i.succ⟩
set_option maxHeartbeats 4000000 in
def affinePlusOctantX (i : Fin 8) : RatInterval :=
  ⟨affinePlusNodeXLo i.castSucc, affinePlusNodeXHi i.succ⟩
set_option maxHeartbeats 4000000 in
def affinePlusOctantEnvelope (i : Fin 8) : Fin 5 → RatInterval :=
  envelopeBoxes .plus (affinePlusOctantK i) (affinePlusOctantX i)
set_option maxHeartbeats 4000000 in
def affinePlusOctantSlopeBox (i : Fin 8) : RatInterval :=
  (evalInterval (affinePlusOctantEnvelope i)
    (crossingSlopeE logTerms sqrtSteps .affine .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affinePlusQuartetK : Fin 4 → RatInterval
  | 0 => ⟨affinePlusNodeK 0, affinePlusNodeK 2⟩
  | 1 => ⟨affinePlusNodeK 2, affinePlusNodeK 4⟩
  | 2 => ⟨affinePlusNodeK 4, affinePlusNodeK 6⟩
  | 3 => ⟨affinePlusNodeK 6, affinePlusNodeK 8⟩
set_option maxHeartbeats 4000000 in
def affinePlusQuartetX : Fin 4 → RatInterval
  | 0 => ⟨affinePlusNodeXLo 0, affinePlusNodeXHi 2⟩
  | 1 => ⟨affinePlusNodeXLo 2, affinePlusNodeXHi 4⟩
  | 2 => ⟨affinePlusNodeXLo 4, affinePlusNodeXHi 6⟩
  | 3 => ⟨affinePlusNodeXLo 6, affinePlusNodeXHi 8⟩
set_option maxHeartbeats 4000000 in
def affinePlusQuartetEnvelope (i : Fin 4) : Fin 5 → RatInterval :=
  envelopeBoxes .plus (affinePlusQuartetK i) (affinePlusQuartetX i)
set_option maxHeartbeats 4000000 in
def affinePlusQuartetSlopeBox (i : Fin 4) : RatInterval :=
  (evalInterval (affinePlusQuartetEnvelope i)
    (crossingSlopeE logTerms sqrtSteps .affine .plus)).getD zeroBox
set_option maxHeartbeats 4000000 in
def affinePlusBoundaryEnvelope (x : Rat) : Fin 5 → RatInterval :=
  envelopeBoxes .plus affineKBox (point x)
set_option maxHeartbeats 4000000 in
def affinePlusRectXNode (j : Fin 5) : Rat :=
  affineXpBox.lo + j * ((affineXpBox.hi - affineXpBox.lo) / 4)
set_option maxHeartbeats 4000000 in
def affinePlusRectX (j : Fin 4) : RatInterval :=
  ⟨affinePlusRectXNode j.castSucc, affinePlusRectXNode j.succ⟩
set_option maxHeartbeats 4000000 in
def affinePlusRectEnvelope (i j : Fin 4) : Fin 5 → RatInterval :=
  envelopeBoxes .plus (affinePlusQuartetK i) (affinePlusRectX j)
set_option maxHeartbeats 4000000 in
def affinePlusRect8XNode (j : Fin 9) : Rat :=
  affineXpBox.lo + j * ((affineXpBox.hi - affineXpBox.lo) / 8)
set_option maxHeartbeats 4000000 in
def affinePlusRect8X (j : Fin 8) : RatInterval :=
  ⟨affinePlusRect8XNode j.castSucc, affinePlusRect8XNode j.succ⟩
set_option maxHeartbeats 4000000 in
def affinePlusRect8Envelope (i j : Fin 8) : Fin 5 → RatInterval :=
  envelopeBoxes .plus (affinePlusOctantK i) (affinePlusRect8X j)
end Erdos1038.HighKPlatformGlobalCrossingProbes
end
section
namespace Erdos1038.HighKPlatformGlobalCrossingCertificates
open Erdos1038 Set RatInterval HighKIntervalExpr
open Erdos1038.HighKPlatformFormula
open Erdos1038.HighKPlatformGlobalCrossingProbes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem endpointBoxes_ordered (side : PlatformCrossingSide) (k x : Rat) :
    ∀ i, (endpointBoxes side k x i).Ordered := by
  cases side <;> intro i <;> fin_cases i <;>
    norm_num [endpointBoxes, zeroBox, point, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem envelopeBoxes_ordered (side : PlatformCrossingSide)
    {K X : RatInterval} (hK : K.Ordered) (hX : X.Ordered) :
    ∀ i, (envelopeBoxes side K X i).Ordered := by
  cases side <;> intro i <;> fin_cases i <;>
    simp_all [envelopeBoxes, zeroBox, point, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem endpointBoxes_contains (side : PlatformCrossingSide) (k x : Rat) :
    ∀ i, (endpointBoxes side k x i).Contains
      (crossingEnvironment side (k : ℝ) (x : ℝ) 0 0 0 i) := by
  cases side <;> intro i <;> fin_cases i <;>
    norm_num [endpointBoxes, crossingEnvironment, zeroBox, point,
      RatInterval.Contains]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem envelopeBoxes_contains (side : PlatformCrossingSide)
    {K X : RatInterval} {k x : ℝ}
    (hk : K.Contains k) (hx : X.Contains x) :
    ∀ i, (envelopeBoxes side K X i).Contains
      (crossingEnvironment side k x 0 0 0 i) := by
  cases side <;> intro i <;> fin_cases i <;>
    simp_all [envelopeBoxes, crossingEnvironment, zeroBox, point,
      RatInterval.Contains]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affineK_ordered : affineKBox.Ordered := by
  norm_num [affineKBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affineXm_ordered : affineXmBox.Ordered := by
  norm_num [affineXmBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affineXp_ordered : affineXpBox.Ordered := by
  norm_num [affineXpBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem constantK_ordered : constantKBox.Ordered := by
  norm_num [constantKBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem constantXm_ordered : constantXmBox.Ordered := by
  norm_num [constantXmBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem constantXp_ordered : constantXpBox.Ordered := by
  norm_num [constantXpBox, RatInterval.Ordered]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusAtLo_signs :
    crossingBracketSigns .minus
      (endpointBoxes .minus affineKBox.lo affineXmBox.lo)
      (endpointBoxes .minus affineKBox.lo affineXmBox.hi)
      (crossingWE logTerms sqrtSteps .affine .minus) := by
  change EvalPositive _ _ ∧ EvalNegative _ _
  exact ⟨evalPositive_of_check (by decide +kernel),
    evalNegative_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusAtHi_signs :
    crossingBracketSigns .minus
      (endpointBoxes .minus affineKBox.hi affineXmBox.lo)
      (endpointBoxes .minus affineKBox.hi affineXmBox.hi)
      (crossingWE logTerms sqrtSteps .affine .minus) := by
  change EvalPositive _ _ ∧ EvalNegative _ _
  exact ⟨evalPositive_of_check (by decide +kernel),
    evalNegative_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusWx_sign : crossingWxSign .minus affineMinusEnvelope
    (crossingWxE sqrtSteps .affine .minus) := by
  change EvalNegative affineMinusEnvelope _
  exact evalNegative_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusSlope_eval :
    evalInterval affineMinusEnvelope
      (crossingSlopeE logTerms sqrtSteps .affine .minus) =
        some affineMinusSlopeBox := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def affineMinusCertificate : PlatformCrossingBranchCertificate
    logTerms sqrtSteps .affine .minus where
  atLoLeft := endpointBoxes .minus affineKBox.lo affineXmBox.lo
  atLoRight := endpointBoxes .minus affineKBox.lo affineXmBox.hi
  atHiLeft := endpointBoxes .minus affineKBox.hi affineXmBox.lo
  atHiRight := endpointBoxes .minus affineKBox.hi affineXmBox.hi
  envelope := affineMinusEnvelope
  orientation := .decreasing
  slopeBox := affineMinusSlopeBox
  atLoLeft_ordered := endpointBoxes_ordered _ _ _
  atLoRight_ordered := endpointBoxes_ordered _ _ _
  atHiLeft_ordered := endpointBoxes_ordered _ _ _
  atHiRight_ordered := endpointBoxes_ordered _ _ _
  envelope_ordered := envelopeBoxes_ordered _ affineK_ordered affineXm_ordered
  atLo_signs := affineMinusAtLo_signs
  atHi_signs := affineMinusAtHi_signs
  wx_sign := affineMinusWx_sign
  slope_eval := affineMinusSlope_eval
  slope_ordered := by
    change affineMinusSlopeBox.lo ≤ affineMinusSlopeBox.hi
    decide +kernel
  slope_sign := by
    change affineMinusSlopeBox.hi < 0
    decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusAtLo_signs :
    crossingBracketSigns .minus
      (endpointBoxes .minus constantKBox.lo constantXmBox.lo)
      (endpointBoxes .minus constantKBox.lo constantXmBox.hi)
      (crossingWE logTerms sqrtSteps .constant .minus) := by
  change EvalPositive _ _ ∧ EvalNegative _ _
  exact ⟨evalPositive_of_check (by decide +kernel),
    evalNegative_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusAtHi_signs :
    crossingBracketSigns .minus
      (endpointBoxes .minus constantKBox.hi constantXmBox.lo)
      (endpointBoxes .minus constantKBox.hi constantXmBox.hi)
      (crossingWE logTerms sqrtSteps .constant .minus) := by
  change EvalPositive _ _ ∧ EvalNegative _ _
  exact ⟨evalPositive_of_check (by decide +kernel),
    evalNegative_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusWx_sign : crossingWxSign .minus constantMinusEnvelope
    (crossingWxE sqrtSteps .constant .minus) := by
  change EvalNegative constantMinusEnvelope _
  exact evalNegative_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusSlope_eval :
    evalInterval constantMinusEnvelope
      (crossingSlopeE logTerms sqrtSteps .constant .minus) =
        some constantMinusSlopeBox := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def constantMinusCertificate : PlatformCrossingBranchCertificate
    logTerms sqrtSteps .constant .minus where
  atLoLeft := endpointBoxes .minus constantKBox.lo constantXmBox.lo
  atLoRight := endpointBoxes .minus constantKBox.lo constantXmBox.hi
  atHiLeft := endpointBoxes .minus constantKBox.hi constantXmBox.lo
  atHiRight := endpointBoxes .minus constantKBox.hi constantXmBox.hi
  envelope := constantMinusEnvelope
  orientation := .decreasing
  slopeBox := constantMinusSlopeBox
  atLoLeft_ordered := endpointBoxes_ordered _ _ _
  atLoRight_ordered := endpointBoxes_ordered _ _ _
  atHiLeft_ordered := endpointBoxes_ordered _ _ _
  atHiRight_ordered := endpointBoxes_ordered _ _ _
  envelope_ordered := envelopeBoxes_ordered _ constantK_ordered constantXm_ordered
  atLo_signs := constantMinusAtLo_signs
  atHi_signs := constantMinusAtHi_signs
  wx_sign := constantMinusWx_sign
  slope_eval := constantMinusSlope_eval
  slope_ordered := by
    change constantMinusSlopeBox.lo ≤ constantMinusSlopeBox.hi
    decide +kernel
  slope_sign := by
    change constantMinusSlopeBox.hi < 0
    decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusAtLo_signs :
    crossingBracketSigns .plus
      (endpointBoxes .plus constantKBox.lo constantXpBox.lo)
      (endpointBoxes .plus constantKBox.lo constantXpBox.hi)
      (crossingWE logTerms sqrtSteps .constant .plus) := by
  change EvalNegative _ _ ∧ EvalPositive _ _
  exact ⟨evalNegative_of_check (by decide +kernel),
    evalPositive_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusAtHi_signs :
    crossingBracketSigns .plus
      (endpointBoxes .plus constantKBox.hi constantXpBox.lo)
      (endpointBoxes .plus constantKBox.hi constantXpBox.hi)
      (crossingWE logTerms sqrtSteps .constant .plus) := by
  change EvalNegative _ _ ∧ EvalPositive _ _
  exact ⟨evalNegative_of_check (by decide +kernel),
    evalPositive_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusWx_sign : crossingWxSign .plus constantPlusEnvelope
    (crossingWxE sqrtSteps .constant .plus) := by
  change EvalPositive constantPlusEnvelope _
  exact evalPositive_of_check (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusSlope_eval :
    evalInterval constantPlusEnvelope
      (crossingSlopeE logTerms sqrtSteps .constant .plus) =
        some constantPlusSlopeBox := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def constantPlusCertificate : PlatformCrossingBranchCertificate
    logTerms sqrtSteps .constant .plus where
  atLoLeft := endpointBoxes .plus constantKBox.lo constantXpBox.lo
  atLoRight := endpointBoxes .plus constantKBox.lo constantXpBox.hi
  atHiLeft := endpointBoxes .plus constantKBox.hi constantXpBox.lo
  atHiRight := endpointBoxes .plus constantKBox.hi constantXpBox.hi
  envelope := constantPlusEnvelope
  orientation := .decreasing
  slopeBox := constantPlusSlopeBox
  atLoLeft_ordered := endpointBoxes_ordered _ _ _
  atLoRight_ordered := endpointBoxes_ordered _ _ _
  atHiLeft_ordered := endpointBoxes_ordered _ _ _
  atHiRight_ordered := endpointBoxes_ordered _ _ _
  envelope_ordered := envelopeBoxes_ordered _ constantK_ordered constantXp_ordered
  atLo_signs := constantPlusAtLo_signs
  atHi_signs := constantPlusAtHi_signs
  wx_sign := constantPlusWx_sign
  slope_eval := constantPlusSlope_eval
  slope_ordered := by
    change constantPlusSlopeBox.lo ≤ constantPlusSlopeBox.hi
    decide +kernel
  slope_sign := by
    change constantPlusSlopeBox.hi < 0
    decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusDiffDomain_check :
    HighKPlatformCrossingCertificates.diffDomainCheck affineMinusEnvelope
      (crossingWE logTerms sqrtSteps .affine .minus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affineMinusCorrection_check :
    HighKPlatformCrossingCertificates.evalNonzeroCheck
      affineMinusEnvelope affineMinusCorrectionE = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusDiffDomain_check :
    HighKPlatformCrossingCertificates.diffDomainCheck constantMinusEnvelope
      (crossingWE logTerms sqrtSteps .constant .minus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantMinusCorrection_check :
    HighKPlatformCrossingCertificates.evalNonzeroCheck
      constantMinusEnvelope constantMinusCorrectionE = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusDiffDomain_check :
    HighKPlatformCrossingCertificates.diffDomainCheck constantPlusEnvelope
      (crossingWE logTerms sqrtSteps .constant .plus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem constantPlusCorrection_check :
    HighKPlatformCrossingCertificates.evalNonzeroCheck
      constantPlusEnvelope constantPlusCorrectionE = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem existsUnique_affineMinusBranch :
    ∃! root : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .affine k) (root k) = 0 := by
  apply affineMinusCertificate.existsUnique_continuous_crossing
      (other := 0) (ell := 0) (pi := 0)
  · exact_mod_cast affineK_ordered
  · exact_mod_cast affineXm_ordered
  · simpa [affineMinusCertificate] using!
      endpointBoxes_contains .minus affineKBox.lo affineXmBox.lo
  · simpa [affineMinusCertificate] using!
      endpointBoxes_contains .minus affineKBox.lo affineXmBox.hi
  · simpa [affineMinusCertificate] using!
      endpointBoxes_contains .minus affineKBox.hi affineXmBox.lo
  · simpa [affineMinusCertificate] using!
      endpointBoxes_contains .minus affineKBox.hi affineXmBox.hi
  · intro k hk x hx
    have hk' : affineKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : affineXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [affineMinusCertificate, affineMinusEnvelope] using!
      envelopeBoxes_contains .minus hk' hx'
  · intro x hx
    change x < 0
    have hupper := hx.2
    norm_num [affineXmBox] at hupper
    linarith
  · intro k hk
    have hkUpper := hk.2
    norm_num [affineKBox, highKPlatformEdge] at hkUpper ⊢
    linarith
  · intro k hk x hx
    have hkUpper := hk.2
    have hxUpper := hx.2
    norm_num [affineKBox, affineXmBox, highKPlatformEdge]
      at hkUpper hxUpper ⊢
    linarith
  · intro k hk
    have hkLower := hk.1
    norm_num [affineKBox, highKPlatformEdge] at hkLower ⊢
    linarith
  · intro k hk x hx
    have hk' : affineKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : affineXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .minus hk' hx'
    have hne :=
      HighKPlatformCrossingCertificates.evalReal_ne_zero_of_check
        affineMinusCertificate.envelope_ordered
        (by simpa [affineMinusCertificate, affineMinusEnvelope] using! hcontains)
        affineMinusCorrection_check
    simpa [affineMinusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro k hk x hx
    have hk' : affineKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : affineXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    apply HighKPlatformCrossingCertificates.diffDomain_of_check
      affineMinusCertificate.envelope_ordered
      (by simpa [affineMinusCertificate, affineMinusEnvelope] using!
        envelopeBoxes_contains .minus hk' hx')
    exact affineMinusDiffDomain_check
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem existsUnique_constantMinusBranch :
    ∃! root : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .constant k) (root k) = 0 := by
  apply constantMinusCertificate.existsUnique_continuous_crossing
      (other := 0) (ell := 0) (pi := 0)
  · exact_mod_cast constantK_ordered
  · exact_mod_cast constantXm_ordered
  · simpa [constantMinusCertificate] using!
      endpointBoxes_contains .minus constantKBox.lo constantXmBox.lo
  · simpa [constantMinusCertificate] using!
      endpointBoxes_contains .minus constantKBox.lo constantXmBox.hi
  · simpa [constantMinusCertificate] using!
      endpointBoxes_contains .minus constantKBox.hi constantXmBox.lo
  · simpa [constantMinusCertificate] using!
      endpointBoxes_contains .minus constantKBox.hi constantXmBox.hi
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [constantMinusCertificate, constantMinusEnvelope] using!
      envelopeBoxes_contains .minus hk' hx'
  · intro x hx
    change x < 0
    have hupper := hx.2
    norm_num [constantXmBox] at hupper
    linarith
  · intro k hk
    norm_num [highKPlatformEdge]
  · intro k hk x hx
    have hxUpper := hx.2
    norm_num [constantXmBox, highKPlatformEdge] at hxUpper ⊢
    linarith
  · intro k hk
    norm_num [highKPlatformEdge]
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .minus hk' hx'
    have hne :=
      HighKPlatformCrossingCertificates.evalReal_ne_zero_of_check
        constantMinusCertificate.envelope_ordered
        (by simpa [constantMinusCertificate, constantMinusEnvelope] using! hcontains)
        constantMinusCorrection_check
    simpa [constantMinusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXmBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    apply HighKPlatformCrossingCertificates.diffDomain_of_check
      constantMinusCertificate.envelope_ordered
      (by simpa [constantMinusCertificate, constantMinusEnvelope] using!
        envelopeBoxes_contains .minus hk' hx')
    exact constantMinusDiffDomain_check
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem existsUnique_constantPlusBranch :
    ∃! root : Icc (constantKBox.lo : ℝ) (constantKBox.hi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .constant k) (root k) = 0 := by
  apply constantPlusCertificate.existsUnique_continuous_crossing
      (other := 0) (ell := 0) (pi := 0)
  · exact_mod_cast constantK_ordered
  · exact_mod_cast constantXp_ordered
  · simpa [constantPlusCertificate] using!
      endpointBoxes_contains .plus constantKBox.lo constantXpBox.lo
  · simpa [constantPlusCertificate] using!
      endpointBoxes_contains .plus constantKBox.lo constantXpBox.hi
  · simpa [constantPlusCertificate] using!
      endpointBoxes_contains .plus constantKBox.hi constantXpBox.lo
  · simpa [constantPlusCertificate] using!
      endpointBoxes_contains .plus constantKBox.hi constantXpBox.hi
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    simpa [constantPlusCertificate, constantPlusEnvelope] using!
      envelopeBoxes_contains .plus hk' hx'
  · intro x hx
    change 0 < x
    have hlower := hx.1
    norm_num [constantXpBox] at hlower
    linarith
  · intro k hk
    norm_num [highKPlatformEdge]
  · intro k hk x hx
    have hxUpper := hx.2
    norm_num [constantXpBox, highKPlatformEdge] at hxUpper ⊢
    linarith
  · intro k hk
    norm_num [highKPlatformEdge]
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .plus hk' hx'
    have hne :=
      HighKPlatformCrossingCertificates.evalReal_ne_zero_of_check
        constantPlusCertificate.envelope_ordered
        (by simpa [constantPlusCertificate, constantPlusEnvelope] using! hcontains)
        constantPlusCorrection_check
    simpa [constantPlusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  · intro k hk x hx
    have hk' : constantKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : constantXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    apply HighKPlatformCrossingCertificates.diffDomain_of_check
      constantPlusCertificate.envelope_ordered
      (by simpa [constantPlusCertificate, constantPlusEnvelope] using!
        envelopeBoxes_contains .plus hk' hx')
    exact constantPlusDiffDomain_check
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusDiffDomain_check :
    HighKPlatformCrossingCertificates.diffDomainCheck affinePlusEnvelope
      (crossingWE logTerms sqrtSteps .affine .plus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusCorrection_check :
    HighKPlatformCrossingCertificates.evalNonzeroCheck
      affinePlusEnvelope affinePlusCorrectionE = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusRect8Wx_check : ∀ i j : Fin 8,
    evalPositiveCheck (affinePlusRect8Envelope i j)
      (crossingWxE sqrtSteps .affine .plus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusRect8Slope_check : ∀ i j : Fin 8,
    evalPositiveCheck (affinePlusRect8Envelope i j)
      (crossingSlopeE logTerms sqrtSteps .affine .plus) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusAtLo_signs :
    crossingBracketSigns .plus
      (endpointBoxes .plus affineKBox.lo affineXpBox.lo)
      (endpointBoxes .plus affineKBox.lo affineXpBox.hi)
      (crossingWE logTerms sqrtSteps .affine .plus) := by
  change EvalNegative _ _ ∧ EvalPositive _ _
  exact ⟨evalNegative_of_check (by decide +kernel),
    evalPositive_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem affinePlusAtHi_signs :
    crossingBracketSigns .plus
      (endpointBoxes .plus affineKBox.hi affineXpBox.lo)
      (endpointBoxes .plus affineKBox.hi affineXpBox.hi)
      (crossingWE logTerms sqrtSteps .affine .plus) := by
  change EvalNegative _ _ ∧ EvalPositive _ _
  exact ⟨evalNegative_of_check (by decide +kernel),
    evalPositive_of_check (by decide +kernel)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusOctantK_ordered (i : Fin 8) :
    (affinePlusOctantK i).Ordered := by
  change (affinePlusOctantK i).lo ≤ (affinePlusOctantK i).hi
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusRect8X_ordered (j : Fin 8) :
    (affinePlusRect8X j).Ordered := by
  change (affinePlusRect8X j).lo ≤ (affinePlusRect8X j).hi
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusRect8Envelope_ordered (i j : Fin 8) :
    ∀ q, (affinePlusRect8Envelope i j q).Ordered := by
  exact envelopeBoxes_ordered .plus
    (affinePlusOctantK_ordered i) (affinePlusRect8X_ordered j)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem exists_affinePlusOctantK {k : ℝ}
    (hk : k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)) :
    ∃ i : Fin 8, (affinePlusOctantK i).Contains k := by
  have hk' : k ∈ Icc (36 / 25 : ℝ)
      ((36 / 25 : ℝ) + 8 * (33 / 400 : ℝ)) := by
    constructor
    · simpa [affineKBox] using! hk.1
    · have hupper := hk.2
      norm_num [affineKBox] at hupper ⊢
      exact hupper
  obtain ⟨i, hi⟩ := exists_uniformGrid_cell
    (start := (36 / 25 : ℝ)) (step := (33 / 400 : ℝ))
    (N := 8) (by norm_num) (by norm_num) hk'
  refine ⟨i, ?_⟩
  simpa [affinePlusOctantK, affinePlusNodeK, RatInterval.Contains,
    div_eq_mul_inv] using! hi
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem exists_affinePlusRect8X {x : ℝ}
    (hx : x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) :
    ∃ j : Fin 8, (affinePlusRect8X j).Contains x := by
  have hx' : x ∈ Icc (affineXpBox.lo : ℝ)
      ((affineXpBox.lo : ℝ) + 8 *
        (((affineXpBox.hi - affineXpBox.lo) / 8 : Rat) : ℝ)) := by
    constructor
    · exact hx.1
    · have hupper := hx.2
      norm_num [affineXpBox] at hupper ⊢
      exact hupper
  obtain ⟨j, hj⟩ := exists_uniformGrid_cell
    (start := (affineXpBox.lo : ℝ))
    (step := (((affineXpBox.hi - affineXpBox.lo) / 8 : Rat) : ℝ))
    (N := 8) (by norm_num [affineXpBox]) (by norm_num) hx'
  refine ⟨j, ?_⟩
  simpa [affinePlusRect8X, affinePlusRect8XNode,
    RatInterval.Contains] using! hj
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusWeakBracketAtLo :
    WeakCrossingBracket .plus
      (fun x ↦ platformExteriorW (affineKBox.lo : ℝ)
        (highKPlatformEdge .affine (affineKBox.lo : ℝ)) x)
      (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) := by
  have hl := evalNegative_sound
    (endpointBoxes_ordered .plus affineKBox.lo affineXpBox.lo)
    (endpointBoxes_contains .plus affineKBox.lo affineXpBox.lo)
    affinePlusAtLo_signs.1
  have hr := evalPositive_sound
    (endpointBoxes_ordered .plus affineKBox.lo affineXpBox.hi)
    (endpointBoxes_contains .plus affineKBox.lo affineXpBox.hi)
    affinePlusAtLo_signs.2
  rw [crossingWE_eval logTerms sqrtSteps .affine .plus
    (by norm_num [CrossingCoordinateHasSide, affineXpBox])] at hl
  rw [crossingWE_eval logTerms sqrtSteps .affine .plus
    (by norm_num [CrossingCoordinateHasSide, affineXpBox])] at hr
  exact ⟨hl.le, hr.le⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem affinePlusWeakBracketAtHi :
    WeakCrossingBracket .plus
      (fun x ↦ platformExteriorW (affineKBox.hi : ℝ)
        (highKPlatformEdge .affine (affineKBox.hi : ℝ)) x)
      (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) := by
  have hl := evalNegative_sound
    (endpointBoxes_ordered .plus affineKBox.hi affineXpBox.lo)
    (endpointBoxes_contains .plus affineKBox.hi affineXpBox.lo)
    affinePlusAtHi_signs.1
  have hr := evalPositive_sound
    (endpointBoxes_ordered .plus affineKBox.hi affineXpBox.hi)
    (endpointBoxes_contains .plus affineKBox.hi affineXpBox.hi)
    affinePlusAtHi_signs.2
  rw [crossingWE_eval logTerms sqrtSteps .affine .plus
    (by norm_num [CrossingCoordinateHasSide, affineXpBox])] at hl
  rw [crossingWE_eval logTerms sqrtSteps .affine .plus
    (by norm_num [CrossingCoordinateHasSide, affineXpBox])] at hr
  exact ⟨hl.le, hr.le⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem existsUnique_affinePlusBranch :
    ∃! root : Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) ∧
          platformExteriorW k (highKPlatformEdge .affine k) (root k) = 0 := by
  let F : ℝ → ℝ → ℝ := fun k x ↦
    platformExteriorW k (highKPlatformEdge .affine k) x
  let Fx : ℝ → ℝ → ℝ := fun k x ↦
    platformExteriorWx k (highKPlatformEdge .affine k) x
  let Fk : ℝ → ℝ → ℝ := fun k x ↦
    evalReal (crossingEnvironment .plus k x 0 0 0)
      (diffExpr 0 (crossingWE logTerms sqrtSteps .affine .plus))
  have hkOrder : (affineKBox.lo : ℝ) ≤ (affineKBox.hi : ℝ) := by
    exact_mod_cast affineK_ordered
  have hxOrder : (affineXpBox.lo : ℝ) ≤ (affineXpBox.hi : ℝ) := by
    exact_mod_cast affineXp_ordered
  have hcoordinate : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
      CrossingCoordinateHasSide .plus x := by
    intro x hx
    change 0 < x
    have hlower := hx.1
    norm_num [affineXpBox] at hlower
    linarith
  have ha0 : ∀ k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      0 < highKPlatformEdge .affine k := by
    intro k hk
    have hkUpper := hk.2
    norm_num [affineKBox, highKPlatformEdge] at hkUpper ⊢
    linarith
  have hxa : ∀ k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      ∀ x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
        x < highKPlatformEdge .affine k := by
    intro k hk x hx
    have hkUpper := hk.2
    have hxUpper := hx.2
    norm_num [affineKBox, affineXpBox, highKPlatformEdge]
      at hkUpper hxUpper ⊢
    linarith
  have ha2 : ∀ k ∈ Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      highKPlatformEdge .affine k < 2 := by
    intro k hk
    have hkLower := hk.1
    norm_num [affineKBox, highKPlatformEdge] at hkLower ⊢
    linarith
  have hx0 : ∀ x ∈
      Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ), x ≠ 0 := by
    intro x hx
    exact (hcoordinate x hx).ne'
  have hcorr : ∀ k ∈
      Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      ∀ x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
        1 - ((Real.sqrt 2 - Real.sqrt (highKPlatformEdge .affine k)) /
          (Real.sqrt 2 + Real.sqrt (highKPlatformEdge .affine k))) *
            platformRho (highKPlatformEdge .affine k) x ≠ 0 := by
    intro k hk x hx
    have hk' : affineKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : affineXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    have hcontains := envelopeBoxes_contains .plus hk' hx'
    have hne :=
      HighKPlatformCrossingCertificates.evalReal_ne_zero_of_check
        (envelopeBoxes_ordered .plus affineK_ordered affineXp_ordered)
        (by simpa [affinePlusEnvelope] using! hcontains)
        affinePlusCorrection_check
    simpa [affinePlusCorrectionE, highKPlatformEdge, crossingEnvironment,
      HighKIntervalExpr.sub] using! hne
  have hdom : ∀ k ∈
      Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ),
      ∀ x ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ),
        DiffDomain (crossingEnvironment .plus k x 0 0 0)
          (crossingWE logTerms sqrtSteps .affine .plus) := by
    intro k hk x hx
    have hk' : affineKBox.Contains k := by
      simpa [RatInterval.Contains] using! hk
    have hx' : affineXpBox.Contains x := by
      simpa [RatInterval.Contains] using! hx
    apply HighKPlatformCrossingCertificates.diffDomain_of_check
      (envelopeBoxes_ordered .plus affineK_ordered affineXp_ordered)
      (by simpa [affinePlusEnvelope] using!
        envelopeBoxes_contains .plus hk' hx')
    exact affinePlusDiffDomain_check
  have hstitch : ∃! root :
      Icc (affineKBox.lo : ℝ) (affineKBox.hi : ℝ) → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) ∧
          F k (root k) = 0 := by
    apply existsUnique_continuous_zeroBranch_of_endpointSlope
      (F := F) (Fx := Fx) (Fk := Fk) .plus .increasing hkOrder hxOrder
    · exact continuousOn_platformExteriorW_edge ha0 hxa ha2 hx0 hcorr
    · intro k hk x hx
      simpa [F, Fx] using! hasDerivAt_platformExteriorW_x
        (hxa k hk x hx) (ha2 k hk) (hx0 x hx) (hcorr k hk x hx)
    · intro x hx k hk
      simpa [F, Fk] using! hasDerivAt_platformExteriorW_alongEdge
        logTerms sqrtSteps .affine .plus (hcoordinate x hx)
          (hdom k hk x hx)
    · intro k hk x hx
      obtain ⟨i, hi⟩ := exists_affinePlusOctantK hk
      obtain ⟨j, hj⟩ := exists_affinePlusRect8X hx
      have hcontains := envelopeBoxes_contains .plus hi hj
      have hpositive := evalPositive_sound
        (affinePlusRect8Envelope_ordered i j)
        (by simpa [affinePlusRect8Envelope] using! hcontains)
        (evalPositive_of_check (affinePlusRect8Wx_check i j))
      simpa [Fx, TransverseHasSide] using! hpositive
    · intro k hk x hx
      obtain ⟨i, hi⟩ := exists_affinePlusOctantK hk
      obtain ⟨j, hj⟩ := exists_affinePlusRect8X hx
      have hcontains := envelopeBoxes_contains .plus hi hj
      have hs := evalPositive_sound
        (affinePlusRect8Envelope_ordered i j)
        (by simpa [affinePlusRect8Envelope] using! hcontains)
        (evalPositive_of_check (affinePlusRect8Slope_check i j))
      have hdom' : DiffDomain ![k, 0, x, 0, 0]
          (crossingWE logTerms sqrtSteps .affine .plus) := by
        simpa [crossingEnvironment] using! hdom k hk x hx
      simp only [crossingEnvironment] at hs
      rw [crossingSlopeE_eval_plus logTerms sqrtSteps .affine
        (hcoordinate x hx) hdom'] at hs
      have hd := hasDerivAt_platformExteriorW_alongEdge
        logTerms sqrtSteps .affine .plus (hcoordinate x hx)
          (hdom k hk x hx)
      rw [hd.deriv] at hs
      simpa [Fk, Fx, SlopeHasOrientation] using! hs
    · simpa [F] using! affinePlusWeakBracketAtLo
    · simpa [F] using! affinePlusWeakBracketAtHi
  simpa [F] using! hstitch
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem nonempty_affineCrossingPair :
    Nonempty (ContinuousPlatformCrossingPair .affine
      (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)
      (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ)
      (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ)) :=
  exists_crossingPair_of_uniqueBranches
    existsUnique_affineMinusBranch existsUnique_affinePlusBranch
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def affineCrossingPair :
    ContinuousPlatformCrossingPair .affine
      (affineKBox.lo : ℝ) (affineKBox.hi : ℝ)
      (affineXmBox.lo : ℝ) (affineXmBox.hi : ℝ)
      (affineXpBox.lo : ℝ) (affineXpBox.hi : ℝ) :=
  Classical.choice nonempty_affineCrossingPair
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem nonempty_constantCrossingPair :
    Nonempty (ContinuousPlatformCrossingPair .constant
      (constantKBox.lo : ℝ) (constantKBox.hi : ℝ)
      (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ)
      (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ)) :=
  exists_crossingPair_of_uniqueBranches
    existsUnique_constantMinusBranch existsUnique_constantPlusBranch
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def constantCrossingPair :
    ContinuousPlatformCrossingPair .constant
      (constantKBox.lo : ℝ) (constantKBox.hi : ℝ)
      (constantXmBox.lo : ℝ) (constantXmBox.hi : ℝ)
      (constantXpBox.lo : ℝ) (constantXpBox.hi : ℝ) :=
  Classical.choice nonempty_constantCrossingPair
end Erdos1038.HighKPlatformGlobalCrossingCertificates
end
