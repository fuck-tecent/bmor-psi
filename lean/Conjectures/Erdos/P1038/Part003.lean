import Conjectures.Erdos.P1038.Part003L

section
namespace Erdos1038
noncomputable section
open RatInterval
inductive HighKIntervalExpr (n : Nat) where
  | rat (r : Rat)
  | var (i : Fin n)
  | add (a b : HighKIntervalExpr n)
  | neg (a : HighKIntervalExpr n)
  | mul (a b : HighKIntervalExpr n)
  | inv (a : HighKIntervalExpr n)
  | log (terms : Nat) (a : HighKIntervalExpr n)
  | sqrt (steps : Nat) (a : HighKIntervalExpr n)
  | sin (doubles : Nat) (a : HighKIntervalExpr n)
  | cos (doubles : Nat) (a : HighKIntervalExpr n)
deriving DecidableEq, Repr
namespace HighKIntervalExpr
def sub {n : Nat} (a b : HighKIntervalExpr n) : HighKIntervalExpr n :=
  .add a (.neg b)
def div {n : Nat} (a b : HighKIntervalExpr n) : HighKIntervalExpr n :=
  .mul a (.inv b)
def sq {n : Nat} (a : HighKIntervalExpr n) : HighKIntervalExpr n :=
  .mul a a
def cube {n : Nat} (a : HighKIntervalExpr n) : HighKIntervalExpr n :=
  .mul (.mul a a) a
@[simp]
def evalReal {n : Nat} (x : Fin n → ℝ) : HighKIntervalExpr n → ℝ
  | .rat r => (r : ℝ)
  | .var i => x i
  | .add a b => evalReal x a + evalReal x b
  | .neg a => -evalReal x a
  | .mul a b => evalReal x a * evalReal x b
  | .inv a => (evalReal x a)⁻¹
  | .log _ a => Real.log (evalReal x a)
  | .sqrt _ a => Real.sqrt (evalReal x a)
  | .sin _ a => Real.sin (evalReal x a)
  | .cos _ a => Real.cos (evalReal x a)
def evalSin? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  Erdos1038.IntTrig128.evalSinInt? doubles I
def evalCos? (doubles : Nat) (I : RatInterval) : Option RatInterval :=
  Erdos1038.IntTrig128.evalCosInt? doubles I
def evalInterval {n : Nat} (X : Fin n → RatInterval) :
    HighKIntervalExpr n → Option RatInterval
  | .rat r => some (point r)
  | .var i => some (X i)
  | .add a b => do
      let A ← evalInterval X a
      let B ← evalInterval X b
      pure (A.add B)
  | .neg a => do
      let A ← evalInterval X a
      pure A.neg
  | .mul a b => do
      let A ← evalInterval X a
      let B ← evalInterval X b
      pure (A.mul B)
  | .inv a => do
      let A ← evalInterval X a
      A.inv?
  | .log terms a => do
      let A ← evalInterval X a
      A.logDyadic? terms
  | .sqrt steps a => do
      let A ← evalInterval X a
      A.fastSqrt? steps
  | .sin doubles a => do
      let A ← evalInterval X a
      evalSin? doubles A
  | .cos doubles a => do
      let A ← evalInterval X a
      evalCos? doubles A
theorem evalSin_sound {doubles : Nat} {I J : RatInterval} {x : ℝ}
    (hI : I.Ordered) (hx : I.Contains x)
    (heval : evalSin? doubles I = some J) :
    J.Ordered ∧ J.Contains (Real.sin x) := by
  change Erdos1038.IntTrig128.evalSinInt? doubles I = some J at heval
  exact ⟨Erdos1038.IntTrig128.evalSinInt_ordered hI heval,
    Erdos1038.IntTrig128.evalSinInt_contains hx heval⟩
theorem evalCos_sound {doubles : Nat} {I J : RatInterval} {x : ℝ}
    (hI : I.Ordered) (hx : I.Contains x)
    (heval : evalCos? doubles I = some J) :
    J.Ordered ∧ J.Contains (Real.cos x) := by
  change Erdos1038.IntTrig128.evalCosInt? doubles I = some J at heval
  exact ⟨Erdos1038.IntTrig128.evalCosInt_ordered hI heval,
    Erdos1038.IntTrig128.evalCosInt_contains hx heval⟩
theorem evalInterval_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i)) :
    ∀ (e : HighKIntervalExpr n) (I : RatInterval),
      evalInterval X e = some I →
        I.Ordered ∧ I.Contains (evalReal x e) := by
  intro e
  induction e with
  | rat r =>
      intro I hI
      simp only [evalInterval, Option.some.injEq] at hI
      subst I
      exact ⟨point_ordered r, point_contains r⟩
  | var i =>
      intro I hI
      simp only [evalInterval, Option.some.injEq] at hI
      subst I
      exact ⟨hordered i, hcontains i⟩
  | add a b iha ihb =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at hI
          | some B =>
              have hEq : A.add B = I := by
                simpa [evalInterval, ha, hb] using! hI
              symm at hEq
              subst I
              exact ⟨add_ordered (iha A ha).1 (ihb B hb).1,
                show _ from add_contains (iha A ha).2 (ihb B hb).2⟩
  | neg a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hEq : A.neg = I := by simpa [evalInterval, ha] using! hI
          symm at hEq
          subst I
          exact ⟨neg_ordered (ih A ha).1, neg_contains (ih A ha).2⟩
  | mul a b iha ihb =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          cases hb : evalInterval X b with
          | none => simp [evalInterval, ha, hb] at hI
          | some B =>
              have hEq : A.mul B = I := by
                simpa [evalInterval, ha, hb] using! hI
              symm at hEq
              subst I
              exact ⟨mul_ordered (iha A ha).1 (ihb B hb).1,
                mul_contains (iha A ha).2 (ihb B hb).2⟩
  | inv a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : A.inv? = some I := by
            simpa [evalInterval, ha] using! hI
          exact ⟨inv_ordered hA.1 hI', inv_contains hA.2 hI'⟩
  | log terms a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : A.logDyadic? terms = some I := by
            simpa [evalInterval, ha] using! hI
          exact ⟨logDyadic_ordered hA.1 hI', logDyadic_contains hA.2 hI'⟩
  | sqrt steps a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : A.fastSqrt? steps = some I := by
            simpa [evalInterval, ha] using! hI
          exact ⟨fastSqrt_ordered hA.1 hI', fastSqrt_contains hA.2 hI'⟩
  | sin doubles a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : evalSin? doubles A = some I := by
            simpa [evalInterval, ha] using! hI
          exact evalSin_sound hA.1 hA.2 hI'
  | cos doubles a ih =>
      intro I hI
      cases ha : evalInterval X a with
      | none => simp [evalInterval, ha] at hI
      | some A =>
          have hA := ih A ha
          have hI' : evalCos? doubles A = some I := by
            simpa [evalInterval, ha] using! hI
          exact evalCos_sound hA.1 hA.2 hI'
def EvalPositive {n : Nat} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Prop :=
  ∃ I, evalInterval X e = some I ∧ 0 < I.lo
def EvalNegative {n : Nat} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Prop :=
  ∃ I, evalInterval X e = some I ∧ I.hi < 0
theorem evalPositive_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : HighKIntervalExpr n}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hpositive : EvalPositive X e) : 0 < evalReal x e := by
  obtain ⟨I, hI, hpos⟩ := hpositive
  have hsound := (evalInterval_sound hordered hcontains e I hI).2.1
  have hcast : 0 < (I.lo : ℝ) := by exact_mod_cast hpos
  exact hcast.trans_le hsound
theorem evalNegative_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : HighKIntervalExpr n}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hnegative : EvalNegative X e) : evalReal x e < 0 := by
  obtain ⟨I, hI, hneg⟩ := hnegative
  have hsound := (evalInterval_sound hordered hcontains e I hI).2.2
  have hcast : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
  exact hsound.trans_lt hcast
end HighKIntervalExpr
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open HighKIntervalExpr
inductive HighKPlatformEdge where
  | affine
  | constant
deriving DecidableEq, Repr
def highKPlatformEdge : HighKPlatformEdge → ℝ → ℝ
  | .affine, k => 1153 / 500 - k / 4
  | .constant, _ => 9 / 5
def platformExteriorW (k a x : ℝ) : ℝ :=
  let rho0 := (Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)
  let Kx := Real.sqrt ((a - x) * (2 - x))
  let rhox := platformRadius a / (platformCenter a - x + Kx)
  k * Real.log |x| +
    Real.log ((platformCenter a - x + Kx) / 2) -
      2 * k * Real.log (1 - rho0 * rhox)
def platformExteriorWx (k a x : ℝ) : ℝ :=
  let rho0 := (Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)
  let Kx := Real.sqrt ((a - x) * (2 - x))
  let rhox := platformRadius a / (platformCenter a - x + Kx)
  k / x - 1 / Kx +
    2 * k * rho0 * rhox / (Kx * (1 - rho0 * rhox))
theorem platformExteriorW_eq (k a x : ℝ) :
    platformExteriorW k a x =
      k * Real.log |x| +
        Real.log ((platformCenter a - x + platformCrossingScale a x) / 2) -
      2 * k * Real.log (1 -
        ((Real.sqrt 2 - Real.sqrt a) / (Real.sqrt 2 + Real.sqrt a)) *
          platformRho a x) := by
  rfl
theorem platformExteriorWx_eq (k a x : ℝ) :
    platformExteriorWx k a x =
      k / x - 1 / platformCrossingScale a x +
        2 * k *
          ((Real.sqrt 2 - Real.sqrt a) / (Real.sqrt 2 + Real.sqrt a)) *
          platformRho a x /
        (platformCrossingScale a x *
          (1 - ((Real.sqrt 2 - Real.sqrt a) /
            (Real.sqrt 2 + Real.sqrt a)) * platformRho a x)) := by
  rfl
def platformEffectiveConstant
    (ell k a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  platformPotentialConstant k a +
    (ell - (xPlus - xMinus)) /
      platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus
def platformAdjointMassRho
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) : ℝ :=
  2 * sigmaMinus * platformRho a xMinus /
      (1 - platformRho a xMinus) +
    2 * sigmaPlus * platformRho a xPlus /
      (1 - platformRho a xPlus)
theorem platformAdjointMass_eq_rho
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus =
      platformAdjointMassRho
        a xMinus xPlus sigmaMinus sigmaPlus := by
  have hrm := platformRho_mem_Ioo hxMinus ha2
  have hrp := platformRho_mem_Ioo hxPlus ha2
  rw [platformAdjointMass, adjointNormalization_eq_poisson_zero
    hxMinus hxPlus ha2,
    platformPoissonKernel_zero hrm.2.ne,
    platformPoissonKernel_zero hrp.2.ne]
  unfold platformAdjointMassRho
  field_simp [sub_ne_zero.mpr hrm.2.ne', sub_ne_zero.mpr hrp.2.ne']
  ring
namespace HighKPlatformFormula
abbrev E := HighKIntervalExpr 5
@[simp] def er (r : Rat) : E := .rat r
@[simp] def e0 : E := er 0
@[simp] def e1 : E := er 1
@[simp] def e2 : E := er 2
@[simp] def e4 : E := er 4
@[simp] def kE : E := .var 0
@[simp] def xmE : E := .var 1
@[simp] def xpE : E := .var 2
@[simp] def LE : E := .var 3
@[simp] def piE : E := .var 4
@[simp] theorem evalReal_sub (v : Fin 5 → ℝ) (p q : E) :
    evalReal v (.sub p q) = evalReal v p - evalReal v q := by
  simp [HighKIntervalExpr.sub, sub_eq_add_neg]
@[simp] theorem evalReal_div (v : Fin 5 → ℝ) (p q : E) :
    evalReal v (.div p q) = evalReal v p / evalReal v q := by
  simp [HighKIntervalExpr.div, evalReal, div_eq_mul_inv]
@[simp] theorem evalReal_sq (v : Fin 5 → ℝ) (p : E) :
    evalReal v (.sq p) = (evalReal v p) ^ 2 := by
  simp [HighKIntervalExpr.sq, evalReal, pow_two]
def aE : HighKPlatformEdge → E
  | .affine => .sub (er (1153 / 500)) (.div kE (er 4))
  | .constant => er (9 / 5)
def centerE (edge : HighKPlatformEdge) : E :=
  .div (.add (aE edge) e2) e2
def radiusE (edge : HighKPlatformEdge) : E :=
  .div (.sub e2 (aE edge)) e2
def capacityE (edge : HighKPlatformEdge) : E :=
  .div (.sub e2 (aE edge)) e4
def sqrtTwoE (sqrtSteps : Nat) : E := .sqrt sqrtSteps e2
def sqrtAE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .sqrt sqrtSteps (aE edge)
def rhoZeroE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .div (.sub (sqrtTwoE sqrtSteps) (sqrtAE sqrtSteps edge))
    (.add (sqrtTwoE sqrtSteps) (sqrtAE sqrtSteps edge))
def crossingScaleE (sqrtSteps : Nat) (edge : HighKPlatformEdge)
    (x : E) : E :=
  .sqrt sqrtSteps (.mul (.sub (aE edge) x) (.sub e2 x))
def rhoE (sqrtSteps : Nat) (edge : HighKPlatformEdge) (x : E) : E :=
  .div (radiusE edge)
    (.add (.sub (centerE edge) x) (crossingScaleE sqrtSteps edge x))
def absLogArgumentE (minus : Bool) (x : E) : E :=
  if minus then .neg x else x
def exteriorWE (logTerms sqrtSteps : Nat) (edge : HighKPlatformEdge)
    (minus : Bool) (x : E) : E :=
  .sub
    (.add (.mul kE (.log logTerms (absLogArgumentE minus x)))
      (.log logTerms (.div
        (.add (.sub (centerE edge) x) (crossingScaleE sqrtSteps edge x)) e2)))
    (.mul (.mul e2 kE) (.log logTerms
      (.sub e1 (.mul (rhoZeroE sqrtSteps edge)
        (rhoE sqrtSteps edge x)))))
def exteriorWxE (sqrtSteps : Nat) (edge : HighKPlatformEdge)
    (x : E) : E :=
  .add (.sub (.div kE x) (.inv (crossingScaleE sqrtSteps edge x)))
    (.div
      (.mul (.mul (.mul e2 kE) (rhoZeroE sqrtSteps edge))
        (rhoE sqrtSteps edge x))
      (.mul (crossingScaleE sqrtSteps edge x)
        (.sub e1 (.mul (rhoZeroE sqrtSteps edge)
          (rhoE sqrtSteps edge x)))))
def sigmaMinusE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .neg (.inv (exteriorWxE sqrtSteps edge xmE))
def sigmaPlusE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .inv (exteriorWxE sqrtSteps edge xpE)
def apiE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .sub (.add kE e1)
    (.div (.mul kE (.sqrt sqrtSteps (.mul e2 (aE edge)))) e2)
def bpiTermE (sqrtSteps : Nat) (edge : HighKPlatformEdge)
    (sigma x : E) : E :=
  let rho := rhoE sqrtSteps edge x
  .div (.mul (.mul e4 sigma) rho) (.sub e1 (.sq rho))
def bpiE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .add (bpiTermE sqrtSteps edge (sigmaMinusE sqrtSteps edge) xmE)
    (bpiTermE sqrtSteps edge (sigmaPlusE sqrtSteps edge) xpE)
def adjointMassTermE (sqrtSteps : Nat) (edge : HighKPlatformEdge)
    (sigma x : E) : E :=
  let rho := rhoE sqrtSteps edge x
  .div (.mul (.mul e2 sigma) rho) (.sub e1 rho)
def adjointMassE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .add (adjointMassTermE sqrtSteps edge
      (sigmaMinusE sqrtSteps edge) xmE)
    (adjointMassTermE sqrtSteps edge
      (sigmaPlusE sqrtSteps edge) xpE)
def d0E (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .div (.add (.add (aE edge) e2)
    (.mul e2 (.sqrt sqrtSteps (.mul e2 (aE edge))))) e4
def potentialConstantE (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) : E :=
  .add (.log logTerms (capacityE edge))
    (.mul kE (.log logTerms (d0E sqrtSteps edge)))
def mainWidthE : E := .sub xpE xmE
def ceffE (logTerms sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .add (potentialConstantE logTerms sqrtSteps edge)
    (.div (.sub LE mainWidthE) (adjointMassE sqrtSteps edge))
def qmaxE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .div piE (apiE sqrtSteps edge)
def rmaxE (sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .div (.mul piE (adjointMassE sqrtSteps edge)) (bpiE sqrtSteps edge)
def penaltyE (logTerms sqrtSteps : Nat) (edge : HighKPlatformEdge) : E :=
  .neg (.div (.mul piE (ceffE logTerms sqrtSteps edge))
    (apiE sqrtSteps edge))
def sincE (trigDoubles : Nat) (q : E) : E :=
  .div (.sin trigDoubles q) q
def sincNumeratorE (trigDoubles : Nat) (q : E) : E :=
  .sub (.sin trigDoubles q) (.mul q (.cos trigDoubles q))
def affineDerivativeE (logTerms sqrtSteps trigDoubles : Nat)
    (edge : HighKPlatformEdge) (q : E) : E :=
  .add (.neg (.div (penaltyE logTerms sqrtSteps edge) (.sq q)))
    (.mul
      (.mul e2 (.sub (sincE trigDoubles q)
        (sincE trigDoubles (rmaxE sqrtSteps edge))))
      (.neg (.div (sincNumeratorE trigDoubles q) (.sq q))))
@[simp] theorem aE_eval (edge : HighKPlatformEdge) (v : Fin 5 → ℝ) :
    evalReal v (aE edge) = highKPlatformEdge edge (v 0) := by
  cases edge <;>
    simp [aE, highKPlatformEdge, div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem centerE_eval (edge : HighKPlatformEdge)
    (v : Fin 5 → ℝ) :
    evalReal v (centerE edge) =
      platformCenter (highKPlatformEdge edge (v 0)) := by
  simp [centerE, platformCenter]
@[simp] theorem radiusE_eval (edge : HighKPlatformEdge)
    (v : Fin 5 → ℝ) :
    evalReal v (radiusE edge) =
      platformRadius (highKPlatformEdge edge (v 0)) := by
  simp [radiusE, platformRadius]
@[simp] theorem capacityE_eval (edge : HighKPlatformEdge)
    (v : Fin 5 → ℝ) :
    evalReal v (capacityE edge) =
      platformCapacity (highKPlatformEdge edge (v 0)) := by
  simp [capacityE, platformCapacity]
@[simp] theorem crossingScaleE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (x : E) (v : Fin 5 → ℝ) :
    evalReal v (crossingScaleE sqrtSteps edge x) =
      platformCrossingScale (highKPlatformEdge edge (v 0))
        (evalReal v x) := by
  simp [crossingScaleE, platformCrossingScale]
@[simp] theorem rhoE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (x : E) (v : Fin 5 → ℝ) :
    evalReal v (rhoE sqrtSteps edge x) =
      platformRho (highKPlatformEdge edge (v 0)) (evalReal v x) := by
  simp [rhoE, platformRho]
@[simp] theorem rhoZeroE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (v : Fin 5 → ℝ) :
    evalReal v (rhoZeroE sqrtSteps edge) =
      (Real.sqrt 2 - Real.sqrt (highKPlatformEdge edge (v 0))) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge (v 0))) := by
  simp [rhoZeroE, sqrtTwoE, sqrtAE]
theorem exteriorWE_eval_minus (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell pi : ℝ} (hxm : xm < 0) :
    evalReal ![k, xm, xp, ell, pi]
        (exteriorWE logTerms sqrtSteps edge true xmE) =
      platformExteriorW k (highKPlatformEdge edge k) xm := by
  rw [platformExteriorW_eq]
  simp [exteriorWE, absLogArgumentE, abs_of_neg hxm]
theorem exteriorWE_eval_plus (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell pi : ℝ} (hxp : 0 < xp) :
    evalReal ![k, xm, xp, ell, pi]
        (exteriorWE logTerms sqrtSteps edge false xpE) =
      platformExteriorW k (highKPlatformEdge edge k) xp := by
  rw [platformExteriorW_eq]
  simp [exteriorWE, absLogArgumentE, abs_of_pos hxp]
@[simp] theorem exteriorWxE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (x : E) (v : Fin 5 → ℝ) :
    evalReal v (exteriorWxE sqrtSteps edge x) =
      platformExteriorWx (v 0) (highKPlatformEdge edge (v 0))
        (evalReal v x) := by
  rw [platformExteriorWx_eq]
  simp [exteriorWxE]
@[simp] theorem sigmaMinusE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi] (sigmaMinusE sqrtSteps edge) =
      -1 / platformExteriorWx k (highKPlatformEdge edge k) xm := by
  simp [sigmaMinusE, div_eq_mul_inv]
@[simp] theorem sigmaPlusE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi] (sigmaPlusE sqrtSteps edge) =
      1 / platformExteriorWx k (highKPlatformEdge edge k) xp := by
  simp [sigmaPlusE, div_eq_mul_inv]
@[simp] theorem apiE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi] (apiE sqrtSteps edge) =
      platformAPi k (highKPlatformEdge edge k) := by
  simp [apiE, platformAPi, platformAngularDensity,
    platformDensityCoefficient, platformAngularDistance_pi,
    evalReal, aE_eval, sub, div]
  ring
@[simp] theorem bpiE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell pi : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2) :
    evalReal ![k, xm, xp, ell, pi] (bpiE sqrtSteps edge) =
      platformBPi (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp) := by
  rw [platformBPi_eq_rho hxm hxp ha2]
  simp [bpiE, bpiTermE, div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem adjointMassE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell pi : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2) :
    evalReal ![k, xm, xp, ell, pi] (adjointMassE sqrtSteps edge) =
      platformAdjointMass (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp) := by
  rw [platformAdjointMass_eq_rho hxm hxp ha2]
  simp [adjointMassE, adjointMassTermE, platformAdjointMassRho,
    div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem d0E_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi] (d0E sqrtSteps edge) =
      platformD0 (highKPlatformEdge edge k) := by
  simp [d0E, platformD0, div_eq_mul_inv]
@[simp] theorem potentialConstantE_eval (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi]
        (potentialConstantE logTerms sqrtSteps edge) =
      platformPotentialConstant k (highKPlatformEdge edge k) := by
  simp [potentialConstantE, platformPotentialConstant, evalReal,
    capacityE_eval, d0E_eval]
@[simp] theorem mainWidthE_eval (k xm xp ell pi : ℝ) :
    evalReal ![k, xm, xp, ell, pi] mainWidthE = xp - xm := by
  simp [mainWidthE, sub_eq_add_neg]
@[simp] theorem ceffE_eval (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell pi : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2) :
    evalReal ![k, xm, xp, ell, pi] (ceffE logTerms sqrtSteps edge) =
      platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp) := by
  simp [ceffE, platformEffectiveConstant,
    adjointMassE_eval sqrtSteps edge hxm hxp ha2,
    div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem qmaxE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) (k xm xp ell : ℝ) :
    evalReal ![k, xm, xp, ell, Real.pi] (qmaxE sqrtSteps edge) =
      platformReferenceCircleRadiusCap k (highKPlatformEdge edge k) := by
  simp [qmaxE, platformReferenceCircleRadiusCap, div_eq_mul_inv]
@[simp] theorem rmaxE_eval (sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2) :
    evalReal ![k, xm, xp, ell, Real.pi] (rmaxE sqrtSteps edge) =
      platformAdjointCircleRadiusCap (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp) := by
  simp [rmaxE, platformAdjointCircleRadiusCap,
    adjointMassE_eval sqrtSteps edge hxm hxp ha2,
    bpiE_eval sqrtSteps edge hxm hxp ha2, div_eq_mul_inv]
@[simp] theorem penaltyE_eval (logTerms sqrtSteps : Nat)
    (edge : HighKPlatformEdge) {k xm xp ell : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2) :
    evalReal ![k, xm, xp, ell, Real.pi]
        (penaltyE logTerms sqrtSteps edge) =
      circleEffectivePenalty
        (platformAPi k (highKPlatformEdge edge k))
        (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
          (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
          (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  change -(Real.pi *
      evalReal ![k, xm, xp, ell, Real.pi]
        (ceffE logTerms sqrtSteps edge) /
      evalReal ![k, xm, xp, ell, Real.pi] (apiE sqrtSteps edge)) = _
  rw [ceffE_eval logTerms sqrtSteps edge hxm hxp ha2, apiE_eval]
  unfold circleEffectivePenalty
  ring
@[simp] theorem sincE_eval (trigDoubles : Nat) (q : E)
    (v : Fin 5 → ℝ) (hq : evalReal v q ≠ 0) :
    evalReal v (sincE trigDoubles q) = Real.sinc (evalReal v q) := by
  rw [Real.sinc_of_ne_zero hq]
  simp [sincE, div_eq_mul_inv]
@[simp] theorem sincNumeratorE_eval (trigDoubles : Nat) (q : E)
    (v : Fin 5 → ℝ) :
    evalReal v (sincNumeratorE trigDoubles q) =
      sincNumerator (evalReal v q) := by
  simp [sincNumeratorE, sincNumerator]
theorem affineDerivativeE_eval (logTerms sqrtSteps trigDoubles : Nat)
    (edge : HighKPlatformEdge) (q : E) {k xm xp ell : ℝ}
    (hxm : xm < highKPlatformEdge edge k)
    (hxp : xp < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2)
    (hq : evalReal ![k, xm, xp, ell, Real.pi] q ≠ 0)
    (hr : platformAdjointCircleRadiusCap
      (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp) ≠ 0) :
    evalReal ![k, xm, xp, ell, Real.pi]
        (affineDerivativeE logTerms sqrtSteps trigDoubles edge q) =
      affineCircleScalarDerivative
        (platformAPi k (highKPlatformEdge edge k))
        (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
          (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
          (1 / platformExteriorWx k (highKPlatformEdge edge k) xp))
        (platformAdjointCircleRadiusCap (highKPlatformEdge edge k) xm xp
          (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
          (1 / platformExteriorWx k (highKPlatformEdge edge k) xp))
        (evalReal ![k, xm, xp, ell, Real.pi] q) := by
  have hrEval : evalReal ![k, xm, xp, ell, Real.pi]
      (rmaxE sqrtSteps edge) ≠ 0 := by
    simpa [rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hr
  simp [affineDerivativeE, affineCircleScalarDerivative,
    sincE_eval _ _ _ hq, sincE_eval _ _ _ hrEval,
    penaltyE_eval logTerms sqrtSteps edge hxm hxp ha2,
    rmaxE_eval sqrtSteps edge hxm hxp ha2,
    div_eq_mul_inv, sub_eq_add_neg]
end HighKPlatformFormula
end
end Erdos1038
end
section
open Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
set_option maxHeartbeats 1000000 in
lemma one_div_cube_le_telescope {x : ℝ} (hx : 2 ≤ x) :
    1 / x ^ 3 ≤
      1 / (2 * (x - 1) ^ 2) - 1 / (2 * x ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hxm0 : 0 < x - 1 := by linarith
  field_simp [hx0.ne', hxm0.ne']
  nlinarith
set_option maxHeartbeats 1000000 in
theorem positiveFrequency_cube_tail_le {N : ℕ} (hN : 0 < N) :
    (∑' n : ℕ, 1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) ≤
      1 / (2 * (N : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun n ↦ 1 / (2 * (((N + n : ℕ) : ℝ) ^ 2))
  have hf : Summable f := by
    have hp : Summable (fun n : ℕ ↦
        1 / ((((N + n : ℕ) : ℝ) ^ 2))) := by
      have hbase : Summable (fun n : ℕ ↦
          1 / (((n : ℝ) ^ 2))) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa only [Nat.add_comm] using! (summable_nat_add_iff N).mpr hbase
    simpa only [f, one_div, mul_inv_rev] using! hp.mul_right (2 : ℝ)⁻¹
  have hfshift : Summable (fun n : ℕ ↦ f (n + 1)) := by
    simpa only [Nat.add_comm] using! (summable_nat_add_iff 1).mpr hf
  have htel :
      (∑' n : ℕ, (f n - f (n + 1))) = f 0 := by
    rw [hf.tsum_sub hfshift]
    have hsplit := hf.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    linarith
  have hg : Summable (fun n : ℕ ↦
      1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using!
      (summable_nat_add_iff N).mpr summable_one_div_positiveFrequency_cube
  calc
    (∑' n : ℕ, 1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) ≤
        ∑' n : ℕ, (f n - f (n + 1)) := by
      exact Summable.tsum_le_tsum
        (fun n ↦ by
          have hx : 2 ≤ (((N + n + 1 : ℕ) : ℝ)) := by
            have : 2 ≤ N + n + 1 := by omega
            exact_mod_cast this
          have h := one_div_cube_le_telescope hx
          dsimp only [f]
          convert! h using 1
          all_goals norm_num
          all_goals ring)
        hg (hf.sub hfshift)
    _ = f 0 := htel
    _ = 1 / (2 * (N : ℝ) ^ 2) := by simp [f]
set_option maxHeartbeats 1000000 in
lemma circleSincTerm_self_eq {Q : ℝ} (hQ : Q ≠ 0) (n : ℕ) :
    circleSincTerm Q Q n =
      Real.sin (((n + 1 : ℕ) : ℝ) * Q) ^ 2 /
        ((((n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2) := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [circleSincTerm, Real.sinc_of_ne_zero (mul_ne_zero hn hQ)]
  field_simp [hn, hQ]
set_option maxHeartbeats 1000000 in
lemma circleCorrection_eq_neg_tsum_sub_log {Q : ℝ}
    (hQ : 0 < Q) (hQpi : Q ≤ Real.pi) :
    circleCorrection Q =
      -(∑' n : ℕ, circleSincTerm Q Q n) - Real.log (Q / Real.pi) := by
  have hfourier := circleArcEnergy_self_eq_circleSelfEnergy hQ hQpi
  rw [circleSelfEnergy_eq_log_div_add_circleCorrection hQ] at hfourier
  unfold circleArcEnergy at hfourier
  linarith
set_option maxHeartbeats 1000000 in
lemma circleSincTerm_self_le_cube {Q : ℝ} (hQ : 0 < Q) (n : ℕ) :
    circleSincTerm Q Q n ≤
      1 / (((((n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2)) := by
  rw [circleSincTerm_self_eq hQ.ne']
  have hsin : Real.sin (((n + 1 : ℕ) : ℝ) * Q) ^ 2 ≤ 1 := by
    nlinarith [Real.neg_one_le_sin (((n + 1 : ℕ) : ℝ) * Q),
      Real.sin_le_one (((n + 1 : ℕ) : ℝ) * Q)]
  have hden : 0 < ((((n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2) := by
    positivity
  exact div_le_div_of_nonneg_right hsin hden.le
set_option maxHeartbeats 1000000 in
theorem circleSincTerm_tail_le {Q : ℝ} {N : ℕ}
    (hQ : 0 < Q) (hN : 0 < N) :
    (∑' n : ℕ, circleSincTerm Q Q (N + n)) ≤
      1 / (2 * (N : ℝ) ^ 2 * Q ^ 2) := by
  let major : ℕ → ℝ := fun n ↦
    1 / (((((N + n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2))
  have hmajor : Summable major := by
    have hbase : Summable (fun n : ℕ ↦
        1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) := by
      simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using!
        (summable_nat_add_iff N).mpr summable_one_div_positiveFrequency_cube
    simpa only [major, one_div, mul_inv_rev, mul_comm] using!
      hbase.mul_right (Q ^ 2)⁻¹
  have hseries : Summable (fun n : ℕ ↦ circleSincTerm Q Q (N + n)) := by
    simpa only [Nat.add_comm] using!
      (summable_nat_add_iff N).mpr (summable_circleSincTerm hQ hQ)
  calc
    (∑' n : ℕ, circleSincTerm Q Q (N + n)) ≤
        ∑' n : ℕ, major n := by
      exact Summable.tsum_le_tsum
        (fun n ↦ by
          simpa only [major, Nat.add_assoc] using!
            circleSincTerm_self_le_cube hQ (N + n))
        hseries hmajor
    _ = (1 / Q ^ 2) *
        (∑' n : ℕ, 1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) := by
      calc
        (∑' n : ℕ, major n) =
            ∑' n : ℕ, (1 / Q ^ 2) *
              (1 / ((((N + n + 1 : ℕ) : ℝ) ^ 3))) := by
          apply tsum_congr
          intro n
          dsimp only [major]
          ring
        _ = _ := tsum_mul_left
    _ ≤ (1 / Q ^ 2) * (1 / (2 * (N : ℝ) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (positiveFrequency_cube_tail_le hN) (by positivity)
    _ = 1 / (2 * (N : ℝ) ^ 2 * Q ^ 2) := by ring
set_option maxHeartbeats 1000000 in
theorem circleCorrection_finite_lower_bound {Q : ℝ} {N : ℕ}
    (hQ : 0 < Q) (hQpi : Q ≤ Real.pi) (hN : 0 < N) :
    -(∑ n ∈ Finset.range N,
        Real.sin (((n + 1 : ℕ) : ℝ) * Q) ^ 2 /
          ((((n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2)) -
        1 / (2 * (N : ℝ) ^ 2 * Q ^ 2) - Real.log (Q / Real.pi) ≤
      circleCorrection Q := by
  have hsum := (summable_circleSincTerm hQ hQ).sum_add_tsum_nat_add N
  have htail := circleSincTerm_tail_le hQ hN
  have hprefix :
      (∑ n ∈ Finset.range N,
          Real.sin (((n + 1 : ℕ) : ℝ) * Q) ^ 2 /
            ((((n + 1 : ℕ) : ℝ) ^ 3) * Q ^ 2)) =
        ∑ n ∈ Finset.range N, circleSincTerm Q Q n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact (circleSincTerm_self_eq hQ.ne' n).symm
  rw [circleCorrection_eq_neg_tsum_sub_log hQ hQpi, hprefix]
  have htail' :
      (∑' n : ℕ, circleSincTerm Q Q (n + N)) ≤
        1 / (2 * (N : ℝ) ^ 2 * Q ^ 2) := by
    simpa only [Nat.add_comm] using! htail
  linarith
namespace HighKIntervalExpr
set_option maxHeartbeats 1000000 in
def circleSelfTermE {m : ℕ} (trigDoubles : ℕ)
    (q : HighKIntervalExpr m) (n : ℕ) : HighKIntervalExpr m :=
  let frequency : Rat := (n + 1 : ℕ)
  .div
    (.sq (.sin trigDoubles (.mul (.rat frequency) q)))
    (.mul (.rat (frequency ^ 3)) (.sq q))
set_option maxHeartbeats 1000000 in
def circleSelfSumE {m : ℕ} (trigDoubles : ℕ)
    (q : HighKIntervalExpr m) : ℕ → HighKIntervalExpr m
  | 0 => .rat 0
  | N + 1 => .add (circleSelfSumE trigDoubles q N)
      (circleSelfTermE trigDoubles q N)
set_option maxHeartbeats 1000000 in
def circleCorrectionLowerE {m : ℕ}
    (logTerms trigDoubles N : ℕ)
    (q pi : HighKIntervalExpr m) : HighKIntervalExpr m :=
  .sub
    (.sub (.neg (circleSelfSumE trigDoubles q N))
      (.div (.rat 1)
        (.mul (.mul (.rat 2) (.sq (.rat (N : Rat)))) (.sq q))))
    (.log logTerms (.div q pi))
set_option maxHeartbeats 1000000 in
@[simp] theorem circleSelfTermE_eval {m : ℕ} (v : Fin m → ℝ)
    (trigDoubles : ℕ) (q : HighKIntervalExpr m) (n : ℕ) :
    evalReal v (circleSelfTermE trigDoubles q n) =
      Real.sin (((n + 1 : ℕ) : ℝ) * evalReal v q) ^ 2 /
        ((((n + 1 : ℕ) : ℝ) ^ 3) * (evalReal v q) ^ 2) := by
  simp [circleSelfTermE, HighKIntervalExpr.div,
    HighKIntervalExpr.sq, div_eq_mul_inv, pow_two]
set_option maxHeartbeats 1000000 in
@[simp] theorem circleSelfSumE_eval {m : ℕ} (v : Fin m → ℝ)
    (trigDoubles : ℕ) (q : HighKIntervalExpr m) (N : ℕ) :
    evalReal v (circleSelfSumE trigDoubles q N) =
      ∑ n ∈ Finset.range N,
        Real.sin (((n + 1 : ℕ) : ℝ) * evalReal v q) ^ 2 /
          ((((n + 1 : ℕ) : ℝ) ^ 3) * (evalReal v q) ^ 2) := by
  induction N with
  | zero => simp [circleSelfSumE]
  | succ N ih =>
      simp [circleSelfSumE, ih, Finset.sum_range_succ]
set_option maxHeartbeats 1000000 in
@[simp] theorem circleCorrectionLowerE_eval {m : ℕ}
    (v : Fin m → ℝ) (logTerms trigDoubles N : ℕ)
    (q pi : HighKIntervalExpr m) :
    evalReal v (circleCorrectionLowerE logTerms trigDoubles N q pi) =
      -(∑ n ∈ Finset.range N,
          Real.sin (((n + 1 : ℕ) : ℝ) * evalReal v q) ^ 2 /
            ((((n + 1 : ℕ) : ℝ) ^ 3) * (evalReal v q) ^ 2)) -
        1 / (2 * (N : ℝ) ^ 2 * (evalReal v q) ^ 2) -
          Real.log (evalReal v q / evalReal v pi) := by
  simp [circleCorrectionLowerE, HighKIntervalExpr.sub,
    HighKIntervalExpr.div, HighKIntervalExpr.sq,
    div_eq_mul_inv, sub_eq_add_neg]
  ring
set_option maxHeartbeats 1000000 in
theorem circleCorrectionLowerE_le {m : ℕ}
    {v : Fin m → ℝ} {logTerms trigDoubles N : ℕ}
    {q pi : HighKIntervalExpr m}
    (hq : 0 < evalReal v q)
    (hqpi : evalReal v q ≤ Real.pi)
    (hpi : evalReal v pi = Real.pi)
    (hN : 0 < N) :
    evalReal v (circleCorrectionLowerE
      logTerms trigDoubles N q pi) ≤ circleCorrection (evalReal v q) := by
  rw [circleCorrectionLowerE_eval, hpi]
  exact circleCorrection_finite_lower_bound hq hqpi hN
end HighKIntervalExpr
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open HighKIntervalExpr
def evalPositiveCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Bool :=
  match evalInterval X e with
  | some I => decide (0 < I.lo)
  | none => false
def evalNegativeCheck {n : ℕ} (X : Fin n → RatInterval)
    (e : HighKIntervalExpr n) : Bool :=
  match evalInterval X e with
  | some I => decide (I.hi < 0)
  | none => false
theorem evalPositive_of_check {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} (h : evalPositiveCheck X e = true) :
    EvalPositive X e := by
  cases heval : evalInterval X e with
  | none => simp [evalPositiveCheck, heval] at h
  | some I =>
      simp [evalPositiveCheck, heval] at h
      exact ⟨I, heval, h⟩
theorem evalNegative_of_check {n : ℕ} {X : Fin n → RatInterval}
    {e : HighKIntervalExpr n} (h : evalNegativeCheck X e = true) :
    EvalNegative X e := by
  cases heval : evalInterval X e with
  | none => simp [evalNegativeCheck, heval] at h
  | some I =>
      simp [evalNegativeCheck, heval] at h
      exact ⟨I, heval, h⟩
def prependFin {n : ℕ} {A : Type} (x : A) (f : Fin n → A) :
    Fin (n + 1) → A :=
  @Fin.cases n (fun _ ↦ A) x f
def renameExpr {n m : ℕ} (f : Fin n → Fin m) :
    HighKIntervalExpr n → HighKIntervalExpr m
  | .rat r => .rat r
  | .var i => .var (f i)
  | .add p q => .add (renameExpr f p) (renameExpr f q)
  | .neg p => .neg (renameExpr f p)
  | .mul p q => .mul (renameExpr f p) (renameExpr f q)
  | .inv p => .inv (renameExpr f p)
  | .log terms p => .log terms (renameExpr f p)
  | .sqrt steps p => .sqrt steps (renameExpr f p)
  | .sin doubles p => .sin doubles (renameExpr f p)
  | .cos doubles p => .cos doubles (renameExpr f p)
@[simp] theorem evalReal_renameExpr {n m : ℕ} (f : Fin n → Fin m)
    (v : Fin m → ℝ) (e : HighKIntervalExpr n) :
    evalReal v (renameExpr f e) = evalReal (fun i ↦ v (f i)) e := by
  induction e <;> simp [renameExpr, *]
namespace HighKPlatformFormula
abbrev E6 := HighKIntervalExpr 6
def liftE (e : E) : E6 := renameExpr Fin.succ e
def qCellE : E6 := .var 0
def sinc6E (trigDoubles : ℕ) (q : E6) : E6 :=
  .div (.sin trigDoubles q) q
def sincNumerator6E (trigDoubles : ℕ) (q : E6) : E6 :=
  .sub (.sin trigDoubles q) (.mul q (.cos trigDoubles q))
def affineDerivativeCellE (logTerms sqrtSteps trigDoubles : ℕ)
    (edge : HighKPlatformEdge) : E6 :=
  .add
    (.neg (.div (liftE (penaltyE logTerms sqrtSteps edge)) (.sq qCellE)))
    (.mul
      (.mul (.rat 2) (.sub (sinc6E trigDoubles qCellE)
        (sinc6E trigDoubles (liftE (rmaxE sqrtSteps edge)))))
      (.neg (.div (sincNumerator6E trigDoubles qCellE) (.sq qCellE))))
theorem affineDerivativeCellE_eval
    {v : Fin 5 → ℝ} {Q : ℝ}
    (logTerms sqrtSteps trigDoubles : ℕ) (edge : HighKPlatformEdge)
    (hpi : evalReal v piE = Real.pi)
    (hQ : Q ≠ 0) (hr : evalReal v (rmaxE sqrtSteps edge) ≠ 0) :
    evalReal (prependFin Q v)
        (affineDerivativeCellE logTerms sqrtSteps trigDoubles edge) =
      affineCircleScalarDerivative
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) Q := by
  have hpenalty : evalReal v (penaltyE logTerms sqrtSteps edge) =
      circleEffectivePenalty (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge)) := by
    change -(evalReal v piE * evalReal v (ceffE logTerms sqrtSteps edge) /
        evalReal v (apiE sqrtSteps edge)) = _
    rw [hpi]
    unfold circleEffectivePenalty
    ring
  rw [affineCircleScalarDerivative]
  simp [affineDerivativeCellE, liftE, qCellE, sinc6E,
    sincNumerator6E, HighKIntervalExpr.div, HighKIntervalExpr.sq,
    HighKIntervalExpr.sub, HighKIntervalExpr.evalReal, prependFin,
    Real.sinc_of_ne_zero hQ,
    Real.sinc_of_ne_zero hr, sincNumerator, hpenalty,
    div_eq_mul_inv, sub_eq_add_neg]
  ring
structure AffineDerivativeBoxCertificate
    (X : Fin 5 → RatInterval) (logTerms sqrtSteps trigDoubles : ℕ)
    (edge : HighKPlatformEdge) where
  domain : RatInterval
  cells : List RatInterval
  rBox : RatInterval
  qBox : RatInterval
  domain_ordered : domain.Ordered
  cells_ordered : ∀ I ∈ cells, I.Ordered
  covers : ∀ Q : ℝ, domain.Contains Q →
    ∃ I ∈ cells, I.Contains Q
  r_eval : evalInterval X (rmaxE sqrtSteps edge) = some rBox
  q_eval : evalInterval X (qmaxE sqrtSteps edge) = some qBox
  domain_lo_le : domain.lo ≤ rBox.lo
  q_hi_le : qBox.hi ≤ domain.hi
  checked : ∀ I ∈ cells,
    EvalNegative (prependFin I X)
      (affineDerivativeCellE logTerms sqrtSteps trigDoubles edge)
theorem affineDerivative_neg_of_boxCertificate
    {X : Fin 5 → RatInterval} {v : Fin 5 → ℝ}
    {logTerms sqrtSteps trigDoubles : ℕ} {edge : HighKPlatformEdge}
    (hcert : AffineDerivativeBoxCertificate X
      logTerms sqrtSteps trigDoubles edge)
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (v i))
    (hpi : evalReal v piE = Real.pi)
    (hrpos : 0 < evalReal v (rmaxE sqrtSteps edge)) :
    ∀ Q ∈ Ioo (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)),
      affineCircleScalarDerivative
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) Q < 0 := by
  have hrSound := evalInterval_sound hordered hcontains
    (rmaxE sqrtSteps edge) hcert.rBox hcert.r_eval
  have hqSound := evalInterval_sound hordered hcontains
    (qmaxE sqrtSteps edge) hcert.qBox hcert.q_eval
  intro Q hQ
  have hdomain : hcert.domain.Contains Q := by
    constructor
    · have hlo : (hcert.domain.lo : ℝ) ≤ (hcert.rBox.lo : ℝ) := by
        exact_mod_cast hcert.domain_lo_le
      exact hlo.trans (hrSound.2.1.trans hQ.1.le)
    · have hhi : (hcert.qBox.hi : ℝ) ≤ (hcert.domain.hi : ℝ) := by
        exact_mod_cast hcert.q_hi_le
      exact hQ.2.le.trans (hqSound.2.2.trans hhi)
  obtain ⟨I, hI, hIQ⟩ := hcert.covers Q hdomain
  have hextOrdered : ∀ i : Fin 6, ((prependFin I X) i).Ordered := by
    intro i
    refine Fin.cases (hcert.cells_ordered I hI) (fun j ↦ hordered j) i
  have hextContains : ∀ i : Fin 6,
      ((prependFin I X) i).Contains ((prependFin Q v) i) := by
    intro i
    refine Fin.cases hIQ (fun j ↦ hcontains j) i
  have hneg := evalNegative_sound hextOrdered hextContains
    (hcert.checked I hI)
  rw [affineDerivativeCellE_eval logTerms sqrtSteps trigDoubles edge
    hpi (hrpos.trans hQ.1).ne' hrpos.ne'] at hneg
  exact hneg
def prefactorE (logTerms sqrtSteps : ℕ)
    (edge : HighKPlatformEdge) : E :=
  .log logTerms (.div (.mul e2 (capacityE edge))
    (.mul (apiE sqrtSteps edge) (bpiE sqrtSteps edge)))
def rectangleBaseLowerE (logTerms sqrtSteps trigDoubles N : ℕ)
    (edge : HighKPlatformEdge) (qCap rCap : Rat) : E :=
  .add (.add (prefactorE logTerms sqrtSteps edge)
      (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE))
    (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE)
def constantEndpointLowerE (logTerms sqrtSteps trigDoubles N : ℕ)
    (edge : HighKPlatformEdge) (qCap rCap : Rat) : E :=
  .add (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap)
    (.div (penaltyE logTerms sqrtSteps edge) (qmaxE sqrtSteps edge))
def affineLeftLowerE (logTerms sqrtSteps trigDoubles N : ℕ)
    (edge : HighKPlatformEdge) (qCap rCap : Rat) : E :=
  .add (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap)
    (.div (penaltyE logTerms sqrtSteps edge) (rmaxE sqrtSteps edge))
def affineCornerLowerE (logTerms sqrtSteps trigDoubles N : ℕ)
    (edge : HighKPlatformEdge) (qCap rCap : Rat) : E :=
  .add
    (.add (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap)
      (.div (penaltyE logTerms sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (.sq (.sub (sincE trigDoubles (qmaxE sqrtSteps edge))
      (sincE trigDoubles (rmaxE sqrtSteps edge))))
theorem penaltyE_eval_of_pi {v : Fin 5 → ℝ}
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    (hpi : evalReal v piE = Real.pi) :
    evalReal v (penaltyE logTerms sqrtSteps edge) =
      circleEffectivePenalty (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge)) := by
  change -(evalReal v piE * evalReal v (ceffE logTerms sqrtSteps edge) /
      evalReal v (apiE sqrtSteps edge)) = _
  rw [hpi]
  unfold circleEffectivePenalty
  ring
theorem rectangleBaseLowerE_le
    {v : Fin 5 → ℝ} {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (hqPos : 0 < evalReal v (qmaxE sqrtSteps edge))
    (hrPos : 0 < evalReal v (rmaxE sqrtSteps edge))
    (hqCap : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ))
    (hrCap : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ)) :
    evalReal v (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N
      edge qCap rCap) ≤
      circleRectangleBase
        (evalReal v (capacityE edge))
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (bpiE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) := by
  have hqLower : evalReal v
      (circleCorrectionLowerE logTerms trigDoubles N (.rat qCap) piE) ≤
      circleCorrection (qCap : ℝ) := by
    simpa using! circleCorrectionLowerE_le
      (v := v) (logTerms := logTerms) (trigDoubles := trigDoubles)
      (N := N) (q := (.rat qCap : E)) (pi := piE)
      hqCapPos hqCapPi hpi hN
  have hrLower : evalReal v
      (circleCorrectionLowerE logTerms trigDoubles N (.rat rCap) piE) ≤
      circleCorrection (rCap : ℝ) := by
    simpa using! circleCorrectionLowerE_le
      (v := v) (logTerms := logTerms) (trigDoubles := trigDoubles)
      (N := N) (q := (.rat rCap : E)) (pi := piE)
      hrCapPos hrCapPi hpi hN
  have hqMono : circleCorrection (qCap : ℝ) ≤
      circleCorrection (evalReal v (qmaxE sqrtSteps edge)) :=
    circleCorrection_antitoneOn
      ⟨hqPos, hqCap.trans hqCapPi⟩ ⟨hqCapPos, hqCapPi⟩ hqCap
  have hrMono : circleCorrection (rCap : ℝ) ≤
      circleCorrection (evalReal v (rmaxE sqrtSteps edge)) :=
    circleCorrection_antitoneOn
      ⟨hrPos, hrCap.trans hrCapPi⟩ ⟨hrCapPos, hrCapPi⟩ hrCap
  change Real.log (2 * evalReal v (capacityE edge) /
        (evalReal v (apiE sqrtSteps edge) *
          evalReal v (bpiE sqrtSteps edge))) +
      evalReal v (circleCorrectionLowerE logTerms trigDoubles N
        (.rat qCap) piE) +
      evalReal v (circleCorrectionLowerE logTerms trigDoubles N
        (.rat rCap) piE) ≤ _
  unfold circleRectangleBase
  linarith
theorem constantEndpointLowerE_le
    {v : Fin 5 → ℝ} {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (hqPos : 0 < evalReal v (qmaxE sqrtSteps edge))
    (hrPos : 0 < evalReal v (rmaxE sqrtSteps edge))
    (hqCap : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ))
    (hrCap : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ)) :
    evalReal v (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
      edge qCap rCap) ≤
      circleRectangleBase
        (evalReal v (capacityE edge))
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (bpiE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) +
      circleEffectivePenalty (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge)) /
        evalReal v (qmaxE sqrtSteps edge) := by
  have hbase := rectangleBaseLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hqPos hrPos hqCap hrCap
  have hpenalty := penaltyE_eval_of_pi logTerms sqrtSteps edge hpi
  change evalReal v
      (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap) +
        evalReal v (penaltyE logTerms sqrtSteps edge) /
          evalReal v (qmaxE sqrtSteps edge) ≤ _
  rw [hpenalty]
  linarith
theorem affineLeftLowerE_le
    {v : Fin 5 → ℝ} {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (hqPos : 0 < evalReal v (qmaxE sqrtSteps edge))
    (hrPos : 0 < evalReal v (rmaxE sqrtSteps edge))
    (hqCap : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ))
    (hrCap : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ)) :
    evalReal v (affineLeftLowerE logTerms sqrtSteps trigDoubles N
      edge qCap rCap) ≤
      circleRectangleBase
        (evalReal v (capacityE edge))
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (bpiE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge)) +
      circleEffectivePenalty (evalReal v (apiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge)) /
        evalReal v (rmaxE sqrtSteps edge) := by
  have hbase := rectangleBaseLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hqPos hrPos hqCap hrCap
  have hpenalty := penaltyE_eval_of_pi logTerms sqrtSteps edge hpi
  change evalReal v
      (rectangleBaseLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap) +
        evalReal v (penaltyE logTerms sqrtSteps edge) /
          evalReal v (rmaxE sqrtSteps edge) ≤ _
  rw [hpenalty]
  linarith
theorem affineCornerLowerE_le
    {v : Fin 5 → ℝ} {logTerms sqrtSteps trigDoubles N : ℕ}
    {edge : HighKPlatformEdge} {qCap rCap : Rat}
    (hN : 0 < N)
    (hpi : evalReal v piE = Real.pi)
    (hqCapPos : 0 < (qCap : ℝ)) (hqCapPi : (qCap : ℝ) ≤ Real.pi)
    (hrCapPos : 0 < (rCap : ℝ)) (hrCapPi : (rCap : ℝ) ≤ Real.pi)
    (hqPos : 0 < evalReal v (qmaxE sqrtSteps edge))
    (hrPos : 0 < evalReal v (rmaxE sqrtSteps edge))
    (hqCap : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ))
    (hrCap : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ)) :
    evalReal v (affineCornerLowerE logTerms sqrtSteps trigDoubles N
      edge qCap rCap) ≤
      affineCircleScalar
        (evalReal v (capacityE edge))
        (evalReal v (apiE sqrtSteps edge))
        (evalReal v (bpiE sqrtSteps edge))
        (evalReal v (ceffE logTerms sqrtSteps edge))
        (evalReal v (rmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge))
        (evalReal v (qmaxE sqrtSteps edge)) := by
  have hbase := rectangleBaseLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hqPos hrPos hqCap hrCap
  have hqne := hqPos.ne'
  have hrne := hrPos.ne'
  have hsqQ := sincE_eval trigDoubles (qmaxE sqrtSteps edge) v hqne
  have hsqR := sincE_eval trigDoubles (rmaxE sqrtSteps edge) v hrne
  have hpenalty := penaltyE_eval_of_pi logTerms sqrtSteps edge hpi
  simp only [affineCornerLowerE, evalReal, evalReal_div,
    evalReal_sq, evalReal_sub]
  rw [hsqQ, hsqR, hpenalty]
  unfold affineCircleScalar
  linarith
theorem constantEdgeCertificate_of_interval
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
    (hendpoint : EvalPositive X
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
  have hendpoint' := evalPositive_sound hordered hcontains hendpoint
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
theorem affineEdgeCertificate_of_interval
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
    (hleft : EvalPositive X
      (affineLeftLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hcorner : EvalPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hderivative : AffineDerivativeBoxCertificate X
      logTerms sqrtSteps trigDoubles edge) :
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
  have hleft' := evalPositive_sound hordered hcontains hleft
  have hcorner' := evalPositive_sound hordered hcontains hcorner
  have hRQ : evalReal v (rmaxE sqrtSteps edge) <
      evalReal v (qmaxE sqrtSteps edge) := by
    simpa [HighKIntervalExpr.sub] using! hRltQ'
  have hQle : evalReal v (qmaxE sqrtSteps edge) ≤ (qCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hQcap'.le
  have hRle : evalReal v (rmaxE sqrtSteps edge) ≤ (rCap : ℝ) := by
    simpa [HighKIntervalExpr.sub] using! hRcap'.le
  have hleftLower := affineLeftLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hQmax' hRmax' hQle hRle
  have hcornerLower := affineCornerLowerE_le
    (logTerms := logTerms) (trigDoubles := trigDoubles) hN hpi
    hqCapPos hqCapPi hrCapPos hrCapPi hQmax' hRmax' hQle hRle
  refine ⟨haPi', hRmax', hRQ, hQle.trans hqCapPi, hCeff',
    hleft'.trans_le hleftLower, hcorner'.trans_le hcornerLower, ?_⟩
  exact affineDerivative_neg_of_boxCertificate hderivative
    hordered hcontains hpi hRmax'
theorem platformAffineCalibration_of_interval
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
    (hRltQ : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hleft : EvalPositive X
      (affineLeftLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hcorner : EvalPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hderivative : AffineDerivativeBoxCertificate X
      logTerms sqrtSteps trigDoubles edge) :
    PlatformAffineCalibration k (highKPlatformEdge edge k) xm xp
      (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
      (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)
      (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  have hcert := affineEdgeCertificate_of_interval hordered hcontains hN
    (by simp) hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax
      hRltQ hQcap hRcap hCeff hleft hcorner hderivative
  simpa only [PlatformAffineCalibration, capacityE_eval, apiE_eval,
    bpiE_eval sqrtSteps edge hxm hxp ha2,
    ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
    qmaxE_eval, rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hcert
theorem platformConstantEdgeCalibration_of_interval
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
    (hendpoint : EvalPositive X
      (constantEndpointLowerE logTerms sqrtSteps trigDoubles N
        edge qCap rCap)) :
    PlatformConstantEdgeCalibration k (highKPlatformEdge edge k) xm xp
      (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
      (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)
      (platformEffectiveConstant ell k (highKPlatformEdge edge k) xm xp
        (-1 / platformExteriorWx k (highKPlatformEdge edge k) xm)
        (1 / platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  have hcert := constantEdgeCertificate_of_interval hordered hcontains hN
    (by simp) hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax
      hQcap hRcap hCeff hendpoint
  simpa only [PlatformConstantEdgeCalibration, capacityE_eval, apiE_eval,
    bpiE_eval sqrtSteps edge hxm hxp ha2,
    ceffE_eval logTerms sqrtSteps edge hxm hxp ha2,
    qmaxE_eval, rmaxE_eval sqrtSteps edge hxm hxp ha2] using! hcert
inductive PlatformCrossingSide where
  | minus
  | plus
deriving DecidableEq, Repr
inductive PlatformSlopeOrientation where
  | decreasing
  | increasing
deriving DecidableEq, Repr
def crossingWE (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge) :
    PlatformCrossingSide → E
  | .minus => exteriorWE logTerms sqrtSteps edge true xmE
  | .plus => exteriorWE logTerms sqrtSteps edge false xpE
def crossingWxE (sqrtSteps : ℕ) (edge : HighKPlatformEdge) :
    PlatformCrossingSide → E
  | .minus => exteriorWxE sqrtSteps edge xmE
  | .plus => exteriorWxE sqrtSteps edge xpE
def diffExpr {n : ℕ} (i : Fin n) :
    HighKIntervalExpr n → HighKIntervalExpr n
  | .rat _ => .rat 0
  | .var j => if j = i then .rat 1 else .rat 0
  | .add p q => .add (diffExpr i p) (diffExpr i q)
  | .neg p => .neg (diffExpr i p)
  | .mul p q => .add (.mul (diffExpr i p) q) (.mul p (diffExpr i q))
  | .inv p => .neg (.div (diffExpr i p) (.sq p))
  | .log _ p => .div (diffExpr i p) p
  | .sqrt steps p => .div (diffExpr i p)
      (.mul (.rat 2) (.sqrt steps p))
  | .sin doubles p => .mul (.cos doubles p) (diffExpr i p)
  | .cos doubles p => .neg (.mul (.sin doubles p) (diffExpr i p))
def crossingSlopeE (logTerms sqrtSteps : ℕ)
    (edge : HighKPlatformEdge) (side : PlatformCrossingSide) : E :=
  .neg (.div (diffExpr 0 (crossingWE logTerms sqrtSteps edge side))
    (crossingWxE sqrtSteps edge side))
def crossingBracketSigns (side : PlatformCrossingSide)
    (left right : Fin 5 → RatInterval) (w : E) : Prop :=
  match side with
  | .minus => EvalPositive left w ∧ EvalNegative right w
  | .plus => EvalNegative left w ∧ EvalPositive right w
def crossingWxSign (side : PlatformCrossingSide)
    (X : Fin 5 → RatInterval) (wx : E) : Prop :=
  match side with
  | .minus => EvalNegative X wx
  | .plus => EvalPositive X wx
def slopeBoxSign (orientation : PlatformSlopeOrientation)
    (I : RatInterval) : Prop :=
  match orientation with
  | .decreasing => I.hi < 0
  | .increasing => 0 < I.lo
structure PlatformCrossingBranchCertificate
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    (side : PlatformCrossingSide) where
  atLoLeft : Fin 5 → RatInterval
  atLoRight : Fin 5 → RatInterval
  atHiLeft : Fin 5 → RatInterval
  atHiRight : Fin 5 → RatInterval
  envelope : Fin 5 → RatInterval
  orientation : PlatformSlopeOrientation
  slopeBox : RatInterval
  atLoLeft_ordered : ∀ i, (atLoLeft i).Ordered
  atLoRight_ordered : ∀ i, (atLoRight i).Ordered
  atHiLeft_ordered : ∀ i, (atHiLeft i).Ordered
  atHiRight_ordered : ∀ i, (atHiRight i).Ordered
  envelope_ordered : ∀ i, (envelope i).Ordered
  atLo_signs : crossingBracketSigns side atLoLeft atLoRight
    (crossingWE logTerms sqrtSteps edge side)
  atHi_signs : crossingBracketSigns side atHiLeft atHiRight
    (crossingWE logTerms sqrtSteps edge side)
  wx_sign : crossingWxSign side envelope
    (crossingWxE sqrtSteps edge side)
  slope_eval : evalInterval envelope
    (crossingSlopeE logTerms sqrtSteps edge side) = some slopeBox
  slope_ordered : slopeBox.Ordered
  slope_sign : slopeBoxSign orientation slopeBox
end HighKPlatformFormula
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open HighKIntervalExpr
namespace HighKPlatformFormula
def replaceCoordinate {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Fin n → ℝ :=
  fun j ↦ if j = i then t else v j
@[simp] theorem replaceCoordinate_same {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    replaceCoordinate v i t i = t := by
  simp [replaceCoordinate]
@[simp] theorem replaceCoordinate_self {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) :
    replaceCoordinate v i (v i) = v := by
  funext j
  by_cases h : j = i <;> simp [replaceCoordinate, h]
def DiffDomain {n : ℕ} (v : Fin n → ℝ) :
    HighKIntervalExpr n → Prop
  | .rat _ => True
  | .var _ => True
  | .add p q => DiffDomain v p ∧ DiffDomain v q
  | .neg p => DiffDomain v p
  | .mul p q => DiffDomain v p ∧ DiffDomain v q
  | .inv p => DiffDomain v p ∧ evalReal v p ≠ 0
  | .log _ p => DiffDomain v p ∧ evalReal v p ≠ 0
  | .sqrt _ p => DiffDomain v p ∧ evalReal v p ≠ 0
  | .sin _ p => DiffDomain v p
  | .cos _ p => DiffDomain v p
theorem hasDerivAt_evalReal_diffExpr {n : ℕ} (i : Fin n)
    (v : Fin n → ℝ) :
    ∀ e : HighKIntervalExpr n,
      DiffDomain v e →
        HasDerivAt
          (fun t ↦ evalReal (replaceCoordinate v i t) e)
          (evalReal v (diffExpr i e)) (v i) := by
  intro e
  induction e with
  | rat r =>
      intro _
      simpa [diffExpr] using! hasDerivAt_const (v i) (r : ℝ)
  | var j =>
      intro _
      by_cases hji : j = i
      · subst j
        simpa [diffExpr] using! hasDerivAt_id (v i)
      · simpa [replaceCoordinate, hji, diffExpr] using!
          hasDerivAt_const (v i) (v j)
  | add p q ihp ihq =>
      rintro ⟨hp, hq⟩
      simpa [diffExpr] using! (ihp hp).add (ihq hq)
  | neg p ih =>
      intro hp
      simpa [diffExpr] using! (ih hp).neg
  | mul p q ihp ihq =>
      rintro ⟨hp, hq⟩
      simpa [diffExpr] using! (ihp hp).mul (ihq hq)
  | inv p ih =>
      rintro ⟨hp, hp0⟩
      have hp0' : evalReal (replaceCoordinate v i (v i)) p ≠ 0 := by
        simpa using! hp0
      (convert! (ih hp).inv hp0' using 1;
        simp [diffExpr, HighKIntervalExpr.div, HighKIntervalExpr.sq,
          div_eq_mul_inv, pow_two])
  | log terms p ih =>
      rintro ⟨hp, hp0⟩
      have hp0' : evalReal (replaceCoordinate v i (v i)) p ≠ 0 := by
        simpa using! hp0
      simpa [diffExpr, HighKIntervalExpr.div, div_eq_mul_inv] using!
        (ih hp).log hp0'
  | sqrt steps p ih =>
      rintro ⟨hp, hp0⟩
      have hp0' : evalReal (replaceCoordinate v i (v i)) p ≠ 0 := by
        simpa using! hp0
      simpa [diffExpr, HighKIntervalExpr.div, div_eq_mul_inv] using!
        (ih hp).sqrt hp0'
  | sin doubles p ih =>
      intro hp
      simpa [diffExpr] using! (ih hp).sin
  | cos doubles p ih =>
      intro hp
      simpa [diffExpr] using! (ih hp).cos
@[simp] theorem replaceCoordinate_vec5_zero
    (k xm xp ell pi t : ℝ) :
    replaceCoordinate ![k, xm, xp, ell, pi] 0 t =
      ![t, xm, xp, ell, pi] := by
  funext j
  fin_cases j <;> simp [replaceCoordinate]
def crossingEnvironment (side : PlatformCrossingSide)
    (k x other ell pi : ℝ) : Fin 5 → ℝ :=
  match side with
  | .minus => ![k, x, other, ell, pi]
  | .plus => ![k, other, x, ell, pi]
def CrossingCoordinateHasSide (side : PlatformCrossingSide) (x : ℝ) : Prop :=
  match side with
  | .minus => x < 0
  | .plus => 0 < x
theorem crossingWE_eval
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    (side : PlatformCrossingSide) {k x other ell pi : ℝ}
    (hx : CrossingCoordinateHasSide side x) :
    evalReal (crossingEnvironment side k x other ell pi)
        (crossingWE logTerms sqrtSteps edge side) =
      platformExteriorW k (highKPlatformEdge edge k) x := by
  cases side with
  | minus =>
      exact exteriorWE_eval_minus logTerms sqrtSteps edge hx
  | plus =>
      exact exteriorWE_eval_plus logTerms sqrtSteps edge hx
@[simp] theorem crossingWxE_eval_side
    (sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    (side : PlatformCrossingSide) (k x other ell pi : ℝ) :
    evalReal (crossingEnvironment side k x other ell pi)
        (crossingWxE sqrtSteps edge side) =
      platformExteriorWx k (highKPlatformEdge edge k) x := by
  cases side <;> simp [crossingEnvironment, crossingWxE]
theorem hasDerivAt_platformExteriorW_alongEdge_minus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxm : xm < 0)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .minus)) :
    HasDerivAt
      (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xm)
      (evalReal ![k, xm, xp, ell, pi]
        (diffExpr 0 (crossingWE logTerms sqrtSteps edge .minus))) k := by
  have h := hasDerivAt_evalReal_diffExpr 0
    ![k, xm, xp, ell, pi]
    (crossingWE logTerms sqrtSteps edge .minus) hdom
  simp only [replaceCoordinate_vec5_zero] at h
  have heval :
      (fun t ↦ evalReal ![t, xm, xp, ell, pi]
        (crossingWE logTerms sqrtSteps edge .minus)) =
      (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xm) := by
    funext t
    exact exteriorWE_eval_minus logTerms sqrtSteps edge hxm
  rwa [heval] at h
theorem hasDerivAt_platformExteriorW_alongEdge_plus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxp : 0 < xp)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .plus)) :
    HasDerivAt
      (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xp)
      (evalReal ![k, xm, xp, ell, pi]
        (diffExpr 0 (crossingWE logTerms sqrtSteps edge .plus))) k := by
  have h := hasDerivAt_evalReal_diffExpr 0
    ![k, xm, xp, ell, pi]
    (crossingWE logTerms sqrtSteps edge .plus) hdom
  simp only [replaceCoordinate_vec5_zero] at h
  have heval :
      (fun t ↦ evalReal ![t, xm, xp, ell, pi]
        (crossingWE logTerms sqrtSteps edge .plus)) =
      (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xp) := by
    funext t
    exact exteriorWE_eval_plus logTerms sqrtSteps edge hxp
  rwa [heval] at h
theorem hasDerivAt_platformExteriorW_alongEdge
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    (side : PlatformCrossingSide) {k x other ell pi : ℝ}
    (hx : CrossingCoordinateHasSide side x)
    (hdom : DiffDomain (crossingEnvironment side k x other ell pi)
      (crossingWE logTerms sqrtSteps edge side)) :
    HasDerivAt
      (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) x)
      (evalReal (crossingEnvironment side k x other ell pi)
        (diffExpr 0 (crossingWE logTerms sqrtSteps edge side))) k := by
  cases side with
  | minus =>
      exact hasDerivAt_platformExteriorW_alongEdge_minus
        logTerms sqrtSteps edge hx hdom
  | plus =>
      exact hasDerivAt_platformExteriorW_alongEdge_plus
        logTerms sqrtSteps edge hx hdom
theorem deriv_platformExteriorW_alongEdge_minus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxm : xm < 0)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .minus)) :
    deriv (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xm) k =
      evalReal ![k, xm, xp, ell, pi]
        (diffExpr 0 (crossingWE logTerms sqrtSteps edge .minus)) :=
  (hasDerivAt_platformExteriorW_alongEdge_minus
    logTerms sqrtSteps edge hxm hdom).deriv
theorem deriv_platformExteriorW_alongEdge_plus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxp : 0 < xp)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .plus)) :
    deriv (fun t ↦ platformExteriorW t (highKPlatformEdge edge t) xp) k =
      evalReal ![k, xm, xp, ell, pi]
        (diffExpr 0 (crossingWE logTerms sqrtSteps edge .plus)) :=
  (hasDerivAt_platformExteriorW_alongEdge_plus
    logTerms sqrtSteps edge hxp hdom).deriv
theorem crossingSlopeE_eval_minus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxm : xm < 0)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .minus)) :
    evalReal ![k, xm, xp, ell, pi]
        (crossingSlopeE logTerms sqrtSteps edge .minus) =
      -(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xm) k /
        platformExteriorWx k (highKPlatformEdge edge k) xm) := by
  rw [crossingSlopeE]
  simp only [HighKIntervalExpr.div, HighKIntervalExpr.evalReal,
    crossingWxE]
  rw [exteriorWxE_eval]
  rw [deriv_platformExteriorW_alongEdge_minus
    logTerms sqrtSteps edge hxm hdom]
  simp [div_eq_mul_inv]
theorem crossingSlopeE_eval_plus
    (logTerms sqrtSteps : ℕ) (edge : HighKPlatformEdge)
    {k xm xp ell pi : ℝ} (hxp : 0 < xp)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .plus)) :
    evalReal ![k, xm, xp, ell, pi]
        (crossingSlopeE logTerms sqrtSteps edge .plus) =
      -(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xp) k /
        platformExteriorWx k (highKPlatformEdge edge k) xp) := by
  rw [crossingSlopeE]
  simp only [HighKIntervalExpr.div, HighKIntervalExpr.evalReal,
    crossingWxE]
  rw [exteriorWxE_eval]
  rw [deriv_platformExteriorW_alongEdge_plus
    logTerms sqrtSteps edge hxp hdom]
  simp [div_eq_mul_inv]
theorem PlatformCrossingBranchCertificate.wx_negative_minus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .minus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i)) :
    platformExteriorWx k (highKPlatformEdge edge k) xm < 0 := by
  have h := evalNegative_sound cert.envelope_ordered hcontains cert.wx_sign
  simpa [crossingWxE] using! h
theorem PlatformCrossingBranchCertificate.wx_positive_plus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .plus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i)) :
    0 < platformExteriorWx k (highKPlatformEdge edge k) xp := by
  have h := evalPositive_sound cert.envelope_ordered hcontains cert.wx_sign
  simpa [crossingWxE] using! h
theorem PlatformCrossingBranchCertificate.slope_contains_minus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .minus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i))
    (hxm : xm < 0)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .minus)) :
    cert.slopeBox.Contains
      (-(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xm) k /
        platformExteriorWx k (highKPlatformEdge edge k) xm)) := by
  have h := evalInterval_sound cert.envelope_ordered hcontains
    (crossingSlopeE logTerms sqrtSteps edge .minus) cert.slopeBox
    cert.slope_eval
  rw [crossingSlopeE_eval_minus
    logTerms sqrtSteps edge hxm hdom] at h
  exact h.2
theorem PlatformCrossingBranchCertificate.slope_contains_plus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .plus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i))
    (hxp : 0 < xp)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .plus)) :
    cert.slopeBox.Contains
      (-(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xp) k /
        platformExteriorWx k (highKPlatformEdge edge k) xp)) := by
  have h := evalInterval_sound cert.envelope_ordered hcontains
    (crossingSlopeE logTerms sqrtSteps edge .plus) cert.slopeBox
    cert.slope_eval
  rw [crossingSlopeE_eval_plus
    logTerms sqrtSteps edge hxp hdom] at h
  exact h.2
def SlopeHasOrientation (orientation : PlatformSlopeOrientation)
    (slope : ℝ) : Prop :=
  match orientation with
  | .decreasing => slope < 0
  | .increasing => 0 < slope
def TransverseHasSide (side : PlatformCrossingSide) (wx : ℝ) : Prop :=
  match side with
  | .minus => wx < 0
  | .plus => 0 < wx
def WeakCrossingBracket (side : PlatformCrossingSide)
    (f : ℝ → ℝ) (left right : ℝ) : Prop :=
  match side with
  | .minus => 0 ≤ f left ∧ f right ≤ 0
  | .plus => f left ≤ 0 ∧ 0 ≤ f right
theorem slopeHasOrientation_of_box
    {orientation : PlatformSlopeOrientation} {I : RatInterval} {slope : ℝ}
    (hcontains : I.Contains slope) (hsign : slopeBoxSign orientation I) :
    SlopeHasOrientation orientation slope := by
  cases orientation with
  | decreasing =>
      exact lt_of_le_of_lt hcontains.2 (by
        simpa [slopeBoxSign] using! hsign)
  | increasing =>
      exact lt_of_lt_of_le (by
        simpa [slopeBoxSign] using! hsign) hcontains.1
theorem PlatformCrossingBranchCertificate.actualSlope_hasOrientation_minus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .minus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i))
    (hxm : xm < 0)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .minus)) :
    SlopeHasOrientation cert.orientation
      (-(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xm) k /
        platformExteriorWx k (highKPlatformEdge edge k) xm)) :=
  slopeHasOrientation_of_box
    (cert.slope_contains_minus hcontains hxm hdom) cert.slope_sign
theorem PlatformCrossingBranchCertificate.actualSlope_hasOrientation_plus
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge .plus)
    {k xm xp ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (![k, xm, xp, ell, pi] i))
    (hxp : 0 < xp)
    (hdom : DiffDomain ![k, xm, xp, ell, pi]
      (crossingWE logTerms sqrtSteps edge .plus)) :
    SlopeHasOrientation cert.orientation
      (-(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) xp) k /
        platformExteriorWx k (highKPlatformEdge edge k) xp)) :=
  slopeHasOrientation_of_box
    (cert.slope_contains_plus hcontains hxp hdom) cert.slope_sign
theorem PlatformCrossingBranchCertificate.transverse_hasSide
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {k x other ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (crossingEnvironment side k x other ell pi i)) :
    TransverseHasSide side
      (platformExteriorWx k (highKPlatformEdge edge k) x) := by
  cases side with
  | minus =>
      exact cert.wx_negative_minus hcontains
  | plus =>
      exact cert.wx_positive_plus hcontains
theorem PlatformCrossingBranchCertificate.actualSlope_hasOrientation
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {k x other ell pi : ℝ}
    (hcontains : ∀ i, (cert.envelope i).Contains
      (crossingEnvironment side k x other ell pi i))
    (hx : CrossingCoordinateHasSide side x)
    (hdom : DiffDomain (crossingEnvironment side k x other ell pi)
      (crossingWE logTerms sqrtSteps edge side)) :
    SlopeHasOrientation cert.orientation
      (-(deriv (fun t ↦
          platformExteriorW t (highKPlatformEdge edge t) x) k /
        platformExteriorWx k (highKPlatformEdge edge k) x)) := by
  cases side with
  | minus =>
      exact cert.actualSlope_hasOrientation_minus hcontains hx hdom
  | plus =>
      exact cert.actualSlope_hasOrientation_plus hcontains hx hdom
theorem PlatformCrossingBranchCertificate.weakBracket_atLo
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {k xLeft xRight other ell pi : ℝ}
    (hleft : ∀ i, (cert.atLoLeft i).Contains
      (crossingEnvironment side k xLeft other ell pi i))
    (hright : ∀ i, (cert.atLoRight i).Contains
      (crossingEnvironment side k xRight other ell pi i))
    (hxLeft : CrossingCoordinateHasSide side xLeft)
    (hxRight : CrossingCoordinateHasSide side xRight) :
    WeakCrossingBracket side
      (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      xLeft xRight := by
  cases side with
  | minus =>
      have hl := evalPositive_sound cert.atLoLeft_ordered hleft
        cert.atLo_signs.1
      have hr := evalNegative_sound cert.atLoRight_ordered hright
        cert.atLo_signs.2
      rw [crossingWE_eval logTerms sqrtSteps edge .minus hxLeft] at hl
      rw [crossingWE_eval logTerms sqrtSteps edge .minus hxRight] at hr
      exact ⟨hl.le, hr.le⟩
  | plus =>
      have hl := evalNegative_sound cert.atLoLeft_ordered hleft
        cert.atLo_signs.1
      have hr := evalPositive_sound cert.atLoRight_ordered hright
        cert.atLo_signs.2
      rw [crossingWE_eval logTerms sqrtSteps edge .plus hxLeft] at hl
      rw [crossingWE_eval logTerms sqrtSteps edge .plus hxRight] at hr
      exact ⟨hl.le, hr.le⟩
theorem PlatformCrossingBranchCertificate.weakBracket_atHi
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {k xLeft xRight other ell pi : ℝ}
    (hleft : ∀ i, (cert.atHiLeft i).Contains
      (crossingEnvironment side k xLeft other ell pi i))
    (hright : ∀ i, (cert.atHiRight i).Contains
      (crossingEnvironment side k xRight other ell pi i))
    (hxLeft : CrossingCoordinateHasSide side xLeft)
    (hxRight : CrossingCoordinateHasSide side xRight) :
    WeakCrossingBracket side
      (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      xLeft xRight := by
  cases side with
  | minus =>
      have hl := evalPositive_sound cert.atHiLeft_ordered hleft
        cert.atHi_signs.1
      have hr := evalNegative_sound cert.atHiRight_ordered hright
        cert.atHi_signs.2
      rw [crossingWE_eval logTerms sqrtSteps edge .minus hxLeft] at hl
      rw [crossingWE_eval logTerms sqrtSteps edge .minus hxRight] at hr
      exact ⟨hl.le, hr.le⟩
  | plus =>
      have hl := evalNegative_sound cert.atHiLeft_ordered hleft
        cert.atHi_signs.1
      have hr := evalPositive_sound cert.atHiRight_ordered hright
        cert.atHi_signs.2
      rw [crossingWE_eval logTerms sqrtSteps edge .plus hxLeft] at hl
      rw [crossingWE_eval logTerms sqrtSteps edge .plus hxRight] at hr
      exact ⟨hl.le, hr.le⟩
theorem implicitRootDerivative_eq
    {F : ℝ → ℝ → ℝ} {root : ℝ → ℝ}
    {k Fk Fx root' : ℝ}
    (hzero : ∀ t, F t (root t) = 0)
    (hcomp : HasDerivAt (fun t ↦ F t (root t))
      (Fk + Fx * root') k)
    (hFx : Fx ≠ 0) :
    root' = -Fk / Fx := by
  have hfun : (fun t ↦ F t (root t)) = (fun _ ↦ (0 : ℝ)) := by
    funext t
    exact hzero t
  have hzeroDeriv : HasDerivAt (fun t ↦ F t (root t)) 0 k := by
    rw [hfun]
    exact hasDerivAt_const k 0
  have heq : Fk + Fx * root' = 0 := hcomp.unique hzeroDeriv
  rw [eq_div_iff hFx]
  nlinarith
theorem strictMonotoneOn_of_oriented_derivative
    {root slope : ℝ → ℝ} {kLo kHi : ℝ}
    (orientation : PlatformSlopeOrientation)
    (hcontinuous : ContinuousOn root (Icc kLo kHi))
    (hderiv : ∀ k ∈ interior (Icc kLo kHi),
      HasDerivAt root (slope k) k)
    (horientation : ∀ k ∈ interior (Icc kLo kHi),
      SlopeHasOrientation orientation (slope k)) :
    match orientation with
    | .decreasing => StrictAntiOn root (Icc kLo kHi)
    | .increasing => StrictMonoOn root (Icc kLo kHi) := by
  cases orientation with
  | decreasing =>
      exact strictAntiOn_of_deriv_neg (convex_Icc kLo kHi) hcontinuous
        (fun k hk ↦ by
          rw [(hderiv k hk).deriv]
          exact horientation k hk)
  | increasing =>
      exact strictMonoOn_of_deriv_pos (convex_Icc kLo kHi) hcontinuous
        (fun k hk ↦ by
          rw [(hderiv k hk).deriv]
          exact horientation k hk)
theorem root_mem_envelope_of_orientation
    {root : ℝ → ℝ} {kLo kHi loLeft loRight hiLeft hiRight : ℝ}
    (hk : kLo ≤ kHi)
    (orientation : PlatformSlopeOrientation)
    (horiented : match orientation with
      | .decreasing => AntitoneOn root (Icc kLo kHi)
      | .increasing => MonotoneOn root (Icc kLo kHi))
    (hlo : root kLo ∈ Icc loLeft loRight)
    (hhi : root kHi ∈ Icc hiLeft hiRight) :
    ∀ k ∈ Icc kLo kHi,
      match orientation with
      | .decreasing => root k ∈ Icc hiLeft loRight
      | .increasing => root k ∈ Icc loLeft hiRight := by
  intro k hkmem
  have hkLo : kLo ∈ Icc kLo kHi := left_mem_Icc.mpr hk
  have hkHi : kHi ∈ Icc kLo kHi := right_mem_Icc.mpr hk
  cases orientation with
  | decreasing =>
      exact ⟨hhi.1.trans (horiented hkmem hkHi hkmem.2),
        (horiented hkLo hkmem hkmem.1).trans hlo.2⟩
  | increasing =>
      exact ⟨hlo.1.trans (horiented hkLo hkmem hkmem.1),
        (horiented hkmem hkHi hkmem.2).trans hhi.2⟩
theorem hasDerivAt_platformCrossingScale
    {a x : ℝ} (hxa : x < a) (ha2 : a < 2) :
    HasDerivAt (platformCrossingScale a)
      (-(platformCenter a - x) / platformCrossingScale a x) x := by
  have hradBase :=
    ((hasDerivAt_const x a).sub (hasDerivAt_id x)).mul
      ((hasDerivAt_const x 2).sub (hasDerivAt_id x))
  have hrad : HasDerivAt (fun y : ℝ ↦ (a - y) * (2 - y))
      (-(2 - x) - (a - x)) x := by
    convert! hradBase using 1
    simp only [Pi.sub_apply, id_eq]
    ring
  have hK0 : platformCrossingScale a x ≠ 0 :=
    (platformCrossingScale_pos hxa ha2).ne'
  have hrad0 : (a - x) * (2 - x) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hxa).ne' (sub_pos.mpr (hxa.trans ha2)).ne'
  have hsqrt := hrad.sqrt hrad0
  change HasDerivAt (fun y ↦ Real.sqrt ((a - y) * (2 - y)))
    (-(platformCenter a - x) / platformCrossingScale a x) x
  apply hsqrt.congr_deriv
  unfold platformCenter platformCrossingScale
  field_simp [hK0]
  ring
theorem hasDerivAt_platformRho
    {a x : ℝ} (hxa : x < a) (ha2 : a < 2) :
    HasDerivAt (platformRho a)
      (platformRho a x / platformCrossingScale a x) x := by
  let D : ℝ → ℝ := fun y ↦
    platformCenter a - y + platformCrossingScale a y
  have hK := hasDerivAt_platformCrossingScale hxa ha2
  have hD : HasDerivAt D
      (-1 - (platformCenter a - x) / platformCrossingScale a x) x := by
    have hraw :=
      ((hasDerivAt_const x (platformCenter a)).sub (hasDerivAt_id x)).add hK
    convert! hraw using 1
    ring
  have hK0 : platformCrossingScale a x ≠ 0 :=
    (platformCrossingScale_pos hxa ha2).ne'
  have hDpos : 0 < D x := by
    have hcenter : a < platformCenter a := by
      simp [platformCenter]
      linarith
    exact add_pos (sub_pos.mpr (hxa.trans hcenter))
      (platformCrossingScale_pos hxa ha2)
  have hDform :
      -1 - (platformCenter a - x) / platformCrossingScale a x =
        -(D x) / platformCrossingScale a x := by
    dsimp [D]
    field_simp [hK0]
    ring
  have hinv := hD.inv hDpos.ne'
  have hmul := (hasDerivAt_const x (platformRadius a)).mul hinv
  convert! hmul using 1
  · rw [hDform]
    simp only [zero_mul, zero_add]
    change platformRadius a / D x / platformCrossingScale a x =
      platformRadius a *
        (-(-(D x) / platformCrossingScale a x) / D x ^ 2)
    field_simp [hDpos.ne', hK0]
theorem hasDerivAt_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log |y|) (1 / x) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · convert! (Real.hasDerivAt_log (abs_ne_zero.mpr hx)).comp x
      (hasDerivAt_abs_neg hneg) using 1
    rw [abs_of_neg hneg]
    field_simp
  · convert! (Real.hasDerivAt_log (abs_ne_zero.mpr hx)).comp x
      (hasDerivAt_abs_pos hpos) using 1
    rw [abs_of_pos hpos]
    simp [div_eq_mul_inv]
theorem hasDerivAt_platformExteriorW_x
    {k a x : ℝ} (hxa : x < a) (ha2 : a < 2) (hx0 : x ≠ 0)
    (hcorr : 1 -
      ((Real.sqrt 2 - Real.sqrt a) / (Real.sqrt 2 + Real.sqrt a)) *
        platformRho a x ≠ 0) :
    HasDerivAt (fun y ↦ platformExteriorW k a y)
      (platformExteriorWx k a x) x := by
  let K := platformCrossingScale a x
  let D : ℝ → ℝ := fun y ↦
    platformCenter a - y + platformCrossingScale a y
  let rho0 := (Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)
  have hK := hasDerivAt_platformCrossingScale hxa ha2
  have hK0 : K ≠ 0 := (platformCrossingScale_pos hxa ha2).ne'
  have hD : HasDerivAt D (-D x / K) x := by
    have hraw :=
      ((hasDerivAt_const x (platformCenter a)).sub (hasDerivAt_id x)).add hK
    have hraw' : HasDerivAt D
        (-1 - (platformCenter a - x) / platformCrossingScale a x) x := by
      convert! hraw using 1
      ring
    apply hraw'.congr_deriv
    change -1 - (platformCenter a - x) / K =
      -(platformCenter a - x + K) / K
    field_simp [hK0]
    ring
  have hDpos : 0 < D x := by
    have hcenter : a < platformCenter a := by
      simp [platformCenter]
      linarith
    exact add_pos (sub_pos.mpr (hxa.trans hcenter))
      (platformCrossingScale_pos hxa ha2)
  have hlogD : HasDerivAt (fun y ↦ Real.log (D y / 2)) (-1 / K) x := by
    have hdiv := hD.div_const 2
    have hlog := hdiv.log (div_ne_zero hDpos.ne' (by norm_num))
    convert! hlog using 1
    field_simp [hDpos.ne', hK0]
  have hrho := hasDerivAt_platformRho hxa ha2
  have hcorrDeriv : HasDerivAt
      (fun y ↦ Real.log (1 - rho0 * platformRho a y))
      (-(rho0 * platformRho a x / K) /
        (1 - rho0 * platformRho a x)) x := by
    have hinside := (hasDerivAt_const x 1).sub
      ((hasDerivAt_const x rho0).mul hrho)
    have hlog := hinside.log (by simpa [rho0] using! hcorr)
    convert! hlog using 1
    dsimp [K]
    ring
  have htotal :=
    ((hasDerivAt_const x k).mul (hasDerivAt_log_abs hx0)).add hlogD |>.sub
      (((hasDerivAt_const x (2 * k)).mul hcorrDeriv))
  convert! htotal using 1
  · rw [platformExteriorWx_eq]
    have hcorr' : 1 - rho0 * platformRho a x ≠ 0 := by
      simpa [rho0] using! hcorr
    change k / x - 1 / K +
        2 * k * rho0 * platformRho a x /
          (K * (1 - rho0 * platformRho a x)) =
      0 * Real.log |x| + k * (1 / x) + -1 / K -
        (0 * Real.log (1 - rho0 * platformRho a x) +
          2 * k * (-(rho0 * platformRho a x / K) /
            (1 - rho0 * platformRho a x)))
    simp only [zero_mul, zero_add]
    field_simp [hx0, hK0, hcorr']
    ring
theorem existsUnique_continuous_zeroBranch
    {F : ℝ → ℝ → ℝ} {kLo kHi xLo xHi : ℝ}
    (hx : xLo ≤ xHi)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Icc kLo kHi ×ˢ Icc xLo xHi))
    (hbracket : ∀ k ∈ Icc kLo kHi,
      (F k xLo ≤ 0 ∧ 0 ≤ F k xHi) ∨
      (F k xHi ≤ 0 ∧ 0 ≤ F k xLo))
    (hinj : ∀ k ∈ Icc kLo kHi,
      InjOn (F k) (Icc xLo xHi)) :
    ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧
        ∀ k, root k ∈ Icc xLo xHi ∧ F k (root k) = 0 := by
  let Z : Set (ℝ × ℝ) :=
    (Icc kLo kHi ×ˢ Icc xLo xHi) ∩
      {p | F p.1 p.2 = 0}
  have hZcompact : IsCompact Z := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    · simpa [Z] using!
        (isClosed_Icc.prod isClosed_Icc).isClosed_eq hF continuousOn_const
    · intro p hp
      exact hp.1
  have hex : ∀ k : Icc kLo kHi,
      ∃ x ∈ Icc xLo xHi, F k x = 0 := by
    intro k
    have hc : ContinuousOn (fun x ↦ F k x) (Icc xLo xHi) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hxmem ↦ ⟨k.property, hxmem⟩)
    rcases hbracket k k.property with hsign | hsign
    · exact intermediate_value_Icc hx hc hsign
    · exact intermediate_value_Icc' hx hc hsign
  let proj : Z → Icc kLo kHi := fun z ↦
    ⟨z.1.1, by
      have hz := z.property
      exact hz.1.1⟩
  have hproj_cont : Continuous proj := by
    simpa [proj] using!
      (continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun z : Z ↦ by exact z.property.1.1)
  have hproj_inj : Function.Injective proj := by
    intro z w hzw
    have hkzw : z.1.1 = w.1.1 := by
      exact congrArg Subtype.val hzw
    have hzK : z.1.1 ∈ Icc kLo kHi := z.property.1.1
    have hzX : z.1.2 ∈ Icc xLo xHi := z.property.1.2
    have hwX : w.1.2 ∈ Icc xLo xHi := w.property.1.2
    have hFx : F z.1.1 z.1.2 = F z.1.1 w.1.2 := by
      calc
        F z.1.1 z.1.2 = 0 := z.property.2
        _ = F z.1.1 w.1.2 := by
          rw [hkzw]
          exact w.property.2.symm
    have hxzw : z.1.2 = w.1.2 :=
      hinj z.1.1 hzK hzX hwX hFx
    apply Subtype.ext
    exact Prod.ext hkzw hxzw
  have hproj_surj : Function.Surjective proj := by
    intro k
    rcases hex k with ⟨x, hxmem, hzero⟩
    let z : Z := ⟨(k, x), ⟨⟨k.property, hxmem⟩, hzero⟩⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    rfl
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZcompact
  have hhomeo : IsHomeomorph proj :=
    isHomeomorph_iff_continuous_bijective.mpr
      ⟨hproj_cont, hproj_inj, hproj_surj⟩
  let H : Z ≃ₜ Icc kLo kHi := hhomeo.homeomorph proj
  let root : Icc kLo kHi → ℝ := fun k ↦ (H.symm k).1.2
  have hroot_cont : Continuous root := by
    exact continuous_snd.comp
      (continuous_subtype_val.comp H.symm.continuous)
  have hroot_spec : ∀ k, root k ∈ Icc xLo xHi ∧
      F k (root k) = 0 := by
    intro k
    have hcoord : (H.symm k).1.1 = k := by
      have happly := H.apply_symm_apply k
      exact congrArg Subtype.val happly
    constructor
    · exact (H.symm k).property.1.2
    · change F k (H.symm k).1.2 = 0
      rw [← hcoord]
      exact (H.symm k).property.2
  refine ⟨root, ⟨hroot_cont, hroot_spec⟩, ?_⟩
  intro other hother
  funext k
  exact (hinj k k.property (hroot_spec k).1 (hother.2 k).1 <|
    (hroot_spec k).2.trans (hother.2 k).2.symm).symm
theorem existsUnique_continuous_zeroBranch_of_endpointSlope
    {F Fx Fk : ℝ → ℝ → ℝ} {kLo kHi xLo xHi : ℝ}
    (side : PlatformCrossingSide)
    (orientation : PlatformSlopeOrientation)
    (hk : kLo ≤ kHi) (hx : xLo ≤ xHi)
    (hcontinuous : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Icc kLo kHi ×ˢ Icc xLo xHi))
    (hFxDeriv : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      HasDerivAt (F k) (Fx k x) x)
    (hFkDeriv : ∀ x ∈ Icc xLo xHi, ∀ k ∈ Icc kLo kHi,
      HasDerivAt (fun t ↦ F t x) (Fk k x) k)
    (htransverse : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      TransverseHasSide side (Fx k x))
    (hslope : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      SlopeHasOrientation orientation (-(Fk k x / Fx k x)))
    (hatLo : WeakCrossingBracket side (F kLo) xLo xHi)
    (hatHi : WeakCrossingBracket side (F kHi) xLo xHi) :
    ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc xLo xHi ∧ F k (root k) = 0 := by
  have hparamMono (hFkPos : ∀ k ∈ Icc kLo kHi,
      ∀ x ∈ Icc xLo xHi, 0 < Fk k x) :
      ∀ x ∈ Icc xLo xHi, MonotoneOn (fun k ↦ F k x)
        (Icc kLo kHi) := by
    intro x hxmem
    have hslice : ContinuousOn (fun k ↦ F k x) (Icc kLo kHi) :=
      hcontinuous.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hkmem ↦ ⟨hkmem, hxmem⟩)
    exact (strictMonoOn_of_deriv_pos (convex_Icc kLo kHi) hslice
      (fun k hkint ↦ by
        have hkmem : k ∈ Icc kLo kHi := interior_subset hkint
        rw [(hFkDeriv x hxmem k hkmem).deriv]
        exact hFkPos k hkmem x hxmem)).monotoneOn
  have hparamAnti (hFkNeg : ∀ k ∈ Icc kLo kHi,
      ∀ x ∈ Icc xLo xHi, Fk k x < 0) :
      ∀ x ∈ Icc xLo xHi, AntitoneOn (fun k ↦ F k x)
        (Icc kLo kHi) := by
    intro x hxmem
    have hslice : ContinuousOn (fun k ↦ F k x) (Icc kLo kHi) :=
      hcontinuous.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hkmem ↦ ⟨hkmem, hxmem⟩)
    exact (strictAntiOn_of_deriv_neg (convex_Icc kLo kHi) hslice
      (fun k hkint ↦ by
        have hkmem : k ∈ Icc kLo kHi := interior_subset hkint
        rw [(hFkDeriv x hxmem k hkmem).deriv]
        exact hFkNeg k hkmem x hxmem)).antitoneOn
  have hinj : ∀ k ∈ Icc kLo kHi, InjOn (F k) (Icc xLo xHi) := by
    intro k hkmem
    have hslice : ContinuousOn (F k) (Icc xLo xHi) :=
      hcontinuous.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hxmem ↦ ⟨hkmem, hxmem⟩)
    cases side with
    | minus =>
        exact (strictAntiOn_of_deriv_neg (convex_Icc xLo xHi) hslice
          (fun x hxint ↦ by
            have hxmem : x ∈ Icc xLo xHi := interior_subset hxint
            rw [(hFxDeriv k hkmem x hxmem).deriv]
            simpa [TransverseHasSide] using!
              htransverse k hkmem x hxmem)).injOn
    | plus =>
        exact (strictMonoOn_of_deriv_pos (convex_Icc xLo xHi) hslice
          (fun x hxint ↦ by
            have hxmem : x ∈ Icc xLo xHi := interior_subset hxint
            rw [(hFxDeriv k hkmem x hxmem).deriv]
            simpa [TransverseHasSide] using!
              htransverse k hkmem x hxmem)).injOn
  apply existsUnique_continuous_zeroBranch hx hcontinuous
  · intro k hkmem
    have hkLo : kLo ∈ Icc kLo kHi := left_mem_Icc.mpr hk
    have hkHi : kHi ∈ Icc kLo kHi := right_mem_Icc.mpr hk
    have hxLo : xLo ∈ Icc xLo xHi := left_mem_Icc.mpr hx
    have hxHi : xHi ∈ Icc xLo xHi := right_mem_Icc.mpr hx
    cases side with
    | minus =>
        change 0 ≤ F kLo xLo ∧ F kLo xHi ≤ 0 at hatLo
        change 0 ≤ F kHi xLo ∧ F kHi xHi ≤ 0 at hatHi
        cases orientation with
        | decreasing =>
            have hFkNeg : ∀ q ∈ Icc kLo kHi,
                ∀ x ∈ Icc xLo xHi, Fk q x < 0 := by
              intro q hq x hxmem
              have hs : -(Fk q x / Fx q x) < 0 := by
                simpa [SlopeHasOrientation] using! hslope q hq x hxmem
              have hs' : (-Fk q x) / Fx q x < 0 := by
                simpa only [neg_div] using! hs
              rcases (div_neg_iff.mp hs') with hcase | hcase
              · exact neg_pos.mp hcase.1
              · have hfx : Fx q x < 0 := by
                  simpa [TransverseHasSide] using!
                    htransverse q hq x hxmem
                exact False.elim ((not_lt_of_ge hfx.le) hcase.2)
            have hanti := hparamAnti hFkNeg
            exact Or.inr ⟨
              (hanti xHi hxHi hkLo hkmem hkmem.1).trans hatLo.2,
              hatHi.1.trans (hanti xLo hxLo hkmem hkHi hkmem.2)⟩
        | increasing =>
            have hFkPos : ∀ q ∈ Icc kLo kHi,
                ∀ x ∈ Icc xLo xHi, 0 < Fk q x := by
              intro q hq x hxmem
              have hs : 0 < -(Fk q x / Fx q x) := by
                simpa [SlopeHasOrientation] using! hslope q hq x hxmem
              have hs' : 0 < (-Fk q x) / Fx q x := by
                simpa only [neg_div] using! hs
              rcases (div_pos_iff.mp hs') with hcase | hcase
              · have hfx : Fx q x < 0 := by
                  simpa [TransverseHasSide] using!
                    htransverse q hq x hxmem
                exact False.elim ((not_lt_of_ge hfx.le) hcase.2)
              · linarith [hcase.1]
            have hmono := hparamMono hFkPos
            exact Or.inr ⟨
              (hmono xHi hxHi hkmem hkHi hkmem.2).trans hatHi.2,
              hatLo.1.trans (hmono xLo hxLo hkLo hkmem hkmem.1)⟩
    | plus =>
        change F kLo xLo ≤ 0 ∧ 0 ≤ F kLo xHi at hatLo
        change F kHi xLo ≤ 0 ∧ 0 ≤ F kHi xHi at hatHi
        cases orientation with
        | decreasing =>
            have hFkPos : ∀ q ∈ Icc kLo kHi,
                ∀ x ∈ Icc xLo xHi, 0 < Fk q x := by
              intro q hq x hxmem
              have hs : -(Fk q x / Fx q x) < 0 := by
                simpa [SlopeHasOrientation] using! hslope q hq x hxmem
              have hs' : (-Fk q x) / Fx q x < 0 := by
                simpa only [neg_div] using! hs
              rcases (div_neg_iff.mp hs') with hcase | hcase
              · have hfx : 0 < Fx q x := by
                  simpa [TransverseHasSide] using!
                    htransverse q hq x hxmem
                exact False.elim ((not_lt_of_ge hfx.le) hcase.2)
              · linarith [hcase.1]
            have hmono := hparamMono hFkPos
            exact Or.inl ⟨
              (hmono xLo hxLo hkmem hkHi hkmem.2).trans hatHi.1,
              hatLo.2.trans (hmono xHi hxHi hkLo hkmem hkmem.1)⟩
        | increasing =>
            have hFkNeg : ∀ q ∈ Icc kLo kHi,
                ∀ x ∈ Icc xLo xHi, Fk q x < 0 := by
              intro q hq x hxmem
              have hs : 0 < -(Fk q x / Fx q x) := by
                simpa [SlopeHasOrientation] using! hslope q hq x hxmem
              have hs' : 0 < (-Fk q x) / Fx q x := by
                simpa only [neg_div] using! hs
              rcases (div_pos_iff.mp hs') with hcase | hcase
              · exact neg_pos.mp hcase.1
              · have hfx : 0 < Fx q x := by
                  simpa [TransverseHasSide] using!
                    htransverse q hq x hxmem
                exact False.elim ((not_lt_of_ge hfx.le) hcase.2)
            have hanti := hparamAnti hFkNeg
            exact Or.inl ⟨
              (hanti xLo hxLo hkLo hkmem hkmem.1).trans hatLo.1,
              hatHi.2.trans (hanti xHi hxHi hkmem hkHi hkmem.2)⟩
  · exact hinj
theorem continuousOn_platformExteriorW_edge
    {edge : HighKPlatformEdge} {kLo kHi xLo xHi : ℝ}
    (ha0 : ∀ k ∈ Icc kLo kHi,
      0 < highKPlatformEdge edge k)
    (hxa : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      x < highKPlatformEdge edge k)
    (ha2 : ∀ k ∈ Icc kLo kHi,
      highKPlatformEdge edge k < 2)
    (hx0 : ∀ x ∈ Icc xLo xHi, x ≠ 0)
    (hcorr : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      1 - ((Real.sqrt 2 -
          Real.sqrt (highKPlatformEdge edge k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge k))) *
          platformRho (highKPlatformEdge edge k) x ≠ 0) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        platformExteriorW p.1 (highKPlatformEdge edge p.1) p.2)
      (Icc kLo kHi ×ˢ Icc xLo xHi) := by
  intro p hp
  let A : ℝ × ℝ → ℝ := fun q ↦ highKPlatformEdge edge q.1
  let X : ℝ × ℝ → ℝ := fun q ↦ q.2
  let K : ℝ × ℝ → ℝ := fun q ↦
    Real.sqrt ((A q - X q) * (2 - X q))
  let D : ℝ × ℝ → ℝ := fun q ↦
    platformCenter (A q) - X q + K q
  let R : ℝ × ℝ → ℝ := fun q ↦ platformRadius (A q)
  let rho : ℝ × ℝ → ℝ := fun q ↦ R q / D q
  let rho0 : ℝ × ℝ → ℝ := fun q ↦
    (Real.sqrt 2 - Real.sqrt (A q)) /
      (Real.sqrt 2 + Real.sqrt (A q))
  have hA : ContinuousAt A p := by
    cases edge <;> simp [A, highKPlatformEdge] <;> fun_prop
  have hX : ContinuousAt X p := by
    exact continuous_snd.continuousAt
  have hK : ContinuousAt K p := by
    exact ((hA.sub hX).mul (continuousAt_const.sub hX)).sqrt
  have hcenter : ContinuousAt (fun q ↦ platformCenter (A q)) p := by
    unfold platformCenter
    fun_prop
  have hD : ContinuousAt D p := by
    exact (hcenter.sub hX).add hK
  have hradius : ContinuousAt R p := by
    unfold R platformRadius
    fun_prop
  have hDpos : 0 < D p := by
    have hcenter_gt : A p < platformCenter (A p) := by
      simp [platformCenter]
      linarith [ha2 p.1 hp.1]
    have hKpos : 0 < K p := by
      exact Real.sqrt_pos.2 <| mul_pos
        (sub_pos.mpr (hxa p.1 hp.1 p.2 hp.2))
        (sub_pos.mpr ((hxa p.1 hp.1 p.2 hp.2).trans (ha2 p.1 hp.1)))
    exact add_pos (sub_pos.mpr
      ((hxa p.1 hp.1 p.2 hp.2).trans hcenter_gt)) hKpos
  have hrho : ContinuousAt rho p :=
    hradius.div hD hDpos.ne'
  have hsqrtA : ContinuousAt (fun q ↦ Real.sqrt (A q)) p := hA.sqrt
  have hsqrtTwo : ContinuousAt (fun _ : ℝ × ℝ ↦ Real.sqrt 2) p :=
    continuousAt_const
  have hsqrtDen : Real.sqrt 2 + Real.sqrt (A p) ≠ 0 := by
    exact (add_pos (Real.sqrt_pos.2 (by norm_num))
      (Real.sqrt_pos.2 (ha0 p.1 hp.1))).ne'
  have hrho0 : ContinuousAt rho0 p := by
    exact (hsqrtTwo.sub hsqrtA).div (hsqrtTwo.add hsqrtA) hsqrtDen
  have hlogAbs : ContinuousAt (fun q ↦ Real.log |X q|) p :=
    hX.abs.log (abs_ne_zero.mpr (hx0 p.2 hp.2))
  have hlogD : ContinuousAt (fun q ↦ Real.log (D q / 2)) p :=
    (hD.div_const 2).log (div_ne_zero hDpos.ne' (by norm_num))
  have hcorr' : 1 - rho0 p * rho p ≠ 0 := by
    simpa [rho0, rho, R, D, K, A, X, platformRho,
      platformCrossingScale] using! hcorr p.1 hp.1 p.2 hp.2
  have hlogCorr : ContinuousAt
      (fun q ↦ Real.log (1 - rho0 q * rho q)) p :=
    (continuousAt_const.sub (hrho0.mul hrho)).log hcorr'
  have htwoK : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * q.1) p :=
    continuousAt_const.mul continuous_fst.continuousAt
  have htotal : ContinuousAt
      (fun q ↦ q.1 * Real.log |X q| + Real.log (D q / 2) -
        (2 * q.1) * Real.log (1 - rho0 q * rho q)) p :=
    (continuous_fst.continuousAt.mul hlogAbs).add hlogD |>.sub
      (htwoK.mul hlogCorr)
  have hfinal : ContinuousAt
      (fun q : ℝ × ℝ ↦
        platformExteriorW q.1 (highKPlatformEdge edge q.1) q.2) p := by
    simpa [platformExteriorW, platformCrossingScale, platformRho,
      A, X, K, D, R, rho, rho0] using! htotal
  exact hfinal.continuousWithinAt
theorem PlatformCrossingBranchCertificate.existsUnique_continuous_crossing
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {kLo kHi xLo xHi other ell pi : ℝ}
    (hk : kLo ≤ kHi) (hx : xLo ≤ xHi)
    (hatLoLeft : ∀ i, (cert.atLoLeft i).Contains
      (crossingEnvironment side kLo xLo other ell pi i))
    (hatLoRight : ∀ i, (cert.atLoRight i).Contains
      (crossingEnvironment side kLo xHi other ell pi i))
    (hatHiLeft : ∀ i, (cert.atHiLeft i).Contains
      (crossingEnvironment side kHi xLo other ell pi i))
    (hatHiRight : ∀ i, (cert.atHiRight i).Contains
      (crossingEnvironment side kHi xHi other ell pi i))
    (henvelope : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi, ∀ i,
      (cert.envelope i).Contains
        (crossingEnvironment side k x other ell pi i))
    (hcoordinate : ∀ x ∈ Icc xLo xHi,
      CrossingCoordinateHasSide side x)
    (ha0 : ∀ k ∈ Icc kLo kHi,
      0 < highKPlatformEdge edge k)
    (hxa : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      x < highKPlatformEdge edge k)
    (ha2 : ∀ k ∈ Icc kLo kHi,
      highKPlatformEdge edge k < 2)
    (hcorr : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      1 - ((Real.sqrt 2 -
          Real.sqrt (highKPlatformEdge edge k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge k))) *
          platformRho (highKPlatformEdge edge k) x ≠ 0)
    (hdom : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      DiffDomain (crossingEnvironment side k x other ell pi)
        (crossingWE logTerms sqrtSteps edge side)) :
    ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc xLo xHi ∧
          platformExteriorW k (highKPlatformEdge edge k) (root k) = 0 := by
  let F : ℝ → ℝ → ℝ := fun k x ↦
    platformExteriorW k (highKPlatformEdge edge k) x
  let Fx : ℝ → ℝ → ℝ := fun k x ↦
    platformExteriorWx k (highKPlatformEdge edge k) x
  let Fk : ℝ → ℝ → ℝ := fun k x ↦
    evalReal (crossingEnvironment side k x other ell pi)
      (diffExpr 0 (crossingWE logTerms sqrtSteps edge side))
  have hx0 : ∀ x ∈ Icc xLo xHi, x ≠ 0 := by
    intro x hxmem hxzero
    subst x
    have hs := hcoordinate 0 hxmem
    cases side <;> simp [CrossingCoordinateHasSide] at hs
  have hstitch : ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc xLo xHi ∧ F k (root k) = 0 := by
    apply existsUnique_continuous_zeroBranch_of_endpointSlope
      (F := F) (Fx := Fx) (Fk := Fk) side cert.orientation hk hx
    · exact continuousOn_platformExteriorW_edge ha0 hxa ha2 hx0 hcorr
    · intro k hkmem x hxmem
      simpa [F, Fx] using! hasDerivAt_platformExteriorW_x
        (hxa k hkmem x hxmem) (ha2 k hkmem) (hx0 x hxmem)
        (hcorr k hkmem x hxmem)
    · intro x hxmem k hkmem
      simpa [F, Fk] using! hasDerivAt_platformExteriorW_alongEdge
        logTerms sqrtSteps edge side (hcoordinate x hxmem)
        (hdom k hkmem x hxmem)
    · intro k hkmem x hxmem
      simpa [Fx] using! cert.transverse_hasSide
        (henvelope k hkmem x hxmem)
    · intro k hkmem x hxmem
      have hs := cert.actualSlope_hasOrientation
        (henvelope k hkmem x hxmem) (hcoordinate x hxmem)
        (hdom k hkmem x hxmem)
      have hd := hasDerivAt_platformExteriorW_alongEdge
        logTerms sqrtSteps edge side (hcoordinate x hxmem)
        (hdom k hkmem x hxmem)
      rw [hd.deriv] at hs
      simpa [Fk, Fx] using! hs
    · simpa [F] using! cert.weakBracket_atLo
        hatLoLeft hatLoRight (hcoordinate xLo (left_mem_Icc.mpr hx))
          (hcoordinate xHi (right_mem_Icc.mpr hx))
    · simpa [F] using! cert.weakBracket_atHi
        hatHiLeft hatHiRight (hcoordinate xLo (left_mem_Icc.mpr hx))
          (hcoordinate xHi (right_mem_Icc.mpr hx))
  simpa [F] using! hstitch
theorem existsUnique_continuous_platformCrossing
    {edge : HighKPlatformEdge} {kLo kHi xLo xHi : ℝ}
    (hx : xLo ≤ xHi)
    (hcontinuous : ContinuousOn
      (fun p : ℝ × ℝ ↦
        platformExteriorW p.1 (highKPlatformEdge edge p.1) p.2)
      (Icc kLo kHi ×ˢ Icc xLo xHi))
    (hbracket : ∀ k ∈ Icc kLo kHi,
      (platformExteriorW k (highKPlatformEdge edge k) xLo ≤ 0 ∧
          0 ≤ platformExteriorW k (highKPlatformEdge edge k) xHi) ∨
      (platformExteriorW k (highKPlatformEdge edge k) xHi ≤ 0 ∧
          0 ≤ platformExteriorW k (highKPlatformEdge edge k) xLo))
    (hxa : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      x < highKPlatformEdge edge k)
    (ha2 : ∀ k ∈ Icc kLo kHi,
      highKPlatformEdge edge k < 2)
    (hx0 : ∀ x ∈ Icc xLo xHi, x ≠ 0)
    (hcorr : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      1 - ((Real.sqrt 2 -
          Real.sqrt (highKPlatformEdge edge k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge k))) *
          platformRho (highKPlatformEdge edge k) x ≠ 0)
    (hwx :
      (∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
        0 < platformExteriorWx k (highKPlatformEdge edge k) x) ∨
      (∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
        platformExteriorWx k (highKPlatformEdge edge k) x < 0)) :
    ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧
        ∀ k, root k ∈ Icc xLo xHi ∧
          platformExteriorW k (highKPlatformEdge edge k) (root k) = 0 := by
  refine existsUnique_continuous_zeroBranch
    (F := fun k x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
    (kLo := kLo) (kHi := kHi) (xLo := xLo) (xHi := xHi)
    hx hcontinuous hbracket ?_
  intro k hk
  have hpair : ContinuousOn (fun x : ℝ ↦ (k, x)) (Icc xLo xHi) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hslice : ContinuousOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      (Icc xLo xHi) :=
    ContinuousOn.comp
      (g := fun p : ℝ × ℝ ↦
        platformExteriorW p.1 (highKPlatformEdge edge p.1) p.2)
      (f := fun x : ℝ ↦ (k, x))
      hcontinuous hpair (fun _ hxmem ↦ ⟨hk, hxmem⟩)
  have hderiv : ∀ x ∈ interior (Icc xLo xHi),
      HasDerivWithinAt
        (fun y : ℝ ↦ platformExteriorW k (highKPlatformEdge edge k) y)
        (platformExteriorWx k (highKPlatformEdge edge k) x)
        (interior (Icc xLo xHi)) x := by
    intro x hxint
    have hxmem : x ∈ Icc xLo xHi := interior_subset hxint
    exact (hasDerivAt_platformExteriorW_x
      (k := k) (a := highKPlatformEdge edge k) (x := x)
      (hxa k hk x hxmem) (ha2 k hk) (hx0 x hxmem)
      (hcorr k hk x hxmem)).hasDerivWithinAt
  rcases hwx with hpos | hneg
  · exact (strictMonoOn_of_hasDerivWithinAt_pos
      (f := fun x : ℝ ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      (f' := fun x : ℝ ↦ platformExteriorWx k (highKPlatformEdge edge k) x)
      (convex_Icc xLo xHi) hslice hderiv
      (fun x hxint ↦ hpos k hk x (interior_subset hxint))).injOn
  · exact (strictAntiOn_of_hasDerivWithinAt_neg
      (f := fun x : ℝ ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      (f' := fun x : ℝ ↦ platformExteriorWx k (highKPlatformEdge edge k) x)
      (convex_Icc xLo xHi) hslice hderiv
      (fun x hxint ↦ hneg k hk x (interior_subset hxint))).injOn
theorem existsUnique_continuous_platformCrossing_of_bounds
    {edge : HighKPlatformEdge} {kLo kHi xLo xHi : ℝ}
    (hx : xLo ≤ xHi)
    (hbracket : ∀ k ∈ Icc kLo kHi,
      (platformExteriorW k (highKPlatformEdge edge k) xLo ≤ 0 ∧
          0 ≤ platformExteriorW k (highKPlatformEdge edge k) xHi) ∨
      (platformExteriorW k (highKPlatformEdge edge k) xHi ≤ 0 ∧
          0 ≤ platformExteriorW k (highKPlatformEdge edge k) xLo))
    (ha0 : ∀ k ∈ Icc kLo kHi,
      0 < highKPlatformEdge edge k)
    (hxa : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      x < highKPlatformEdge edge k)
    (ha2 : ∀ k ∈ Icc kLo kHi,
      highKPlatformEdge edge k < 2)
    (hx0 : ∀ x ∈ Icc xLo xHi, x ≠ 0)
    (hcorr : ∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
      1 - ((Real.sqrt 2 -
          Real.sqrt (highKPlatformEdge edge k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge k))) *
          platformRho (highKPlatformEdge edge k) x ≠ 0)
    (hwx :
      (∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
        0 < platformExteriorWx k (highKPlatformEdge edge k) x) ∨
      (∀ k ∈ Icc kLo kHi, ∀ x ∈ Icc xLo xHi,
        platformExteriorWx k (highKPlatformEdge edge k) x < 0)) :
    ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧
        ∀ k, root k ∈ Icc xLo xHi ∧
          platformExteriorW k (highKPlatformEdge edge k) (root k) = 0 :=
  existsUnique_continuous_platformCrossing hx
    (continuousOn_platformExteriorW_edge ha0 hxa ha2 hx0 hcorr)
    hbracket hxa ha2 hx0 hcorr hwx
structure ContinuousPlatformCrossingPair
    (edge : HighKPlatformEdge)
    (kLo kHi xmLo xmHi xpLo xpHi : ℝ) where
  xMinus : Icc kLo kHi → ℝ
  xPlus : Icc kLo kHi → ℝ
  continuous_xMinus : Continuous xMinus
  continuous_xPlus : Continuous xPlus
  xMinus_mem : ∀ k, xMinus k ∈ Icc xmLo xmHi
  xPlus_mem : ∀ k, xPlus k ∈ Icc xpLo xpHi
  xMinus_zero : ∀ k : Icc kLo kHi,
    platformExteriorW k (highKPlatformEdge edge k) (xMinus k) = 0
  xPlus_zero : ∀ k : Icc kLo kHi,
    platformExteriorW k (highKPlatformEdge edge k) (xPlus k) = 0
theorem exists_crossingPair_of_uniqueBranches
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    (hminus : ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc xmLo xmHi ∧
          platformExteriorW k (highKPlatformEdge edge k) (root k) = 0)
    (hplus : ∃! root : Icc kLo kHi → ℝ,
      Continuous root ∧ ∀ k,
        root k ∈ Icc xpLo xpHi ∧
          platformExteriorW k (highKPlatformEdge edge k) (root k) = 0) :
    Nonempty (ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi) := by
  rcases hminus with ⟨xMinus, hxMinus, _⟩
  rcases hplus with ⟨xPlus, hxPlus, _⟩
  exact ⟨{
    xMinus := xMinus
    xPlus := xPlus
    continuous_xMinus := hxMinus.1
    continuous_xPlus := hxPlus.1
    xMinus_mem := fun k ↦ (hxMinus.2 k).1
    xPlus_mem := fun k ↦ (hxPlus.2 k).1
    xMinus_zero := fun k ↦ (hxMinus.2 k).2
    xPlus_zero := fun k ↦ (hxPlus.2 k).2
  }⟩
theorem platformConstantEdgeCalibration_along_crossingPair_of_interval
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
    (hendpoint : EvalPositive X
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
  exact platformConstantEdgeCalibration_of_interval hordered hcontains
    (hxmEdge k) (hxpEdge k) (ha2 k) hN
    hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax
    hQcap hRcap hCeff hendpoint
theorem platformAffineCalibration_along_crossingPair_of_interval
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
    (hRltQ : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (qmaxE sqrtSteps edge)))
    (hQcap : EvalNegative X
      (.sub (qmaxE sqrtSteps edge) (.rat qCap)))
    (hRcap : EvalNegative X
      (.sub (rmaxE sqrtSteps edge) (.rat rCap)))
    (hCeff : EvalNegative X (ceffE logTerms sqrtSteps edge))
    (hleft : EvalPositive X
      (affineLeftLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hcorner : EvalPositive X
      (affineCornerLowerE logTerms sqrtSteps trigDoubles N edge qCap rCap))
    (hderivative : AffineDerivativeBoxCertificate X
      logTerms sqrtSteps trigDoubles edge) :
    ∀ k : Icc kLo kHi,
      PlatformAffineCalibration k (highKPlatformEdge edge k)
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
  exact platformAffineCalibration_of_interval hordered hcontains
    (hxmEdge k) (hxpEdge k) (ha2 k) hN
    hqCapPos hqCapPi hrCapPos hrCapPi haPi hQmax hRmax hRltQ
    hQcap hRcap hCeff hleft hcorner hderivative
end HighKPlatformFormula
end
end Erdos1038
end
