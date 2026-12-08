import Conjectures.Erdos.P1038.Part023L

section
namespace Erdos1038
noncomputable section
namespace IntervalExpr
def trExpr : IntervalExpr 5 := .var 0
def tqExpr : IntervalExpr 5 := .var 1
def tqrExpr : IntervalExpr 5 := .var 2
def tzpExpr : IntervalExpr 5 := .var 3
def tzmExpr : IntervalExpr 5 := .var 4
def tOne : IntervalExpr 5 := .rat 1
def tTwo : IntervalExpr 5 := .rat 2
def tFour : IntervalExpr 5 := .rat 4
def tOnePlusQ : IntervalExpr 5 := .add tOne tqExpr
def tailDExpr (terms : Nat) : IntervalExpr 5 :=
  .sub (.log terms tTwo) (.mul tTwo (.log terms tOnePlusQ))
def tailAExpr (terms : Nat) : IntervalExpr 5 :=
  .sub tOne (.mul trExpr (tailDExpr terms))
def tailArExpr (terms : Nat) : IntervalExpr 5 :=
  .add (.neg (tailDExpr terms))
    (.div (.mul tTwo (.mul trExpr tqrExpr)) tOnePlusQ)
def tailWExpr (terms : Nat) (z denominator : IntervalExpr 5) : IntervalExpr 5 :=
  .log terms (.div (.sub z (.sq tqExpr)) denominator)
def tailInnerWExpr (terms : Nat) : IntervalExpr 5 :=
  tailWExpr terms tzpExpr (.sub tOne tzpExpr)
def tailOuterWExpr (terms : Nat) : IntervalExpr 5 :=
  tailWExpr terms tzmExpr (.sub tzmExpr tOne)
def tailGExpr (terms : Nat) (z denominator : IntervalExpr 5) : IntervalExpr 5 :=
  .sub
    (.sub (.mul (tailAExpr terms) (tailWExpr terms z denominator))
      (.log terms z))
    (tailDExpr terms)
def tailInnerGExpr (terms : Nat) : IntervalExpr 5 :=
  .sub
    (.sub (.mul (tailAExpr terms) (tailInnerWExpr terms))
      (.log terms tzpExpr))
    (tailDExpr terms)
def tailOuterGExpr (terms : Nat) : IntervalExpr 5 :=
  .sub
    (.sub (.mul (tailAExpr terms) (tailOuterWExpr terms))
      (.log terms tzmExpr))
    (tailDExpr terms)
def tailInnerGzExpr (terms : Nat) : IntervalExpr 5 :=
  .sub
    (.mul (tailAExpr terms)
      (.add (.inv (.sub tzpExpr (.sq tqExpr)))
        (.inv (.sub tOne tzpExpr))))
    (.inv tzpExpr)
def tailOuterGzExpr (terms : Nat) : IntervalExpr 5 :=
  .sub
    (.mul (tailAExpr terms)
      (.sub (.inv (.sub tzmExpr (.sq tqExpr)))
        (.inv (.sub tzmExpr tOne))))
    (.inv tzmExpr)
def tailGrExpr (terms : Nat) (z W : IntervalExpr 5) : IntervalExpr 5 :=
  .add
    (.add (.mul (tailArExpr terms) W)
      (.mul (tailAExpr terms)
        (.neg (.div (.mul tTwo (.mul tqExpr tqrExpr))
          (.sub z (.sq tqExpr))))))
    (.div (.mul tTwo tqrExpr) tOnePlusQ)
def tailInnerGrExpr (terms : Nat) : IntervalExpr 5 :=
  tailGrExpr terms tzpExpr (tailInnerWExpr terms)
def tailOuterGrExpr (terms : Nat) : IntervalExpr 5 :=
  tailGrExpr terms tzmExpr (tailOuterWExpr terms)
def tailZpSlopeExpr (terms : Nat) : IntervalExpr 5 :=
  .neg (.div (tailInnerGrExpr terms) (tailInnerGzExpr terms))
def tailZmSlopeExpr (terms : Nat) : IntervalExpr 5 :=
  .neg (.div (tailOuterGrExpr terms) (tailOuterGzExpr terms))
def tailHExpr : IntervalExpr 5 := .div tTwo (.sq tOnePlusQ)
def tailKExpr : IntervalExpr 5 :=
  .div (.mul tTwo (.sq tqExpr)) (.sq tOnePlusQ)
def tailHrExpr : IntervalExpr 5 :=
  .neg (.div (.mul tFour tqrExpr) (.cube tOnePlusQ))
def tailKrExpr : IntervalExpr 5 :=
  .div (.mul tFour (.mul tqExpr tqrExpr)) (.cube tOnePlusQ)
def tailLambdaRExpr (terms : Nat) : IntervalExpr 5 :=
  .add
    (.add
      (.mul tailHrExpr (.sub tzmExpr tzpExpr))
      (.mul tailHExpr (.sub (tailZmSlopeExpr terms) (tailZpSlopeExpr terms))))
    (.add
      (.mul tailKrExpr (.sub (.inv tzmExpr) (.inv tzpExpr)))
      (.mul tailKExpr
        (.add
          (.neg (.div (tailZmSlopeExpr terms) (.sq tzmExpr)))
          (.div (tailZpSlopeExpr terms) (.sq tzpExpr)))))
def tailDReal (q : ℝ) : ℝ := Real.log 2 - 2 * Real.log (1 + q)
def tailAReal (r q : ℝ) : ℝ := 1 - r * tailDReal q
def tailArReal (r q qr : ℝ) : ℝ :=
  -tailDReal q + 2 * r * qr / (1 + q)
def tailInnerGReal (r q z : ℝ) : ℝ :=
  tailAReal r q * Real.log ((z - q ^ 2) / (1 - z)) -
    Real.log z - tailDReal q
def tailOuterGReal (r q z : ℝ) : ℝ :=
  tailAReal r q * Real.log ((z - q ^ 2) / (z - 1)) -
    Real.log z - tailDReal q
def tailInnerGzReal (r q z : ℝ) : ℝ :=
  tailAReal r q * (1 / (z - q ^ 2) + 1 / (1 - z)) - 1 / z
def tailOuterGzReal (r q z : ℝ) : ℝ :=
  tailAReal r q * (1 / (z - q ^ 2) - 1 / (z - 1)) - 1 / z
def tailInnerGrReal (r q qr z : ℝ) : ℝ :=
  tailArReal r q qr * Real.log ((z - q ^ 2) / (1 - z)) +
    tailAReal r q * (-2 * q * qr / (z - q ^ 2)) +
    2 * qr / (1 + q)
def tailOuterGrReal (r q qr z : ℝ) : ℝ :=
  tailArReal r q qr * Real.log ((z - q ^ 2) / (z - 1)) +
    tailAReal r q * (-2 * q * qr / (z - q ^ 2)) +
    2 * qr / (1 + q)
def tailZpSlopeReal (r q qr zp : ℝ) : ℝ :=
  -tailInnerGrReal r q qr zp / tailInnerGzReal r q zp
def tailZmSlopeReal (r q qr zm : ℝ) : ℝ :=
  -tailOuterGrReal r q qr zm / tailOuterGzReal r q zm
def tailLambdaRReal (r q qr zp zm : ℝ) : ℝ :=
  (-4 * qr / (1 + q) ^ 3) * (zm - zp) +
    (2 / (1 + q) ^ 2) *
      (tailZmSlopeReal r q qr zm - tailZpSlopeReal r q qr zp) +
    (4 * q * qr / (1 + q) ^ 3) * (zm⁻¹ - zp⁻¹) +
    (2 * q ^ 2 / (1 + q) ^ 2) *
      (-tailZmSlopeReal r q qr zm / zm ^ 2 +
        tailZpSlopeReal r q qr zp / zp ^ 2)
@[simp] theorem trExpr_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] trExpr = r := by
  simp [trExpr, evalReal]
@[simp] theorem tqExpr_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] tqExpr = q := by
  simp [tqExpr, evalReal]
@[simp] theorem tqrExpr_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] tqrExpr = qr := by
  simp [tqrExpr, evalReal]
@[simp] theorem tzpExpr_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] tzpExpr = zp := by
  simp [tzpExpr, evalReal]
@[simp] theorem tzmExpr_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] tzmExpr = zm := by
  simp [tzmExpr, evalReal]
@[simp] theorem tOnePlusQ_eval (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] tOnePlusQ = 1 + q := by
  simp [tOnePlusQ, tOne, evalReal]
@[simp] theorem tailDExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailDExpr terms) = tailDReal q := by
  simp only [tailDExpr, tailDReal, tTwo, IntervalExpr.sub, evalReal,
    tOnePlusQ_eval, Rat.cast_ofNat]
  ring
@[simp] theorem tailAExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailAExpr terms) = tailAReal r q := by
  simp only [tailAExpr, tailAReal, tOne, IntervalExpr.sub, evalReal,
    trExpr_eval, tailDExpr_eval, Rat.cast_one]
  ring
@[simp] theorem tailArExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailArExpr terms) =
      tailArReal r q qr := by
  simp only [tailArExpr, tailArReal, tTwo, IntervalExpr.div, evalReal,
    trExpr_eval, tqrExpr_eval, tOnePlusQ_eval, tailDExpr_eval,
    Rat.cast_ofNat]
  ring
@[simp] theorem tailInnerWExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailInnerWExpr terms) =
      Real.log ((zp - q ^ 2) / (1 - zp)) := by
  simp only [tailInnerWExpr, tailWExpr, tOne,
    IntervalExpr.sub, IntervalExpr.div, IntervalExpr.sq, evalReal,
    tqExpr_eval, tzpExpr_eval, Rat.cast_one]
  congr 1
  ring
@[simp] theorem tailOuterWExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailOuterWExpr terms) =
      Real.log ((zm - q ^ 2) / (zm - 1)) := by
  simp only [tailOuterWExpr, tailWExpr, tOne,
    IntervalExpr.sub, IntervalExpr.div, IntervalExpr.sq, evalReal,
    tqExpr_eval, tzmExpr_eval, Rat.cast_one]
  congr 1
  ring
@[simp] theorem tailInnerGExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailInnerGExpr terms) =
      tailInnerGReal r q zp := by
  simp only [tailInnerGExpr, tailInnerGReal, IntervalExpr.sub, evalReal,
    tailAExpr_eval, tailInnerWExpr_eval, tzpExpr_eval, tailDExpr_eval]
  ring
@[simp] theorem tailOuterGExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailOuterGExpr terms) =
      tailOuterGReal r q zm := by
  simp only [tailOuterGExpr, tailOuterGReal, IntervalExpr.sub, evalReal,
    tailAExpr_eval, tailOuterWExpr_eval, tzmExpr_eval, tailDExpr_eval]
  ring
@[simp] theorem tailInnerGzExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailInnerGzExpr terms) =
      tailInnerGzReal r q zp := by
  simp only [tailInnerGzExpr, tailInnerGzReal, tOne, IntervalExpr.sub,
    IntervalExpr.sq, evalReal, tailAExpr_eval, tqExpr_eval, tzpExpr_eval,
    Rat.cast_one]
  ring
@[simp] theorem tailOuterGzExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailOuterGzExpr terms) =
      tailOuterGzReal r q zm := by
  simp only [tailOuterGzExpr, tailOuterGzReal, tOne, IntervalExpr.sub,
    IntervalExpr.sq, evalReal, tailAExpr_eval, tqExpr_eval, tzmExpr_eval,
    Rat.cast_one]
  ring
@[simp] theorem tailInnerGrExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailInnerGrExpr terms) =
      tailInnerGrReal r q qr zp := by
  simp only [tailInnerGrExpr, tailGrExpr, tailInnerGrReal, tTwo,
    IntervalExpr.sub, IntervalExpr.div, IntervalExpr.sq, evalReal,
    tailArExpr_eval,
    tailInnerWExpr_eval, tailAExpr_eval, tqExpr_eval, tqrExpr_eval,
    tzpExpr_eval, tOnePlusQ_eval, Rat.cast_ofNat]
  ring
@[simp] theorem tailOuterGrExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailOuterGrExpr terms) =
      tailOuterGrReal r q qr zm := by
  simp only [tailOuterGrExpr, tailGrExpr, tailOuterGrReal, tTwo,
    IntervalExpr.sub, IntervalExpr.div, IntervalExpr.sq, evalReal,
    tailArExpr_eval,
    tailOuterWExpr_eval, tailAExpr_eval, tqExpr_eval, tqrExpr_eval,
    tzmExpr_eval, tOnePlusQ_eval, Rat.cast_ofNat]
  ring
@[simp] theorem tailZpSlopeExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailZpSlopeExpr terms) =
      tailZpSlopeReal r q qr zp := by
  simp only [tailZpSlopeExpr, IntervalExpr.div, evalReal,
    tailInnerGrExpr_eval, tailInnerGzExpr_eval]
  rw [tailZpSlopeReal]
  simp only [div_eq_mul_inv]
  ring
@[simp] theorem tailZmSlopeExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailZmSlopeExpr terms) =
      tailZmSlopeReal r q qr zm := by
  simp only [tailZmSlopeExpr, IntervalExpr.div, evalReal,
    tailOuterGrExpr_eval, tailOuterGzExpr_eval]
  rw [tailZmSlopeReal]
  simp only [div_eq_mul_inv]
  ring
@[simp] theorem tailLambdaRExpr_eval (terms : Nat) (r q qr zp zm : ℝ) :
    evalReal ![r, q, qr, zp, zm] (tailLambdaRExpr terms) =
      tailLambdaRReal r q qr zp zm := by
  simp only [tailLambdaRExpr, tailHExpr, tailKExpr, tailHrExpr,
    tailKrExpr, tailLambdaRReal, tTwo, tFour,
    IntervalExpr.sub, IntervalExpr.div, IntervalExpr.sq,
    IntervalExpr.cube, evalReal, tqExpr_eval, tqrExpr_eval, tzpExpr_eval,
    tzmExpr_eval, tOnePlusQ_eval, tailZpSlopeExpr_eval,
    tailZmSlopeExpr_eval, Rat.cast_ofNat]
  simp only [div_eq_mul_inv, pow_succ]
  ring
end IntervalExpr
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open Set
open IntervalExpr
namespace OneCutTailCertificate
set_option maxRecDepth 100000 in
def tailQ : Rat := 1 / 10 ^ 22
set_option maxRecDepth 100000 in
def tailQr : Rat := 1 / 10 ^ 9
set_option maxRecDepth 100000 in
def tailVars : Fin 5 → RatInterval :=
  ![⟨0, 1 / 50⟩,
    ⟨0, tailQ⟩,
    ⟨0, tailQr⟩,
    ⟨499 / 1000, 501 / 1000⟩,
    ⟨149 / 100, 15001 / 10000⟩]
set_option maxRecDepth 100000 in
def innerLowerVars : Fin 5 → RatInterval :=
  ![tailVars 0, tailVars 1, tailVars 2,
    RatInterval.point (499 / 1000), tailVars 4]
set_option maxRecDepth 100000 in
def innerUpperVars : Fin 5 → RatInterval :=
  ![tailVars 0, tailVars 1, tailVars 2,
    RatInterval.point (501 / 1000), tailVars 4]
set_option maxRecDepth 100000 in
def outerLowerVars : Fin 5 → RatInterval :=
  ![tailVars 0, tailVars 1, tailVars 2, tailVars 3,
    RatInterval.point (149 / 100)]
set_option maxRecDepth 100000 in
def outerUpperVars : Fin 5 → RatInterval :=
  ![tailVars 0, tailVars 1, tailVars 2, tailVars 3,
    RatInterval.point (15001 / 10000)]
set_option maxRecDepth 100000 in
theorem innerLower_certified :
    EvalNegative innerLowerVars (tailInnerGExpr 80) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem innerUpper_certified :
    EvalPositive innerUpperVars (tailInnerGExpr 80) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem outerLower_certified :
    EvalPositive outerLowerVars (tailOuterGExpr 80) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem outerUpper_certified :
    EvalNegative outerUpperVars (tailOuterGExpr 80) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem lambdaR_certified :
    EvalNegative tailVars (tailLambdaRExpr 80) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tailVars_ordered : ∀ i, (tailVars i).Ordered := by
  intro i
  fin_cases i <;>
    simp [tailVars, tailQ, tailQr, RatInterval.Ordered] <;> norm_num
set_option maxRecDepth 100000 in
theorem innerLowerVars_ordered : ∀ i, (innerLowerVars i).Ordered := by
  intro i
  fin_cases i
  all_goals simp [innerLowerVars, tailVars, tailQ, tailQr,
    RatInterval.Ordered, RatInterval.point]
  all_goals norm_num
set_option maxRecDepth 100000 in
theorem innerUpperVars_ordered : ∀ i, (innerUpperVars i).Ordered := by
  intro i
  fin_cases i
  all_goals simp [innerUpperVars, tailVars, tailQ, tailQr,
    RatInterval.Ordered, RatInterval.point]
  all_goals norm_num
set_option maxRecDepth 100000 in
theorem outerLowerVars_ordered : ∀ i, (outerLowerVars i).Ordered := by
  intro i
  fin_cases i
  all_goals simp [outerLowerVars, tailVars, tailQ, tailQr,
    RatInterval.Ordered, RatInterval.point]
  all_goals norm_num
set_option maxRecDepth 100000 in
theorem outerUpperVars_ordered : ∀ i, (outerUpperVars i).Ordered := by
  intro i
  fin_cases i
  all_goals simp [outerUpperVars, tailVars, tailQ, tailQr,
    RatInterval.Ordered, RatInterval.point]
  all_goals norm_num
set_option maxRecDepth 100000 in
def tailRReal (q : ℝ) : ℝ := -1 / Real.log q
set_option maxRecDepth 100000 in
def tailQrReal (q : ℝ) : ℝ := q * (Real.log q) ^ 2
set_option maxRecDepth 100000 in
theorem log_tailQ_eq :
    Real.log (tailQ : ℝ) = -22 * Real.log 10 := by
  have hcast : (tailQ : ℝ) = (1 : ℝ) / 10 ^ 22 := by
    norm_num [tailQ]
  rw [hcast]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
    (pow_ne_zero 22 (by norm_num : (10 : ℝ) ≠ 0)), Real.log_one,
    Real.log_pow]
  ring
set_option maxRecDepth 100000 in
theorem log_ten_lower : (23 / 10 : ℝ) < Real.log 10 := by
  have hcert : (23 : Rat) < 10 * logLowerRat 80 10 := by
    decide +kernel
  have hcast : (23 : ℝ) < 10 * ((logLowerRat 80 10 : Rat) : ℝ) := by
    exact_mod_cast hcert
  have hbound := logLowerRat_le_log (n := 80)
    (r := 10) (by norm_num)
  norm_num at hcast hbound ⊢
  nlinarith
set_option maxRecDepth 100000 in
theorem log_ten_upper : Real.log 10 < (3 : ℝ) := by
  have hcert : logUpperRat 80 10 < (3 : Rat) := by
    decide +kernel
  have hcast : ((logUpperRat 80 10 : Rat) : ℝ) < (3 : ℝ) := by
    exact_mod_cast hcert
  exact (log_le_logUpperRat (n := 80) (r := 10) (by norm_num)).trans_lt
    hcast
set_option maxRecDepth 100000 in
theorem log_tailQ_lt : Real.log (tailQ : ℝ) < -50 := by
  rw [log_tailQ_eq]
  nlinarith [log_ten_lower]
set_option maxRecDepth 100000 in
theorem neg_sixty_six_lt_log_tailQ :
    (-66 : ℝ) < Real.log (tailQ : ℝ) := by
  rw [log_tailQ_eq]
  nlinarith [log_ten_upper]
set_option maxRecDepth 100000 in
theorem hasDerivAt_tailQrReal {q : ℝ} (hq : 0 < q) :
    HasDerivAt tailQrReal
      (Real.log q * (Real.log q + 2)) q := by
  have hlog := Real.hasDerivAt_log hq.ne'
  have h := (hasDerivAt_id q).mul (hlog.pow 2)
  change HasDerivAt (fun x : ℝ ↦ x * (Real.log x) ^ 2)
    (Real.log q * (Real.log q + 2)) q
  convert! h using 1
  simp only [id_eq, Pi.pow_apply]
  field_simp [hq.ne']
  ring
set_option maxRecDepth 100000 in
theorem tailQrReal_le_tailQr {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    tailQrReal q ≤ (tailQr : ℝ) := by
  have hlogq : Real.log q < -50 :=
    (Real.log_le_log hq hqTail).trans_lt log_tailQ_lt
  have hmono : StrictMonoOn tailQrReal (Icc q (tailQ : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc q (tailQ : ℝ))
    · intro x hx
      have hx0 : 0 < x := hq.trans_le hx.1
      exact (hasDerivAt_tailQrReal hx0).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := hq.trans hx.1
      have hlogx : Real.log x < -50 :=
        (Real.log_le_log hx0 hx.2.le).trans_lt log_tailQ_lt
      rw [(hasDerivAt_tailQrReal hx0).deriv]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hfun : tailQrReal q ≤ tailQrReal (tailQ : ℝ) :=
    hmono.monotoneOn ⟨le_rfl, hqTail⟩ ⟨hqTail, le_rfl⟩ hqTail
  have hlog0 : Real.log (tailQ : ℝ) < 0 := log_tailQ_lt.trans (by norm_num)
  have hsquare : (Real.log (tailQ : ℝ)) ^ 2 < 66 ^ 2 := by
    nlinarith [neg_sixty_six_lt_log_tailQ]
  have hend : tailQrReal (tailQ : ℝ) ≤ (tailQr : ℝ) := by
    have hqcast : (tailQ : ℝ) = (1 : ℝ) / 10 ^ 22 := by
      norm_num [tailQ]
    have hqrcast : (tailQr : ℝ) = (1 : ℝ) / 10 ^ 9 := by
      norm_num [tailQr]
    rw [tailQrReal]
    rw [hqcast, hqrcast]
    rw [hqcast] at hsquare
    norm_num at hsquare ⊢
    nlinarith
  exact hfun.trans hend
set_option maxRecDepth 100000 in
theorem tailRReal_pos {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    0 < tailRReal q := by
  have hlog : Real.log q < -50 :=
    (Real.log_le_log hq hqTail).trans_lt log_tailQ_lt
  rw [tailRReal]
  exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
set_option maxRecDepth 100000 in
theorem tailRReal_le_fiftieth {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    tailRReal q ≤ ((1 / 50 : Rat) : ℝ) := by
  have hlog : Real.log q < -50 :=
    (Real.log_le_log hq hqTail).trans_lt log_tailQ_lt
  have hden : 0 < -Real.log q := by linarith
  rw [tailRReal]
  have heq : -1 / Real.log q = 1 / (-Real.log q) := by ring
  rw [heq, div_le_iff₀ hden]
  norm_num
  linarith
set_option maxRecDepth 100000 in
theorem tailQrReal_pos {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    0 < tailQrReal q := by
  have hlog : Real.log q < -50 :=
    (Real.log_le_log hq hqTail).trans_lt log_tailQ_lt
  rw [tailQrReal]
  exact mul_pos hq (sq_pos_of_ne_zero (by linarith))
set_option maxRecDepth 100000 in
theorem tailDReal_eq_scaledD {q : ℝ} (hq : 0 < q) :
    tailDReal q = scaledD q := by
  have hden : (1 + q) ^ 2 ≠ 0 := by positivity
  rw [tailDReal, scaledD, Real.log_div (by norm_num) hden,
    Real.log_pow]
  ring
set_option maxRecDepth 100000 in
theorem tailAReal_eq_A {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    tailAReal (tailRReal q) q = A q := by
  have hlog : Real.log q ≠ 0 := log_q_ne_zero hq hq1
  rw [tailAReal, tailRReal, tailDReal_eq_scaledD hq,
    scaledD_eq_log_H_sub_log_q hq, A]
  field_simp [hlog]
  ring
set_option maxRecDepth 100000 in
theorem Hprime_div_H_eq {q : ℝ} (hq : 0 < q) :
    Hprime q / H q = 1 / q - 2 / (1 + q) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hq1 : 1 + q ≠ 0 := by linarith
  rw [Hprime, H]
  field_simp [hq0, hq1]
  ring
set_option maxRecDepth 100000 in
theorem tailArReal_eq_Aprime_mul {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailArReal (tailRReal q) q (tailQrReal q) =
      Aprime q * tailQrReal q := by
  have hlog : Real.log q ≠ 0 := log_q_ne_zero hq hq1
  have hq0 : q ≠ 0 := hq.ne'
  have hqOne : 1 + q ≠ 0 := by linarith
  rw [tailArReal, tailRReal, tailQrReal, tailDReal_eq_scaledD hq,
    scaledD_eq_log_H_sub_log_q hq, Aprime, Hprime_div_H_eq hq]
  field_simp [hlog, hq0, hqOne]
  ring
set_option maxRecDepth 100000 in
theorem tailInnerGReal_eq_scaledInnerResidual {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailInnerGReal (tailRReal q) q z = scaledInnerResidual (q, z) := by
  rw [tailInnerGReal, scaledInnerResidual, tailAReal_eq_A hq hq1,
    tailDReal_eq_scaledD hq]
set_option maxRecDepth 100000 in
theorem tailOuterGReal_eq_scaledOuterResidual {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailOuterGReal (tailRReal q) q z = scaledOuterResidual (q, z) := by
  rw [tailOuterGReal, scaledOuterResidual, tailAReal_eq_A hq hq1,
    tailDReal_eq_scaledD hq]
set_option maxRecDepth 100000 in
theorem tailInnerGzReal_eq_scaledInnerPartialZ {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailInnerGzReal (tailRReal q) q z = scaledInnerPartialZ q z := by
  rw [tailInnerGzReal, scaledInnerPartialZ, tailAReal_eq_A hq hq1]
set_option maxRecDepth 100000 in
theorem tailOuterGzReal_eq_scaledOuterPartialZ {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailOuterGzReal (tailRReal q) q z = scaledOuterPartialZ q z := by
  rw [tailOuterGzReal, scaledOuterPartialZ, tailAReal_eq_A hq hq1]
set_option maxRecDepth 100000 in
theorem tailInnerGrReal_eq_scaledInnerPartialQ_mul {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailInnerGrReal (tailRReal q) q (tailQrReal q) z =
      scaledInnerPartialQ q z * tailQrReal q := by
  rw [tailInnerGrReal, scaledInnerPartialQ,
    tailArReal_eq_Aprime_mul hq hq1, tailAReal_eq_A hq hq1,
    scaledDprime]
  ring
set_option maxRecDepth 100000 in
theorem tailOuterGrReal_eq_scaledOuterPartialQ_mul {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailOuterGrReal (tailRReal q) q (tailQrReal q) z =
      scaledOuterPartialQ q z * tailQrReal q := by
  rw [tailOuterGrReal, scaledOuterPartialQ,
    tailArReal_eq_Aprime_mul hq hq1, tailAReal_eq_A hq hq1,
    scaledDprime]
  ring
set_option maxRecDepth 100000 in
theorem tailZpSlopeReal_eq_scaled_mul {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailZpSlopeReal (tailRReal q) q (tailQrReal q) z =
      scaledZPlusSlopeAt q z * tailQrReal q := by
  rw [tailZpSlopeReal, scaledZPlusSlopeAt,
    tailInnerGrReal_eq_scaledInnerPartialQ_mul hq hq1,
    tailInnerGzReal_eq_scaledInnerPartialZ hq hq1]
  ring
set_option maxRecDepth 100000 in
theorem tailZmSlopeReal_eq_scaled_mul {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailZmSlopeReal (tailRReal q) q (tailQrReal q) z =
      scaledZMinusSlopeAt q z * tailQrReal q := by
  rw [tailZmSlopeReal, scaledZMinusSlopeAt,
    tailOuterGrReal_eq_scaledOuterPartialQ_mul hq hq1,
    tailOuterGzReal_eq_scaledOuterPartialZ hq hq1]
  ring
set_option maxRecDepth 100000 in
theorem tailLambdaRReal_eq_scaled_mul {q zp zm : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    tailLambdaRReal (tailRReal q) q (tailQrReal q) zp zm =
      scaledLambdaDerivativeAt q zp zm * tailQrReal q := by
  rw [tailLambdaRReal, scaledLambdaDerivativeAt,
    tailZpSlopeReal_eq_scaled_mul hq hq1,
    tailZmSlopeReal_eq_scaled_mul hq hq1, scaledHprime, scaledH,
    scaledKprime, scaledK]
  ring
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
open Set
open IntervalExpr
namespace OneCutTailCertificate
theorem tailQ_lt_one : (tailQ : ℝ) < 1 := by
  norm_num [tailQ]
theorem tailQ_lt_qSoft : (tailQ : ℝ) < qSoft := by
  have hrat : (tailQ : ℝ) < (qSoftLowerRat : ℝ) := by
    norm_num [tailQ, qSoftLowerRat]
  exact hrat.trans qSoftLower_lt_qSoft
theorem tailVars_contains {q zp zm : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ))
    (hzp : zp ∈ Icc ((499 / 1000 : Rat) : ℝ)
      ((501 / 1000 : Rat) : ℝ))
    (hzm : zm ∈ Icc ((149 / 100 : Rat) : ℝ)
      ((15001 / 10000 : Rat) : ℝ)) :
    ∀ i, (tailVars i).Contains
      (![tailRReal q, q, tailQrReal q, zp, zm] i) := by
  intro i
  fin_cases i
  all_goals dsimp [tailVars, RatInterval.Contains]
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailRReal_pos hq hqTail).le,
      tailRReal_le_fiftieth hq hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using! hq.le, hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailQrReal_pos hq hqTail).le,
      tailQrReal_le_tailQr hq hqTail⟩
  · exact hzp
  · exact hzm
private theorem innerLowerVars_contains {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    ∀ i, (innerLowerVars i).Contains
      (![tailRReal q, q, tailQrReal q, ((499 / 1000 : Rat) : ℝ),
        ((149 / 100 : Rat) : ℝ)] i) := by
  intro i
  fin_cases i
  all_goals dsimp [innerLowerVars, tailVars, RatInterval.Contains,
    RatInterval.point]
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailRReal_pos hq hqTail).le,
      tailRReal_le_fiftieth hq hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using! hq.le, hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailQrReal_pos hq hqTail).le,
      tailQrReal_le_tailQr hq hqTail⟩
  · exact ⟨le_rfl, le_rfl⟩
  · norm_num
private theorem innerUpperVars_contains {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    ∀ i, (innerUpperVars i).Contains
      (![tailRReal q, q, tailQrReal q, ((501 / 1000 : Rat) : ℝ),
        ((149 / 100 : Rat) : ℝ)] i) := by
  intro i
  fin_cases i
  all_goals dsimp [innerUpperVars, tailVars, RatInterval.Contains,
    RatInterval.point]
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailRReal_pos hq hqTail).le,
      tailRReal_le_fiftieth hq hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using! hq.le, hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailQrReal_pos hq hqTail).le,
      tailQrReal_le_tailQr hq hqTail⟩
  · exact ⟨le_rfl, le_rfl⟩
  · norm_num
private theorem outerLowerVars_contains {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    ∀ i, (outerLowerVars i).Contains
      (![tailRReal q, q, tailQrReal q, ((499 / 1000 : Rat) : ℝ),
        ((149 / 100 : Rat) : ℝ)] i) := by
  intro i
  fin_cases i
  all_goals dsimp [outerLowerVars, tailVars, RatInterval.Contains,
    RatInterval.point]
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailRReal_pos hq hqTail).le,
      tailRReal_le_fiftieth hq hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using! hq.le, hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailQrReal_pos hq hqTail).le,
      tailQrReal_le_tailQr hq hqTail⟩
  · norm_num
  · exact ⟨le_rfl, le_rfl⟩
private theorem outerUpperVars_contains {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    ∀ i, (outerUpperVars i).Contains
      (![tailRReal q, q, tailQrReal q, ((499 / 1000 : Rat) : ℝ),
        ((15001 / 10000 : Rat) : ℝ)] i) := by
  intro i
  fin_cases i
  all_goals dsimp [outerUpperVars, tailVars, RatInterval.Contains,
    RatInterval.point]
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailRReal_pos hq hqTail).le,
      tailRReal_le_fiftieth hq hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using! hq.le, hqTail⟩
  · exact ⟨by simpa only [Rat.cast_zero] using!
        (tailQrReal_pos hq hqTail).le,
      tailQrReal_le_tailQr hq hqTail⟩
  · norm_num
  · exact ⟨le_rfl, le_rfl⟩
theorem scaledRoots_mem_tail_box {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    zPlus q ∈ Ioo ((499 / 1000 : Rat) : ℝ)
        ((501 / 1000 : Rat) : ℝ) ∧
      zMinus q ∈ Ioo ((149 / 100 : Rat) : ℝ)
        ((15001 / 10000 : Rat) : ℝ) := by
  have hq1 : q < 1 := hqTail.trans_lt tailQ_lt_one
  have hqs : q < qSoft := hqTail.trans_lt tailQ_lt_qSoft
  have hpLoTail := evalNegative_sound innerLowerVars_ordered
    (innerLowerVars_contains hq hqTail) innerLower_certified
  have hpHiTail := evalPositive_sound innerUpperVars_ordered
    (innerUpperVars_contains hq hqTail) innerUpper_certified
  have hmLoTail := evalPositive_sound outerLowerVars_ordered
    (outerLowerVars_contains hq hqTail) outerLower_certified
  have hmHiTail := evalNegative_sound outerUpperVars_ordered
    (outerUpperVars_contains hq hqTail) outerUpper_certified
  rw [tailInnerGExpr_eval,
    tailInnerGReal_eq_scaledInnerResidual hq hq1] at hpLoTail hpHiTail
  rw [tailOuterGExpr_eval,
    tailOuterGReal_eq_scaledOuterResidual hq hq1] at hmLoTail hmHiTail
  apply scaledRoots_mem_Ioo_of_endpoint_signs hq hqs
  · exact hqTail.trans_lt (by norm_num [tailQ])
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact hpLoTail
  · exact hpHiTail
  · exact hmLoTail
  · exact hmHiTail
theorem lambdaDerivativeFormula_neg_of_le_tailQ {q : ℝ}
    (hq : 0 < q) (hqTail : q ≤ (tailQ : ℝ)) :
    LambdaDerivativeFormula q < 0 := by
  have hq1 : q < 1 := hqTail.trans_lt tailQ_lt_one
  have hqs : q < qSoft := hqTail.trans_lt tailQ_lt_qSoft
  have hroots := scaledRoots_mem_tail_box hq hqTail
  have hcontains := tailVars_contains hq hqTail
    ⟨hroots.1.1.le, hroots.1.2.le⟩
    ⟨hroots.2.1.le, hroots.2.2.le⟩
  have htail := evalNegative_sound tailVars_ordered hcontains
    lambdaR_certified
  rw [tailLambdaRExpr_eval,
    tailLambdaRReal_eq_scaled_mul hq hq1] at htail
  have hspeed := tailQrReal_pos hq hqTail
  have hscaled :
      scaledLambdaDerivativeAt q (zPlus q) (zMinus q) < 0 := by
    by_contra hn
    have hnonneg :
        0 ≤ scaledLambdaDerivativeAt q (zPlus q) (zMinus q) :=
      le_of_not_gt hn
    have := mul_nonneg hnonneg hspeed.le
    linarith
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact hscaled
end OneCutTailCertificate
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
open IntervalExpr
namespace OneCutTailCertificate
def EvalInside {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) : Prop :=
  match evalInterval X e with
  | none => False
  | some I => target.lo ≤ I.lo ∧ I.hi ≤ target.hi
instance instDecidableEvalInside {n : Nat} (X : Fin n → RatInterval)
    (e : IntervalExpr n) (target : RatInterval) :
    Decidable (EvalInside X e target) := by
  unfold EvalInside
  split <;> infer_instance
theorem evalInside_sound {n : Nat} {X : Fin n → RatInterval}
    {x : Fin n → ℝ} {e : IntervalExpr n} {target : RatInterval}
    (hordered : ∀ i, (X i).Ordered)
    (hcontains : ∀ i, (X i).Contains (x i))
    (hcert : EvalInside X e target) :
    target.Contains (evalReal x e) := by
  cases h : evalInterval X e with
  | none => simp [EvalInside, h] at hcert
  | some I =>
      have hinside : target.lo ≤ I.lo ∧ I.hi ≤ target.hi := by
        simpa [EvalInside, h] using! hcert
      have hsound := (evalInterval_sound hordered hcontains e I h).2
      have hlo : (target.lo : ℝ) ≤ (I.lo : ℝ) := by
        exact_mod_cast hinside.1
      have hhi : (I.hi : ℝ) ≤ (target.hi : ℝ) := by
        exact_mod_cast hinside.2
      exact ⟨hlo.trans hsound.1, hsound.2.trans hhi⟩
def tailQOnlyExpr : IntervalExpr 1 := .var 0
def tailRFromQExpr (terms shift : Nat) : IntervalExpr 1 :=
  .neg (.inv (.log2Shift terms shift tailQOnlyExpr))
def tailQrFromQExpr (terms shift : Nat) : IntervalExpr 1 :=
  .mul tailQOnlyExpr
    (.sq (.log2Shift terms shift tailQOnlyExpr))
@[simp] theorem tailQOnlyExpr_eval (q : ℝ) :
    evalReal ![q] tailQOnlyExpr = q := by
  simp [tailQOnlyExpr, evalReal]
@[simp] theorem tailRFromQExpr_eval (terms shift : Nat) (q : ℝ) :
    evalReal ![q] (tailRFromQExpr terms shift) = tailRReal q := by
  simp only [tailRFromQExpr, evalReal, tailQOnlyExpr_eval]
  rw [tailRReal]
  ring
@[simp] theorem tailQrFromQExpr_eval (terms shift : Nat) (q : ℝ) :
    evalReal ![q] (tailQrFromQExpr terms shift) = tailQrReal q := by
  simp only [tailQrFromQExpr, IntervalExpr.sq, evalReal,
    tailQOnlyExpr_eval]
  rw [tailQrReal]
  ring
structure TailQBox where
  shift : Nat
  q : RatInterval
  r : RatInterval
  qr : RatInterval
  zp : RatInterval
  zm : RatInterval
deriving DecidableEq, Repr
namespace TailQBox
def qVars (B : TailQBox) : Fin 1 → RatInterval := ![B.q]
def vars (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.qr, B.zp, B.zm]
def innerLowerVars (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.qr, RatInterval.point B.zp.lo, B.zm]
def innerUpperVars (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.qr, RatInterval.point B.zp.hi, B.zm]
def outerLowerVars (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.qr, B.zp, RatInterval.point B.zm.lo]
def outerUpperVars (B : TailQBox) : Fin 5 → RatInterval :=
  ![B.r, B.q, B.qr, B.zp, RatInterval.point B.zm.hi]
def BaseCertified (terms : Nat) (B : TailQBox) : Prop :=
  B.q.Ordered ∧ B.r.Ordered ∧ B.qr.Ordered ∧
  B.zp.Ordered ∧ B.zm.Ordered ∧
  0 < B.q.lo ∧ B.q.hi < qSoftLowerRat ∧
  B.q.hi < B.zp.lo ∧ B.zp.lo < B.zp.hi ∧ B.zp.hi < 1 ∧
  1 < B.zm.lo ∧ B.zm.lo < B.zm.hi ∧
  EvalInside B.qVars (tailRFromQExpr terms B.shift) B.r ∧
  EvalInside B.qVars (tailQrFromQExpr terms B.shift) B.qr ∧
  EvalNegative B.innerLowerVars (tailInnerGExpr terms) ∧
  EvalPositive B.innerUpperVars (tailInnerGExpr terms) ∧
  EvalPositive B.outerLowerVars (tailOuterGExpr terms) ∧
  EvalNegative B.outerUpperVars (tailOuterGExpr terms)
def NegativeCertified (terms : Nat) (B : TailQBox) : Prop :=
  B.BaseCertified terms ∧ EvalNegative B.vars (tailLambdaRExpr terms)
def PositiveCertified (terms : Nat) (B : TailQBox) : Prop :=
  B.BaseCertified terms ∧ EvalPositive B.vars (tailLambdaRExpr terms)
instance instDecidableBaseCertified (terms : Nat) (B : TailQBox) :
    Decidable (B.BaseCertified terms) := by
  unfold BaseCertified RatInterval.Ordered
  infer_instance
instance instDecidableNegativeCertified (terms : Nat) (B : TailQBox) :
    Decidable (B.NegativeCertified terms) := by
  unfold NegativeCertified
  infer_instance
instance instDecidablePositiveCertified (terms : Nat) (B : TailQBox) :
    Decidable (B.PositiveCertified terms) := by
  unfold PositiveCertified
  infer_instance
private theorem base_parts {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) :
    B.q.Ordered ∧ B.r.Ordered ∧ B.qr.Ordered ∧
      B.zp.Ordered ∧ B.zm.Ordered ∧
      0 < B.q.lo ∧ B.q.hi < qSoftLowerRat ∧
      B.q.hi < B.zp.lo ∧ B.zp.lo < B.zp.hi ∧ B.zp.hi < 1 ∧
      1 < B.zm.lo ∧ B.zm.lo < B.zm.hi ∧
      EvalInside B.qVars (tailRFromQExpr terms B.shift) B.r ∧
      EvalInside B.qVars (tailQrFromQExpr terms B.shift) B.qr ∧
      EvalNegative B.innerLowerVars (tailInnerGExpr terms) ∧
      EvalPositive B.innerUpperVars (tailInnerGExpr terms) ∧
      EvalPositive B.outerLowerVars (tailOuterGExpr terms) ∧
      EvalNegative B.outerUpperVars (tailOuterGExpr terms) := hB
theorem qVars_ordered {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) : ∀ i, (B.qVars i).Ordered := by
  intro i
  fin_cases i
  exact hB.1
theorem qVars_contains {B : TailQBox} {q : ℝ}
    (hqB : B.q.Contains q) :
    ∀ i, (B.qVars i).Contains (![q] i) := by
  intro i
  fin_cases i
  exact hqB
theorem derived_contains {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    B.r.Contains (tailRReal q) ∧ B.qr.Contains (tailQrReal q) := by
  have hr := evalInside_sound (B.qVars_ordered hB)
    (B.qVars_contains hqB) (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqr := evalInside_sound (B.qVars_ordered hB)
    (B.qVars_contains hqB) (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [tailRFromQExpr_eval] at hr
  rw [tailQrFromQExpr_eval] at hqr
  exact ⟨hr, hqr⟩
theorem vars_ordered {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) : ∀ i, (B.vars i).Ordered := by
  intro i
  fin_cases i
  · exact hB.2.1
  · exact hB.1
  · exact hB.2.2.1
  · exact hB.2.2.2.1
  · exact hB.2.2.2.2.1
private theorem endpointVars_ordered {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) :
    (∀ i, (B.innerLowerVars i).Ordered) ∧
      (∀ i, (B.innerUpperVars i).Ordered) ∧
      (∀ i, (B.outerLowerVars i).Ordered) ∧
      (∀ i, (B.outerUpperVars i).Ordered) := by
  constructor
  · intro i
    fin_cases i
    · exact hB.2.1
    · exact hB.1
    · exact hB.2.2.1
    · exact RatInterval.point_ordered _
    · exact hB.2.2.2.2.1
  constructor
  · intro i
    fin_cases i
    · exact hB.2.1
    · exact hB.1
    · exact hB.2.2.1
    · exact RatInterval.point_ordered _
    · exact hB.2.2.2.2.1
  constructor
  · intro i
    fin_cases i
    · exact hB.2.1
    · exact hB.1
    · exact hB.2.2.1
    · exact hB.2.2.2.1
    · exact RatInterval.point_ordered _
  · intro i
    fin_cases i
    · exact hB.2.1
    · exact hB.1
    · exact hB.2.2.1
    · exact hB.2.2.2.1
    · exact RatInterval.point_ordered _
private theorem innerLowerVars_contains {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.innerLowerVars i).Contains
      (![tailRReal q, q, tailQrReal q, (B.zp.lo : ℝ),
        (B.zm.lo : ℝ)] i) := by
  have hd := B.derived_contains hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact hd.2
  · simpa [innerLowerVars] using! RatInterval.point_contains B.zp.lo
  · have hz : B.zm.Contains (B.zm.lo : ℝ) :=
      ⟨le_rfl, by
        exact_mod_cast (hB.2.2.2.2.2.2.2.2.2.2.2.1).le⟩
    simpa [innerLowerVars] using! hz
private theorem innerUpperVars_contains {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.innerUpperVars i).Contains
      (![tailRReal q, q, tailQrReal q, (B.zp.hi : ℝ),
        (B.zm.lo : ℝ)] i) := by
  have hd := B.derived_contains hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact hd.2
  · simpa [innerUpperVars] using! RatInterval.point_contains B.zp.hi
  · have hz : B.zm.Contains (B.zm.lo : ℝ) :=
      ⟨le_rfl, by
        exact_mod_cast (hB.2.2.2.2.2.2.2.2.2.2.2.1).le⟩
    simpa [innerUpperVars] using! hz
private theorem outerLowerVars_contains {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.outerLowerVars i).Contains
      (![tailRReal q, q, tailQrReal q, (B.zp.lo : ℝ),
        (B.zm.lo : ℝ)] i) := by
  have hd := B.derived_contains hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact hd.2
  · have hz : B.zp.Contains (B.zp.lo : ℝ) :=
      ⟨le_rfl, by exact_mod_cast (hB.2.2.2.2.2.2.2.2.1).le⟩
    simpa [outerLowerVars] using! hz
  · simpa [outerLowerVars] using! RatInterval.point_contains B.zm.lo
private theorem outerUpperVars_contains {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.outerUpperVars i).Contains
      (![tailRReal q, q, tailQrReal q, (B.zp.lo : ℝ),
        (B.zm.hi : ℝ)] i) := by
  have hd := B.derived_contains hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact hd.2
  · have hz : B.zp.Contains (B.zp.lo : ℝ) :=
      ⟨le_rfl, by exact_mod_cast (hB.2.2.2.2.2.2.2.2.1).le⟩
    simpa [outerUpperVars] using! hz
  · simpa [outerUpperVars] using! RatInterval.point_contains B.zm.hi
theorem roots_mem {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    zPlus q ∈ Ioo (B.zp.lo : ℝ) (B.zp.hi : ℝ) ∧
      zMinus q ∈ Ioo (B.zm.lo : ℝ) (B.zm.hi : ℝ) := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hqsoftRat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.1
  have hqs : q < qSoft := hqB.2.trans_lt
    (hqsoftRat.trans qSoftLower_lt_qSoft)
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have horders := endpointVars_ordered hB
  have hpLoTail := evalNegative_sound horders.1
    (innerLowerVars_contains hB hqB)
    (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpHiTail := evalPositive_sound horders.2.1
    (innerUpperVars_contains hB hqB)
    (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmLoTail := evalPositive_sound horders.2.2.1
    (outerLowerVars_contains hB hqB)
    (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmHiTail := evalNegative_sound horders.2.2.2
    (outerUpperVars_contains hB hqB)
    (base_parts hB).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [tailInnerGExpr_eval,
    tailInnerGReal_eq_scaledInnerResidual hq hq1] at hpLoTail hpHiTail
  rw [tailOuterGExpr_eval,
    tailOuterGReal_eq_scaledOuterResidual hq hq1] at hmLoTail hmHiTail
  have hqzp : q < (B.zp.lo : ℝ) := hqB.2.trans_lt (by
    exact_mod_cast hB.2.2.2.2.2.2.2.1)
  have hzp : (B.zp.lo : ℝ) < (B.zp.hi : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.1
  have hzp1 : (B.zp.hi : ℝ) < 1 := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.1
  have h1zm : (1 : ℝ) < (B.zm.lo : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.2.1
  have hzm : (B.zm.lo : ℝ) < (B.zm.hi : ℝ) := by
    exact_mod_cast hB.2.2.2.2.2.2.2.2.2.2.2.1
  exact scaledRoots_mem_Ioo_of_endpoint_signs hq hqs hqzp hzp hzp1
    h1zm hzm hpLoTail hpHiTail hmLoTail hmHiTail
theorem vars_contains_roots {terms : Nat} {B : TailQBox}
    (hB : B.BaseCertified terms) {q : ℝ} (hqB : B.q.Contains q) :
    ∀ i, (B.vars i).Contains
      (![tailRReal q, q, tailQrReal q, zPlus q, zMinus q] i) := by
  have hd := B.derived_contains hB hqB
  have hr := B.roots_mem hB hqB
  intro i
  fin_cases i
  · exact hd.1
  · exact hqB
  · exact hd.2
  · exact ⟨hr.1.1.le, hr.1.2.le⟩
  · exact ⟨hr.2.1.le, hr.2.2.le⟩
theorem lambdaDerivativeFormula_neg_of_certified {terms : Nat}
    {B : TailQBox} (hB : B.NegativeCertified terms) {q : ℝ}
    (hqB : B.q.Contains q) : LambdaDerivativeFormula q < 0 := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hqsoftRat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.2.2.1
  have hqs : q < qSoft := hqB.2.trans_lt
    (hqsoftRat.trans qSoftLower_lt_qSoft)
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have htail := evalNegative_sound (B.vars_ordered hB.1)
    (B.vars_contains_roots hB.1 hqB) hB.2
  rw [tailLambdaRExpr_eval,
    tailLambdaRReal_eq_scaled_mul hq hq1] at htail
  have hspeed : 0 < tailQrReal q := by
    rw [tailQrReal]
    exact mul_pos hq (sq_pos_of_ne_zero (log_q_ne_zero hq hq1))
  have hscaled : scaledLambdaDerivativeAt q (zPlus q) (zMinus q) < 0 := by
    by_contra hn
    have := mul_nonneg (le_of_not_gt hn) hspeed.le
    linarith
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact hscaled
theorem lambdaDerivativeFormula_pos_of_certified {terms : Nat}
    {B : TailQBox} (hB : B.PositiveCertified terms) {q : ℝ}
    (hqB : B.q.Contains q) : 0 < LambdaDerivativeFormula q := by
  have hqlo : (0 : ℝ) < (B.q.lo : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.2.1
  have hq : 0 < q := hqlo.trans_le hqB.1
  have hqsoftRat : (B.q.hi : ℝ) < (qSoftLowerRat : ℝ) := by
    exact_mod_cast hB.1.2.2.2.2.2.2.1
  have hqs : q < qSoft := hqB.2.trans_lt
    (hqsoftRat.trans qSoftLower_lt_qSoft)
  have hq1 : q < 1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have htail := evalPositive_sound (B.vars_ordered hB.1)
    (B.vars_contains_roots hB.1 hqB) hB.2
  rw [tailLambdaRExpr_eval,
    tailLambdaRReal_eq_scaled_mul hq hq1] at htail
  have hspeed : 0 < tailQrReal q := by
    rw [tailQrReal]
    exact mul_pos hq (sq_pos_of_ne_zero (log_q_ne_zero hq hq1))
  have hscaled : 0 < scaledLambdaDerivativeAt q (zPlus q) (zMinus q) := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hspeed.le
    linarith
  rw [LambdaDerivativeFormula_eq_scaled hq hqs,
    scaledLambdaDerivativeFormula_eq_at]
  exact hscaled
end TailQBox
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace TailQBox
def NegativeCoverCertified (terms : Nat) (finish : Rat) :
    Rat → List TailQBox → Prop
  | _, [] => False
  | start, [B] =>
      B.q.lo ≤ start ∧ B.NegativeCertified terms ∧ finish ≤ B.q.hi
  | start, B :: B' :: Bs =>
      B.q.lo ≤ start ∧ B.NegativeCertified terms ∧
        NegativeCoverCertified terms finish B.q.hi (B' :: Bs)
def PositiveCoverCertified (terms : Nat) (finish : Rat) :
    Rat → List TailQBox → Prop
  | _, [] => False
  | start, [B] =>
      B.q.lo ≤ start ∧ B.PositiveCertified terms ∧ finish ≤ B.q.hi
  | start, B :: B' :: Bs =>
      B.q.lo ≤ start ∧ B.PositiveCertified terms ∧
        PositiveCoverCertified terms finish B.q.hi (B' :: Bs)
instance instDecidableNegativeCoverCertified (terms : Nat)
    (finish start : Rat) (boxes : List TailQBox) :
    Decidable (NegativeCoverCertified terms finish start boxes) := by
  induction boxes generalizing start with
  | nil => unfold NegativeCoverCertified; infer_instance
  | cons B Bs ih =>
      cases Bs with
      | nil => unfold NegativeCoverCertified; infer_instance
      | cons B' Bs =>
          unfold NegativeCoverCertified
          letI := ih B.q.hi
          infer_instance
instance instDecidablePositiveCoverCertified (terms : Nat)
    (finish start : Rat) (boxes : List TailQBox) :
    Decidable (PositiveCoverCertified terms finish start boxes) := by
  induction boxes generalizing start with
  | nil => unfold PositiveCoverCertified; infer_instance
  | cons B Bs ih =>
      cases Bs with
      | nil => unfold PositiveCoverCertified; infer_instance
      | cons B' Bs =>
          unfold PositiveCoverCertified
          letI := ih B.q.hi
          infer_instance
theorem derivative_negative_of_cover {terms : Nat}
    {finish start : Rat} {boxes : List TailQBox}
    (hcover : NegativeCoverCertified terms finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ)) :
    LambdaDerivativeFormula q < 0 := by
  induction boxes generalizing start with
  | nil =>
      simp only [NegativeCoverCertified] at hcover
  | cons B Bs ih =>
      cases Bs with
      | nil =>
        simp only [NegativeCoverCertified] at hcover
        apply B.lambdaDerivativeFormula_neg_of_certified hcover.2.1
        constructor
        · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
            exact_mod_cast hcover.1
          exact hlo.trans hq.1
        · exact hq.2.trans (by exact_mod_cast hcover.2.2)
      | cons B' Bs =>
        simp only [NegativeCoverCertified] at hcover
        by_cases hqhi : q ≤ (B.q.hi : ℝ)
        · apply B.lambdaDerivativeFormula_neg_of_certified hcover.2.1
          constructor
          · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
              exact_mod_cast hcover.1
            exact hlo.trans hq.1
          · exact hqhi
        · exact ih hcover.2.2 ⟨(lt_of_not_ge hqhi).le, hq.2⟩
theorem derivative_positive_of_cover {terms : Nat}
    {finish start : Rat} {boxes : List TailQBox}
    (hcover : PositiveCoverCertified terms finish start boxes)
    {q : ℝ} (hq : (start : ℝ) ≤ q ∧ q ≤ (finish : ℝ)) :
    0 < LambdaDerivativeFormula q := by
  induction boxes generalizing start with
  | nil =>
      simp only [PositiveCoverCertified] at hcover
  | cons B Bs ih =>
      cases Bs with
      | nil =>
        simp only [PositiveCoverCertified] at hcover
        apply B.lambdaDerivativeFormula_pos_of_certified hcover.2.1
        constructor
        · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
            exact_mod_cast hcover.1
          exact hlo.trans hq.1
        · exact hq.2.trans (by exact_mod_cast hcover.2.2)
      | cons B' Bs =>
        simp only [PositiveCoverCertified] at hcover
        by_cases hqhi : q ≤ (B.q.hi : ℝ)
        · apply B.lambdaDerivativeFormula_pos_of_certified hcover.2.1
          constructor
          · have hlo : (B.q.lo : ℝ) ≤ (start : ℝ) := by
              exact_mod_cast hcover.1
            exact hlo.trans hq.1
          · exact hqhi
        · exact ih hcover.2.2 ⟨(lt_of_not_ge hqhi).le, hq.2⟩
end TailQBox
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxRecDepth 100000 in
def mkTail (shift : Nat) (qlo qhi rlo rhi qrlo qrhi zplo zphi zmlo zmhi : Rat) : TailQBox :=
  ⟨shift, ⟨qlo, qhi⟩, ⟨rlo, rhi⟩, ⟨qrlo, qrhi⟩, ⟨zplo, zphi⟩, ⟨zmlo, zmhi⟩⟩
set_option maxRecDepth 100000 in
def negativeBoxes : List TailQBox := [
  mkTail 72 (1/10000000000000000000000) (623/1000000000000000000000000) (98703291341647/5000000000000000) (51200659863677/2500000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (466309/312500) (186559/125000),
  mkTail 69 (623/1000000000000000000000000) (3413/1000000000000000000000000) (204802639454703/10000000000000000) (212193958009569/10000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (1864883/1250000) (7460947/5000000),
  mkTail 67 (3413/1000000000000000000000000) (3337/200000000000000000000000) (53048489502391/2500000000000000) (219588252155621/10000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14916239/10000000) (1491907/1000000),
  mkTail 65 (3337/200000000000000000000000) (18387/250000000000000000000000) (6862132879863/312500000000000) (226982042211811/10000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14913413/10000000) (2983249/2000000),
  mkTail 63 (18387/250000000000000000000000) (295241/1000000000000000000000000) (113491021105903/5000000000000000) (234375943101859/10000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14910587/10000000) (745671/500000),
  mkTail 61 (295241/1000000000000000000000000) (544291/500000000000000000000000) (117187971550927/5000000000000000) (241769818461189/10000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14907761/10000000) (7455297/5000000),
  mkTail 59 (544291/500000000000000000000000) (3714609/1000000000000000000000000) (236103338341/9765625000000) (124581846481953/5000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (7452467/5000000) (14907767/10000000),
  mkTail 57 (3714609/1000000000000000000000000) (590487/50000000000000000000000) (249163692963901/10000000000000000) (32069695764097/1250000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (3725527/2500000) (14904941/10000000),
  mkTail 55 (590487/50000000000000000000000) (17595229/500000000000000000000000) (256557566112771/10000000000000000) (131975719492473/5000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (186241/125000) (7451057/5000000),
  mkTail 54 (17595229/500000000000000000000000) (9880239/100000000000000000000000) (263951438984941/10000000000000000) (67836327986967/2500000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14896453/10000000) (14899287/10000000),
  mkTail 52 (9880239/100000000000000000000000) (262617939/1000000000000000000000000) (271345311947863/10000000000000000) (55747836966523/2000000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (119149/80000) (14896459/10000000),
  mkTail 51 (262617939/1000000000000000000000000) (663650841/1000000000000000000000000) (27873918483261/1000000000000000) (11445322310291/400000000000000) (0/1) (3/1000000000000) (4999997/10000000) (2500001/5000000) (14890797/10000000) (14893631/10000000),
  mkTail 50 (663650841/1000000000000000000000000) (80027887/50000000000000000000000) (28613305775727/1000000000000000) (73381732670363/2500000000000000) (0/1) (1/250000000000) (4999997/10000000) (2500001/5000000) (465249/312500) (14890803/10000000),
  mkTail 49 (80027887/50000000000000000000000) (924175901/250000000000000000000000) (293526930681447/10000000000000000) (300920803604211/10000000000000000) (0/1) (7/1000000000000) (4999997/10000000) (2500001/5000000) (14885139/10000000) (7443987/5000000),
  mkTail 47 (924175901/250000000000000000000000) (4101013849/500000000000000000000000) (150460401802103/5000000000000000) (240870841037/7812500000000) (1/1000000000000) (3/250000000000) (4999997/10000000) (2500001/5000000) (1488231/1000000) (2977029/2000000),
  mkTail 46 (4101013849/500000000000000000000000) (17531385747/1000000000000000000000000) (61662935305471/2000000000000000) (31570854945027/1000000000000000) (3/500000000000) (21/1000000000000) (4999997/10000000) (2500001/5000000) (371987/250000) (3720579/2500000),
  mkTail 45 (17531385747/1000000000000000000000000) (36192003967/1000000000000000000000000) (63141709890053/2000000000000000) (323102422373431/10000000000000000) (7/500000000000) (39/1000000000000) (4999997/10000000) (2500001/5000000) (297533/200000) (14879487/10000000),
  mkTail 44 (36192003967/1000000000000000000000000) (72330879823/1000000000000000000000000) (161551211186713/5000000000000000) (330496295296433/10000000000000000) (31/1000000000000) (9/125000000000) (4999997/10000000) (2500001/5000000) (743691/500000) (14876657/10000000),
  mkTail 43 (72330879823/1000000000000000000000000) (2191261883/15625000000000000000000) (82624073824107/2500000000000000) (337890168219431/10000000000000000) (61/1000000000000) (131/1000000000000) (4999997/10000000) (2500001/5000000) (14870989/10000000) (7436913/5000000),
  mkTail 42 (2191261883/15625000000000000000000) (52861516353/200000000000000000000000) (168945084109713/5000000000000000) (345284041142371/10000000000000000) (23/200000000000) (117/500000000000) (4999997/10000000) (2500001/5000000) (7434079/5000000) (2974199/2000000),
  mkTail 41 (52861516353/200000000000000000000000) (60633747233/125000000000000000000000) (172642020571183/5000000000000000) (22042369629081/625000000000000) (21/100000000000) (409/1000000000000) (4999997/10000000) (2500001/5000000) (14865327/10000000) (3717041/2500000),
  mkTail 40 (60633747233/125000000000000000000000) (532208188213/250000000000000000000000) (352677914065291/10000000000000000) (186043415244029/5000000000000000) (87/250000000000) (857/500000000000) (4999997/10000000) (2500001/5000000) (464309/312500) (7432669/5000000),
  mkTail 38 (532208188213/250000000000000000000000) (8068434420441/1000000000000000000000000) (372086830488053/10000000000000000) (391495746910809/10000000000000000) (693/500000000000) (583/100000000000) (4999997/10000000) (2500001/5000000) (3712613/2500000) (928619/625000),
  mkTail 36 (8068434420441/1000000000000000000000000) (26963273573697/1000000000000000000000000) (97873936727701/2500000000000000) (410904663333561/10000000000000000) (597/125000000000) (3519/200000000000) (4999997/10000000) (2500001/5000000) (14843013/10000000) (14850467/10000000),
  mkTail 34 (26963273573697/1000000000000000000000000) (80814324082013/1000000000000000000000000) (102726165833389/2500000000000000) (53789197469539/1250000000000000) (14559/1000000000000) (23933/500000000000) (4999997/10000000) (2500001/5000000) (3708893/2500000) (14843029/10000000),
  mkTail 33 (80814324082013/1000000000000000000000000) (220321214025867/1000000000000000000000000) (430313579756307/10000000000000000) (449722496179063/10000000000000000) (7991/200000000000) (59493/500000000000) (4999997/10000000) (2500001/5000000) (463379/312500) (3708897/2500000),
  mkTail 31 (220321214025867/1000000000000000000000000) (552819850657033/1000000000000000000000000) (224861248089529/5000000000000000) (234565706300907/5000000000000000) (20021/200000000000) (273337/1000000000000) (4999997/10000000) (2500001/5000000) (7410341/5000000) (926759/625000),
  mkTail 30 (552819850657033/1000000000000000000000000) (128933507037681/100000000000000000000000) (469131412601809/10000000000000000) (97708065804913/2000000000000000) (231621/1000000000000) (585839/1000000000000) (4999997/10000000) (2500001/5000000) (7406617/5000000) (7410349/5000000),
  mkTail 29 (128933507037681/100000000000000000000000) (1409327086617817/500000000000000000000000) (6106754112807/125000000000000) (126987311361829/2500000000000000) (124929/250000000000) (590489/500000000000) (4999997/10000000) (2500001/5000000) (14805783/10000000) (59253/40000),
  mkTail 28 (1409327086617817/500000000000000000000000) (8762760818162333/1000000000000000000000000) (507949245447311/10000000000000000) (269501755861859/5000000000000000) (60637/62500000000) (1698129/500000000000) (4999997/10000000) (2500001/5000000) (14793849/10000000) (925363/625000),
  mkTail 26 (8762760818162333/1000000000000000000000000) (6018812485152569/250000000000000000000000) (539003511723713/10000000000000000) (14251444450003/250000000000000) (539303/200000000000) (8286817/1000000000000) (4999997/10000000) (2500001/5000000) (3695479/2500000) (7396941/5000000),
  mkTail 25 (6018812485152569/250000000000000000000000) (59586684996919557/1000000000000000000000000) (114011555600023/2000000000000000) (601112044276521/10000000000000000) (3331423/500000000000) (18336293/1000000000000) (4999997/10000000) (2500001/5000000) (7384989/5000000) (295639/200000),
  mkTail 23 (59586684996919557/1000000000000000000000000) (134914830080658751/1000000000000000000000000) (150278011069129/2500000000000000) (632166310552923/10000000000000000) (14910303/1000000000000) (9334453/250000000000) (1249999/2500000) (2500001/5000000) (14758033/10000000) (3692503/2500000),
  mkTail 22 (134914830080658751/1000000000000000000000000) (141482884643397293/500000000000000000000000) (316083155276459/5000000000000000) (26528823073173/400000000000000) (30672111/1000000000000) (70806189/1000000000000) (2499997/5000000) (5000001/10000000) (14746083/10000000) (14758069/10000000),
  mkTail 21 (141482884643397293/500000000000000000000000) (842872230729288167/1000000000000000000000000) (16580514420733/250000000000000) (357488843644997/5000000000000000) (55353987/1000000000000) (5988193/31250000000) (1249997/2500000) (4999999/10000000) (14726127/10000000) (14746151/10000000),
  mkTail 19 (842872230729288167/1000000000000000000000000) (1083334888823286019/500000000000000000000000) (714977687289989/10000000000000000) (95841849718833/1250000000000000) (71687163/500000000000) (42384567/100000000000) (4999973/10000000) (4999993/10000000) (1838273/1250000) (14726233/10000000),
  mkTail 18 (1083334888823286019/500000000000000000000000) (4942734842659736771/1000000000000000000000000) (766734797750659/10000000000000000) (818491908211333/10000000000000000) (323417817/1000000000000) (420384767/500000000000) (2499971/5000000) (2499989/5000000) (1468623/1000000) (7353157/5000000),
  mkTail 17 (4942734842659736771/1000000000000000000000000) (14244703112983166027/1000000000000000000000000) (6394468032901/78125000000000) (448063786951169/5000000000000000) (307749697/500000000000) (1063150203/500000000000) (999967/2000000) (4999947/10000000) (458007/312500) (1835813/1250000),
  mkTail 15 (14244703112983166027/1000000000000000000000000) (34676901636122334247/1000000000000000000000000) (896127573902333/10000000000000000) (486881619796671/5000000000000000) (30045307/20000000000) (1079544661/250000000000) (4999597/10000000) (4999841/10000000) (14626301/10000000) (7328371/5000000),
  mkTail 14 (34676901636122334247/1000000000000000000000000) (18505690401945471837/250000000000000000000000) (973763239593337/10000000000000000) (525699452642173/5000000000000000) (392116627/125000000000) (390326949/50000000000) (4999131/10000000) (1249901/2500000) (14596459/10000000) (3656787/2500000),
  mkTail 13 (18505690401945471837/250000000000000000000000) (71181906559889878133/500000000000000000000000) (1051398905284341/10000000000000000) (1129034570975351/10000000000000000) (72587329/12500000000) (12878478903/1000000000000) (4998309/10000000) (4999141/10000000) (7283393/5000000) (7298917/5000000),
  mkTail 12 (71181906559889878133/500000000000000000000000) (103846020113335782073/250000000000000000000000) (564517285487673/5000000000000000) (1284305902357359/10000000000000000) (1078878821/125000000000) (32586323741/1000000000000) (2497463/5000000) (4998363/10000000) (725343/500000) (182139/125000),
  mkTail 11 (103846020113335782073/250000000000000000000000) (96201179493357018651/100000000000000000000000) (642152951178677/5000000000000000) (179947154217421/1250000000000000) (1252737061/62500000000) (58323481433/1000000000000) (2493947/5000000) (4995101/10000000) (14449389/10000000) (14516937/10000000),
  mkTail 10 (96201179493357018651/100000000000000000000000) (945936637437870074069/500000000000000000000000) (1439577233739363/10000000000000000) (1594848565121377/10000000000000000) (18910869477/500000000000) (91289767829/1000000000000) (4975383/10000000) (311777/625000) (3598723/2500000) (7233521/5000000),
  mkTail 9 (945936637437870074069/500000000000000000000000) (3299797281253437737279/1000000000000000000000000) (398712141280343/2500000000000000) (350023979300677/2000000000000000) (12353397997/200000000000) (129732371307/1000000000000) (619411/1250000) (995409/2000000) (7172361/5000000) (14422669/10000000),
  mkTail 8 (3299797281253437737279/1000000000000000000000000) (2628312742079358249143/500000000000000000000000) (87505994825169/500000000000000) (952695613942697/5000000000000000) (90890593111/1000000000000) (21452674577/125000000000) (4923551/10000000) (2480761/5000000) (14300129/10000000) (14384831/10000000),
  mkTail 7 (2628312742079358249143/500000000000000000000000) (645567328170093042283/100000000000000000000000) (1905391227885389/10000000000000000) (991513446788199/5000000000000000) (3341872193/25000000000) (177816975867/1000000000000) (4910897/10000000) (4929321/10000000) (2858641/2000000) (896113/625000),
  mkTail 7 (645567328170093042283/100000000000000000000000) (312257014520228428553/40000000000000000000000) (1983026893576393/10000000000000000) (2060662559267403/10000000000000000) (38007367557/250000000000) (99257882939/500000000000) (4890647/10000000) (982407/2000000) (14276981/10000000) (7161733/5000000),
  mkTail 7 (312257014520228428553/40000000000000000000000) (9310465916381940336927/1000000000000000000000000) (1030331279633699/5000000000000000) (2138298224958407/10000000000000000) (170732288203/1000000000000) (109629556757/500000000000) (4867611/10000000) (4892199/10000000) (3565667/2500000) (14311077/10000000),
  mkTail 7 (9310465916381940336927/1000000000000000000000000) (2193607303315964872471/200000000000000000000000) (1069149112479201/5000000000000000) (2215933890649411/10000000000000000) (37921701111/200000000000) (239879059177/1000000000000) (242083/500000) (76089/156250) (14250321/10000000) (14300681/10000000),
  mkTail 6 (2193607303315964872471/200000000000000000000000) (6389091494738666390137/500000000000000000000000) (1107966945324703/5000000000000000) (35837024317819/156250000000000) (208499518779/1000000000000) (130114443367/500000000000) (2406339/5000000) (605553/1250000) (14239977/10000000) (14292301/10000000),
  mkTail 6 (6389091494738666390137/500000000000000000000000) (14738905237120888945953/1000000000000000000000000) (2293569556340411/10000000000000000) (118560261101571/500000000000000) (227264089683/1000000000000) (280182751461/1000000000000) (4780553/10000000) (963259/2000000) (14231663/10000000) (14285953/10000000),
  mkTail 6 (14738905237120888945953/1000000000000000000000000) (7887428785398950628623/500000000000000000000000) (474241044406283/2000000000000000) (1205011527438461/5000000000000000) (31719975651/125000000000) (280560909851/1000000000000) (4764569/10000000) (4783443/10000000) (712033/500000) (14268381/10000000),
  mkTail 6 (7887428785398950628623/500000000000000000000000) (16847304315151584839133/1000000000000000000000000) (2410023054876917/10000000000000000) (306105110965303/1250000000000000) (26305363703/100000000000) (290060122689/1000000000000) (2373329/5000000) (953313/2000000) (2847657/2000000) (1783311/1250000),
  mkTail 6 (16847304315151584839133/1000000000000000000000000) (17955765690015237043311/1000000000000000000000000) (2448840887722419/10000000000000000) (1243829360283963/5000000000000000) (272238047483/1000000000000) (299421370323/1000000000000) (4727933/10000000) (1187227/2500000) (711821/500000) (7132551/5000000),
  mkTail 6 (17955765690015237043311/1000000000000000000000000) (1193732674019073082091/62500000000000000000000) (2487658720567921/10000000000000000) (2526476553413429/10000000000000000) (8790698941/31250000000) (30863520603/100000000000) (941677/2000000) (2365231/5000000) (1779383/1250000) (14264223/10000000),
  mkTail 6 (1193732674019073082091/62500000000000000000000) (19684840317149087309193/1000000000000000000000000) (157904784588339/625000000000000) (127294273491809/500000000000000) (18417443931/62500000000) (7709768903/25000000000) (234951/500000) (1177589/2500000) (56967/40000) (3564117/2500000),
  mkTail 6 (19684840317149087309193/1000000000000000000000000) (20278621403528279540249/1000000000000000000000000) (101835418793447/400000000000000) (2565294386258931/10000000000000000) (299128280579/1000000000000) (312867680371/1000000000000) (36631/78125) (2350193/5000000) (1780189/1250000) (14256347/10000000),
  mkTail 6 (20278621403528279540249/1000000000000000000000000) (20880991858049620273123/1000000000000000000000000) (1282647193129463/5000000000000000) (1292351651340841/5000000000000000) (303540770093/1000000000000) (158652422137/500000000000) (1169577/2500000) (1172553/2500000) (71207/50000) (445511/312500),
  mkTail 6 (20880991858049620273123/1000000000000000000000000) (10745937869381739907193/500000000000000000000000) (2584703302681677/10000000000000000) (2604112219104433/10000000000000000) (307915629121/1000000000000) (321701381113/1000000000000) (2333819/5000000) (2339917/5000000) (14241413/10000000) (14256481/10000000),
  mkTail 6 (10745937869381739907193/500000000000000000000000) (138194971573744497317/6250000000000000000000) (651028054776107/2500000000000000) (163970070970449/625000000000000) (312251969489/1000000000000) (326056477803/1000000000000) (2328379/5000000) (18677/40000) (890097/625000) (2851347/2000000),
  mkTail 5 (138194971573744497317/6250000000000000000000) (1401499629422166547463/62500000000000000000000) (2623521135527179/10000000000000000) (2633225593738559/10000000000000000) (318886466603/1000000000000) (8144864131/25000000000) (930333/2000000) (582249/1250000) (14245553/10000000) (712659/500000),
  mkTail 5 (1401499629422166547463/62500000000000000000000) (5684717963278328990769/250000000000000000000000) (1316612796869277/5000000000000000) (528586010389987/2000000000000000) (321027052629/1000000000000) (327938781767/1000000000000) (929221/2000000) (4652507/10000000) (1424573/1000000) (7126693/5000000),
  mkTail 5 (5684717963278328990769/250000000000000000000000) (23055818679875507621223/1000000000000000000000000) (264293005194993/1000000000000000) (2652634510161311/10000000000000000) (126233353/390625000) (66014479789/200000000000) (1160123/2500000) (4646969/10000000) (14245939/10000000) (14253623/10000000),
  mkTail 5 (23055818679875507621223/1000000000000000000000000) (11687412173678557656843/500000000000000000000000) (1326317255080653/5000000000000000) (1331169484186343/5000000000000000) (16263868511/50000000000) (10381104119/31250000000) (185393/400000) (4641379/10000000) (7123089/5000000) (1425389/1000000),
  mkTail 5 (11687412173678557656843/500000000000000000000000) (23695878570122273398037/1000000000000000000000000) (2662338968372681/10000000000000000) (1336021713292031/5000000000000000) (327386925747/1000000000000) (334307498401/1000000000000) (2314553/5000000) (579467/1250000) (890403/625000) (14254189/10000000),
  mkTail 5 (23695878570122273398037/1000000000000000000000000) (23857170653895201489117/1000000000000000000000000) (2672043426584057/10000000000000000) (2676895655689749/10000000000000000) (165340761759/500000000000) (334142650291/1000000000000) (4626459/10000000) (2314899/5000000) (1424861/1000000) (14252491/10000000),
  mkTail 5 (23857170653895201489117/1000000000000000000000000) (240189709838717/10000000000000000) (167305978480609/625000000000000) (670436971198859/2500000000000000) (41466087201/125000000000) (83797588417/250000000000) (462357/1000000) (4626927/10000000) (3562193/2500000) (712633/500000)]
set_option maxRecDepth 100000 in
def positiveBoxes : List TailQBox := [
  mkTail 5 (54928941375941/2000000000000000) (27681296548953094604221/1000000000000000000000000) (1390873942397717/5000000000000000) (2787846310319801/10000000000000000) (353373173913/1000000000000) (5589473751/15625000000) (911391/2000000) (4561729/10000000) (14253661/10000000) (891171/625000),
  mkTail 5 (27681296548953094604221/1000000000000000000000000) (1394943822247799619423/50000000000000000000000) (696961577579949/2500000000000000) (698486183961041/2500000000000000) (354609858203/1000000000000) (179481240147/500000000000) (4552933/10000000) (227887/500000) (7127041/5000000) (445599/312500),
  mkTail 5 (1394943822247799619423/50000000000000000000000) (28117207612555198672041/1000000000000000000000000) (2793944735844159/10000000000000000) (175002697585533/625000000000000) (355842045343/1000000000000) (360194074979/1000000000000) (454889/1000000) (4553731/10000000) (2850903/2000000) (14259611/10000000),
  mkTail 5 (28117207612555198672041/1000000000000000000000000) (14168143640735504852697/500000000000000000000000) (2800043161368523/10000000000000000) (701535396723223/2500000000000000) (89267430943/250000000000) (903552733/2500000000) (181793/400000) (45497/100000) (14254959/10000000) (14260067/10000000),
  mkTail 5 (14168143640735504852697/500000000000000000000000) (28776681009190887054571/1000000000000000000000000) (2806141586892887/10000000000000000) (2818338437941619/10000000000000000) (71348796993/200000000000) (91361148667/250000000000) (1134051/2500000) (4546089/10000000) (14253087/10000000) (7131669/5000000),
  mkTail 5 (28776681009190887054571/1000000000000000000000000) (913126104286827913939/31250000000000000000000) (1409169218970807/5000000000000000) (1415267644495173/5000000000000000) (71834579007/200000000000) (91967516277/250000000000) (4527909/10000000) (4537933/10000000) (3563509/2500000) (1426433/1000000),
  mkTail 5 (913126104286827913939/31250000000000000000000) (29666327878826286304677/1000000000000000000000000) (2830535288990341/10000000000000000) (2842732140039073/10000000000000000) (361583710793/1000000000000) (370276921999/1000000000000) (564941/1250000) (1132423/2500000) (14255033/10000000) (1426537/1000000),
  mkTail 5 (29666327878826286304677/1000000000000000000000000) (15057768079321313275257/500000000000000000000000) (710683035009767/2500000000000000) (14274644955439/50000000000000) (36397635441/100000000000) (186332548733/500000000000) (4511059/10000000) (904273/2000000) (3564019/2500000) (2853291/2000000),
  mkTail 5 (15057768079321313275257/500000000000000000000000) (30567637618884145369151/1000000000000000000000000) (570985798217559/2000000000000000) (179195365133533/625000000000000) (366350753551/1000000000000) (375034529013/1000000000000) (4502503/10000000) (4512953/10000000) (14257167/10000000) (3566897/2500000),
  mkTail 5 (30567637618884145369151/1000000000000000000000000) (775565240650901643543/25000000000000000000000) (2867125842136523/10000000000000000) (575864538637051/2000000000000000) (73741368249/200000000000) (94346289851/250000000000) (4493859/10000000) (2252227/5000000) (111393/78125) (14268767/10000000),
  mkTail 5 (775565240650901643543/25000000000000000000000) (6388214881197599138831/200000000000000000000000) (11517290772741/40000000000000) (2903716395282709/10000000000000000) (1839670053/5000000000) (38527323561/100000000000) (4475193/10000000) (4497049/10000000) (1781853/1250000) (1427591/1000000),
  mkTail 5 (6388214881197599138831/200000000000000000000000) (32870748151811369235899/1000000000000000000000000) (181482274705169/625000000000000) (732027524345041/2500000000000000) (93135387251/250000000000) (7797065653/20000000000) (2228609/5000000) (4479691/10000000) (7128667/5000000) (7139293/5000000),
  mkTail 5 (32870748151811369235899/1000000000000000000000000) (1056607740449229827831/31250000000000000000000) (2928110097380159/10000000000000000) (1476251899738809/5000000000000000) (188537898901/500000000000) (24647278881/62500000000) (4438883/10000000) (1115497/2500000) (14260029/10000000) (3570361/2500000),
  mkTail 5 (1056607740449229827831/31250000000000000000000) (34762989223880088761353/1000000000000000000000000) (2952503799477613/10000000000000000) (2976897501575073/10000000000000000) (381536422367/1000000000000) (398782584297/1000000000000) (2210093/5000000) (222197/500000) (7131453/5000000) (3571121/2500000),
  mkTail 5 (34762989223880088761353/1000000000000000000000000) (279103034865584602509/7812500000000000000000) (744224375393767/2500000000000000) (3001291203672527/10000000000000000) (192961580363/500000000000) (403131528643/1000000000000) (2200563/5000000) (885109/2000000) (2853193/2000000) (1785963/1250000),
  mkTail 5 (279103034865584602509/7812500000000000000000) (1146808150944475366587/31250000000000000000000) (1500645601836261/5000000000000000) (3025684905769981/10000000000000000) (390235820053/1000000000000) (407403240051/1000000000000) (4381701/10000000) (2203401/5000000) (3567301/2500000) (7145551/5000000),
  mkTail 5 (1146808150944475366587/31250000000000000000000) (7536164319592145651497/200000000000000000000000) (378210613221247/1250000000000000) (762519651966859/2500000000000000) (394474273259/1000000000000) (411597725567/1000000000000) (4361907/10000000) (4387709/10000000) (7136311/5000000) (7147339/5000000),
  mkTail 5 (7536164319592145651497/200000000000000000000000) (3867388603850983153043/100000000000000000000000) (3050078607867431/10000000000000000) (307447230996489/1000000000000000) (24914903481/62500000000) (207857525537/500000000000) (4341743/10000000) (2184133/5000000) (7138109/5000000) (14298429/10000000),
  mkTail 5 (3867388603850983153043/100000000000000000000000) (40689587865497892597487/1000000000000000000000000) (614894461992977/2000000000000000) (3123259714159799/10000000000000000) (24778877671/62500000000) (215234617797/500000000000) (214771/500000) (4353717/10000000) (7135323/5000000) (3578929/2500000),
  mkTail 5 (40689587865497892597487/1000000000000000000000000) (10685873412148736195987/250000000000000000000000) (1561629857079897/5000000000000000) (793011779588677/2500000000000000) (202196687163/500000000000) (438181277903/1000000000000) (4251733/10000000) (4313817/10000000) (1427873/1000000) (7162203/5000000),
  mkTail 5 (10685873412148736195987/250000000000000000000000) (22417069476528447215967/500000000000000000000000) (3172047118354703/10000000000000000) (3220834522549617/10000000000000000) (412034129901/1000000000000) (55697998209/125000000000) (525797/1250000) (4272629/10000000) (14287501/10000000) (1433377/1000000),
  mkTail 4 (22417069476528447215967/500000000000000000000000) (46960071047571398212353/1000000000000000000000000) (805208630637403/2500000000000000) (1634810963372263/5000000000000000) (104846459061/250000000000) (452680638917/1000000000000) (4159283/10000000) (846037/2000000) (3574237/2500000) (3585949/2500000),
  mkTail 4 (46960071047571398212353/1000000000000000000000000) (3069990748747651403741/62500000000000000000000) (3269621926744521/10000000000000000) (663681866187887/2000000000000000) (426450701859/1000000000000) (229737546879/500000000000) (4110363/10000000) (523317/1250000) (715353/500000) (1794309/1250000),
  mkTail 4 (3069990748747651403741/62500000000000000000000) (51312061283536993394403/1000000000000000000000000) (331840933093943/1000000000000000) (420899591891793/1250000000000000) (216615769817/500000000000) (465971708737/1000000000000) (811897/2000000) (2070887/5000000) (111858/78125) (7182893/5000000),
  mkTail 4 (51312061283536993394403/1000000000000000000000000) (53535298343234756762867/1000000000000000000000000) (3367196735134339/10000000000000000) (853996034832313/2500000000000000) (439731695313/1000000000000) (29510954827/62500000000) (1001611/2500000) (512007/1250000) (3582307/2500000) (7188863/5000000),
  mkTail 4 (53535298343234756762867/1000000000000000000000000) (27894092224642530906019/500000000000000000000000) (3415984139329247/10000000000000000) (3464771543524161/10000000000000000) (222977490779/500000000000) (119522741403/250000000000) (395089/1000000) (809937/2000000) (14341261/10000000) (14390279/10000000),
  mkTail 4 (27894092224642530906019/500000000000000000000000) (58069364564564911745523/1000000000000000000000000) (866192885881039/2500000000000000) (351355894771907/1000000000000000) (451905617291/1000000000000) (241862128401/500000000000) (243259/625000) (1000821/2500000) (14353909/10000000) (7201717/5000000),
  mkTail 4 (58069364564564911745523/1000000000000000000000000) (3773594301894773785407/62500000000000000000000) (702711789543813/2000000000000000) (3562346351913979/10000000000000000) (457588172067/1000000000000) (97816179781/200000000000) (3828637/10000000) (98959/250000) (14367161/10000000) (14417179/10000000),
  mkTail 4 (3773594301894773785407/62500000000000000000000) (31355656916674710813191/500000000000000000000000) (1781173175956987/5000000000000000) (451391719513611/1250000000000000) (92601503033/200000000000) (123541714639/250000000000) (3755583/10000000) (3919631/10000000) (7190503/5000000) (14431501/10000000),
  mkTail 4 (31355656916674710813191/500000000000000000000000) (63887439288526942219731/1000000000000000000000000) (3611133756108883/10000000000000000) (1817763729103171/5000000000000000) (474472494719/1000000000000) (244961783689/500000000000) (753671/2000000) (3820859/10000000) (14404541/10000000) (14429849/10000000),
  mkTail 4 (63887439288526942219731/1000000000000000000000000) (32534751828172626781367/500000000000000000000000) (3635527458206337/10000000000000000) (3659921160303797/10000000000000000) (59618635749/125000000000) (961551777/1953125000) (1869083/5000000) (3792579/10000000) (7205977/5000000) (112792/78125),
  mkTail 4 (32534751828172626781367/500000000000000000000000) (33128675941675464929993/500000000000000000000000) (228745072518987/625000000000000) (3684314862401251/10000000000000000) (479362457291/1000000000000) (247320786161/500000000000) (926867/2500000) (150557/400000) (3604877/2500000) (14445041/10000000),
  mkTail 4 (33128675941675464929993/500000000000000000000000) (16862707682850485087561/250000000000000000000000) (1842157431200623/5000000000000000) (1854354282249353/5000000000000000) (481713325203/1000000000000) (248452763193/500000000000) (735249/2000000) (3734903/10000000) (9017/6250) (14452843/10000000),
  mkTail 4 (16862707682850485087561/250000000000000000000000) (17162447198720630903807/250000000000000000000000) (3708708564498701/10000000000000000) (11665944583113/31250000000000) (302501509/625000000) (9982142991/20000000000) (1822239/5000000) (3705517/10000000) (14435029/10000000) (723039/500000),
  mkTail 4 (17162447198720630903807/250000000000000000000000) (69854076515538790033403/1000000000000000000000000) (746620453319231/2000000000000000) (1878747984346807/5000000000000000) (30389403539/62500000000) (501247224429/1000000000000) (225759/625000) (1837889/5000000) (2888599/2000000) (3617213/2500000),
  mkTail 4 (69854076515538790033403/1000000000000000000000000) (71063546195057802280579/1000000000000000000000000) (3757495968693609/10000000000000000) (3781889670791069/10000000000000000) (97679637949/200000000000) (503326537819/1000000000000) (715843/2000000) (36457/100000) (7225547/5000000) (113102/78125),
  mkTail 4 (71063546195057802280579/1000000000000000000000000) (72278052005508040169937/1000000000000000000000000) (472736208848883/1250000000000000) (3806283372888523/10000000000000000) (30656647303/62500000000) (101069175971/200000000000) (443207/1250000) (3615303/10000000) (14459327/10000000) (905337/625000),
  mkTail 4 (72278052005508040169937/1000000000000000000000000) (73497449997754445549669/1000000000000000000000000) (1903141686444259/5000000000000000) (1915338537492989/5000000000000000) (246277852687/500000000000) (101461208641/200000000000) (175571/500000) (448077/1250000) (14467691/10000000) (14493857/10000000),
  mkTail 4 (73497449997754445549669/1000000000000000000000000) (18680399526989166636229/250000000000000000000000) (3830677074985973/10000000000000000) (481883847135429/1250000000000000) (494546986313/1000000000000) (254603911159/500000000000) (3476447/10000000) (888421/2500000) (2895237/2000000) (14502451/10000000),
  mkTail 4 (18680399526989166636229/250000000000000000000000) (75950356162254678647387/1000000000000000000000000) (3855070777083427/10000000000000000) (3879464479180887/10000000000000000) (248240476713/500000000000) (255526006351/500000000000) (860163/2500000) (352257/1000000) (14484807/10000000) (14511171/10000000),
  mkTail 4 (75950356162254678647387/1000000000000000000000000) (19295896469935413248133/250000000000000000000000) (1939732239590441/5000000000000000) (3903858181278341/10000000000000000) (124589590631/250000000000) (128209852563/250000000000) (425489/1250000) (174569/500000) (14493557/10000000) (14520017/10000000),
  mkTail 4 (19295896469935413248133/250000000000000000000000) (78421150873819769120971/1000000000000000000000000) (30498892041237/78125000000000) (785650376675159/2000000000000000) (500179970773/1000000000000) (257285405309/500000000000) (1683019/5000000) (3460279/10000000) (453201/312500) (7264493/5000000),
  mkTail 4 (78421150873819769120971/1000000000000000000000000) (79662916652030629684709/1000000000000000000000000) (392825188337579/1000000000000000) (15810582341893/40000000000000) (31371658503/62500000000) (129061752149/250000000000) (1663361/5000000) (214347/625000) (14511431/10000000) (7269039/5000000),
  mkTail 4 (79662916652030629684709/1000000000000000000000000) (80908750614448026654347/1000000000000000000000000) (790529117094649/2000000000000000) (248564955473169/625000000000000) (125914704079/250000000000) (517868797573/1000000000000) (328541/1000000) (212483/625000) (14520553/10000000) (3636823/2500000),
  mkTail 4 (80908750614448026654347/1000000000000000000000000) (82158522050717031020767/1000000000000000000000000) (3977039287570699/10000000000000000) (4001432989668159/10000000000000000) (505317569057/1000000000000) (519436968991/1000000000000) (101281/312500) (842973/2500000) (3632449/2500000) (116453/80000),
  mkTail 4 (82158522050717031020767/1000000000000000000000000) (8341210213581972890159/100000000000000000000000) (2000716494834077/5000000000000000) (4025826691765613/10000000000000000) (253461775361/500000000000) (520952311851/1000000000000) (3190821/10000000) (3348657/10000000) (363479/250000) (3641519/2500000),
  mkTail 4 (8341210213581972890159/100000000000000000000000) (21010070169518577664119/250000000000000000000000) (503228336470701/1250000000000000) (201901177140717/500000000000000) (511553868181/1000000000000) (103706825347/200000000000) (402329/1250000) (204063/625000) (227391/156250) (7283243/5000000),
  mkTail 4 (21010070169518577664119/250000000000000000000000) (42334681962322202131631/500000000000000000000000) (807604708562867/2000000000000000) (1012555098465767/2500000000000000) (128076718147/250000000000) (519264465509/1000000000000) (3199229/10000000) (1623407/5000000) (2911561/2000000) (14571289/10000000),
  mkTail 4 (42334681962322202131631/500000000000000000000000) (85299336300050926198659/1000000000000000000000000) (4050220393863063/10000000000000000) (812483448982359/2000000000000000) (513047106901/1000000000000) (259991017769/500000000000) (794909/2500000) (645701/2000000) (2912523/2000000) (364403/250000),
  mkTail 4 (85299336300050926198659/1000000000000000000000000) (42965091172715784929921/500000000000000000000000) (406241724491179/1000000000000000) (2037307047980261/5000000000000000) (102754933167/200000000000) (260343466661/500000000000) (631969/2000000) (3210081/10000000) (7283727/5000000) (729049/500000),
  mkTail 4 (42965091172715784929921/500000000000000000000000) (43280943359139734754527/500000000000000000000000) (4074614095960517/10000000000000000) (4086810947009249/10000000000000000) (128622410977/250000000000) (52137925513/100000000000) (392481/1250000) (1595773/5000000) (7286161/5000000) (14585869/10000000),
  mkTail 4 (43280943359139734754527/500000000000000000000000) (87194434192166971008209/1000000000000000000000000) (1021702736752311/2500000000000000) (512375974757247/1250000000000000) (515192135433/1000000000000) (261029548491/500000000000) (3119637/10000000) (396613/1250000) (14577219/10000000) (7295393/5000000),
  mkTail 4 (87194434192166971008209/1000000000000000000000000) (10978476207056875345469/125000000000000000000000) (4099007798057971/10000000000000000) (256950290569169/625000000000000) (1031764469/2000000000) (130681638661/250000000000) (3099201/10000000) (3154159/10000000) (113923/78125) (3648933/2500000),
  mkTail 4 (10978476207056875345469/125000000000000000000000) (88461998115988528866839/1000000000000000000000000) (4111204649106699/10000000000000000) (4123401500155431/10000000000000000) (516560034971/1000000000000) (130845430903/250000000000) (3078529/10000000) (3135319/10000000) (14587097/10000000) (2920141/2000000),
  mkTail 3 (88461998115988528866839/1000000000000000000000000) (89096984690778555196277/1000000000000000000000000) (2061700750077713/5000000000000000) (2067799175602079/5000000000000000) (103445126093/200000000000) (524024699103/1000000000000) (764401/2500000) (389549/1250000) (7296039/5000000) (7302853/5000000),
  mkTail 3 (89096984690778555196277/1000000000000000000000000) (44866377307835574124363/500000000000000000000000) (4135598351204153/10000000000000000) (829559040450577/2000000000000000) (103575822869/200000000000) (32790973503/62500000000) (3036409/10000000) (3097389/10000000) (456159/312500) (2922147/2000000),
  mkTail 3 (44866377307835574124363/500000000000000000000000) (11296161655000489458697/125000000000000000000000) (51847440028161/125000000000000) (4159992053301613/10000000000000000) (518520579713/1000000000000) (525274449073/1000000000000) (3014923/10000000) (123133/400000) (116817/80000) (913487/625000),
  mkTail 3 (11296161655000489458697/125000000000000000000000) (9100658602725038687579/100000000000000000000000) (519999006662701/1250000000000000) (208609445217517/500000000000000) (259575059697/500000000000) (262940706251/500000000000) (2993117/10000000) (1529611/5000000) (14607189/10000000) (3655219/2500000),
  mkTail 3 (9100658602725038687579/100000000000000000000000) (4582230927732636089297/50000000000000000000000) (834437780870067/2000000000000000) (4184385755399067/10000000000000000) (519767825931/1000000000000) (105295312067/200000000000) (1485479/5000000) (3040107/10000000) (14612281/10000000) (14625987/10000000),
  mkTail 3 (4582230927732636089297/50000000000000000000000) (92283376512843165499787/1000000000000000000000000) (2092192877699531/5000000000000000) (2098291303223897/5000000000000000) (130093447893/250000000000) (527059986249/1000000000000) (2948397/10000000) (1510509/5000000) (73087/50000) (117049/80000),
  mkTail 3 (92283376512843165499787/1000000000000000000000000) (46461422852727328398547/500000000000000000000000) (4196582606447789/10000000000000000) (4208779457496521/10000000000000000) (520968108263/1000000000000) (16488493237/31250000000) (1462687/5000000) (300201/1000000) (14622547/10000000) (1463629/1000000),
  mkTail 3 (46461422852727328398547/500000000000000000000000) (93563012048720988550081/1000000000000000000000000) (1052194864374129/2500000000000000) (4220976308545249/10000000000000000) (130387716909/250000000000) (66024005667/125000000000) (2901801/10000000) (2983161/10000000) (365693/250000) (7320741/5000000),
  mkTail 3 (93563012048720988550081/1000000000000000000000000) (94203861571066908563041/1000000000000000000000000) (1055244077136311/2500000000000000) (529146644949247/1250000000000000) (261061080503/500000000000) (528740864149/1000000000000) (179847/625000) (741147/2500000) (365823/250000) (14646701/10000000),
  mkTail 3 (94203861571066908563041/1000000000000000000000000) (94845380412688539963241/1000000000000000000000000) (4233173159593971/10000000000000000) (4245370010642703/10000000000000000) (522682079357/1000000000000) (529278332309/1000000000000) (713109/2500000) (368309/1250000) (7319073/5000000) (2930389/2000000),
  mkTail 3 (94845380412688539963241/1000000000000000000000000) (95487554825124491066427/1000000000000000000000000) (2122685005321349/5000000000000000) (425756686169143/1000000000000000) (523230713337/1000000000000) (529804541733/1000000000000) (56523/200000) (2929107/10000000) (14643399/10000000) (229019/156250),
  mkTail 3 (95487554825124491066427/1000000000000000000000000) (9580888360434129061033/100000000000000000000000) (170302674467657/400000000000000) (2131832643607897/5000000000000000) (65658442723/125000000000) (132136510747/250000000000) (568751/2000000) (1439237/5000000) (7325409/5000000) (229027/156250),
  mkTail 3 (9580888360434129061033/100000000000000000000000) (96130371170818015625147/1000000000000000000000000) (4263665287215789/10000000000000000) (4269763712740157/10000000000000000) (525530705257/1000000000000) (528803610571/1000000000000) (22659/80000) (2867703/10000000) (14653467/10000000) (14660381/10000000),
  mkTail 3 (96130371170818015625147/1000000000000000000000000) (96452015837115679064379/1000000000000000000000000) (533720464092519/1250000000000000) (4275862138264521/10000000000000000) (105158219997/200000000000) (132264603239/250000000000) (1410463/5000000) (2856889/10000000) (14656121/10000000) (22911/15625),
  mkTail 3 (96452015837115679064379/1000000000000000000000000) (96773815922670575535707/1000000000000000000000000) (1068965534566129/2500000000000000) (856392112757777/2000000000000000) (105209747441/200000000000) (105862092291/200000000000) (2809407/10000000) (2846033/10000000) (14658783/10000000) (7332853/5000000),
  mkTail 3 (96773815922670575535707/1000000000000000000000000) (97095769753779884016973/1000000000000000000000000) (53524507047361/125000000000000) (134001843416039/312500000000000) (526303628129/1000000000000) (529559767353/1000000000000) (349727/1250000) (567027/2000000) (14661451/10000000) (7334189/5000000),
  mkTail 3 (97095769753779884016973/1000000000000000000000000) (48708937831793574713579/500000000000000000000000) (4288058989313243/10000000000000000) (1073539353709403/2500000000000000) (526555783949/1000000000000) (66225792739/125000000000) (2786151/10000000) (564839/2000000) (117313/80000) (14671057/10000000),
  mkTail 3 (48708937831793574713579/500000000000000000000000) (97740131992067645588013/1000000000000000000000000) (4294157414837607/10000000000000000) (537531980045247/1250000000000000) (526805215831/1000000000000) (132512549093/250000000000) (2774409/10000000) (2813213/10000000) (7333403/5000000) (7336871/5000000),
  mkTail 3 (97740131992067645588013/1000000000000000000000000) (24515634271503405520047/250000000000000000000000) (4300255840361971/10000000000000000) (4306354265886339/10000000000000000) (527051934917/1000000000000) (66286417743/125000000000) (690647/2500000) (175137/625000) (14669493/10000000) (7338217/5000000),
  mkTail 3 (24515634271503405520047/250000000000000000000000) (49192544649509718733167/500000000000000000000000) (2153177132943167/5000000000000000) (4312452691410703/10000000000000000) (65911994041/125000000000) (265264894909/500000000000) (550137/2000000) (2791131/10000000) (7336093/5000000) (14679131/10000000),
  mkTail 3 (49192544649509718733167/500000000000000000000000) (3948311479658663252901/40000000000000000000000) (2156226345705349/5000000000000000) (2159275558467533/5000000000000000) (527537279157/1000000000000) (530765551157/1000000000000) (2738697/10000000) (21719/78125) (7337443/5000000) (2936367/2000000),
  mkTail 3 (3948311479658663252901/40000000000000000000000) (3961225141220343499543/40000000000000000000000) (4318551116935061/10000000000000000) (432464954245943/1000000000000000) (131943981619/250000000000) (5309986371/10000000000) (1363311/5000000) (21632/78125) (1834699/1250000) (7342273/5000000),
  mkTail 3 (3961225141220343499543/40000000000000000000000) (6209600768128490057337/62500000000000000000000) (172985981698377/400000000000000) (2165373983991897/5000000000000000) (52801190533/100000000000) (531229058759/1000000000000) (1357227/5000000) (689431/2500000) (2936061/2000000) (14687263/10000000),
  mkTail 3 (6209600768128490057337/62500000000000000000000) (24919184162690070118343/250000000000000000000000) (4330747967983789/10000000000000000) (4336846393508157/10000000000000000) (528245226741/1000000000000) (531456827221/1000000000000) (2702191/10000000) (68663/250000) (917689/625000) (7344993/5000000),
  mkTail 3 (24919184162690070118343/250000000000000000000000) (1/10) (542105799188519/1250000000000000) (4342944819032521/10000000000000000) (105695180341/200000000000) (10633639071/20000000000) (2689827/10000000) (1367643/5000000) (14685749/10000000) (2938543/2000000)]
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk0_certified :
    TailQBox.NegativeCoverCertified 20
      (295241 / 1000000000000000000000000) tailQ
      (negativeBoxes.take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk1_certified :
    TailQBox.NegativeCoverCertified 20
      (9880239 / 100000000000000000000000) (295241 / 1000000000000000000000000) ((negativeBoxes.drop 5).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk2_certified :
    TailQBox.NegativeCoverCertified 20
      (4101013849 / 500000000000000000000000) (9880239 / 100000000000000000000000) ((negativeBoxes.drop 10).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk3_certified :
    TailQBox.NegativeCoverCertified 20
      (52861516353 / 200000000000000000000000) (4101013849 / 500000000000000000000000) ((negativeBoxes.drop 15).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk4_certified :
    TailQBox.NegativeCoverCertified 20
      (80814324082013 / 1000000000000000000000000) (52861516353 / 200000000000000000000000) ((negativeBoxes.drop 20).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk5_certified :
    TailQBox.NegativeCoverCertified 20
      (8762760818162333 / 1000000000000000000000000) (80814324082013 / 1000000000000000000000000) ((negativeBoxes.drop 25).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk6_certified :
    TailQBox.NegativeCoverCertified 20
      (842872230729288167 / 1000000000000000000000000) (8762760818162333 / 1000000000000000000000000) ((negativeBoxes.drop 30).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk7_certified :
    TailQBox.NegativeCoverCertified 20
      (18505690401945471837 / 250000000000000000000000) (842872230729288167 / 1000000000000000000000000) ((negativeBoxes.drop 35).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk8_certified :
    TailQBox.NegativeCoverCertified 20
      (3299797281253437737279 / 1000000000000000000000000) (18505690401945471837 / 250000000000000000000000) ((negativeBoxes.drop 40).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk9_certified :
    TailQBox.NegativeCoverCertified 20
      (2193607303315964872471 / 200000000000000000000000) (3299797281253437737279 / 1000000000000000000000000) ((negativeBoxes.drop 45).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk10_certified :
    TailQBox.NegativeCoverCertified 20
      (17955765690015237043311 / 1000000000000000000000000) (2193607303315964872471 / 200000000000000000000000) ((negativeBoxes.drop 50).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk11_certified :
    TailQBox.NegativeCoverCertified 20
      (10745937869381739907193 / 500000000000000000000000) (17955765690015237043311 / 1000000000000000000000000) ((negativeBoxes.drop 55).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk12_certified :
    TailQBox.NegativeCoverCertified 20
      (11687412173678557656843 / 500000000000000000000000) (10745937869381739907193 / 500000000000000000000000) ((negativeBoxes.drop 60).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem negativeCoverChunk13_certified :
    TailQBox.NegativeCoverCertified 20
      (240189709838717 / 10000000000000000) (11687412173678557656843 / 500000000000000000000000) (negativeBoxes.drop 65) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk0_certified :
    TailQBox.PositiveCoverCertified 20
      (28776681009190887054571 / 1000000000000000000000000) (274644706879705 / 10 ^ 16) (positiveBoxes.take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk1_certified :
    TailQBox.PositiveCoverCertified 20
      (775565240650901643543 / 25000000000000000000000) (28776681009190887054571 / 1000000000000000000000000) ((positiveBoxes.drop 5).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk2_certified :
    TailQBox.PositiveCoverCertified 20
      (279103034865584602509 / 7812500000000000000000) (775565240650901643543 / 25000000000000000000000) ((positiveBoxes.drop 10).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk3_certified :
    TailQBox.PositiveCoverCertified 20
      (10685873412148736195987 / 250000000000000000000000) (279103034865584602509 / 7812500000000000000000) ((positiveBoxes.drop 15).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk4_certified :
    TailQBox.PositiveCoverCertified 20
      (53535298343234756762867 / 1000000000000000000000000) (10685873412148736195987 / 250000000000000000000000) ((positiveBoxes.drop 20).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk5_certified :
    TailQBox.PositiveCoverCertified 20
      (63887439288526942219731 / 1000000000000000000000000) (53535298343234756762867 / 1000000000000000000000000) ((positiveBoxes.drop 25).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk6_certified :
    TailQBox.PositiveCoverCertified 20
      (69854076515538790033403 / 1000000000000000000000000) (63887439288526942219731 / 1000000000000000000000000) ((positiveBoxes.drop 30).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk7_certified :
    TailQBox.PositiveCoverCertified 20
      (75950356162254678647387 / 1000000000000000000000000) (69854076515538790033403 / 1000000000000000000000000) ((positiveBoxes.drop 35).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk8_certified :
    TailQBox.PositiveCoverCertified 20
      (82158522050717031020767 / 1000000000000000000000000) (75950356162254678647387 / 1000000000000000000000000) ((positiveBoxes.drop 40).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk9_certified :
    TailQBox.PositiveCoverCertified 20
      (42965091172715784929921 / 500000000000000000000000) (82158522050717031020767 / 1000000000000000000000000) ((positiveBoxes.drop 45).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk10_certified :
    TailQBox.PositiveCoverCertified 20
      (89096984690778555196277 / 1000000000000000000000000) (42965091172715784929921 / 500000000000000000000000) ((positiveBoxes.drop 50).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk11_certified :
    TailQBox.PositiveCoverCertified 20
      (92283376512843165499787 / 1000000000000000000000000) (89096984690778555196277 / 1000000000000000000000000) ((positiveBoxes.drop 55).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk12_certified :
    TailQBox.PositiveCoverCertified 20
      (95487554825124491066427 / 1000000000000000000000000) (92283376512843165499787 / 1000000000000000000000000) ((positiveBoxes.drop 60).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk13_certified :
    TailQBox.PositiveCoverCertified 20
      (97095769753779884016973 / 1000000000000000000000000) (95487554825124491066427 / 1000000000000000000000000) ((positiveBoxes.drop 65).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
namespace OneCutTailCertificate
namespace OneCutTailQCandidates
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem positiveCoverChunk14_certified :
    TailQBox.PositiveCoverCertified 20
      (3948311479658663252901 / 40000000000000000000000) (97095769753779884016973 / 1000000000000000000000000) ((positiveBoxes.drop 70).take 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel
end OneCutTailQCandidates
end OneCutTailCertificate
end
end Erdos1038
end
